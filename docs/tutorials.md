# Pano v1.15.0 Developer Tutorials

Concise, copy-pasteable guides for building, verifying, serving, and shipping
programs with Pano `v1.15.0` (`126` pure-English standard library modules).

---

## 1. Quickstart: Check, Run, Build, Release Build

Bootstrap the compiler once (zero Python runtime, `gcc` only):

```sh
make bootstrap
```

Static-check, execute, and compile a program:

```sh
# Fast pre-compile static check (supports --json, --strict, --quiet, --batch)
./bin/pano check examples/fib.pn
./bin/pano check --batch examples/sql_wal_demo.pn examples/auth_totp_demo.pn

# Instant AST execution via the built-in VM (no gcc invocation)
./bin/pano run examples/fib.pn

# Fast header-free scalar native build (-O0)
./bin/pano-build examples/fib.pn -o /tmp/fib
/tmp/fib

# Optimized release build (-O3 -march=native)
./bin/pano-build examples/fib.pn -o /tmp/fib-rel --release
/tmp/fib-rel
```

For multi-file programs importing `std/*.pn` (boxed `PVal` runtime + C11
POSIX sockets, filesystem, and process helpers), use `emit-full`:

```sh
./bin/pano emit-full examples/sql_wal_demo.pn -o /tmp/sql_wal_demo.c
gcc -O0 -pipe /tmp/sql_wal_demo.c -lm -o /tmp/sql_wal_demo
/tmp/sql_wal_demo
rm -f /tmp/sql_wal_demo.c /tmp/sql_wal_demo
```

---

## 2. HTTP/1.1 Service with Middleware, Schema Validation & Rate Limiting

Pano exposes real POSIX IPv4 TCP sockets through `std/net` and pairs them with
pure-Pano HTTP/1.1, middleware, schema validation, and token-bucket rate
limiting modules.

See the complete runnable loopback roundtrip in
[`examples/fullstack_service_demo.pn`](../examples/fullstack_service_demo.pn).

Core request-guard pattern:

```pano
import { build_response, security_headers } from "../std/http"
import { mw_apply_headers, mw_check_body_size, mw_require_bearer, mw_access_log } from "../std/middleware"
import { schema_validate } from "../std/schema"
import { bucket_new, bucket_take } from "../std/rate"
import { stringify, parse } from "../std/json"

let order_schema = {
    "type": "dict",
    "required": ["order_id", "qty", "unit_price"],
    "fields": {
        "order_id": {"type": "string", "min_len": 3, "pattern": "^ORD-[0-9]+$"},
        "qty": {"type": "int", "min": 1, "max": 100},
        "unit_price": {"type": "number", "min": 0.01},
    },
}

let bucket = bucket_new(2.0, 1.0, 0.0)

fn handle_request(method: string, path: string, headers: any, body: string, token: string, now_sec: float) -> any {
    if not mw_require_bearer(headers, token) {
        return {"status": 401, "body": stringify({"error": "unauthorized"}), "log": mw_access_log(method, path, 401, 1)}
    }
    if not bucket_take(bucket, 1.0, now_sec) {
        return {"status": 429, "body": stringify({"error": "rate_limited"}), "log": mw_access_log(method, path, 429, 1)}
    }
    if not mw_check_body_size(body, 1024) {
        return {"status": 400, "body": stringify({"error": "body_too_large"}), "log": mw_access_log(method, path, 400, 1)}
    }
    let check = schema_validate(parse(body), order_schema)
    if not check["ok"] {
        return {"status": 400, "body": stringify({"error": "invalid_schema", "details": check["errors"]}), "log": mw_access_log(method, path, 400, 1)}
    }
    let _hdrs = mw_apply_headers({"X-Service": "orders"}, security_headers())
    let _raw = build_response(200, "application/json", stringify({"ok": true}))
    return {"status": 200, "log": mw_access_log(method, path, 200, 1)}
}
```

Run the full loopback demo (including `std/net` + `std/http_client` +
`std/cidr` + `std/events`):

```sh
./bin/pano emit-full examples/fullstack_service_demo.pn -o /tmp/fullstack.c
gcc -O0 -pipe /tmp/fullstack.c -lm -o /tmp/fullstack && /tmp/fullstack
rm -f /tmp/fullstack.c /tmp/fullstack
```

---

## 3. Durable Storage with `std/sql_mini` + `std/wal`

Combine the pure-Pano SQL subset engine (`std/sql_mini`) with the CRC-32
checksummed Write-Ahead Log (`std/wal`) and safe temp paths (`std/temp`) to
persist mutations, reject corrupted lines, compact the log, and rebuild state
deterministically on restart.

```pano
import { sql_db_new, sql_exec } from "../std/sql_mini"
import { wal_append, wal_replay, wal_compact } from "../std/wal"
import { temp_path, temp_cleanup } from "../std/temp"
import { table_render_ascii } from "../std/table"

let wal_path = temp_path("app_store_", ".wal")
wal_append(wal_path, "op:0", {"sql": "CREATE TABLE products (id, name, price)"})
wal_append(wal_path, "op:1", {"sql": "INSERT INTO products VALUES (1, 'Keyboard', 129)"})

// Replay validates CRC-32 checksums and counts corrupt lines without crashing.
let state = wal_replay(wal_path)
if state["corrupt_records"] > 0 {
    wal_compact(wal_path)
}

let db = sql_db_new()
for k in state["entries"] {
    sql_exec(db, str(state["entries"][k]["sql"]))
}
let rows = sql_exec(db, "SELECT id, name, price FROM products ORDER BY price DESC")
print(table_render_ascii(["ID", "Name", "Price"], [[rows[0]["id"], rows[0]["name"], rows[0]["price"]]]))
temp_cleanup([wal_path])
```

See the complete runnable demo (including intentional CRC corruption, replay
verification, compaction, JSON summary, and cleanup) at
[`examples/sql_wal_demo.pn`](../examples/sql_wal_demo.pn).

---

## 4. Editor LSP (`pano lsp`) and MCP Server (`pano mcp`) Setup

Both servers ship directly inside the native `bin/pano` binary with zero
external dependencies.

### LSP 3.17 Server (`pano lsp`)

`pano lsp` supports both `Content-Length` framing and newline-delimited
JSON-RPC 2.0, providing live `publishDiagnostics`, `hover`, `completion`,
`documentFormatting`, and `documentSymbol`.

**VS Code** (via a generic stdio LSP client such as `vscode-languageclient`
configured for `.pn` files):

```json
{
  "command": "/path/to/pano/bin/pano",
  "args": ["lsp"],
  "filetypes": ["pano"]
}
```

**Neovim** (`init.lua`, built-in `vim.lsp`):

```lua
vim.filetype.add({ extension = { pn = "pano" } })

vim.api.nvim_create_autocmd("FileType", {
  pattern = "pano",
  callback = function(ev)
    vim.lsp.start({
      name = "pano-lsp",
      cmd = { "/path/to/pano/bin/pano", "lsp" },
      root_dir = vim.fs.root(ev.buf, { "pano.toml", ".git" }),
    })
  end,
})
```

**Helix** (`~/.config/helix/languages.toml`):

```toml
[[language]]
name = "pano"
scope = "source.pano"
file-types = ["pn"]
roots = ["pano.toml", ".git"]
language-servers = ["pano-lsp"]

[language-server.pano-lsp]
command = "/path/to/pano/bin/pano"
args = ["lsp"]
```

### MCP Server (`pano mcp`)

`pano mcp` speaks stdio JSON-RPC 2.0 (protocol `2024-11-05`) and exposes four
tools: `pano_check`, `pano_ast`, `pano_fmt`, and `pano_version`.

Add it to any MCP-compatible client configuration (e.g., `mcp.json`):

```json
{
  "mcpServers": {
    "pano": {
      "command": "/path/to/pano/bin/pano",
      "args": ["mcp"]
    }
  }
}
```

---

## 5. Package Manifest & SHA-256 Lockfile Workflow (`pano pkg`)

`pano pkg` uses Pano's RFC 6234 SHA-256 implementation (`std/sha256.pn`) to
create manifests, compute digests, lock `.pn` directories, and detect tampering:

```sh
# 1. Create pano.toml in the current directory
./bin/pano pkg init my-service

# 2. Print the SHA-256 digest of a single file
./bin/pano pkg hash main.pn

# 3. Lock all .pn files in a directory into a JSON integrity lockfile
./bin/pano pkg lock . pano.lock.json

# 4. Verify every locked file matches its recorded SHA-256 digest (exit 1 on mismatch)
./bin/pano pkg verify pano.lock.json
```

---

## 6. Benchmarking Against `rustc` (`make bench`)

Run the reproducible microbenchmark comparing `pano` and `rustc` across static
checking, `-O0` builds, release builds, and `fib(30)` execution time:

```sh
make bench
```

`bin/pano-bench` compiles identical recursive `fib(30)` programs in Pano and
Rust, records median wall-clock times across multiple runs (11 runs for
`pano check`, 7 runs for the other steps), checks output parity, prints relative
speedups, and cleans up all temporary `/tmp/pano_bench_*` files on exit.
