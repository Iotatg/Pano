# Pano

[![CI](https://github.com/Iotatg/Pano/actions/workflows/ci.yml/badge.svg)](https://github.com/Iotatg/Pano/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Pano (`.pn`) is a self-hosted programming language written in pure Pano with
126 pure-English standard library modules, pre-compile static error checking,
and compact native C11 builds — zero Python runtime required.

## Layout

```text
compiler/   Self-hosted Pano compiler (17 pure .pn modules)
  token.pn        Token types and keyword table
  diagnostics.pn  Structured errors/warnings, JSON output, typo suggestions
  lexer.pn        Single-pass O(n) byte-array tokenizer (UTF-8 safe, \xHH/\uXXXX)
  ast.pn          AST summary helpers
  parser.pn       Recursive-descent parser (contextual `as`, slicing `[a:b]`)
  checker.pn      Pre-compile static checker (types, imports, cache, mutability, returns)
  codegen.pn      Header-free scalar C11 emitter + math externs for fast native builds
  codegen_full.pn Boxed PVal C11 emitter + module-mangled O(N) bundler
  runtime_c.pn    Self-contained C11/POSIX runtime (PVal, hashed PDict, slicing, TCP, fs)
  jsgen.pn        ES2020 JavaScript + WebGL2 HTML bundler (module-mangled O(N))
  web_runtime.pn  Embedded JS/WebGL2 browser runtime (generated from runtime/pano_web.js)
  vm.pn           AST evaluator fallback for `pano run` and `pano repl`
  fmt.pn          Smart string/comment-aware idempotent 4-space brace formatter
  mcp.pn          Native stdio JSON-RPC 2.0 MCP server (`pano mcp`)
  lsp.pn          Native stdio LSP 3.17 server (`pano lsp`)
  pkg_cli.pn      Built-in SHA-256 package manager (`pano pkg`)
  main.pn         Unified CLI entrypoint

bootstrap/  Verified Stage-2 C11 snapshot (`pano.c`) for zero-Python fresh builds
std/        126 pure-English standard library modules (100% .pn)
examples/   Runnable .pn programs (`hello.pn`, `fib.pn`, `kv_store_demo.pn`, `query_engine_demo.pn`, `http_server_demo.pn`, `task_cli_demo.pn`, `observability_demo.pn`, ...)
tests/      Pure-Pano test suites & benchmarks
docs/       Language spec, compiler architecture, and stdlib reference
bin/        Compiled native `pano` binary plus `pano-build`, `pano-test`, `pano-bench`
```

## Quick Start

```sh
# Fresh-clone bootstrap (gcc only, zero Python runtime)
make bootstrap

# Verify true Stage-2 self-hosting fixed point (Stage-1.c == Stage-2.c)
make selfhost

# Pre-compile static error checking (compact native binary)
./bin/pano check examples/fib.pn
./bin/pano check examples/errors_demo.pn --json

# Instant execution or interactive REPL (scalar fast path is native)
./bin/pano run examples/fib.pn
./bin/pano repl

# Fast header-free scalar native build (-O0) or release build (-O3 -march=native)
./bin/pano-build examples/fib.pn -o /tmp/fib
./bin/pano-build examples/fib.pn -o /tmp/fib-rel --release

# Format source files or inspect module exports
./bin/pano fmt examples/hello.pn
./bin/pano doc std/math.pn

# Run native stdio JSON-RPC 2.0 MCP server or LSP 3.17 language server
./bin/pano mcp
./bin/pano lsp

# Unified native build and test runner (static check + gcc + execute)
./bin/pano build examples/fib.pn -o /tmp/fib
./bin/pano test tests/test_v130.pn
./bin/pano test tests/

# WebGL2 3D: build a self-contained browser bundle or plain ES2020 JavaScript
./bin/pano web examples/webgl_cube.pn -o /tmp/webgl_cube.html
./bin/pano web examples/webgl_fire.pn -o /tmp/webgl_fire.html
./bin/pano web examples/webgl_swords.pn -o /tmp/webgl_swords.html
./bin/pano web examples/webgl_terrain.pn -o /tmp/webgl_terrain.html
./bin/pano web examples/webgl_instanced.pn -o /tmp/webgl_instanced.html
./bin/pano web examples/webgl_bloom.pn -o /tmp/webgl_bloom.html
./bin/pano web examples/webgl_ocean.pn -o /tmp/webgl_ocean.html
./bin/pano web examples/webgl_solar.pn -o /tmp/webgl_solar.html
./bin/pano web examples/webgl_shadows.pn -o /tmp/webgl_shadows.html
./bin/pano emit-js examples/webgl_cube.pn -o /tmp/webgl_cube.js

# Built-in SHA-256 package manifest & lockfile CLI
./bin/pano pkg init my-app
./bin/pano pkg lock . pano.lock.json
./bin/pano pkg verify pano.lock.json

# Run test suite and honest microbenchmark vs rustc
make test
make bench
```

## Status & Scope

- **True Stage-2/3 self-hosting verified:** fixed-point bit-for-bit identical
  via `make selfhost` (auto-runs Stage 3 on runtime/codegen changes), producing
  a standalone native binary ([`bin/pano`](bin/pano), ~728 KB) and updating
  [`bootstrap/pano.c`](bootstrap/pano.c) (~848 KB).
- **Zero Python runtime:** `make bootstrap` compiles `bootstrap/pano.c` directly
  with `gcc` and `-lm` — no Python runtime and no external repository required.
- **Language features across all 3 backends (C11, JS/WebGL2, VM):**
  array & UTF-8 string slicing (`[a:b]`, `[a:b:step]`, `[:b]`, `[a:]`, `[:]`,
  `[::-1]`, negative and clamped), negative indexing, native `match` statements
  (multi-value arms, arrow `=>`, wildcard `_`, `E308` exhaustiveness), `in` /
  `not in` membership operators (arrays, dicts, strings), contextual
  `import { a as b }` with collision-free module-scoped function mangling
  (`pf_m<id>_<name>`), `\xHH`/`\uXXXX` + surrogate-pair escapes,
  embedded-`\0`-safe strings, scientific floats, floor `div`/`%`,
  `try`/`catch`/`throw`, and collection methods (`.keys()`, `.values()`,
  `.sort()`, `.reverse()`, `.extend()`, `.remove()`, `.has()`).
- **Fast self-hosted compilation (`v2.8.0`):** `emit-full compiler/main.pn`
  runs in `~253 ms` (down from `626 ms`, 2.47× faster via O(N) chunked emitters
  and single-`malloc` `pn_join`), `pano check` in `~1.2 ms` (~16× faster than
  `rustc`), and `pano web webgl_swords.pn` in `~81 ms`.
- **Real OS & runtime primitives:** `try`/`catch`/`throw` (`setjmp`/`longjmp`),
  `i++`/`i--`, synchronous filesystem helpers (`read_bytes`/`write_bytes`/
  `list_dir`/`make_dir`/`fs_remove`/`fs_size`/`fs_is_dir`/`fs_copy`/`fs_rename`), line input and sleep
  (`stdin_line`/`sleep_ms`), **real POSIX IPv4 TCP sockets** (`tcp_listen`,
  `tcp_accept`, `tcp_connect`, `tcp_write`, `tcp_read`, `tcp_ready` (`poll()`),
  `tcp_set_timeout`, `tcp_bound_port`, `tcp_close`, `tcp_poll_many` exposed via [`std/net.pn`](std/net.pn)),
  process/OS helpers (`env_set`, `env_unset`, `cwd`, `chdir`, `getpid`, `mono_ns`),
  CSPRNG `/dev/urandom` (`random_bytes`, `random_int`), raw stdio (`stdin_bytes`,
  `stdout_raw`), and **`process_run`** (`popen` wrapper exposed via [`std/process.pn`](std/process.pn)).
- **126 pure-English stdlib modules:** Covering core containers (`ring`, `heap`,
  `graph`, `lru`, `ordered_map`, `trie`, `bloom`, `cache`, `events`, `fsm`),
  text/formats (`json`, `jsonrpc`, `yaml`, `xml`, `envfile`, `toml`, `base64`,
  `semver`, `diff`, `hex`, `markdown`, `table`, `regex`, `template`, `schema`,
  `search`, `json_patch`), security/crypto (`sha1`, `sha256`, `pbkdf2`, `jwt`, `totp`,
  `session`, `guard`, `safety`), web/networking (`http`, `http_client`,
  `middleware`, `cidr`, `rate`, `net`, `web`, `cookie`, `dns`, `mime`, `sse`, `websocket`, `zone`),
  concurrency/resilience (`backoff`, `policy`, `eventloop`, `concurrency`,
  `sync`, `raft_lite`), systems/OS/storage (`fs`, `io`, `env`, `config`, `cron`, `lifecycle`,
  `pipeline`, `process`, `proc_pool`, `temp`, `sql_mini`, `wal`, `path`, `time`,
  `date`, `color`, `metrics`, `pkg`), math/science/AI (`math`, `bigint`,
  `decimal`, `matrix`, `tensor`, `ai`, `physics`, `quantum`, `fft`, `dataframe`, `interval`), and
  testing/benchmarking (`assert`, `test`, `bench`).
- **Native MCP, LSP & pkg CLI:** `pano mcp` ([`compiler/mcp.pn`](compiler/mcp.pn)),
  `pano lsp` ([`compiler/lsp.pn`](compiler/lsp.pn)), and `pano pkg`
  ([`compiler/pkg_cli.pn`](compiler/pkg_cli.pn)) run directly inside the
  self-hosted native binary.
- **Runnable end-to-end demos:** [`examples/kv_store_demo.pn`](examples/kv_store_demo.pn)
  (append-only WAL key-value store with replay and compaction),
  [`examples/query_engine_demo.pn`](examples/query_engine_demo.pn) (in-memory
  relational query engine), [`examples/http_server_demo.pn`](examples/http_server_demo.pn)
  (loopback HTTP/1.1 router over POSIX TCP sockets),
  [`examples/task_cli_demo.pn`](examples/task_cli_demo.pn) (JSON-backed CLI task
  tracker), [`examples/observability_demo.pn`](examples/observability_demo.pn)
  (circuit-breaker health sweep with logs, tables, ANSI badges, and JSON telemetry),
  [`examples/sql_wal_demo.pn`](examples/sql_wal_demo.pn) (durable SQL + WAL
  recovery demo), and [`examples/auth_totp_demo.pn`](examples/auth_totp_demo.pn)
  (PBKDF2, TOTP, session, JWT, and lifecycle hooks).
- **Scope honesty:** [`std/os.pn`](std/os.pn) is a deterministic userspace
  microkernel model (not a bare-metal BIOS/UEFI bootloader), and
  [`std/concurrency.pn`](std/concurrency.pn) / [`std/sync.pn`](std/sync.pn) are
  deterministic state models rather than OS-threaded primitives.

## Documentation

- [`CHANGELOG.md`](CHANGELOG.md) — Release notes through `v5.2.0`
- [`docs/language.md`](docs/language.md) — Syntax, types, and static diagnostic codes (`E101`–`W403`)
- [`docs/architecture.md`](docs/architecture.md) — Self-hosting pipeline, compiler passes, dual C11 backends, and benchmark methodology vs `rustc`
- [`docs/stdlib.md`](docs/stdlib.md) — Reference table of all 126 pure-English `std/*.pn` modules

## License

[MIT License](LICENSE) © 2026 Iotatg
