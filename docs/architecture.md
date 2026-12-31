# Pano Compiler Architecture

Pano is a self-hosted language whose compiler lives in [`compiler/`](../compiler)
and compiles itself to a standalone native binary (`bin/pano`) with zero Python
runtime.

## 1. Self-Hosting Pipeline & Fixed Point

Pano verifies a true three-stage self-hosting fixed point via [`Makefile`](../Makefile):

```mermaid
flowchart LR
    S0["Stage-0: bootstrap/pano.c"] -->|"gcc -O2 -pipe -lm"| B0["bin/pano (Stage-0 binary)"]
    B0 -->|"emit-full compiler/main.pn"| S1["pano-s1.c (Stage-1 C)"]
    S1 -->|"gcc -O2 -pipe -lm"| B1["pano-s1 (Stage-1 binary)"]
    B1 -->|"emit-full compiler/main.pn"| S2["pano-s2.c (Stage-2 C)"]
    S1 -.->|"diff -u (bit-for-bit ==)"| S2
    S2 -->|"gcc -O2 -pipe -lm"| OUT["bin/pano + bootstrap/pano.c"]
```

- **Stage-0 (`make bootstrap`):** Compiles the checked-in C11 snapshot
  [`bootstrap/pano.c`](../bootstrap/pano.c) with `gcc -O2 -pipe bootstrap/pano.c -lm -o bin/pano`.
  Requires only `gcc` and libc/libm — zero Python runtime and no external repository.
- **Stage-1 (`make selfhost`):** Runs `./bin/pano emit-full compiler/main.pn -o /tmp/pano-s1.c`
  and compiles it with `gcc -O2 -pipe /tmp/pano-s1.c -lm -o /tmp/pano-s1`.
- **Stage-2 (`make selfhost`):** Runs `/tmp/pano-s1 emit-full compiler/main.pn -o /tmp/pano-s2.c`.
- **Fixed-point verification:** Runs `diff -u /tmp/pano-s1.c /tmp/pano-s2.c`.
  Any non-empty diff fails the build. When identical, Stage-2 C is compiled into
  `bin/pano` and copied back to `bootstrap/pano.c`.

GitHub Actions ([`.github/workflows/ci.yml`](../.github/workflows/ci.yml)) runs
`make bootstrap`, `make selfhost`, and `make test` on every push and pull request
to `main`.

## 2. Modular Compiler Passes (`compiler/*.pn`)

All 12 compiler modules are written in pure Pano:

| Module | Pass / Role | Key Exports |
|---|---|---|
| [`compiler/token.pn`](../compiler/token.pn) | Token constructor and length-dispatched keyword table | `make_token`, `is_keyword` |
| [`compiler/diagnostics.pn`](../compiler/diagnostics.pn) | Lazy error/warning collector, human and JSON formatters, edit-distance typo suggestions | `make_context`, `report_error`, `report_warning`, `edit_distance`, `suggest_identifier`, `format_human`, `format_json` |
| [`compiler/lexer.pn`](../compiler/lexer.pn) | Single-pass `O(n)` byte-array tokenizer (UTF-8 safe via `utf8_bytes`/`utf8_string`) | `tokenize` |
| [`compiler/ast.pn`](../compiler/ast.pn) | AST summary printer for `pano ast` and `pano explain` | `summarize_program` |
| [`compiler/parser.pn`](../compiler/parser.pn) | Recursive-descent parser producing plain dictionary AST nodes | `parse` |
| [`compiler/checker.pn`](../compiler/checker.pn) | Pre-compile static analyzer (scopes, mutability, types, arity, return paths, div-by-zero, unreachable code, unused locals, shadowing) | `check` |
| [`compiler/codegen.pn`](../compiler/codegen.pn) | Header-free scalar C11 emitter and conservative fast-path eligibility analyzer | `emit_c`, `can_emit_fast` |
| [`compiler/codegen_full.pn`](../compiler/codegen_full.pn) | Recursive `.pn` module bundler and boxed `PVal` C11 emitter for `pano emit-full` | `emit_full_bundle` |
| [`compiler/runtime_c.pn`](../compiler/runtime_c.pn) | Self-contained C11/POSIX runtime header embedded into `emit-full` output | `runtime_c_header` |
| [`compiler/vm.pn`](../compiler/vm.pn) | Direct AST evaluator fallback for `pano run` (non-scalar programs) | `execute` |
| [`compiler/fmt.pn`](../compiler/fmt.pn) | Idempotent source formatter (trims trailing whitespace, collapses blank runs) | `format_source` |
| [`compiler/main.pn`](../compiler/main.pn) | Unified CLI entrypoint (`check`, `lint`, `verify`, `explain`, `run`, `emit-c`, `emit-full`, `ast`, `doc`, `fmt`, `lex`, `syntax`, `doctor`, `version`) | CLI dispatch |

### Static Checking Before Codegen

Every compilation path (`check`, `lint`, `verify`, `emit-c`, `run`) runs
`tokenize` → `parse` → `check` before executing or emitting code. Source lines
in `diagnostics.pn` are split lazily only when at least one diagnostic is
formatted, avoiding allocation on clean files. See
[`docs/language.md`](language.md) for the full diagnostic code table (`E101`–`E311`, `W401`–`W403`).

`pano check --batch <files...>` checks multiple files inside a single native
process to avoid repeated process startup overhead.

## 3. Dual C11 Backends: Scalar Fast Path vs `PVal` Full Runtime

Pano intentionally separates fast single-file scalar compilation from the full
language runtime:

| Aspect | Scalar Fast Path ([`codegen.pn`](../compiler/codegen.pn)) | Full Runtime ([`codegen_full.pn`](../compiler/codegen_full.pn) + [`runtime_c.pn`](../compiler/runtime_c.pn)) |
|---|---|---|
| Invoked by | `pano emit-c`; eligible single-file programs in `pano run`, `pano build`, `pano test`, and [`bin/pano-build`](../bin/pano-build) | `pano emit-full`, `make selfhost`, and non-scalar programs in `pano build`/`pano test`/`pano run` (fallback) |
| C headers | None (header-free) | `#define _POSIX_C_SOURCE 200809L` + standard C11 & POSIX headers |
| External declarations | Emits only the `extern` libc symbols actually referenced (`puts`, `printf`, `llabs`, `exit`, `strlen`, `strcmp`, `malloc`, `memcpy`, `realloc`) | Links libc and `libm` (`-lm`) |
| Value representation | Unboxed C types (`long long`, `double`, `int`, `const char*`) and simple integer dynamic arrays (`PanoArr`) | Tagged union `PVal` (`PN_NULL`, `PN_BOOL`, `PN_INT`, `PN_FLOAT`, `PN_STR`, `PN_LIST`, `PN_DICT`) |
| Multi-file imports | Single file only | Depth-first recursive bundler resolving relative `.pn` imports (deduplicated) |
| Error handling | Aborts on static error before emitting C | `setjmp`/`longjmp` exception stack (`pn_try_stack[128]`) for `try`/`catch`/`throw` |
| OS & I/O primitives | `print` and basic scalar/array operations | Filesystem (`read_file`, `write_file`, `append_file`, `read_bytes`, `write_bytes`, `list_dir`, `make_dir`), env vars, POSIX IPv4 TCP sockets (`tcp_listen`, `tcp_accept`, `tcp_connect`, `tcp_write`, `tcp_read`, `tcp_close`), `process_run` (`popen`) |
| Best suited for | Tight numeric benchmarks and small single-file CLI binaries with fast `gcc` builds | Multi-module applications, the standard library, and compiling Pano itself |

### Current Runtime Notes

- `tcp_listen`, `tcp_accept`, `tcp_connect`, `tcp_write`, `tcp_read`, and
  `tcp_close` wrap real POSIX `AF_INET` / `SOCK_STREAM` sockets (`sys/socket.h`,
  `netinet/in.h`, `arpa/inet.h`). `tcp_listen` uses a backlog of `16`, and
  `tcp_read` clamps a single `recv` buffer between `4096` (default when `<= 0`)
  and `65536` bytes.
- `process_run` wraps `popen(cmd, "r")` and returns a dict with `code` (exit
  status from `pclose`) and `stdout` (captured output string).
- `now()` reads `CLOCK_REALTIME` in seconds as a `double`.
- `can_emit_fast` conservatively decides whether a single-file program fits
  the unboxed scalar subset (exact scalar types, scalar user functions, `print`,
  `len` on strings, `abs`, `int`, `float`, `range` loops). Eligible programs in
  `pano run`, `pano build`, and `pano test` compile through the scalar C11
  backend (`gcc -O0 -pipe`), so `pano run examples/fib.pn` executes natively in
  tens of milliseconds total instead of seconds in the tree-walking interpreter.
- [`compiler/vm.pn`](../compiler/vm.pn) remains as the semantics-preserving
  fallback for programs that use arrays, dicts, structs, imports, exceptions,
  or other runtime features.

## 4. Benchmark Methodology (`make bench` / `bin/pano-bench`)

[`bin/pano-bench`](../bin/pano-bench) runs a reproducible, automated comparison
against `rustc` on the recursive Fibonacci workload ([`examples/fib.pn`](../examples/fib.pn)):

```pano
fn fib(n: int) -> int {
    if n <= 1 { return n }
    return fib(n - 1) + fib(n - 2)
}

let answer: int = fib(30)
print(answer)
```

An equivalent `i64` Rust program is generated in a temporary file. Wall-clock
duration is measured with `date +%s%N`, converted to milliseconds, and summarized
by **median**:

1. **Check:** `bin/pano check examples/fib.pn` (11 runs) vs `rustc --emit=metadata` (7 runs).
2. **Debug build (`-O0`):** `bin/pano-build examples/fib.pn -o ...` (`-O0 -pipe`, 7 runs) vs `rustc` (7 runs).
3. **Release build:** `bin/pano-build examples/fib.pn -o ... --release` (`-O3 -march=native -pipe`, 7 runs) vs `rustc -O` (7 runs).
4. **Runtime:** Compiled `fib(30)` release binaries (7 runs each), checking that stdout matches identically (`832040`).

### Honest Caveats

- `fib(30)` is a narrow microbenchmark measuring compiler startup and recursive
  scalar function call overhead; it does not represent real-world multi-module
  applications.
- `pano-build` achieves fast compile times primarily because `codegen.pn` emits
  header-free C11 for the scalar subset. `rustc` performs substantially more
  analysis (borrow checking, lifetime checking, trait resolution, macro expansion,
  and full LLVM optimization).
- `pano-build --release` passes `-O3 -march=native`, whereas `rustc -O` uses the
  default target CPU without `-C target-cpu=native`.
- Pano's static checker catches common scope, mutability, type, arity, and
  return-path bugs, but it does **not** provide Rust's ownership or borrow-safety
  guarantees.
- Run `make bench` on your own hardware to observe current numbers rather than
  relying on static figures.


## JavaScript and WebGL2 backend

`compiler/jsgen.pn` translates checked Pano ASTs to ES2020 JavaScript:
`emit_js_bundle` prepends the browser/runtime prelude from
`runtime/pano_web.js` (embedded into `compiler/web_runtime.pn` by
`tools/embed_web_runtime.js`), while `emit_web_bundle` wraps it in a
self-contained HTML page with a WebGL2 canvas and HUD. The checker annotates
statically float divisions and compound `/=` assignments with `div_float` so
the JS backend emits `__pano.fdiv` instead of integer floor division, and string
escaping neutralizes `</` and `<!` sequences inside inline `<script>` tags.

`runtime/pano_web.js` resolves attribute handles through `G.attribs`, disables
stale enabled vertex attribute arrays when switching shader programs, exposes
blending/depth-mask/dynamic-buffer/error builtins, and hooks `window` error
events into `#pano-error`.

`std/webgl.pn` exposes GL constants (including blend factors, winding, and
`GL_DYNAMIC_DRAW`) and `std/gl3d.pn` provides pure-Pano vec3, mat4, procedural
meshes (cube, plane, sphere, torus), Phong shaders with inverse-transpose normal
matrices, additive Fresnel glow shaders, and dynamic fire/ember particle
helpers. Browser input and animation are bridged through the runtime's
`webgl_animate` requestAnimationFrame loop.
