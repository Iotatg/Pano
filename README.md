# Pano

Pano (`.pn`) is a fast, clean, self-hosted programming language written in pure
Pano with English-named standard libraries, instant pre-compile static error
checking, and compact native C11 builds.

## Layout

```text
compiler/   Self-hosted Pano compiler (100% .pn)
  token.pn        Token types and keyword table
  diagnostics.pn  Structured errors/warnings, JSON output, typo suggestions
  lexer.pn        Single-pass O(n) byte-array tokenizer (UTF-8 safe)
  ast.pn          AST summary helpers
  parser.pn       Recursive-descent parser
  checker.pn      Pre-compile static checker (types, scope, mutability, returns)
  codegen.pn      Minimal C11 emitter for fast native compilation
  vm.pn           Direct AST evaluator for instant `pano run`
  fmt.pn          Idempotent source formatter
  main.pn         Unified CLI entrypoint

std/        Standard library (100% English names, pure .pn)
  math.pn         Numeric constants and helpers
  text.pn         String helpers and casing transforms
  collections.pn  List/functional helpers
  path.pn         POSIX path manipulation
  fs.pn           Synchronous filesystem helpers
  guard.pn        Contracts, budgets, diffs, typed tool specs, redaction
  safety.pn       Capability checks, bounds guards, secret wrappers
  concurrency.pn  Bounded channels and lock state
  policy.pn       Circuit breakers, deadlines, retry policies
  os.pn           Deterministic userspace microkernel model
  sys.pn          Binary LE encoding, checksums, ELF64 magic
  test.pn         Lightweight assertion suite

examples/   Runnable .pn programs
tests/      100% pure-Pano test suites & benchmarks (`test_all.pn`, `test_compiler.pn`, `bench.pn`)
docs/       Language reference
bin/        Compiled native `pano` binary plus `pano-build`, `pano-test`, and `pano-bench`
```

## Quick Start

```sh
# Build / verify true Stage-2 self-hosting (zero Python, zero legacy repo!)
make selfhost
make build

# Pre-compile static error checking (native 258 KB binary, ~1 ms cold)
./bin/pano check examples/fib.pn
./bin/pano check examples/errors_demo.pn --json

# Instant execution without calling gcc
./bin/pano run examples/fib.pn

# Fast native compile (-O0) or optimized release compile (-O3)
./bin/pano-build examples/fib.pn -o /tmp/fib
./bin/pano-build examples/fib.pn -o /tmp/fib-rel --release

# Format source files
./bin/pano fmt examples/hello.pn

# Run tests and honest benchmark vs rustc (zero Python, zero legacy repo)
make test
make bench
```

## Status & Scope

- **True Stage-2 self-hosting verified:** `Stage-1.c == Stage-2.c` bit-for-bit
  identical via `make selfhost`, producing a standalone native binary (`bin/pano`).
- **Zero `.py` files & zero external bootstrap dependency:** `make bootstrap`
  compiles the verified `bootstrap/pano.c` snapshot with just `gcc` — no Python,
  no external repository required.
- **Native language features:** `try`/`catch`/`throw` (`setjmp`/`longjmp`),
  `i++`/`i--`, `std/fs.pn` (`read_bytes`/`write_bytes`/`list_dir`/`make_dir`),
  `pano doc <file.pn>`, `pano check --batch`, pure-Pano `std/json.pn`,
  `std/crypto.pn`, `std/http.pn`, `std/guard.pn`, `std/os.pn`, and `std/sys.pn`.
- Every module, symbol, and diagnostic uses standard English naming (like Rust
  and Python).
- `std/os.pn` is a deterministic userspace microkernel model, not a bare-metal
  x86 BIOS/UEFI bootloader.
- See [`docs/language.md`](docs/language.md) for syntax, types, and error codes.

## License

[MIT License](LICENSE) © 2026 Iotatg
