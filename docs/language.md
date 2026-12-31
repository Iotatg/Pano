# Pano Language Specification

File extension: `.pn`

## 1. Bindings and Types

- Immutable binding: `let name: int = 42` or `const name = "pano"`
- Mutable binding: `var count: int = 0`
- Core types: `int`, `float`, `string`, `bool`, `null`, `array`, `dict`, `any`
- Integer floor division: `a div b` (because `//` starts a line comment)
- Logical operators: `and`, `or`, `not` (also `&&`, `||`, `!`)
- Membership operators: `item in container`, `item not in container` (arrays, dicts, strings)

## 2. Control Flow

- `if cond { ... } else if cond { ... } else { ... }`
- `while cond { ... }`
- `for item in iterable { ... }`
- `match expr { 1, 2 { ... } 3 => stmt _ { ... } }` (eval-once subject; wildcard `_` enables `E308` exhaustiveness)
- `try { ... } catch err { ... } finally { ... }`, `throw expr` (`catch` optional; `finally` runs on return/break/continue/rethrow)
- `break`, `continue`, `return [expr]`

## 2.5 Indexing, Slicing & Imports

- Negative indexing on arrays and UTF-8 strings: `xs[-1]`, `s[-2]`
- Slicing (positive or negative bounds & step): `xs[1:4]`, `xs[:3]`, `xs[2:]`, `xs[:]`, `xs[::2]`, `s[::-1]`
- Contextual module import aliases (collision-free across modules): `import { parse as parse_json } from "./std/json"`
- String escapes: `\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\xHH`, `\uXXXX` (including UTF-16 surrogate pairs)

## 3. Functions and Structs

```pano
fn fib(n: int) -> int {
    if n <= 1 { return n }
    return fib(n - 1) + fib(n - 2)
}

struct Point {
    x: int
    y: int
}

enum HttpStatus {
    Ok = 200,
    Created,        // 201
    NotFound = 404
}
```

## 4. Static Diagnostics (Pre-Compile)

Pano checks every program before emitting code or running:

| Code | Meaning |
|---|---|
| `E101` | Unterminated string literal |
| `E102` | Unterminated block comment |
| `E103` | Unexpected character |
| `E201` | Unexpected token / syntax error |
| `E202` | Missing delimiter (`(`, `)`, `{`, `}`, `[`, `]`) |
| `E203` | Invalid assignment target |
| `E301` | Undefined variable or function (with edit-distance suggestion) |
| `E302` | Duplicate declaration in scope |
| `E303` | Reassignment to immutable `let`/`const` binding |
| `E304` | Type mismatch (binding, assignment, condition, operand) |
| `E305` | Wrong function argument count |
| `E306` | Argument type mismatch |
| `E307` | Return type mismatch |
| `E308` | Missing return path in typed function |
| `E309` | Division/modulo by constant zero |
| `E310` | `return` outside function / `break`/`continue` outside loop |
| `E311` | Calling a non-callable value |
| `E312` | Duplicate field in a `struct` declaration |
| `W401` | Unreachable code after terminating statement |
| `W402` | Unused local variable (prefix with `_` to silence) |
| `W403` | Variable shadows outer binding |

Pass `--strict` to fail on warnings and `--json` for machine-readable output.
