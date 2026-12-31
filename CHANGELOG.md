# Changelog

All notable changes to Pano are documented in this file.
Format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [6.0.0] - 2026-12-31

### Added
- **Real-time WebGL2 24-bit depth shadow mapping (`runtime/pano_web.js`,
  `compiler/web_runtime.pn`, `compiler/checker.pn`, `std/gl3d.pn`):**
  - Added native `webgl_texture_depth(w, h)` (`DEPTH_COMPONENT24` / `UNSIGNED_INT`)
    and `webgl_framebuffer_depth(tex)` (depth-only FBO with color draw/read disabled).
  - Added `m4_ortho`, `shadow_depth_vertex_src`, `shadow_depth_fragment_src`,
    `shadow_lit_vertex_src`, `shadow_lit_fragment_src` (3×3 PCF soft shadows with
    slope-scaled bias and frustum guard), `shadow_init`, `shadow_begin`,
    `shadow_cast`, `shadow_end`, and `shadow_draw` in `std/gl3d.pn`.
- **Showcase (`examples/webgl_shadows.pn`):** sunlit courtyard with sweeping
  1024×1024 3×3 PCF soft shadows across floor slab, pedestal, pillar, spinning
  gold torus, cyan sphere, and orbiting green cube.
- **Tests:** `m4_ortho` assertions in `tests/test_webgl.pn` and headless Chrome
  WebGL2 shadow-map check (`glErr=0`) in `bin/pano-test`.

## [5.5.0] - 2026-12-31

### Added
- **Compound `%=` modulo assignment across all backends** (`lexer.pn`,
  `parser.pn`, `codegen.pn`, `codegen_full.pn`, `vm.pn`; `jsgen.pn` already
  supported it): works on variables, array indices, and dict fields/brackets
  with Pano floor-modulo semantics (including scalar C11 `pano_imod` fast path).
- **Static `E301` check for missing imported symbols (`compiler/checker.pn`):**
  rejects `import { missing } from "./mod"` before compile with edit-distance
  typo suggestions (`did you mean '...'?`).
- **Tests:** `tests/test_v550.pn` and `%=` / missing-import checks in
  `bin/pano-test`.

## [5.4.0] - 2026-12-31

### Added
- **`enum` declarations across all 3 backends (`compiler/parser.pn`):**
  supports auto-increment integer variants, explicit positive/negative integer
  and string values (`enum Status { Ok = 200, Created, NotFound = 404 }`),
  duplicate variant `E302` checking, `export enum`, `match`, `in`/`not in`,
  and `.keys()` / `.values()` / `.has()` by lowering cleanly to immutable
  dict namespaces.
- **Tests:** `tests/test_v540.pn` and 3-backend `enum` parity check in
  `bin/pano-test`.
- **Docs:** updated `docs/language.md` with `try / catch / finally` and `enum`
  syntax.

## [5.3.0] - 2026-12-31

### Added
- **Native `try / catch / finally` across all 3 backends** (`parser.pn`,
  `checker.pn`, `codegen_full.pn`, `jsgen.pn`, `vm.pn`): supports optional
  `catch` (`try { ... } finally { ... }`), rethrow on uncaught exception or
  throw inside `catch`, LIFO `finally` unwinding on `return` / `break` /
  `continue`, `finally` return override, and `E308` exhaustive return-path
  analysis for `try/catch/finally`.
- **Tests:** `tests/test_v530.pn` and 3-backend `try/catch/finally` parity
  check in `bin/pano-test`.

### Fixed
- **`pn_try_stack` leak on `break`/`continue` inside `try` (`codegen_full.pn`):**
  tracked per-frame `loop_depth` so loop exits unwind only enclosing `try`
  frames belonging to that loop (verified with 200 iterations, exceeding the
  128-slot stack limit).
- **Empty `catch` / `try ... finally` exception swallowing:** `checker.pn`,
  `codegen_full.pn`, `jsgen.pn`, and `vm.pn` now distinguish `has_catch` so
  `try { ... } finally { ... }` rethrows and empty `catch e {}` catches.

## [5.2.0] - 2026-12-31

### Fixed
- **`pano fmt` stdout trailing newline (`compiler/main.pn`):** switched
  `print(formatted)` to `stdout_raw(formatted)` so piped output matches
  `--write` byte-for-byte without adding an extra blank line.

### Docs
- Synced `docs/language.md` with native `match` statements (multi-value arms,
  arrow `=>`, wildcard `_`, `E308` exhaustiveness) and `in` / `not in`
  membership operators.
- Synced `README.md` with stepped slicing, `match`, `in`/`not in`, and
  changelog link through `v5.2.0`.

## [5.1.0] - 2026-12-31

### Added
- **`in` and `not in` membership operators across all 3 backends**
  (`parser.pn`, `checker.pn`, `codegen_full.pn`, `jsgen.pn`, `vm.pn`): works on
  arrays, dicts, and strings with natural comparison precedence
  (`15 + 5 in nums`), returning `bool`.
- **Tests:** `tests/test_v510.pn` and 3-backend membership parity check in
  `bin/pano-test`.

## [5.0.0] - 2026-12-31

### Added
- **Cook-Torrance PBR metallic-roughness pipeline (`std/gl3d.pn`):** added
  `mesh_ring(inner_r, outer_r, segs)` (double-sided planetary annulus),
  `pbr_vertex_src`, `pbr_fragment_src` (GGX NDF, Schlick-GGX Smith geometry,
  Fresnel-Schlick, hemisphere ambient, emissive HDR), `pbr_init`, and
  `pbr_draw`.
- **Showcase (`examples/webgl_solar.pn`):** PBR solar system with emissive Sun,
  Earth+Moon, Mars, ringed Saturn, gold probe satellite, and 2-pass ACES bloom,
  verified in headless Chrome (`glErr=0`).

## [4.7.0] - 2026-12-31

### Added
- **Native `match` statement across all 3 backends** (`parser.pn`,
  `checker.pn`, `codegen_full.pn`, `jsgen.pn`, `vm.pn`): supports multi-value
  arms (`200, 201 { ... }`), single-statement arrow arms (`404 => ...`),
  wildcard `_` arms, single evaluation of the subject expression, and
  exhaustive `E308` return-path analysis when a `_` arm is present.
- **Tests:** `tests/test_v470.pn` and 3-backend `match` parity check in
  `bin/pano-test`.

## [4.6.0] - 2026-12-31

### Added
- **`std/math.pn`:** adds `TAU`, `deg_to_rad`, `rad_to_deg`, `lerp`, `sign`,
  and `is_close`.
- **`std/ppm.pn`:** adds `ppm_grayscale`, `ppm_flip_v`, and binary
  `ppm_encode_p6_bytes`.
- **Tests:** `tests/test_v460.pn` (**100/100 checks** in `bin/pano-test`!).

## [4.5.0] - 2026-12-31

### Added
- **`std/color.pn`:** adds `color_blue`, `color_magenta`, 24-bit TrueColor
  `color_rgb` / `color_bg_rgb` (clamped `0..255`), and `color_hex_to_rgb`.
- **`std/noise.pn`:** adds `fbm3d` and cellular `worley_noise2d`.
- **Tests:** `tests/test_v450.pn`.

## [4.4.0] - 2026-12-31

### Fixed
- **`std/ini.pn`:** normalizes CRLF/CR, supports inline `;`/`#` comments after
  `[section]` headers, resets section on `[]`, and uses O(N) chunked value
  parsing.

### Added
- **`std/envfile.pn`:** adds `envfile_interpolate(env_map)` for `${VAR}`
  expansion, uses O(N) chunked double-quote parsing, and slices single-quoted
  values.
- **Tests:** `tests/test_v440.pn`.

## [4.3.0] - 2026-12-31

### Added
- **`std/template.pn`:** adds `{{#each items}}...{{/each}}` loops (with
  `{{this}}`, `{{@index}}`, and dict-field bindings), switches rendering to O(N)
  chunked joining, and uses native slicing.
- **`std/url.pn`:** converts `percent_encode` to O(N) chunked joining.
- **Tests:** `tests/test_v430.pn`.

## [4.2.0] - 2026-12-31

### Added
- **`std/cidr.pn`:** adds `cidr_overlaps(a, b)` and RFC 1918/loopback
  `cidr_is_private(ip)`.
- **`std/date.pn`:** adds zero-padded `date_format_iso(d)` and
  `date_is_weekend(d)`.
- **Tests:** `tests/test_v420.pn`.

## [4.1.0] - 2026-12-31

### Fixed
- **`std/path.pn`:** `extname` now uses the **last** dot (`archive.tar.gz` →
  `.gz` instead of `.tar.gz`), and adds `stem(path)` and `is_subpath(child, parent)`.
- **`std/text.pn`:** `repeat_text` uses O(N) chunked joining, `pad_left`/
  `pad_right` trim multi-character fills to exact width, and `reverse_text`
  delegates to stepped UTF-8 slicing (`text[::-1]`).

### Docs
- **`docs/language.md`:** documented negative indexing, stepped slicing,
  `try`/`catch`/`throw`, `import { a as b }`, and `\xHH`/`\uXXXX` escapes.
- **Tests:** `tests/test_v410.pn`.

## [4.0.0] - 2026-12-31

### Added
- **Stepped array & UTF-8 string slicing (`arr[a:b:step]`, `s[::-1]`,
  `arr[::2]`) across all 3 backends** (`parser.pn`, `checker.pn`,
  `runtime_c.pn`, `codegen_full.pn`, `jsgen.pn`, `runtime/pano_web.js`,
  `vm.pn`), supporting positive/negative strides, zero-step error throwing, and
  code-point-accurate UTF-8 reversal.
- **Tests:** `tests/test_v400.pn` and expanded 3-backend slicing parity check
  in `bin/pano-test`.

### Fixed
- **C11 string escaping bug (`compiler/codegen_full.pn`):** `c_str_escape` now
  emits fixed 3-digit octal escapes (`\000`, `\NNN`) instead of `\xHH` / `\0`,
  preventing C11 compilers from greedily merging a non-ASCII UTF-8 byte escape
  with following ASCII hex/digit characters (e.g., `"\u03b1a"` or `"\00"`).

## [3.9.0] - 2026-12-31

### Added
- **`std/cookie.pn`:** adds `cookie_parse_header` (using slice splitting) and
  validated `domain` support in `cookie_format_set`.
- **`std/hex.pn`:** adds `hex_encode_str`/`hex_decode_str` and converts
  `hex_encode` and `hex_to_ascii_safe` to O(N) chunked joining.
- **Tests:** `tests/test_v390.pn`.

## [3.8.0] - 2026-12-31

### Added
- **`std/ring.pn`:** adds `ring_peek`, `ring_clear`, and circular
  `ring_push_overwrite`.
- **`std/rate.pn`:** adds `bucket_wait_sec` (returns wait time, `0.0` if ready,
  or `-1.0` if unreachable) and `bucket_reset`.
- **Tests:** `tests/test_v380.pn`.

## [3.7.0] - 2026-12-31

### Added
- **`std/bloom.pn`:** adds `bloom_clear`, `bloom_popcount` (Kernighan bit
  count), `bloom_fill_ratio`, and `bloom_union`.
- **`std/ordered_map.pn`:** adds `omap_len`, `omap_has`, and `omap_remove`, and
  simplifies `omap_keys` with slicing (`m["keys"][:]`).
- **Tests:** `tests/test_v370.pn`.

## [3.6.0] - 2026-12-31

### Added
- **`std/uuid.pn`:** adds CSPRNG `uuid_v4()` backed by `/dev/urandom`
  (`random_bytes(16)`), enforcing RFC 4122 version 4 and variant bits.
- **Tests:** `tests/test_v360.pn`.

### Fixed
- **`std/uuid.pn`:** `is_uuid` now strictly validates hex digits (previously
  only checked length and hyphens).
- **`std/base64.pn`:** converted `encode_bytes` to O(N) chunked joining and
  stripped ASCII whitespace (`\r`, `\n`, space) in `decode_bytes`.
- **`std/diff.pn`:** simplified `diff_split_lines` trailing-empty trim with
  `parts[:-1]`.

## [3.5.0] - 2026-12-31

### Fixed
- **`std/semver.pn`:** fixed SemVer caret rules for `0.y.z` and `0.0.z`, added
  `+build` metadata stripping in `parse_version`, added space-separated compound
  range checks (`>=1.2.0 <2.0.0`), and added `bump_minor` and `bump_major`.

### Added
- **`std/stats.pn`:** switched `stats_sorted` to native C `qsort`
  (`out.sort()`), and added `stats_covariance` and `stats_corr` (Pearson r).
- **Tests:** `tests/test_v350.pn`.

## [3.4.0] - 2026-12-31

### Changed
- **O(1) hash + doubly-linked `std/lru.pn`:** upgrades `lru_get`, `lru_put`,
  and `lru_has` from O(cap) list scans/shifts to O(1) dict + linked-list ops
  (with `null` sentinels supporting `""`, `0`, and `false` keys), and adds
  `lru_remove`, `lru_clear`, and `lru_keys`.
- **`std/trie.pn`:** adds `trie_count(t)` and branch-pruning
  `trie_remove(t, word)`, and uses native C `qsort` (`keys().sort()`) in
  `trie_sorted_chars`.
- **Tests:** `tests/test_v340.pn`.

## [3.3.0] - 2026-12-31

### Added
- **`std/matrix.pn`:** adds `mat_sub`, `mat_scale`, `det3`, `trace`,
  Gauss-Jordan `mat_inv` (with partial pivoting & singular check), and shape
  validation in `mat_add`/`mat_mul`.
- **`std/heap.pn`:** adds `heap_peek`, `heap_len`, `set_diff`, `set_remove`,
  `set_values`, and rewrites `deque_push_front`/`deque_pop_front` using slice &
  concat fast paths (`[val] + data`, `data[1:]`).
- **Tests:** `tests/test_v330.pn`.

## [3.2.0] - 2026-12-31

### Added
- **`std/graph.pn`:** added iterative `graph_dfs(g, start)`,
  `graph_has_cycle(g)` (directed Kahn's + undirected parent-DFS incl. self-loops),
  and `graph_components(g)`, plus in-place `rev.reverse()` in
  `graph_shortest_path`.
- **`std/zone.pn`:** converted TXT unquote/escape helpers to O(N) chunked
  joining.
- **Tests:** `tests/test_v320.pn`.

## [3.1.0] - 2026-12-31

### Added
- **Complete RFC 6902 ops in `std/json_patch.pn`:** adds `copy` and `move`
  (including self-move no-op and descendant-prefix cycle rejection).
- **`std/bigint.pn`:** adds binary exponentiation `big_pow(base, exp)` and uses
  in-place `rev.reverse()` in `big_add_mag`.
- **Tests:** `tests/test_v310.pn`.

### Performance
- **Single-malloc `pn_utf8_string` (`compiler/runtime_c.pn`)** and slicing
  `raw[start:end]` in `compiler/lexer.pn`'s `slice_ascii`, cutting lexer
  allocations in half.

## [3.0.0] - 2026-12-31

### Added
- **WebGL2 Gerstner ocean shader & grid mesh (`std/gl3d.pn`):** added
  `mesh_grid(size, segs)`, `water_vertex_src`, `water_fragment_src`,
  `water_init`, and `water_draw` (4 directional Gerstner waves with analytical
  normals, Schlick Fresnel sky reflection, subsurface crest glow, foam, sun
  glints, and horizon fog).
- **Showcase (`examples/webgl_ocean.pn`):** animated sunset ocean, rocky
  island lighthouse with glowing beacon, bobbing buoy, and 2-pass ACES bloom
  post-processing, verified in headless Chrome (`glErr=0`).

## [2.12.0] - 2026-12-31

### Added
- **`std/csv.pn`:** adds `parse_csv_dicts(source)` and
  `stringify_csv_dicts(headers, items)`, and converts quoted field parsing to
  O(N) chunked joining.
- **`std/interval.pn`:** adds `iv_contains(iv, point)` and
  `iv_intersect(a, b)`.
- **Tests:** `tests/test_v2120.pn`.

## [2.11.0] - 2026-12-31

### Added
- **`std/fft.pn`:** precomputes per-stage twiddle factor tables (`O(N)` trig
  calls instead of `O(N log N)`) and adds `fft_real(values)` and
  `fft_power_spectrum(spectrum)`.
- **`std/websocket.pn`:** adds `ws_text_frame(text, mask_key)`,
  `ws_close_frame(code, reason, mask_key)`, and `ws_decode_text(frame)`.
- **`std/dataframe.pn`:** adds null-safe `df_min(df, col)`, `df_max(df, col)`,
  and `df_sort_by(df, col, desc)` (nulls sorted last).
- **Tests:** `tests/test_v2110.pn`.

## [2.10.0] - 2026-12-31

### Changed
- **Documentation sync (`README.md`, `docs/architecture.md`):** updated compiler
  module inventory to all 17 pure-Pano modules, added `webgl_bloom.pn`, slicing,
  module-scoped function mangling, Stage-3 auto-verification, and verified
  `v2.8.0` benchmark numbers (`emit-full compiler/main.pn` `253.10 ms`,
  `pano check` `1.20 ms` / 16.1× faster than `rustc`).

## [2.9.0] - 2026-12-31

### Added
- **`std/regex.pn`:** added `regex_find_all(pattern, text)` and
  `regex_split(pattern, text)`, and converted `regex_replace_all` to O(N) chunked
  joining.
- **Tests:** `tests/test_v290.pn`.

### Fixed
- **`std/xml.pn`:** `xml_unescape` now decodes full Unicode numeric entities
  (BMP & astral code points such as `&#x03b1;`, `&#8364;`, `&#128512;`,
  `&#x1F600;`) while rejecting null/surrogate entities, and builds output in O(N)
  via chunked joining.

## [2.8.0] - 2026-12-31

### Performance
- **O(N) string building in `runtime_c_header()`, `emit_full_bundle()`,
  `c_str_escape()`, and `emit_js_program()`:** replaces thousands of quadratic
  `s = s + ...` reallocations with chunk arrays joined once via `join("")`.
- **Single-malloc `pn_join` fast path** for all-string lists (exact pre-sized
  allocation, zero `PBuf` reallocs) and `pn_list_new_cap` exact-capacity list
  concat (`PN_LIST + PN_LIST`) and slicing.
- **`static inline`** hot-path arithmetic/comparison helpers (`pn_sub`,
  `pn_mul`, `pn_neg`, `pn_cmp`).

## [2.7.0] - 2026-12-31

### Added
- **Collision-free module-scoped function mangling (`compiler/codegen_full.pn`,
  `compiler/jsgen.pn`):** imported modules now emit uniquely prefixed symbols
  (`pf_m<id>_<name>`) while entry-module functions stay unprefixed (`pf_<name>`
  for WebGL `webgl_animate` callbacks). Two modules exporting the same function
  name (e.g., `parse`) or sharing private helper names can now be imported
  together with `import { parse as ... }` in both C11 and JS/WebGL2 backends.

## [2.6.0] - 2026-12-31

### Added
- **Array & UTF-8 string slicing (`arr[a:b]`, `s[a:b]`, `[:b]`, `[a:]`, `[:]`)**
  across the parser, static checker (preserving `string`/`array` return types),
  full C11 backend (`pn_slice`, code-point aware), JS/WebGL2 backend
  (`__pano.slice` with surrogate-pair handling), and AST interpreter (`vm.pn`),
  with negative indices and out-of-bounds clamping.
- **Tests:** `tests/test_v260.pn` and 3-backend slicing parity check in
  `bin/pano-test`.

## [2.5.0] - 2026-12-31

### Added
- **Full CRUD & aggregates in `std/sql_mini.pn`:** adds
  `UPDATE table SET col = val, ... [WHERE ...]`, `DROP TABLE [IF EXISTS] name`,
  `SELECT` aggregate functions (`COUNT(*)`, `COUNT(col)`, `SUM(col)`,
  `AVG(col)`, `MIN(col)`, `MAX(col)`), and `AS alias` projections, with
  `tests/test_v250.pn`.

## [2.4.0] - 2026-12-31

### Added
- **Extended `std/markdown.pn`:** adds `h4`–`h6` headings, `*italic*`,
  `[label](url)` links (sanitizing `javascript:`/`data:` schemes to `#`),
  `> blockquote`, and `---`/`***` horizontal rules, with tests in
  `tests/test_v200.pn`.

## [2.3.0] - 2026-12-31

### Added
- **Smart 4-space brace/bracket formatter (`compiler/fmt.pn`):** upgrades
  `pano fmt` and LSP formatting to properly indent `{`/`}` and `[`/`]` blocks,
  dedent leading closers (`} else {`, `} catch {`), ignore braces inside
  strings and `//`/`#`/`/* ... */` comments, and preserve idempotency
  (`fmt(fmt(x)) == fmt(x)`).

## [2.2.0] - 2026-12-31

### Added
- **Two-pass WebGL2 bloom & ACES tone-mapping pipeline (`std/gl3d.pn`):**
  added `bloom_vertex_src`, `bloom_fragment_src`, `bloom_init`, `bloom_begin`,
  and `bloom_present` (offscreen FBO scene pass + 13-tap dual-ring radial bright
  bloom + ACES filmic tone map + subtle vignette).
- **Showcase (`examples/webgl_bloom.pn`):** spinning neon cyan/magenta rings,
  forged blade, glowing core, and rising sparks rendered through the 2-pass
  bloom post-processor, verified in headless Chrome (`glErr=0`).

## [2.1.0] - 2026-12-31

### Fixed
- **Negative array & UTF-8 string indexing in C11 (`compiler/runtime_c.pn`):**
  `pn_get` and `pn_set` now wrap negative indices (`xs[-1]`, `xs[-1] = v`,
  `"pano"[-1]`) identically to the JS backend.
- **`std/toml.pn` parser upgrades & fixes:** strips trailing inline `#`
  comments outside quotes, supports single-quoted literal strings, double-quoted
  escape sequences, CRLF endings, scientific notation floats, and quote-aware
  comma splitting in arrays (`["a,b", 'c#d']`).

## [2.0.0] - 2026-12-31

### Summary
Major milestone consolidating Pano's self-hosted multi-backend compiler,
full WebGL2 3D stack, interactive developer tooling, and 126-module pure-Pano
standard library — verified bit-for-bit across automatic multi-stage
self-hosting and 74 automated checks (zero Python runtime).

### Highlights (since v1.5.1)
- **WebGL2 3D stack (`v1.6.0`–`v1.17.0`):** blending, depth/color masks,
  dynamic buffers, RGBA textures with mipmaps, offscreen FBOs & `read_pixel`,
  scissor, instanced rendering, auto-resize, shader/program deletion,
  multi-program attribute cleanup, Fresnel glow, fire/ember particles, steel,
  sky dome, textured Phong, biome terrain shader with fog, quaternions,
  `m4_invert`, raycasting, `mesh_cylinder`/`cone`/`blade`/`terrain`, and
  showcases (`webgl_fire`, `webgl_swords`, `webgl_terrain`, `webgl_instanced`).
- **Compiler & language (`v1.6.0`–`v1.19.0`):** cross-module static type &
  arity checking with memoized export cache (`chk_export_cache` + LSP cache
  invalidation), contextual `import { a as b }` aliases, `\xHH`/`\uXXXX`
  (surrogate pairs) & `\0` string escapes, embedded-NUL-safe `pn_str_n` &
  `index_of`, scientific notation floats, unboxed scalar C11 math builtins
  (`sqrt`/`trig`/`pow`/`floor`/`ceil`/`round`/`fabs`), and full 3-backend parity
  for `.keys`/`.values`/`.reverse`/`.extend`/`.remove`/`.sort`/`.has` and
  optional builtin arguments (`int(s, base)`, `index_of(..., from)`,
  `replace(..., max)`, `split(ws)`).
- **Developer experience & performance:** interactive `pano repl`, directory
  discovery in `pano test`, LSP `textDocument/definition` & typed hover
  signatures, MCP `pano_doc` + strict float/Unicode JSON, single-allocation
  `PStr`, O(1) hashed `PDict`, full UTF-8 `chr()`, JS code-point `len()`, and
  automatic Stage-3 `make selfhost`.
- **Standard library (126 modules):** added `std/noise`, `std/pathfind`,
  `std/svg`, `std/ecs`, `std/ppm`, strict JSON, and extended HTTP status codes.
- **Integration suite (`tests/test_v200.pn`):** end-to-end verification across
  Unicode, escapes, NUL bytes, hashed dicts, collection methods, JSON, SSE,
  crypto, noise, pathfind, ECS, PPM, SVG, and 3D math.

### Fixed
- **LSP cache invalidation (`compiler/lsp.pn`):** `didOpen`, `didChange`, and
  `didClose` now call `chk_invalidate_cache` on the document's path.

## [1.19.0] - 2026-12-31

### Performance
- **Cross-module export cache (`compiler/checker.pn`):** memoized parsed module
  export signatures in `chk_export_cache` across `check()` calls in the same
  process (plus `chk_invalidate_cache(path)` for editors/LSP). Measured
  speedups: `batch check compiler/*.pn` dropped from `366.25 ms` to `258.55 ms`
  (**1.42× faster**), and `pano web webgl_swords.pn` dropped from `107.75 ms`
  to `95.08 ms`.

## [1.18.0] - 2026-12-31

### Added
- **Unboxed scalar math fast path (`compiler/codegen.pn`, `compiler/main.pn`):**
  `can_emit_fast` and `emit_c` now lower `sqrt`, `sin`, `cos`, `tan`, `asin`,
  `acos`, `atan`, `atan2`, `pow`, `exp`, `log`, `floor`, `ceil`, `round`, and
  float `abs` (`fabs`) directly to unboxed `double` calls with lazy header-free
  `extern double` declarations and `-lm` linking in `pano run`.
- **Extended benchmarks (`bin/pano-bench`):** now also times batch checks of
  `compiler/*.pn` and all 126 `std/*.pn` modules, plus `pano web` bundling of
  `examples/webgl_swords.pn`.

## [1.17.0] - 2026-12-31

### Added
- **WebGL2 instanced rendering, auto-resize & resource cleanup (`runtime/pano_web.js`, `compiler/checker.pn`):**
  Added `webgl_attrib_divisor`, `webgl_draw_arrays_instanced`,
  `webgl_draw_elements_instanced`, `webgl_auto_resize`, `webgl_clear_stencil`,
  `webgl_delete_shader`, and `webgl_delete_program`.
- **Instanced mesh renderer (`std/gl3d.pn`):** added `instanced_vertex_src`,
  `instanced_fragment_src`, `instanced_init`, and `instanced_draw` (resets
  instance divisors to `0` after drawing to keep subsequent shaders clean).
- **Showcase (`examples/webgl_instanced.pn`):** 120 orbiting lit cubes rendered
  in one instanced draw call around a glowing sphere, tested in headless Chrome
  (`glErr=0`).

## [1.16.0] - 2026-12-31

### Added
- **Import aliases (`import { name as alias } from "..."`):** supported across
  `compiler/parser.pn`, `compiler/checker.pn`, `compiler/codegen_full.pn`, and
  `compiler/jsgen.pn` (`as` remains contextual so existing variables never break).
- **`\xHH` and `\uXXXX` string escapes (`compiler/lexer.pn`):** full UTF-8 byte
  encoding including UTF-16 surrogate pairs (`\uD83D\uDE00`) in Pano source literals.
- **Tests (`bin/pano-test`):** native + JS parity test covering `import ... as`
  aliases and `\xHH` / `\uXXXX` / surrogate-pair escapes.

### Fixed
- **Unicode code-point `len()` in JS backend (`runtime/pano_web.js`):**
  `len()` now counts surrogate pairs (e.g. emoji `"\uD83D\uDE00"`) as `1` code
  point instead of JS UTF-16 `.length` (`2`), matching native C11 `pn_utf8_len`.

## [1.15.0] - 2026-12-31

### Fixed
- **Optional builtin argument parity in C11 (`compiler/runtime_c.pn`, `compiler/codegen_full.pn`):**
  Added `pn_to_int_base` (`int(s, base)`), `pn_index_of_from`
  (`index_of(s, sub, from)`), `pn_replace_n` (`replace(s, old, new, max)`), and
  `pn_split_ws` (`split(s)`), matching `compiler/checker.pn` and the JS backend.

### Added
- **Full stdlib batch check (`bin/pano-test`):** CI now statically checks all
  126 `std/*.pn` modules in one native batch pass, plus tests for optional
  builtin arguments (`int("ff", 16)`, `index_of(..., 2)`, `replace(..., 1)`,
  `split(ws)`).
- **Documentation sync:** updated stale `v1.3.0` / `119` references in
  `README.md` and `docs/tutorials.md`.

## [1.14.0] - 2026-12-31

### Added
- **3-backend `.sort()` method parity (`compiler/runtime_c.pn`, `compiler/codegen_full.pn`, `compiler/vm.pn`):**
  Added `pn_sort` (`qsort` with `pn_cmp`) so `.sort()` works identically across
  native C11, VM/REPL, and JS backends for numbers and strings.
- **Additional HTTP status phrases (`std/http.pn`):** added 202, 206, 304, 405,
  409, 413, 415, 422, 502, 503, and 504.

### Fixed
- **VM `for k in dict` iteration (`compiler/vm.pn`):** `For` now iterates
  `iter.keys()` when `iter` is a dict instead of indexing `iter[0]` (`null`).

## [1.13.0] - 2026-12-31

### Added
- **3-backend collection method parity (`compiler/runtime_c.pn`, `compiler/codegen_full.pn`, `compiler/vm.pn`):**
  Added `.keys()`, `.values()`, `.reverse()`, `.extend()`, and `.remove()`
  (list index or dict key, cleanly rehashing hashed `PDict` tables) across
  native C11, VM/REPL, and JS backends.

### Fixed
- **`.has()` on arrays and strings in C11 (`compiler/runtime_c.pn`):**
  `pn_dict_has` now supports dicts (O(1) hashed lookup), arrays (deep `pn_eq`),
  and strings (length-aware substring match), matching the JS backend.

## [1.12.0] - 2026-12-31

### Added
- **Elevation & slope terrain shader (`std/gl3d.pn`):** added `terrain_vertex_src`,
  `terrain_fragment_src`, `terrain_init`, and `terrain_draw` (valley → grass →
  rock → snow shading with atmospheric twilight fog). Updated
  `examples/webgl_terrain.pn` to render smooth biome-shaded mountains.

### Fixed
- **Strict JSON parser & serializer (`std/json.pn`):** added scientific
  notation floats (`1.5e2`, `1e-3`), `\uXXXX` (including surrogate pairs), `\b`,
  `\f` decoding, control-character escaping (`\u00XX`), and strict
  `true`/`false`/`null`/number validation (throws on malformed literals).
- **Diagnostics JSON escaping (`compiler/diagnostics.pn`):** `json_escape` now
  escapes control characters `< 32` (`\b`, `\f`, `\u00XX`).

## [1.11.0] - 2026-12-31

### Added
- **4×4 inverse, raycasting & procedural terrain (`std/gl3d.pn`):**
  added `m4_invert`, `ray_intersect_plane_y`, `ray_intersect_sphere`,
  `ray_intersect_aabb`, and `mesh_terrain` (smooth-normal heightmap mesh).
- **2 new pure-Pano stdlib modules (126 total):**
  - `std/ecs.pn` (`ecs_new`, `ecs_spawn`, `ecs_destroy`, `ecs_alive`, `ecs_set`, `ecs_get`, `ecs_has`, `ecs_remove`, `ecs_query`, `ecs_count`)
  - `std/ppm.pn` (`ppm_new`, `ppm_set`, `ppm_get`, `ppm_rect`, `ppm_circle`, `ppm_line`, `ppm_encode_p3`, `ppm_decode_p3`)
- **Procedural fBM terrain showcase (`examples/webgl_terrain.pn`):** combines
  `std/noise` heightmap, `mesh_terrain`, twilight sky dome, glowing beacon, and
  rising dynamic spark particles.
- **Tests (`tests/test_v1110.pn`, `bin/pano-test`):** covers `m4_invert`,
  raycasting, terrain upward winding, ECS, PPM roundtrip, cross-module JS
  `div_float` parity (`v3_len / 2 == 2.5`), and headless Chrome terrain render.

## [1.10.0] - 2026-12-31

### Added
- **Cross-module static type & arity checking (`compiler/checker.pn`):**
  when `ctx["path"]` points to a real file on disk, `checker.pn` resolves
  relative `import { ... } from "..."` modules (cycle-safe) and loads exported
  function signatures and literal binding types. Wrong argument counts (`E305`)
  and mismatched types (`E306`) on imported calls are now caught before compile,
  and `compiler/jsgen.pn` inherits accurate cross-module `div_float` annotations.
- **3 new pure-Pano stdlib modules (124 total):**
  - `std/noise.pn` (`value_noise2d`, `value_noise3d`, `fbm2d`, `ridged_noise2d`, `noise_heightmap`)
  - `std/pathfind.pn` (`astar_grid`, `dijkstra_grid`)
  - `std/svg.pn` (`svg_doc`, `svg_rect`, `svg_circle`, `svg_line`, `svg_polyline`, `svg_text`, `svg_bar_chart`)
- **Tests (`tests/test_v1100.pn`, `bin/pano-test`):** coverage for noise,
  pathfinding, SVG escaping/charts, and cross-module `E305` checking.

## [1.9.0] - 2026-12-31

### Performance
- **Single-allocation `PStr` & empty-string singleton (`compiler/runtime_c.pn`):**
  `pn_str_n` now allocates header and string bytes in one contiguous `malloc`,
  reuses a static singleton for `""`, and `pn_add` writes concatenated strings
  directly into one allocation (eliminating 2 extra mallocs + 1 copy + free per
  concat).
- **O(1) hashed `PDict` (`compiler/runtime_c.pn`):** dicts lazily build an
  open-addressed hash table at 12+ entries (zero overhead for small AST node
  dicts), using canonical numeric hashing so `1` and `1.0` match across lookups.
- **Inlined `PVal` constructors/truthiness (`compiler/runtime_c.pn`):** marked
  `pn_null`, `pn_bool`, `pn_int`, `pn_float`, and `pn_truthy` as `static inline`.
- **Single-allocation identifier/number slicing (`compiler/lexer.pn`):**
  `slice_ascii` now uses a byte array + `utf8_string` instead of per-character
  string concatenation.
- **Measured batch-check & CLI speedups:** `compiler/*.pn` (17 files) dropped
  from ~167 ms to ~100 ms (**1.66× faster**); `std/*.pn` (121 files) dropped
  from ~262 ms to ~163 ms (**1.61× faster**); single-file `pano check` dropped
  from `1.73 ms` to **`1.07 ms`** (**19.3× faster** than `rustc --emit=metadata`).

### Added
- **Scientific notation float literals & `\0` string escape (`compiler/lexer.pn`):**
  supports `1e-3`, `1.5e2`, `2E+4`, and `\0`.

### Fixed
- **Embedded `\0` byte string literals (`compiler/codegen_full.pn`, `compiler/runtime_c.pn`):**
  `codegen_full.pn` now emits `pn_str_n(..., byte_len)` for literals containing
  `\0` (preventing `strlen()` truncation), and `pn_index_of` uses a length-aware
  byte search instead of `strstr`.
- **Full UTF-8 `chr()` in C11 runtime (`compiler/runtime_c.pn`):** `pn_chr`
  now encodes code points `0..0x10FFFF` as 1–4 UTF-8 bytes instead of truncating
  to `c & 0xFF`.

## [1.8.0] - 2026-12-31

### Added
- **Interactive REPL (`pano repl`):** zero-compile-wait Pano shell backed by
  `compiler/vm.pn` (`vm_new_session` / `vm_eval_program`) with multi-line brace
  buffering, expression auto-printing, and `:help`/`:vars`/`:reset`/`:quit`.
- **`pano test <file|dir ...>`:** directory discovery automatically collects
  and sorts `test_*.pn` files inside passed directories.
- **LSP upgrades (`compiler/lsp.pn`):** `textDocument/definition` support for
  functions, structs, and top-level bindings; typed function parameter signatures
  in `hover`; hover docs for math and key `webgl_*` builtins; UTF-8 byte-length
  `Content-Length` headers.
- **MCP upgrades (`compiler/mcp.pn`):** added `pano_doc` tool for inspecting
  exported symbols from source text.
- **VM parity (`compiler/vm.pn`):** added `try`/`catch`/`throw`, `bool`, `min`,
  `max`, `sum`, `ord`, `chr`, `substring`, `index_of`, `starts_with`,
  `ends_with`, `trim`, `lower`, `upper`, `replace`, `split`, `join`, and string
  methods (`split`, `join`, `replace`, `index_of`, `starts_with`, `ends_with`).

### Fixed
- **VM float division (`compiler/vm.pn`):** `/` now performs float division
  when either operand is a float instead of always flooring with `div`.
- **JSON parser/serializer in `mcp.pn` (shared by `pano lsp`):** added float
  and exponent number parsing, `\uXXXX` (including surrogate pairs), `\b`, `\f`
  decoding, strict `true`/`false`/`null` checks, and control-char escaping.
- **Full C11 optional string method args (`compiler/codegen_full.pn`):**
  `.split()` and `.join()` with zero arguments now default to `" "` instead of
  indexing missing `args[0]`.
- **`pano doctor` (`compiler/main.pn`):** removed dead `or true` guard in favor
  of `fs_is_dir("std")`.

## [1.7.0] - 2026-12-31

### Added
- **WebGL2 textures, framebuffers, scissor & resource cleanup (`runtime/pano_web.js`, `compiler/checker.pn`, `std/webgl.pn`):**
  Added `webgl_texture_rgba`, `webgl_texture_empty`, `webgl_texture_params`,
  `webgl_bind_texture`, `webgl_delete_texture`, `webgl_delete_buffer`,
  `webgl_framebuffer`, `webgl_bind_framebuffer`, `webgl_read_pixel`, and
  `webgl_scissor`, plus texture/framebuffer/scissor GL constants.
- **3D math, geometry, procedural textures & shaders (`std/gl3d.pn`):**
  - Easing/clamp helpers: `clampf`, `lerpf`, `smoothstepf`.
  - Quaternions: `q_identity`, `q_norm`, `q_from_axis_angle`, `q_mul`, `q_slerp`, `q_to_m4`.
  - Meshes & tools: `mesh_cylinder`, `mesh_cone`, `mesh_blade` (curved double-bevel forged blade), `mesh_compute_normals`, `mesh_transform`, `mesh_merge`.
  - Procedural RGBA texture builders: `tex_checker`, `tex_stone`, `tex_brushed_metal`.
  - Shaders: `sky_*` (zero-buffer fullscreen gradient dome), `steel_*` (anisotropic metallic steel), `textured_*` (triplanar-lite Phong with `sampler2D`).
- **Six-shader showcase (`examples/webgl_swords.pn`):** sky dome, procedural
  stone floor/altar, three forged steel swords (curved katana, greatsword,
  azure blade), additive Fresnel aura glow, and rising dynamic fire particles.
- **Tests (`tests/test_webgl.pn`, `bin/pano-test`):** outward winding checks for
  cylinder/cone/blade, quaternion math, procedural texture bounds, extra shader
  checks, headless Chrome six-shader showcase (`glErr=0`), and offscreen
  framebuffer + RGBA texture + `read_pixel` verification.

### Changed
- **Automatic multi-stage `make selfhost` (`Makefile`):** automatically runs
  Stage 3 verification when `runtime_c.pn` or `web_runtime.pn` changes cause
  `Stage-1.c != Stage-2.c`, removing the manual 3-stage loop caveat.

## [1.6.0] - 2026-12-31

### Added
- **WebGL2 blending, depth/color mask, dynamic buffer, and error builtins (`runtime/pano_web.js`, `compiler/checker.pn`):**
  Added `webgl_blend_func`, `webgl_blend_func_separate`, `webgl_depth_mask`,
  `webgl_color_mask`, `webgl_front_face`, `webgl_line_width`, `webgl_clear_depth`,
  `webgl_buffer_dynamic`, `webgl_buffer_update`, `webgl_disable_attrib`, and
  `webgl_gl_error`. Added blend/winding/usage constants to `std/webgl.pn`.
- **Glow and fire shaders (`std/gl3d.pn`):** Added additive Fresnel glow
  (`glow_vertex_src`, `glow_fragment_src`, `glow_init`, `glow_draw`) and
  animated fire/ember particle rendering (`fire_vertex_src`, `fire_fragment_src`,
  `fire_init`, `fire_upload`, `fire_update`, `fire_draw`).
- **Multi-shader showcase (`examples/webgl_fire.pn`):** Phong-lit scene with
  non-uniformly scaled steel blades, additive Fresnel glow halos, and dynamic
  rising fire/ember particles.
- **Regression tests (`bin/pano-test`, `tests/test_webgl.pn`):** Coverage for
  compound `/=` float/int parity in JS, `</script>` escaping in HTML output,
  multi-program stale vertex-attribute cleanup, inverse-transpose normal shader,
  glow/fire shaders, and headless Chrome multi-shader fire+glow verification.

### Fixed
- **Multi-program vertex attribute leak (`runtime/pano_web.js`):**
  `webgl_use_program` now tracks active program and disables previously enabled
  vertex attribute arrays when switching shader programs, preventing stale buffer
  reads and `GL_INVALID_OPERATION` errors. Also added invalid-handle guards across
  `glProgram`/`glUseProgram`/`glUniformLoc`/`glAttribLoc`/`glBuffer*` and
  consistent `-1` returns when WebGL is unavailable.
- **Startup error visibility (`runtime/pano_web.js`):** registered `window`
  `error` and `unhandledrejection` handlers so uncaught initialization errors
  render inside `#pano-error`.
- **FPS smoothing ramp (`runtime/pano_web.js`):** initialize `G.fps` from the
  first frame's sample instead of ramping up from `0`.
- **Compound `/=` float division in JS (`compiler/checker.pn`, `compiler/jsgen.pn`):**
  checker now sets `div_float` on float `/=` assignments (`Ident`, `Index`,
  `Field`), and `jsgen.pn` emits `__pano.fdiv` instead of flooring via
  `__pano.div`.
- **HTML `<script>` injection safety (`compiler/jsgen.pn`):** `js_str_escape`
  escapes `</` and `<!` sequences as `\u003c/` and `\u003c!` so string literals
  containing `</script>` cannot break generated `pano web` HTML bundles.
- **Normal matrix for non-uniform scale (`std/gl3d.pn`):** `phong_vertex_src`
  now transforms normals with determinant-guarded `transpose(inverse(mat3(u_model)))`
  instead of raw `mat3(u_model)`.
- **Interpreter variable assignments (`compiler/vm.pn`):** renamed internal
  `env_get`/`env_set` helpers to `vm_env_get`/`vm_env_set` so `env_set` no
  longer collides with the native POSIX `env_set(key, val)` builtin during
  self-host compilation (which silently broke all variable assignments in the
  interpreter fallback!). Fixed `/=` to use float-preserving `/` instead of
  `div`, added `Field` read evaluation, and added compound `+=`/`-=`/`*=`/`/=`
  support for `Index` and `Field`.
- **Full C11 compound assignment (`compiler/codegen_full.pn`):** `Index` and
  `Field` assignments now honor `+=`, `-=`, `*=`, and `/=` (evaluating target
  object and index once) instead of overwriting with the RHS.

## [1.5.1] - 2026-12-31

### Fixed
- **WebGL attribute binding (`runtime/pano_web.js`):** `webgl_bind_attrib` now
  resolves the Pano attribute handle through `G.attribs` before calling
  `vertexAttribPointer`, instead of treating the handle table index as the GL
  attribute location. Programs with multiple shaders or differing attribute
  layouts no longer bind geometry to the wrong attributes.
- **Regression test (`bin/pano-test`):** headless Chrome probe with two shader
  programs and swapped attribute order verifies program-specific GL locations.

## [1.5.0] - 2026-12-31

### Added
- **WebGL2 3D runtime and browser target:** `pano web <file.pn> [-o out.html]`
  produces a self-contained HTML/WebGL2 app, and `pano emit-js <file.pn>` emits
  plain ES2020 JavaScript using the embedded browser runtime
  (`runtime/pano_web.js`, `compiler/web_runtime.pn`).
- **Pano→JavaScript backend (`compiler/jsgen.pn`):** full AST emitter with
  runtime bundle and HTML shell generation, UTF-8-safe string escaping, and
  float-aware division (`fdiv`/`idiv`).
- **3D standard library:** `std/webgl.pn` (GL constants) and `std/gl3d.pn`
  (vec3/mat4 math, procedural cube/plane/sphere/torus meshes, Phong shaders,
  renderer with orbit camera and input).
- **Showcase and tests:** `examples/webgl_cube.pn` animated scene and
  `tests/test_webgl.pn` math/mesh/winding checks.
- **Math builtins across backends:** `tan`, `asin`, `acos`, `atan`, `atan2`,
  `pow`, `round` in checker, scalar C, full runtime, interpreter, and JS.

### Fixed
- **Scalar C11 float literals (`compiler/codegen.pn`):** integer-looking float
  literals now emit with a decimal point, preventing accidental integer division.
- **Interpreter math builtins (`compiler/vm.pn`):** `sqrt`, trig, `pow`,
  `floor`, `ceil`, `round`, `exp`, `log` dispatch correctly.
- **WebGL renderer:** torus triangle winding, torus bounds, and float projection
  division corrected; Unicode status text preserved in HTML output.

## [1.4.0] - 2026-12-31

### Changed
- **Native fast path for `pano run` (`compiler/main.pn`, `compiler/codegen.pn`):**
  Programs in the unboxed scalar subset are now compiled with the header-free
  scalar C11 backend (`gcc -O0 -pipe`) and executed natively. `pano run
  examples/fib.pn` drops from seconds in the AST interpreter to roughly 40 ms
  end-to-end; non-scalar programs still use the interpreter fallback.
- **Conservative fast-path eligibility analyzer (`can_emit_fast`):** exact scalar
  type tracking across functions, blocks, loops, and builtins; rejects arrays,
  dicts, structs, imports, exceptions, mixed-type annotations, and string
  ordering comparisons so dynamic Pano semantics are preserved.
- **`pano build` / `pano test` scalar fast path:** eligible programs compile via
  `emit_c`; everything else keeps the full `PVal` runtime bundle.
- **`bin/pano-build` unified with `pano build`:** the shell wrapper now delegates
  to the unified CLI (`pano build --quiet`), removing duplicated flag parsing and
  fixing the float-annotation division divergence on the `pano-build` path.

### Fixed
- **Scalar C11 codegen (`emit_c`):** emits forward prototypes for all functions,
  handles unary `not`/negation types correctly, uses Pano floor-division and
  modulo helpers (`pano_idiv`, `pano_imod`) with divide-by-zero exit, and rewrites
  integer `/=` compound assignment through the floor-division helper.

### Performance
- Default self-hosted `bin/pano` built with `-O3 -march=native -pipe` by
  `make selfhost` (bootstrap snapshot remains portable `-O2 -pipe`).

## [1.3.0] - 2026-12-31

### Added
- **Unified CLI commands (`compiler/main.pn`):** `pano build <file.pn> [-o out] [--release]`
  and `pano test <file1.pn> [file2.pn ...]` with pre-compile static checking before
  native C compilation and execution.
- **Native POSIX OS builtins (`compiler/runtime_c.pn`):** Added
  `fs_rename` (atomic `rename()`), `fs_is_dir`, `fs_copy`, and `tcp_bound_port`
  (`getsockname()`). Extended LSP hover documentation and static builtin signatures.
- **Duplicate struct field diagnostic:** `E312` catches duplicate field names in
  `struct` declarations before code generation.
- **Standard library expansion (119 total pure-English `.pn` modules):** Added
  `dataframe`, `fft`, `interval`, `json_patch`, `raft_lite`, `sse`, `websocket`,
  and `zone`.
- **Showcase demos (`examples/`):** Added `sql_wal_demo.pn` (durable SQL + WAL
  recovery) and `auth_totp_demo.pn` (PBKDF2, TOTP, session, JWT, lifecycle).
- **Documentation:** Added `docs/tutorials.md`, updated `docs/stdlib.md` to 119
  modules, and refreshed `README.md`.
- **Tests:** Added `tests/test_v130.pn` (82 assertions covering all new modules
  and OS builtins), `pano build`/`pano test` CLI smoke tests, E312 diagnostic
  coverage, and Stage-2 native runs for the new demos in `bin/pano-test`.

## [1.2.0] - 2026-12-31

### Added
- **Built-in package manager CLI (`compiler/pkg_cli.pn` → `pano pkg`):**
  `init`, `hash`, `lock`, and `verify` subcommands using real RFC 6234 SHA-256
  digests (`std/sha256.pn`) and JSON integrity lockfiles (`pano.lock.json`).
- **Native POSIX OS builtins (`compiler/runtime_c.pn`):** Added
  `tcp_poll_many(fds, timeout_ms)`, `env_set(key, val)`, `env_unset(key)`,
  `cwd()`, `chdir(path)`, `getpid()`, and `mono_ns()` (`CLOCK_MONOTONIC`).
- **Standard library expansion (111 total pure-English `.pn` modules):**
  Added `eventloop`, `lifecycle`, `proc_pool`, `session`, `sql_mini`, `temp`,
  `totp`, and `wal`.
- **Full-stack showcase demos (`examples/`):** Added `fullstack_service_demo.pn`
  (live loopback HTTP/1.1 service + client roundtrip), `cron_scheduler_demo.pn`,
  and `search_api_demo.pn`.
- **Tests:** Added `tests/test_v120.pn`, `pano pkg` tamper-detection smoke test,
  and all 3 new showcase demos in `bin/pano-test`.

## [1.1.0] - 2026-12-31

### Added
- **Native Language Server (`compiler/lsp.pn` → `pano lsp`):** Supports both
  standard LSP `Content-Length` framing and newline-delimited JSON-RPC 2.0 with
  `initialize`, `shutdown`/`exit`, `didOpen`/`didChange`/`didClose`, live
  `publishDiagnostics`, `hover`, `completion`, `formatting`, and `documentSymbol`.
- **Native OS & I/O builtins (`compiler/runtime_c.pn`):** Added `tcp_ready(fd, timeout_ms)`
  (`poll()`), `random_bytes(count)` and `random_int(lo, hi)` (`/dev/urandom`),
  `stdin_bytes(count)`, `stdout_raw(data)`, and stdout flushing on `print()`.
- **Standard library expansion (103 total pure-English `.pn` modules):**
  - *Sprint 4 (91):* `envfile`, `jsonrpc`, `xml`, `yaml`.
  - *v1.1.0 (103):* `assert`, `cidr`, `config`, `cron`, `events`, `fsm`,
    `http_client`, `middleware`, `pipeline`, `rate`, `schema`, `search`.
- **Tests:** Added `tests/test_v110.pn` and live `pano lsp` smoke tests (both
  line-delimited and `Content-Length` framed) in `bin/pano-test`.

## [1.0.0] - 2026-12-31

### Added
- **Self-hosted compiler (`compiler/`):** Pure-Pano lexer, recursive-descent parser,
  AST summary helpers, static checker (`E101`–`W403`), direct AST evaluator (`pano run`),
  idempotent source formatter (`pano fmt`), and unified CLI (`pano`).
- **Dual C11 backends & runtime:** Header-free scalar C11 emitter (`codegen.pn`) and
  boxed `PVal` C11 bundler (`codegen_full.pn`) with a self-contained C11/POSIX runtime
  (`runtime_c.pn`) providing `try`/`catch`/`throw`, `i++`/`i--`, synchronous filesystem
  operations, `stdin_line`/`sleep_ms`, bitwise/math builtins, IPv4 TCP sockets
  (`tcp_listen`, `tcp_accept`, `tcp_connect`, `tcp_write`, `tcp_read`,
  `tcp_set_timeout`, `tcp_close`), and `process_run` (`popen`).
- **Bootstrap & self-hosting:** Verified Stage-2 self-hosting fixed point
  (`Stage-1.c == Stage-2.c`) and checked-in `bootstrap/pano.c` snapshot for building
  with `gcc` and `-lm` only — zero Python runtime required.
- **CLI & tooling:** Added `check`, `--json`, `--batch`, `run`, `build`, `fmt`,
  `doc`, `lint`, `verify`, `explain`, `syntax`, `doctor`, and `bin/pano-build`,
  `bin/pano-test`, `bin/pano-bench` runners, plus MIT license and CI workflow
  (`.github/workflows/ci.yml`).
- **Standard library (87 pure-English `.pn` modules):**
  - *Initial & core modules:* Foundational compiler/runtime helpers and initial pure-Pano stdlib.
  - *Extended pure-English expansion (34 total):* `ai`, `algo`, `args`, `base64`, `game`,
    `jwt`, `log`, `matrix`, `physics`, `quantum`, `result`, `semver`, `sha256`, `tensor`,
    `time`, `toml`, `uuid`, `validate`, `web`.
  - *Systems & utility parity batch (55 total):* `ascii`, `bench`, `cell`, `char`, `cmp`,
    `convert`, `default`, `env`, `error`, `fmt`, `hash`, `heap`, `io`, `iter`, `mem`,
    `net`, `num`, `panic`, `process`, `slice`, `sync`.
  - *Production Sprint 1 (63 total):* `compress`, `crc`, `csv`, `glob`, `graph`, `ini`,
    `stats`, `url`.
  - *Production Sprint 2 (75 total):* `bigint`, `color`, `cookie`, `date`, `decimal`,
    `diff`, `dns`, `hex`, `markdown`, `mime`, `ring`, `table`.
  - *Production Sprint 3 (87 total):* `backoff`, `bloom`, `cache`, `lru`, `metrics`,
    `ordered_map`, `pbkdf2`, `pkg`, `regex`, `sha1` (legacy digest), `template`, `trie`.
- **Examples & tests:** Runnable demos (`http_server_demo.pn`, `task_cli_demo.pn`,
  `kv_store_demo.pn`, `query_engine_demo.pn`, `observability_demo.pn`) and pure-Pano
  test suites (`test_compiler.pn`, `test_runtime.pn`, `test_std_extended.pn`,
  `test_rust_parity.pn`, `test_production_sprint.pn`, `test_sprint2.pn`,
  `test_sprint3.pn`).
- **Documentation:** `README.md`, `docs/language.md`, `docs/architecture.md`, and
  `docs/stdlib.md` covering all 87 standard library modules.

### Changed
- **Performance:** Replaced initial codegen/lexer paths with a single-pass byte-array
  lexer, header-free typed scalar C11 codegen, and `--batch` checking mode.
- **Native bootstrap snapshots:** Updated `bootstrap/pano.c` as runtime builtins,
  exception handling, POSIX TCP sockets, and `process_run` were added.

### Removed
- Removed legacy non-Pano scripts and replaced runners with pure-Pano tests and
  shell scripts (zero Python runtime required).

### Notes on Scope
- `std/os.pn` is a deterministic userspace microkernel model, not a bare-metal
  bootloader.
- `std/concurrency.pn` and `std/sync.pn` are deterministic single-threaded state
  models, not OS-threaded primitives.
- `std/sha1.pn` is provided for legacy compatibility; use `std/sha256.pn` for
  security-sensitive hashing.
