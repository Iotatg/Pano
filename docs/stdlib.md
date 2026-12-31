# Pano Standard Library Reference

Pano ships **126** pure-Pano (`.pn`) standard library modules under [`std/`](../std).
Every module and exported symbol uses plain English names.

> **Honesty note:** Some modules implement real OS/POSIX primitives via the
> [`runtime_c.pn`](../compiler/runtime_c.pn) `PVal` runtime (for example
> `std/fs.pn`, `std/net.pn`, `std/process.pn`, and `std/env.pn`). Others are
> deterministic single-threaded userspace models (`std/os.pn`, `std/concurrency.pn`,
> `std/sync.pn`), which is noted inline below.

---

## WebGL and 3D (2 modules)

| Module | Purpose | Key Exports |
|---|---|---|
| [`std/webgl.pn`](../std/webgl.pn) | WebGL2 constants (draw modes, depth/cull/blend factors, textures, framebuffers, scissor) | `GL_TRIANGLES`, `GL_POINTS`, `GL_BLEND`, `GL_TEXTURE_2D`, `GL_FRAMEBUFFER`, `GL_DYNAMIC_DRAW` |
| [`std/gl3d.pn`](../std/gl3d.pn) | Pure-Pano 3D math, quaternions, `m4_invert`, raycasting, terrain, meshes, textures, Phong/steel/sky/glow/fire shaders | `v3`, `q_slerp`, `m4_invert`, `ray_intersect_sphere`, `mesh_terrain`, `mesh_blade`, `steel_init`, `glow_draw`, `fire_draw` |

Build a browser bundle with `pano web <file.pn> -o out.html` (WebGL2 runtime)
or emit plain ES2020 JavaScript with `pano emit-js <file.pn> -o out.js`.

---

## Core (26 modules)

| Module | Purpose | Key Exports |
|---|---|---|
| [`std/algo.pn`](../std/algo.pn) | Core sorting, searching, and dynamic-programming algorithms | `binary_search`, `sort_asc`, `levenshtein`, `fibonacci` |
| [`std/bloom.pn`](../std/bloom.pn) | Probabilistic Bloom filter using 32-bit double hashing | `bloom_new`, `bloom_add`, `bloom_might_contain` |
| [`std/cache.pn`](../std/cache.pn) | TTL key-value cache with explicit timestamp clock (`now_sec`) | `ttl_cache_new`, `ttl_set`, `ttl_get`, `ttl_prune` |
| [`std/dataframe.pn`](../std/dataframe.pn) | Columnar in-memory DataFrame with filtering, selection, sum, and mean | `df_new`, `df_add_row`, `df_col`, `df_row_count`, `df_filter_eq`, `df_sum`, `df_mean`, `df_select` |
| [`std/cell.pn`](../std/cell.pn) | Interior mutability containers (`Cell`, `RefCell`) | `cell_new`, `cell_get`, `cell_set`, `cell_replace`, `refcell_new`, `refcell_borrow`, `refcell_borrow_mut`, `refcell_release` |
| [`std/cmp.pn`](../std/cmp.pn) | Ordering and comparison utilities | `cmp_order`, `cmp_min`, `cmp_max`, `cmp_clamp`, `cmp_eq` |
| [`std/collections.pn`](../std/collections.pn) | Functional and container helpers for arrays and dicts | `contains_item`, `unique_items`, `reverse_items`, `flatten_once`, `chunk_items`, `map_items`, `filter_items` |
| [`std/convert.pn`](../std/convert.pn) | Safe string, integer, bool, and byte conversions | `conv_int_or`, `conv_bool_or`, `conv_str_to_bytes`, `conv_bytes_to_str` |
| [`std/default.pn`](../std/default.pn) | Default values by type name | `default_for` |
| [`std/error.pn`](../std/error.pn) | Structured error chains and context wrappers | `error_new`, `error_wrap`, `error_format`, `error_depth` |
| [`std/events.pn`](../std/events.pn) | Wildcard topic pub/sub event bus with dispatch log | `events_new`, `events_subscribe`, `events_publish`, `events_log` |
| [`std/fsm.pn`](../std/fsm.pn) | Deterministic finite state machine with transition history | `fsm_new`, `fsm_allow`, `fsm_send`, `fsm_state`, `fsm_can`, `fsm_history` |
| [`std/ecs.pn`](../std/ecs.pn) | Lightweight Entity-Component-System (entities, stores, multi-component queries) | `ecs_new`, `ecs_spawn`, `ecs_set`, `ecs_get`, `ecs_query`, `ecs_destroy` |
| [`std/graph.pn`](../std/graph.pn) | Directed and undirected adjacency-list graphs | `graph_new`, `graph_add_edge`, `graph_bfs`, `graph_shortest_path`, `graph_topo_sort` |
| [`std/pathfind.pn`](../std/pathfind.pn) | A* (4/8-dir) and Dijkstra 2D grid pathfinding | `astar_grid`, `dijkstra_grid` |
| [`std/heap.pn`](../std/heap.pn) | Min-heap, deque, and hash set containers | `heap_new`, `heap_push`, `heap_pop`, `deque_new`, `deque_push_back`, `deque_push_front`, `deque_pop_front`, `set_new`, `set_add`, `set_has`, `set_len`, `set_union`, `set_intersect` |
| [`std/interval.pn`](../std/interval.pn) | Numeric closed-interval overlap, merge, coverage, and gap utilities | `iv_new`, `iv_overlaps`, `iv_merge_all`, `iv_total_coverage`, `iv_gaps` |
| [`std/iter.pn`](../std/iter.pn) | Composable iteration helpers | `iter_new`, `iter_next`, `iter_enumerate`, `iter_zip`, `iter_take`, `iter_skip`, `iter_chain` |
| [`std/lru.pn`](../std/lru.pn) | Fixed-capacity Least-Recently-Used (LRU) cache (list-backed) | `lru_new`, `lru_len`, `lru_has`, `lru_get`, `lru_put` |
| [`std/mem.pn`](../std/mem.pn) | In-place dict slot replace, swap, and take helpers | `mem_replace`, `mem_swap`, `mem_take` |
| [`std/ordered_map.pn`](../std/ordered_map.pn) | Sorted-key map with binary search lookup and inclusive range query | `omap_new`, `omap_set`, `omap_get`, `omap_keys`, `omap_range` |
| [`std/panic.pn`](../std/panic.pn) | Panic and expectation guards | `panic_with`, `expect_true`, `expect_non_null` |
| [`std/result.pn`](../std/result.pn) | `Result` (`ok`/`err`) and `Option` (`some`/`none`) helpers | `ok`, `err`, `is_ok`, `is_err`, `unwrap_or`, `some`, `none`, `is_some`, `is_none` |
| [`std/ring.pn`](../std/ring.pn) | Fixed-capacity FIFO ring buffer | `ring_new`, `ring_len`, `ring_is_full`, `ring_push`, `ring_pop`, `ring_to_list` |
| [`std/slice.pn`](../std/slice.pn) | Contiguous slice operations | `slice_sub`, `slice_windows`, `slice_split_at`, `slice_swap`, `slice_rotate_left` |
| [`std/trie.pn`](../std/trie.pn) | Prefix trie with sorted autocomplete | `trie_new`, `trie_insert`, `trie_has`, `trie_starts_with`, `trie_autocomplete` |

## Text & Formats (28 modules)

| Module | Purpose | Key Exports |
|---|---|---|
| [`std/ascii.pn`](../std/ascii.pn) | ASCII validation, case-insensitive compare, and escaping | `ascii_is_valid`, `ascii_eq_ignore_case`, `ascii_escape` |
| [`std/base64.pn`](../std/base64.pn) | RFC 4648 Base64 and Base64URL encoding/decoding | `encode_bytes`, `encode`, `decode_bytes`, `decode`, `url_encode_bytes`, `url_encode`, `url_decode` |
| [`std/char.pn`](../std/char.pn) | Character classification and digit conversion | `char_is_ascii`, `char_is_digit`, `char_is_upper`, `char_is_lower`, `char_is_alpha`, `char_is_alnum`, `char_is_space`, `char_to_digit` |
| [`std/compress.pn`](../std/compress.pn) | Lossless byte-level Run-Length Encoding (RLE) | `rle_encode_bytes`, `rle_decode_bytes`, `rle_encode_text`, `rle_decode_text` |
| [`std/csv.pn`](../std/csv.pn) | Pure-Pano RFC 4180 CSV parser and serializer | `parse_csv`, `stringify_csv` |
| [`std/diff.pn`](../std/diff.pn) | Line-by-line LCS diff and unified diff formatter | `diff_lines`, `diff_unified` |
| [`std/envfile.pn`](../std/envfile.pn) | Pure-Pano `.env` parser and serializer | `envfile_parse`, `envfile_stringify` |
| [`std/fmt.pn`](../std/fmt.pn) | Number radix and structured value formatting | `fmt_int_base`, `fmt_hex`, `fmt_bin`, `fmt_oct`, `fmt_kv`, `fmt_debug` |
| [`std/glob.pn`](../std/glob.pn) | Glob matcher supporting `*`, `?`, `[abc]`, and `^`/`$` anchors | `glob_match` |
| [`std/hex.pn`](../std/hex.pn) | Pure-Pano hexadecimal codec and `xxd`-style hexdump formatter | `hex_encode`, `hex_decode`, `hex_to_ascii_safe`, `hexdump_bytes` |
| [`std/ini.pn`](../std/ini.pn) | Pure-Pano INI configuration parser and serializer | `parse_ini`, `stringify_ini` |
| [`std/json.pn`](../std/json.pn) | Pure-Pano JSON serializer and recursive-descent parser | `stringify`, `parse`, `parse_json` |
| [`std/jsonrpc.pn`](../std/jsonrpc.pn) | JSON-RPC 2.0 request/response/error codec | `jrpc_request`, `jrpc_result`, `jrpc_error`, `jrpc_parse` |
| [`std/json_patch.pn`](../std/json_patch.pn) | RFC 6902 JSON Patch (`add`/`remove`/`replace`/`test`) with RFC 6901 pointers | `jpatch_get`, `jpatch_apply` |
| [`std/markdown.pn`](../std/markdown.pn) | Markdown subset to HTML converter (headings, lists, code, bold) | `md_to_html` |
| [`std/regex.pn`](../std/regex.pn) | Backtracking regex matcher (`.`, `*`, `+`, `?`, `^`, `$`, `[a-z]`, `[^...]`, `\d`, `\w`, `\s`) | `regex_match`, `regex_find`, `regex_replace_all` |
| [`std/schema.pn`](../std/schema.pn) | Declarative runtime schema validator (type, range, regex, nested fields) | `schema_validate` |
| [`std/search.pn`](../std/search.pn) | In-memory inverted index and TF-ranked full-text search | `search_new`, `search_index`, `search_query` |
| [`std/semver.pn`](../std/semver.pn) | Semantic Versioning parsing, comparison, and range checks | `parse_version`, `format_version`, `compare_version`, `satisfies`, `bump_patch` |
| [`std/ppm.pn`](../std/ppm.pn) | P3 PPM image encoder/decoder and raster primitives (rect, circle, line) | `ppm_new`, `ppm_set`, `ppm_circle`, `ppm_line`, `ppm_encode_p3`, `ppm_decode_p3` |
| [`std/svg.pn`](../std/svg.pn) | SVG vector graphics primitives and bar chart generator | `svg_doc`, `svg_rect`, `svg_circle`, `svg_line`, `svg_polyline`, `svg_text`, `svg_bar_chart` |
| [`std/table.pn`](../std/table.pn) | Pure-Pano ASCII and Markdown table renderers | `table_render_ascii`, `table_render_md` |
| [`std/template.pn`](../std/template.pn) | Text template engine (`{{key}}`, `{{nested.key}}`, `{{#if}}...{{else}}...{{/if}}`) | `template_render` |
| [`std/text.pn`](../std/text.pn) | String manipulation and casing transforms | `repeat_text`, `pad_left`, `pad_right`, `reverse_text`, `contains_text`, `words`, `snake_case`, `camel_case`, `slugify` |
| [`std/toml.pn`](../std/toml.pn) | TOML configuration subset parser | `parse_toml` |
| [`std/validate.pn`](../std/validate.pn) | Common input validators (hex, email, URL, IPv4, Luhn) | `is_hex`, `is_email`, `is_url`, `is_ipv4`, `is_luhn` |
| [`std/xml.pn`](../std/xml.pn) | XML entity escaping and tag builder | `xml_escape`, `xml_unescape`, `xml_tag` |
| [`std/yaml.pn`](../std/yaml.pn) | Pure-Pano YAML subset parser | `yaml_parse` |

## Security & Crypto (12 modules)

| Module | Purpose | Key Exports |
|---|---|---|
| [`std/crc.pn`](../std/crc.pn) | IEEE 802.3 CRC-32 and RFC 1950 Adler-32 checksums | `crc32_bytes`, `crc32_hex`, `adler32_bytes` |
| [`std/crypto.pn`](../std/crypto.pn) | Hex encoding, DJB2 hash, and constant-time string compare | `hex_from_bytes`, `bytes_from_hex`, `djb2_hash`, `timing_safe_eq` |
| [`std/guard.pn`](../std/guard.pn) | Contracts, budgets, receipts, diffs, tool specs, and secret redaction | `check_contract`, `new_budget`, `consume_budget`, `remaining_budget`, `make_receipt`, `diff_values`, `define_tool`, `invoke_tool`, `redact_secrets` |
| [`std/hash.pn`](../std/hash.pn) | Fast 32-bit FNV-1a hashing and hash combining | `fnv1a_32`, `hash_bytes_32`, `hash_combine` |
| [`std/jwt.pn`](../std/jwt.pn) | HS256 JWT sign, decode, and constant-time verify (rejects `alg=none`) | `jwt_sign`, `jwt_decode`, `jwt_verify` |
| [`std/pbkdf2.pn`](../std/pbkdf2.pn) | RFC 2898 PBKDF2-HMAC-SHA256 key derivation | `pbkdf2_sha256_bytes`, `pbkdf2_sha256_hex` |
| [`std/safety.pn`](../std/safety.pn) | Capability checks, range guards, and secret masking wrappers | `new_policy`, `check_capability`, `require_capability`, `require_range`, `wrap_secret`, `display_secret`, `expose_secret` |
| [`std/session.pn`](../std/session.pn) | Signed session & CSRF token manager with expiry and revocation | `session_csrf_token`, `session_store_new`, `session_create`, `session_verify`, `session_revoke` |
| [`std/sha1.pn`](../std/sha1.pn) | FIPS 180-4 SHA-1 (legacy digest; prefer `sha256` for security) | `sha1_bytes`, `sha1_hex` |
| [`std/sha256.pn`](../std/sha256.pn) | RFC 6234 SHA-256 and RFC 2104 HMAC-SHA256 | `sha256_bytes`, `bytes_to_hex`, `sha256_hex`, `hmac_sha256_bytes`, `hmac_sha256_hex` |
| [`std/totp.pn`](../std/totp.pn) | RFC 4226/6238 HOTP & TOTP (HMAC-SHA256) with base32 decoder | `totp_base32_decode`, `totp_code_sha256`, `totp_now_sha256`, `totp_verify_sha256` |
| [`std/uuid.pn`](../std/uuid.pn) | Deterministic RFC 4122 v4 UUID generation and validation | `new_rng`, `uuid_v4_from_rng`, `is_uuid` |

## Web & Networking (14 modules)

| Module | Purpose | Key Exports |
|---|---|---|
| [`std/cidr.pn`](../std/cidr.pn) | IPv4 CIDR parsing, subnet math, and containment checks | `cidr_parse`, `cidr_contains`, `cidr_network`, `cidr_broadcast`, `cidr_host_count` |
| [`std/cookie.pn`](../std/cookie.pn) | Pure-Pano RFC 6265 `Set-Cookie` header builder | `cookie_format_set` |
| [`std/dns.pn`](../std/dns.pn) | RFC 1035 DNS wire name codec, query builder, and `/etc/hosts` parser | `dns_encode_name`, `dns_decode_name`, `dns_build_query`, `dns_parse_hosts` |
| [`std/http.pn`](../std/http.pn) | HTTP/1.1 status reasons, query parsing, responses, SSE, security headers | `status_reason`, `parse_query`, `build_response`, `sse_event`, `security_headers` |
| [`std/http_client.pn`](../std/http_client.pn) | HTTP/1.1 client over POSIX TCP sockets with chunked decoding | `http_parse_response`, `http_build_request`, `http_request` |
| [`std/middleware.pn`](../std/middleware.pn) | HTTP middleware helpers (headers, body limit, Bearer auth, access logs) | `mw_apply_headers`, `mw_check_body_size`, `mw_require_bearer`, `mw_access_log` |
| [`std/mime.pn`](../std/mime.pn) | Pure-Pano `multipart/form-data` encoder and decoder | `multipart_encode`, `multipart_parse` |
| [`std/net.pn`](../std/net.pn) | IPv4 address helpers and real OS POSIX TCP sockets (`PVal` runtime) | `net_addr`, `net_format_addr`, `net_is_loopback`, `net_listen`, `net_accept`, `net_connect`, `net_send`, `net_recv`, `net_close` |
| [`std/rate.pn`](../std/rate.pn) | Monotonic token-bucket rate limiter | `bucket_new`, `bucket_take`, `bucket_available` |
| [`std/url.pn`](../std/url.pn) | Pure-Pano RFC 3986 URL parser, builder, and percent-encoding | `percent_encode`, `percent_decode`, `parse_url`, `build_url` |
| [`std/sse.pn`](../std/sse.pn) | Server-Sent Events encoder and incremental stream parser | `sse_format_event`, `sse_parse_stream` |
| [`std/websocket.pn`](../std/websocket.pn) | RFC 6455 WebSocket handshake accept key and frame codec | `ws_accept_key`, `ws_encode_frame`, `ws_decode_frame` |
| [`std/zone.pn`](../std/zone.pn) | DNS zone-file subset parser, lookup, and formatter | `zone_parse`, `zone_lookup`, `zone_format` |
| [`std/web.pn`](../std/web.pn) | Routing, CORS headers, cookies, MIME lookup, and rate limiting | `new_router`, `add_route`, `match_route`, `cors_headers`, `parse_cookies`, `mime_from_path`, `new_rate_limiter`, `rate_allow` |

## Concurrency & Resilience (6 modules)

| Module | Purpose | Key Exports |
|---|---|---|
| [`std/backoff.pn`](../std/backoff.pn) | Exponential retry backoff delay and schedule helpers | `backoff_delay_ms`, `backoff_schedule` |
| [`std/concurrency.pn`](../std/concurrency.pn) | Deterministic bounded channels and lock state model | `new_channel`, `channel_send`, `channel_recv`, `channel_close`, `new_lock`, `lock_acquire`, `lock_release` |
| [`std/eventloop.pn`](../std/eventloop.pn) | Multi-fd event loop & sorted timer queue state machine | `evloop_new`, `evloop_add_fd`, `evloop_remove_fd`, `evloop_fds`, `evloop_add_timer`, `evloop_due_timers`, `evloop_pending_count` |
| [`std/policy.pn`](../std/policy.pn) | Circuit breakers, deadlines, and retry policies | `new_circuit_breaker`, `breaker_allow`, `breaker_record_success`, `breaker_record_failure`, `new_deadline`, `deadline_expired`, `new_retry_policy` |
| [`std/raft_lite.pn`](../std/raft_lite.pn) | Deterministic in-memory Raft-inspired leader election and log replication model | `raft_cluster_new`, `raft_request_vote`, `raft_append_entry`, `raft_leader`, `raft_log_len` |
| [`std/sync.pn`](../std/sync.pn) | `OnceCell`, `RwLock`, `Semaphore`, and atomic counter state models | `once_new`, `once_set`, `once_get`, `rwlock_new`, `rwlock_read_lock`, `rwlock_write_lock`, `rwlock_unlock`, `sem_new`, `sem_acquire`, `sem_release`, `atomic_new`, `atomic_fetch_add` |

## Systems & OS (22 modules)

| Module | Purpose | Key Exports |
|---|---|---|
| [`std/args.pn`](../std/args.pn) | Command-line flag, option, and positional argument parser | `parse_args`, `has_flag`, `get_option` |
| [`std/color.pn`](../std/color.pn) | ANSI terminal color styling and escape-sequence stripping | `color_wrap`, `color_red`, `color_green`, `color_yellow`, `color_cyan`, `color_bold`, `color_dim`, `color_strip` |
| [`std/config.pn`](../std/config.pn) | Deep config merge, env-prefix overrides, and dotted-path lookup | `config_merge`, `config_from_env_overrides`, `config_get_path` |
| [`std/cron.pn`](../std/cron.pn) | 5-field cron schedule parser and matcher | `cron_parse`, `cron_matches` |
| [`std/date.pn`](../std/date.pn) | Proleptic Gregorian calendar date parsing and arithmetic | `date_parse_iso`, `date_weekday_name`, `date_diff_days`, `date_add_days` |
| [`std/env.pn`](../std/env.pn) | Process environment variables, CLI args, and temp dir lookup | `env_var`, `env_var_or`, `env_is_set`, `env_args`, `env_temp_dir` |
| [`std/fs.pn`](../std/fs.pn) | Synchronous text, binary, and directory filesystem helpers | `read_text`, `write_text`, `append_text`, `exists`, `read_all_bytes`, `write_all_bytes`, `list_entries`, `create_dir` |
| [`std/io.pn`](../std/io.pn) | Buffered line reader, string writer, and in-memory byte cursor | `buf_reader`, `reader_next_line`, `buf_writer`, `writer_push`, `writer_finish`, `io_cursor`, `cursor_read`, `cursor_write` |
| [`std/lifecycle.pn`](../std/lifecycle.pn) | Graceful shutdown coordinator with LIFO hooks and health state | `lifecycle_new`, `lifecycle_set_state`, `lifecycle_add_hook`, `lifecycle_request_shutdown`, `lifecycle_is_shutting_down`, `lifecycle_health` |
| [`std/log.pn`](../std/log.pn) | Structured leveled logger | `new_logger`, `format_entry`, `log_msg`, `log_info`, `log_warn`, `log_error` |
| [`std/metrics.pn`](../std/metrics.pn) | Metrics registry (counters, gauges, observation summaries) with Prometheus text export | `metrics_new`, `metrics_inc`, `metrics_set_gauge`, `metrics_observe`, `metrics_export_prom` |
| [`std/os.pn`](../std/os.pn) | Deterministic userspace microkernel model (pages, VFS, scheduler, IPC, shell; not a bare-metal bootloader) | `create_kernel`, `alloc_page`, `free_page`, `free_page_count`, `vfs_write`, `vfs_read`, `vfs_exists`, `spawn_process`, `tick_scheduler`, `ipc_send`, `ipc_recv`, `shell_exec` |
| [`std/path.pn`](../std/path.pn) | POSIX path manipulation | `SEP`, `is_absolute`, `normalize`, `join_path`, `basename`, `dirname`, `extname` |
| [`std/pipeline.pn`](../std/pipeline.pn) | Stream/slice aggregation helpers (chunk sum, running total, moving avg, group by) | `pipe_chunk_sum`, `pipe_running_total`, `pipe_moving_avg`, `pipe_group_by_key` |
| [`std/pkg.pn`](../std/pkg.pn) | Package manifest, SHA-256 lockfile integrity, and topological dependency resolution | `pkg_manifest_new`, `pkg_lock_build`, `pkg_verify_lock`, `pkg_resolve_deps` |
| [`std/process.pn`](../std/process.pn) | Subprocess execution (via `process_run`/`popen`) and exit helpers | `EXIT_OK`, `EXIT_ERR`, `proc_exec`, `proc_stdout`, `proc_ok`, `proc_exit` |
| [`std/proc_pool.pn`](../std/proc_pool.pn) | Subprocess batch runner, `which` lookup, line capture, and POSIX shell quoting | `pp_which`, `pp_run_batch`, `pp_capture_lines`, `pp_shell_quote` |
| [`std/sql_mini.pn`](../std/sql_mini.pn) | Pure-Pano in-memory SQL subset engine (`CREATE`, `INSERT`, `SELECT`, `DELETE`) | `sql_db_new`, `sql_exec`, `sql_tables` |
| [`std/sys.pn`](../std/sys.pn) | Little-endian binary encoding, checksums, and ELF64 magic bytes | `write_u16_le`, `read_u16_le`, `write_u32_le`, `read_u32_le`, `checksum16`, `xor_checksum`, `elf64_magic` |
| [`std/temp.pn`](../std/temp.pn) | CSPRNG temp file/path creation and cleanup helpers | `temp_token`, `temp_path`, `temp_write`, `temp_cleanup` |
| [`std/time.pn`](../std/time.pn) | Calendar math and epoch timestamp formatting | `is_leap`, `days_in_year`, `days_in_month`, `date_from_epoch`, `format_iso`, `add_seconds`, `diff_seconds` |
| [`std/wal.pn`](../std/wal.pn) | Append-only CRC-32 checksummed write-ahead log with replay and compaction | `wal_append`, `wal_replay`, `wal_compact` |

## Math, Science & AI (13 modules)

| Module | Purpose | Key Exports |
|---|---|---|
| [`std/ai.pn`](../std/ai.pn) | Word tokenization, cosine similarity, MSE loss, and sigmoid | `word_tokenizer`, `cosine_similarity`, `mse_loss`, `sigmoid` |
| [`std/bigint.pn`](../std/bigint.pn) | Arbitrary-precision signed integer arithmetic on decimal strings | `big_from_str`, `big_to_str`, `big_cmp`, `big_add`, `big_sub`, `big_mul` |
| [`std/decimal.pn`](../std/decimal.pn) | Exact fixed-point decimal arithmetic (`value * 10^(-scale)`) | `dec_from_str`, `dec_add`, `dec_sub`, `dec_mul`, `dec_eq`, `dec_to_str` |
| [`std/fft.pn`](../std/fft.pn) | Radix-2 Cooley-Tukey FFT, inverse FFT, and magnitude spectrum | `fft_is_pow2`, `fft_forward`, `fft_inverse`, `fft_magnitudes` |
| [`std/game.pn`](../std/game.pn) | 2D vectors, linear interpolation, and AABB overlap checks | `vec2`, `vec2_add`, `vec2_sub`, `vec2_scale`, `vec2_len`, `lerp`, `rect`, `rect_overlaps` |
| [`std/math.pn`](../std/math.pn) | Numeric constants and scalar math utilities | `PI`, `E`, `clamp`, `pow_int`, `gcd`, `lcm`, `is_prime`, `average` |
| [`std/matrix.pn`](../std/matrix.pn) | Dense 2D matrix operations | `identity`, `transpose`, `mat_add`, `mat_mul`, `det2` |
| [`std/num.pn`](../std/num.pn) | Bitwise and overflow-aware integer helpers | `num_is_pow2`, `num_next_pow2`, `num_popcount_u32`, `num_wrapping_add_u32`, `num_saturating_add`, `num_checked_div` |
| [`std/physics.pn`](../std/physics.pn) | Classical mechanics constants and energy/motion formulas | `G`, `SPEED_OF_LIGHT`, `kinetic_energy`, `potential_energy`, `momentum`, `displacement`, `spring_force` |
| [`std/quantum.pn`](../std/quantum.pn) | Single-qubit state vector simulation (`X`, `Z`, `H` gates) | `qubit_zero`, `qubit_one`, `gate_x`, `gate_z`, `gate_h`, `prob_zero`, `prob_one` |
| [`std/noise.pn`](../std/noise.pn) | Deterministic 2D/3D value noise, fBM, ridged noise, and heightmaps | `value_noise2d`, `value_noise3d`, `fbm2d`, `ridged_noise2d`, `noise_heightmap` |
| [`std/stats.pn`](../std/stats.pn) | Descriptive statistics and ordinary least squares linear regression | `stats_mean`, `stats_median`, `stats_variance`, `stats_stddev`, `stats_min`, `stats_max`, `stats_percentile`, `stats_linear_regression` |
| [`std/tensor.pn`](../std/tensor.pn) | 1D vector and tensor operations (`dot`, `norm`, `relu`, `softmax`) | `zeros`, `ones`, `vec_add`, `dot`, `norm`, `relu`, `softmax` |

## Testing & Benchmarking (3 modules)

| Module | Purpose | Key Exports |
|---|---|---|
| [`std/assert.pn`](../std/assert.pn) | Throwing numeric, approximate, and membership assertion helpers | `check_gt`, `check_lt`, `check_approx`, `check_contains` |
| [`std/bench.pn`](../std/bench.pn) | Timing and millisecond duration formatting (wraps `now()` / `CLOCK_REALTIME`) | `instant_now`, `elapsed_ms`, `format_duration_ms` |
| [`std/test.pn`](../std/test.pn) | Lightweight assertion suite and pass/fail reporter | `new_suite`, `assert_true`, `assert_eq`, `report` |

---

To inspect exports from any module directly via the CLI:

```sh
./bin/pano doc std/math.pn
```
