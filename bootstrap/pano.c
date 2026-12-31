#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>
#include <math.h>
#include <time.h>
#include <errno.h>
#include <setjmp.h>
#include <dirent.h>
#include <sys/stat.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <unistd.h>
#include <sys/time.h>
#include <poll.h>

static int pn_argc = 0;
static char **pn_argv = NULL;

typedef enum { PN_NULL=0, PN_BOOL, PN_INT, PN_FLOAT, PN_STR, PN_LIST, PN_DICT } PTag;
typedef struct PVal PVal;
typedef struct PStr { char *data; size_t len; } PStr;
typedef struct PList { PVal *items; int64_t len; int64_t cap; } PList;
typedef struct PEntry { PVal *key; PVal *val; } PEntry;
typedef struct PDict { PVal *keys; PVal *vals; int64_t len; int64_t cap; int64_t *buckets; int64_t nbuckets; } PDict;
struct PVal { PTag tag; union { int64_t i; double f; PStr *s; PList *l; PDict *d; } u; };

static jmp_buf *pn_try_stack[128];
static int pn_try_top = 0;
static PVal pn_thrown_val;
static const char *pn_thrown_msg = NULL;
static void pn_throw_val(PVal v) {
  pn_thrown_val = v; pn_thrown_msg = NULL;
  if (pn_try_top > 0) longjmp(*pn_try_stack[--pn_try_top], 1);
  fprintf(stderr, "uncaught error\n"); exit(1);
}
static void pn_die(const char *msg) {
  if (pn_try_top > 0) { pn_thrown_msg = msg; longjmp(*pn_try_stack[--pn_try_top], 1); }
  fprintf(stderr, "runtime error: %s\n", msg); exit(1);
}
static inline PVal pn_null(void) { PVal v; v.tag = PN_NULL; v.u.i = 0; return v; }
static inline PVal pn_bool(int b) { PVal v; v.tag = PN_BOOL; v.u.i = b ? 1 : 0; return v; }
static inline PVal pn_int(int64_t i) { PVal v; v.tag = PN_INT; v.u.i = i; return v; }
static inline PVal pn_float(double f) { PVal v; v.tag = PN_FLOAT; v.u.f = f; return v; }
static PStr pn_empty_str = { "", 0 };
static PVal pn_str_n(const char *data, size_t len) {
  if (len == 0) { PVal v; v.tag = PN_STR; v.u.s = &pn_empty_str; return v; }
  PStr *ps = (PStr*)malloc(sizeof(PStr) + len + 1);
  ps->data = (char*)(ps + 1);
  memcpy(ps->data, data, len);
  ps->data[len] = '\0'; ps->len = len;
  PVal v; v.tag = PN_STR; v.u.s = ps; return v;
}
static PVal pn_str(const char *c) { return pn_str_n(c ? c : "", c ? strlen(c) : 0); }
static PVal pn_list_new(void) {
  PList *pl = (PList*)malloc(sizeof(PList));
  pl->len = 0; pl->cap = 8; pl->items = (PVal*)malloc(sizeof(PVal) * 8);
  PVal v; v.tag = PN_LIST; v.u.l = pl; return v;
}
static PVal pn_list_push(PVal lv, PVal item) {
  if (lv.tag != PN_LIST) pn_die("push expects array");
  PList *pl = lv.u.l;
  if (pl->len >= pl->cap) { pl->cap *= 2; pl->items = (PVal*)realloc(pl->items, sizeof(PVal) * (size_t)pl->cap); }
  pl->items[pl->len++] = item; return pn_null();
}
static PVal pn_list_pop(PVal lv) {
  if (lv.tag != PN_LIST) pn_die("pop expects array");
  PList *pl = lv.u.l; if (pl->len <= 0) pn_die("pop from empty array");
  return pl->items[--pl->len];
}
static PVal pn_dict_new(void) {
  PDict *pd = (PDict*)malloc(sizeof(PDict));
  pd->len = 0; pd->cap = 8; pd->buckets = NULL; pd->nbuckets = 0;
  pd->keys = (PVal*)malloc(sizeof(PVal) * 8);
  pd->vals = (PVal*)malloc(sizeof(PVal) * 8);
  PVal v; v.tag = PN_DICT; v.u.d = pd; return v;
}
static inline int pn_truthy(PVal v) {
  switch (v.tag) {
    case PN_NULL: return 0;
    case PN_BOOL: case PN_INT: return v.u.i != 0;
    case PN_FLOAT: return v.u.f != 0.0;
    case PN_STR: return v.u.s->len != 0;
    case PN_LIST: return v.u.l->len != 0;
    case PN_DICT: return 1;
  } return 0;
}
static int pn_eq(PVal a, PVal b) {
  if (a.tag == PN_NULL && b.tag == PN_NULL) return 1;
  if (a.tag == PN_BOOL && b.tag == PN_BOOL) return a.u.i == b.u.i;
  if (a.tag == PN_INT && b.tag == PN_INT) return a.u.i == b.u.i;
  if (a.tag == PN_FLOAT && b.tag == PN_FLOAT) return a.u.f == b.u.f;
  if (a.tag == PN_INT && b.tag == PN_FLOAT) return (double)a.u.i == b.u.f;
  if (a.tag == PN_FLOAT && b.tag == PN_INT) return a.u.f == (double)b.u.i;
  if (a.tag == PN_STR && b.tag == PN_STR) return a.u.s->len == b.u.s->len && (a.u.s->len == 0 || memcmp(a.u.s->data, b.u.s->data, a.u.s->len) == 0);
  if (a.tag == PN_LIST && b.tag == PN_LIST) {
    if (a.u.l->len != b.u.l->len) return 0;
    for (int64_t i = 0; i < a.u.l->len; i++) if (!pn_eq(a.u.l->items[i], b.u.l->items[i])) return 0;
    return 1;
  }
  if (a.tag == PN_DICT && b.tag == PN_DICT) {
    if (a.u.d->len != b.u.d->len) return 0;
    for (int64_t i = 0; i < a.u.d->len; i++) {
      int found = 0;
      for (int64_t j = 0; j < b.u.d->len; j++) if (pn_eq(a.u.d->keys[i], b.u.d->keys[j])) { if (!pn_eq(a.u.d->vals[i], b.u.d->vals[j])) return 0; found = 1; break; }
      if (!found) return 0;
    } return 1;
  }
  return 0;
}
static uint64_t pn_mix64(uint64_t x) {
  x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
  x ^= x >> 27; x *= 0x94d049bb133111ebULL;
  return x ^ (x >> 31);
}
static int pn_hash_key(PVal k, uint64_t *out) {
  if (k.tag == PN_STR) {
    uint64_t h = 1469598103934665603ULL;
    const unsigned char *p = (const unsigned char*)k.u.s->data;
    for (size_t i = 0; i < k.u.s->len; i++) { h ^= p[i]; h *= 1099511628211ULL; }
    *out = h; return 1;
  }
  if (k.tag == PN_INT) { *out = pn_mix64((uint64_t)k.u.i ^ 0x11111111ULL); return 1; }
  if (k.tag == PN_FLOAT) {
    double f = k.u.f;
    if (f == 0.0) f = 0.0;
    if (isfinite(f) && floor(f) == f && f >= -9223372036854774784.0 && f <= 9223372036854774784.0) {
      *out = pn_mix64((uint64_t)(int64_t)f ^ 0x11111111ULL); return 1;
    }
    uint64_t bits = 0; memcpy(&bits, &f, sizeof(bits));
    *out = pn_mix64(bits ^ 0x22222222ULL); return 1;
  }
  if (k.tag == PN_BOOL) { *out = pn_mix64((uint64_t)k.u.i ^ 0x33333333ULL); return 1; }
  if (k.tag == PN_NULL) { *out = 0x44444444ULL; return 1; }
  return 0;
}
static void pn_dict_rehash(PDict *pd, int64_t nb) {
  int64_t *b = (int64_t*)calloc((size_t)nb, sizeof(int64_t));
  uint64_t mask = (uint64_t)(nb - 1);
  for (int64_t i = 0; i < pd->len; i++) {
    uint64_t h = 0; if (!pn_hash_key(pd->keys[i], &h)) continue;
    uint64_t slot = h & mask;
    while (b[slot] != 0) slot = (slot + 1) & mask;
    b[slot] = i + 1;
  }
  free(pd->buckets); pd->buckets = b; pd->nbuckets = nb;
}
static int64_t pn_dict_find(PDict *pd, PVal k) {
  if (pd->buckets) {
    uint64_t h = 0;
    if (pn_hash_key(k, &h)) {
      uint64_t mask = (uint64_t)(pd->nbuckets - 1);
      uint64_t slot = h & mask;
      while (pd->buckets[slot] != 0) {
        int64_t idx = pd->buckets[slot] - 1;
        if (pn_eq(pd->keys[idx], k)) return idx;
        slot = (slot + 1) & mask;
      }
      return -1;
    }
  }
  for (int64_t i = 0; i < pd->len; i++) if (pn_eq(pd->keys[i], k)) return i;
  return -1;
}
static PVal pn_dict_set(PVal dv, PVal k, PVal v) {
  if (dv.tag != PN_DICT) pn_die("dict set expects dict");
  PDict *pd = dv.u.d;
  int64_t idx = pn_dict_find(pd, k);
  if (idx >= 0) { pd->vals[idx] = v; return v; }
  if (pd->len >= pd->cap) { pd->cap *= 2; pd->keys = (PVal*)realloc(pd->keys, sizeof(PVal) * (size_t)pd->cap); pd->vals = (PVal*)realloc(pd->vals, sizeof(PVal) * (size_t)pd->cap); }
  int64_t ni = pd->len;
  pd->keys[ni] = k; pd->vals[ni] = v; pd->len++;
  if (!pd->buckets && pd->len >= 12) { pn_dict_rehash(pd, 32); }
  else if (pd->buckets) {
    if (pd->len * 2 >= pd->nbuckets) pn_dict_rehash(pd, pd->nbuckets * 2);
    else {
      uint64_t h = 0;
      if (pn_hash_key(k, &h)) {
        uint64_t mask = (uint64_t)(pd->nbuckets - 1);
        uint64_t slot = h & mask;
        while (pd->buckets[slot] != 0) slot = (slot + 1) & mask;
        pd->buckets[slot] = ni + 1;
      }
    }
  }
  return v;
}
static PVal pn_dict_get(PVal dv, PVal k) {
  if (dv.tag != PN_DICT) pn_die("dict get expects dict");
  PDict *pd = dv.u.d;
  int64_t idx = pn_dict_find(pd, k);
  return idx >= 0 ? pd->vals[idx] : pn_null();
}
static PVal pn_dict_has(PVal dv, PVal k) {
  if (dv.tag != PN_DICT) return pn_bool(0);
  return pn_bool(pn_dict_find(dv.u.d, k) >= 0);
}
typedef struct PBuf { char *data; size_t len; size_t cap; } PBuf;
static void pb_add(PBuf *b, const char *s, size_t n) {
  if (b->len + n + 1 > b->cap) { size_t nc = b->cap ? b->cap * 2 : 64; while (nc < b->len + n + 1) nc *= 2; b->data = (char*)realloc(b->data, nc); b->cap = nc; }
  if (n > 0) memcpy(b->data + b->len, s, n); b->len += n; b->data[b->len] = '\0';
}
static void pn_fmt(PBuf *b, PVal v) {
  char tmp[128];
  switch (v.tag) {
    case PN_NULL: pb_add(b, "null", 4); break;
    case PN_BOOL: if (v.u.i) pb_add(b, "true", 4); else pb_add(b, "false", 5); break;
    case PN_INT: snprintf(tmp, sizeof(tmp), "%lld", (long long)v.u.i); pb_add(b, tmp, strlen(tmp)); break;
    case PN_FLOAT: {
      snprintf(tmp, sizeof(tmp), "%.15g", v.u.f);
      if (!strchr(tmp, '.') && !strchr(tmp, 'e') && !strchr(tmp, 'E') && isfinite(v.u.f)) strcat(tmp, ".0");
      pb_add(b, tmp, strlen(tmp)); break;
    }
    case PN_STR: pb_add(b, v.u.s->data, v.u.s->len); break;
    case PN_LIST: {
      pb_add(b, "[", 1);
      for (int64_t i = 0; i < v.u.l->len; i++) { if (i > 0) pb_add(b, ", ", 2); pn_fmt(b, v.u.l->items[i]); }
      pb_add(b, "]", 1); break;
    }
    case PN_DICT: {
      pb_add(b, "{", 1);
      for (int64_t i = 0; i < v.u.d->len; i++) { if (i > 0) pb_add(b, ", ", 2); pn_fmt(b, v.u.d->keys[i]); pb_add(b, ": ", 2); pn_fmt(b, v.u.d->vals[i]); }
      pb_add(b, "}", 1); break;
    }
  }
}
static PVal pn_to_str(PVal v) { if (v.tag == PN_STR) return v; PBuf b = {NULL,0,0}; pn_fmt(&b, v); PVal r = pn_str_n(b.data ? b.data : "", b.len); free(b.data); return r; }
static PVal pn_print(PVal *args, int n) {
  for (int i = 0; i < n; i++) { if (i > 0) putchar(' '); PVal s = pn_to_str(args[i]); fwrite(s.u.s->data, 1, s.u.s->len, stdout); }
  putchar('\n'); fflush(stdout); return pn_null();
}
static double pn_num(PVal v) { if (v.tag == PN_INT) return (double)v.u.i; if (v.tag == PN_FLOAT) return v.u.f; pn_die("expected number"); return 0.0; }
static PVal pn_add(PVal a, PVal b) {
  if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i + b.u.i);
  if (a.tag == PN_STR || b.tag == PN_STR) {
    PVal sa = pn_to_str(a), sb = pn_to_str(b);
    size_t nl = sa.u.s->len + sb.u.s->len;
    if (nl == 0) { PVal r; r.tag = PN_STR; r.u.s = &pn_empty_str; return r; }
    PStr *ps = (PStr*)malloc(sizeof(PStr) + nl + 1);
    ps->data = (char*)(ps + 1); ps->len = nl;
    if (sa.u.s->len > 0) memcpy(ps->data, sa.u.s->data, sa.u.s->len);
    if (sb.u.s->len > 0) memcpy(ps->data + sa.u.s->len, sb.u.s->data, sb.u.s->len);
    ps->data[nl] = '\0';
    PVal r; r.tag = PN_STR; r.u.s = ps; return r;
  }
  if (a.tag == PN_LIST && b.tag == PN_LIST) {
    PVal r = pn_list_new();
    for (int64_t i = 0; i < a.u.l->len; i++) pn_list_push(r, a.u.l->items[i]);
    for (int64_t i = 0; i < b.u.l->len; i++) pn_list_push(r, b.u.l->items[i]);
    return r;
  }
  return pn_float(pn_num(a) + pn_num(b));
}
static PVal pn_sub(PVal a, PVal b) { if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i - b.u.i); return pn_float(pn_num(a) - pn_num(b)); }
static PVal pn_mul(PVal a, PVal b) { if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i * b.u.i); return pn_float(pn_num(a) * pn_num(b)); }
static PVal pn_div(PVal a, PVal b) {
  if (a.tag == PN_INT && b.tag == PN_INT) {
    if (b.u.i == 0) pn_die("division by zero");
    int64_t q = a.u.i / b.u.i, r = a.u.i % b.u.i;
    if (r != 0 && ((r < 0) != (b.u.i < 0))) q--;
    return pn_int(q);
  }
  double y = pn_num(b); if (y == 0.0) pn_die("division by zero");
  return pn_float(pn_num(a) / y);
}
static PVal pn_fdiv(PVal a, PVal b) {
  if (a.tag == PN_INT && b.tag == PN_INT) {
    if (b.u.i == 0) pn_die("division by zero");
    int64_t q = a.u.i / b.u.i, r = a.u.i % b.u.i;
    if (r != 0 && ((r < 0) != (b.u.i < 0))) q--;
    return pn_int(q);
  }
  double y = pn_num(b); if (y == 0.0) pn_die("division by zero");
  return pn_float(floor(pn_num(a) / y));
}
static PVal pn_mod(PVal a, PVal b) {
  if (a.tag == PN_INT && b.tag == PN_INT) {
    if (b.u.i == 0) pn_die("modulo by zero");
    int64_t r = a.u.i % b.u.i;
    if (r != 0 && ((r < 0) != (b.u.i < 0))) r += b.u.i;
    return pn_int(r);
  }
  double x = pn_num(a), y = pn_num(b); double r = fmod(x, y);
  if (r != 0.0 && ((r < 0.0) != (y < 0.0))) r += y;
  return pn_float(r);
}
static int pn_cmp(PVal a, PVal b) {
  if (a.tag == PN_INT && b.tag == PN_INT) return a.u.i < b.u.i ? -1 : (a.u.i > b.u.i ? 1 : 0);
  if (a.tag == PN_STR && b.tag == PN_STR) {
    size_t m = a.u.s->len < b.u.s->len ? a.u.s->len : b.u.s->len;
    int c = m ? memcmp(a.u.s->data, b.u.s->data, m) : 0;
    return c != 0 ? c : (a.u.s->len < b.u.s->len ? -1 : (a.u.s->len > b.u.s->len ? 1 : 0));
  }
  double x = pn_num(a), y = pn_num(b); return x < y ? -1 : (x > y ? 1 : 0);
}
static PVal pn_neg(PVal a) { if (a.tag == PN_INT) return pn_int(-a.u.i); return pn_float(-pn_num(a)); }
static size_t pn_utf8_len(const char *s, size_t n) { size_t c = 0; for (size_t i = 0; i < n; i++) if (((unsigned char)s[i] & 0xC0) != 0x80) c++; return c; }
static size_t pn_utf8_byte_off(const char *s, size_t n, int64_t idx) {
  if (idx <= 0) return 0; int64_t c = 0;
  for (size_t i = 0; i < n; i++) { if (((unsigned char)s[i] & 0xC0) != 0x80) { if (c == idx) return i; c++; } }
  return n;
}
static PVal pn_len(PVal v) {
  if (v.tag == PN_STR) return pn_int((int64_t)pn_utf8_len(v.u.s->data, v.u.s->len));
  if (v.tag == PN_LIST) return pn_int(v.u.l->len);
  if (v.tag == PN_DICT) return pn_int(v.u.d->len);
  pn_die("len() unsupported type"); return pn_int(0);
}
static PVal pn_get(PVal obj, PVal idx) {
  if (obj.tag == PN_LIST) { int64_t i = idx.u.i; if (i < 0 || i >= obj.u.l->len) pn_die("list index out of range"); return obj.u.l->items[i]; }
  if (obj.tag == PN_DICT) return pn_dict_get(obj, idx);
  if (obj.tag == PN_STR) {
    size_t b0 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, idx.u.i);
    size_t b1 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, idx.u.i + 1);
    if (b0 >= obj.u.s->len) pn_die("string index out of range");
    return pn_str_n(obj.u.s->data + b0, b1 - b0);
  }
  pn_die("cannot index value"); return pn_null();
}
static PVal pn_set(PVal obj, PVal idx, PVal val) {
  if (obj.tag == PN_LIST) { int64_t i = idx.u.i; if (i < 0 || i >= obj.u.l->len) pn_die("list index out of range"); obj.u.l->items[i] = val; return val; }
  if (obj.tag == PN_DICT) return pn_dict_set(obj, idx, val);
  pn_die("cannot assign index"); return pn_null();
}
static PVal pn_to_int(PVal v) {
  if (v.tag == PN_INT) return v;
  if (v.tag == PN_FLOAT) return pn_int((int64_t)v.u.f);
  if (v.tag == PN_BOOL) return pn_int(v.u.i);
  if (v.tag == PN_STR) return pn_int(strtoll(v.u.s->data, NULL, 10));
  pn_die("int() unsupported type"); return pn_int(0);
}
static PVal pn_to_float(PVal v) {
  if (v.tag == PN_FLOAT) return v;
  if (v.tag == PN_INT || v.tag == PN_BOOL) return pn_float((double)v.u.i);
  if (v.tag == PN_STR) return pn_float(strtod(v.u.s->data, NULL));
  pn_die("float() unsupported type"); return pn_float(0.0);
}
static PVal pn_abs(PVal v) { if (v.tag == PN_INT) return pn_int(v.u.i < 0 ? -v.u.i : v.u.i); return pn_float(fabs(pn_num(v))); }
static PVal pn_min(PVal *args, int n) {
  if (n == 1 && args[0].tag == PN_LIST) { PList *l = args[0].u.l; PVal m = l->items[0]; for (int64_t i = 1; i < l->len; i++) if (pn_cmp(l->items[i], m) < 0) m = l->items[i]; return m; }
  PVal m = args[0]; for (int i = 1; i < n; i++) if (pn_cmp(args[i], m) < 0) m = args[i]; return m;
}
static PVal pn_max(PVal *args, int n) {
  if (n == 1 && args[0].tag == PN_LIST) { PList *l = args[0].u.l; PVal m = l->items[0]; for (int64_t i = 1; i < l->len; i++) if (pn_cmp(l->items[i], m) > 0) m = l->items[i]; return m; }
  PVal m = args[0]; for (int i = 1; i < n; i++) if (pn_cmp(args[i], m) > 0) m = args[i]; return m;
}
static PVal pn_sum(PVal lv) {
  int64_t si = 0; double sf = 0.0; int flt = 0;
  for (int64_t i = 0; i < lv.u.l->len; i++) { PVal x = lv.u.l->items[i]; if (x.tag == PN_FLOAT) { if (!flt) { sf = (double)si; flt = 1; } sf += x.u.f; } else if (flt) sf += (double)x.u.i; else si += x.u.i; }
  return flt ? pn_float(sf) : pn_int(si);
}
static PVal pn_type_of(PVal v) {
  switch (v.tag) {
    case PN_NULL: return pn_str("null"); case PN_BOOL: return pn_str("bool");
    case PN_INT: return pn_str("int"); case PN_FLOAT: return pn_str("float");
    case PN_STR: return pn_str("string"); case PN_LIST: return pn_str("array");
    case PN_DICT: return pn_str("dict");
  } return pn_str("any");
}
static PVal pn_ord(PVal s) { return pn_int((unsigned char)s.u.s->data[0]); }
static PVal pn_chr(PVal c) {
  int64_t cp = c.u.i;
  char buf[4];
  if (cp < 0) cp = 0;
  if (cp < 0x80) { buf[0] = (char)cp; return pn_str_n(buf, 1); }
  if (cp < 0x800) { buf[0] = (char)(0xC0 | (cp >> 6)); buf[1] = (char)(0x80 | (cp & 0x3F)); return pn_str_n(buf, 2); }
  if (cp < 0x10000) { buf[0] = (char)(0xE0 | (cp >> 12)); buf[1] = (char)(0x80 | ((cp >> 6) & 0x3F)); buf[2] = (char)(0x80 | (cp & 0x3F)); return pn_str_n(buf, 3); }
  if (cp <= 0x10FFFF) { buf[0] = (char)(0xF0 | (cp >> 18)); buf[1] = (char)(0x80 | ((cp >> 12) & 0x3F)); buf[2] = (char)(0x80 | ((cp >> 6) & 0x3F)); buf[3] = (char)(0x80 | (cp & 0x3F)); return pn_str_n(buf, 4); }
  buf[0] = '?'; return pn_str_n(buf, 1);
}
static PVal pn_utf8_bytes(PVal s) {
  PVal l = pn_list_new();
  for (size_t i = 0; i < s.u.s->len; i++) pn_list_push(l, pn_int((unsigned char)s.u.s->data[i]));
  return l;
}
static PVal pn_utf8_string(PVal l) {
  size_t n = (size_t)l.u.l->len; char *buf = (char*)malloc(n + 1);
  for (size_t i = 0; i < n; i++) buf[i] = (char)(l.u.l->items[i].u.i & 0xFF);
  buf[n] = '\0'; PVal r = pn_str_n(buf, n); free(buf); return r;
}
static PVal pn_substring(PVal s, PVal a, PVal b) {
  size_t b0 = pn_utf8_byte_off(s.u.s->data, s.u.s->len, a.u.i);
  size_t b1 = pn_utf8_byte_off(s.u.s->data, s.u.s->len, b.u.i);
  if (b1 < b0) b1 = b0;
  return pn_str_n(s.u.s->data + b0, b1 - b0);
}
static PVal pn_starts_with(PVal s, PVal p) {
  if (p.u.s->len > s.u.s->len) return pn_bool(0);
  return pn_bool(memcmp(s.u.s->data, p.u.s->data, p.u.s->len) == 0);
}
static PVal pn_ends_with(PVal s, PVal p) {
  if (p.u.s->len > s.u.s->len) return pn_bool(0);
  return pn_bool(memcmp(s.u.s->data + s.u.s->len - p.u.s->len, p.u.s->data, p.u.s->len) == 0);
}
static PVal pn_index_of(PVal s, PVal sub) {
  size_t sn = s.u.s->len, tn = sub.u.s->len;
  if (tn == 0) return pn_int(0);
  if (tn > sn) return pn_int(-1);
  const char *sp = s.u.s->data, *tp = sub.u.s->data;
  size_t lim = sn - tn;
  for (size_t i = 0; i <= lim; i++) {
    if (sp[i] == tp[0] && (tn == 1 || memcmp(sp + i, tp, tn) == 0)) {
      return pn_int((int64_t)pn_utf8_len(sp, i));
    }
  }
  return pn_int(-1);
}
static PVal pn_trim(PVal s) {
  size_t a = 0, b = s.u.s->len;
  while (a < b && isspace((unsigned char)s.u.s->data[a])) a++;
  while (b > a && isspace((unsigned char)s.u.s->data[b - 1])) b--;
  return pn_str_n(s.u.s->data + a, b - a);
}
static PVal pn_lower(PVal s) {
  size_t n = s.u.s->len; char *buf = (char*)malloc(n + 1);
  for (size_t i = 0; i < n; i++) buf[i] = (char)tolower((unsigned char)s.u.s->data[i]);
  buf[n] = '\0'; PVal r = pn_str_n(buf, n); free(buf); return r;
}
static PVal pn_upper(PVal s) {
  size_t n = s.u.s->len; char *buf = (char*)malloc(n + 1);
  for (size_t i = 0; i < n; i++) buf[i] = (char)toupper((unsigned char)s.u.s->data[i]);
  buf[n] = '\0'; PVal r = pn_str_n(buf, n); free(buf); return r;
}
static PVal pn_split(PVal s, PVal sep) {
  PVal out = pn_list_new(); const char *src = s.u.s->data; size_t sl = s.u.s->len;
  const char *d = sep.u.s->data; size_t dl = sep.u.s->len;
  if (dl == 0) { pn_list_push(out, s); return out; }
  size_t start = 0;
  for (size_t i = 0; i + dl <= sl; ) {
    if (memcmp(src + i, d, dl) == 0) { pn_list_push(out, pn_str_n(src + start, i - start)); i += dl; start = i; }
    else i++;
  }
  pn_list_push(out, pn_str_n(src + start, sl - start)); return out;
}
static PVal pn_join(PVal lv, PVal sep) {
  PBuf b = {NULL,0,0};
  for (int64_t i = 0; i < lv.u.l->len; i++) {
    if (i > 0) pb_add(&b, sep.u.s->data, sep.u.s->len);
    PVal s = pn_to_str(lv.u.l->items[i]); pb_add(&b, s.u.s->data, s.u.s->len);
  }
  PVal r = pn_str_n(b.data ? b.data : "", b.len); free(b.data); return r;
}
static PVal pn_replace(PVal s, PVal oldv, PVal newv) {
  if (oldv.u.s->len == 0) return s;
  PBuf b = {NULL,0,0}; const char *src = s.u.s->data; size_t sl = s.u.s->len, ol = oldv.u.s->len;
  for (size_t i = 0; i < sl; ) {
    if (i + ol <= sl && memcmp(src + i, oldv.u.s->data, ol) == 0) { pb_add(&b, newv.u.s->data, newv.u.s->len); i += ol; }
    else { pb_add(&b, src + i, 1); i++; }
  }
  PVal r = pn_str_n(b.data ? b.data : "", b.len); free(b.data); return r;
}
static PVal pn_range(PVal *args, int n) {
  int64_t start = 0, stop = 0, step = 1;
  if (n == 1) stop = args[0].u.i;
  else if (n == 2) { start = args[0].u.i; stop = args[1].u.i; }
  else { start = args[0].u.i; stop = args[1].u.i; step = args[2].u.i; }
  PVal out = pn_list_new();
  if (step > 0) for (int64_t i = start; i < stop; i += step) pn_list_push(out, pn_int(i));
  else if (step < 0) for (int64_t i = start; i > stop; i += step) pn_list_push(out, pn_int(i));
  return out;
}
static PVal pn_file_exists(PVal p) { FILE *f = fopen(p.u.s->data, "rb"); if (f) { fclose(f); return pn_bool(1); } return pn_bool(0); }
static PVal pn_read_file(PVal p) {
  FILE *f = fopen(p.u.s->data, "rb"); if (!f) pn_die("cannot read file");
  PBuf b = {NULL,0,0}; char tmp[4096]; size_t g;
  while ((g = fread(tmp, 1, sizeof(tmp), f)) > 0) pb_add(&b, tmp, g);
  fclose(f); PVal r = pn_str_n(b.data ? b.data : "", b.len); free(b.data); return r;
}
static PVal pn_write_file(PVal p, PVal data) {
  FILE *f = fopen(p.u.s->data, "wb"); if (!f) pn_die("cannot write file");
  if (data.u.s->len > 0) fwrite(data.u.s->data, 1, data.u.s->len, f);
  fclose(f); return pn_null();
}
static PVal pn_append_file(PVal p, PVal data) {
  FILE *f = fopen(p.u.s->data, "ab"); if (!f) pn_die("cannot append file");
  if (data.u.s->len > 0) fwrite(data.u.s->data, 1, data.u.s->len, f);
  fclose(f); return pn_null();
}
static PVal pn_read_bytes(PVal p) {
  FILE *f = fopen(p.u.s->data, "rb"); if (!f) pn_die("cannot read file");
  PVal out = pn_list_new(); unsigned char tmp[4096]; size_t g;
  while ((g = fread(tmp, 1, sizeof(tmp), f)) > 0) for (size_t i = 0; i < g; i++) pn_list_push(out, pn_int((int64_t)tmp[i]));
  fclose(f); return out;
}
static PVal pn_write_bytes(PVal p, PVal lv) {
  FILE *f = fopen(p.u.s->data, "wb"); if (!f) pn_die("cannot write file");
  for (int64_t i = 0; i < lv.u.l->len; i++) { unsigned char b = (unsigned char)(lv.u.l->items[i].u.i & 0xFF); fwrite(&b, 1, 1, f); }
  fclose(f); return pn_int(lv.u.l->len);
}
static PVal pn_list_dir(PVal p) {
  DIR *d = opendir(p.u.s->data); if (!d) pn_die("cannot open directory");
  PVal out = pn_list_new(); struct dirent *ent;
  while ((ent = readdir(d)) != NULL) { if (strcmp(ent->d_name, ".") && strcmp(ent->d_name, "..")) pn_list_push(out, pn_str(ent->d_name)); }
  closedir(d); return out;
}
static PVal pn_make_dir(PVal p) { mkdir(p.u.s->data, 0755); return pn_null(); }
static PVal pn_getenv(PVal k) { const char *v = getenv(k.u.s->data); return v ? pn_str(v) : pn_null(); }
static PVal pn_getenv_or(PVal k, PVal d) { const char *v = getenv(k.u.s->data); return v ? pn_str(v) : d; }
static PVal pn_bit_and(PVal a, PVal b) { return pn_int(a.u.i & b.u.i); }
static PVal pn_bit_or(PVal a, PVal b) { return pn_int(a.u.i | b.u.i); }
static PVal pn_bit_xor(PVal a, PVal b) { return pn_int(a.u.i ^ b.u.i); }
static PVal pn_bit_not(PVal a) { return pn_int(~a.u.i); }
static PVal pn_bit_shl(PVal a, PVal b) { return pn_int((int64_t)((uint64_t)a.u.i << (b.u.i & 63))); }
static PVal pn_bit_shr(PVal a, PVal b) { return pn_int((int64_t)((uint64_t)a.u.i >> (b.u.i & 63))); }
static PVal pn_sqrt(PVal a) { return pn_float(sqrt(pn_num(a))); }
static PVal pn_sin(PVal a) { return pn_float(sin(pn_num(a))); }
static PVal pn_cos(PVal a) { return pn_float(cos(pn_num(a))); }
static PVal pn_floor(PVal a) { return pn_int((int64_t)floor(pn_num(a))); }
static PVal pn_ceil(PVal a) { return pn_int((int64_t)ceil(pn_num(a))); }
static PVal pn_exp(PVal a) { return pn_float(exp(pn_num(a))); }
static PVal pn_log(PVal a) { return pn_float(log(pn_num(a))); }
static PVal pn_tan(PVal a) { return pn_float(tan(pn_num(a))); }
static PVal pn_asin(PVal a) { return pn_float(asin(pn_num(a))); }
static PVal pn_acos(PVal a) { return pn_float(acos(pn_num(a))); }
static PVal pn_atan(PVal a) { return pn_float(atan(pn_num(a))); }
static PVal pn_atan2(PVal a, PVal b) { return pn_float(atan2(pn_num(a), pn_num(b))); }
static PVal pn_pow(PVal a, PVal b) { return pn_float(pow(pn_num(a), pn_num(b))); }
static PVal pn_round(PVal a) { return pn_int((int64_t)llround(pn_num(a))); }
static PVal pn_tcp_listen(PVal host, PVal port) {
  int fd = socket(AF_INET, SOCK_STREAM, 0);
  if (fd < 0) pn_die("socket() failed");
  int opt = 1; setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &opt, sizeof(opt));
  struct sockaddr_in addr; memset(&addr, 0, sizeof(addr));
  addr.sin_family = AF_INET; addr.sin_port = htons((uint16_t)port.u.i);
  if (inet_pton(AF_INET, host.u.s->data, &addr.sin_addr) <= 0) addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (bind(fd, (struct sockaddr*)&addr, sizeof(addr)) < 0) { close(fd); pn_die("bind() failed"); }
  if (listen(fd, 16) < 0) { close(fd); pn_die("listen() failed"); }
  return pn_int(fd);
}
static PVal pn_tcp_accept(PVal lfd) {
  int cfd = accept((int)lfd.u.i, NULL, NULL);
  if (cfd < 0) pn_die("accept() failed");
  return pn_int(cfd);
}
static PVal pn_tcp_connect(PVal host, PVal port) {
  int fd = socket(AF_INET, SOCK_STREAM, 0);
  if (fd < 0) pn_die("socket() failed");
  struct sockaddr_in addr; memset(&addr, 0, sizeof(addr));
  addr.sin_family = AF_INET; addr.sin_port = htons((uint16_t)port.u.i);
  if (inet_pton(AF_INET, host.u.s->data, &addr.sin_addr) <= 0) { close(fd); pn_die("invalid IPv4 address"); }
  if (connect(fd, (struct sockaddr*)&addr, sizeof(addr)) < 0) { close(fd); pn_die("connect() failed"); }
  return pn_int(fd);
}
static PVal pn_tcp_write(PVal fd, PVal data) {
  ssize_t n = send((int)fd.u.i, data.u.s->data, data.u.s->len, 0);
  if (n < 0) pn_die("send() failed");
  return pn_int((int64_t)n);
}
static PVal pn_tcp_read(PVal fd, PVal max_bytes) {
  int64_t cap = max_bytes.u.i > 0 ? max_bytes.u.i : 4096;
  if (cap > 65536) cap = 65536;
  char *buf = (char*)malloc((size_t)cap + 1);
  ssize_t n = recv((int)fd.u.i, buf, (size_t)cap, 0);
  if (n < 0) { free(buf); pn_die("recv() failed"); }
  buf[n] = '\0'; PVal r = pn_str_n(buf, (size_t)n); free(buf); return r;
}
static PVal pn_tcp_close(PVal fd) { close((int)fd.u.i); return pn_null(); }
static PVal pn_tcp_set_timeout(PVal fd, PVal ms) {
  struct timeval tv; tv.tv_sec = ms.u.i / 1000; tv.tv_usec = (ms.u.i % 1000) * 1000;
  setsockopt((int)fd.u.i, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
  setsockopt((int)fd.u.i, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));
  return pn_null();
}
static PVal pn_tcp_ready(PVal fd, PVal timeout_ms) {
  struct pollfd pfd; pfd.fd = (int)fd.u.i; pfd.events = POLLIN; pfd.revents = 0;
  int r = poll(&pfd, 1, (int)timeout_ms.u.i);
  return pn_bool(r > 0 && (pfd.revents & (POLLIN | POLLHUP | POLLERR)));
}
static PVal pn_tcp_bound_port(PVal fd) {
  struct sockaddr_in sa; socklen_t sl = sizeof(sa);
  if (getsockname((int)fd.u.i, (struct sockaddr*)&sa, &sl) != 0) return pn_int(-1);
  return pn_int((int64_t)ntohs(sa.sin_port));
}
static PVal pn_fs_rename(PVal src, PVal dst) { return pn_bool(rename(src.u.s->data, dst.u.s->data) == 0); }
static PVal pn_fs_is_dir(PVal p) { struct stat st; if (stat(p.u.s->data, &st) != 0) return pn_bool(0); return pn_bool(S_ISDIR(st.st_mode)); }
static PVal pn_fs_copy(PVal src, PVal dst) {
  FILE *in = fopen(src.u.s->data, "rb"); if (!in) return pn_bool(0);
  FILE *out = fopen(dst.u.s->data, "wb"); if (!out) { fclose(in); return pn_bool(0); }
  char buf[8192]; size_t n; int ok = 1;
  while ((n = fread(buf, 1, sizeof(buf), in)) > 0) { if (fwrite(buf, 1, n, out) != n) { ok = 0; break; } }
  fclose(in); if (fclose(out) != 0) ok = 0;
  return pn_bool(ok);
}
static PVal pn_tcp_poll_many(PVal fds, PVal timeout_ms) {
  PVal out = pn_list_new();
  if (fds.tag != PN_LIST || fds.u.l->len == 0) return out;
  nfds_t nf = (nfds_t)fds.u.l->len;
  struct pollfd *pfds = (struct pollfd*)malloc(sizeof(struct pollfd) * nf);
  for (nfds_t i = 0; i < nf; i++) { pfds[i].fd = (int)fds.u.l->items[i].u.i; pfds[i].events = POLLIN; pfds[i].revents = 0; }
  int r = poll(pfds, nf, (int)timeout_ms.u.i);
  if (r > 0) {
    for (nfds_t i = 0; i < nf; i++) {
      if (pfds[i].revents & (POLLIN | POLLHUP | POLLERR)) pn_list_push(out, fds.u.l->items[i]);
    }
  }
  free(pfds); return out;
}
static PVal pn_env_set(PVal k, PVal v) { return pn_bool(setenv(k.u.s->data, v.u.s->data, 1) == 0); }
static PVal pn_env_unset(PVal k) { return pn_bool(unsetenv(k.u.s->data) == 0); }
static PVal pn_cwd(void) { char buf[4096]; if (!getcwd(buf, sizeof(buf))) return pn_str(""); return pn_str(buf); }
static PVal pn_chdir(PVal p) { return pn_bool(chdir(p.u.s->data) == 0); }
static PVal pn_getpid(void) { return pn_int((int64_t)getpid()); }
static PVal pn_mono_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return pn_int((int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec); }
static PVal pn_random_bytes(PVal count) {
  int64_t n = count.u.i; if (n < 0) n = 0; if (n > 65536) n = 65536;
  FILE *f = fopen("/dev/urandom", "rb"); if (!f) pn_die("cannot open /dev/urandom");
  PVal out = pn_list_new(); unsigned char buf[256]; int64_t left = n;
  while (left > 0) {
    size_t want = (size_t)(left > 256 ? 256 : left);
    size_t got = fread(buf, 1, want, f); if (got == 0) { fclose(f); pn_die("urandom read failed"); }
    for (size_t i = 0; i < got; i++) pn_list_push(out, pn_int((int64_t)buf[i]));
    left -= (int64_t)got;
  } fclose(f); return out;
}
static PVal pn_random_int(PVal lo, PVal hi) {
  if (hi.u.i <= lo.u.i) return lo;
  uint64_t span = (uint64_t)hi.u.i - (uint64_t)lo.u.i + 1ULL;
  FILE *f = fopen("/dev/urandom", "rb"); if (!f) pn_die("cannot open /dev/urandom");
  uint64_t r = 0; if (fread(&r, 1, sizeof(r), f) != sizeof(r)) { fclose(f); pn_die("urandom read failed"); }
  fclose(f); return pn_int((int64_t)((uint64_t)lo.u.i + (span ? (r % span) : r)));
}
static PVal pn_sleep_ms(PVal ms) {
  if (ms.u.i <= 0) return pn_null();
  struct timespec req; req.tv_sec = ms.u.i / 1000; req.tv_nsec = (ms.u.i % 1000) * 1000000L;
  nanosleep(&req, NULL); return pn_null();
}
static PVal pn_fs_remove(PVal p) { return pn_bool(remove(p.u.s->data) == 0); }
static PVal pn_fs_size(PVal p) { struct stat st; if (stat(p.u.s->data, &st) != 0) return pn_int(-1); return pn_int((int64_t)st.st_size); }
static PVal pn_stdin_line(void) {
  PBuf b = {NULL,0,0}; int ch;
  while ((ch = fgetc(stdin)) != EOF && ch != '\n') { char c = (char)ch; pb_add(&b, &c, 1); }
  if (ch == EOF && b.len == 0) return pn_null();
  PVal r = pn_str_n(b.data ? b.data : "", b.len); free(b.data); return r;
}
static PVal pn_stdin_bytes(PVal count) {
  int64_t n = count.u.i; if (n <= 0) return pn_str("");
  char *buf = (char*)malloc((size_t)n + 1); size_t got = fread(buf, 1, (size_t)n, stdin);
  PVal r = pn_str_n(buf, got); free(buf); return r;
}
static PVal pn_stdout_raw(PVal s) {
  if (s.tag == PN_STR) { fwrite(s.u.s->data, 1, s.u.s->len, stdout); }
  else { PVal t = pn_to_str(s); fwrite(t.u.s->data, 1, t.u.s->len, stdout); }
  fflush(stdout); return pn_null();
}
static PVal pn_process_run(PVal cmd) {
  FILE *p = popen(cmd.u.s->data, "r");
  if (!p) pn_die("popen() failed");
  PBuf b = {NULL,0,0}; char tmp[1024]; size_t g;
  while ((g = fread(tmp, 1, sizeof(tmp), p)) > 0) pb_add(&b, tmp, g);
  int st = pclose(p);
  PVal out = pn_dict_new();
  pn_dict_set(out, pn_str("code"), pn_int(st));
  pn_dict_set(out, pn_str("stdout"), pn_str_n(b.data ? b.data : "", b.len));
  free(b.data); return out;
}
static PVal pn_args(void) {
  PVal out = pn_list_new();
  for (int i = 1; i < pn_argc; i++) pn_list_push(out, pn_str(pn_argv[i]));
  return out;
}
static PVal pn_now(void) {
  struct timespec ts; clock_gettime(CLOCK_REALTIME, &ts);
  return pn_float((double)ts.tv_sec + (double)ts.tv_nsec / 1e9);
}
static PVal pn_exit(PVal code) { fflush(stdout); fflush(stderr); exit((int)code.u.i); return pn_null(); }
static PVal pn_iter_keys(PVal v) {
  if (v.tag == PN_LIST) return v;
  if (v.tag == PN_DICT) { PVal l = pn_list_new(); for (int64_t i = 0; i < v.u.d->len; i++) pn_list_push(l, v.u.d->keys[i]); return l; }
  if (v.tag == PN_STR) { PVal l = pn_list_new(); int64_t n = (int64_t)pn_utf8_len(v.u.s->data, v.u.s->len); for (int64_t i = 0; i < n; i++) pn_list_push(l, pn_get(v, pn_int(i))); return l; }
  pn_die("value is not iterable"); return pn_list_new();
}

static PVal pv_SHA_MASK;
static PVal pv_SHA_K;
static PVal pv_SHA_HEX;
static PVal pv_VERSION;
static PVal pv_argv;
static PVal pv_cmd;
static PVal pv_path;
static PVal pv_as_json;
static PVal pv_strict;
static PVal pv_quiet;
static PVal pv_write_fmt;
static PVal pv_release;
static PVal pv_out_path;
static PVal pv_web_mode;
static PVal pv_web_title;
static PVal pv_web_width;
static PVal pv_web_height;
static PVal pv_i;
static PVal pv_source;
static PVal pv_t0;
static PVal pv_ctx;
static PVal pv_tokens;
static PVal pv_prog;
static PVal pv_elapsed_ms;

static PVal pf_make_context(PVal pv_path, PVal pv_source);
static PVal pf_report_error(PVal pv_ctx, PVal pv_code, PVal pv_message, PVal pv_line, PVal pv_col, PVal pv_help);
static PVal pf_report_warning(PVal pv_ctx, PVal pv_code, PVal pv_message, PVal pv_line, PVal pv_col, PVal pv_help);
static PVal pf_repeat_char(PVal pv_ch, PVal pv_count);
static PVal pf_json_escape(PVal pv_text);
static PVal pf_edit_distance(PVal pv_a, PVal pv_b);
static PVal pf_suggest_identifier(PVal pv_name, PVal pv_candidates);
static PVal pf_format_human(PVal pv_ctx);
static PVal pf_format_json(PVal pv_ctx, PVal pv_elapsed_ms);
static PVal pf_make_token(PVal pv_kind, PVal pv_value, PVal pv_line, PVal pv_col);
static PVal pf_is_keyword(PVal pv_word);
static PVal pf_slice_ascii(PVal pv_raw, PVal pv_start, PVal pv_end);
static PVal pf_tokenize(PVal pv_ctx);
static PVal pf_make_parser(PVal pv_ctx, PVal pv_tokens);
static PVal pf_peek(PVal pv_p);
static PVal pf_peek_nonl(PVal pv_p);
static PVal pf_advance(PVal pv_p);
static PVal pf_skip_newlines(PVal pv_p);
static PVal pf_match_op(PVal pv_p, PVal pv_op);
static PVal pf_match_kw(PVal pv_p, PVal pv_kw);
static PVal pf_expect_op(PVal pv_p, PVal pv_op, PVal pv_code, PVal pv_help);
static PVal pf_parse_type(PVal pv_p);
static PVal pf_parse(PVal pv_ctx, PVal pv_tokens);
static PVal pf_parse_block(PVal pv_p);
static PVal pf_parse_stmt(PVal pv_p);
static PVal pf_parse_expr(PVal pv_p);
static PVal pf_parse_or(PVal pv_p);
static PVal pf_parse_and(PVal pv_p);
static PVal pf_parse_eq(PVal pv_p);
static PVal pf_parse_cmp(PVal pv_p);
static PVal pf_parse_add(PVal pv_p);
static PVal pf_parse_mul(PVal pv_p);
static PVal pf_parse_unary(PVal pv_p);
static PVal pf_parse_postfix(PVal pv_p);
static PVal pf_parse_primary(PVal pv_p);
static PVal pf_summarize_program(PVal pv_prog);
static PVal pf_builtin_signatures(void);
static PVal pf_types_compatible(PVal pv_expected, PVal pv_actual);
static PVal pf_make_checker(PVal pv_ctx);
static PVal pf_push_scope(PVal pv_c);
static PVal pf_pop_scope(PVal pv_c);
static PVal pf_collect_names(PVal pv_c);
static PVal pf_lookup_var(PVal pv_c, PVal pv_name);
static PVal pf_define_var(PVal pv_c, PVal pv_name, PVal pv_ty, PVal pv_mutable, PVal pv_kind, PVal pv_line, PVal pv_col);
static PVal pf_always_returns(PVal pv_stmts);
static PVal pf_check(PVal pv_ctx, PVal pv_prog);
static PVal pf_check_stmts(PVal pv_c, PVal pv_stmts);
static PVal pf_check_stmt(PVal pv_c, PVal pv_s);
static PVal pf_check_expr(PVal pv_c, PVal pv_e);
static PVal pf_c_escape(PVal pv_text);
static PVal pf_c_type(PVal pv_ty);
static PVal pf_infer_type(PVal pv_state, PVal pv_e);
static PVal pf_emit_print(PVal pv_state, PVal pv_args);
static PVal pf_emit_expr(PVal pv_state, PVal pv_e);
static PVal pf_emit_stmt(PVal pv_state, PVal pv_s, PVal pv_indent);
static PVal pf_emit_c(PVal pv_prog);
static PVal pf_fast_scalar(PVal pv_t);
static PVal pf_fast_num(PVal pv_t);
static PVal pf_fast_copy(PVal pv_d);
static PVal pf_fast_expr(PVal pv_st, PVal pv_e);
static PVal pf_fast_block(PVal pv_st, PVal pv_stmts);
static PVal pf_fast_stmt(PVal pv_st, PVal pv_s);
static PVal pf_can_emit_fast(PVal pv_prog);
static PVal pf_runtime_c_header(void);
static PVal pf_c_str_escape(PVal pv_text);
static PVal pf_c_var(PVal pv_name);
static PVal pf_c_fn(PVal pv_name);
static PVal pf_next_tmp(PVal pv_state);
static PVal pf_dirname_simple(PVal pv_path);
static PVal pf_normalize_path(PVal pv_path);
static PVal pf_resolve_module(PVal pv_base_file, PVal pv_imp_path);
static PVal pf_collect_modules(PVal pv_file_path, PVal pv_visited, PVal pv_fn_nodes, PVal pv_main_stmts, PVal pv_is_entry);
static PVal pf_emit_full_expr(PVal pv_state, PVal pv_e);
static PVal pf_emit_full_stmt(PVal pv_state, PVal pv_s, PVal pv_indent, PVal pv_top_level);
static PVal pf_emit_full_bundle(PVal pv_entry_path);
static PVal pf_make_runtime(PVal pv_prog);
static PVal pf_vm_env_get(PVal pv_rt, PVal pv_name);
static PVal pf_vm_env_set(PVal pv_rt, PVal pv_name, PVal pv_value);
static PVal pf_run_block(PVal pv_rt, PVal pv_stmts);
static PVal pf_run_stmt(PVal pv_rt, PVal pv_s);
static PVal pf_eval_expr(PVal pv_rt, PVal pv_e);
static PVal pf_execute(PVal pv_prog);
static PVal pf_vm_new_session(void);
static PVal pf_vm_eval_program(PVal pv_rt, PVal pv_prog);
static PVal pf_web_runtime_js(void);
static PVal pf_js_hex4(PVal pv_n);
static PVal pf_js_u_escape(PVal pv_cp);
static PVal pf_js_str_escape(PVal pv_text);
static PVal pf_js_var(PVal pv_name);
static PVal pf_js_fn(PVal pv_name);
static PVal pf_js_num_lit(PVal pv_v);
static PVal pf_js_dirname(PVal pv_path);
static PVal pf_js_normalize(PVal pv_path);
static PVal pf_js_resolve_module(PVal pv_base_file, PVal pv_imp_path);
static PVal pf_js_collect(PVal pv_file_path, PVal pv_visited, PVal pv_fn_nodes, PVal pv_main_stmts, PVal pv_is_entry);
static PVal pf_js_emit_expr(PVal pv_state, PVal pv_e);
static PVal pf_js_emit_stmt(PVal pv_state, PVal pv_s, PVal pv_indent, PVal pv_top_level);
static PVal pf_emit_js_program(PVal pv_entry_path);
static PVal pf_emit_js_bundle(PVal pv_entry_path);
static PVal pf_js_html_escape(PVal pv_text);
static PVal pf_emit_web_bundle(PVal pv_entry_path, PVal pv_title, PVal pv_width, PVal pv_height);
static PVal pf_format_source(PVal pv_source);
static PVal pf_mj_hex_val(PVal pv_ch);
static PVal pf_mj_hex2(PVal pv_n);
static PVal pf_mj_esc(PVal pv_text);
static PVal pf_mj_dump(PVal pv_v);
static PVal pf_mj_skip(PVal pv_p);
static PVal pf_mj_str(PVal pv_p);
static PVal pf_mj_val(PVal pv_p);
static PVal pf_mj_parse(PVal pv_text);
static PVal pf_mcp_ok(PVal pv_id, PVal pv_result);
static PVal pf_mcp_err(PVal pv_id, PVal pv_code, PVal pv_message);
static PVal pf_mcp_text_result(PVal pv_id, PVal pv_text, PVal pv_is_err);
static PVal pf_mcp_tools_list(void);
static PVal pf_mcp_handle_tool(PVal pv_id, PVal pv_name, PVal pv_tool_args, PVal pv_version);
static PVal pf_run_mcp_server(PVal pv_version);
static PVal pf_lsp_send(PVal pv_msg, PVal pv_framed);
static PVal pf_lsp_reply(PVal pv_id, PVal pv_result, PVal pv_framed);
static PVal pf_lsp_error(PVal pv_id, PVal pv_code, PVal pv_message, PVal pv_framed);
static PVal pf_lsp_publish_diagnostics(PVal pv_uri, PVal pv_source, PVal pv_framed);
static PVal pf_lsp_word_at(PVal pv_source, PVal pv_line0, PVal pv_col0);
static PVal pf_lsp_builtin_docs(void);
static PVal pf_lsp_fmt_fn_sig(PVal pv_s);
static PVal pf_lsp_definition(PVal pv_uri, PVal pv_source, PVal pv_line0, PVal pv_col0);
static PVal pf_lsp_hover(PVal pv_source, PVal pv_line0, PVal pv_col0);
static PVal pf_lsp_completions(PVal pv_source);
static PVal pf_lsp_symbols(PVal pv_source);
static PVal pf_lsp_read_message(void);
static PVal pf_run_lsp_server(PVal pv_version);
static PVal pf_u32(PVal pv_x);
static PVal pf_rotr32(PVal pv_x, PVal pv_n);
static PVal pf_sha256_bytes(PVal pv_input_bytes);
static PVal pf_bytes_to_hex(PVal pv_bytes);
static PVal pf_sha256_hex(PVal pv_text);
static PVal pf_hmac_sha256_bytes(PVal pv_key_bytes, PVal pv_msg_bytes);
static PVal pf_hmac_sha256_hex(PVal pv_key, PVal pv_message);
static PVal pf_pkc_join(PVal pv_dir, PVal pv_name);
static PVal pf_pkc_sort_strings(PVal pv_items);
static PVal pf_pkc_init(PVal pv_argv);
static PVal pf_pkc_hash(PVal pv_argv);
static PVal pf_pkc_lock(PVal pv_argv);
static PVal pf_pkc_verify(PVal pv_argv);
static PVal pf_run_pkg_cli(PVal pv_argv);
static PVal pf_print_usage(void);
static PVal pf_repl_brace_delta(PVal pv_line);
static PVal pf_sort_strings(PVal pv_arr);

static PVal pf_make_context(PVal pv_path, PVal pv_source) {
  { PVal _rv = ({ PVal _d0 = pn_dict_new(); pn_dict_set(_d0, pn_str("path"), pv_path); pn_dict_set(_d0, pn_str("source"), pv_source); pn_dict_set(_d0, pn_str("lines"), pn_null()); pn_dict_set(_d0, pn_str("items"), pn_list_new()); pn_dict_set(_d0, pn_str("errors"), pn_int(0LL)); pn_dict_set(_d0, pn_str("warnings"), pn_int(0LL)); _d0; }); return _rv; }
  return pn_null();
}

static PVal pf_report_error(PVal pv_ctx, PVal pv_code, PVal pv_message, PVal pv_line, PVal pv_col, PVal pv_help) {
  (void)(pn_list_push(pn_get(pv_ctx, pn_str("items")), ({ PVal _d1 = pn_dict_new(); pn_dict_set(_d1, pn_str("severity"), pn_str("error")); pn_dict_set(_d1, pn_str("code"), pv_code); pn_dict_set(_d1, pn_str("message"), pv_message); pn_dict_set(_d1, pn_str("line"), pv_line); pn_dict_set(_d1, pn_str("col"), pv_col); pn_dict_set(_d1, pn_str("help"), pv_help); _d1; })));
  pn_set(pv_ctx, pn_str("errors"), ({ PVal _l2 = pn_get(pv_ctx, pn_str("errors")); PVal _r2 = pn_int(1LL); pn_add(_l2, _r2); }));
  return pn_null();
}

static PVal pf_report_warning(PVal pv_ctx, PVal pv_code, PVal pv_message, PVal pv_line, PVal pv_col, PVal pv_help) {
  (void)(pn_list_push(pn_get(pv_ctx, pn_str("items")), ({ PVal _d3 = pn_dict_new(); pn_dict_set(_d3, pn_str("severity"), pn_str("warning")); pn_dict_set(_d3, pn_str("code"), pv_code); pn_dict_set(_d3, pn_str("message"), pv_message); pn_dict_set(_d3, pn_str("line"), pv_line); pn_dict_set(_d3, pn_str("col"), pv_col); pn_dict_set(_d3, pn_str("help"), pv_help); _d3; })));
  pn_set(pv_ctx, pn_str("warnings"), ({ PVal _l4 = pn_get(pv_ctx, pn_str("warnings")); PVal _r4 = pn_int(1LL); pn_add(_l4, _r4); }));
  return pn_null();
}

static PVal pf_repeat_char(PVal pv_ch, PVal pv_count) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l5 = pv_i; PVal _r5 = pv_count; pn_bool(pn_cmp(_l5, _r5) < 0); }))) {
    pv_out = ({ PVal _l6 = pv_out; PVal _r6 = pv_ch; pn_add(_l6, _r6); });
    pv_i = ({ PVal _l7 = pv_i; PVal _r7 = pn_int(1LL); pn_add(_l7, _r7); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_json_escape(PVal pv_text) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  PVal pv_n = pn_len(pv_text);
  while (pn_truthy(({ PVal _l8 = pv_i; PVal _r8 = pv_n; pn_bool(pn_cmp(_l8, _r8) < 0); }))) {
    PVal pv_ch = pn_get(pv_text, pv_i);
    if (pn_truthy(({ PVal _l9 = pv_ch; PVal _r9 = pn_str("\\"); pn_bool(pn_eq(_l9, _r9)); }))) {
      pv_out = ({ PVal _l10 = pv_out; PVal _r10 = pn_str("\\\\"); pn_add(_l10, _r10); });
    } else {
      if (pn_truthy(({ PVal _l11 = pv_ch; PVal _r11 = pn_str("\""); pn_bool(pn_eq(_l11, _r11)); }))) {
        pv_out = ({ PVal _l12 = pv_out; PVal _r12 = pn_str("\\\""); pn_add(_l12, _r12); });
      } else {
        if (pn_truthy(({ PVal _l13 = pv_ch; PVal _r13 = pn_str("\n"); pn_bool(pn_eq(_l13, _r13)); }))) {
          pv_out = ({ PVal _l14 = pv_out; PVal _r14 = pn_str("\\n"); pn_add(_l14, _r14); });
        } else {
          if (pn_truthy(({ PVal _l15 = pv_ch; PVal _r15 = pn_str("\r"); pn_bool(pn_eq(_l15, _r15)); }))) {
            pv_out = ({ PVal _l16 = pv_out; PVal _r16 = pn_str("\\r"); pn_add(_l16, _r16); });
          } else {
            if (pn_truthy(({ PVal _l17 = pv_ch; PVal _r17 = pn_str("\t"); pn_bool(pn_eq(_l17, _r17)); }))) {
              pv_out = ({ PVal _l18 = pv_out; PVal _r18 = pn_str("\\t"); pn_add(_l18, _r18); });
            } else {
              pv_out = ({ PVal _l19 = pv_out; PVal _r19 = pv_ch; pn_add(_l19, _r19); });
            }
          }
        }
      }
    }
    pv_i = ({ PVal _l20 = pv_i; PVal _r20 = pn_int(1LL); pn_add(_l20, _r20); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_edit_distance(PVal pv_a, PVal pv_b) {
  PVal pv_la = pn_len(pv_a);
  PVal pv_lb = pn_len(pv_b);
  if (pn_truthy(({ PVal _l21 = pn_abs(({ PVal _l22 = pv_la; PVal _r22 = pv_lb; pn_sub(_l22, _r22); })); PVal _r21 = pn_int(2LL); pn_bool(pn_cmp(_l21, _r21) > 0); }))) {
    { PVal _rv = pn_int(99LL); return _rv; }
  }
  PVal pv_prev = pn_list_new();
  PVal pv_j = pn_int(0LL);
  while (pn_truthy(({ PVal _l23 = pv_j; PVal _r23 = pv_lb; pn_bool(pn_cmp(_l23, _r23) <= 0); }))) {
    (void)(pn_list_push(pv_prev, pv_j));
    pv_j = ({ PVal _l24 = pv_j; PVal _r24 = pn_int(1LL); pn_add(_l24, _r24); });
  }
  PVal pv_i = pn_int(1LL);
  while (pn_truthy(({ PVal _l25 = pv_i; PVal _r25 = pv_la; pn_bool(pn_cmp(_l25, _r25) <= 0); }))) {
    PVal pv_cur = ({ PVal _l26 = pn_list_new(); pn_list_push(_l26, pv_i); _l26; });
    PVal pv_k = pn_int(1LL);
    while (pn_truthy(({ PVal _l27 = pv_k; PVal _r27 = pv_lb; pn_bool(pn_cmp(_l27, _r27) <= 0); }))) {
      PVal pv_cost = pn_int(1LL);
      if (pn_truthy(({ PVal _l28 = pn_get(pv_a, ({ PVal _l29 = pv_i; PVal _r29 = pn_int(1LL); pn_sub(_l29, _r29); })); PVal _r28 = pn_get(pv_b, ({ PVal _l30 = pv_k; PVal _r30 = pn_int(1LL); pn_sub(_l30, _r30); })); pn_bool(pn_eq(_l28, _r28)); }))) {
        pv_cost = pn_int(0LL);
      }
      (void)(pn_list_push(pv_cur, pn_min((PVal[]){({ PVal _l31 = pn_list_new(); pn_list_push(_l31, ({ PVal _l32 = pn_get(pv_prev, pv_k); PVal _r32 = pn_int(1LL); pn_add(_l32, _r32); })); pn_list_push(_l31, ({ PVal _l33 = pn_get(pv_cur, ({ PVal _l34 = pv_k; PVal _r34 = pn_int(1LL); pn_sub(_l34, _r34); })); PVal _r33 = pn_int(1LL); pn_add(_l33, _r33); })); pn_list_push(_l31, ({ PVal _l35 = pn_get(pv_prev, ({ PVal _l36 = pv_k; PVal _r36 = pn_int(1LL); pn_sub(_l36, _r36); })); PVal _r35 = pv_cost; pn_add(_l35, _r35); })); _l31; })}, 1)));
      pv_k = ({ PVal _l37 = pv_k; PVal _r37 = pn_int(1LL); pn_add(_l37, _r37); });
    }
    pv_prev = pv_cur;
    pv_i = ({ PVal _l38 = pv_i; PVal _r38 = pn_int(1LL); pn_add(_l38, _r38); });
  }
  { PVal _rv = pn_get(pv_prev, pv_lb); return _rv; }
  return pn_null();
}

static PVal pf_suggest_identifier(PVal pv_name, PVal pv_candidates) {
  PVal pv_best = pn_str("");
  PVal pv_best_dist = pn_int(3LL);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l39 = pv_i; PVal _r39 = pn_len(pv_candidates); pn_bool(pn_cmp(_l39, _r39) < 0); }))) {
    PVal pv_candidate = pn_get(pv_candidates, pv_i);
    if (pn_truthy(({ PVal _l40 = pv_candidate; PVal _r40 = pv_name; pn_bool(!pn_eq(_l40, _r40)); }))) {
      PVal pv_dist = pf_edit_distance(pv_name, pv_candidate);
      if (pn_truthy(({ PVal _l41 = pv_dist; PVal _r41 = pv_best_dist; pn_bool(pn_cmp(_l41, _r41) < 0); }))) {
        pv_best_dist = pv_dist;
        pv_best = pv_candidate;
      }
    }
    pv_i = ({ PVal _l42 = pv_i; PVal _r42 = pn_int(1LL); pn_add(_l42, _r42); });
  }
  { PVal _rv = pv_best; return _rv; }
  return pn_null();
}

static PVal pf_format_human(PVal pv_ctx) {
  PVal pv_items = pn_get(pv_ctx, pn_str("items"));
  if (pn_truthy(({ PVal _l43 = pn_len(pv_items); PVal _r43 = pn_int(0LL); pn_bool(pn_eq(_l43, _r43)); }))) {
    { PVal _rv = pn_str(""); return _rv; }
  }
  if (pn_truthy(({ PVal _l44 = pn_get(pv_ctx, pn_str("lines")); PVal _r44 = pn_null(); pn_bool(pn_eq(_l44, _r44)); }))) {
    pn_set(pv_ctx, pn_str("lines"), pn_split(pn_get(pv_ctx, pn_str("source")), pn_str("\n")));
  }
  PVal pv_lines = pn_get(pv_ctx, pn_str("lines"));
  PVal pv_path = pn_get(pv_ctx, pn_str("path"));
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l45 = pv_i; PVal _r45 = pn_len(pv_items); pn_bool(pn_cmp(_l45, _r45) < 0); }))) {
    PVal pv_d = pn_get(pv_items, pv_i);
    PVal pv_line = pn_get(pv_d, pn_str("line"));
    PVal pv_col = pn_get(pv_d, pn_str("col"));
    pv_out = ({ PVal _l46 = ({ PVal _l47 = ({ PVal _l48 = ({ PVal _l49 = ({ PVal _l50 = ({ PVal _l51 = pv_out; PVal _r51 = pn_get(pv_d, pn_str("severity")); pn_add(_l51, _r51); }); PVal _r50 = pn_str("["); pn_add(_l50, _r50); }); PVal _r49 = pn_get(pv_d, pn_str("code")); pn_add(_l49, _r49); }); PVal _r48 = pn_str("]: "); pn_add(_l48, _r48); }); PVal _r47 = pn_get(pv_d, pn_str("message")); pn_add(_l47, _r47); }); PVal _r46 = pn_str("\n"); pn_add(_l46, _r46); });
    pv_out = ({ PVal _l52 = ({ PVal _l53 = ({ PVal _l54 = ({ PVal _l55 = ({ PVal _l56 = ({ PVal _l57 = ({ PVal _l58 = pv_out; PVal _r58 = pn_str("  --> "); pn_add(_l58, _r58); }); PVal _r57 = pv_path; pn_add(_l57, _r57); }); PVal _r56 = pn_str(":"); pn_add(_l56, _r56); }); PVal _r55 = pn_to_str(pv_line); pn_add(_l55, _r55); }); PVal _r54 = pn_str(":"); pn_add(_l54, _r54); }); PVal _r53 = pn_to_str(pv_col); pn_add(_l53, _r53); }); PVal _r52 = pn_str("\n"); pn_add(_l52, _r52); });
    if (pn_truthy(({ PVal _a59 = ({ PVal _l60 = pv_line; PVal _r60 = pn_int(1LL); pn_bool(pn_cmp(_l60, _r60) >= 0); }); pn_truthy(_a59) ? (({ PVal _l61 = pv_line; PVal _r61 = pn_len(pv_lines); pn_bool(pn_cmp(_l61, _r61) <= 0); })) : _a59; }))) {
      PVal pv_label = pn_to_str(pv_line);
      PVal pv_pad = pf_repeat_char(pn_str(" "), pn_len(pv_label));
      PVal pv_caret = pf_repeat_char(pn_str(" "), pn_max((PVal[]){({ PVal _l62 = pn_list_new(); pn_list_push(_l62, ({ PVal _l63 = pv_col; PVal _r63 = pn_int(1LL); pn_sub(_l63, _r63); })); pn_list_push(_l62, pn_int(0LL)); _l62; })}, 1));
      pv_out = ({ PVal _l64 = ({ PVal _l65 = pv_out; PVal _r65 = pv_pad; pn_add(_l65, _r65); }); PVal _r64 = pn_str(" |\n"); pn_add(_l64, _r64); });
      pv_out = ({ PVal _l66 = ({ PVal _l67 = ({ PVal _l68 = ({ PVal _l69 = pv_out; PVal _r69 = pv_label; pn_add(_l69, _r69); }); PVal _r68 = pn_str(" | "); pn_add(_l68, _r68); }); PVal _r67 = pn_get(pv_lines, ({ PVal _l70 = pv_line; PVal _r70 = pn_int(1LL); pn_sub(_l70, _r70); })); pn_add(_l67, _r67); }); PVal _r66 = pn_str("\n"); pn_add(_l66, _r66); });
      pv_out = ({ PVal _l71 = ({ PVal _l72 = ({ PVal _l73 = ({ PVal _l74 = pv_out; PVal _r74 = pv_pad; pn_add(_l74, _r74); }); PVal _r73 = pn_str(" | "); pn_add(_l73, _r73); }); PVal _r72 = pv_caret; pn_add(_l72, _r72); }); PVal _r71 = pn_str("^\n"); pn_add(_l71, _r71); });
    }
    if (pn_truthy(({ PVal _l75 = pn_len(pn_get(pv_d, pn_str("help"))); PVal _r75 = pn_int(0LL); pn_bool(pn_cmp(_l75, _r75) > 0); }))) {
      PVal pv_pad2 = pf_repeat_char(pn_str(" "), pn_len(pn_to_str(pv_line)));
      pv_out = ({ PVal _l76 = ({ PVal _l77 = ({ PVal _l78 = ({ PVal _l79 = pv_out; PVal _r79 = pv_pad2; pn_add(_l79, _r79); }); PVal _r78 = pn_str(" = help: "); pn_add(_l78, _r78); }); PVal _r77 = pn_get(pv_d, pn_str("help")); pn_add(_l77, _r77); }); PVal _r76 = pn_str("\n"); pn_add(_l76, _r76); });
    }
    pv_out = ({ PVal _l80 = pv_out; PVal _r80 = pn_str("\n"); pn_add(_l80, _r80); });
    pv_i = ({ PVal _l81 = pv_i; PVal _r81 = pn_int(1LL); pn_add(_l81, _r81); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_format_json(PVal pv_ctx, PVal pv_elapsed_ms) {
  PVal pv_items = pn_get(pv_ctx, pn_str("items"));
  PVal pv_entries = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l82 = pv_i; PVal _r82 = pn_len(pv_items); pn_bool(pn_cmp(_l82, _r82) < 0); }))) {
    PVal pv_d = pn_get(pv_items, pv_i);
    (void)(pn_list_push(pv_entries, ({ PVal _l83 = ({ PVal _l84 = ({ PVal _l85 = ({ PVal _l86 = ({ PVal _l87 = ({ PVal _l88 = ({ PVal _l89 = ({ PVal _l90 = ({ PVal _l91 = ({ PVal _l92 = ({ PVal _l93 = ({ PVal _l94 = pn_str("{\"severity\":\""); PVal _r94 = pf_json_escape(pn_get(pv_d, pn_str("severity"))); pn_add(_l94, _r94); }); PVal _r93 = pn_str("\",\"code\":\""); pn_add(_l93, _r93); }); PVal _r92 = pf_json_escape(pn_get(pv_d, pn_str("code"))); pn_add(_l92, _r92); }); PVal _r91 = pn_str("\",\"message\":\""); pn_add(_l91, _r91); }); PVal _r90 = pf_json_escape(pn_get(pv_d, pn_str("message"))); pn_add(_l90, _r90); }); PVal _r89 = pn_str("\",\"line\":"); pn_add(_l89, _r89); }); PVal _r88 = pn_to_str(pn_get(pv_d, pn_str("line"))); pn_add(_l88, _r88); }); PVal _r87 = pn_str(",\"col\":"); pn_add(_l87, _r87); }); PVal _r86 = pn_to_str(pn_get(pv_d, pn_str("col"))); pn_add(_l86, _r86); }); PVal _r85 = pn_str(",\"help\":\""); pn_add(_l85, _r85); }); PVal _r84 = pf_json_escape(pn_get(pv_d, pn_str("help"))); pn_add(_l84, _r84); }); PVal _r83 = pn_str("\"}"); pn_add(_l83, _r83); })));
    pv_i = ({ PVal _l95 = pv_i; PVal _r95 = pn_int(1LL); pn_add(_l95, _r95); });
  }
  PVal pv_ok = pn_str("true");
  if (pn_truthy(({ PVal _l96 = pn_get(pv_ctx, pn_str("errors")); PVal _r96 = pn_int(0LL); pn_bool(pn_cmp(_l96, _r96) > 0); }))) {
    pv_ok = pn_str("false");
  }
  { PVal _rv = ({ PVal _l97 = ({ PVal _l98 = ({ PVal _l99 = ({ PVal _l100 = ({ PVal _l101 = ({ PVal _l102 = ({ PVal _l103 = ({ PVal _l104 = ({ PVal _l105 = ({ PVal _l106 = ({ PVal _l107 = ({ PVal _l108 = pn_str("{\"ok\":"); PVal _r108 = pv_ok; pn_add(_l108, _r108); }); PVal _r107 = pn_str(",\"file\":\""); pn_add(_l107, _r107); }); PVal _r106 = pf_json_escape(pn_get(pv_ctx, pn_str("path"))); pn_add(_l106, _r106); }); PVal _r105 = pn_str("\",\"errors\":"); pn_add(_l105, _r105); }); PVal _r104 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l104, _r104); }); PVal _r103 = pn_str(",\"warnings\":"); pn_add(_l103, _r103); }); PVal _r102 = pn_to_str(pn_get(pv_ctx, pn_str("warnings"))); pn_add(_l102, _r102); }); PVal _r101 = pn_str(",\"elapsed_ms\":"); pn_add(_l101, _r101); }); PVal _r100 = pn_to_str(pv_elapsed_ms); pn_add(_l100, _r100); }); PVal _r99 = pn_str(",\"diagnostics\":["); pn_add(_l99, _r99); }); PVal _r98 = pn_join(pv_entries, pn_str(",")); pn_add(_l98, _r98); }); PVal _r97 = pn_str("]}"); pn_add(_l97, _r97); }); return _rv; }
  return pn_null();
}

static PVal pf_make_token(PVal pv_kind, PVal pv_value, PVal pv_line, PVal pv_col) {
  { PVal _rv = ({ PVal _d109 = pn_dict_new(); pn_dict_set(_d109, pn_str("kind"), pv_kind); pn_dict_set(_d109, pn_str("value"), pv_value); pn_dict_set(_d109, pn_str("line"), pv_line); pn_dict_set(_d109, pn_str("col"), pv_col); _d109; }); return _rv; }
  return pn_null();
}

static PVal pf_is_keyword(PVal pv_word) {
  PVal pv_n = pn_len(pv_word);
  if (pn_truthy(({ PVal _o110 = ({ PVal _l111 = pv_n; PVal _r111 = pn_int(2LL); pn_bool(pn_cmp(_l111, _r111) < 0); }); pn_truthy(_o110) ? _o110 : (({ PVal _l112 = pv_n; PVal _r112 = pn_int(9LL); pn_bool(pn_cmp(_l112, _r112) > 0); })); }))) {
    { PVal _rv = pn_bool(0); return _rv; }
  }
  if (pn_truthy(({ PVal _l113 = pv_n; PVal _r113 = pn_int(2LL); pn_bool(pn_eq(_l113, _r113)); }))) {
    { PVal _rv = ({ PVal _o114 = ({ PVal _o115 = ({ PVal _o116 = ({ PVal _o117 = ({ PVal _l118 = pv_word; PVal _r118 = pn_str("fn"); pn_bool(pn_eq(_l118, _r118)); }); pn_truthy(_o117) ? _o117 : (({ PVal _l119 = pv_word; PVal _r119 = pn_str("if"); pn_bool(pn_eq(_l119, _r119)); })); }); pn_truthy(_o116) ? _o116 : (({ PVal _l120 = pv_word; PVal _r120 = pn_str("in"); pn_bool(pn_eq(_l120, _r120)); })); }); pn_truthy(_o115) ? _o115 : (({ PVal _l121 = pv_word; PVal _r121 = pn_str("or"); pn_bool(pn_eq(_l121, _r121)); })); }); pn_truthy(_o114) ? _o114 : (({ PVal _l122 = pv_word; PVal _r122 = pn_str("as"); pn_bool(pn_eq(_l122, _r122)); })); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l123 = pv_n; PVal _r123 = pn_int(3LL); pn_bool(pn_eq(_l123, _r123)); }))) {
    { PVal _rv = ({ PVal _o124 = ({ PVal _o125 = ({ PVal _o126 = ({ PVal _o127 = ({ PVal _o128 = ({ PVal _o129 = ({ PVal _l130 = pv_word; PVal _r130 = pn_str("let"); pn_bool(pn_eq(_l130, _r130)); }); pn_truthy(_o129) ? _o129 : (({ PVal _l131 = pv_word; PVal _r131 = pn_str("var"); pn_bool(pn_eq(_l131, _r131)); })); }); pn_truthy(_o128) ? _o128 : (({ PVal _l132 = pv_word; PVal _r132 = pn_str("for"); pn_bool(pn_eq(_l132, _r132)); })); }); pn_truthy(_o127) ? _o127 : (({ PVal _l133 = pv_word; PVal _r133 = pn_str("and"); pn_bool(pn_eq(_l133, _r133)); })); }); pn_truthy(_o126) ? _o126 : (({ PVal _l134 = pv_word; PVal _r134 = pn_str("not"); pn_bool(pn_eq(_l134, _r134)); })); }); pn_truthy(_o125) ? _o125 : (({ PVal _l135 = pv_word; PVal _r135 = pn_str("div"); pn_bool(pn_eq(_l135, _r135)); })); }); pn_truthy(_o124) ? _o124 : (({ PVal _l136 = pv_word; PVal _r136 = pn_str("try"); pn_bool(pn_eq(_l136, _r136)); })); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l137 = pv_n; PVal _r137 = pn_int(4LL); pn_bool(pn_eq(_l137, _r137)); }))) {
    { PVal _rv = ({ PVal _o138 = ({ PVal _o139 = ({ PVal _o140 = ({ PVal _o141 = ({ PVal _o142 = ({ PVal _l143 = pv_word; PVal _r143 = pn_str("else"); pn_bool(pn_eq(_l143, _r143)); }); pn_truthy(_o142) ? _o142 : (({ PVal _l144 = pv_word; PVal _r144 = pn_str("true"); pn_bool(pn_eq(_l144, _r144)); })); }); pn_truthy(_o141) ? _o141 : (({ PVal _l145 = pv_word; PVal _r145 = pn_str("null"); pn_bool(pn_eq(_l145, _r145)); })); }); pn_truthy(_o140) ? _o140 : (({ PVal _l146 = pv_word; PVal _r146 = pn_str("enum"); pn_bool(pn_eq(_l146, _r146)); })); }); pn_truthy(_o139) ? _o139 : (({ PVal _l147 = pv_word; PVal _r147 = pn_str("impl"); pn_bool(pn_eq(_l147, _r147)); })); }); pn_truthy(_o138) ? _o138 : (({ PVal _l148 = pv_word; PVal _r148 = pn_str("from"); pn_bool(pn_eq(_l148, _r148)); })); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l149 = pv_n; PVal _r149 = pn_int(5LL); pn_bool(pn_eq(_l149, _r149)); }))) {
    { PVal _rv = ({ PVal _o150 = ({ PVal _o151 = ({ PVal _o152 = ({ PVal _o153 = ({ PVal _o154 = ({ PVal _o155 = ({ PVal _l156 = pv_word; PVal _r156 = pn_str("const"); pn_bool(pn_eq(_l156, _r156)); }); pn_truthy(_o155) ? _o155 : (({ PVal _l157 = pv_word; PVal _r157 = pn_str("while"); pn_bool(pn_eq(_l157, _r157)); })); }); pn_truthy(_o154) ? _o154 : (({ PVal _l158 = pv_word; PVal _r158 = pn_str("break"); pn_bool(pn_eq(_l158, _r158)); })); }); pn_truthy(_o153) ? _o153 : (({ PVal _l159 = pv_word; PVal _r159 = pn_str("false"); pn_bool(pn_eq(_l159, _r159)); })); }); pn_truthy(_o152) ? _o152 : (({ PVal _l160 = pv_word; PVal _r160 = pn_str("match"); pn_bool(pn_eq(_l160, _r160)); })); }); pn_truthy(_o151) ? _o151 : (({ PVal _l161 = pv_word; PVal _r161 = pn_str("catch"); pn_bool(pn_eq(_l161, _r161)); })); }); pn_truthy(_o150) ? _o150 : (({ PVal _l162 = pv_word; PVal _r162 = pn_str("throw"); pn_bool(pn_eq(_l162, _r162)); })); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l163 = pv_n; PVal _r163 = pn_int(6LL); pn_bool(pn_eq(_l163, _r163)); }))) {
    { PVal _rv = ({ PVal _o164 = ({ PVal _o165 = ({ PVal _o166 = ({ PVal _o167 = ({ PVal _l168 = pv_word; PVal _r168 = pn_str("return"); pn_bool(pn_eq(_l168, _r168)); }); pn_truthy(_o167) ? _o167 : (({ PVal _l169 = pv_word; PVal _r169 = pn_str("struct"); pn_bool(pn_eq(_l169, _r169)); })); }); pn_truthy(_o166) ? _o166 : (({ PVal _l170 = pv_word; PVal _r170 = pn_str("import"); pn_bool(pn_eq(_l170, _r170)); })); }); pn_truthy(_o165) ? _o165 : (({ PVal _l171 = pv_word; PVal _r171 = pn_str("export"); pn_bool(pn_eq(_l171, _r171)); })); }); pn_truthy(_o164) ? _o164 : (({ PVal _l172 = pv_word; PVal _r172 = pn_str("assert"); pn_bool(pn_eq(_l172, _r172)); })); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l173 = pv_n; PVal _r173 = pn_int(7LL); pn_bool(pn_eq(_l173, _r173)); }))) {
    { PVal _rv = ({ PVal _l174 = pv_word; PVal _r174 = pn_str("finally"); pn_bool(pn_eq(_l174, _r174)); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l175 = pv_n; PVal _r175 = pn_int(8LL); pn_bool(pn_eq(_l175, _r175)); }))) {
    { PVal _rv = ({ PVal _l176 = pv_word; PVal _r176 = pn_str("continue"); pn_bool(pn_eq(_l176, _r176)); }); return _rv; }
  }
  { PVal _rv = ({ PVal _l177 = pv_word; PVal _r177 = pn_str("interface"); pn_bool(pn_eq(_l177, _r177)); }); return _rv; }
  return pn_null();
}

static PVal pf_slice_ascii(PVal pv_raw, PVal pv_start, PVal pv_end) {
  PVal pv_buf = pn_list_new();
  PVal pv_i = pv_start;
  while (pn_truthy(({ PVal _l178 = pv_i; PVal _r178 = pv_end; pn_bool(pn_cmp(_l178, _r178) < 0); }))) {
    (void)(pn_list_push(pv_buf, pn_get(pv_raw, pv_i)));
    pv_i = ({ PVal _l179 = pv_i; PVal _r179 = pn_int(1LL); pn_add(_l179, _r179); });
  }
  { PVal _rv = pn_utf8_string(pv_buf); return _rv; }
  return pn_null();
}

static PVal pf_tokenize(PVal pv_ctx) {
  PVal pv_raw = pn_utf8_bytes(pn_get(pv_ctx, pn_str("source")));
  PVal pv_n = pn_len(pv_raw);
  PVal pv_tokens = pn_list_new();
  PVal pv_i = pn_int(0LL);
  PVal pv_line = pn_int(1LL);
  PVal pv_col = pn_int(1LL);
  while (pn_truthy(({ PVal _l180 = pv_i; PVal _r180 = pv_n; pn_bool(pn_cmp(_l180, _r180) < 0); }))) {
    PVal pv_c = pn_get(pv_raw, pv_i);
    if (pn_truthy(({ PVal _o181 = ({ PVal _o182 = ({ PVal _l183 = pv_c; PVal _r183 = pn_int(32LL); pn_bool(pn_eq(_l183, _r183)); }); pn_truthy(_o182) ? _o182 : (({ PVal _l184 = pv_c; PVal _r184 = pn_int(9LL); pn_bool(pn_eq(_l184, _r184)); })); }); pn_truthy(_o181) ? _o181 : (({ PVal _l185 = pv_c; PVal _r185 = pn_int(13LL); pn_bool(pn_eq(_l185, _r185)); })); }))) {
      pv_i = ({ PVal _l186 = pv_i; PVal _r186 = pn_int(1LL); pn_add(_l186, _r186); });
      pv_col = ({ PVal _l187 = pv_col; PVal _r187 = pn_int(1LL); pn_add(_l187, _r187); });
      continue;
    }
    if (pn_truthy(({ PVal _l188 = pv_c; PVal _r188 = pn_int(10LL); pn_bool(pn_eq(_l188, _r188)); }))) {
      (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("NEWLINE"), pn_str("\\n"), pv_line, pv_col)));
      pv_i = ({ PVal _l189 = pv_i; PVal _r189 = pn_int(1LL); pn_add(_l189, _r189); });
      pv_line = ({ PVal _l190 = pv_line; PVal _r190 = pn_int(1LL); pn_add(_l190, _r190); });
      pv_col = pn_int(1LL);
      continue;
    }
    if (pn_truthy(({ PVal _o191 = ({ PVal _a192 = ({ PVal _a193 = ({ PVal _l194 = pv_c; PVal _r194 = pn_int(47LL); pn_bool(pn_eq(_l194, _r194)); }); pn_truthy(_a193) ? (({ PVal _l195 = ({ PVal _l196 = pv_i; PVal _r196 = pn_int(1LL); pn_add(_l196, _r196); }); PVal _r195 = pv_n; pn_bool(pn_cmp(_l195, _r195) < 0); })) : _a193; }); pn_truthy(_a192) ? (({ PVal _l197 = pn_get(pv_raw, ({ PVal _l198 = pv_i; PVal _r198 = pn_int(1LL); pn_add(_l198, _r198); })); PVal _r197 = pn_int(47LL); pn_bool(pn_eq(_l197, _r197)); })) : _a192; }); pn_truthy(_o191) ? _o191 : (({ PVal _l199 = pv_c; PVal _r199 = pn_int(35LL); pn_bool(pn_eq(_l199, _r199)); })); }))) {
      while (pn_truthy(({ PVal _a200 = ({ PVal _l201 = pv_i; PVal _r201 = pv_n; pn_bool(pn_cmp(_l201, _r201) < 0); }); pn_truthy(_a200) ? (({ PVal _l202 = pn_get(pv_raw, pv_i); PVal _r202 = pn_int(10LL); pn_bool(!pn_eq(_l202, _r202)); })) : _a200; }))) {
        pv_i = ({ PVal _l203 = pv_i; PVal _r203 = pn_int(1LL); pn_add(_l203, _r203); });
      }
      continue;
    }
    if (pn_truthy(({ PVal _a204 = ({ PVal _a205 = ({ PVal _l206 = pv_c; PVal _r206 = pn_int(47LL); pn_bool(pn_eq(_l206, _r206)); }); pn_truthy(_a205) ? (({ PVal _l207 = ({ PVal _l208 = pv_i; PVal _r208 = pn_int(1LL); pn_add(_l208, _r208); }); PVal _r207 = pv_n; pn_bool(pn_cmp(_l207, _r207) < 0); })) : _a205; }); pn_truthy(_a204) ? (({ PVal _l209 = pn_get(pv_raw, ({ PVal _l210 = pv_i; PVal _r210 = pn_int(1LL); pn_add(_l210, _r210); })); PVal _r209 = pn_int(42LL); pn_bool(pn_eq(_l209, _r209)); })) : _a204; }))) {
      PVal pv_start_line = pv_line;
      PVal pv_start_col = pv_col;
      pv_i = ({ PVal _l211 = pv_i; PVal _r211 = pn_int(2LL); pn_add(_l211, _r211); });
      pv_col = ({ PVal _l212 = pv_col; PVal _r212 = pn_int(2LL); pn_add(_l212, _r212); });
      PVal pv_closed = pn_bool(0);
      while (pn_truthy(({ PVal _l213 = ({ PVal _l214 = pv_i; PVal _r214 = pn_int(1LL); pn_add(_l214, _r214); }); PVal _r213 = pv_n; pn_bool(pn_cmp(_l213, _r213) < 0); }))) {
        if (pn_truthy(({ PVal _a215 = ({ PVal _l216 = pn_get(pv_raw, pv_i); PVal _r216 = pn_int(42LL); pn_bool(pn_eq(_l216, _r216)); }); pn_truthy(_a215) ? (({ PVal _l217 = pn_get(pv_raw, ({ PVal _l218 = pv_i; PVal _r218 = pn_int(1LL); pn_add(_l218, _r218); })); PVal _r217 = pn_int(47LL); pn_bool(pn_eq(_l217, _r217)); })) : _a215; }))) {
          pv_i = ({ PVal _l219 = pv_i; PVal _r219 = pn_int(2LL); pn_add(_l219, _r219); });
          pv_col = ({ PVal _l220 = pv_col; PVal _r220 = pn_int(2LL); pn_add(_l220, _r220); });
          pv_closed = pn_bool(1);
          break;
        }
        if (pn_truthy(({ PVal _l221 = pn_get(pv_raw, pv_i); PVal _r221 = pn_int(10LL); pn_bool(pn_eq(_l221, _r221)); }))) {
          pv_line = ({ PVal _l222 = pv_line; PVal _r222 = pn_int(1LL); pn_add(_l222, _r222); });
          pv_col = pn_int(1LL);
        } else {
          pv_col = ({ PVal _l223 = pv_col; PVal _r223 = pn_int(1LL); pn_add(_l223, _r223); });
        }
        pv_i = ({ PVal _l224 = pv_i; PVal _r224 = pn_int(1LL); pn_add(_l224, _r224); });
      }
      if (pn_truthy(pn_bool(!pn_truthy(pv_closed)))) {
        (void)(pf_report_error(pv_ctx, pn_str("E102"), pn_str("unterminated block comment"), pv_start_line, pv_start_col, pn_str("add closing '*/'")));
      }
      continue;
    }
    if (pn_truthy(({ PVal _l225 = pv_c; PVal _r225 = pn_int(34LL); pn_bool(pn_eq(_l225, _r225)); }))) {
      PVal pv_start_line = pv_line;
      PVal pv_start_col = pv_col;
      pv_i = ({ PVal _l226 = pv_i; PVal _r226 = pn_int(1LL); pn_add(_l226, _r226); });
      pv_col = ({ PVal _l227 = pv_col; PVal _r227 = pn_int(1LL); pn_add(_l227, _r227); });
      PVal pv_buf = pn_list_new();
      PVal pv_closed = pn_bool(0);
      while (pn_truthy(({ PVal _l228 = pv_i; PVal _r228 = pv_n; pn_bool(pn_cmp(_l228, _r228) < 0); }))) {
        PVal pv_sc = pn_get(pv_raw, pv_i);
        if (pn_truthy(({ PVal _a229 = ({ PVal _l230 = pv_sc; PVal _r230 = pn_int(92LL); pn_bool(pn_eq(_l230, _r230)); }); pn_truthy(_a229) ? (({ PVal _l231 = ({ PVal _l232 = pv_i; PVal _r232 = pn_int(1LL); pn_add(_l232, _r232); }); PVal _r231 = pv_n; pn_bool(pn_cmp(_l231, _r231) < 0); })) : _a229; }))) {
          PVal pv_nx = pn_get(pv_raw, ({ PVal _l233 = pv_i; PVal _r233 = pn_int(1LL); pn_add(_l233, _r233); }));
          if (pn_truthy(({ PVal _l234 = pv_nx; PVal _r234 = pn_int(110LL); pn_bool(pn_eq(_l234, _r234)); }))) {
            (void)(pn_list_push(pv_buf, pn_int(10LL)));
          } else {
            if (pn_truthy(({ PVal _l235 = pv_nx; PVal _r235 = pn_int(116LL); pn_bool(pn_eq(_l235, _r235)); }))) {
              (void)(pn_list_push(pv_buf, pn_int(9LL)));
            } else {
              if (pn_truthy(({ PVal _l236 = pv_nx; PVal _r236 = pn_int(114LL); pn_bool(pn_eq(_l236, _r236)); }))) {
                (void)(pn_list_push(pv_buf, pn_int(13LL)));
              } else {
                if (pn_truthy(({ PVal _l237 = pv_nx; PVal _r237 = pn_int(48LL); pn_bool(pn_eq(_l237, _r237)); }))) {
                  (void)(pn_list_push(pv_buf, pn_int(0LL)));
                } else {
                  if (pn_truthy(({ PVal _l238 = pv_nx; PVal _r238 = pn_int(92LL); pn_bool(pn_eq(_l238, _r238)); }))) {
                    (void)(pn_list_push(pv_buf, pn_int(92LL)));
                  } else {
                    if (pn_truthy(({ PVal _l239 = pv_nx; PVal _r239 = pn_int(34LL); pn_bool(pn_eq(_l239, _r239)); }))) {
                      (void)(pn_list_push(pv_buf, pn_int(34LL)));
                    } else {
                      (void)(pn_list_push(pv_buf, pv_nx));
                    }
                  }
                }
              }
            }
          }
          pv_i = ({ PVal _l240 = pv_i; PVal _r240 = pn_int(2LL); pn_add(_l240, _r240); });
          pv_col = ({ PVal _l241 = pv_col; PVal _r241 = pn_int(2LL); pn_add(_l241, _r241); });
          continue;
        }
        if (pn_truthy(({ PVal _l242 = pv_sc; PVal _r242 = pn_int(34LL); pn_bool(pn_eq(_l242, _r242)); }))) {
          pv_i = ({ PVal _l243 = pv_i; PVal _r243 = pn_int(1LL); pn_add(_l243, _r243); });
          pv_col = ({ PVal _l244 = pv_col; PVal _r244 = pn_int(1LL); pn_add(_l244, _r244); });
          pv_closed = pn_bool(1);
          break;
        }
        if (pn_truthy(({ PVal _l245 = pv_sc; PVal _r245 = pn_int(10LL); pn_bool(pn_eq(_l245, _r245)); }))) {
          pv_line = ({ PVal _l246 = pv_line; PVal _r246 = pn_int(1LL); pn_add(_l246, _r246); });
          pv_col = pn_int(1LL);
        } else {
          pv_col = ({ PVal _l247 = pv_col; PVal _r247 = pn_int(1LL); pn_add(_l247, _r247); });
        }
        (void)(pn_list_push(pv_buf, pv_sc));
        pv_i = ({ PVal _l248 = pv_i; PVal _r248 = pn_int(1LL); pn_add(_l248, _r248); });
      }
      if (pn_truthy(pn_bool(!pn_truthy(pv_closed)))) {
        (void)(pf_report_error(pv_ctx, pn_str("E101"), pn_str("unterminated string literal"), pv_start_line, pv_start_col, pn_str("add closing '\"'")));
      }
      (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("STR"), pn_utf8_string(pv_buf), pv_start_line, pv_start_col)));
      continue;
    }
    if (pn_truthy(({ PVal _a249 = ({ PVal _l250 = pv_c; PVal _r250 = pn_int(48LL); pn_bool(pn_cmp(_l250, _r250) >= 0); }); pn_truthy(_a249) ? (({ PVal _l251 = pv_c; PVal _r251 = pn_int(57LL); pn_bool(pn_cmp(_l251, _r251) <= 0); })) : _a249; }))) {
      PVal pv_start = pv_i;
      PVal pv_start_col = pv_col;
      PVal pv_is_float = pn_bool(0);
      while (pn_truthy(({ PVal _a252 = ({ PVal _a253 = ({ PVal _l254 = pv_i; PVal _r254 = pv_n; pn_bool(pn_cmp(_l254, _r254) < 0); }); pn_truthy(_a253) ? (({ PVal _l255 = pn_get(pv_raw, pv_i); PVal _r255 = pn_int(48LL); pn_bool(pn_cmp(_l255, _r255) >= 0); })) : _a253; }); pn_truthy(_a252) ? (({ PVal _l256 = pn_get(pv_raw, pv_i); PVal _r256 = pn_int(57LL); pn_bool(pn_cmp(_l256, _r256) <= 0); })) : _a252; }))) {
        pv_i = ({ PVal _l257 = pv_i; PVal _r257 = pn_int(1LL); pn_add(_l257, _r257); });
        pv_col = ({ PVal _l258 = pv_col; PVal _r258 = pn_int(1LL); pn_add(_l258, _r258); });
      }
      if (pn_truthy(({ PVal _a259 = ({ PVal _a260 = ({ PVal _a261 = ({ PVal _l262 = ({ PVal _l263 = pv_i; PVal _r263 = pn_int(1LL); pn_add(_l263, _r263); }); PVal _r262 = pv_n; pn_bool(pn_cmp(_l262, _r262) < 0); }); pn_truthy(_a261) ? (({ PVal _l264 = pn_get(pv_raw, pv_i); PVal _r264 = pn_int(46LL); pn_bool(pn_eq(_l264, _r264)); })) : _a261; }); pn_truthy(_a260) ? (({ PVal _l265 = pn_get(pv_raw, ({ PVal _l266 = pv_i; PVal _r266 = pn_int(1LL); pn_add(_l266, _r266); })); PVal _r265 = pn_int(48LL); pn_bool(pn_cmp(_l265, _r265) >= 0); })) : _a260; }); pn_truthy(_a259) ? (({ PVal _l267 = pn_get(pv_raw, ({ PVal _l268 = pv_i; PVal _r268 = pn_int(1LL); pn_add(_l268, _r268); })); PVal _r267 = pn_int(57LL); pn_bool(pn_cmp(_l267, _r267) <= 0); })) : _a259; }))) {
        pv_is_float = pn_bool(1);
        pv_i = ({ PVal _l269 = pv_i; PVal _r269 = pn_int(1LL); pn_add(_l269, _r269); });
        pv_col = ({ PVal _l270 = pv_col; PVal _r270 = pn_int(1LL); pn_add(_l270, _r270); });
        while (pn_truthy(({ PVal _a271 = ({ PVal _a272 = ({ PVal _l273 = pv_i; PVal _r273 = pv_n; pn_bool(pn_cmp(_l273, _r273) < 0); }); pn_truthy(_a272) ? (({ PVal _l274 = pn_get(pv_raw, pv_i); PVal _r274 = pn_int(48LL); pn_bool(pn_cmp(_l274, _r274) >= 0); })) : _a272; }); pn_truthy(_a271) ? (({ PVal _l275 = pn_get(pv_raw, pv_i); PVal _r275 = pn_int(57LL); pn_bool(pn_cmp(_l275, _r275) <= 0); })) : _a271; }))) {
          pv_i = ({ PVal _l276 = pv_i; PVal _r276 = pn_int(1LL); pn_add(_l276, _r276); });
          pv_col = ({ PVal _l277 = pv_col; PVal _r277 = pn_int(1LL); pn_add(_l277, _r277); });
        }
      }
      if (pn_truthy(({ PVal _a278 = ({ PVal _l279 = pv_i; PVal _r279 = pv_n; pn_bool(pn_cmp(_l279, _r279) < 0); }); pn_truthy(_a278) ? (({ PVal _o280 = ({ PVal _l281 = pn_get(pv_raw, pv_i); PVal _r281 = pn_int(101LL); pn_bool(pn_eq(_l281, _r281)); }); pn_truthy(_o280) ? _o280 : (({ PVal _l282 = pn_get(pv_raw, pv_i); PVal _r282 = pn_int(69LL); pn_bool(pn_eq(_l282, _r282)); })); })) : _a278; }))) {
        PVal pv_ei = ({ PVal _l283 = pv_i; PVal _r283 = pn_int(1LL); pn_add(_l283, _r283); });
        if (pn_truthy(({ PVal _a284 = ({ PVal _l285 = pv_ei; PVal _r285 = pv_n; pn_bool(pn_cmp(_l285, _r285) < 0); }); pn_truthy(_a284) ? (({ PVal _o286 = ({ PVal _l287 = pn_get(pv_raw, pv_ei); PVal _r287 = pn_int(43LL); pn_bool(pn_eq(_l287, _r287)); }); pn_truthy(_o286) ? _o286 : (({ PVal _l288 = pn_get(pv_raw, pv_ei); PVal _r288 = pn_int(45LL); pn_bool(pn_eq(_l288, _r288)); })); })) : _a284; }))) {
          pv_ei = ({ PVal _l289 = pv_ei; PVal _r289 = pn_int(1LL); pn_add(_l289, _r289); });
        }
        if (pn_truthy(({ PVal _a290 = ({ PVal _a291 = ({ PVal _l292 = pv_ei; PVal _r292 = pv_n; pn_bool(pn_cmp(_l292, _r292) < 0); }); pn_truthy(_a291) ? (({ PVal _l293 = pn_get(pv_raw, pv_ei); PVal _r293 = pn_int(48LL); pn_bool(pn_cmp(_l293, _r293) >= 0); })) : _a291; }); pn_truthy(_a290) ? (({ PVal _l294 = pn_get(pv_raw, pv_ei); PVal _r294 = pn_int(57LL); pn_bool(pn_cmp(_l294, _r294) <= 0); })) : _a290; }))) {
          pv_is_float = pn_bool(1);
          pv_col = ({ PVal _l295 = pv_col; PVal _r295 = ({ PVal _l296 = pv_ei; PVal _r296 = pv_i; pn_sub(_l296, _r296); }); pn_add(_l295, _r295); });
          pv_i = pv_ei;
          while (pn_truthy(({ PVal _a297 = ({ PVal _a298 = ({ PVal _l299 = pv_i; PVal _r299 = pv_n; pn_bool(pn_cmp(_l299, _r299) < 0); }); pn_truthy(_a298) ? (({ PVal _l300 = pn_get(pv_raw, pv_i); PVal _r300 = pn_int(48LL); pn_bool(pn_cmp(_l300, _r300) >= 0); })) : _a298; }); pn_truthy(_a297) ? (({ PVal _l301 = pn_get(pv_raw, pv_i); PVal _r301 = pn_int(57LL); pn_bool(pn_cmp(_l301, _r301) <= 0); })) : _a297; }))) {
            pv_i = ({ PVal _l302 = pv_i; PVal _r302 = pn_int(1LL); pn_add(_l302, _r302); });
            pv_col = ({ PVal _l303 = pv_col; PVal _r303 = pn_int(1LL); pn_add(_l303, _r303); });
          }
        }
      }
      PVal pv_text = pf_slice_ascii(pv_raw, pv_start, pv_i);
      if (pn_truthy(pv_is_float)) {
        (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("FLOAT"), pv_text, pv_line, pv_start_col)));
      } else {
        (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("INT"), pv_text, pv_line, pv_start_col)));
      }
      continue;
    }
    if (pn_truthy(({ PVal _o304 = ({ PVal _o305 = ({ PVal _a306 = ({ PVal _l307 = pv_c; PVal _r307 = pn_int(65LL); pn_bool(pn_cmp(_l307, _r307) >= 0); }); pn_truthy(_a306) ? (({ PVal _l308 = pv_c; PVal _r308 = pn_int(90LL); pn_bool(pn_cmp(_l308, _r308) <= 0); })) : _a306; }); pn_truthy(_o305) ? _o305 : (({ PVal _a309 = ({ PVal _l310 = pv_c; PVal _r310 = pn_int(97LL); pn_bool(pn_cmp(_l310, _r310) >= 0); }); pn_truthy(_a309) ? (({ PVal _l311 = pv_c; PVal _r311 = pn_int(122LL); pn_bool(pn_cmp(_l311, _r311) <= 0); })) : _a309; })); }); pn_truthy(_o304) ? _o304 : (({ PVal _l312 = pv_c; PVal _r312 = pn_int(95LL); pn_bool(pn_eq(_l312, _r312)); })); }))) {
      PVal pv_start = pv_i;
      PVal pv_start_col = pv_col;
      while (pn_truthy(({ PVal _l313 = pv_i; PVal _r313 = pv_n; pn_bool(pn_cmp(_l313, _r313) < 0); }))) {
        PVal pv_nc = pn_get(pv_raw, pv_i);
        if (pn_truthy(({ PVal _o314 = ({ PVal _o315 = ({ PVal _o316 = ({ PVal _a317 = ({ PVal _l318 = pv_nc; PVal _r318 = pn_int(65LL); pn_bool(pn_cmp(_l318, _r318) >= 0); }); pn_truthy(_a317) ? (({ PVal _l319 = pv_nc; PVal _r319 = pn_int(90LL); pn_bool(pn_cmp(_l319, _r319) <= 0); })) : _a317; }); pn_truthy(_o316) ? _o316 : (({ PVal _a320 = ({ PVal _l321 = pv_nc; PVal _r321 = pn_int(97LL); pn_bool(pn_cmp(_l321, _r321) >= 0); }); pn_truthy(_a320) ? (({ PVal _l322 = pv_nc; PVal _r322 = pn_int(122LL); pn_bool(pn_cmp(_l322, _r322) <= 0); })) : _a320; })); }); pn_truthy(_o315) ? _o315 : (({ PVal _a323 = ({ PVal _l324 = pv_nc; PVal _r324 = pn_int(48LL); pn_bool(pn_cmp(_l324, _r324) >= 0); }); pn_truthy(_a323) ? (({ PVal _l325 = pv_nc; PVal _r325 = pn_int(57LL); pn_bool(pn_cmp(_l325, _r325) <= 0); })) : _a323; })); }); pn_truthy(_o314) ? _o314 : (({ PVal _l326 = pv_nc; PVal _r326 = pn_int(95LL); pn_bool(pn_eq(_l326, _r326)); })); }))) {
          pv_i = ({ PVal _l327 = pv_i; PVal _r327 = pn_int(1LL); pn_add(_l327, _r327); });
          pv_col = ({ PVal _l328 = pv_col; PVal _r328 = pn_int(1LL); pn_add(_l328, _r328); });
        } else {
          break;
        }
      }
      PVal pv_word = pf_slice_ascii(pv_raw, pv_start, pv_i);
      if (pn_truthy(pf_is_keyword(pv_word))) {
        (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("KW"), pv_word, pv_line, pv_start_col)));
      } else {
        (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("IDENT"), pv_word, pv_line, pv_start_col)));
      }
      continue;
    }
    if (pn_truthy(({ PVal _a329 = ({ PVal _l330 = ({ PVal _l331 = pv_i; PVal _r331 = pn_int(1LL); pn_add(_l331, _r331); }); PVal _r330 = pv_n; pn_bool(pn_cmp(_l330, _r330) < 0); }); pn_truthy(_a329) ? (({ PVal _o332 = ({ PVal _o333 = ({ PVal _o334 = ({ PVal _o335 = ({ PVal _o336 = ({ PVal _o337 = ({ PVal _o338 = ({ PVal _o339 = ({ PVal _o340 = ({ PVal _l341 = pv_c; PVal _r341 = pn_int(61LL); pn_bool(pn_eq(_l341, _r341)); }); pn_truthy(_o340) ? _o340 : (({ PVal _l342 = pv_c; PVal _r342 = pn_int(33LL); pn_bool(pn_eq(_l342, _r342)); })); }); pn_truthy(_o339) ? _o339 : (({ PVal _l343 = pv_c; PVal _r343 = pn_int(60LL); pn_bool(pn_eq(_l343, _r343)); })); }); pn_truthy(_o338) ? _o338 : (({ PVal _l344 = pv_c; PVal _r344 = pn_int(62LL); pn_bool(pn_eq(_l344, _r344)); })); }); pn_truthy(_o337) ? _o337 : (({ PVal _l345 = pv_c; PVal _r345 = pn_int(45LL); pn_bool(pn_eq(_l345, _r345)); })); }); pn_truthy(_o336) ? _o336 : (({ PVal _l346 = pv_c; PVal _r346 = pn_int(43LL); pn_bool(pn_eq(_l346, _r346)); })); }); pn_truthy(_o335) ? _o335 : (({ PVal _l347 = pv_c; PVal _r347 = pn_int(42LL); pn_bool(pn_eq(_l347, _r347)); })); }); pn_truthy(_o334) ? _o334 : (({ PVal _l348 = pv_c; PVal _r348 = pn_int(47LL); pn_bool(pn_eq(_l348, _r348)); })); }); pn_truthy(_o333) ? _o333 : (({ PVal _l349 = pv_c; PVal _r349 = pn_int(38LL); pn_bool(pn_eq(_l349, _r349)); })); }); pn_truthy(_o332) ? _o332 : (({ PVal _l350 = pv_c; PVal _r350 = pn_int(124LL); pn_bool(pn_eq(_l350, _r350)); })); })) : _a329; }))) {
      PVal pv_d = pn_get(pv_raw, ({ PVal _l351 = pv_i; PVal _r351 = pn_int(1LL); pn_add(_l351, _r351); }));
      if (pn_truthy(({ PVal _o352 = ({ PVal _o353 = ({ PVal _o354 = ({ PVal _o355 = ({ PVal _o356 = ({ PVal _o357 = ({ PVal _o358 = ({ PVal _o359 = ({ PVal _o360 = ({ PVal _o361 = ({ PVal _o362 = ({ PVal _o363 = ({ PVal _o364 = ({ PVal _a365 = ({ PVal _l366 = pv_c; PVal _r366 = pn_int(61LL); pn_bool(pn_eq(_l366, _r366)); }); pn_truthy(_a365) ? (({ PVal _l367 = pv_d; PVal _r367 = pn_int(61LL); pn_bool(pn_eq(_l367, _r367)); })) : _a365; }); pn_truthy(_o364) ? _o364 : (({ PVal _a368 = ({ PVal _l369 = pv_c; PVal _r369 = pn_int(33LL); pn_bool(pn_eq(_l369, _r369)); }); pn_truthy(_a368) ? (({ PVal _l370 = pv_d; PVal _r370 = pn_int(61LL); pn_bool(pn_eq(_l370, _r370)); })) : _a368; })); }); pn_truthy(_o363) ? _o363 : (({ PVal _a371 = ({ PVal _l372 = pv_c; PVal _r372 = pn_int(60LL); pn_bool(pn_eq(_l372, _r372)); }); pn_truthy(_a371) ? (({ PVal _l373 = pv_d; PVal _r373 = pn_int(61LL); pn_bool(pn_eq(_l373, _r373)); })) : _a371; })); }); pn_truthy(_o362) ? _o362 : (({ PVal _a374 = ({ PVal _l375 = pv_c; PVal _r375 = pn_int(62LL); pn_bool(pn_eq(_l375, _r375)); }); pn_truthy(_a374) ? (({ PVal _l376 = pv_d; PVal _r376 = pn_int(61LL); pn_bool(pn_eq(_l376, _r376)); })) : _a374; })); }); pn_truthy(_o361) ? _o361 : (({ PVal _a377 = ({ PVal _l378 = pv_c; PVal _r378 = pn_int(45LL); pn_bool(pn_eq(_l378, _r378)); }); pn_truthy(_a377) ? (({ PVal _l379 = pv_d; PVal _r379 = pn_int(62LL); pn_bool(pn_eq(_l379, _r379)); })) : _a377; })); }); pn_truthy(_o360) ? _o360 : (({ PVal _a380 = ({ PVal _l381 = pv_c; PVal _r381 = pn_int(61LL); pn_bool(pn_eq(_l381, _r381)); }); pn_truthy(_a380) ? (({ PVal _l382 = pv_d; PVal _r382 = pn_int(62LL); pn_bool(pn_eq(_l382, _r382)); })) : _a380; })); }); pn_truthy(_o359) ? _o359 : (({ PVal _a383 = ({ PVal _l384 = pv_c; PVal _r384 = pn_int(43LL); pn_bool(pn_eq(_l384, _r384)); }); pn_truthy(_a383) ? (({ PVal _l385 = pv_d; PVal _r385 = pn_int(61LL); pn_bool(pn_eq(_l385, _r385)); })) : _a383; })); }); pn_truthy(_o358) ? _o358 : (({ PVal _a386 = ({ PVal _l387 = pv_c; PVal _r387 = pn_int(45LL); pn_bool(pn_eq(_l387, _r387)); }); pn_truthy(_a386) ? (({ PVal _l388 = pv_d; PVal _r388 = pn_int(61LL); pn_bool(pn_eq(_l388, _r388)); })) : _a386; })); }); pn_truthy(_o357) ? _o357 : (({ PVal _a389 = ({ PVal _l390 = pv_c; PVal _r390 = pn_int(42LL); pn_bool(pn_eq(_l390, _r390)); }); pn_truthy(_a389) ? (({ PVal _l391 = pv_d; PVal _r391 = pn_int(61LL); pn_bool(pn_eq(_l391, _r391)); })) : _a389; })); }); pn_truthy(_o356) ? _o356 : (({ PVal _a392 = ({ PVal _l393 = pv_c; PVal _r393 = pn_int(47LL); pn_bool(pn_eq(_l393, _r393)); }); pn_truthy(_a392) ? (({ PVal _l394 = pv_d; PVal _r394 = pn_int(61LL); pn_bool(pn_eq(_l394, _r394)); })) : _a392; })); }); pn_truthy(_o355) ? _o355 : (({ PVal _a395 = ({ PVal _l396 = pv_c; PVal _r396 = pn_int(38LL); pn_bool(pn_eq(_l396, _r396)); }); pn_truthy(_a395) ? (({ PVal _l397 = pv_d; PVal _r397 = pn_int(38LL); pn_bool(pn_eq(_l397, _r397)); })) : _a395; })); }); pn_truthy(_o354) ? _o354 : (({ PVal _a398 = ({ PVal _l399 = pv_c; PVal _r399 = pn_int(124LL); pn_bool(pn_eq(_l399, _r399)); }); pn_truthy(_a398) ? (({ PVal _l400 = pv_d; PVal _r400 = pn_int(124LL); pn_bool(pn_eq(_l400, _r400)); })) : _a398; })); }); pn_truthy(_o353) ? _o353 : (({ PVal _a401 = ({ PVal _l402 = pv_c; PVal _r402 = pn_int(43LL); pn_bool(pn_eq(_l402, _r402)); }); pn_truthy(_a401) ? (({ PVal _l403 = pv_d; PVal _r403 = pn_int(43LL); pn_bool(pn_eq(_l403, _r403)); })) : _a401; })); }); pn_truthy(_o352) ? _o352 : (({ PVal _a404 = ({ PVal _l405 = pv_c; PVal _r405 = pn_int(45LL); pn_bool(pn_eq(_l405, _r405)); }); pn_truthy(_a404) ? (({ PVal _l406 = pv_d; PVal _r406 = pn_int(45LL); pn_bool(pn_eq(_l406, _r406)); })) : _a404; })); }))) {
        (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("OP"), ({ PVal _l407 = pn_chr(pv_c); PVal _r407 = pn_chr(pv_d); pn_add(_l407, _r407); }), pv_line, pv_col)));
        pv_i = ({ PVal _l408 = pv_i; PVal _r408 = pn_int(2LL); pn_add(_l408, _r408); });
        pv_col = ({ PVal _l409 = pv_col; PVal _r409 = pn_int(2LL); pn_add(_l409, _r409); });
        continue;
      }
    }
    if (pn_truthy(({ PVal _o410 = ({ PVal _o411 = ({ PVal _o412 = ({ PVal _o413 = ({ PVal _o414 = ({ PVal _o415 = ({ PVal _o416 = ({ PVal _o417 = ({ PVal _o418 = ({ PVal _o419 = ({ PVal _o420 = ({ PVal _o421 = ({ PVal _o422 = ({ PVal _o423 = ({ PVal _o424 = ({ PVal _o425 = ({ PVal _o426 = ({ PVal _o427 = ({ PVal _o428 = ({ PVal _l429 = pv_c; PVal _r429 = pn_int(43LL); pn_bool(pn_eq(_l429, _r429)); }); pn_truthy(_o428) ? _o428 : (({ PVal _l430 = pv_c; PVal _r430 = pn_int(45LL); pn_bool(pn_eq(_l430, _r430)); })); }); pn_truthy(_o427) ? _o427 : (({ PVal _l431 = pv_c; PVal _r431 = pn_int(42LL); pn_bool(pn_eq(_l431, _r431)); })); }); pn_truthy(_o426) ? _o426 : (({ PVal _l432 = pv_c; PVal _r432 = pn_int(47LL); pn_bool(pn_eq(_l432, _r432)); })); }); pn_truthy(_o425) ? _o425 : (({ PVal _l433 = pv_c; PVal _r433 = pn_int(37LL); pn_bool(pn_eq(_l433, _r433)); })); }); pn_truthy(_o424) ? _o424 : (({ PVal _l434 = pv_c; PVal _r434 = pn_int(61LL); pn_bool(pn_eq(_l434, _r434)); })); }); pn_truthy(_o423) ? _o423 : (({ PVal _l435 = pv_c; PVal _r435 = pn_int(60LL); pn_bool(pn_eq(_l435, _r435)); })); }); pn_truthy(_o422) ? _o422 : (({ PVal _l436 = pv_c; PVal _r436 = pn_int(62LL); pn_bool(pn_eq(_l436, _r436)); })); }); pn_truthy(_o421) ? _o421 : (({ PVal _l437 = pv_c; PVal _r437 = pn_int(33LL); pn_bool(pn_eq(_l437, _r437)); })); }); pn_truthy(_o420) ? _o420 : (({ PVal _l438 = pv_c; PVal _r438 = pn_int(63LL); pn_bool(pn_eq(_l438, _r438)); })); }); pn_truthy(_o419) ? _o419 : (({ PVal _l439 = pv_c; PVal _r439 = pn_int(40LL); pn_bool(pn_eq(_l439, _r439)); })); }); pn_truthy(_o418) ? _o418 : (({ PVal _l440 = pv_c; PVal _r440 = pn_int(41LL); pn_bool(pn_eq(_l440, _r440)); })); }); pn_truthy(_o417) ? _o417 : (({ PVal _l441 = pv_c; PVal _r441 = pn_int(123LL); pn_bool(pn_eq(_l441, _r441)); })); }); pn_truthy(_o416) ? _o416 : (({ PVal _l442 = pv_c; PVal _r442 = pn_int(125LL); pn_bool(pn_eq(_l442, _r442)); })); }); pn_truthy(_o415) ? _o415 : (({ PVal _l443 = pv_c; PVal _r443 = pn_int(91LL); pn_bool(pn_eq(_l443, _r443)); })); }); pn_truthy(_o414) ? _o414 : (({ PVal _l444 = pv_c; PVal _r444 = pn_int(93LL); pn_bool(pn_eq(_l444, _r444)); })); }); pn_truthy(_o413) ? _o413 : (({ PVal _l445 = pv_c; PVal _r445 = pn_int(44LL); pn_bool(pn_eq(_l445, _r445)); })); }); pn_truthy(_o412) ? _o412 : (({ PVal _l446 = pv_c; PVal _r446 = pn_int(58LL); pn_bool(pn_eq(_l446, _r446)); })); }); pn_truthy(_o411) ? _o411 : (({ PVal _l447 = pv_c; PVal _r447 = pn_int(59LL); pn_bool(pn_eq(_l447, _r447)); })); }); pn_truthy(_o410) ? _o410 : (({ PVal _l448 = pv_c; PVal _r448 = pn_int(46LL); pn_bool(pn_eq(_l448, _r448)); })); }))) {
      (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("OP"), pn_chr(pv_c), pv_line, pv_col)));
      pv_i = ({ PVal _l449 = pv_i; PVal _r449 = pn_int(1LL); pn_add(_l449, _r449); });
      pv_col = ({ PVal _l450 = pv_col; PVal _r450 = pn_int(1LL); pn_add(_l450, _r450); });
      continue;
    }
    if (pn_truthy(({ PVal _l451 = pv_c; PVal _r451 = pn_int(128LL); pn_bool(pn_cmp(_l451, _r451) >= 0); }))) {
      pv_i = ({ PVal _l452 = pv_i; PVal _r452 = pn_int(1LL); pn_add(_l452, _r452); });
      pv_col = ({ PVal _l453 = pv_col; PVal _r453 = pn_int(1LL); pn_add(_l453, _r453); });
      continue;
    }
    (void)(pf_report_error(pv_ctx, pn_str("E103"), ({ PVal _l454 = ({ PVal _l455 = pn_str("unexpected character '"); PVal _r455 = pn_chr(pv_c); pn_add(_l455, _r455); }); PVal _r454 = pn_str("'"); pn_add(_l454, _r454); }), pv_line, pv_col, pn_str("remove or replace this character")));
    pv_i = ({ PVal _l456 = pv_i; PVal _r456 = pn_int(1LL); pn_add(_l456, _r456); });
    pv_col = ({ PVal _l457 = pv_col; PVal _r457 = pn_int(1LL); pn_add(_l457, _r457); });
  }
  (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("EOF"), pn_str(""), pv_line, pv_col)));
  { PVal _rv = pv_tokens; return _rv; }
  return pn_null();
}

static PVal pf_make_parser(PVal pv_ctx, PVal pv_tokens) {
  { PVal _rv = ({ PVal _d458 = pn_dict_new(); pn_dict_set(_d458, pn_str("ctx"), pv_ctx); pn_dict_set(_d458, pn_str("tokens"), pv_tokens); pn_dict_set(_d458, pn_str("pos"), pn_int(0LL)); _d458; }); return _rv; }
  return pn_null();
}

static PVal pf_peek(PVal pv_p) {
  PVal pv_tokens = pn_get(pv_p, pn_str("tokens"));
  PVal pv_pos = pn_get(pv_p, pn_str("pos"));
  if (pn_truthy(({ PVal _l459 = pv_pos; PVal _r459 = pn_len(pv_tokens); pn_bool(pn_cmp(_l459, _r459) >= 0); }))) {
    { PVal _rv = pn_get(pv_tokens, ({ PVal _l460 = pn_len(pv_tokens); PVal _r460 = pn_int(1LL); pn_sub(_l460, _r460); })); return _rv; }
  }
  { PVal _rv = pn_get(pv_tokens, pv_pos); return _rv; }
  return pn_null();
}

static PVal pf_peek_nonl(PVal pv_p) {
  PVal pv_tokens = pn_get(pv_p, pn_str("tokens"));
  PVal pv_pos = pn_get(pv_p, pn_str("pos"));
  while (pn_truthy(({ PVal _a461 = ({ PVal _l462 = pv_pos; PVal _r462 = pn_len(pv_tokens); pn_bool(pn_cmp(_l462, _r462) < 0); }); pn_truthy(_a461) ? (({ PVal _l463 = pn_get(pn_get(pv_tokens, pv_pos), pn_str("kind")); PVal _r463 = pn_str("NEWLINE"); pn_bool(pn_eq(_l463, _r463)); })) : _a461; }))) {
    pv_pos = ({ PVal _l464 = pv_pos; PVal _r464 = pn_int(1LL); pn_add(_l464, _r464); });
  }
  if (pn_truthy(({ PVal _l465 = pv_pos; PVal _r465 = pn_len(pv_tokens); pn_bool(pn_cmp(_l465, _r465) >= 0); }))) {
    { PVal _rv = pn_get(pv_tokens, ({ PVal _l466 = pn_len(pv_tokens); PVal _r466 = pn_int(1LL); pn_sub(_l466, _r466); })); return _rv; }
  }
  { PVal _rv = pn_get(pv_tokens, pv_pos); return _rv; }
  return pn_null();
}

static PVal pf_advance(PVal pv_p) {
  PVal pv_t = pf_peek(pv_p);
  if (pn_truthy(({ PVal _l467 = pn_get(pv_p, pn_str("pos")); PVal _r467 = ({ PVal _l468 = pn_len(pn_get(pv_p, pn_str("tokens"))); PVal _r468 = pn_int(1LL); pn_sub(_l468, _r468); }); pn_bool(pn_cmp(_l467, _r467) < 0); }))) {
    pn_set(pv_p, pn_str("pos"), ({ PVal _l469 = pn_get(pv_p, pn_str("pos")); PVal _r469 = pn_int(1LL); pn_add(_l469, _r469); }));
  }
  { PVal _rv = pv_t; return _rv; }
  return pn_null();
}

static PVal pf_skip_newlines(PVal pv_p) {
  while (pn_truthy(({ PVal _o470 = ({ PVal _l471 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r471 = pn_str("NEWLINE"); pn_bool(pn_eq(_l471, _r471)); }); pn_truthy(_o470) ? _o470 : (({ PVal _a472 = ({ PVal _l473 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r473 = pn_str("OP"); pn_bool(pn_eq(_l473, _r473)); }); pn_truthy(_a472) ? (({ PVal _l474 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r474 = pn_str(";"); pn_bool(pn_eq(_l474, _r474)); })) : _a472; })); }))) {
    (void)(pf_advance(pv_p));
  }
  return pn_null();
}

static PVal pf_match_op(PVal pv_p, PVal pv_op) {
  PVal pv_t = pf_peek(pv_p);
  if (pn_truthy(({ PVal _a475 = ({ PVal _l476 = pn_get(pv_t, pn_str("kind")); PVal _r476 = pn_str("OP"); pn_bool(pn_eq(_l476, _r476)); }); pn_truthy(_a475) ? (({ PVal _l477 = pn_get(pv_t, pn_str("value")); PVal _r477 = pv_op; pn_bool(pn_eq(_l477, _r477)); })) : _a475; }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = pn_bool(1); return _rv; }
  }
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_match_kw(PVal pv_p, PVal pv_kw) {
  PVal pv_t = pf_peek(pv_p);
  if (pn_truthy(({ PVal _a478 = ({ PVal _l479 = pn_get(pv_t, pn_str("kind")); PVal _r479 = pn_str("KW"); pn_bool(pn_eq(_l479, _r479)); }); pn_truthy(_a478) ? (({ PVal _l480 = pn_get(pv_t, pn_str("value")); PVal _r480 = pv_kw; pn_bool(pn_eq(_l480, _r480)); })) : _a478; }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = pn_bool(1); return _rv; }
  }
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_expect_op(PVal pv_p, PVal pv_op, PVal pv_code, PVal pv_help) {
  PVal pv_t = pf_peek(pv_p);
  if (pn_truthy(({ PVal _a481 = ({ PVal _l482 = pn_get(pv_t, pn_str("kind")); PVal _r482 = pn_str("OP"); pn_bool(pn_eq(_l482, _r482)); }); pn_truthy(_a481) ? (({ PVal _l483 = pn_get(pv_t, pn_str("value")); PVal _r483 = pv_op; pn_bool(pn_eq(_l483, _r483)); })) : _a481; }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = pn_bool(1); return _rv; }
  }
  (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pv_code, ({ PVal _l484 = ({ PVal _l485 = ({ PVal _l486 = ({ PVal _l487 = pn_str("expected '"); PVal _r487 = pv_op; pn_add(_l487, _r487); }); PVal _r486 = pn_str("', found '"); pn_add(_l486, _r486); }); PVal _r485 = pn_get(pv_t, pn_str("value")); pn_add(_l485, _r485); }); PVal _r484 = pn_str("'"); pn_add(_l484, _r484); }), pn_get(pv_t, pn_str("line")), pn_get(pv_t, pn_str("col")), pv_help));
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_parse_type(PVal pv_p) {
  PVal pv_t = pf_peek(pv_p);
  if (pn_truthy(({ PVal _o488 = ({ PVal _l489 = pn_get(pv_t, pn_str("kind")); PVal _r489 = pn_str("IDENT"); pn_bool(pn_eq(_l489, _r489)); }); pn_truthy(_o488) ? _o488 : (({ PVal _l490 = pn_get(pv_t, pn_str("kind")); PVal _r490 = pn_str("KW"); pn_bool(pn_eq(_l490, _r490)); })); }))) {
    (void)(pf_advance(pv_p));
    PVal pv_name = pn_get(pv_t, pn_str("value"));
    if (pn_truthy(pf_match_op(pv_p, pn_str("<")))) {
      PVal pv_depth = pn_int(1LL);
      while (pn_truthy(({ PVal _a491 = ({ PVal _l492 = pv_depth; PVal _r492 = pn_int(0LL); pn_bool(pn_cmp(_l492, _r492) > 0); }); pn_truthy(_a491) ? (({ PVal _l493 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r493 = pn_str("EOF"); pn_bool(!pn_eq(_l493, _r493)); })) : _a491; }))) {
        PVal pv_cur = pf_advance(pv_p);
        if (pn_truthy(({ PVal _a494 = ({ PVal _l495 = pn_get(pv_cur, pn_str("kind")); PVal _r495 = pn_str("OP"); pn_bool(pn_eq(_l495, _r495)); }); pn_truthy(_a494) ? (({ PVal _l496 = pn_get(pv_cur, pn_str("value")); PVal _r496 = pn_str("<"); pn_bool(pn_eq(_l496, _r496)); })) : _a494; }))) {
          pv_depth = ({ PVal _l497 = pv_depth; PVal _r497 = pn_int(1LL); pn_add(_l497, _r497); });
        } else {
          if (pn_truthy(({ PVal _a498 = ({ PVal _l499 = pn_get(pv_cur, pn_str("kind")); PVal _r499 = pn_str("OP"); pn_bool(pn_eq(_l499, _r499)); }); pn_truthy(_a498) ? (({ PVal _l500 = pn_get(pv_cur, pn_str("value")); PVal _r500 = pn_str(">"); pn_bool(pn_eq(_l500, _r500)); })) : _a498; }))) {
            pv_depth = ({ PVal _l501 = pv_depth; PVal _r501 = pn_int(1LL); pn_sub(_l501, _r501); });
          }
        }
      }
    }
    { PVal _rv = pv_name; return _rv; }
  }
  (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l502 = ({ PVal _l503 = pn_str("expected type name, found '"); PVal _r503 = pn_get(pv_t, pn_str("value")); pn_add(_l503, _r503); }); PVal _r502 = pn_str("'"); pn_add(_l502, _r502); }), pn_get(pv_t, pn_str("line")), pn_get(pv_t, pn_str("col")), pn_str("use int, float, string, bool, array, dict, or any")));
  { PVal _rv = pn_str("any"); return _rv; }
  return pn_null();
}

static PVal pf_parse(PVal pv_ctx, PVal pv_tokens) {
  PVal pv_p = pf_make_parser(pv_ctx, pv_tokens);
  PVal pv_stmts = pn_list_new();
  (void)(pf_skip_newlines(pv_p));
  while (pn_truthy(({ PVal _l504 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r504 = pn_str("EOF"); pn_bool(!pn_eq(_l504, _r504)); }))) {
    PVal pv_before = pn_get(pv_p, pn_str("pos"));
    PVal pv_stmt = pf_parse_stmt(pv_p);
    if (pn_truthy(({ PVal _l505 = pv_stmt; PVal _r505 = pn_null(); pn_bool(!pn_eq(_l505, _r505)); }))) {
      (void)(pn_list_push(pv_stmts, pv_stmt));
    }
    if (pn_truthy(({ PVal _l506 = pn_get(pv_p, pn_str("pos")); PVal _r506 = pv_before; pn_bool(pn_eq(_l506, _r506)); }))) {
      (void)(pf_advance(pv_p));
    }
    (void)(pf_skip_newlines(pv_p));
  }
  { PVal _rv = ({ PVal _d507 = pn_dict_new(); pn_dict_set(_d507, pn_str("k"), pn_str("Program")); pn_dict_set(_d507, pn_str("stmts"), pv_stmts); _d507; }); return _rv; }
  return pn_null();
}

static PVal pf_parse_block(PVal pv_p) {
  if (pn_truthy(pn_bool(!pn_truthy(pf_expect_op(pv_p, pn_str("{"), pn_str("E202"), pn_str("blocks start with '{'")))))) {
    { PVal _rv = pn_list_new(); return _rv; }
  }
  PVal pv_stmts = pn_list_new();
  (void)(pf_skip_newlines(pv_p));
  while (pn_truthy(({ PVal _a508 = ({ PVal _l509 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r509 = pn_str("EOF"); pn_bool(!pn_eq(_l509, _r509)); }); pn_truthy(_a508) ? (pn_bool(!pn_truthy(({ PVal _a510 = ({ PVal _l511 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r511 = pn_str("OP"); pn_bool(pn_eq(_l511, _r511)); }); pn_truthy(_a510) ? (({ PVal _l512 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r512 = pn_str("}"); pn_bool(pn_eq(_l512, _r512)); })) : _a510; })))) : _a508; }))) {
    PVal pv_before = pn_get(pv_p, pn_str("pos"));
    PVal pv_stmt = pf_parse_stmt(pv_p);
    if (pn_truthy(({ PVal _l513 = pv_stmt; PVal _r513 = pn_null(); pn_bool(!pn_eq(_l513, _r513)); }))) {
      (void)(pn_list_push(pv_stmts, pv_stmt));
    }
    if (pn_truthy(({ PVal _l514 = pn_get(pv_p, pn_str("pos")); PVal _r514 = pv_before; pn_bool(pn_eq(_l514, _r514)); }))) {
      (void)(pf_advance(pv_p));
    }
    (void)(pf_skip_newlines(pv_p));
  }
  (void)(pf_expect_op(pv_p, pn_str("}"), pn_str("E202"), pn_str("add matching '}'")));
  { PVal _rv = pv_stmts; return _rv; }
  return pn_null();
}

static PVal pf_parse_stmt(PVal pv_p) {
  (void)(pf_skip_newlines(pv_p));
  PVal pv_t = pf_peek(pv_p);
  if (pn_truthy(({ PVal _l515 = pn_get(pv_t, pn_str("kind")); PVal _r515 = pn_str("KW"); pn_bool(pn_eq(_l515, _r515)); }))) {
    if (pn_truthy(({ PVal _l516 = pn_get(pv_t, pn_str("value")); PVal _r516 = pn_str("export"); pn_bool(pn_eq(_l516, _r516)); }))) {
      (void)(pf_advance(pv_p));
      { PVal _rv = pf_parse_stmt(pv_p); return _rv; }
    }
    if (pn_truthy(({ PVal _o517 = ({ PVal _o518 = ({ PVal _l519 = pn_get(pv_t, pn_str("value")); PVal _r519 = pn_str("let"); pn_bool(pn_eq(_l519, _r519)); }); pn_truthy(_o518) ? _o518 : (({ PVal _l520 = pn_get(pv_t, pn_str("value")); PVal _r520 = pn_str("var"); pn_bool(pn_eq(_l520, _r520)); })); }); pn_truthy(_o517) ? _o517 : (({ PVal _l521 = pn_get(pv_t, pn_str("value")); PVal _r521 = pn_str("const"); pn_bool(pn_eq(_l521, _r521)); })); }))) {
      PVal pv_kw = pn_get(pf_advance(pv_p), pn_str("value"));
      PVal pv_nt = pf_peek(pv_p);
      if (pn_truthy(({ PVal _l522 = pn_get(pv_nt, pn_str("kind")); PVal _r522 = pn_str("IDENT"); pn_bool(!pn_eq(_l522, _r522)); }))) {
        (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l523 = ({ PVal _l524 = pn_str("expected variable name after '"); PVal _r524 = pv_kw; pn_add(_l524, _r524); }); PVal _r523 = pn_str("'"); pn_add(_l523, _r523); }), pn_get(pv_nt, pn_str("line")), pn_get(pv_nt, pn_str("col")), pn_str("provide an identifier")));
        { PVal _rv = pn_null(); return _rv; }
      }
      PVal pv_name = pn_get(pf_advance(pv_p), pn_str("value"));
      PVal pv_ty = pn_str("");
      if (pn_truthy(pf_match_op(pv_p, pn_str(":")))) {
        pv_ty = pf_parse_type(pv_p);
      }
      (void)(pf_expect_op(pv_p, pn_str("="), pn_str("E201"), pn_str("initialize variable with '= <expr>'")));
      PVal pv_val = pf_parse_expr(pv_p);
      { PVal _rv = ({ PVal _d525 = pn_dict_new(); pn_dict_set(_d525, pn_str("k"), pn_str("Let")); pn_dict_set(_d525, pn_str("mutable"), ({ PVal _l526 = pv_kw; PVal _r526 = pn_str("var"); pn_bool(pn_eq(_l526, _r526)); })); pn_dict_set(_d525, pn_str("name"), pv_name); pn_dict_set(_d525, pn_str("ty"), pv_ty); pn_dict_set(_d525, pn_str("val"), pv_val); pn_dict_set(_d525, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d525, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d525; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l527 = pn_get(pv_t, pn_str("value")); PVal _r527 = pn_str("fn"); pn_bool(pn_eq(_l527, _r527)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_nt = pf_peek(pv_p);
      if (pn_truthy(({ PVal _l528 = pn_get(pv_nt, pn_str("kind")); PVal _r528 = pn_str("IDENT"); pn_bool(!pn_eq(_l528, _r528)); }))) {
        (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected function name after 'fn'"), pn_get(pv_nt, pn_str("line")), pn_get(pv_nt, pn_str("col")), pn_str("give the function a name")));
        { PVal _rv = pn_null(); return _rv; }
      }
      PVal pv_name = pn_get(pf_advance(pv_p), pn_str("value"));
      (void)(pf_expect_op(pv_p, pn_str("("), pn_str("E202"), pn_str("add parameter list '(...)'")));
      PVal pv_params = pn_list_new();
      while (pn_truthy(({ PVal _a529 = ({ PVal _l530 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r530 = pn_str("EOF"); pn_bool(!pn_eq(_l530, _r530)); }); pn_truthy(_a529) ? (pn_bool(!pn_truthy(({ PVal _a531 = ({ PVal _l532 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r532 = pn_str("OP"); pn_bool(pn_eq(_l532, _r532)); }); pn_truthy(_a531) ? (({ PVal _l533 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r533 = pn_str(")"); pn_bool(pn_eq(_l533, _r533)); })) : _a531; })))) : _a529; }))) {
        PVal pv_pt = pf_peek(pv_p);
        if (pn_truthy(({ PVal _l534 = pn_get(pv_pt, pn_str("kind")); PVal _r534 = pn_str("IDENT"); pn_bool(!pn_eq(_l534, _r534)); }))) {
          (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l535 = ({ PVal _l536 = pn_str("expected parameter name, found '"); PVal _r536 = pn_get(pv_pt, pn_str("value")); pn_add(_l536, _r536); }); PVal _r535 = pn_str("'"); pn_add(_l535, _r535); }), pn_get(pv_pt, pn_str("line")), pn_get(pv_pt, pn_str("col")), pn_str("use an identifier")));
          (void)(pf_advance(pv_p));
          break;
        }
        PVal pv_pname = pn_get(pf_advance(pv_p), pn_str("value"));
        PVal pv_pty = pn_str("any");
        if (pn_truthy(pf_match_op(pv_p, pn_str(":")))) {
          pv_pty = pf_parse_type(pv_p);
        }
        (void)(pn_list_push(pv_params, ({ PVal _d537 = pn_dict_new(); pn_dict_set(_d537, pn_str("name"), pv_pname); pn_dict_set(_d537, pn_str("ty"), pv_pty); pn_dict_set(_d537, pn_str("line"), pn_get(pv_pt, pn_str("line"))); pn_dict_set(_d537, pn_str("col"), pn_get(pv_pt, pn_str("col"))); _d537; })));
        if (pn_truthy(pn_bool(!pn_truthy(pf_match_op(pv_p, pn_str(",")))))) {
          break;
        }
      }
      (void)(pf_expect_op(pv_p, pn_str(")"), pn_str("E202"), pn_str("close parameter list with ')'")));
      PVal pv_ret = pn_str("any");
      if (pn_truthy(pf_match_op(pv_p, pn_str("->")))) {
        pv_ret = pf_parse_type(pv_p);
      }
      PVal pv_body = pf_parse_block(pv_p);
      { PVal _rv = ({ PVal _d538 = pn_dict_new(); pn_dict_set(_d538, pn_str("k"), pn_str("Fn")); pn_dict_set(_d538, pn_str("name"), pv_name); pn_dict_set(_d538, pn_str("params"), pv_params); pn_dict_set(_d538, pn_str("ret"), pv_ret); pn_dict_set(_d538, pn_str("body"), pv_body); pn_dict_set(_d538, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d538, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d538; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l539 = pn_get(pv_t, pn_str("value")); PVal _r539 = pn_str("struct"); pn_bool(pn_eq(_l539, _r539)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_nt = pf_peek(pv_p);
      if (pn_truthy(({ PVal _l540 = pn_get(pv_nt, pn_str("kind")); PVal _r540 = pn_str("IDENT"); pn_bool(!pn_eq(_l540, _r540)); }))) {
        (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected struct name"), pn_get(pv_nt, pn_str("line")), pn_get(pv_nt, pn_str("col")), pn_str("give the struct a name")));
        { PVal _rv = pn_null(); return _rv; }
      }
      PVal pv_sname = pn_get(pf_advance(pv_p), pn_str("value"));
      (void)(pf_expect_op(pv_p, pn_str("{"), pn_str("E202"), pn_str("open struct body with '{'")));
      PVal pv_fields = pn_list_new();
      (void)(pf_skip_newlines(pv_p));
      while (pn_truthy(({ PVal _a541 = ({ PVal _l542 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r542 = pn_str("EOF"); pn_bool(!pn_eq(_l542, _r542)); }); pn_truthy(_a541) ? (pn_bool(!pn_truthy(({ PVal _a543 = ({ PVal _l544 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r544 = pn_str("OP"); pn_bool(pn_eq(_l544, _r544)); }); pn_truthy(_a543) ? (({ PVal _l545 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r545 = pn_str("}"); pn_bool(pn_eq(_l545, _r545)); })) : _a543; })))) : _a541; }))) {
        PVal pv_ft = pf_peek(pv_p);
        if (pn_truthy(({ PVal _l546 = pn_get(pv_ft, pn_str("kind")); PVal _r546 = pn_str("IDENT"); pn_bool(!pn_eq(_l546, _r546)); }))) {
          (void)(pf_advance(pv_p));
          (void)(pf_skip_newlines(pv_p));
          continue;
        }
        PVal pv_fname = pn_get(pf_advance(pv_p), pn_str("value"));
        PVal pv_fty = pn_str("any");
        if (pn_truthy(pf_match_op(pv_p, pn_str(":")))) {
          pv_fty = pf_parse_type(pv_p);
        }
        (void)(pn_list_push(pv_fields, ({ PVal _d547 = pn_dict_new(); pn_dict_set(_d547, pn_str("name"), pv_fname); pn_dict_set(_d547, pn_str("ty"), pv_fty); pn_dict_set(_d547, pn_str("line"), pn_get(pv_ft, pn_str("line"))); pn_dict_set(_d547, pn_str("col"), pn_get(pv_ft, pn_str("col"))); _d547; })));
        (void)(pf_match_op(pv_p, pn_str(",")));
        (void)(pf_skip_newlines(pv_p));
      }
      (void)(pf_expect_op(pv_p, pn_str("}"), pn_str("E202"), pn_str("close struct body with '}'")));
      { PVal _rv = ({ PVal _d548 = pn_dict_new(); pn_dict_set(_d548, pn_str("k"), pn_str("Struct")); pn_dict_set(_d548, pn_str("name"), pv_sname); pn_dict_set(_d548, pn_str("fields"), pv_fields); pn_dict_set(_d548, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d548, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d548; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l549 = pn_get(pv_t, pn_str("value")); PVal _r549 = pn_str("return"); pn_bool(pn_eq(_l549, _r549)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_nxt = pf_peek(pv_p);
      PVal pv_val = pn_null();
      if (pn_truthy(({ PVal _a550 = ({ PVal _a551 = ({ PVal _l552 = pn_get(pv_nxt, pn_str("kind")); PVal _r552 = pn_str("NEWLINE"); pn_bool(!pn_eq(_l552, _r552)); }); pn_truthy(_a551) ? (({ PVal _l553 = pn_get(pv_nxt, pn_str("kind")); PVal _r553 = pn_str("EOF"); pn_bool(!pn_eq(_l553, _r553)); })) : _a551; }); pn_truthy(_a550) ? (pn_bool(!pn_truthy(({ PVal _a554 = ({ PVal _l555 = pn_get(pv_nxt, pn_str("kind")); PVal _r555 = pn_str("OP"); pn_bool(pn_eq(_l555, _r555)); }); pn_truthy(_a554) ? (({ PVal _o556 = ({ PVal _l557 = pn_get(pv_nxt, pn_str("value")); PVal _r557 = pn_str("}"); pn_bool(pn_eq(_l557, _r557)); }); pn_truthy(_o556) ? _o556 : (({ PVal _l558 = pn_get(pv_nxt, pn_str("value")); PVal _r558 = pn_str(";"); pn_bool(pn_eq(_l558, _r558)); })); })) : _a554; })))) : _a550; }))) {
        pv_val = pf_parse_expr(pv_p);
      }
      { PVal _rv = ({ PVal _d559 = pn_dict_new(); pn_dict_set(_d559, pn_str("k"), pn_str("Return")); pn_dict_set(_d559, pn_str("val"), pv_val); pn_dict_set(_d559, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d559, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d559; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l560 = pn_get(pv_t, pn_str("value")); PVal _r560 = pn_str("break"); pn_bool(pn_eq(_l560, _r560)); }))) {
      (void)(pf_advance(pv_p));
      { PVal _rv = ({ PVal _d561 = pn_dict_new(); pn_dict_set(_d561, pn_str("k"), pn_str("Break")); pn_dict_set(_d561, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d561, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d561; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l562 = pn_get(pv_t, pn_str("value")); PVal _r562 = pn_str("continue"); pn_bool(pn_eq(_l562, _r562)); }))) {
      (void)(pf_advance(pv_p));
      { PVal _rv = ({ PVal _d563 = pn_dict_new(); pn_dict_set(_d563, pn_str("k"), pn_str("Continue")); pn_dict_set(_d563, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d563, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d563; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l564 = pn_get(pv_t, pn_str("value")); PVal _r564 = pn_str("if"); pn_bool(pn_eq(_l564, _r564)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_cond = pf_parse_expr(pv_p);
      PVal pv_then_body = pf_parse_block(pv_p);
      PVal pv_else_body = pn_list_new();
      (void)(pf_skip_newlines(pv_p));
      if (pn_truthy(pf_match_kw(pv_p, pn_str("else")))) {
        if (pn_truthy(({ PVal _a565 = ({ PVal _l566 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r566 = pn_str("KW"); pn_bool(pn_eq(_l566, _r566)); }); pn_truthy(_a565) ? (({ PVal _l567 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r567 = pn_str("if"); pn_bool(pn_eq(_l567, _r567)); })) : _a565; }))) {
          PVal pv_elif_stmt = pf_parse_stmt(pv_p);
          if (pn_truthy(({ PVal _l568 = pv_elif_stmt; PVal _r568 = pn_null(); pn_bool(!pn_eq(_l568, _r568)); }))) {
            (void)(pn_list_push(pv_else_body, pv_elif_stmt));
          }
        } else {
          pv_else_body = pf_parse_block(pv_p);
        }
      }
      { PVal _rv = ({ PVal _d569 = pn_dict_new(); pn_dict_set(_d569, pn_str("k"), pn_str("If")); pn_dict_set(_d569, pn_str("cond"), pv_cond); pn_dict_set(_d569, pn_str("then"), pv_then_body); pn_dict_set(_d569, pn_str("else"), pv_else_body); pn_dict_set(_d569, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d569, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d569; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l570 = pn_get(pv_t, pn_str("value")); PVal _r570 = pn_str("while"); pn_bool(pn_eq(_l570, _r570)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_cond = pf_parse_expr(pv_p);
      PVal pv_body = pf_parse_block(pv_p);
      { PVal _rv = ({ PVal _d571 = pn_dict_new(); pn_dict_set(_d571, pn_str("k"), pn_str("While")); pn_dict_set(_d571, pn_str("cond"), pv_cond); pn_dict_set(_d571, pn_str("body"), pv_body); pn_dict_set(_d571, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d571, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d571; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l572 = pn_get(pv_t, pn_str("value")); PVal _r572 = pn_str("for"); pn_bool(pn_eq(_l572, _r572)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_vt = pf_peek(pv_p);
      if (pn_truthy(({ PVal _l573 = pn_get(pv_vt, pn_str("kind")); PVal _r573 = pn_str("IDENT"); pn_bool(!pn_eq(_l573, _r573)); }))) {
        (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected loop variable name"), pn_get(pv_vt, pn_str("line")), pn_get(pv_vt, pn_str("col")), pn_str("use 'for item in items { ... }'")));
        { PVal _rv = pn_null(); return _rv; }
      }
      PVal pv_vname = pn_get(pf_advance(pv_p), pn_str("value"));
      if (pn_truthy(pn_bool(!pn_truthy(pf_match_kw(pv_p, pn_str("in")))))) {
        PVal pv_it = pf_peek(pv_p);
        (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected 'in' after loop variable"), pn_get(pv_it, pn_str("line")), pn_get(pv_it, pn_str("col")), ({ PVal _l574 = ({ PVal _l575 = pn_str("use 'for "); PVal _r575 = pv_vname; pn_add(_l575, _r575); }); PVal _r574 = pn_str(" in <iter> { ... }'"); pn_add(_l574, _r574); })));
      }
      PVal pv_iter_expr = pf_parse_expr(pv_p);
      PVal pv_body = pf_parse_block(pv_p);
      { PVal _rv = ({ PVal _d576 = pn_dict_new(); pn_dict_set(_d576, pn_str("k"), pn_str("For")); pn_dict_set(_d576, pn_str("var"), pv_vname); pn_dict_set(_d576, pn_str("iter"), pv_iter_expr); pn_dict_set(_d576, pn_str("body"), pv_body); pn_dict_set(_d576, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d576, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d576; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l577 = pn_get(pv_t, pn_str("value")); PVal _r577 = pn_str("import"); pn_bool(pn_eq(_l577, _r577)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_names = pn_list_new();
      if (pn_truthy(pf_match_op(pv_p, pn_str("{")))) {
        (void)(pf_skip_newlines(pv_p));
        while (pn_truthy(({ PVal _a578 = ({ PVal _l579 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r579 = pn_str("EOF"); pn_bool(!pn_eq(_l579, _r579)); }); pn_truthy(_a578) ? (pn_bool(!pn_truthy(({ PVal _a580 = ({ PVal _l581 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r581 = pn_str("OP"); pn_bool(pn_eq(_l581, _r581)); }); pn_truthy(_a580) ? (({ PVal _l582 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r582 = pn_str("}"); pn_bool(pn_eq(_l582, _r582)); })) : _a580; })))) : _a578; }))) {
          PVal pv_it = pf_peek(pv_p);
          if (pn_truthy(({ PVal _o583 = ({ PVal _l584 = pn_get(pv_it, pn_str("kind")); PVal _r584 = pn_str("IDENT"); pn_bool(pn_eq(_l584, _r584)); }); pn_truthy(_o583) ? _o583 : (({ PVal _l585 = pn_get(pv_it, pn_str("kind")); PVal _r585 = pn_str("KW"); pn_bool(pn_eq(_l585, _r585)); })); }))) {
            (void)(pn_list_push(pv_names, pn_get(pf_advance(pv_p), pn_str("value"))));
          } else {
            (void)(pf_advance(pv_p));
          }
          (void)(pf_skip_newlines(pv_p));
          if (pn_truthy(pn_bool(!pn_truthy(pf_match_op(pv_p, pn_str(",")))))) {
            break;
          }
          (void)(pf_skip_newlines(pv_p));
        }
        (void)(pf_match_op(pv_p, pn_str("}")));
      }
      PVal pv_imp_path = pn_str("");
      while (pn_truthy(({ PVal _a586 = ({ PVal _l587 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r587 = pn_str("NEWLINE"); pn_bool(!pn_eq(_l587, _r587)); }); pn_truthy(_a586) ? (({ PVal _l588 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r588 = pn_str("EOF"); pn_bool(!pn_eq(_l588, _r588)); })) : _a586; }))) {
        PVal pv_pt = pf_advance(pv_p);
        if (pn_truthy(({ PVal _a589 = ({ PVal _l590 = pn_get(pv_pt, pn_str("kind")); PVal _r590 = pn_str("STR"); pn_bool(pn_eq(_l590, _r590)); }); pn_truthy(_a589) ? (({ PVal _l591 = pv_imp_path; PVal _r591 = pn_str(""); pn_bool(pn_eq(_l591, _r591)); })) : _a589; }))) {
          pv_imp_path = pn_get(pv_pt, pn_str("value"));
        }
      }
      { PVal _rv = ({ PVal _d592 = pn_dict_new(); pn_dict_set(_d592, pn_str("k"), pn_str("Import")); pn_dict_set(_d592, pn_str("names"), pv_names); pn_dict_set(_d592, pn_str("path"), pv_imp_path); pn_dict_set(_d592, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d592, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d592; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l593 = pn_get(pv_t, pn_str("value")); PVal _r593 = pn_str("try"); pn_bool(pn_eq(_l593, _r593)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_try_body = pf_parse_block(pv_p);
      (void)(pf_skip_newlines(pv_p));
      PVal pv_err_name = pn_str("err");
      PVal pv_catch_body = pn_list_new();
      if (pn_truthy(pf_match_kw(pv_p, pn_str("catch")))) {
        if (pn_truthy(({ PVal _l594 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r594 = pn_str("IDENT"); pn_bool(pn_eq(_l594, _r594)); }))) {
          pv_err_name = pn_get(pf_advance(pv_p), pn_str("value"));
        }
        pv_catch_body = pf_parse_block(pv_p);
      }
      { PVal _rv = ({ PVal _d595 = pn_dict_new(); pn_dict_set(_d595, pn_str("k"), pn_str("Try")); pn_dict_set(_d595, pn_str("body"), pv_try_body); pn_dict_set(_d595, pn_str("err"), pv_err_name); pn_dict_set(_d595, pn_str("catch"), pv_catch_body); pn_dict_set(_d595, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d595, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d595; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l596 = pn_get(pv_t, pn_str("value")); PVal _r596 = pn_str("throw"); pn_bool(pn_eq(_l596, _r596)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_val = pf_parse_expr(pv_p);
      { PVal _rv = ({ PVal _d597 = pn_dict_new(); pn_dict_set(_d597, pn_str("k"), pn_str("Throw")); pn_dict_set(_d597, pn_str("val"), pv_val); pn_dict_set(_d597, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d597, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d597; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l598 = pn_get(pv_t, pn_str("value")); PVal _r598 = pn_str("assert"); pn_bool(pn_eq(_l598, _r598)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_val = pf_parse_expr(pv_p);
      { PVal _rv = ({ PVal _d599 = pn_dict_new(); pn_dict_set(_d599, pn_str("k"), pn_str("Assert")); pn_dict_set(_d599, pn_str("val"), pv_val); pn_dict_set(_d599, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d599, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d599; }); return _rv; }
    }
  }
  PVal pv_expr = pf_parse_expr(pv_p);
  PVal pv_nt = pf_peek(pv_p);
  if (pn_truthy(({ PVal _a600 = ({ PVal _l601 = pn_get(pv_nt, pn_str("kind")); PVal _r601 = pn_str("OP"); pn_bool(pn_eq(_l601, _r601)); }); pn_truthy(_a600) ? (({ PVal _o602 = ({ PVal _l603 = pn_get(pv_nt, pn_str("value")); PVal _r603 = pn_str("++"); pn_bool(pn_eq(_l603, _r603)); }); pn_truthy(_o602) ? _o602 : (({ PVal _l604 = pn_get(pv_nt, pn_str("value")); PVal _r604 = pn_str("--"); pn_bool(pn_eq(_l604, _r604)); })); })) : _a600; }))) {
    PVal pv_inc_op = pn_get(pf_advance(pv_p), pn_str("value"));
    if (pn_truthy(({ PVal _a605 = ({ PVal _a606 = ({ PVal _l607 = pn_get(pv_expr, pn_str("k")); PVal _r607 = pn_str("Ident"); pn_bool(!pn_eq(_l607, _r607)); }); pn_truthy(_a606) ? (({ PVal _l608 = pn_get(pv_expr, pn_str("k")); PVal _r608 = pn_str("Index"); pn_bool(!pn_eq(_l608, _r608)); })) : _a606; }); pn_truthy(_a605) ? (({ PVal _l609 = pn_get(pv_expr, pn_str("k")); PVal _r609 = pn_str("Field"); pn_bool(!pn_eq(_l609, _r609)); })) : _a605; }))) {
      (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E203"), ({ PVal _l610 = ({ PVal _l611 = pn_str("invalid target for '"); PVal _r611 = pv_inc_op; pn_add(_l611, _r611); }); PVal _r610 = pn_str("'"); pn_add(_l610, _r610); }), pn_get(pv_expr, pn_str("line")), pn_get(pv_expr, pn_str("col")), pn_str("use on a variable, index, or field")));
      { PVal _rv = pn_null(); return _rv; }
    }
    PVal pv_aop = pn_str("+=");
    if (pn_truthy(({ PVal _l612 = pv_inc_op; PVal _r612 = pn_str("--"); pn_bool(pn_eq(_l612, _r612)); }))) {
      pv_aop = pn_str("-=");
    }
    { PVal _rv = ({ PVal _d613 = pn_dict_new(); pn_dict_set(_d613, pn_str("k"), pn_str("Assign")); pn_dict_set(_d613, pn_str("op"), pv_aop); pn_dict_set(_d613, pn_str("target"), pv_expr); pn_dict_set(_d613, pn_str("val"), ({ PVal _d614 = pn_dict_new(); pn_dict_set(_d614, pn_str("k"), pn_str("Int")); pn_dict_set(_d614, pn_str("v"), pn_int(1LL)); pn_dict_set(_d614, pn_str("line"), pn_get(pv_nt, pn_str("line"))); pn_dict_set(_d614, pn_str("col"), pn_get(pv_nt, pn_str("col"))); _d614; })); pn_dict_set(_d613, pn_str("line"), pn_get(pv_nt, pn_str("line"))); pn_dict_set(_d613, pn_str("col"), pn_get(pv_nt, pn_str("col"))); _d613; }); return _rv; }
  }
  if (pn_truthy(({ PVal _a615 = ({ PVal _l616 = pn_get(pv_nt, pn_str("kind")); PVal _r616 = pn_str("OP"); pn_bool(pn_eq(_l616, _r616)); }); pn_truthy(_a615) ? (({ PVal _o617 = ({ PVal _o618 = ({ PVal _o619 = ({ PVal _o620 = ({ PVal _l621 = pn_get(pv_nt, pn_str("value")); PVal _r621 = pn_str("="); pn_bool(pn_eq(_l621, _r621)); }); pn_truthy(_o620) ? _o620 : (({ PVal _l622 = pn_get(pv_nt, pn_str("value")); PVal _r622 = pn_str("+="); pn_bool(pn_eq(_l622, _r622)); })); }); pn_truthy(_o619) ? _o619 : (({ PVal _l623 = pn_get(pv_nt, pn_str("value")); PVal _r623 = pn_str("-="); pn_bool(pn_eq(_l623, _r623)); })); }); pn_truthy(_o618) ? _o618 : (({ PVal _l624 = pn_get(pv_nt, pn_str("value")); PVal _r624 = pn_str("*="); pn_bool(pn_eq(_l624, _r624)); })); }); pn_truthy(_o617) ? _o617 : (({ PVal _l625 = pn_get(pv_nt, pn_str("value")); PVal _r625 = pn_str("/="); pn_bool(pn_eq(_l625, _r625)); })); })) : _a615; }))) {
    PVal pv_op = pn_get(pf_advance(pv_p), pn_str("value"));
    PVal pv_rhs = pf_parse_expr(pv_p);
    if (pn_truthy(({ PVal _a626 = ({ PVal _a627 = ({ PVal _l628 = pn_get(pv_expr, pn_str("k")); PVal _r628 = pn_str("Ident"); pn_bool(!pn_eq(_l628, _r628)); }); pn_truthy(_a627) ? (({ PVal _l629 = pn_get(pv_expr, pn_str("k")); PVal _r629 = pn_str("Index"); pn_bool(!pn_eq(_l629, _r629)); })) : _a627; }); pn_truthy(_a626) ? (({ PVal _l630 = pn_get(pv_expr, pn_str("k")); PVal _r630 = pn_str("Field"); pn_bool(!pn_eq(_l630, _r630)); })) : _a626; }))) {
      (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E203"), pn_str("invalid assignment target"), pn_get(pv_expr, pn_str("line")), pn_get(pv_expr, pn_str("col")), pn_str("assign to a variable, index, or field")));
      { PVal _rv = pn_null(); return _rv; }
    }
    { PVal _rv = ({ PVal _d631 = pn_dict_new(); pn_dict_set(_d631, pn_str("k"), pn_str("Assign")); pn_dict_set(_d631, pn_str("op"), pv_op); pn_dict_set(_d631, pn_str("target"), pv_expr); pn_dict_set(_d631, pn_str("val"), pv_rhs); pn_dict_set(_d631, pn_str("line"), pn_get(pv_nt, pn_str("line"))); pn_dict_set(_d631, pn_str("col"), pn_get(pv_nt, pn_str("col"))); _d631; }); return _rv; }
  }
  { PVal _rv = ({ PVal _d632 = pn_dict_new(); pn_dict_set(_d632, pn_str("k"), pn_str("ExprStmt")); pn_dict_set(_d632, pn_str("expr"), pv_expr); pn_dict_set(_d632, pn_str("line"), pn_get(pv_expr, pn_str("line"))); pn_dict_set(_d632, pn_str("col"), pn_get(pv_expr, pn_str("col"))); _d632; }); return _rv; }
  return pn_null();
}

static PVal pf_parse_expr(PVal pv_p) {
  { PVal _rv = pf_parse_or(pv_p); return _rv; }
  return pn_null();
}

static PVal pf_parse_or(PVal pv_p) {
  PVal pv_left = pf_parse_and(pv_p);
  while (pn_truthy(pn_bool(1))) {
    PVal pv_nxt = pf_peek_nonl(pv_p);
    if (pn_truthy(({ PVal _o633 = ({ PVal _a634 = ({ PVal _l635 = pn_get(pv_nxt, pn_str("kind")); PVal _r635 = pn_str("KW"); pn_bool(pn_eq(_l635, _r635)); }); pn_truthy(_a634) ? (({ PVal _l636 = pn_get(pv_nxt, pn_str("value")); PVal _r636 = pn_str("or"); pn_bool(pn_eq(_l636, _r636)); })) : _a634; }); pn_truthy(_o633) ? _o633 : (({ PVal _a637 = ({ PVal _l638 = pn_get(pv_nxt, pn_str("kind")); PVal _r638 = pn_str("OP"); pn_bool(pn_eq(_l638, _r638)); }); pn_truthy(_a637) ? (({ PVal _l639 = pn_get(pv_nxt, pn_str("value")); PVal _r639 = pn_str("||"); pn_bool(pn_eq(_l639, _r639)); })) : _a637; })); }))) {
      (void)(pf_skip_newlines(pv_p));
      PVal pv_op = pf_advance(pv_p);
      (void)(pf_skip_newlines(pv_p));
      PVal pv_right = pf_parse_and(pv_p);
      pv_left = ({ PVal _d640 = pn_dict_new(); pn_dict_set(_d640, pn_str("k"), pn_str("Bin")); pn_dict_set(_d640, pn_str("op"), pn_str("or")); pn_dict_set(_d640, pn_str("l"), pv_left); pn_dict_set(_d640, pn_str("r"), pv_right); pn_dict_set(_d640, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d640, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d640; });
    } else {
      break;
    }
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_parse_and(PVal pv_p) {
  PVal pv_left = pf_parse_eq(pv_p);
  while (pn_truthy(pn_bool(1))) {
    PVal pv_nxt = pf_peek_nonl(pv_p);
    if (pn_truthy(({ PVal _o641 = ({ PVal _a642 = ({ PVal _l643 = pn_get(pv_nxt, pn_str("kind")); PVal _r643 = pn_str("KW"); pn_bool(pn_eq(_l643, _r643)); }); pn_truthy(_a642) ? (({ PVal _l644 = pn_get(pv_nxt, pn_str("value")); PVal _r644 = pn_str("and"); pn_bool(pn_eq(_l644, _r644)); })) : _a642; }); pn_truthy(_o641) ? _o641 : (({ PVal _a645 = ({ PVal _l646 = pn_get(pv_nxt, pn_str("kind")); PVal _r646 = pn_str("OP"); pn_bool(pn_eq(_l646, _r646)); }); pn_truthy(_a645) ? (({ PVal _l647 = pn_get(pv_nxt, pn_str("value")); PVal _r647 = pn_str("&&"); pn_bool(pn_eq(_l647, _r647)); })) : _a645; })); }))) {
      (void)(pf_skip_newlines(pv_p));
      PVal pv_op = pf_advance(pv_p);
      (void)(pf_skip_newlines(pv_p));
      PVal pv_right = pf_parse_eq(pv_p);
      pv_left = ({ PVal _d648 = pn_dict_new(); pn_dict_set(_d648, pn_str("k"), pn_str("Bin")); pn_dict_set(_d648, pn_str("op"), pn_str("and")); pn_dict_set(_d648, pn_str("l"), pv_left); pn_dict_set(_d648, pn_str("r"), pv_right); pn_dict_set(_d648, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d648, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d648; });
    } else {
      break;
    }
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_parse_eq(PVal pv_p) {
  PVal pv_left = pf_parse_cmp(pv_p);
  while (pn_truthy(({ PVal _a649 = ({ PVal _l650 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r650 = pn_str("OP"); pn_bool(pn_eq(_l650, _r650)); }); pn_truthy(_a649) ? (({ PVal _o651 = ({ PVal _l652 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r652 = pn_str("=="); pn_bool(pn_eq(_l652, _r652)); }); pn_truthy(_o651) ? _o651 : (({ PVal _l653 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r653 = pn_str("!="); pn_bool(pn_eq(_l653, _r653)); })); })) : _a649; }))) {
    PVal pv_op = pf_advance(pv_p);
    PVal pv_right = pf_parse_cmp(pv_p);
    pv_left = ({ PVal _d654 = pn_dict_new(); pn_dict_set(_d654, pn_str("k"), pn_str("Bin")); pn_dict_set(_d654, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d654, pn_str("l"), pv_left); pn_dict_set(_d654, pn_str("r"), pv_right); pn_dict_set(_d654, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d654, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d654; });
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_parse_cmp(PVal pv_p) {
  PVal pv_left = pf_parse_add(pv_p);
  while (pn_truthy(({ PVal _a655 = ({ PVal _l656 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r656 = pn_str("OP"); pn_bool(pn_eq(_l656, _r656)); }); pn_truthy(_a655) ? (({ PVal _o657 = ({ PVal _o658 = ({ PVal _o659 = ({ PVal _l660 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r660 = pn_str("<"); pn_bool(pn_eq(_l660, _r660)); }); pn_truthy(_o659) ? _o659 : (({ PVal _l661 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r661 = pn_str("<="); pn_bool(pn_eq(_l661, _r661)); })); }); pn_truthy(_o658) ? _o658 : (({ PVal _l662 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r662 = pn_str(">"); pn_bool(pn_eq(_l662, _r662)); })); }); pn_truthy(_o657) ? _o657 : (({ PVal _l663 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r663 = pn_str(">="); pn_bool(pn_eq(_l663, _r663)); })); })) : _a655; }))) {
    PVal pv_op = pf_advance(pv_p);
    PVal pv_right = pf_parse_add(pv_p);
    pv_left = ({ PVal _d664 = pn_dict_new(); pn_dict_set(_d664, pn_str("k"), pn_str("Bin")); pn_dict_set(_d664, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d664, pn_str("l"), pv_left); pn_dict_set(_d664, pn_str("r"), pv_right); pn_dict_set(_d664, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d664, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d664; });
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_parse_add(PVal pv_p) {
  PVal pv_left = pf_parse_mul(pv_p);
  while (pn_truthy(pn_bool(1))) {
    PVal pv_nxt = pf_peek_nonl(pv_p);
    if (pn_truthy(({ PVal _a665 = ({ PVal _l666 = pn_get(pv_nxt, pn_str("kind")); PVal _r666 = pn_str("OP"); pn_bool(pn_eq(_l666, _r666)); }); pn_truthy(_a665) ? (({ PVal _o667 = ({ PVal _l668 = pn_get(pv_nxt, pn_str("value")); PVal _r668 = pn_str("+"); pn_bool(pn_eq(_l668, _r668)); }); pn_truthy(_o667) ? _o667 : (({ PVal _l669 = pn_get(pv_nxt, pn_str("value")); PVal _r669 = pn_str("-"); pn_bool(pn_eq(_l669, _r669)); })); })) : _a665; }))) {
      if (pn_truthy(({ PVal _a670 = ({ PVal _l671 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r671 = pn_str("NEWLINE"); pn_bool(pn_eq(_l671, _r671)); }); pn_truthy(_a670) ? (({ PVal _l672 = pn_get(pv_nxt, pn_str("value")); PVal _r672 = pn_str("-"); pn_bool(pn_eq(_l672, _r672)); })) : _a670; }))) {
        break;
      }
      (void)(pf_skip_newlines(pv_p));
      PVal pv_op = pf_advance(pv_p);
      (void)(pf_skip_newlines(pv_p));
      PVal pv_right = pf_parse_mul(pv_p);
      pv_left = ({ PVal _d673 = pn_dict_new(); pn_dict_set(_d673, pn_str("k"), pn_str("Bin")); pn_dict_set(_d673, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d673, pn_str("l"), pv_left); pn_dict_set(_d673, pn_str("r"), pv_right); pn_dict_set(_d673, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d673, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d673; });
    } else {
      break;
    }
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_parse_mul(PVal pv_p) {
  PVal pv_left = pf_parse_unary(pv_p);
  while (pn_truthy(({ PVal _o674 = ({ PVal _a675 = ({ PVal _l676 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r676 = pn_str("OP"); pn_bool(pn_eq(_l676, _r676)); }); pn_truthy(_a675) ? (({ PVal _o677 = ({ PVal _o678 = ({ PVal _l679 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r679 = pn_str("*"); pn_bool(pn_eq(_l679, _r679)); }); pn_truthy(_o678) ? _o678 : (({ PVal _l680 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r680 = pn_str("/"); pn_bool(pn_eq(_l680, _r680)); })); }); pn_truthy(_o677) ? _o677 : (({ PVal _l681 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r681 = pn_str("%"); pn_bool(pn_eq(_l681, _r681)); })); })) : _a675; }); pn_truthy(_o674) ? _o674 : (({ PVal _a682 = ({ PVal _l683 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r683 = pn_str("KW"); pn_bool(pn_eq(_l683, _r683)); }); pn_truthy(_a682) ? (({ PVal _l684 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r684 = pn_str("div"); pn_bool(pn_eq(_l684, _r684)); })) : _a682; })); }))) {
    PVal pv_op = pf_advance(pv_p);
    PVal pv_right = pf_parse_unary(pv_p);
    pv_left = ({ PVal _d685 = pn_dict_new(); pn_dict_set(_d685, pn_str("k"), pn_str("Bin")); pn_dict_set(_d685, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d685, pn_str("l"), pv_left); pn_dict_set(_d685, pn_str("r"), pv_right); pn_dict_set(_d685, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d685, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d685; });
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_parse_unary(PVal pv_p) {
  PVal pv_t = pf_peek(pv_p);
  if (pn_truthy(({ PVal _o686 = ({ PVal _a687 = ({ PVal _l688 = pn_get(pv_t, pn_str("kind")); PVal _r688 = pn_str("OP"); pn_bool(pn_eq(_l688, _r688)); }); pn_truthy(_a687) ? (({ PVal _o689 = ({ PVal _l690 = pn_get(pv_t, pn_str("value")); PVal _r690 = pn_str("-"); pn_bool(pn_eq(_l690, _r690)); }); pn_truthy(_o689) ? _o689 : (({ PVal _l691 = pn_get(pv_t, pn_str("value")); PVal _r691 = pn_str("!"); pn_bool(pn_eq(_l691, _r691)); })); })) : _a687; }); pn_truthy(_o686) ? _o686 : (({ PVal _a692 = ({ PVal _l693 = pn_get(pv_t, pn_str("kind")); PVal _r693 = pn_str("KW"); pn_bool(pn_eq(_l693, _r693)); }); pn_truthy(_a692) ? (({ PVal _l694 = pn_get(pv_t, pn_str("value")); PVal _r694 = pn_str("not"); pn_bool(pn_eq(_l694, _r694)); })) : _a692; })); }))) {
    (void)(pf_advance(pv_p));
    PVal pv_inner = pf_parse_unary(pv_p);
    PVal pv_op = pn_get(pv_t, pn_str("value"));
    if (pn_truthy(({ PVal _l695 = pv_op; PVal _r695 = pn_str("!"); pn_bool(pn_eq(_l695, _r695)); }))) {
      pv_op = pn_str("not");
    }
    { PVal _rv = ({ PVal _d696 = pn_dict_new(); pn_dict_set(_d696, pn_str("k"), pn_str("Un")); pn_dict_set(_d696, pn_str("op"), pv_op); pn_dict_set(_d696, pn_str("e"), pv_inner); pn_dict_set(_d696, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d696, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d696; }); return _rv; }
  }
  { PVal _rv = pf_parse_postfix(pv_p); return _rv; }
  return pn_null();
}

static PVal pf_parse_postfix(PVal pv_p) {
  PVal pv_expr = pf_parse_primary(pv_p);
  while (pn_truthy(pn_bool(1))) {
    if (pn_truthy(pf_match_op(pv_p, pn_str("(")))) {
      PVal pv_call_args = pn_list_new();
      while (pn_truthy(({ PVal _a697 = ({ PVal _l698 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r698 = pn_str("EOF"); pn_bool(!pn_eq(_l698, _r698)); }); pn_truthy(_a697) ? (pn_bool(!pn_truthy(({ PVal _a699 = ({ PVal _l700 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r700 = pn_str("OP"); pn_bool(pn_eq(_l700, _r700)); }); pn_truthy(_a699) ? (({ PVal _l701 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r701 = pn_str(")"); pn_bool(pn_eq(_l701, _r701)); })) : _a699; })))) : _a697; }))) {
        (void)(pn_list_push(pv_call_args, pf_parse_expr(pv_p)));
        if (pn_truthy(pn_bool(!pn_truthy(pf_match_op(pv_p, pn_str(",")))))) {
          break;
        }
      }
      (void)(pf_expect_op(pv_p, pn_str(")"), pn_str("E202"), pn_str("close argument list with ')'")));
      pv_expr = ({ PVal _d702 = pn_dict_new(); pn_dict_set(_d702, pn_str("k"), pn_str("Call")); pn_dict_set(_d702, pn_str("callee"), pv_expr); pn_dict_set(_d702, pn_str("args"), pv_call_args); pn_dict_set(_d702, pn_str("line"), pn_get(pv_expr, pn_str("line"))); pn_dict_set(_d702, pn_str("col"), pn_get(pv_expr, pn_str("col"))); _d702; });
    } else {
      if (pn_truthy(pf_match_op(pv_p, pn_str("[")))) {
        PVal pv_idx = pf_parse_expr(pv_p);
        (void)(pf_expect_op(pv_p, pn_str("]"), pn_str("E202"), pn_str("close index with ']'")));
        pv_expr = ({ PVal _d703 = pn_dict_new(); pn_dict_set(_d703, pn_str("k"), pn_str("Index")); pn_dict_set(_d703, pn_str("obj"), pv_expr); pn_dict_set(_d703, pn_str("idx"), pv_idx); pn_dict_set(_d703, pn_str("line"), pn_get(pv_expr, pn_str("line"))); pn_dict_set(_d703, pn_str("col"), pn_get(pv_expr, pn_str("col"))); _d703; });
      } else {
        if (pn_truthy(pf_match_op(pv_p, pn_str(".")))) {
          PVal pv_mt = pf_peek(pv_p);
          if (pn_truthy(({ PVal _a704 = ({ PVal _l705 = pn_get(pv_mt, pn_str("kind")); PVal _r705 = pn_str("IDENT"); pn_bool(!pn_eq(_l705, _r705)); }); pn_truthy(_a704) ? (({ PVal _l706 = pn_get(pv_mt, pn_str("kind")); PVal _r706 = pn_str("KW"); pn_bool(!pn_eq(_l706, _r706)); })) : _a704; }))) {
            (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected member name after '.'"), pn_get(pv_mt, pn_str("line")), pn_get(pv_mt, pn_str("col")), pn_str("provide a field or method name")));
            break;
          }
          PVal pv_mname = pn_get(pf_advance(pv_p), pn_str("value"));
          if (pn_truthy(pf_match_op(pv_p, pn_str("(")))) {
            PVal pv_margs = pn_list_new();
            while (pn_truthy(({ PVal _a707 = ({ PVal _l708 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r708 = pn_str("EOF"); pn_bool(!pn_eq(_l708, _r708)); }); pn_truthy(_a707) ? (pn_bool(!pn_truthy(({ PVal _a709 = ({ PVal _l710 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r710 = pn_str("OP"); pn_bool(pn_eq(_l710, _r710)); }); pn_truthy(_a709) ? (({ PVal _l711 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r711 = pn_str(")"); pn_bool(pn_eq(_l711, _r711)); })) : _a709; })))) : _a707; }))) {
              (void)(pn_list_push(pv_margs, pf_parse_expr(pv_p)));
              if (pn_truthy(pn_bool(!pn_truthy(pf_match_op(pv_p, pn_str(",")))))) {
                break;
              }
            }
            (void)(pf_expect_op(pv_p, pn_str(")"), pn_str("E202"), pn_str("close method arguments with ')'")));
            pv_expr = ({ PVal _d712 = pn_dict_new(); pn_dict_set(_d712, pn_str("k"), pn_str("Method")); pn_dict_set(_d712, pn_str("obj"), pv_expr); pn_dict_set(_d712, pn_str("name"), pv_mname); pn_dict_set(_d712, pn_str("args"), pv_margs); pn_dict_set(_d712, pn_str("line"), pn_get(pv_mt, pn_str("line"))); pn_dict_set(_d712, pn_str("col"), pn_get(pv_mt, pn_str("col"))); _d712; });
          } else {
            pv_expr = ({ PVal _d713 = pn_dict_new(); pn_dict_set(_d713, pn_str("k"), pn_str("Field")); pn_dict_set(_d713, pn_str("obj"), pv_expr); pn_dict_set(_d713, pn_str("name"), pv_mname); pn_dict_set(_d713, pn_str("line"), pn_get(pv_mt, pn_str("line"))); pn_dict_set(_d713, pn_str("col"), pn_get(pv_mt, pn_str("col"))); _d713; });
          }
        } else {
          break;
        }
      }
    }
  }
  { PVal _rv = pv_expr; return _rv; }
  return pn_null();
}

static PVal pf_parse_primary(PVal pv_p) {
  PVal pv_t = pf_peek(pv_p);
  if (pn_truthy(({ PVal _l714 = pn_get(pv_t, pn_str("kind")); PVal _r714 = pn_str("INT"); pn_bool(pn_eq(_l714, _r714)); }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = ({ PVal _d715 = pn_dict_new(); pn_dict_set(_d715, pn_str("k"), pn_str("Int")); pn_dict_set(_d715, pn_str("v"), pn_to_int(pn_get(pv_t, pn_str("value")))); pn_dict_set(_d715, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d715, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d715; }); return _rv; }
  }
  if (pn_truthy(({ PVal _l716 = pn_get(pv_t, pn_str("kind")); PVal _r716 = pn_str("FLOAT"); pn_bool(pn_eq(_l716, _r716)); }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = ({ PVal _d717 = pn_dict_new(); pn_dict_set(_d717, pn_str("k"), pn_str("Float")); pn_dict_set(_d717, pn_str("v"), pn_to_float(pn_get(pv_t, pn_str("value")))); pn_dict_set(_d717, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d717, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d717; }); return _rv; }
  }
  if (pn_truthy(({ PVal _l718 = pn_get(pv_t, pn_str("kind")); PVal _r718 = pn_str("STR"); pn_bool(pn_eq(_l718, _r718)); }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = ({ PVal _d719 = pn_dict_new(); pn_dict_set(_d719, pn_str("k"), pn_str("Str")); pn_dict_set(_d719, pn_str("v"), pn_get(pv_t, pn_str("value"))); pn_dict_set(_d719, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d719, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d719; }); return _rv; }
  }
  if (pn_truthy(({ PVal _a720 = ({ PVal _l721 = pn_get(pv_t, pn_str("kind")); PVal _r721 = pn_str("KW"); pn_bool(pn_eq(_l721, _r721)); }); pn_truthy(_a720) ? (({ PVal _l722 = pn_get(pv_t, pn_str("value")); PVal _r722 = pn_str("true"); pn_bool(pn_eq(_l722, _r722)); })) : _a720; }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = ({ PVal _d723 = pn_dict_new(); pn_dict_set(_d723, pn_str("k"), pn_str("Bool")); pn_dict_set(_d723, pn_str("v"), pn_bool(1)); pn_dict_set(_d723, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d723, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d723; }); return _rv; }
  }
  if (pn_truthy(({ PVal _a724 = ({ PVal _l725 = pn_get(pv_t, pn_str("kind")); PVal _r725 = pn_str("KW"); pn_bool(pn_eq(_l725, _r725)); }); pn_truthy(_a724) ? (({ PVal _l726 = pn_get(pv_t, pn_str("value")); PVal _r726 = pn_str("false"); pn_bool(pn_eq(_l726, _r726)); })) : _a724; }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = ({ PVal _d727 = pn_dict_new(); pn_dict_set(_d727, pn_str("k"), pn_str("Bool")); pn_dict_set(_d727, pn_str("v"), pn_bool(0)); pn_dict_set(_d727, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d727, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d727; }); return _rv; }
  }
  if (pn_truthy(({ PVal _a728 = ({ PVal _l729 = pn_get(pv_t, pn_str("kind")); PVal _r729 = pn_str("KW"); pn_bool(pn_eq(_l729, _r729)); }); pn_truthy(_a728) ? (({ PVal _l730 = pn_get(pv_t, pn_str("value")); PVal _r730 = pn_str("null"); pn_bool(pn_eq(_l730, _r730)); })) : _a728; }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = ({ PVal _d731 = pn_dict_new(); pn_dict_set(_d731, pn_str("k"), pn_str("Null")); pn_dict_set(_d731, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d731, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d731; }); return _rv; }
  }
  if (pn_truthy(({ PVal _l732 = pn_get(pv_t, pn_str("kind")); PVal _r732 = pn_str("IDENT"); pn_bool(pn_eq(_l732, _r732)); }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = ({ PVal _d733 = pn_dict_new(); pn_dict_set(_d733, pn_str("k"), pn_str("Ident")); pn_dict_set(_d733, pn_str("name"), pn_get(pv_t, pn_str("value"))); pn_dict_set(_d733, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d733, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d733; }); return _rv; }
  }
  if (pn_truthy(pf_match_op(pv_p, pn_str("(")))) {
    PVal pv_e = pf_parse_expr(pv_p);
    (void)(pf_expect_op(pv_p, pn_str(")"), pn_str("E202"), pn_str("add matching ')'")));
    { PVal _rv = pv_e; return _rv; }
  }
  if (pn_truthy(pf_match_op(pv_p, pn_str("[")))) {
    PVal pv_items = pn_list_new();
    (void)(pf_skip_newlines(pv_p));
    while (pn_truthy(({ PVal _a734 = ({ PVal _l735 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r735 = pn_str("EOF"); pn_bool(!pn_eq(_l735, _r735)); }); pn_truthy(_a734) ? (pn_bool(!pn_truthy(({ PVal _a736 = ({ PVal _l737 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r737 = pn_str("OP"); pn_bool(pn_eq(_l737, _r737)); }); pn_truthy(_a736) ? (({ PVal _l738 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r738 = pn_str("]"); pn_bool(pn_eq(_l738, _r738)); })) : _a736; })))) : _a734; }))) {
      (void)(pn_list_push(pv_items, pf_parse_expr(pv_p)));
      (void)(pf_skip_newlines(pv_p));
      if (pn_truthy(pn_bool(!pn_truthy(pf_match_op(pv_p, pn_str(",")))))) {
        break;
      }
      (void)(pf_skip_newlines(pv_p));
    }
    (void)(pf_expect_op(pv_p, pn_str("]"), pn_str("E202"), pn_str("add matching ']'")));
    { PVal _rv = ({ PVal _d739 = pn_dict_new(); pn_dict_set(_d739, pn_str("k"), pn_str("Array")); pn_dict_set(_d739, pn_str("items"), pv_items); pn_dict_set(_d739, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d739, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d739; }); return _rv; }
  }
  if (pn_truthy(pf_match_op(pv_p, pn_str("{")))) {
    PVal pv_entries = pn_list_new();
    (void)(pf_skip_newlines(pv_p));
    while (pn_truthy(({ PVal _a740 = ({ PVal _l741 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r741 = pn_str("EOF"); pn_bool(!pn_eq(_l741, _r741)); }); pn_truthy(_a740) ? (pn_bool(!pn_truthy(({ PVal _a742 = ({ PVal _l743 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r743 = pn_str("OP"); pn_bool(pn_eq(_l743, _r743)); }); pn_truthy(_a742) ? (({ PVal _l744 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r744 = pn_str("}"); pn_bool(pn_eq(_l744, _r744)); })) : _a742; })))) : _a740; }))) {
      PVal pv_dk = pf_parse_expr(pv_p);
      (void)(pf_skip_newlines(pv_p));
      (void)(pf_expect_op(pv_p, pn_str(":"), pn_str("E201"), pn_str("separate dict key and value with ':'")));
      (void)(pf_skip_newlines(pv_p));
      PVal pv_dv = pf_parse_expr(pv_p);
      (void)(pn_list_push(pv_entries, ({ PVal _l745 = pn_list_new(); pn_list_push(_l745, pv_dk); pn_list_push(_l745, pv_dv); _l745; })));
      (void)(pf_skip_newlines(pv_p));
      if (pn_truthy(pn_bool(!pn_truthy(pf_match_op(pv_p, pn_str(",")))))) {
        break;
      }
      (void)(pf_skip_newlines(pv_p));
    }
    (void)(pf_expect_op(pv_p, pn_str("}"), pn_str("E202"), pn_str("add matching '}'")));
    { PVal _rv = ({ PVal _d746 = pn_dict_new(); pn_dict_set(_d746, pn_str("k"), pn_str("Dict")); pn_dict_set(_d746, pn_str("entries"), pv_entries); pn_dict_set(_d746, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d746, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d746; }); return _rv; }
  }
  (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l747 = ({ PVal _l748 = pn_str("unexpected token '"); PVal _r748 = pn_get(pv_t, pn_str("value")); pn_add(_l748, _r748); }); PVal _r747 = pn_str("'"); pn_add(_l747, _r747); }), pn_get(pv_t, pn_str("line")), pn_get(pv_t, pn_str("col")), pn_str("expected an expression")));
  (void)(pf_advance(pv_p));
  { PVal _rv = ({ PVal _d749 = pn_dict_new(); pn_dict_set(_d749, pn_str("k"), pn_str("Null")); pn_dict_set(_d749, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d749, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d749; }); return _rv; }
  return pn_null();
}

static PVal pf_summarize_program(PVal pv_prog) {
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_lines = ({ PVal _l750 = pn_list_new(); pn_list_push(_l750, ({ PVal _l751 = ({ PVal _l752 = pn_str("Program("); PVal _r752 = pn_to_str(pn_len(pv_stmts)); pn_add(_l752, _r752); }); PVal _r751 = pn_str(" statements)"); pn_add(_l751, _r751); })); _l750; });
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l753 = pv_i; PVal _r753 = pn_len(pv_stmts); pn_bool(pn_cmp(_l753, _r753) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    PVal pv_kind = pn_get(pv_s, pn_str("k"));
    if (pn_truthy(({ PVal _l754 = pv_kind; PVal _r754 = pn_str("Fn"); pn_bool(pn_eq(_l754, _r754)); }))) {
      (void)(pn_list_push(pv_lines, ({ PVal _l755 = ({ PVal _l756 = ({ PVal _l757 = ({ PVal _l758 = ({ PVal _l759 = pn_str("  Fn "); PVal _r759 = pn_get(pv_s, pn_str("name")); pn_add(_l759, _r759); }); PVal _r758 = pn_str("("); pn_add(_l758, _r758); }); PVal _r757 = pn_to_str(pn_len(pn_get(pv_s, pn_str("params")))); pn_add(_l757, _r757); }); PVal _r756 = pn_str(" params) -> "); pn_add(_l756, _r756); }); PVal _r755 = pn_get(pv_s, pn_str("ret")); pn_add(_l755, _r755); })));
    } else {
      if (pn_truthy(({ PVal _l760 = pv_kind; PVal _r760 = pn_str("Let"); pn_bool(pn_eq(_l760, _r760)); }))) {
        PVal pv_kw = pn_str("let");
        if (pn_truthy(pn_get(pv_s, pn_str("mutable")))) {
          pv_kw = pn_str("var");
        }
        (void)(pn_list_push(pv_lines, ({ PVal _l761 = ({ PVal _l762 = ({ PVal _l763 = pn_str("  "); PVal _r763 = pv_kw; pn_add(_l763, _r763); }); PVal _r762 = pn_str(" "); pn_add(_l762, _r762); }); PVal _r761 = pn_get(pv_s, pn_str("name")); pn_add(_l761, _r761); })));
      } else {
        if (pn_truthy(({ PVal _l764 = pv_kind; PVal _r764 = pn_str("Struct"); pn_bool(pn_eq(_l764, _r764)); }))) {
          (void)(pn_list_push(pv_lines, ({ PVal _l765 = ({ PVal _l766 = ({ PVal _l767 = ({ PVal _l768 = pn_str("  Struct "); PVal _r768 = pn_get(pv_s, pn_str("name")); pn_add(_l768, _r768); }); PVal _r767 = pn_str("("); pn_add(_l767, _r767); }); PVal _r766 = pn_to_str(pn_len(pn_get(pv_s, pn_str("fields")))); pn_add(_l766, _r766); }); PVal _r765 = pn_str(" fields)"); pn_add(_l765, _r765); })));
        } else {
          (void)(pn_list_push(pv_lines, ({ PVal _l769 = pn_str("  "); PVal _r769 = pv_kind; pn_add(_l769, _r769); })));
        }
      }
    }
    pv_i = ({ PVal _l770 = pv_i; PVal _r770 = pn_int(1LL); pn_add(_l770, _r770); });
  }
  { PVal _rv = pn_join(pv_lines, pn_str("\n")); return _rv; }
  return pn_null();
}

static PVal pf_builtin_signatures(void) {
  { PVal _rv = ({ PVal _d771 = pn_dict_new(); pn_dict_set(_d771, pn_str("print"), ({ PVal _d772 = pn_dict_new(); pn_dict_set(_d772, pn_str("min"), pn_int(0LL)); pn_dict_set(_d772, pn_str("max"), pn_int(99LL)); pn_dict_set(_d772, pn_str("ret"), pn_str("null")); _d772; })); pn_dict_set(_d771, pn_str("len"), ({ PVal _d773 = pn_dict_new(); pn_dict_set(_d773, pn_str("min"), pn_int(1LL)); pn_dict_set(_d773, pn_str("max"), pn_int(1LL)); pn_dict_set(_d773, pn_str("ret"), pn_str("int")); _d773; })); pn_dict_set(_d771, pn_str("str"), ({ PVal _d774 = pn_dict_new(); pn_dict_set(_d774, pn_str("min"), pn_int(1LL)); pn_dict_set(_d774, pn_str("max"), pn_int(1LL)); pn_dict_set(_d774, pn_str("ret"), pn_str("string")); _d774; })); pn_dict_set(_d771, pn_str("int"), ({ PVal _d775 = pn_dict_new(); pn_dict_set(_d775, pn_str("min"), pn_int(1LL)); pn_dict_set(_d775, pn_str("max"), pn_int(2LL)); pn_dict_set(_d775, pn_str("ret"), pn_str("int")); _d775; })); pn_dict_set(_d771, pn_str("float"), ({ PVal _d776 = pn_dict_new(); pn_dict_set(_d776, pn_str("min"), pn_int(1LL)); pn_dict_set(_d776, pn_str("max"), pn_int(1LL)); pn_dict_set(_d776, pn_str("ret"), pn_str("float")); _d776; })); pn_dict_set(_d771, pn_str("bool"), ({ PVal _d777 = pn_dict_new(); pn_dict_set(_d777, pn_str("min"), pn_int(1LL)); pn_dict_set(_d777, pn_str("max"), pn_int(1LL)); pn_dict_set(_d777, pn_str("ret"), pn_str("bool")); _d777; })); pn_dict_set(_d771, pn_str("abs"), ({ PVal _d778 = pn_dict_new(); pn_dict_set(_d778, pn_str("min"), pn_int(1LL)); pn_dict_set(_d778, pn_str("max"), pn_int(1LL)); pn_dict_set(_d778, pn_str("ret"), pn_str("any")); _d778; })); pn_dict_set(_d771, pn_str("min"), ({ PVal _d779 = pn_dict_new(); pn_dict_set(_d779, pn_str("min"), pn_int(1LL)); pn_dict_set(_d779, pn_str("max"), pn_int(99LL)); pn_dict_set(_d779, pn_str("ret"), pn_str("any")); _d779; })); pn_dict_set(_d771, pn_str("max"), ({ PVal _d780 = pn_dict_new(); pn_dict_set(_d780, pn_str("min"), pn_int(1LL)); pn_dict_set(_d780, pn_str("max"), pn_int(99LL)); pn_dict_set(_d780, pn_str("ret"), pn_str("any")); _d780; })); pn_dict_set(_d771, pn_str("sum"), ({ PVal _d781 = pn_dict_new(); pn_dict_set(_d781, pn_str("min"), pn_int(1LL)); pn_dict_set(_d781, pn_str("max"), pn_int(1LL)); pn_dict_set(_d781, pn_str("ret"), pn_str("any")); _d781; })); pn_dict_set(_d771, pn_str("range"), ({ PVal _d782 = pn_dict_new(); pn_dict_set(_d782, pn_str("min"), pn_int(1LL)); pn_dict_set(_d782, pn_str("max"), pn_int(3LL)); pn_dict_set(_d782, pn_str("ret"), pn_str("array")); _d782; })); pn_dict_set(_d771, pn_str("type_of"), ({ PVal _d783 = pn_dict_new(); pn_dict_set(_d783, pn_str("min"), pn_int(1LL)); pn_dict_set(_d783, pn_str("max"), pn_int(1LL)); pn_dict_set(_d783, pn_str("ret"), pn_str("string")); _d783; })); pn_dict_set(_d771, pn_str("ord"), ({ PVal _d784 = pn_dict_new(); pn_dict_set(_d784, pn_str("min"), pn_int(1LL)); pn_dict_set(_d784, pn_str("max"), pn_int(1LL)); pn_dict_set(_d784, pn_str("ret"), pn_str("int")); _d784; })); pn_dict_set(_d771, pn_str("chr"), ({ PVal _d785 = pn_dict_new(); pn_dict_set(_d785, pn_str("min"), pn_int(1LL)); pn_dict_set(_d785, pn_str("max"), pn_int(1LL)); pn_dict_set(_d785, pn_str("ret"), pn_str("string")); _d785; })); pn_dict_set(_d771, pn_str("utf8_bytes"), ({ PVal _d786 = pn_dict_new(); pn_dict_set(_d786, pn_str("min"), pn_int(1LL)); pn_dict_set(_d786, pn_str("max"), pn_int(1LL)); pn_dict_set(_d786, pn_str("ret"), pn_str("array")); _d786; })); pn_dict_set(_d771, pn_str("utf8_string"), ({ PVal _d787 = pn_dict_new(); pn_dict_set(_d787, pn_str("min"), pn_int(1LL)); pn_dict_set(_d787, pn_str("max"), pn_int(1LL)); pn_dict_set(_d787, pn_str("ret"), pn_str("string")); _d787; })); pn_dict_set(_d771, pn_str("substring"), ({ PVal _d788 = pn_dict_new(); pn_dict_set(_d788, pn_str("min"), pn_int(3LL)); pn_dict_set(_d788, pn_str("max"), pn_int(3LL)); pn_dict_set(_d788, pn_str("ret"), pn_str("string")); _d788; })); pn_dict_set(_d771, pn_str("index_of"), ({ PVal _d789 = pn_dict_new(); pn_dict_set(_d789, pn_str("min"), pn_int(2LL)); pn_dict_set(_d789, pn_str("max"), pn_int(3LL)); pn_dict_set(_d789, pn_str("ret"), pn_str("int")); _d789; })); pn_dict_set(_d771, pn_str("starts_with"), ({ PVal _d790 = pn_dict_new(); pn_dict_set(_d790, pn_str("min"), pn_int(2LL)); pn_dict_set(_d790, pn_str("max"), pn_int(2LL)); pn_dict_set(_d790, pn_str("ret"), pn_str("bool")); _d790; })); pn_dict_set(_d771, pn_str("ends_with"), ({ PVal _d791 = pn_dict_new(); pn_dict_set(_d791, pn_str("min"), pn_int(2LL)); pn_dict_set(_d791, pn_str("max"), pn_int(2LL)); pn_dict_set(_d791, pn_str("ret"), pn_str("bool")); _d791; })); pn_dict_set(_d771, pn_str("trim"), ({ PVal _d792 = pn_dict_new(); pn_dict_set(_d792, pn_str("min"), pn_int(1LL)); pn_dict_set(_d792, pn_str("max"), pn_int(1LL)); pn_dict_set(_d792, pn_str("ret"), pn_str("string")); _d792; })); pn_dict_set(_d771, pn_str("lower"), ({ PVal _d793 = pn_dict_new(); pn_dict_set(_d793, pn_str("min"), pn_int(1LL)); pn_dict_set(_d793, pn_str("max"), pn_int(1LL)); pn_dict_set(_d793, pn_str("ret"), pn_str("string")); _d793; })); pn_dict_set(_d771, pn_str("upper"), ({ PVal _d794 = pn_dict_new(); pn_dict_set(_d794, pn_str("min"), pn_int(1LL)); pn_dict_set(_d794, pn_str("max"), pn_int(1LL)); pn_dict_set(_d794, pn_str("ret"), pn_str("string")); _d794; })); pn_dict_set(_d771, pn_str("replace"), ({ PVal _d795 = pn_dict_new(); pn_dict_set(_d795, pn_str("min"), pn_int(3LL)); pn_dict_set(_d795, pn_str("max"), pn_int(4LL)); pn_dict_set(_d795, pn_str("ret"), pn_str("string")); _d795; })); pn_dict_set(_d771, pn_str("split"), ({ PVal _d796 = pn_dict_new(); pn_dict_set(_d796, pn_str("min"), pn_int(1LL)); pn_dict_set(_d796, pn_str("max"), pn_int(2LL)); pn_dict_set(_d796, pn_str("ret"), pn_str("array")); _d796; })); pn_dict_set(_d771, pn_str("join"), ({ PVal _d797 = pn_dict_new(); pn_dict_set(_d797, pn_str("min"), pn_int(2LL)); pn_dict_set(_d797, pn_str("max"), pn_int(2LL)); pn_dict_set(_d797, pn_str("ret"), pn_str("string")); _d797; })); pn_dict_set(_d771, pn_str("read_file"), ({ PVal _d798 = pn_dict_new(); pn_dict_set(_d798, pn_str("min"), pn_int(1LL)); pn_dict_set(_d798, pn_str("max"), pn_int(1LL)); pn_dict_set(_d798, pn_str("ret"), pn_str("string")); _d798; })); pn_dict_set(_d771, pn_str("write_file"), ({ PVal _d799 = pn_dict_new(); pn_dict_set(_d799, pn_str("min"), pn_int(2LL)); pn_dict_set(_d799, pn_str("max"), pn_int(2LL)); pn_dict_set(_d799, pn_str("ret"), pn_str("null")); _d799; })); pn_dict_set(_d771, pn_str("append_file"), ({ PVal _d800 = pn_dict_new(); pn_dict_set(_d800, pn_str("min"), pn_int(2LL)); pn_dict_set(_d800, pn_str("max"), pn_int(2LL)); pn_dict_set(_d800, pn_str("ret"), pn_str("null")); _d800; })); pn_dict_set(_d771, pn_str("file_exists"), ({ PVal _d801 = pn_dict_new(); pn_dict_set(_d801, pn_str("min"), pn_int(1LL)); pn_dict_set(_d801, pn_str("max"), pn_int(1LL)); pn_dict_set(_d801, pn_str("ret"), pn_str("bool")); _d801; })); pn_dict_set(_d771, pn_str("read_bytes"), ({ PVal _d802 = pn_dict_new(); pn_dict_set(_d802, pn_str("min"), pn_int(1LL)); pn_dict_set(_d802, pn_str("max"), pn_int(1LL)); pn_dict_set(_d802, pn_str("ret"), pn_str("array")); _d802; })); pn_dict_set(_d771, pn_str("write_bytes"), ({ PVal _d803 = pn_dict_new(); pn_dict_set(_d803, pn_str("min"), pn_int(2LL)); pn_dict_set(_d803, pn_str("max"), pn_int(2LL)); pn_dict_set(_d803, pn_str("ret"), pn_str("int")); _d803; })); pn_dict_set(_d771, pn_str("list_dir"), ({ PVal _d804 = pn_dict_new(); pn_dict_set(_d804, pn_str("min"), pn_int(1LL)); pn_dict_set(_d804, pn_str("max"), pn_int(1LL)); pn_dict_set(_d804, pn_str("ret"), pn_str("array")); _d804; })); pn_dict_set(_d771, pn_str("make_dir"), ({ PVal _d805 = pn_dict_new(); pn_dict_set(_d805, pn_str("min"), pn_int(1LL)); pn_dict_set(_d805, pn_str("max"), pn_int(1LL)); pn_dict_set(_d805, pn_str("ret"), pn_str("null")); _d805; })); pn_dict_set(_d771, pn_str("getenv"), ({ PVal _d806 = pn_dict_new(); pn_dict_set(_d806, pn_str("min"), pn_int(1LL)); pn_dict_set(_d806, pn_str("max"), pn_int(1LL)); pn_dict_set(_d806, pn_str("ret"), pn_str("any")); _d806; })); pn_dict_set(_d771, pn_str("getenv_or"), ({ PVal _d807 = pn_dict_new(); pn_dict_set(_d807, pn_str("min"), pn_int(2LL)); pn_dict_set(_d807, pn_str("max"), pn_int(2LL)); pn_dict_set(_d807, pn_str("ret"), pn_str("string")); _d807; })); pn_dict_set(_d771, pn_str("bit_and"), ({ PVal _d808 = pn_dict_new(); pn_dict_set(_d808, pn_str("min"), pn_int(2LL)); pn_dict_set(_d808, pn_str("max"), pn_int(2LL)); pn_dict_set(_d808, pn_str("ret"), pn_str("int")); _d808; })); pn_dict_set(_d771, pn_str("bit_or"), ({ PVal _d809 = pn_dict_new(); pn_dict_set(_d809, pn_str("min"), pn_int(2LL)); pn_dict_set(_d809, pn_str("max"), pn_int(2LL)); pn_dict_set(_d809, pn_str("ret"), pn_str("int")); _d809; })); pn_dict_set(_d771, pn_str("bit_xor"), ({ PVal _d810 = pn_dict_new(); pn_dict_set(_d810, pn_str("min"), pn_int(2LL)); pn_dict_set(_d810, pn_str("max"), pn_int(2LL)); pn_dict_set(_d810, pn_str("ret"), pn_str("int")); _d810; })); pn_dict_set(_d771, pn_str("bit_not"), ({ PVal _d811 = pn_dict_new(); pn_dict_set(_d811, pn_str("min"), pn_int(1LL)); pn_dict_set(_d811, pn_str("max"), pn_int(1LL)); pn_dict_set(_d811, pn_str("ret"), pn_str("int")); _d811; })); pn_dict_set(_d771, pn_str("bit_shl"), ({ PVal _d812 = pn_dict_new(); pn_dict_set(_d812, pn_str("min"), pn_int(2LL)); pn_dict_set(_d812, pn_str("max"), pn_int(2LL)); pn_dict_set(_d812, pn_str("ret"), pn_str("int")); _d812; })); pn_dict_set(_d771, pn_str("bit_shr"), ({ PVal _d813 = pn_dict_new(); pn_dict_set(_d813, pn_str("min"), pn_int(2LL)); pn_dict_set(_d813, pn_str("max"), pn_int(2LL)); pn_dict_set(_d813, pn_str("ret"), pn_str("int")); _d813; })); pn_dict_set(_d771, pn_str("sqrt"), ({ PVal _d814 = pn_dict_new(); pn_dict_set(_d814, pn_str("min"), pn_int(1LL)); pn_dict_set(_d814, pn_str("max"), pn_int(1LL)); pn_dict_set(_d814, pn_str("ret"), pn_str("float")); _d814; })); pn_dict_set(_d771, pn_str("sin"), ({ PVal _d815 = pn_dict_new(); pn_dict_set(_d815, pn_str("min"), pn_int(1LL)); pn_dict_set(_d815, pn_str("max"), pn_int(1LL)); pn_dict_set(_d815, pn_str("ret"), pn_str("float")); _d815; })); pn_dict_set(_d771, pn_str("cos"), ({ PVal _d816 = pn_dict_new(); pn_dict_set(_d816, pn_str("min"), pn_int(1LL)); pn_dict_set(_d816, pn_str("max"), pn_int(1LL)); pn_dict_set(_d816, pn_str("ret"), pn_str("float")); _d816; })); pn_dict_set(_d771, pn_str("floor"), ({ PVal _d817 = pn_dict_new(); pn_dict_set(_d817, pn_str("min"), pn_int(1LL)); pn_dict_set(_d817, pn_str("max"), pn_int(1LL)); pn_dict_set(_d817, pn_str("ret"), pn_str("int")); _d817; })); pn_dict_set(_d771, pn_str("ceil"), ({ PVal _d818 = pn_dict_new(); pn_dict_set(_d818, pn_str("min"), pn_int(1LL)); pn_dict_set(_d818, pn_str("max"), pn_int(1LL)); pn_dict_set(_d818, pn_str("ret"), pn_str("int")); _d818; })); pn_dict_set(_d771, pn_str("exp"), ({ PVal _d819 = pn_dict_new(); pn_dict_set(_d819, pn_str("min"), pn_int(1LL)); pn_dict_set(_d819, pn_str("max"), pn_int(1LL)); pn_dict_set(_d819, pn_str("ret"), pn_str("float")); _d819; })); pn_dict_set(_d771, pn_str("log"), ({ PVal _d820 = pn_dict_new(); pn_dict_set(_d820, pn_str("min"), pn_int(1LL)); pn_dict_set(_d820, pn_str("max"), pn_int(1LL)); pn_dict_set(_d820, pn_str("ret"), pn_str("float")); _d820; })); pn_dict_set(_d771, pn_str("tan"), ({ PVal _d821 = pn_dict_new(); pn_dict_set(_d821, pn_str("min"), pn_int(1LL)); pn_dict_set(_d821, pn_str("max"), pn_int(1LL)); pn_dict_set(_d821, pn_str("ret"), pn_str("float")); _d821; })); pn_dict_set(_d771, pn_str("asin"), ({ PVal _d822 = pn_dict_new(); pn_dict_set(_d822, pn_str("min"), pn_int(1LL)); pn_dict_set(_d822, pn_str("max"), pn_int(1LL)); pn_dict_set(_d822, pn_str("ret"), pn_str("float")); _d822; })); pn_dict_set(_d771, pn_str("acos"), ({ PVal _d823 = pn_dict_new(); pn_dict_set(_d823, pn_str("min"), pn_int(1LL)); pn_dict_set(_d823, pn_str("max"), pn_int(1LL)); pn_dict_set(_d823, pn_str("ret"), pn_str("float")); _d823; })); pn_dict_set(_d771, pn_str("atan"), ({ PVal _d824 = pn_dict_new(); pn_dict_set(_d824, pn_str("min"), pn_int(1LL)); pn_dict_set(_d824, pn_str("max"), pn_int(1LL)); pn_dict_set(_d824, pn_str("ret"), pn_str("float")); _d824; })); pn_dict_set(_d771, pn_str("atan2"), ({ PVal _d825 = pn_dict_new(); pn_dict_set(_d825, pn_str("min"), pn_int(2LL)); pn_dict_set(_d825, pn_str("max"), pn_int(2LL)); pn_dict_set(_d825, pn_str("ret"), pn_str("float")); _d825; })); pn_dict_set(_d771, pn_str("pow"), ({ PVal _d826 = pn_dict_new(); pn_dict_set(_d826, pn_str("min"), pn_int(2LL)); pn_dict_set(_d826, pn_str("max"), pn_int(2LL)); pn_dict_set(_d826, pn_str("ret"), pn_str("float")); _d826; })); pn_dict_set(_d771, pn_str("round"), ({ PVal _d827 = pn_dict_new(); pn_dict_set(_d827, pn_str("min"), pn_int(1LL)); pn_dict_set(_d827, pn_str("max"), pn_int(1LL)); pn_dict_set(_d827, pn_str("ret"), pn_str("int")); _d827; })); pn_dict_set(_d771, pn_str("tcp_listen"), ({ PVal _d828 = pn_dict_new(); pn_dict_set(_d828, pn_str("min"), pn_int(2LL)); pn_dict_set(_d828, pn_str("max"), pn_int(2LL)); pn_dict_set(_d828, pn_str("ret"), pn_str("int")); _d828; })); pn_dict_set(_d771, pn_str("tcp_accept"), ({ PVal _d829 = pn_dict_new(); pn_dict_set(_d829, pn_str("min"), pn_int(1LL)); pn_dict_set(_d829, pn_str("max"), pn_int(1LL)); pn_dict_set(_d829, pn_str("ret"), pn_str("int")); _d829; })); pn_dict_set(_d771, pn_str("tcp_connect"), ({ PVal _d830 = pn_dict_new(); pn_dict_set(_d830, pn_str("min"), pn_int(2LL)); pn_dict_set(_d830, pn_str("max"), pn_int(2LL)); pn_dict_set(_d830, pn_str("ret"), pn_str("int")); _d830; })); pn_dict_set(_d771, pn_str("tcp_write"), ({ PVal _d831 = pn_dict_new(); pn_dict_set(_d831, pn_str("min"), pn_int(2LL)); pn_dict_set(_d831, pn_str("max"), pn_int(2LL)); pn_dict_set(_d831, pn_str("ret"), pn_str("int")); _d831; })); pn_dict_set(_d771, pn_str("tcp_read"), ({ PVal _d832 = pn_dict_new(); pn_dict_set(_d832, pn_str("min"), pn_int(2LL)); pn_dict_set(_d832, pn_str("max"), pn_int(2LL)); pn_dict_set(_d832, pn_str("ret"), pn_str("string")); _d832; })); pn_dict_set(_d771, pn_str("tcp_close"), ({ PVal _d833 = pn_dict_new(); pn_dict_set(_d833, pn_str("min"), pn_int(1LL)); pn_dict_set(_d833, pn_str("max"), pn_int(1LL)); pn_dict_set(_d833, pn_str("ret"), pn_str("null")); _d833; })); pn_dict_set(_d771, pn_str("tcp_set_timeout"), ({ PVal _d834 = pn_dict_new(); pn_dict_set(_d834, pn_str("min"), pn_int(2LL)); pn_dict_set(_d834, pn_str("max"), pn_int(2LL)); pn_dict_set(_d834, pn_str("ret"), pn_str("null")); _d834; })); pn_dict_set(_d771, pn_str("tcp_ready"), ({ PVal _d835 = pn_dict_new(); pn_dict_set(_d835, pn_str("min"), pn_int(2LL)); pn_dict_set(_d835, pn_str("max"), pn_int(2LL)); pn_dict_set(_d835, pn_str("ret"), pn_str("bool")); _d835; })); pn_dict_set(_d771, pn_str("tcp_bound_port"), ({ PVal _d836 = pn_dict_new(); pn_dict_set(_d836, pn_str("min"), pn_int(1LL)); pn_dict_set(_d836, pn_str("max"), pn_int(1LL)); pn_dict_set(_d836, pn_str("ret"), pn_str("int")); _d836; })); pn_dict_set(_d771, pn_str("fs_rename"), ({ PVal _d837 = pn_dict_new(); pn_dict_set(_d837, pn_str("min"), pn_int(2LL)); pn_dict_set(_d837, pn_str("max"), pn_int(2LL)); pn_dict_set(_d837, pn_str("ret"), pn_str("bool")); _d837; })); pn_dict_set(_d771, pn_str("fs_is_dir"), ({ PVal _d838 = pn_dict_new(); pn_dict_set(_d838, pn_str("min"), pn_int(1LL)); pn_dict_set(_d838, pn_str("max"), pn_int(1LL)); pn_dict_set(_d838, pn_str("ret"), pn_str("bool")); _d838; })); pn_dict_set(_d771, pn_str("fs_copy"), ({ PVal _d839 = pn_dict_new(); pn_dict_set(_d839, pn_str("min"), pn_int(2LL)); pn_dict_set(_d839, pn_str("max"), pn_int(2LL)); pn_dict_set(_d839, pn_str("ret"), pn_str("bool")); _d839; })); pn_dict_set(_d771, pn_str("tcp_poll_many"), ({ PVal _d840 = pn_dict_new(); pn_dict_set(_d840, pn_str("min"), pn_int(2LL)); pn_dict_set(_d840, pn_str("max"), pn_int(2LL)); pn_dict_set(_d840, pn_str("ret"), pn_str("array")); _d840; })); pn_dict_set(_d771, pn_str("env_set"), ({ PVal _d841 = pn_dict_new(); pn_dict_set(_d841, pn_str("min"), pn_int(2LL)); pn_dict_set(_d841, pn_str("max"), pn_int(2LL)); pn_dict_set(_d841, pn_str("ret"), pn_str("bool")); _d841; })); pn_dict_set(_d771, pn_str("env_unset"), ({ PVal _d842 = pn_dict_new(); pn_dict_set(_d842, pn_str("min"), pn_int(1LL)); pn_dict_set(_d842, pn_str("max"), pn_int(1LL)); pn_dict_set(_d842, pn_str("ret"), pn_str("bool")); _d842; })); pn_dict_set(_d771, pn_str("cwd"), ({ PVal _d843 = pn_dict_new(); pn_dict_set(_d843, pn_str("min"), pn_int(0LL)); pn_dict_set(_d843, pn_str("max"), pn_int(0LL)); pn_dict_set(_d843, pn_str("ret"), pn_str("string")); _d843; })); pn_dict_set(_d771, pn_str("chdir"), ({ PVal _d844 = pn_dict_new(); pn_dict_set(_d844, pn_str("min"), pn_int(1LL)); pn_dict_set(_d844, pn_str("max"), pn_int(1LL)); pn_dict_set(_d844, pn_str("ret"), pn_str("bool")); _d844; })); pn_dict_set(_d771, pn_str("getpid"), ({ PVal _d845 = pn_dict_new(); pn_dict_set(_d845, pn_str("min"), pn_int(0LL)); pn_dict_set(_d845, pn_str("max"), pn_int(0LL)); pn_dict_set(_d845, pn_str("ret"), pn_str("int")); _d845; })); pn_dict_set(_d771, pn_str("mono_ns"), ({ PVal _d846 = pn_dict_new(); pn_dict_set(_d846, pn_str("min"), pn_int(0LL)); pn_dict_set(_d846, pn_str("max"), pn_int(0LL)); pn_dict_set(_d846, pn_str("ret"), pn_str("int")); _d846; })); pn_dict_set(_d771, pn_str("random_bytes"), ({ PVal _d847 = pn_dict_new(); pn_dict_set(_d847, pn_str("min"), pn_int(1LL)); pn_dict_set(_d847, pn_str("max"), pn_int(1LL)); pn_dict_set(_d847, pn_str("ret"), pn_str("array")); _d847; })); pn_dict_set(_d771, pn_str("random_int"), ({ PVal _d848 = pn_dict_new(); pn_dict_set(_d848, pn_str("min"), pn_int(2LL)); pn_dict_set(_d848, pn_str("max"), pn_int(2LL)); pn_dict_set(_d848, pn_str("ret"), pn_str("int")); _d848; })); pn_dict_set(_d771, pn_str("sleep_ms"), ({ PVal _d849 = pn_dict_new(); pn_dict_set(_d849, pn_str("min"), pn_int(1LL)); pn_dict_set(_d849, pn_str("max"), pn_int(1LL)); pn_dict_set(_d849, pn_str("ret"), pn_str("null")); _d849; })); pn_dict_set(_d771, pn_str("fs_remove"), ({ PVal _d850 = pn_dict_new(); pn_dict_set(_d850, pn_str("min"), pn_int(1LL)); pn_dict_set(_d850, pn_str("max"), pn_int(1LL)); pn_dict_set(_d850, pn_str("ret"), pn_str("bool")); _d850; })); pn_dict_set(_d771, pn_str("fs_size"), ({ PVal _d851 = pn_dict_new(); pn_dict_set(_d851, pn_str("min"), pn_int(1LL)); pn_dict_set(_d851, pn_str("max"), pn_int(1LL)); pn_dict_set(_d851, pn_str("ret"), pn_str("int")); _d851; })); pn_dict_set(_d771, pn_str("stdin_line"), ({ PVal _d852 = pn_dict_new(); pn_dict_set(_d852, pn_str("min"), pn_int(0LL)); pn_dict_set(_d852, pn_str("max"), pn_int(0LL)); pn_dict_set(_d852, pn_str("ret"), pn_str("any")); _d852; })); pn_dict_set(_d771, pn_str("stdin_bytes"), ({ PVal _d853 = pn_dict_new(); pn_dict_set(_d853, pn_str("min"), pn_int(1LL)); pn_dict_set(_d853, pn_str("max"), pn_int(1LL)); pn_dict_set(_d853, pn_str("ret"), pn_str("string")); _d853; })); pn_dict_set(_d771, pn_str("stdout_raw"), ({ PVal _d854 = pn_dict_new(); pn_dict_set(_d854, pn_str("min"), pn_int(1LL)); pn_dict_set(_d854, pn_str("max"), pn_int(1LL)); pn_dict_set(_d854, pn_str("ret"), pn_str("null")); _d854; })); pn_dict_set(_d771, pn_str("process_run"), ({ PVal _d855 = pn_dict_new(); pn_dict_set(_d855, pn_str("min"), pn_int(1LL)); pn_dict_set(_d855, pn_str("max"), pn_int(1LL)); pn_dict_set(_d855, pn_str("ret"), pn_str("dict")); _d855; })); pn_dict_set(_d771, pn_str("args"), ({ PVal _d856 = pn_dict_new(); pn_dict_set(_d856, pn_str("min"), pn_int(0LL)); pn_dict_set(_d856, pn_str("max"), pn_int(0LL)); pn_dict_set(_d856, pn_str("ret"), pn_str("array")); _d856; })); pn_dict_set(_d771, pn_str("now"), ({ PVal _d857 = pn_dict_new(); pn_dict_set(_d857, pn_str("min"), pn_int(0LL)); pn_dict_set(_d857, pn_str("max"), pn_int(0LL)); pn_dict_set(_d857, pn_str("ret"), pn_str("float")); _d857; })); pn_dict_set(_d771, pn_str("webgl_init"), ({ PVal _d858 = pn_dict_new(); pn_dict_set(_d858, pn_str("min"), pn_int(3LL)); pn_dict_set(_d858, pn_str("max"), pn_int(3LL)); pn_dict_set(_d858, pn_str("ret"), pn_str("bool")); _d858; })); pn_dict_set(_d771, pn_str("webgl_viewport"), ({ PVal _d859 = pn_dict_new(); pn_dict_set(_d859, pn_str("min"), pn_int(2LL)); pn_dict_set(_d859, pn_str("max"), pn_int(2LL)); pn_dict_set(_d859, pn_str("ret"), pn_str("null")); _d859; })); pn_dict_set(_d771, pn_str("webgl_canvas_width"), ({ PVal _d860 = pn_dict_new(); pn_dict_set(_d860, pn_str("min"), pn_int(0LL)); pn_dict_set(_d860, pn_str("max"), pn_int(0LL)); pn_dict_set(_d860, pn_str("ret"), pn_str("int")); _d860; })); pn_dict_set(_d771, pn_str("webgl_canvas_height"), ({ PVal _d861 = pn_dict_new(); pn_dict_set(_d861, pn_str("min"), pn_int(0LL)); pn_dict_set(_d861, pn_str("max"), pn_int(0LL)); pn_dict_set(_d861, pn_str("ret"), pn_str("int")); _d861; })); pn_dict_set(_d771, pn_str("webgl_clear_color"), ({ PVal _d862 = pn_dict_new(); pn_dict_set(_d862, pn_str("min"), pn_int(4LL)); pn_dict_set(_d862, pn_str("max"), pn_int(4LL)); pn_dict_set(_d862, pn_str("ret"), pn_str("null")); _d862; })); pn_dict_set(_d771, pn_str("webgl_clear_depth"), ({ PVal _d863 = pn_dict_new(); pn_dict_set(_d863, pn_str("min"), pn_int(1LL)); pn_dict_set(_d863, pn_str("max"), pn_int(1LL)); pn_dict_set(_d863, pn_str("ret"), pn_str("null")); _d863; })); pn_dict_set(_d771, pn_str("webgl_clear"), ({ PVal _d864 = pn_dict_new(); pn_dict_set(_d864, pn_str("min"), pn_int(1LL)); pn_dict_set(_d864, pn_str("max"), pn_int(1LL)); pn_dict_set(_d864, pn_str("ret"), pn_str("null")); _d864; })); pn_dict_set(_d771, pn_str("webgl_enable"), ({ PVal _d865 = pn_dict_new(); pn_dict_set(_d865, pn_str("min"), pn_int(1LL)); pn_dict_set(_d865, pn_str("max"), pn_int(1LL)); pn_dict_set(_d865, pn_str("ret"), pn_str("null")); _d865; })); pn_dict_set(_d771, pn_str("webgl_disable"), ({ PVal _d866 = pn_dict_new(); pn_dict_set(_d866, pn_str("min"), pn_int(1LL)); pn_dict_set(_d866, pn_str("max"), pn_int(1LL)); pn_dict_set(_d866, pn_str("ret"), pn_str("null")); _d866; })); pn_dict_set(_d771, pn_str("webgl_blend_func"), ({ PVal _d867 = pn_dict_new(); pn_dict_set(_d867, pn_str("min"), pn_int(2LL)); pn_dict_set(_d867, pn_str("max"), pn_int(2LL)); pn_dict_set(_d867, pn_str("ret"), pn_str("null")); _d867; })); pn_dict_set(_d771, pn_str("webgl_blend_func_separate"), ({ PVal _d868 = pn_dict_new(); pn_dict_set(_d868, pn_str("min"), pn_int(4LL)); pn_dict_set(_d868, pn_str("max"), pn_int(4LL)); pn_dict_set(_d868, pn_str("ret"), pn_str("null")); _d868; })); pn_dict_set(_d771, pn_str("webgl_depth_mask"), ({ PVal _d869 = pn_dict_new(); pn_dict_set(_d869, pn_str("min"), pn_int(1LL)); pn_dict_set(_d869, pn_str("max"), pn_int(1LL)); pn_dict_set(_d869, pn_str("ret"), pn_str("null")); _d869; })); pn_dict_set(_d771, pn_str("webgl_color_mask"), ({ PVal _d870 = pn_dict_new(); pn_dict_set(_d870, pn_str("min"), pn_int(4LL)); pn_dict_set(_d870, pn_str("max"), pn_int(4LL)); pn_dict_set(_d870, pn_str("ret"), pn_str("null")); _d870; })); pn_dict_set(_d771, pn_str("webgl_depth_func"), ({ PVal _d871 = pn_dict_new(); pn_dict_set(_d871, pn_str("min"), pn_int(1LL)); pn_dict_set(_d871, pn_str("max"), pn_int(1LL)); pn_dict_set(_d871, pn_str("ret"), pn_str("null")); _d871; })); pn_dict_set(_d771, pn_str("webgl_cull_face"), ({ PVal _d872 = pn_dict_new(); pn_dict_set(_d872, pn_str("min"), pn_int(1LL)); pn_dict_set(_d872, pn_str("max"), pn_int(1LL)); pn_dict_set(_d872, pn_str("ret"), pn_str("null")); _d872; })); pn_dict_set(_d771, pn_str("webgl_front_face"), ({ PVal _d873 = pn_dict_new(); pn_dict_set(_d873, pn_str("min"), pn_int(1LL)); pn_dict_set(_d873, pn_str("max"), pn_int(1LL)); pn_dict_set(_d873, pn_str("ret"), pn_str("null")); _d873; })); pn_dict_set(_d771, pn_str("webgl_line_width"), ({ PVal _d874 = pn_dict_new(); pn_dict_set(_d874, pn_str("min"), pn_int(1LL)); pn_dict_set(_d874, pn_str("max"), pn_int(1LL)); pn_dict_set(_d874, pn_str("ret"), pn_str("null")); _d874; })); pn_dict_set(_d771, pn_str("webgl_gl_error"), ({ PVal _d875 = pn_dict_new(); pn_dict_set(_d875, pn_str("min"), pn_int(0LL)); pn_dict_set(_d875, pn_str("max"), pn_int(0LL)); pn_dict_set(_d875, pn_str("ret"), pn_str("int")); _d875; })); pn_dict_set(_d771, pn_str("webgl_viewport_auto"), ({ PVal _d876 = pn_dict_new(); pn_dict_set(_d876, pn_str("min"), pn_int(0LL)); pn_dict_set(_d876, pn_str("max"), pn_int(0LL)); pn_dict_set(_d876, pn_str("ret"), pn_str("null")); _d876; })); pn_dict_set(_d771, pn_str("webgl_shader"), ({ PVal _d877 = pn_dict_new(); pn_dict_set(_d877, pn_str("min"), pn_int(2LL)); pn_dict_set(_d877, pn_str("max"), pn_int(2LL)); pn_dict_set(_d877, pn_str("ret"), pn_str("int")); _d877; })); pn_dict_set(_d771, pn_str("webgl_program"), ({ PVal _d878 = pn_dict_new(); pn_dict_set(_d878, pn_str("min"), pn_int(2LL)); pn_dict_set(_d878, pn_str("max"), pn_int(2LL)); pn_dict_set(_d878, pn_str("ret"), pn_str("int")); _d878; })); pn_dict_set(_d771, pn_str("webgl_use_program"), ({ PVal _d879 = pn_dict_new(); pn_dict_set(_d879, pn_str("min"), pn_int(1LL)); pn_dict_set(_d879, pn_str("max"), pn_int(1LL)); pn_dict_set(_d879, pn_str("ret"), pn_str("null")); _d879; })); pn_dict_set(_d771, pn_str("webgl_uniform"), ({ PVal _d880 = pn_dict_new(); pn_dict_set(_d880, pn_str("min"), pn_int(2LL)); pn_dict_set(_d880, pn_str("max"), pn_int(2LL)); pn_dict_set(_d880, pn_str("ret"), pn_str("int")); _d880; })); pn_dict_set(_d771, pn_str("webgl_attrib"), ({ PVal _d881 = pn_dict_new(); pn_dict_set(_d881, pn_str("min"), pn_int(2LL)); pn_dict_set(_d881, pn_str("max"), pn_int(2LL)); pn_dict_set(_d881, pn_str("ret"), pn_str("int")); _d881; })); pn_dict_set(_d771, pn_str("webgl_uniform1i"), ({ PVal _d882 = pn_dict_new(); pn_dict_set(_d882, pn_str("min"), pn_int(2LL)); pn_dict_set(_d882, pn_str("max"), pn_int(2LL)); pn_dict_set(_d882, pn_str("ret"), pn_str("null")); _d882; })); pn_dict_set(_d771, pn_str("webgl_uniform1f"), ({ PVal _d883 = pn_dict_new(); pn_dict_set(_d883, pn_str("min"), pn_int(2LL)); pn_dict_set(_d883, pn_str("max"), pn_int(2LL)); pn_dict_set(_d883, pn_str("ret"), pn_str("null")); _d883; })); pn_dict_set(_d771, pn_str("webgl_uniform2f"), ({ PVal _d884 = pn_dict_new(); pn_dict_set(_d884, pn_str("min"), pn_int(3LL)); pn_dict_set(_d884, pn_str("max"), pn_int(3LL)); pn_dict_set(_d884, pn_str("ret"), pn_str("null")); _d884; })); pn_dict_set(_d771, pn_str("webgl_uniform3f"), ({ PVal _d885 = pn_dict_new(); pn_dict_set(_d885, pn_str("min"), pn_int(4LL)); pn_dict_set(_d885, pn_str("max"), pn_int(4LL)); pn_dict_set(_d885, pn_str("ret"), pn_str("null")); _d885; })); pn_dict_set(_d771, pn_str("webgl_uniform4f"), ({ PVal _d886 = pn_dict_new(); pn_dict_set(_d886, pn_str("min"), pn_int(5LL)); pn_dict_set(_d886, pn_str("max"), pn_int(5LL)); pn_dict_set(_d886, pn_str("ret"), pn_str("null")); _d886; })); pn_dict_set(_d771, pn_str("webgl_uniform_matrix4"), ({ PVal _d887 = pn_dict_new(); pn_dict_set(_d887, pn_str("min"), pn_int(2LL)); pn_dict_set(_d887, pn_str("max"), pn_int(2LL)); pn_dict_set(_d887, pn_str("ret"), pn_str("null")); _d887; })); pn_dict_set(_d771, pn_str("webgl_buffer"), ({ PVal _d888 = pn_dict_new(); pn_dict_set(_d888, pn_str("min"), pn_int(1LL)); pn_dict_set(_d888, pn_str("max"), pn_int(1LL)); pn_dict_set(_d888, pn_str("ret"), pn_str("int")); _d888; })); pn_dict_set(_d771, pn_str("webgl_buffer_dynamic"), ({ PVal _d889 = pn_dict_new(); pn_dict_set(_d889, pn_str("min"), pn_int(1LL)); pn_dict_set(_d889, pn_str("max"), pn_int(1LL)); pn_dict_set(_d889, pn_str("ret"), pn_str("int")); _d889; })); pn_dict_set(_d771, pn_str("webgl_buffer_update"), ({ PVal _d890 = pn_dict_new(); pn_dict_set(_d890, pn_str("min"), pn_int(2LL)); pn_dict_set(_d890, pn_str("max"), pn_int(2LL)); pn_dict_set(_d890, pn_str("ret"), pn_str("null")); _d890; })); pn_dict_set(_d771, pn_str("webgl_index_buffer"), ({ PVal _d891 = pn_dict_new(); pn_dict_set(_d891, pn_str("min"), pn_int(1LL)); pn_dict_set(_d891, pn_str("max"), pn_int(1LL)); pn_dict_set(_d891, pn_str("ret"), pn_str("int")); _d891; })); pn_dict_set(_d771, pn_str("webgl_bind_attrib"), ({ PVal _d892 = pn_dict_new(); pn_dict_set(_d892, pn_str("min"), pn_int(3LL)); pn_dict_set(_d892, pn_str("max"), pn_int(3LL)); pn_dict_set(_d892, pn_str("ret"), pn_str("null")); _d892; })); pn_dict_set(_d771, pn_str("webgl_disable_attrib"), ({ PVal _d893 = pn_dict_new(); pn_dict_set(_d893, pn_str("min"), pn_int(1LL)); pn_dict_set(_d893, pn_str("max"), pn_int(1LL)); pn_dict_set(_d893, pn_str("ret"), pn_str("null")); _d893; })); pn_dict_set(_d771, pn_str("webgl_delete_buffer"), ({ PVal _d894 = pn_dict_new(); pn_dict_set(_d894, pn_str("min"), pn_int(1LL)); pn_dict_set(_d894, pn_str("max"), pn_int(1LL)); pn_dict_set(_d894, pn_str("ret"), pn_str("null")); _d894; })); pn_dict_set(_d771, pn_str("webgl_texture_rgba"), ({ PVal _d895 = pn_dict_new(); pn_dict_set(_d895, pn_str("min"), pn_int(3LL)); pn_dict_set(_d895, pn_str("max"), pn_int(3LL)); pn_dict_set(_d895, pn_str("ret"), pn_str("int")); _d895; })); pn_dict_set(_d771, pn_str("webgl_texture_empty"), ({ PVal _d896 = pn_dict_new(); pn_dict_set(_d896, pn_str("min"), pn_int(2LL)); pn_dict_set(_d896, pn_str("max"), pn_int(2LL)); pn_dict_set(_d896, pn_str("ret"), pn_str("int")); _d896; })); pn_dict_set(_d771, pn_str("webgl_texture_params"), ({ PVal _d897 = pn_dict_new(); pn_dict_set(_d897, pn_str("min"), pn_int(5LL)); pn_dict_set(_d897, pn_str("max"), pn_int(5LL)); pn_dict_set(_d897, pn_str("ret"), pn_str("null")); _d897; })); pn_dict_set(_d771, pn_str("webgl_bind_texture"), ({ PVal _d898 = pn_dict_new(); pn_dict_set(_d898, pn_str("min"), pn_int(2LL)); pn_dict_set(_d898, pn_str("max"), pn_int(2LL)); pn_dict_set(_d898, pn_str("ret"), pn_str("null")); _d898; })); pn_dict_set(_d771, pn_str("webgl_delete_texture"), ({ PVal _d899 = pn_dict_new(); pn_dict_set(_d899, pn_str("min"), pn_int(1LL)); pn_dict_set(_d899, pn_str("max"), pn_int(1LL)); pn_dict_set(_d899, pn_str("ret"), pn_str("null")); _d899; })); pn_dict_set(_d771, pn_str("webgl_framebuffer"), ({ PVal _d900 = pn_dict_new(); pn_dict_set(_d900, pn_str("min"), pn_int(1LL)); pn_dict_set(_d900, pn_str("max"), pn_int(1LL)); pn_dict_set(_d900, pn_str("ret"), pn_str("int")); _d900; })); pn_dict_set(_d771, pn_str("webgl_bind_framebuffer"), ({ PVal _d901 = pn_dict_new(); pn_dict_set(_d901, pn_str("min"), pn_int(1LL)); pn_dict_set(_d901, pn_str("max"), pn_int(1LL)); pn_dict_set(_d901, pn_str("ret"), pn_str("null")); _d901; })); pn_dict_set(_d771, pn_str("webgl_read_pixel"), ({ PVal _d902 = pn_dict_new(); pn_dict_set(_d902, pn_str("min"), pn_int(2LL)); pn_dict_set(_d902, pn_str("max"), pn_int(2LL)); pn_dict_set(_d902, pn_str("ret"), pn_str("array")); _d902; })); pn_dict_set(_d771, pn_str("webgl_scissor"), ({ PVal _d903 = pn_dict_new(); pn_dict_set(_d903, pn_str("min"), pn_int(4LL)); pn_dict_set(_d903, pn_str("max"), pn_int(4LL)); pn_dict_set(_d903, pn_str("ret"), pn_str("null")); _d903; })); pn_dict_set(_d771, pn_str("webgl_bind_index_buffer"), ({ PVal _d904 = pn_dict_new(); pn_dict_set(_d904, pn_str("min"), pn_int(1LL)); pn_dict_set(_d904, pn_str("max"), pn_int(1LL)); pn_dict_set(_d904, pn_str("ret"), pn_str("null")); _d904; })); pn_dict_set(_d771, pn_str("webgl_draw_arrays"), ({ PVal _d905 = pn_dict_new(); pn_dict_set(_d905, pn_str("min"), pn_int(3LL)); pn_dict_set(_d905, pn_str("max"), pn_int(3LL)); pn_dict_set(_d905, pn_str("ret"), pn_str("null")); _d905; })); pn_dict_set(_d771, pn_str("webgl_draw_elements"), ({ PVal _d906 = pn_dict_new(); pn_dict_set(_d906, pn_str("min"), pn_int(2LL)); pn_dict_set(_d906, pn_str("max"), pn_int(2LL)); pn_dict_set(_d906, pn_str("ret"), pn_str("null")); _d906; })); pn_dict_set(_d771, pn_str("webgl_animate"), ({ PVal _d907 = pn_dict_new(); pn_dict_set(_d907, pn_str("min"), pn_int(1LL)); pn_dict_set(_d907, pn_str("max"), pn_int(1LL)); pn_dict_set(_d907, pn_str("ret"), pn_str("null")); _d907; })); pn_dict_set(_d771, pn_str("webgl_key_down"), ({ PVal _d908 = pn_dict_new(); pn_dict_set(_d908, pn_str("min"), pn_int(1LL)); pn_dict_set(_d908, pn_str("max"), pn_int(1LL)); pn_dict_set(_d908, pn_str("ret"), pn_str("bool")); _d908; })); pn_dict_set(_d771, pn_str("webgl_mouse_down"), ({ PVal _d909 = pn_dict_new(); pn_dict_set(_d909, pn_str("min"), pn_int(0LL)); pn_dict_set(_d909, pn_str("max"), pn_int(0LL)); pn_dict_set(_d909, pn_str("ret"), pn_str("bool")); _d909; })); pn_dict_set(_d771, pn_str("webgl_mouse_x"), ({ PVal _d910 = pn_dict_new(); pn_dict_set(_d910, pn_str("min"), pn_int(0LL)); pn_dict_set(_d910, pn_str("max"), pn_int(0LL)); pn_dict_set(_d910, pn_str("ret"), pn_str("float")); _d910; })); pn_dict_set(_d771, pn_str("webgl_mouse_y"), ({ PVal _d911 = pn_dict_new(); pn_dict_set(_d911, pn_str("min"), pn_int(0LL)); pn_dict_set(_d911, pn_str("max"), pn_int(0LL)); pn_dict_set(_d911, pn_str("ret"), pn_str("float")); _d911; })); pn_dict_set(_d771, pn_str("webgl_mouse_dx"), ({ PVal _d912 = pn_dict_new(); pn_dict_set(_d912, pn_str("min"), pn_int(0LL)); pn_dict_set(_d912, pn_str("max"), pn_int(0LL)); pn_dict_set(_d912, pn_str("ret"), pn_str("float")); _d912; })); pn_dict_set(_d771, pn_str("webgl_mouse_dy"), ({ PVal _d913 = pn_dict_new(); pn_dict_set(_d913, pn_str("min"), pn_int(0LL)); pn_dict_set(_d913, pn_str("max"), pn_int(0LL)); pn_dict_set(_d913, pn_str("ret"), pn_str("float")); _d913; })); pn_dict_set(_d771, pn_str("webgl_wheel"), ({ PVal _d914 = pn_dict_new(); pn_dict_set(_d914, pn_str("min"), pn_int(0LL)); pn_dict_set(_d914, pn_str("max"), pn_int(0LL)); pn_dict_set(_d914, pn_str("ret"), pn_str("float")); _d914; })); pn_dict_set(_d771, pn_str("webgl_elapsed"), ({ PVal _d915 = pn_dict_new(); pn_dict_set(_d915, pn_str("min"), pn_int(0LL)); pn_dict_set(_d915, pn_str("max"), pn_int(0LL)); pn_dict_set(_d915, pn_str("ret"), pn_str("float")); _d915; })); pn_dict_set(_d771, pn_str("webgl_fps"), ({ PVal _d916 = pn_dict_new(); pn_dict_set(_d916, pn_str("min"), pn_int(0LL)); pn_dict_set(_d916, pn_str("max"), pn_int(0LL)); pn_dict_set(_d916, pn_str("ret"), pn_str("float")); _d916; })); pn_dict_set(_d771, pn_str("webgl_fullscreen"), ({ PVal _d917 = pn_dict_new(); pn_dict_set(_d917, pn_str("min"), pn_int(0LL)); pn_dict_set(_d917, pn_str("max"), pn_int(0LL)); pn_dict_set(_d917, pn_str("ret"), pn_str("null")); _d917; })); pn_dict_set(_d771, pn_str("webgl_set_title"), ({ PVal _d918 = pn_dict_new(); pn_dict_set(_d918, pn_str("min"), pn_int(1LL)); pn_dict_set(_d918, pn_str("max"), pn_int(1LL)); pn_dict_set(_d918, pn_str("ret"), pn_str("null")); _d918; })); pn_dict_set(_d771, pn_str("webgl_log"), ({ PVal _d919 = pn_dict_new(); pn_dict_set(_d919, pn_str("min"), pn_int(1LL)); pn_dict_set(_d919, pn_str("max"), pn_int(1LL)); pn_dict_set(_d919, pn_str("ret"), pn_str("null")); _d919; })); pn_dict_set(_d771, pn_str("exit"), ({ PVal _d920 = pn_dict_new(); pn_dict_set(_d920, pn_str("min"), pn_int(0LL)); pn_dict_set(_d920, pn_str("max"), pn_int(1LL)); pn_dict_set(_d920, pn_str("ret"), pn_str("null")); _d920; })); _d771; }); return _rv; }
  return pn_null();
}

static PVal pf_types_compatible(PVal pv_expected, PVal pv_actual) {
  if (pn_truthy(({ PVal _o921 = ({ PVal _o922 = ({ PVal _o923 = ({ PVal _l924 = pv_expected; PVal _r924 = pn_str(""); pn_bool(pn_eq(_l924, _r924)); }); pn_truthy(_o923) ? _o923 : (({ PVal _l925 = pv_expected; PVal _r925 = pn_str("any"); pn_bool(pn_eq(_l925, _r925)); })); }); pn_truthy(_o922) ? _o922 : (({ PVal _l926 = pv_actual; PVal _r926 = pn_str(""); pn_bool(pn_eq(_l926, _r926)); })); }); pn_truthy(_o921) ? _o921 : (({ PVal _l927 = pv_actual; PVal _r927 = pn_str("any"); pn_bool(pn_eq(_l927, _r927)); })); }))) {
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l928 = pv_expected; PVal _r928 = pv_actual; pn_bool(pn_eq(_l928, _r928)); }))) {
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _a929 = ({ PVal _l930 = pv_expected; PVal _r930 = pn_str("float"); pn_bool(pn_eq(_l930, _r930)); }); pn_truthy(_a929) ? (({ PVal _l931 = pv_actual; PVal _r931 = pn_str("int"); pn_bool(pn_eq(_l931, _r931)); })) : _a929; }))) {
    { PVal _rv = pn_bool(1); return _rv; }
  }
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_make_checker(PVal pv_ctx) {
  { PVal _rv = ({ PVal _d932 = pn_dict_new(); pn_dict_set(_d932, pn_str("ctx"), pv_ctx); pn_dict_set(_d932, pn_str("scopes"), ({ PVal _l933 = pn_list_new(); pn_list_push(_l933, pn_dict_new()); _l933; })); pn_dict_set(_d932, pn_str("funcs"), pn_dict_new()); pn_dict_set(_d932, pn_str("structs"), pn_dict_new()); pn_dict_set(_d932, pn_str("builtins"), pf_builtin_signatures()); pn_dict_set(_d932, pn_str("ret_stack"), pn_list_new()); pn_dict_set(_d932, pn_str("loop_depth"), pn_int(0LL)); _d932; }); return _rv; }
  return pn_null();
}

static PVal pf_push_scope(PVal pv_c) {
  (void)(pn_list_push(pn_get(pv_c, pn_str("scopes")), pn_dict_new()));
  return pn_null();
}

static PVal pf_pop_scope(PVal pv_c) {
  PVal pv_sc = pn_list_pop(pn_get(pv_c, pn_str("scopes")));
  if (pn_truthy(({ PVal _l934 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r934 = pn_int(1LL); pn_bool(pn_cmp(_l934, _r934) >= 0); }))) {
    { PVal _it935 = pn_iter_keys(pv_sc); for (int64_t _i935 = 0; _i935 < _it935.u.l->len; _i935++) { PVal pv_name = _it935.u.l->items[_i935];
      PVal pv_info = pn_get(pv_sc, pv_name);
      if (pn_truthy(({ PVal _a936 = ({ PVal _a937 = pn_bool(!pn_truthy(pn_get(pv_info, pn_str("used")))); pn_truthy(_a937) ? (pn_bool(!pn_truthy(pn_starts_with(pv_name, pn_str("_"))))) : _a937; }); pn_truthy(_a936) ? (({ PVal _l938 = pn_get(pv_info, pn_str("kind")); PVal _r938 = pn_str("var"); pn_bool(pn_eq(_l938, _r938)); })) : _a936; }))) {
        (void)(pf_report_warning(pn_get(pv_c, pn_str("ctx")), pn_str("W402"), ({ PVal _l939 = ({ PVal _l940 = pn_str("unused variable '"); PVal _r940 = pv_name; pn_add(_l940, _r940); }); PVal _r939 = pn_str("'"); pn_add(_l939, _r939); }), pn_get(pv_info, pn_str("line")), pn_get(pv_info, pn_str("col")), pn_str("prefix with '_' if intentionally unused")));
      }
    } }
  }
  return pn_null();
}

static PVal pf_collect_names(PVal pv_c) {
  PVal pv_names = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l941 = pv_i; PVal _r941 = pn_len(pn_get(pv_c, pn_str("scopes"))); pn_bool(pn_cmp(_l941, _r941) < 0); }))) {
    PVal pv_sc = pn_get(pn_get(pv_c, pn_str("scopes")), pv_i);
    { PVal _it942 = pn_iter_keys(pv_sc); for (int64_t _i942 = 0; _i942 < _it942.u.l->len; _i942++) { PVal pv_k = _it942.u.l->items[_i942];
      (void)(pn_list_push(pv_names, pv_k));
    } }
    pv_i = ({ PVal _l943 = pv_i; PVal _r943 = pn_int(1LL); pn_add(_l943, _r943); });
  }
  { PVal _it944 = pn_iter_keys(pn_get(pv_c, pn_str("funcs"))); for (int64_t _i944 = 0; _i944 < _it944.u.l->len; _i944++) { PVal pv_fk = _it944.u.l->items[_i944];
    (void)(pn_list_push(pv_names, pv_fk));
  } }
  { PVal _it945 = pn_iter_keys(pn_get(pv_c, pn_str("builtins"))); for (int64_t _i945 = 0; _i945 < _it945.u.l->len; _i945++) { PVal pv_bk = _it945.u.l->items[_i945];
    (void)(pn_list_push(pv_names, pv_bk));
  } }
  { PVal _rv = pv_names; return _rv; }
  return pn_null();
}

static PVal pf_lookup_var(PVal pv_c, PVal pv_name) {
  PVal pv_i = ({ PVal _l946 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r946 = pn_int(1LL); pn_sub(_l946, _r946); });
  while (pn_truthy(({ PVal _l947 = pv_i; PVal _r947 = pn_int(0LL); pn_bool(pn_cmp(_l947, _r947) >= 0); }))) {
    PVal pv_sc = pn_get(pn_get(pv_c, pn_str("scopes")), pv_i);
    if (pn_truthy(pn_dict_has(pv_sc, pv_name))) {
      { PVal _rv = pn_get(pv_sc, pv_name); return _rv; }
    }
    pv_i = ({ PVal _l948 = pv_i; PVal _r948 = pn_int(1LL); pn_sub(_l948, _r948); });
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_define_var(PVal pv_c, PVal pv_name, PVal pv_ty, PVal pv_mutable, PVal pv_kind, PVal pv_line, PVal pv_col) {
  PVal pv_top = pn_get(pn_get(pv_c, pn_str("scopes")), ({ PVal _l949 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r949 = pn_int(1LL); pn_sub(_l949, _r949); }));
  if (pn_truthy(pn_dict_has(pv_top, pv_name))) {
    (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E302"), ({ PVal _l950 = ({ PVal _l951 = pn_str("duplicate declaration '"); PVal _r951 = pv_name; pn_add(_l951, _r951); }); PVal _r950 = pn_str("' in this scope"); pn_add(_l950, _r950); }), pv_line, pv_col, pn_str("choose a different variable name")));
    return pn_null();
  }
  if (pn_truthy(({ PVal _a952 = ({ PVal _l953 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r953 = pn_int(1LL); pn_bool(pn_cmp(_l953, _r953) > 0); }); pn_truthy(_a952) ? (({ PVal _l954 = pf_lookup_var(pv_c, pv_name); PVal _r954 = pn_null(); pn_bool(!pn_eq(_l954, _r954)); })) : _a952; }))) {
    (void)(pf_report_warning(pn_get(pv_c, pn_str("ctx")), pn_str("W403"), ({ PVal _l955 = ({ PVal _l956 = pn_str("variable '"); PVal _r956 = pv_name; pn_add(_l956, _r956); }); PVal _r955 = pn_str("' shadows an outer binding"); pn_add(_l955, _r955); }), pv_line, pv_col, pn_str("rename it to avoid confusion")));
  }
  pn_set(pv_top, pv_name, ({ PVal _d957 = pn_dict_new(); pn_dict_set(_d957, pn_str("ty"), pv_ty); pn_dict_set(_d957, pn_str("mutable"), pv_mutable); pn_dict_set(_d957, pn_str("used"), pn_bool(0)); pn_dict_set(_d957, pn_str("kind"), pv_kind); pn_dict_set(_d957, pn_str("line"), pv_line); pn_dict_set(_d957, pn_str("col"), pv_col); _d957; }));
  return pn_null();
}

static PVal pf_always_returns(PVal pv_stmts) {
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l958 = pv_i; PVal _r958 = pn_len(pv_stmts); pn_bool(pn_cmp(_l958, _r958) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _o959 = ({ PVal _l960 = pn_get(pv_s, pn_str("k")); PVal _r960 = pn_str("Return"); pn_bool(pn_eq(_l960, _r960)); }); pn_truthy(_o959) ? _o959 : (({ PVal _l961 = pn_get(pv_s, pn_str("k")); PVal _r961 = pn_str("Throw"); pn_bool(pn_eq(_l961, _r961)); })); }))) {
      { PVal _rv = pn_bool(1); return _rv; }
    }
    if (pn_truthy(({ PVal _a962 = ({ PVal _l963 = pn_get(pv_s, pn_str("k")); PVal _r963 = pn_str("If"); pn_bool(pn_eq(_l963, _r963)); }); pn_truthy(_a962) ? (({ PVal _l964 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r964 = pn_int(0LL); pn_bool(pn_cmp(_l964, _r964) > 0); })) : _a962; }))) {
      if (pn_truthy(({ PVal _a965 = pf_always_returns(pn_get(pv_s, pn_str("then"))); pn_truthy(_a965) ? (pf_always_returns(pn_get(pv_s, pn_str("else")))) : _a965; }))) {
        { PVal _rv = pn_bool(1); return _rv; }
      }
    }
    pv_i = ({ PVal _l966 = pv_i; PVal _r966 = pn_int(1LL); pn_add(_l966, _r966); });
  }
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_check(PVal pv_ctx, PVal pv_prog) {
  PVal pv_c = pf_make_checker(pv_ctx);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l967 = pv_i; PVal _r967 = pn_len(pv_stmts); pn_bool(pn_cmp(_l967, _r967) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l968 = pn_get(pv_s, pn_str("k")); PVal _r968 = pn_str("Fn"); pn_bool(pn_eq(_l968, _r968)); }))) {
      PVal pv_fname = pn_get(pv_s, pn_str("name"));
      if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("funcs")), pv_fname))) {
        (void)(pf_report_error(pv_ctx, pn_str("E302"), ({ PVal _l969 = ({ PVal _l970 = pn_str("duplicate function '"); PVal _r970 = pv_fname; pn_add(_l970, _r970); }); PVal _r969 = pn_str("'"); pn_add(_l969, _r969); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("rename one of the functions")));
      } else {
        PVal pv_ptypes = pn_list_new();
        PVal pv_j = pn_int(0LL);
        while (pn_truthy(({ PVal _l971 = pv_j; PVal _r971 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l971, _r971) < 0); }))) {
          (void)(pn_list_push(pv_ptypes, pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_j), pn_str("ty"))));
          pv_j = ({ PVal _l972 = pv_j; PVal _r972 = pn_int(1LL); pn_add(_l972, _r972); });
        }
        pn_set(pn_get(pv_c, pn_str("funcs")), pv_fname, ({ PVal _d973 = pn_dict_new(); pn_dict_set(_d973, pn_str("params"), pv_ptypes); pn_dict_set(_d973, pn_str("ret"), pn_get(pv_s, pn_str("ret"))); pn_dict_set(_d973, pn_str("line"), pn_get(pv_s, pn_str("line"))); pn_dict_set(_d973, pn_str("col"), pn_get(pv_s, pn_str("col"))); _d973; }));
      }
    } else {
      if (pn_truthy(({ PVal _l974 = pn_get(pv_s, pn_str("k")); PVal _r974 = pn_str("Struct"); pn_bool(pn_eq(_l974, _r974)); }))) {
        PVal pv_sname = pn_get(pv_s, pn_str("name"));
        if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("structs")), pv_sname))) {
          (void)(pf_report_error(pv_ctx, pn_str("E302"), ({ PVal _l975 = ({ PVal _l976 = pn_str("duplicate struct '"); PVal _r976 = pv_sname; pn_add(_l976, _r976); }); PVal _r975 = pn_str("'"); pn_add(_l975, _r975); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("rename one of the structs")));
        } else {
          PVal pv_seen_fields = pn_dict_new();
          PVal pv_fi = pn_int(0LL);
          while (pn_truthy(({ PVal _l977 = pv_fi; PVal _r977 = pn_len(pn_get(pv_s, pn_str("fields"))); pn_bool(pn_cmp(_l977, _r977) < 0); }))) {
            PVal pv_fld = pn_get(pn_get(pv_s, pn_str("fields")), pv_fi);
            PVal pv_flname = pn_get(pv_fld, pn_str("name"));
            if (pn_truthy(pn_dict_has(pv_seen_fields, pv_flname))) {
              (void)(pf_report_error(pv_ctx, pn_str("E312"), ({ PVal _l978 = ({ PVal _l979 = ({ PVal _l980 = ({ PVal _l981 = pn_str("duplicate field '"); PVal _r981 = pv_flname; pn_add(_l981, _r981); }); PVal _r980 = pn_str("' in struct '"); pn_add(_l980, _r980); }); PVal _r979 = pv_sname; pn_add(_l979, _r979); }); PVal _r978 = pn_str("'"); pn_add(_l978, _r978); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("remove or rename the duplicate field")));
            } else {
              pn_set(pv_seen_fields, pv_flname, pn_bool(1));
            }
            pv_fi = ({ PVal _l982 = pv_fi; PVal _r982 = pn_int(1LL); pn_add(_l982, _r982); });
          }
          pn_set(pn_get(pv_c, pn_str("structs")), pv_sname, pn_get(pv_s, pn_str("fields")));
        }
      } else {
        if (pn_truthy(({ PVal _l983 = pn_get(pv_s, pn_str("k")); PVal _r983 = pn_str("Import"); pn_bool(pn_eq(_l983, _r983)); }))) {
          PVal pv_ni = pn_int(0LL);
          while (pn_truthy(({ PVal _l984 = pv_ni; PVal _r984 = pn_len(pn_get(pv_s, pn_str("names"))); pn_bool(pn_cmp(_l984, _r984) < 0); }))) {
            (void)(pf_define_var(pv_c, pn_get(pn_get(pv_s, pn_str("names")), pv_ni), pn_str("any"), pn_bool(0), pn_str("import"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
            pv_ni = ({ PVal _l985 = pv_ni; PVal _r985 = pn_int(1LL); pn_add(_l985, _r985); });
          }
        }
      }
    }
    pv_i = ({ PVal _l986 = pv_i; PVal _r986 = pn_int(1LL); pn_add(_l986, _r986); });
  }
  (void)(pf_check_stmts(pv_c, pv_stmts));
  return pn_null();
}

static PVal pf_check_stmts(PVal pv_c, PVal pv_stmts) {
  PVal pv_terminated = pn_bool(0);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l987 = pv_i; PVal _r987 = pn_len(pv_stmts); pn_bool(pn_cmp(_l987, _r987) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(pv_terminated)) {
      (void)(pf_report_warning(pn_get(pv_c, pn_str("ctx")), pn_str("W401"), pn_str("unreachable code"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("remove dead statements after return/break/continue/throw")));
      break;
    }
    (void)(pf_check_stmt(pv_c, pv_s));
    if (pn_truthy(({ PVal _o988 = ({ PVal _o989 = ({ PVal _o990 = ({ PVal _l991 = pn_get(pv_s, pn_str("k")); PVal _r991 = pn_str("Return"); pn_bool(pn_eq(_l991, _r991)); }); pn_truthy(_o990) ? _o990 : (({ PVal _l992 = pn_get(pv_s, pn_str("k")); PVal _r992 = pn_str("Break"); pn_bool(pn_eq(_l992, _r992)); })); }); pn_truthy(_o989) ? _o989 : (({ PVal _l993 = pn_get(pv_s, pn_str("k")); PVal _r993 = pn_str("Continue"); pn_bool(pn_eq(_l993, _r993)); })); }); pn_truthy(_o988) ? _o988 : (({ PVal _l994 = pn_get(pv_s, pn_str("k")); PVal _r994 = pn_str("Throw"); pn_bool(pn_eq(_l994, _r994)); })); }))) {
      pv_terminated = pn_bool(1);
    }
    pv_i = ({ PVal _l995 = pv_i; PVal _r995 = pn_int(1LL); pn_add(_l995, _r995); });
  }
  return pn_null();
}

static PVal pf_check_stmt(PVal pv_c, PVal pv_s) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l996 = pv_k; PVal _r996 = pn_str("Let"); pn_bool(pn_eq(_l996, _r996)); }))) {
    PVal pv_vt = pf_check_expr(pv_c, pn_get(pv_s, pn_str("val")));
    PVal pv_declared = pn_get(pv_s, pn_str("ty"));
    if (pn_truthy(({ PVal _a997 = ({ PVal _l998 = pv_declared; PVal _r998 = pn_str(""); pn_bool(!pn_eq(_l998, _r998)); }); pn_truthy(_a997) ? (pn_bool(!pn_truthy(pf_types_compatible(pv_declared, pv_vt)))) : _a997; }))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l999 = ({ PVal _l1000 = ({ PVal _l1001 = ({ PVal _l1002 = ({ PVal _l1003 = pn_str("type mismatch for '"); PVal _r1003 = pn_get(pv_s, pn_str("name")); pn_add(_l1003, _r1003); }); PVal _r1002 = pn_str("': expected "); pn_add(_l1002, _r1002); }); PVal _r1001 = pv_declared; pn_add(_l1001, _r1001); }); PVal _r1000 = pn_str(", got "); pn_add(_l1000, _r1000); }); PVal _r999 = pv_vt; pn_add(_l999, _r999); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("change the value or type annotation")));
    }
    if (pn_truthy(({ PVal _l1004 = pv_declared; PVal _r1004 = pn_str(""); pn_bool(pn_eq(_l1004, _r1004)); }))) {
      pv_declared = pv_vt;
    }
    if (pn_truthy(({ PVal _l1005 = pv_declared; PVal _r1005 = pn_str(""); pn_bool(pn_eq(_l1005, _r1005)); }))) {
      pv_declared = pn_str("any");
    }
    (void)(pf_define_var(pv_c, pn_get(pv_s, pn_str("name")), pv_declared, pn_get(pv_s, pn_str("mutable")), pn_str("var"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1006 = pv_k; PVal _r1006 = pn_str("Assign"); pn_bool(pn_eq(_l1006, _r1006)); }))) {
    PVal pv_rhs_ty = pf_check_expr(pv_c, pn_get(pv_s, pn_str("val")));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    if (pn_truthy(({ PVal _l1007 = pn_get(pv_tgt, pn_str("k")); PVal _r1007 = pn_str("Ident"); pn_bool(pn_eq(_l1007, _r1007)); }))) {
      PVal pv_info = pf_lookup_var(pv_c, pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l1008 = pv_info; PVal _r1008 = pn_null(); pn_bool(pn_eq(_l1008, _r1008)); }))) {
        PVal pv_hint = pf_suggest_identifier(pn_get(pv_tgt, pn_str("name")), pf_collect_names(pv_c));
        PVal pv_hmsg = ({ PVal _l1009 = ({ PVal _l1010 = ({ PVal _l1011 = ({ PVal _l1012 = pn_str("declare '"); PVal _r1012 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1012, _r1012); }); PVal _r1011 = pn_str("' with 'var "); pn_add(_l1011, _r1011); }); PVal _r1010 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1010, _r1010); }); PVal _r1009 = pn_str(" = ...'"); pn_add(_l1009, _r1009); });
        if (pn_truthy(({ PVal _l1013 = pv_hint; PVal _r1013 = pn_str(""); pn_bool(!pn_eq(_l1013, _r1013)); }))) {
          pv_hmsg = ({ PVal _l1014 = ({ PVal _l1015 = pn_str("did you mean '"); PVal _r1015 = pv_hint; pn_add(_l1015, _r1015); }); PVal _r1014 = pn_str("'?"); pn_add(_l1014, _r1014); });
        }
        (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E301"), ({ PVal _l1016 = ({ PVal _l1017 = pn_str("undefined variable '"); PVal _r1017 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1017, _r1017); }); PVal _r1016 = pn_str("'"); pn_add(_l1016, _r1016); }), pn_get(pv_tgt, pn_str("line")), pn_get(pv_tgt, pn_str("col")), pv_hmsg));
        return pn_null();
      }
      pn_set(pv_info, pn_str("used"), pn_bool(1));
      if (pn_truthy(pn_bool(!pn_truthy(pn_get(pv_info, pn_str("mutable")))))) {
        (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E303"), ({ PVal _l1018 = ({ PVal _l1019 = pn_str("cannot assign to immutable variable '"); PVal _r1019 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1019, _r1019); }); PVal _r1018 = pn_str("'"); pn_add(_l1018, _r1018); }), pn_get(pv_tgt, pn_str("line")), pn_get(pv_tgt, pn_str("col")), ({ PVal _l1020 = ({ PVal _l1021 = pn_str("declare it with 'var "); PVal _r1021 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1021, _r1021); }); PVal _r1020 = pn_str(" = ...' to allow mutation"); pn_add(_l1020, _r1020); })));
      }
      if (pn_truthy(pn_bool(!pn_truthy(pf_types_compatible(pn_get(pv_info, pn_str("ty")), pv_rhs_ty))))) {
        (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1022 = ({ PVal _l1023 = ({ PVal _l1024 = ({ PVal _l1025 = ({ PVal _l1026 = pn_str("cannot assign "); PVal _r1026 = pv_rhs_ty; pn_add(_l1026, _r1026); }); PVal _r1025 = pn_str(" to '"); pn_add(_l1025, _r1025); }); PVal _r1024 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1024, _r1024); }); PVal _r1023 = pn_str("' of type "); pn_add(_l1023, _r1023); }); PVal _r1022 = pn_get(pv_info, pn_str("ty")); pn_add(_l1022, _r1022); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("ensure assigned value matches declared type")));
      }
      if (pn_truthy(({ PVal _a1027 = ({ PVal _l1028 = pn_get(pv_s, pn_str("op")); PVal _r1028 = pn_str("/="); pn_bool(pn_eq(_l1028, _r1028)); }); pn_truthy(_a1027) ? (({ PVal _o1029 = ({ PVal _l1030 = pn_get(pv_info, pn_str("ty")); PVal _r1030 = pn_str("float"); pn_bool(pn_eq(_l1030, _r1030)); }); pn_truthy(_o1029) ? _o1029 : (({ PVal _l1031 = pv_rhs_ty; PVal _r1031 = pn_str("float"); pn_bool(pn_eq(_l1031, _r1031)); })); })) : _a1027; }))) {
        pn_set(pv_s, pn_str("div_float"), pn_bool(1));
      }
    } else {
      if (pn_truthy(({ PVal _l1032 = pn_get(pv_tgt, pn_str("k")); PVal _r1032 = pn_str("Index"); pn_bool(pn_eq(_l1032, _r1032)); }))) {
        (void)(pf_check_expr(pv_c, pn_get(pv_tgt, pn_str("obj"))));
        (void)(pf_check_expr(pv_c, pn_get(pv_tgt, pn_str("idx"))));
        if (pn_truthy(({ PVal _a1033 = ({ PVal _l1034 = pn_get(pv_s, pn_str("op")); PVal _r1034 = pn_str("/="); pn_bool(pn_eq(_l1034, _r1034)); }); pn_truthy(_a1033) ? (({ PVal _l1035 = pv_rhs_ty; PVal _r1035 = pn_str("float"); pn_bool(pn_eq(_l1035, _r1035)); })) : _a1033; }))) {
          pn_set(pv_s, pn_str("div_float"), pn_bool(1));
        }
      } else {
        if (pn_truthy(({ PVal _l1036 = pn_get(pv_tgt, pn_str("k")); PVal _r1036 = pn_str("Field"); pn_bool(pn_eq(_l1036, _r1036)); }))) {
          (void)(pf_check_expr(pv_c, pn_get(pv_tgt, pn_str("obj"))));
          if (pn_truthy(({ PVal _a1037 = ({ PVal _l1038 = pn_get(pv_s, pn_str("op")); PVal _r1038 = pn_str("/="); pn_bool(pn_eq(_l1038, _r1038)); }); pn_truthy(_a1037) ? (({ PVal _l1039 = pv_rhs_ty; PVal _r1039 = pn_str("float"); pn_bool(pn_eq(_l1039, _r1039)); })) : _a1037; }))) {
            pn_set(pv_s, pn_str("div_float"), pn_bool(1));
          }
        }
      }
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1040 = pv_k; PVal _r1040 = pn_str("Fn"); pn_bool(pn_eq(_l1040, _r1040)); }))) {
    (void)(pf_push_scope(pv_c));
    (void)(pn_list_push(pn_get(pv_c, pn_str("ret_stack")), pn_get(pv_s, pn_str("ret"))));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1041 = pv_i; PVal _r1041 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l1041, _r1041) < 0); }))) {
      PVal pv_prm = pn_get(pn_get(pv_s, pn_str("params")), pv_i);
      (void)(pf_define_var(pv_c, pn_get(pv_prm, pn_str("name")), pn_get(pv_prm, pn_str("ty")), pn_bool(1), pn_str("param"), pn_get(pv_prm, pn_str("line")), pn_get(pv_prm, pn_str("col"))));
      pv_i = ({ PVal _l1042 = pv_i; PVal _r1042 = pn_int(1LL); pn_add(_l1042, _r1042); });
    }
    (void)(pf_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    if (pn_truthy(({ PVal _a1043 = ({ PVal _a1044 = ({ PVal _l1045 = pn_get(pv_s, pn_str("ret")); PVal _r1045 = pn_str("any"); pn_bool(!pn_eq(_l1045, _r1045)); }); pn_truthy(_a1044) ? (({ PVal _l1046 = pn_get(pv_s, pn_str("ret")); PVal _r1046 = pn_str("null"); pn_bool(!pn_eq(_l1046, _r1046)); })) : _a1044; }); pn_truthy(_a1043) ? (pn_bool(!pn_truthy(pf_always_returns(pn_get(pv_s, pn_str("body")))))) : _a1043; }))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E308"), ({ PVal _l1047 = ({ PVal _l1048 = ({ PVal _l1049 = pn_str("function '"); PVal _r1049 = pn_get(pv_s, pn_str("name")); pn_add(_l1049, _r1049); }); PVal _r1048 = pn_str("' may exit without returning "); pn_add(_l1048, _r1048); }); PVal _r1047 = pn_get(pv_s, pn_str("ret")); pn_add(_l1047, _r1047); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("add a 'return' statement on every path")));
    }
    (void)(pn_list_pop(pn_get(pv_c, pn_str("ret_stack"))));
    (void)(pf_pop_scope(pv_c));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1050 = pv_k; PVal _r1050 = pn_str("Return"); pn_bool(pn_eq(_l1050, _r1050)); }))) {
    if (pn_truthy(({ PVal _l1051 = pn_len(pn_get(pv_c, pn_str("ret_stack"))); PVal _r1051 = pn_int(0LL); pn_bool(pn_eq(_l1051, _r1051)); }))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E310"), pn_str("'return' outside of function"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("only use 'return' inside an 'fn' body")));
      return pn_null();
    }
    PVal pv_expected = pn_get(pn_get(pv_c, pn_str("ret_stack")), ({ PVal _l1052 = pn_len(pn_get(pv_c, pn_str("ret_stack"))); PVal _r1052 = pn_int(1LL); pn_sub(_l1052, _r1052); }));
    PVal pv_actual = pn_str("null");
    if (pn_truthy(({ PVal _l1053 = pn_get(pv_s, pn_str("val")); PVal _r1053 = pn_null(); pn_bool(!pn_eq(_l1053, _r1053)); }))) {
      pv_actual = pf_check_expr(pv_c, pn_get(pv_s, pn_str("val")));
    }
    if (pn_truthy(pn_bool(!pn_truthy(pf_types_compatible(pv_expected, pv_actual))))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E307"), ({ PVal _l1054 = ({ PVal _l1055 = ({ PVal _l1056 = pn_str("return type mismatch: expected "); PVal _r1056 = pv_expected; pn_add(_l1056, _r1056); }); PVal _r1055 = pn_str(", got "); pn_add(_l1055, _r1055); }); PVal _r1054 = pv_actual; pn_add(_l1054, _r1054); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), ({ PVal _l1057 = pn_str("return a value of type "); PVal _r1057 = pv_expected; pn_add(_l1057, _r1057); })));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _o1058 = ({ PVal _l1059 = pv_k; PVal _r1059 = pn_str("Break"); pn_bool(pn_eq(_l1059, _r1059)); }); pn_truthy(_o1058) ? _o1058 : (({ PVal _l1060 = pv_k; PVal _r1060 = pn_str("Continue"); pn_bool(pn_eq(_l1060, _r1060)); })); }))) {
    if (pn_truthy(({ PVal _l1061 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1061 = pn_int(0LL); pn_bool(pn_eq(_l1061, _r1061)); }))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E310"), ({ PVal _l1062 = ({ PVal _l1063 = pn_str("'"); PVal _r1063 = pn_lower(pv_k); pn_add(_l1063, _r1063); }); PVal _r1062 = pn_str("' outside of loop"); pn_add(_l1062, _r1062); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("use inside 'while' or 'for'")));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1064 = pv_k; PVal _r1064 = pn_str("If"); pn_bool(pn_eq(_l1064, _r1064)); }))) {
    PVal pv_ct = pf_check_expr(pv_c, pn_get(pv_s, pn_str("cond")));
    if (pn_truthy(({ PVal _a1065 = ({ PVal _l1066 = pv_ct; PVal _r1066 = pn_str("any"); pn_bool(!pn_eq(_l1066, _r1066)); }); pn_truthy(_a1065) ? (({ PVal _l1067 = pv_ct; PVal _r1067 = pn_str("bool"); pn_bool(!pn_eq(_l1067, _r1067)); })) : _a1065; }))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1068 = pn_str("condition must be bool, got "); PVal _r1068 = pv_ct; pn_add(_l1068, _r1068); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("use a boolean comparison")));
    }
    (void)(pf_push_scope(pv_c));
    (void)(pf_check_stmts(pv_c, pn_get(pv_s, pn_str("then"))));
    (void)(pf_pop_scope(pv_c));
    if (pn_truthy(({ PVal _l1069 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r1069 = pn_int(0LL); pn_bool(pn_cmp(_l1069, _r1069) > 0); }))) {
      (void)(pf_push_scope(pv_c));
      (void)(pf_check_stmts(pv_c, pn_get(pv_s, pn_str("else"))));
      (void)(pf_pop_scope(pv_c));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1070 = pv_k; PVal _r1070 = pn_str("While"); pn_bool(pn_eq(_l1070, _r1070)); }))) {
    PVal pv_ct = pf_check_expr(pv_c, pn_get(pv_s, pn_str("cond")));
    if (pn_truthy(({ PVal _a1071 = ({ PVal _l1072 = pv_ct; PVal _r1072 = pn_str("any"); pn_bool(!pn_eq(_l1072, _r1072)); }); pn_truthy(_a1071) ? (({ PVal _l1073 = pv_ct; PVal _r1073 = pn_str("bool"); pn_bool(!pn_eq(_l1073, _r1073)); })) : _a1071; }))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1074 = pn_str("while condition must be bool, got "); PVal _r1074 = pv_ct; pn_add(_l1074, _r1074); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("use a boolean expression")));
    }
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l1075 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1075 = pn_int(1LL); pn_add(_l1075, _r1075); }));
    (void)(pf_push_scope(pv_c));
    (void)(pf_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    (void)(pf_pop_scope(pv_c));
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l1076 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1076 = pn_int(1LL); pn_sub(_l1076, _r1076); }));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1077 = pv_k; PVal _r1077 = pn_str("For"); pn_bool(pn_eq(_l1077, _r1077)); }))) {
    (void)(pf_check_expr(pv_c, pn_get(pv_s, pn_str("iter"))));
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l1078 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1078 = pn_int(1LL); pn_add(_l1078, _r1078); }));
    (void)(pf_push_scope(pv_c));
    (void)(pf_define_var(pv_c, pn_get(pv_s, pn_str("var")), pn_str("any"), pn_bool(0), pn_str("loop"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
    (void)(pf_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    (void)(pf_pop_scope(pv_c));
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l1079 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1079 = pn_int(1LL); pn_sub(_l1079, _r1079); }));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1080 = pv_k; PVal _r1080 = pn_str("Try"); pn_bool(pn_eq(_l1080, _r1080)); }))) {
    (void)(pf_push_scope(pv_c));
    (void)(pf_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    (void)(pf_pop_scope(pv_c));
    if (pn_truthy(({ PVal _l1081 = pn_len(pn_get(pv_s, pn_str("catch"))); PVal _r1081 = pn_int(0LL); pn_bool(pn_cmp(_l1081, _r1081) > 0); }))) {
      (void)(pf_push_scope(pv_c));
      (void)(pf_define_var(pv_c, pn_get(pv_s, pn_str("err")), pn_str("any"), pn_bool(0), pn_str("param"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
      (void)(pf_check_stmts(pv_c, pn_get(pv_s, pn_str("catch"))));
      (void)(pf_pop_scope(pv_c));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _o1082 = ({ PVal _l1083 = pv_k; PVal _r1083 = pn_str("Throw"); pn_bool(pn_eq(_l1083, _r1083)); }); pn_truthy(_o1082) ? _o1082 : (({ PVal _l1084 = pv_k; PVal _r1084 = pn_str("Assert"); pn_bool(pn_eq(_l1084, _r1084)); })); }))) {
    (void)(pf_check_expr(pv_c, pn_get(pv_s, pn_str("val"))));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1085 = pv_k; PVal _r1085 = pn_str("ExprStmt"); pn_bool(pn_eq(_l1085, _r1085)); }))) {
    (void)(pf_check_expr(pv_c, pn_get(pv_s, pn_str("expr"))));
    return pn_null();
  }
  return pn_null();
}

static PVal pf_check_expr(PVal pv_c, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1086 = pv_k; PVal _r1086 = pn_str("Int"); pn_bool(pn_eq(_l1086, _r1086)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1087 = pv_k; PVal _r1087 = pn_str("Float"); pn_bool(pn_eq(_l1087, _r1087)); }))) {
    { PVal _rv = pn_str("float"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1088 = pv_k; PVal _r1088 = pn_str("Str"); pn_bool(pn_eq(_l1088, _r1088)); }))) {
    { PVal _rv = pn_str("string"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1089 = pv_k; PVal _r1089 = pn_str("Bool"); pn_bool(pn_eq(_l1089, _r1089)); }))) {
    { PVal _rv = pn_str("bool"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1090 = pv_k; PVal _r1090 = pn_str("Null"); pn_bool(pn_eq(_l1090, _r1090)); }))) {
    { PVal _rv = pn_str("null"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1091 = pv_k; PVal _r1091 = pn_str("Array"); pn_bool(pn_eq(_l1091, _r1091)); }))) {
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1092 = pv_i; PVal _r1092 = pn_len(pn_get(pv_e, pn_str("items"))); pn_bool(pn_cmp(_l1092, _r1092) < 0); }))) {
      (void)(pf_check_expr(pv_c, pn_get(pn_get(pv_e, pn_str("items")), pv_i)));
      pv_i = ({ PVal _l1093 = pv_i; PVal _r1093 = pn_int(1LL); pn_add(_l1093, _r1093); });
    }
    { PVal _rv = pn_str("array"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1094 = pv_k; PVal _r1094 = pn_str("Dict"); pn_bool(pn_eq(_l1094, _r1094)); }))) {
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1095 = pv_i; PVal _r1095 = pn_len(pn_get(pv_e, pn_str("entries"))); pn_bool(pn_cmp(_l1095, _r1095) < 0); }))) {
      PVal pv_pair = pn_get(pn_get(pv_e, pn_str("entries")), pv_i);
      (void)(pf_check_expr(pv_c, pn_get(pv_pair, pn_int(0LL))));
      (void)(pf_check_expr(pv_c, pn_get(pv_pair, pn_int(1LL))));
      pv_i = ({ PVal _l1096 = pv_i; PVal _r1096 = pn_int(1LL); pn_add(_l1096, _r1096); });
    }
    { PVal _rv = pn_str("dict"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1097 = pv_k; PVal _r1097 = pn_str("Ident"); pn_bool(pn_eq(_l1097, _r1097)); }))) {
    PVal pv_name = pn_get(pv_e, pn_str("name"));
    PVal pv_info = pf_lookup_var(pv_c, pv_name);
    if (pn_truthy(({ PVal _l1098 = pv_info; PVal _r1098 = pn_null(); pn_bool(!pn_eq(_l1098, _r1098)); }))) {
      pn_set(pv_info, pn_str("used"), pn_bool(1));
      { PVal _rv = pn_get(pv_info, pn_str("ty")); return _rv; }
    }
    if (pn_truthy(({ PVal _o1099 = pn_dict_has(pn_get(pv_c, pn_str("funcs")), pv_name); pn_truthy(_o1099) ? _o1099 : (pn_dict_has(pn_get(pv_c, pn_str("builtins")), pv_name)); }))) {
      { PVal _rv = pn_str("fn"); return _rv; }
    }
    PVal pv_hint = pf_suggest_identifier(pv_name, pf_collect_names(pv_c));
    PVal pv_hmsg = ({ PVal _l1100 = ({ PVal _l1101 = pn_str("declare '"); PVal _r1101 = pv_name; pn_add(_l1101, _r1101); }); PVal _r1100 = pn_str("' before use"); pn_add(_l1100, _r1100); });
    if (pn_truthy(({ PVal _l1102 = pv_hint; PVal _r1102 = pn_str(""); pn_bool(!pn_eq(_l1102, _r1102)); }))) {
      pv_hmsg = ({ PVal _l1103 = ({ PVal _l1104 = pn_str("did you mean '"); PVal _r1104 = pv_hint; pn_add(_l1104, _r1104); }); PVal _r1103 = pn_str("'?"); pn_add(_l1103, _r1103); });
    }
    (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E301"), ({ PVal _l1105 = ({ PVal _l1106 = pn_str("undefined variable '"); PVal _r1106 = pv_name; pn_add(_l1106, _r1106); }); PVal _r1105 = pn_str("'"); pn_add(_l1105, _r1105); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pv_hmsg));
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1107 = pv_k; PVal _r1107 = pn_str("Un"); pn_bool(pn_eq(_l1107, _r1107)); }))) {
    PVal pv_et = pf_check_expr(pv_c, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l1108 = pn_get(pv_e, pn_str("op")); PVal _r1108 = pn_str("not"); pn_bool(pn_eq(_l1108, _r1108)); }))) {
      { PVal _rv = pn_str("bool"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1109 = pn_get(pv_e, pn_str("op")); PVal _r1109 = pn_str("-"); pn_bool(pn_eq(_l1109, _r1109)); }))) {
      if (pn_truthy(({ PVal _a1110 = ({ PVal _a1111 = ({ PVal _l1112 = pv_et; PVal _r1112 = pn_str("any"); pn_bool(!pn_eq(_l1112, _r1112)); }); pn_truthy(_a1111) ? (({ PVal _l1113 = pv_et; PVal _r1113 = pn_str("int"); pn_bool(!pn_eq(_l1113, _r1113)); })) : _a1111; }); pn_truthy(_a1110) ? (({ PVal _l1114 = pv_et; PVal _r1114 = pn_str("float"); pn_bool(!pn_eq(_l1114, _r1114)); })) : _a1110; }))) {
        (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1115 = pn_str("cannot negate "); PVal _r1115 = pv_et; pn_add(_l1115, _r1115); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("unary '-' expects int or float")));
      }
      { PVal _rv = pv_et; return _rv; }
    }
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1116 = pv_k; PVal _r1116 = pn_str("Bin"); pn_bool(pn_eq(_l1116, _r1116)); }))) {
    PVal pv_lt = pf_check_expr(pv_c, pn_get(pv_e, pn_str("l")));
    PVal pv_rt = pf_check_expr(pv_c, pn_get(pv_e, pn_str("r")));
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _a1117 = ({ PVal _a1118 = ({ PVal _o1119 = ({ PVal _o1120 = ({ PVal _l1121 = pv_op; PVal _r1121 = pn_str("/"); pn_bool(pn_eq(_l1121, _r1121)); }); pn_truthy(_o1120) ? _o1120 : (({ PVal _l1122 = pv_op; PVal _r1122 = pn_str("div"); pn_bool(pn_eq(_l1122, _r1122)); })); }); pn_truthy(_o1119) ? _o1119 : (({ PVal _l1123 = pv_op; PVal _r1123 = pn_str("%"); pn_bool(pn_eq(_l1123, _r1123)); })); }); pn_truthy(_a1118) ? (({ PVal _l1124 = pn_get(pn_get(pv_e, pn_str("r")), pn_str("k")); PVal _r1124 = pn_str("Int"); pn_bool(pn_eq(_l1124, _r1124)); })) : _a1118; }); pn_truthy(_a1117) ? (({ PVal _l1125 = pn_get(pn_get(pv_e, pn_str("r")), pn_str("v")); PVal _r1125 = pn_int(0LL); pn_bool(pn_eq(_l1125, _r1125)); })) : _a1117; }))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E309"), pn_str("division by zero"), pn_get(pn_get(pv_e, pn_str("r")), pn_str("line")), pn_get(pn_get(pv_e, pn_str("r")), pn_str("col")), pn_str("divisor cannot be constant 0")));
    }
    if (pn_truthy(({ PVal _a1126 = ({ PVal _o1127 = ({ PVal _l1128 = pv_op; PVal _r1128 = pn_str("/"); pn_bool(pn_eq(_l1128, _r1128)); }); pn_truthy(_o1127) ? _o1127 : (({ PVal _l1129 = pv_op; PVal _r1129 = pn_str("div"); pn_bool(pn_eq(_l1129, _r1129)); })); }); pn_truthy(_a1126) ? (({ PVal _o1130 = ({ PVal _l1131 = pv_lt; PVal _r1131 = pn_str("float"); pn_bool(pn_eq(_l1131, _r1131)); }); pn_truthy(_o1130) ? _o1130 : (({ PVal _l1132 = pv_rt; PVal _r1132 = pn_str("float"); pn_bool(pn_eq(_l1132, _r1132)); })); })) : _a1126; }))) {
      pn_set(pv_e, pn_str("div_float"), pn_bool(1));
    }
    if (pn_truthy(({ PVal _o1133 = ({ PVal _o1134 = ({ PVal _o1135 = ({ PVal _o1136 = ({ PVal _o1137 = ({ PVal _o1138 = ({ PVal _o1139 = ({ PVal _l1140 = pv_op; PVal _r1140 = pn_str("=="); pn_bool(pn_eq(_l1140, _r1140)); }); pn_truthy(_o1139) ? _o1139 : (({ PVal _l1141 = pv_op; PVal _r1141 = pn_str("!="); pn_bool(pn_eq(_l1141, _r1141)); })); }); pn_truthy(_o1138) ? _o1138 : (({ PVal _l1142 = pv_op; PVal _r1142 = pn_str("<"); pn_bool(pn_eq(_l1142, _r1142)); })); }); pn_truthy(_o1137) ? _o1137 : (({ PVal _l1143 = pv_op; PVal _r1143 = pn_str("<="); pn_bool(pn_eq(_l1143, _r1143)); })); }); pn_truthy(_o1136) ? _o1136 : (({ PVal _l1144 = pv_op; PVal _r1144 = pn_str(">"); pn_bool(pn_eq(_l1144, _r1144)); })); }); pn_truthy(_o1135) ? _o1135 : (({ PVal _l1145 = pv_op; PVal _r1145 = pn_str(">="); pn_bool(pn_eq(_l1145, _r1145)); })); }); pn_truthy(_o1134) ? _o1134 : (({ PVal _l1146 = pv_op; PVal _r1146 = pn_str("and"); pn_bool(pn_eq(_l1146, _r1146)); })); }); pn_truthy(_o1133) ? _o1133 : (({ PVal _l1147 = pv_op; PVal _r1147 = pn_str("or"); pn_bool(pn_eq(_l1147, _r1147)); })); }))) {
      { PVal _rv = pn_str("bool"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1148 = pv_op; PVal _r1148 = pn_str("+"); pn_bool(pn_eq(_l1148, _r1148)); }))) {
      if (pn_truthy(({ PVal _o1149 = ({ PVal _l1150 = pv_lt; PVal _r1150 = pn_str("string"); pn_bool(pn_eq(_l1150, _r1150)); }); pn_truthy(_o1149) ? _o1149 : (({ PVal _l1151 = pv_rt; PVal _r1151 = pn_str("string"); pn_bool(pn_eq(_l1151, _r1151)); })); }))) {
        { PVal _rv = pn_str("string"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1152 = ({ PVal _l1153 = pv_lt; PVal _r1153 = pn_str("int"); pn_bool(pn_eq(_l1153, _r1153)); }); pn_truthy(_a1152) ? (({ PVal _l1154 = pv_rt; PVal _r1154 = pn_str("int"); pn_bool(pn_eq(_l1154, _r1154)); })) : _a1152; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1155 = ({ PVal _o1156 = ({ PVal _l1157 = pv_lt; PVal _r1157 = pn_str("int"); pn_bool(pn_eq(_l1157, _r1157)); }); pn_truthy(_o1156) ? _o1156 : (({ PVal _l1158 = pv_lt; PVal _r1158 = pn_str("float"); pn_bool(pn_eq(_l1158, _r1158)); })); }); pn_truthy(_a1155) ? (({ PVal _o1159 = ({ PVal _l1160 = pv_rt; PVal _r1160 = pn_str("int"); pn_bool(pn_eq(_l1160, _r1160)); }); pn_truthy(_o1159) ? _o1159 : (({ PVal _l1161 = pv_rt; PVal _r1161 = pn_str("float"); pn_bool(pn_eq(_l1161, _r1161)); })); })) : _a1155; }))) {
        { PVal _rv = pn_str("float"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1162 = ({ PVal _l1163 = pv_lt; PVal _r1163 = pn_str("array"); pn_bool(pn_eq(_l1163, _r1163)); }); pn_truthy(_a1162) ? (({ PVal _l1164 = pv_rt; PVal _r1164 = pn_str("array"); pn_bool(pn_eq(_l1164, _r1164)); })) : _a1162; }))) {
        { PVal _rv = pn_str("array"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1165 = ({ PVal _l1166 = pv_lt; PVal _r1166 = pn_str("any"); pn_bool(!pn_eq(_l1166, _r1166)); }); pn_truthy(_a1165) ? (({ PVal _l1167 = pv_rt; PVal _r1167 = pn_str("any"); pn_bool(!pn_eq(_l1167, _r1167)); })) : _a1165; }))) {
        (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1168 = ({ PVal _l1169 = ({ PVal _l1170 = pn_str("invalid operands for '+': "); PVal _r1170 = pv_lt; pn_add(_l1170, _r1170); }); PVal _r1169 = pn_str(" and "); pn_add(_l1169, _r1169); }); PVal _r1168 = pv_rt; pn_add(_l1168, _r1168); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("convert with str(...) or match types")));
      }
      { PVal _rv = pn_str("any"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1171 = ({ PVal _o1172 = ({ PVal _o1173 = ({ PVal _o1174 = ({ PVal _l1175 = pv_op; PVal _r1175 = pn_str("-"); pn_bool(pn_eq(_l1175, _r1175)); }); pn_truthy(_o1174) ? _o1174 : (({ PVal _l1176 = pv_op; PVal _r1176 = pn_str("*"); pn_bool(pn_eq(_l1176, _r1176)); })); }); pn_truthy(_o1173) ? _o1173 : (({ PVal _l1177 = pv_op; PVal _r1177 = pn_str("/"); pn_bool(pn_eq(_l1177, _r1177)); })); }); pn_truthy(_o1172) ? _o1172 : (({ PVal _l1178 = pv_op; PVal _r1178 = pn_str("div"); pn_bool(pn_eq(_l1178, _r1178)); })); }); pn_truthy(_o1171) ? _o1171 : (({ PVal _l1179 = pv_op; PVal _r1179 = pn_str("%"); pn_bool(pn_eq(_l1179, _r1179)); })); }))) {
      if (pn_truthy(({ PVal _a1180 = ({ PVal _a1181 = ({ PVal _l1182 = pv_lt; PVal _r1182 = pn_str("any"); pn_bool(!pn_eq(_l1182, _r1182)); }); pn_truthy(_a1181) ? (({ PVal _l1183 = pv_lt; PVal _r1183 = pn_str("int"); pn_bool(!pn_eq(_l1183, _r1183)); })) : _a1181; }); pn_truthy(_a1180) ? (({ PVal _l1184 = pv_lt; PVal _r1184 = pn_str("float"); pn_bool(!pn_eq(_l1184, _r1184)); })) : _a1180; }))) {
        (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1185 = ({ PVal _l1186 = ({ PVal _l1187 = pn_str("operator '"); PVal _r1187 = pv_op; pn_add(_l1187, _r1187); }); PVal _r1186 = pn_str("' requires numeric left operand, got "); pn_add(_l1186, _r1186); }); PVal _r1185 = pv_lt; pn_add(_l1185, _r1185); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("use int or float")));
      }
      if (pn_truthy(({ PVal _a1188 = ({ PVal _a1189 = ({ PVal _l1190 = pv_rt; PVal _r1190 = pn_str("any"); pn_bool(!pn_eq(_l1190, _r1190)); }); pn_truthy(_a1189) ? (({ PVal _l1191 = pv_rt; PVal _r1191 = pn_str("int"); pn_bool(!pn_eq(_l1191, _r1191)); })) : _a1189; }); pn_truthy(_a1188) ? (({ PVal _l1192 = pv_rt; PVal _r1192 = pn_str("float"); pn_bool(!pn_eq(_l1192, _r1192)); })) : _a1188; }))) {
        (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1193 = ({ PVal _l1194 = ({ PVal _l1195 = pn_str("operator '"); PVal _r1195 = pv_op; pn_add(_l1195, _r1195); }); PVal _r1194 = pn_str("' requires numeric right operand, got "); pn_add(_l1194, _r1194); }); PVal _r1193 = pv_rt; pn_add(_l1193, _r1193); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("use int or float")));
      }
      if (pn_truthy(({ PVal _a1196 = ({ PVal _l1197 = pv_lt; PVal _r1197 = pn_str("int"); pn_bool(pn_eq(_l1197, _r1197)); }); pn_truthy(_a1196) ? (({ PVal _l1198 = pv_rt; PVal _r1198 = pn_str("int"); pn_bool(pn_eq(_l1198, _r1198)); })) : _a1196; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1199 = ({ PVal _o1200 = ({ PVal _l1201 = pv_lt; PVal _r1201 = pn_str("int"); pn_bool(pn_eq(_l1201, _r1201)); }); pn_truthy(_o1200) ? _o1200 : (({ PVal _l1202 = pv_lt; PVal _r1202 = pn_str("float"); pn_bool(pn_eq(_l1202, _r1202)); })); }); pn_truthy(_a1199) ? (({ PVal _o1203 = ({ PVal _l1204 = pv_rt; PVal _r1204 = pn_str("int"); pn_bool(pn_eq(_l1204, _r1204)); }); pn_truthy(_o1203) ? _o1203 : (({ PVal _l1205 = pv_rt; PVal _r1205 = pn_str("float"); pn_bool(pn_eq(_l1205, _r1205)); })); })) : _a1199; }))) {
        { PVal _rv = pn_str("float"); return _rv; }
      }
      { PVal _rv = pn_str("any"); return _rv; }
    }
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1206 = pv_k; PVal _r1206 = pn_str("Call"); pn_bool(pn_eq(_l1206, _r1206)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_arg_types = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1207 = pv_i; PVal _r1207 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l1207, _r1207) < 0); }))) {
      (void)(pn_list_push(pv_arg_types, pf_check_expr(pv_c, pn_get(pn_get(pv_e, pn_str("args")), pv_i))));
      pv_i = ({ PVal _l1208 = pv_i; PVal _r1208 = pn_int(1LL); pn_add(_l1208, _r1208); });
    }
    if (pn_truthy(({ PVal _l1209 = pn_get(pv_callee, pn_str("k")); PVal _r1209 = pn_str("Ident"); pn_bool(pn_eq(_l1209, _r1209)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("funcs")), pv_name))) {
        PVal pv_sig = pn_get(pn_get(pv_c, pn_str("funcs")), pv_name);
        PVal pv_expected_n = pn_len(pn_get(pv_sig, pn_str("params")));
        if (pn_truthy(({ PVal _l1210 = pn_len(pv_arg_types); PVal _r1210 = pv_expected_n; pn_bool(!pn_eq(_l1210, _r1210)); }))) {
          (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E305"), ({ PVal _l1211 = ({ PVal _l1212 = ({ PVal _l1213 = ({ PVal _l1214 = ({ PVal _l1215 = pn_str("function '"); PVal _r1215 = pv_name; pn_add(_l1215, _r1215); }); PVal _r1214 = pn_str("' expects "); pn_add(_l1214, _r1214); }); PVal _r1213 = pn_to_str(pv_expected_n); pn_add(_l1213, _r1213); }); PVal _r1212 = pn_str(" argument(s), got "); pn_add(_l1212, _r1212); }); PVal _r1211 = pn_to_str(pn_len(pv_arg_types)); pn_add(_l1211, _r1211); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), ({ PVal _l1216 = ({ PVal _l1217 = pn_str("pass exactly "); PVal _r1217 = pn_to_str(pv_expected_n); pn_add(_l1217, _r1217); }); PVal _r1216 = pn_str(" argument(s)"); pn_add(_l1216, _r1216); })));
        } else {
          PVal pv_j = pn_int(0LL);
          while (pn_truthy(({ PVal _l1218 = pv_j; PVal _r1218 = pv_expected_n; pn_bool(pn_cmp(_l1218, _r1218) < 0); }))) {
            if (pn_truthy(pn_bool(!pn_truthy(pf_types_compatible(pn_get(pn_get(pv_sig, pn_str("params")), pv_j), pn_get(pv_arg_types, pv_j)))))) {
              (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E306"), ({ PVal _l1219 = ({ PVal _l1220 = ({ PVal _l1221 = ({ PVal _l1222 = ({ PVal _l1223 = ({ PVal _l1224 = ({ PVal _l1225 = pn_str("argument "); PVal _r1225 = pn_to_str(({ PVal _l1226 = pv_j; PVal _r1226 = pn_int(1LL); pn_add(_l1226, _r1226); })); pn_add(_l1225, _r1225); }); PVal _r1224 = pn_str(" of '"); pn_add(_l1224, _r1224); }); PVal _r1223 = pv_name; pn_add(_l1223, _r1223); }); PVal _r1222 = pn_str("': expected "); pn_add(_l1222, _r1222); }); PVal _r1221 = pn_get(pn_get(pv_sig, pn_str("params")), pv_j); pn_add(_l1221, _r1221); }); PVal _r1220 = pn_str(", got "); pn_add(_l1220, _r1220); }); PVal _r1219 = pn_get(pv_arg_types, pv_j); pn_add(_l1219, _r1219); }), pn_get(pn_get(pn_get(pv_e, pn_str("args")), pv_j), pn_str("line")), pn_get(pn_get(pn_get(pv_e, pn_str("args")), pv_j), pn_str("col")), ({ PVal _l1227 = pn_str("pass a value of type "); PVal _r1227 = pn_get(pn_get(pv_sig, pn_str("params")), pv_j); pn_add(_l1227, _r1227); })));
            }
            pv_j = ({ PVal _l1228 = pv_j; PVal _r1228 = pn_int(1LL); pn_add(_l1228, _r1228); });
          }
        }
        { PVal _rv = pn_get(pv_sig, pn_str("ret")); return _rv; }
      }
      if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("builtins")), pv_name))) {
        PVal pv_b = pn_get(pn_get(pv_c, pn_str("builtins")), pv_name);
        if (pn_truthy(({ PVal _o1229 = ({ PVal _l1230 = pn_len(pv_arg_types); PVal _r1230 = pn_get(pv_b, pn_str("min")); pn_bool(pn_cmp(_l1230, _r1230) < 0); }); pn_truthy(_o1229) ? _o1229 : (({ PVal _l1231 = pn_len(pv_arg_types); PVal _r1231 = pn_get(pv_b, pn_str("max")); pn_bool(pn_cmp(_l1231, _r1231) > 0); })); }))) {
          (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E305"), ({ PVal _l1232 = ({ PVal _l1233 = ({ PVal _l1234 = ({ PVal _l1235 = ({ PVal _l1236 = ({ PVal _l1237 = ({ PVal _l1238 = pn_str("builtin '"); PVal _r1238 = pv_name; pn_add(_l1238, _r1238); }); PVal _r1237 = pn_str("' expects "); pn_add(_l1237, _r1237); }); PVal _r1236 = pn_to_str(pn_get(pv_b, pn_str("min"))); pn_add(_l1236, _r1236); }); PVal _r1235 = pn_str(".."); pn_add(_l1235, _r1235); }); PVal _r1234 = pn_to_str(pn_get(pv_b, pn_str("max"))); pn_add(_l1234, _r1234); }); PVal _r1233 = pn_str(" arg(s), got "); pn_add(_l1233, _r1233); }); PVal _r1232 = pn_to_str(pn_len(pv_arg_types)); pn_add(_l1232, _r1232); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("fix argument count")));
        }
        { PVal _rv = pn_get(pv_b, pn_str("ret")); return _rv; }
      }
      PVal pv_info = pf_lookup_var(pv_c, pv_name);
      if (pn_truthy(({ PVal _l1239 = pv_info; PVal _r1239 = pn_null(); pn_bool(!pn_eq(_l1239, _r1239)); }))) {
        pn_set(pv_info, pn_str("used"), pn_bool(1));
        if (pn_truthy(({ PVal _a1240 = ({ PVal _l1241 = pn_get(pv_info, pn_str("ty")); PVal _r1241 = pn_str("any"); pn_bool(!pn_eq(_l1241, _r1241)); }); pn_truthy(_a1240) ? (({ PVal _l1242 = pn_get(pv_info, pn_str("ty")); PVal _r1242 = pn_str("fn"); pn_bool(!pn_eq(_l1242, _r1242)); })) : _a1240; }))) {
          (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E311"), ({ PVal _l1243 = ({ PVal _l1244 = ({ PVal _l1245 = ({ PVal _l1246 = pn_str("'"); PVal _r1246 = pv_name; pn_add(_l1246, _r1246); }); PVal _r1245 = pn_str("' of type "); pn_add(_l1245, _r1245); }); PVal _r1244 = pn_get(pv_info, pn_str("ty")); pn_add(_l1244, _r1244); }); PVal _r1243 = pn_str(" is not callable"); pn_add(_l1243, _r1243); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("only functions can be called with '(...)'")));
        }
        { PVal _rv = pn_str("any"); return _rv; }
      }
      PVal pv_hint = pf_suggest_identifier(pv_name, pf_collect_names(pv_c));
      PVal pv_hmsg = ({ PVal _l1247 = ({ PVal _l1248 = pn_str("define 'fn "); PVal _r1248 = pv_name; pn_add(_l1248, _r1248); }); PVal _r1247 = pn_str("(...) { ... }' before calling it"); pn_add(_l1247, _r1247); });
      if (pn_truthy(({ PVal _l1249 = pv_hint; PVal _r1249 = pn_str(""); pn_bool(!pn_eq(_l1249, _r1249)); }))) {
        pv_hmsg = ({ PVal _l1250 = ({ PVal _l1251 = pn_str("did you mean '"); PVal _r1251 = pv_hint; pn_add(_l1251, _r1251); }); PVal _r1250 = pn_str("'?"); pn_add(_l1250, _r1250); });
      }
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E301"), ({ PVal _l1252 = ({ PVal _l1253 = pn_str("undefined function '"); PVal _r1253 = pv_name; pn_add(_l1253, _r1253); }); PVal _r1252 = pn_str("'"); pn_add(_l1252, _r1252); }), pn_get(pv_callee, pn_str("line")), pn_get(pv_callee, pn_str("col")), pv_hmsg));
      { PVal _rv = pn_str("any"); return _rv; }
    }
    (void)(pf_check_expr(pv_c, pv_callee));
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1254 = pv_k; PVal _r1254 = pn_str("Index"); pn_bool(pn_eq(_l1254, _r1254)); }))) {
    (void)(pf_check_expr(pv_c, pn_get(pv_e, pn_str("obj"))));
    (void)(pf_check_expr(pv_c, pn_get(pv_e, pn_str("idx"))));
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1255 = pv_k; PVal _r1255 = pn_str("Method"); pn_bool(pn_eq(_l1255, _r1255)); }))) {
    (void)(pf_check_expr(pv_c, pn_get(pv_e, pn_str("obj"))));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1256 = pv_i; PVal _r1256 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l1256, _r1256) < 0); }))) {
      (void)(pf_check_expr(pv_c, pn_get(pn_get(pv_e, pn_str("args")), pv_i)));
      pv_i = ({ PVal _l1257 = pv_i; PVal _r1257 = pn_int(1LL); pn_add(_l1257, _r1257); });
    }
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1258 = pv_k; PVal _r1258 = pn_str("Field"); pn_bool(pn_eq(_l1258, _r1258)); }))) {
    (void)(pf_check_expr(pv_c, pn_get(pv_e, pn_str("obj"))));
    { PVal _rv = pn_str("any"); return _rv; }
  }
  { PVal _rv = pn_str("any"); return _rv; }
  return pn_null();
}

static PVal pf_c_escape(PVal pv_text) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1259 = pv_i; PVal _r1259 = pn_len(pv_text); pn_bool(pn_cmp(_l1259, _r1259) < 0); }))) {
    PVal pv_ch = pn_get(pv_text, pv_i);
    if (pn_truthy(({ PVal _l1260 = pv_ch; PVal _r1260 = pn_str("\\"); pn_bool(pn_eq(_l1260, _r1260)); }))) {
      pv_out = ({ PVal _l1261 = pv_out; PVal _r1261 = pn_str("\\\\"); pn_add(_l1261, _r1261); });
    } else {
      if (pn_truthy(({ PVal _l1262 = pv_ch; PVal _r1262 = pn_str("\""); pn_bool(pn_eq(_l1262, _r1262)); }))) {
        pv_out = ({ PVal _l1263 = pv_out; PVal _r1263 = pn_str("\\\""); pn_add(_l1263, _r1263); });
      } else {
        if (pn_truthy(({ PVal _l1264 = pv_ch; PVal _r1264 = pn_str("\n"); pn_bool(pn_eq(_l1264, _r1264)); }))) {
          pv_out = ({ PVal _l1265 = pv_out; PVal _r1265 = pn_str("\\n"); pn_add(_l1265, _r1265); });
        } else {
          if (pn_truthy(({ PVal _l1266 = pv_ch; PVal _r1266 = pn_str("\r"); pn_bool(pn_eq(_l1266, _r1266)); }))) {
            pv_out = ({ PVal _l1267 = pv_out; PVal _r1267 = pn_str("\\r"); pn_add(_l1267, _r1267); });
          } else {
            if (pn_truthy(({ PVal _l1268 = pv_ch; PVal _r1268 = pn_str("\t"); pn_bool(pn_eq(_l1268, _r1268)); }))) {
              pv_out = ({ PVal _l1269 = pv_out; PVal _r1269 = pn_str("\\t"); pn_add(_l1269, _r1269); });
            } else {
              pv_out = ({ PVal _l1270 = pv_out; PVal _r1270 = pv_ch; pn_add(_l1270, _r1270); });
            }
          }
        }
      }
    }
    pv_i = ({ PVal _l1271 = pv_i; PVal _r1271 = pn_int(1LL); pn_add(_l1271, _r1271); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_c_type(PVal pv_ty) {
  if (pn_truthy(({ PVal _l1272 = pv_ty; PVal _r1272 = pn_str("int"); pn_bool(pn_eq(_l1272, _r1272)); }))) {
    { PVal _rv = pn_str("long long"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1273 = pv_ty; PVal _r1273 = pn_str("float"); pn_bool(pn_eq(_l1273, _r1273)); }))) {
    { PVal _rv = pn_str("double"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1274 = pv_ty; PVal _r1274 = pn_str("bool"); pn_bool(pn_eq(_l1274, _r1274)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1275 = pv_ty; PVal _r1275 = pn_str("string"); pn_bool(pn_eq(_l1275, _r1275)); }))) {
    { PVal _rv = pn_str("const char*"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1276 = pv_ty; PVal _r1276 = pn_str("array"); pn_bool(pn_eq(_l1276, _r1276)); }))) {
    { PVal _rv = pn_str("PanoArr"); return _rv; }
  }
  { PVal _rv = pn_str("long long"); return _rv; }
  return pn_null();
}

static PVal pf_infer_type(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1277 = pv_k; PVal _r1277 = pn_str("Int"); pn_bool(pn_eq(_l1277, _r1277)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1278 = pv_k; PVal _r1278 = pn_str("Float"); pn_bool(pn_eq(_l1278, _r1278)); }))) {
    { PVal _rv = pn_str("float"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1279 = pv_k; PVal _r1279 = pn_str("Bool"); pn_bool(pn_eq(_l1279, _r1279)); }))) {
    { PVal _rv = pn_str("bool"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1280 = pv_k; PVal _r1280 = pn_str("Str"); pn_bool(pn_eq(_l1280, _r1280)); }))) {
    { PVal _rv = pn_str("string"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1281 = pv_k; PVal _r1281 = pn_str("Array"); pn_bool(pn_eq(_l1281, _r1281)); }))) {
    { PVal _rv = pn_str("array"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1282 = pv_k; PVal _r1282 = pn_str("Ident"); pn_bool(pn_eq(_l1282, _r1282)); }))) {
    if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("vars")), pn_get(pv_e, pn_str("name"))))) {
      { PVal _rv = pn_get(pn_get(pv_state, pn_str("vars")), pn_get(pv_e, pn_str("name"))); return _rv; }
    }
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1283 = pv_k; PVal _r1283 = pn_str("Un"); pn_bool(pn_eq(_l1283, _r1283)); }))) {
    if (pn_truthy(({ PVal _l1284 = pn_get(pv_e, pn_str("op")); PVal _r1284 = pn_str("not"); pn_bool(pn_eq(_l1284, _r1284)); }))) {
      { PVal _rv = pn_str("bool"); return _rv; }
    }
    { PVal _rv = pf_infer_type(pv_state, pn_get(pv_e, pn_str("e"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l1285 = pv_k; PVal _r1285 = pn_str("Bin"); pn_bool(pn_eq(_l1285, _r1285)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _o1286 = ({ PVal _o1287 = ({ PVal _o1288 = ({ PVal _o1289 = ({ PVal _o1290 = ({ PVal _o1291 = ({ PVal _o1292 = ({ PVal _l1293 = pv_op; PVal _r1293 = pn_str("=="); pn_bool(pn_eq(_l1293, _r1293)); }); pn_truthy(_o1292) ? _o1292 : (({ PVal _l1294 = pv_op; PVal _r1294 = pn_str("!="); pn_bool(pn_eq(_l1294, _r1294)); })); }); pn_truthy(_o1291) ? _o1291 : (({ PVal _l1295 = pv_op; PVal _r1295 = pn_str("<"); pn_bool(pn_eq(_l1295, _r1295)); })); }); pn_truthy(_o1290) ? _o1290 : (({ PVal _l1296 = pv_op; PVal _r1296 = pn_str("<="); pn_bool(pn_eq(_l1296, _r1296)); })); }); pn_truthy(_o1289) ? _o1289 : (({ PVal _l1297 = pv_op; PVal _r1297 = pn_str(">"); pn_bool(pn_eq(_l1297, _r1297)); })); }); pn_truthy(_o1288) ? _o1288 : (({ PVal _l1298 = pv_op; PVal _r1298 = pn_str(">="); pn_bool(pn_eq(_l1298, _r1298)); })); }); pn_truthy(_o1287) ? _o1287 : (({ PVal _l1299 = pv_op; PVal _r1299 = pn_str("and"); pn_bool(pn_eq(_l1299, _r1299)); })); }); pn_truthy(_o1286) ? _o1286 : (({ PVal _l1300 = pv_op; PVal _r1300 = pn_str("or"); pn_bool(pn_eq(_l1300, _r1300)); })); }))) {
      { PVal _rv = pn_str("bool"); return _rv; }
    }
    PVal pv_lt = pf_infer_type(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rt = pf_infer_type(pv_state, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _a1301 = ({ PVal _l1302 = pv_op; PVal _r1302 = pn_str("+"); pn_bool(pn_eq(_l1302, _r1302)); }); pn_truthy(_a1301) ? (({ PVal _o1303 = ({ PVal _l1304 = pv_lt; PVal _r1304 = pn_str("string"); pn_bool(pn_eq(_l1304, _r1304)); }); pn_truthy(_o1303) ? _o1303 : (({ PVal _l1305 = pv_rt; PVal _r1305 = pn_str("string"); pn_bool(pn_eq(_l1305, _r1305)); })); })) : _a1301; }))) {
      { PVal _rv = pn_str("string"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1306 = ({ PVal _l1307 = pv_lt; PVal _r1307 = pn_str("float"); pn_bool(pn_eq(_l1307, _r1307)); }); pn_truthy(_o1306) ? _o1306 : (({ PVal _l1308 = pv_rt; PVal _r1308 = pn_str("float"); pn_bool(pn_eq(_l1308, _r1308)); })); }))) {
      { PVal _rv = pn_str("float"); return _rv; }
    }
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _a1309 = ({ PVal _l1310 = pv_k; PVal _r1310 = pn_str("Call"); pn_bool(pn_eq(_l1310, _r1310)); }); pn_truthy(_a1309) ? (({ PVal _l1311 = pn_get(pn_get(pv_e, pn_str("callee")), pn_str("k")); PVal _r1311 = pn_str("Ident"); pn_bool(pn_eq(_l1311, _r1311)); })) : _a1309; }))) {
    PVal pv_name = pn_get(pn_get(pv_e, pn_str("callee")), pn_str("name"));
    if (pn_truthy(({ PVal _o1312 = ({ PVal _l1313 = pv_name; PVal _r1313 = pn_str("len"); pn_bool(pn_eq(_l1313, _r1313)); }); pn_truthy(_o1312) ? _o1312 : (({ PVal _l1314 = pv_name; PVal _r1314 = pn_str("int"); pn_bool(pn_eq(_l1314, _r1314)); })); }))) {
      { PVal _rv = pn_str("int"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1315 = pv_name; PVal _r1315 = pn_str("float"); pn_bool(pn_eq(_l1315, _r1315)); }))) {
      { PVal _rv = pn_str("float"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1316 = pv_name; PVal _r1316 = pn_str("str"); pn_bool(pn_eq(_l1316, _r1316)); }))) {
      { PVal _rv = pn_str("string"); return _rv; }
    }
    if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("fn_rets")), pv_name))) {
      { PVal _rv = pn_get(pn_get(pv_state, pn_str("fn_rets")), pv_name); return _rv; }
    }
  }
  if (pn_truthy(({ PVal _l1317 = pv_k; PVal _r1317 = pn_str("Index"); pn_bool(pn_eq(_l1317, _r1317)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  { PVal _rv = pn_str("int"); return _rv; }
  return pn_null();
}

static PVal pf_emit_print(PVal pv_state, PVal pv_args) {
  if (pn_truthy(({ PVal _l1318 = pn_len(pv_args); PVal _r1318 = pn_int(0LL); pn_bool(pn_eq(_l1318, _r1318)); }))) {
    pn_set(pv_state, pn_str("need_puts"), pn_bool(1));
    { PVal _rv = pn_str("puts(\"\")"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1319 = pn_len(pv_args); PVal _r1319 = pn_int(1LL); pn_bool(pn_eq(_l1319, _r1319)); }))) {
    PVal pv_a = pn_get(pv_args, pn_int(0LL));
    PVal pv_ty = pf_infer_type(pv_state, pv_a);
    PVal pv_code = pf_emit_expr(pv_state, pv_a);
    if (pn_truthy(({ PVal _l1320 = pv_ty; PVal _r1320 = pn_str("string"); pn_bool(pn_eq(_l1320, _r1320)); }))) {
      pn_set(pv_state, pn_str("need_puts"), pn_bool(1));
      { PVal _rv = ({ PVal _l1321 = ({ PVal _l1322 = pn_str("puts("); PVal _r1322 = pv_code; pn_add(_l1322, _r1322); }); PVal _r1321 = pn_str(")"); pn_add(_l1321, _r1321); }); return _rv; }
    }
    pn_set(pv_state, pn_str("need_printf"), pn_bool(1));
    if (pn_truthy(({ PVal _l1323 = pv_ty; PVal _r1323 = pn_str("float"); pn_bool(pn_eq(_l1323, _r1323)); }))) {
      { PVal _rv = ({ PVal _l1324 = ({ PVal _l1325 = pn_str("printf(\"%g\\n\", (double)("); PVal _r1325 = pv_code; pn_add(_l1325, _r1325); }); PVal _r1324 = pn_str("))"); pn_add(_l1324, _r1324); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l1326 = pv_ty; PVal _r1326 = pn_str("bool"); pn_bool(pn_eq(_l1326, _r1326)); }))) {
      { PVal _rv = ({ PVal _l1327 = ({ PVal _l1328 = pn_str("puts(("); PVal _r1328 = pv_code; pn_add(_l1328, _r1328); }); PVal _r1327 = pn_str(") ? \"true\" : \"false\")"); pn_add(_l1327, _r1327); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l1329 = ({ PVal _l1330 = pn_str("printf(\"%lld\\n\", (long long)("); PVal _r1330 = pv_code; pn_add(_l1330, _r1330); }); PVal _r1329 = pn_str("))"); pn_add(_l1329, _r1329); }); return _rv; }
  }
  pn_set(pv_state, pn_str("need_printf"), pn_bool(1));
  PVal pv_fmt = pn_str("");
  PVal pv_vals = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1331 = pv_i; PVal _r1331 = pn_len(pv_args); pn_bool(pn_cmp(_l1331, _r1331) < 0); }))) {
    if (pn_truthy(({ PVal _l1332 = pv_i; PVal _r1332 = pn_int(0LL); pn_bool(pn_cmp(_l1332, _r1332) > 0); }))) {
      pv_fmt = ({ PVal _l1333 = pv_fmt; PVal _r1333 = pn_str(" "); pn_add(_l1333, _r1333); });
    }
    PVal pv_a = pn_get(pv_args, pv_i);
    PVal pv_ty = pf_infer_type(pv_state, pv_a);
    PVal pv_code = pf_emit_expr(pv_state, pv_a);
    if (pn_truthy(({ PVal _l1334 = pv_ty; PVal _r1334 = pn_str("string"); pn_bool(pn_eq(_l1334, _r1334)); }))) {
      pv_fmt = ({ PVal _l1335 = pv_fmt; PVal _r1335 = pn_str("%s"); pn_add(_l1335, _r1335); });
      (void)(pn_list_push(pv_vals, pv_code));
    } else {
      if (pn_truthy(({ PVal _l1336 = pv_ty; PVal _r1336 = pn_str("float"); pn_bool(pn_eq(_l1336, _r1336)); }))) {
        pv_fmt = ({ PVal _l1337 = pv_fmt; PVal _r1337 = pn_str("%g"); pn_add(_l1337, _r1337); });
        (void)(pn_list_push(pv_vals, ({ PVal _l1338 = ({ PVal _l1339 = pn_str("(double)("); PVal _r1339 = pv_code; pn_add(_l1339, _r1339); }); PVal _r1338 = pn_str(")"); pn_add(_l1338, _r1338); })));
      } else {
        if (pn_truthy(({ PVal _l1340 = pv_ty; PVal _r1340 = pn_str("bool"); pn_bool(pn_eq(_l1340, _r1340)); }))) {
          pv_fmt = ({ PVal _l1341 = pv_fmt; PVal _r1341 = pn_str("%s"); pn_add(_l1341, _r1341); });
          (void)(pn_list_push(pv_vals, ({ PVal _l1342 = ({ PVal _l1343 = pn_str("("); PVal _r1343 = pv_code; pn_add(_l1343, _r1343); }); PVal _r1342 = pn_str(") ? \"true\" : \"false\""); pn_add(_l1342, _r1342); })));
        } else {
          pv_fmt = ({ PVal _l1344 = pv_fmt; PVal _r1344 = pn_str("%lld"); pn_add(_l1344, _r1344); });
          (void)(pn_list_push(pv_vals, ({ PVal _l1345 = ({ PVal _l1346 = pn_str("(long long)("); PVal _r1346 = pv_code; pn_add(_l1346, _r1346); }); PVal _r1345 = pn_str(")"); pn_add(_l1345, _r1345); })));
        }
      }
    }
    pv_i = ({ PVal _l1347 = pv_i; PVal _r1347 = pn_int(1LL); pn_add(_l1347, _r1347); });
  }
  { PVal _rv = ({ PVal _l1348 = ({ PVal _l1349 = ({ PVal _l1350 = ({ PVal _l1351 = pn_str("printf(\""); PVal _r1351 = pv_fmt; pn_add(_l1351, _r1351); }); PVal _r1350 = pn_str("\\n\", "); pn_add(_l1350, _r1350); }); PVal _r1349 = pn_join(pv_vals, pn_str(", ")); pn_add(_l1349, _r1349); }); PVal _r1348 = pn_str(")"); pn_add(_l1348, _r1348); }); return _rv; }
  return pn_null();
}

static PVal pf_emit_expr(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1352 = pv_k; PVal _r1352 = pn_str("Int"); pn_bool(pn_eq(_l1352, _r1352)); }))) {
    { PVal _rv = ({ PVal _l1353 = pn_to_str(pn_get(pv_e, pn_str("v"))); PVal _r1353 = pn_str("LL"); pn_add(_l1353, _r1353); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1354 = pv_k; PVal _r1354 = pn_str("Float"); pn_bool(pn_eq(_l1354, _r1354)); }))) {
    PVal pv_fs = pn_to_str(pn_get(pv_e, pn_str("v")));
    if (pn_truthy(({ PVal _a1355 = ({ PVal _a1356 = ({ PVal _l1357 = pn_index_of(pv_fs, pn_str(".")); PVal _r1357 = pn_int(0LL); pn_bool(pn_cmp(_l1357, _r1357) < 0); }); pn_truthy(_a1356) ? (({ PVal _l1358 = pn_index_of(pv_fs, pn_str("e")); PVal _r1358 = pn_int(0LL); pn_bool(pn_cmp(_l1358, _r1358) < 0); })) : _a1356; }); pn_truthy(_a1355) ? (({ PVal _l1359 = pn_index_of(pv_fs, pn_str("E")); PVal _r1359 = pn_int(0LL); pn_bool(pn_cmp(_l1359, _r1359) < 0); })) : _a1355; }))) {
      pv_fs = ({ PVal _l1360 = pv_fs; PVal _r1360 = pn_str(".0"); pn_add(_l1360, _r1360); });
    }
    { PVal _rv = pv_fs; return _rv; }
  }
  if (pn_truthy(({ PVal _l1361 = pv_k; PVal _r1361 = pn_str("Bool"); pn_bool(pn_eq(_l1361, _r1361)); }))) {
    if (pn_truthy(pn_get(pv_e, pn_str("v")))) {
      { PVal _rv = pn_str("1"); return _rv; }
    }
    { PVal _rv = pn_str("0"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1362 = pv_k; PVal _r1362 = pn_str("Null"); pn_bool(pn_eq(_l1362, _r1362)); }))) {
    { PVal _rv = pn_str("0LL"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1363 = pv_k; PVal _r1363 = pn_str("Str"); pn_bool(pn_eq(_l1363, _r1363)); }))) {
    { PVal _rv = ({ PVal _l1364 = ({ PVal _l1365 = pn_str("\""); PVal _r1365 = pf_c_escape(pn_get(pv_e, pn_str("v"))); pn_add(_l1365, _r1365); }); PVal _r1364 = pn_str("\""); pn_add(_l1364, _r1364); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1366 = pv_k; PVal _r1366 = pn_str("Ident"); pn_bool(pn_eq(_l1366, _r1366)); }))) {
    { PVal _rv = pn_get(pv_e, pn_str("name")); return _rv; }
  }
  if (pn_truthy(({ PVal _l1367 = pv_k; PVal _r1367 = pn_str("Array"); pn_bool(pn_eq(_l1367, _r1367)); }))) {
    pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
    PVal pv_items = pn_get(pv_e, pn_str("items"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1368 = pv_i; PVal _r1368 = pn_len(pv_items); pn_bool(pn_cmp(_l1368, _r1368) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_emit_expr(pv_state, pn_get(pv_items, pv_i))));
      pv_i = ({ PVal _l1369 = pv_i; PVal _r1369 = pn_int(1LL); pn_add(_l1369, _r1369); });
    }
    if (pn_truthy(({ PVal _l1370 = pn_len(pv_parts); PVal _r1370 = pn_int(0LL); pn_bool(pn_eq(_l1370, _r1370)); }))) {
      { PVal _rv = pn_str("pano_arr_new(0)"); return _rv; }
    }
    { PVal _rv = ({ PVal _l1371 = ({ PVal _l1372 = ({ PVal _l1373 = ({ PVal _l1374 = pn_str("pano_arr_of("); PVal _r1374 = pn_to_str(pn_len(pv_parts)); pn_add(_l1374, _r1374); }); PVal _r1373 = pn_str(", (long long[]){"); pn_add(_l1373, _r1373); }); PVal _r1372 = pn_join(pv_parts, pn_str(", ")); pn_add(_l1372, _r1372); }); PVal _r1371 = pn_str("})"); pn_add(_l1371, _r1371); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1375 = pv_k; PVal _r1375 = pn_str("Index"); pn_bool(pn_eq(_l1375, _r1375)); }))) {
    pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
    { PVal _rv = ({ PVal _l1376 = ({ PVal _l1377 = ({ PVal _l1378 = ({ PVal _l1379 = pn_str("("); PVal _r1379 = pf_emit_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l1379, _r1379); }); PVal _r1378 = pn_str(".data["); pn_add(_l1378, _r1378); }); PVal _r1377 = pf_emit_expr(pv_state, pn_get(pv_e, pn_str("idx"))); pn_add(_l1377, _r1377); }); PVal _r1376 = pn_str("])"); pn_add(_l1376, _r1376); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1380 = pv_k; PVal _r1380 = pn_str("Un"); pn_bool(pn_eq(_l1380, _r1380)); }))) {
    if (pn_truthy(({ PVal _l1381 = pn_get(pv_e, pn_str("op")); PVal _r1381 = pn_str("not"); pn_bool(pn_eq(_l1381, _r1381)); }))) {
      { PVal _rv = ({ PVal _l1382 = ({ PVal _l1383 = pn_str("(!"); PVal _r1383 = pf_emit_expr(pv_state, pn_get(pv_e, pn_str("e"))); pn_add(_l1383, _r1383); }); PVal _r1382 = pn_str(")"); pn_add(_l1382, _r1382); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l1384 = ({ PVal _l1385 = pn_str("(-"); PVal _r1385 = pf_emit_expr(pv_state, pn_get(pv_e, pn_str("e"))); pn_add(_l1385, _r1385); }); PVal _r1384 = pn_str(")"); pn_add(_l1384, _r1384); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1386 = pv_k; PVal _r1386 = pn_str("Bin"); pn_bool(pn_eq(_l1386, _r1386)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    PVal pv_lt = pf_infer_type(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rt = pf_infer_type(pv_state, pn_get(pv_e, pn_str("r")));
    PVal pv_lc = pf_emit_expr(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rc = pf_emit_expr(pv_state, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _a1387 = ({ PVal _l1388 = pv_lt; PVal _r1388 = pn_str("string"); pn_bool(pn_eq(_l1388, _r1388)); }); pn_truthy(_a1387) ? (({ PVal _l1389 = pv_rt; PVal _r1389 = pn_str("string"); pn_bool(pn_eq(_l1389, _r1389)); })) : _a1387; }))) {
      if (pn_truthy(({ PVal _l1390 = pv_op; PVal _r1390 = pn_str("+"); pn_bool(pn_eq(_l1390, _r1390)); }))) {
        pn_set(pv_state, pn_str("need_strcat"), pn_bool(1));
        { PVal _rv = ({ PVal _l1391 = ({ PVal _l1392 = ({ PVal _l1393 = ({ PVal _l1394 = pn_str("pano_str_cat("); PVal _r1394 = pv_lc; pn_add(_l1394, _r1394); }); PVal _r1393 = pn_str(", "); pn_add(_l1393, _r1393); }); PVal _r1392 = pv_rc; pn_add(_l1392, _r1392); }); PVal _r1391 = pn_str(")"); pn_add(_l1391, _r1391); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1395 = pv_op; PVal _r1395 = pn_str("=="); pn_bool(pn_eq(_l1395, _r1395)); }))) {
        pn_set(pv_state, pn_str("need_strcmp"), pn_bool(1));
        { PVal _rv = ({ PVal _l1396 = ({ PVal _l1397 = ({ PVal _l1398 = ({ PVal _l1399 = pn_str("(strcmp("); PVal _r1399 = pv_lc; pn_add(_l1399, _r1399); }); PVal _r1398 = pn_str(", "); pn_add(_l1398, _r1398); }); PVal _r1397 = pv_rc; pn_add(_l1397, _r1397); }); PVal _r1396 = pn_str(") == 0)"); pn_add(_l1396, _r1396); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1400 = pv_op; PVal _r1400 = pn_str("!="); pn_bool(pn_eq(_l1400, _r1400)); }))) {
        pn_set(pv_state, pn_str("need_strcmp"), pn_bool(1));
        { PVal _rv = ({ PVal _l1401 = ({ PVal _l1402 = ({ PVal _l1403 = ({ PVal _l1404 = pn_str("(strcmp("); PVal _r1404 = pv_lc; pn_add(_l1404, _r1404); }); PVal _r1403 = pn_str(", "); pn_add(_l1403, _r1403); }); PVal _r1402 = pv_rc; pn_add(_l1402, _r1402); }); PVal _r1401 = pn_str(") != 0)"); pn_add(_l1401, _r1401); }); return _rv; }
      }
    }
    if (pn_truthy(({ PVal _a1405 = ({ PVal _a1406 = ({ PVal _o1407 = ({ PVal _l1408 = pv_op; PVal _r1408 = pn_str("/"); pn_bool(pn_eq(_l1408, _r1408)); }); pn_truthy(_o1407) ? _o1407 : (({ PVal _l1409 = pv_op; PVal _r1409 = pn_str("div"); pn_bool(pn_eq(_l1409, _r1409)); })); }); pn_truthy(_a1406) ? (({ PVal _l1410 = pv_lt; PVal _r1410 = pn_str("int"); pn_bool(pn_eq(_l1410, _r1410)); })) : _a1406; }); pn_truthy(_a1405) ? (({ PVal _l1411 = pv_rt; PVal _r1411 = pn_str("int"); pn_bool(pn_eq(_l1411, _r1411)); })) : _a1405; }))) {
      pn_set(pv_state, pn_str("need_idiv"), pn_bool(1));
      pn_set(pv_state, pn_str("need_exit"), pn_bool(1));
      { PVal _rv = ({ PVal _l1412 = ({ PVal _l1413 = ({ PVal _l1414 = ({ PVal _l1415 = pn_str("pano_idiv("); PVal _r1415 = pv_lc; pn_add(_l1415, _r1415); }); PVal _r1414 = pn_str(", "); pn_add(_l1414, _r1414); }); PVal _r1413 = pv_rc; pn_add(_l1413, _r1413); }); PVal _r1412 = pn_str(")"); pn_add(_l1412, _r1412); }); return _rv; }
    }
    if (pn_truthy(({ PVal _a1416 = ({ PVal _a1417 = ({ PVal _l1418 = pv_op; PVal _r1418 = pn_str("%"); pn_bool(pn_eq(_l1418, _r1418)); }); pn_truthy(_a1417) ? (({ PVal _l1419 = pv_lt; PVal _r1419 = pn_str("int"); pn_bool(pn_eq(_l1419, _r1419)); })) : _a1417; }); pn_truthy(_a1416) ? (({ PVal _l1420 = pv_rt; PVal _r1420 = pn_str("int"); pn_bool(pn_eq(_l1420, _r1420)); })) : _a1416; }))) {
      pn_set(pv_state, pn_str("need_imod"), pn_bool(1));
      pn_set(pv_state, pn_str("need_exit"), pn_bool(1));
      { PVal _rv = ({ PVal _l1421 = ({ PVal _l1422 = ({ PVal _l1423 = ({ PVal _l1424 = pn_str("pano_imod("); PVal _r1424 = pv_lc; pn_add(_l1424, _r1424); }); PVal _r1423 = pn_str(", "); pn_add(_l1423, _r1423); }); PVal _r1422 = pv_rc; pn_add(_l1422, _r1422); }); PVal _r1421 = pn_str(")"); pn_add(_l1421, _r1421); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l1425 = pv_op; PVal _r1425 = pn_str("div"); pn_bool(pn_eq(_l1425, _r1425)); }))) {
      pv_op = pn_str("/");
    } else {
      if (pn_truthy(({ PVal _l1426 = pv_op; PVal _r1426 = pn_str("and"); pn_bool(pn_eq(_l1426, _r1426)); }))) {
        pv_op = pn_str("&&");
      } else {
        if (pn_truthy(({ PVal _l1427 = pv_op; PVal _r1427 = pn_str("or"); pn_bool(pn_eq(_l1427, _r1427)); }))) {
          pv_op = pn_str("||");
        }
      }
    }
    { PVal _rv = ({ PVal _l1428 = ({ PVal _l1429 = ({ PVal _l1430 = ({ PVal _l1431 = ({ PVal _l1432 = ({ PVal _l1433 = pn_str("("); PVal _r1433 = pv_lc; pn_add(_l1433, _r1433); }); PVal _r1432 = pn_str(" "); pn_add(_l1432, _r1432); }); PVal _r1431 = pv_op; pn_add(_l1431, _r1431); }); PVal _r1430 = pn_str(" "); pn_add(_l1430, _r1430); }); PVal _r1429 = pv_rc; pn_add(_l1429, _r1429); }); PVal _r1428 = pn_str(")"); pn_add(_l1428, _r1428); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1434 = pv_k; PVal _r1434 = pn_str("Method"); pn_bool(pn_eq(_l1434, _r1434)); }))) {
    PVal pv_obj = pf_emit_expr(pv_state, pn_get(pv_e, pn_str("obj")));
    PVal pv_name = pn_get(pv_e, pn_str("name"));
    if (pn_truthy(({ PVal _l1435 = pv_name; PVal _r1435 = pn_str("push"); pn_bool(pn_eq(_l1435, _r1435)); }))) {
      pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
      { PVal _rv = ({ PVal _l1436 = ({ PVal _l1437 = ({ PVal _l1438 = ({ PVal _l1439 = pn_str("pano_arr_push(&"); PVal _r1439 = pv_obj; pn_add(_l1439, _r1439); }); PVal _r1438 = pn_str(", "); pn_add(_l1438, _r1438); }); PVal _r1437 = pf_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1437, _r1437); }); PVal _r1436 = pn_str(")"); pn_add(_l1436, _r1436); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l1440 = pv_name; PVal _r1440 = pn_str("pop"); pn_bool(pn_eq(_l1440, _r1440)); }))) {
      pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
      { PVal _rv = ({ PVal _l1441 = ({ PVal _l1442 = pn_str("pano_arr_pop(&"); PVal _r1442 = pv_obj; pn_add(_l1442, _r1442); }); PVal _r1441 = pn_str(")"); pn_add(_l1441, _r1441); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l1443 = pv_name; PVal _r1443 = pn_str("len"); pn_bool(pn_eq(_l1443, _r1443)); }))) {
      if (pn_truthy(({ PVal _l1444 = pf_infer_type(pv_state, pn_get(pv_e, pn_str("obj"))); PVal _r1444 = pn_str("string"); pn_bool(pn_eq(_l1444, _r1444)); }))) {
        pn_set(pv_state, pn_str("need_strlen"), pn_bool(1));
        { PVal _rv = ({ PVal _l1445 = ({ PVal _l1446 = pn_str("((long long)strlen("); PVal _r1446 = pv_obj; pn_add(_l1446, _r1446); }); PVal _r1445 = pn_str("))"); pn_add(_l1445, _r1445); }); return _rv; }
      }
      pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
      { PVal _rv = ({ PVal _l1447 = ({ PVal _l1448 = pn_str("("); PVal _r1448 = pv_obj; pn_add(_l1448, _r1448); }); PVal _r1447 = pn_str(".len)"); pn_add(_l1447, _r1447); }); return _rv; }
    }
  }
  if (pn_truthy(({ PVal _l1449 = pv_k; PVal _r1449 = pn_str("Call"); pn_bool(pn_eq(_l1449, _r1449)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    if (pn_truthy(({ PVal _l1450 = pn_get(pv_callee, pn_str("k")); PVal _r1450 = pn_str("Ident"); pn_bool(pn_eq(_l1450, _r1450)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(({ PVal _l1451 = pv_name; PVal _r1451 = pn_str("print"); pn_bool(pn_eq(_l1451, _r1451)); }))) {
        { PVal _rv = pf_emit_print(pv_state, pn_get(pv_e, pn_str("args"))); return _rv; }
      }
      if (pn_truthy(({ PVal _l1452 = pv_name; PVal _r1452 = pn_str("abs"); pn_bool(pn_eq(_l1452, _r1452)); }))) {
        pn_set(pv_state, pn_str("need_llabs"), pn_bool(1));
        { PVal _rv = ({ PVal _l1453 = ({ PVal _l1454 = pn_str("llabs("); PVal _r1454 = pf_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1454, _r1454); }); PVal _r1453 = pn_str(")"); pn_add(_l1453, _r1453); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1455 = pv_name; PVal _r1455 = pn_str("len"); pn_bool(pn_eq(_l1455, _r1455)); }))) {
        PVal pv_ty = pf_infer_type(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)));
        PVal pv_code = pf_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)));
        if (pn_truthy(({ PVal _l1456 = pv_ty; PVal _r1456 = pn_str("string"); pn_bool(pn_eq(_l1456, _r1456)); }))) {
          pn_set(pv_state, pn_str("need_strlen"), pn_bool(1));
          { PVal _rv = ({ PVal _l1457 = ({ PVal _l1458 = pn_str("((long long)strlen("); PVal _r1458 = pv_code; pn_add(_l1458, _r1458); }); PVal _r1457 = pn_str("))"); pn_add(_l1457, _r1457); }); return _rv; }
        }
        pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
        { PVal _rv = ({ PVal _l1459 = ({ PVal _l1460 = pn_str("("); PVal _r1460 = pv_code; pn_add(_l1460, _r1460); }); PVal _r1459 = pn_str(".len)"); pn_add(_l1459, _r1459); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1461 = pv_name; PVal _r1461 = pn_str("int"); pn_bool(pn_eq(_l1461, _r1461)); }))) {
        { PVal _rv = ({ PVal _l1462 = ({ PVal _l1463 = pn_str("((long long)("); PVal _r1463 = pf_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1463, _r1463); }); PVal _r1462 = pn_str("))"); pn_add(_l1462, _r1462); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1464 = pv_name; PVal _r1464 = pn_str("float"); pn_bool(pn_eq(_l1464, _r1464)); }))) {
        { PVal _rv = ({ PVal _l1465 = ({ PVal _l1466 = pn_str("((double)("); PVal _r1466 = pf_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1466, _r1466); }); PVal _r1465 = pn_str("))"); pn_add(_l1465, _r1465); }); return _rv; }
      }
    }
    PVal pv_call_args = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1467 = pv_i; PVal _r1467 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l1467, _r1467) < 0); }))) {
      (void)(pn_list_push(pv_call_args, pf_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pv_i))));
      pv_i = ({ PVal _l1468 = pv_i; PVal _r1468 = pn_int(1LL); pn_add(_l1468, _r1468); });
    }
    { PVal _rv = ({ PVal _l1469 = ({ PVal _l1470 = ({ PVal _l1471 = pf_emit_expr(pv_state, pv_callee); PVal _r1471 = pn_str("("); pn_add(_l1471, _r1471); }); PVal _r1470 = pn_join(pv_call_args, pn_str(", ")); pn_add(_l1470, _r1470); }); PVal _r1469 = pn_str(")"); pn_add(_l1469, _r1469); }); return _rv; }
  }
  { PVal _rv = pn_str("0LL"); return _rv; }
  return pn_null();
}

static PVal pf_emit_stmt(PVal pv_state, PVal pv_s, PVal pv_indent) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l1472 = pv_k; PVal _r1472 = pn_str("Let"); pn_bool(pn_eq(_l1472, _r1472)); }))) {
    PVal pv_ty = pn_get(pv_s, pn_str("ty"));
    if (pn_truthy(({ PVal _o1473 = ({ PVal _l1474 = pv_ty; PVal _r1474 = pn_str(""); pn_bool(pn_eq(_l1474, _r1474)); }); pn_truthy(_o1473) ? _o1473 : (({ PVal _l1475 = pv_ty; PVal _r1475 = pn_str("any"); pn_bool(pn_eq(_l1475, _r1475)); })); }))) {
      pv_ty = pf_infer_type(pv_state, pn_get(pv_s, pn_str("val")));
    }
    pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_s, pn_str("name")), pv_ty);
    { PVal _rv = ({ PVal _l1476 = ({ PVal _l1477 = ({ PVal _l1478 = ({ PVal _l1479 = ({ PVal _l1480 = ({ PVal _l1481 = pv_indent; PVal _r1481 = pf_c_type(pv_ty); pn_add(_l1481, _r1481); }); PVal _r1480 = pn_str(" "); pn_add(_l1480, _r1480); }); PVal _r1479 = pn_get(pv_s, pn_str("name")); pn_add(_l1479, _r1479); }); PVal _r1478 = pn_str(" = "); pn_add(_l1478, _r1478); }); PVal _r1477 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1477, _r1477); }); PVal _r1476 = pn_str(";\n"); pn_add(_l1476, _r1476); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1482 = pv_k; PVal _r1482 = pn_str("Assign"); pn_bool(pn_eq(_l1482, _r1482)); }))) {
    if (pn_truthy(({ PVal _a1483 = ({ PVal _a1484 = ({ PVal _l1485 = pn_get(pv_s, pn_str("op")); PVal _r1485 = pn_str("/="); pn_bool(pn_eq(_l1485, _r1485)); }); pn_truthy(_a1484) ? (({ PVal _l1486 = pn_get(pn_get(pv_s, pn_str("target")), pn_str("k")); PVal _r1486 = pn_str("Ident"); pn_bool(pn_eq(_l1486, _r1486)); })) : _a1484; }); pn_truthy(_a1483) ? (({ PVal _l1487 = pf_infer_type(pv_state, pn_get(pv_s, pn_str("target"))); PVal _r1487 = pn_str("int"); pn_bool(pn_eq(_l1487, _r1487)); })) : _a1483; }))) {
      pn_set(pv_state, pn_str("need_idiv"), pn_bool(1));
      pn_set(pv_state, pn_str("need_exit"), pn_bool(1));
      { PVal _rv = ({ PVal _l1488 = ({ PVal _l1489 = ({ PVal _l1490 = ({ PVal _l1491 = ({ PVal _l1492 = ({ PVal _l1493 = pv_indent; PVal _r1493 = pn_get(pn_get(pv_s, pn_str("target")), pn_str("name")); pn_add(_l1493, _r1493); }); PVal _r1492 = pn_str(" = pano_idiv("); pn_add(_l1492, _r1492); }); PVal _r1491 = pn_get(pn_get(pv_s, pn_str("target")), pn_str("name")); pn_add(_l1491, _r1491); }); PVal _r1490 = pn_str(", "); pn_add(_l1490, _r1490); }); PVal _r1489 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1489, _r1489); }); PVal _r1488 = pn_str(");\n"); pn_add(_l1488, _r1488); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l1494 = ({ PVal _l1495 = ({ PVal _l1496 = ({ PVal _l1497 = ({ PVal _l1498 = ({ PVal _l1499 = pv_indent; PVal _r1499 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("target"))); pn_add(_l1499, _r1499); }); PVal _r1498 = pn_str(" "); pn_add(_l1498, _r1498); }); PVal _r1497 = pn_get(pv_s, pn_str("op")); pn_add(_l1497, _r1497); }); PVal _r1496 = pn_str(" "); pn_add(_l1496, _r1496); }); PVal _r1495 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1495, _r1495); }); PVal _r1494 = pn_str(";\n"); pn_add(_l1494, _r1494); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1500 = pv_k; PVal _r1500 = pn_str("Return"); pn_bool(pn_eq(_l1500, _r1500)); }))) {
    if (pn_truthy(({ PVal _l1501 = pn_get(pv_s, pn_str("val")); PVal _r1501 = pn_null(); pn_bool(pn_eq(_l1501, _r1501)); }))) {
      { PVal _rv = ({ PVal _l1502 = pv_indent; PVal _r1502 = pn_str("return 0;\n"); pn_add(_l1502, _r1502); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l1503 = ({ PVal _l1504 = ({ PVal _l1505 = pv_indent; PVal _r1505 = pn_str("return "); pn_add(_l1505, _r1505); }); PVal _r1504 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1504, _r1504); }); PVal _r1503 = pn_str(";\n"); pn_add(_l1503, _r1503); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1506 = pv_k; PVal _r1506 = pn_str("Break"); pn_bool(pn_eq(_l1506, _r1506)); }))) {
    { PVal _rv = ({ PVal _l1507 = pv_indent; PVal _r1507 = pn_str("break;\n"); pn_add(_l1507, _r1507); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1508 = pv_k; PVal _r1508 = pn_str("Continue"); pn_bool(pn_eq(_l1508, _r1508)); }))) {
    { PVal _rv = ({ PVal _l1509 = pv_indent; PVal _r1509 = pn_str("continue;\n"); pn_add(_l1509, _r1509); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1510 = pv_k; PVal _r1510 = pn_str("Assert"); pn_bool(pn_eq(_l1510, _r1510)); }))) {
    pn_set(pv_state, pn_str("need_puts"), pn_bool(1));
    pn_set(pv_state, pn_str("need_exit"), pn_bool(1));
    { PVal _rv = ({ PVal _l1511 = ({ PVal _l1512 = ({ PVal _l1513 = pv_indent; PVal _r1513 = pn_str("if (!("); pn_add(_l1513, _r1513); }); PVal _r1512 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1512, _r1512); }); PVal _r1511 = pn_str(")) { puts(\"assertion failed\"); exit(1); }\n"); pn_add(_l1511, _r1511); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1514 = pv_k; PVal _r1514 = pn_str("If"); pn_bool(pn_eq(_l1514, _r1514)); }))) {
    PVal pv_out = ({ PVal _l1515 = ({ PVal _l1516 = ({ PVal _l1517 = pv_indent; PVal _r1517 = pn_str("if ("); pn_add(_l1517, _r1517); }); PVal _r1516 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l1516, _r1516); }); PVal _r1515 = pn_str(") {\n"); pn_add(_l1515, _r1515); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1518 = pv_i; PVal _r1518 = pn_len(pn_get(pv_s, pn_str("then"))); pn_bool(pn_cmp(_l1518, _r1518) < 0); }))) {
      pv_out = ({ PVal _l1519 = pv_out; PVal _r1519 = pf_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("then")), pv_i), ({ PVal _l1520 = pv_indent; PVal _r1520 = pn_str("  "); pn_add(_l1520, _r1520); })); pn_add(_l1519, _r1519); });
      pv_i = ({ PVal _l1521 = pv_i; PVal _r1521 = pn_int(1LL); pn_add(_l1521, _r1521); });
    }
    pv_out = ({ PVal _l1522 = ({ PVal _l1523 = pv_out; PVal _r1523 = pv_indent; pn_add(_l1523, _r1523); }); PVal _r1522 = pn_str("}"); pn_add(_l1522, _r1522); });
    if (pn_truthy(({ PVal _l1524 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r1524 = pn_int(0LL); pn_bool(pn_cmp(_l1524, _r1524) > 0); }))) {
      pv_out = ({ PVal _l1525 = pv_out; PVal _r1525 = pn_str(" else {\n"); pn_add(_l1525, _r1525); });
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l1526 = pv_j; PVal _r1526 = pn_len(pn_get(pv_s, pn_str("else"))); pn_bool(pn_cmp(_l1526, _r1526) < 0); }))) {
        pv_out = ({ PVal _l1527 = pv_out; PVal _r1527 = pf_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("else")), pv_j), ({ PVal _l1528 = pv_indent; PVal _r1528 = pn_str("  "); pn_add(_l1528, _r1528); })); pn_add(_l1527, _r1527); });
        pv_j = ({ PVal _l1529 = pv_j; PVal _r1529 = pn_int(1LL); pn_add(_l1529, _r1529); });
      }
      pv_out = ({ PVal _l1530 = ({ PVal _l1531 = pv_out; PVal _r1531 = pv_indent; pn_add(_l1531, _r1531); }); PVal _r1530 = pn_str("}"); pn_add(_l1530, _r1530); });
    }
    { PVal _rv = ({ PVal _l1532 = pv_out; PVal _r1532 = pn_str("\n"); pn_add(_l1532, _r1532); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1533 = pv_k; PVal _r1533 = pn_str("While"); pn_bool(pn_eq(_l1533, _r1533)); }))) {
    PVal pv_out = ({ PVal _l1534 = ({ PVal _l1535 = ({ PVal _l1536 = pv_indent; PVal _r1536 = pn_str("while ("); pn_add(_l1536, _r1536); }); PVal _r1535 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l1535, _r1535); }); PVal _r1534 = pn_str(") {\n"); pn_add(_l1534, _r1534); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1537 = pv_i; PVal _r1537 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1537, _r1537) < 0); }))) {
      pv_out = ({ PVal _l1538 = pv_out; PVal _r1538 = pf_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l1539 = pv_indent; PVal _r1539 = pn_str("  "); pn_add(_l1539, _r1539); })); pn_add(_l1538, _r1538); });
      pv_i = ({ PVal _l1540 = pv_i; PVal _r1540 = pn_int(1LL); pn_add(_l1540, _r1540); });
    }
    { PVal _rv = ({ PVal _l1541 = ({ PVal _l1542 = pv_out; PVal _r1542 = pv_indent; pn_add(_l1542, _r1542); }); PVal _r1541 = pn_str("}\n"); pn_add(_l1541, _r1541); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1543 = pv_k; PVal _r1543 = pn_str("For"); pn_bool(pn_eq(_l1543, _r1543)); }))) {
    PVal pv_it = pn_get(pv_s, pn_str("iter"));
    if (pn_truthy(({ PVal _a1544 = ({ PVal _a1545 = ({ PVal _l1546 = pn_get(pv_it, pn_str("k")); PVal _r1546 = pn_str("Call"); pn_bool(pn_eq(_l1546, _r1546)); }); pn_truthy(_a1545) ? (({ PVal _l1547 = pn_get(pn_get(pv_it, pn_str("callee")), pn_str("k")); PVal _r1547 = pn_str("Ident"); pn_bool(pn_eq(_l1547, _r1547)); })) : _a1545; }); pn_truthy(_a1544) ? (({ PVal _l1548 = pn_get(pn_get(pv_it, pn_str("callee")), pn_str("name")); PVal _r1548 = pn_str("range"); pn_bool(pn_eq(_l1548, _r1548)); })) : _a1544; }))) {
      PVal pv_start = pn_str("0LL");
      PVal pv_stop = pn_str("0LL");
      if (pn_truthy(({ PVal _l1549 = pn_len(pn_get(pv_it, pn_str("args"))); PVal _r1549 = pn_int(1LL); pn_bool(pn_eq(_l1549, _r1549)); }))) {
        pv_stop = pf_emit_expr(pv_state, pn_get(pn_get(pv_it, pn_str("args")), pn_int(0LL)));
      } else {
        if (pn_truthy(({ PVal _l1550 = pn_len(pn_get(pv_it, pn_str("args"))); PVal _r1550 = pn_int(2LL); pn_bool(pn_cmp(_l1550, _r1550) >= 0); }))) {
          pv_start = pf_emit_expr(pv_state, pn_get(pn_get(pv_it, pn_str("args")), pn_int(0LL)));
          pv_stop = pf_emit_expr(pv_state, pn_get(pn_get(pv_it, pn_str("args")), pn_int(1LL)));
        }
      }
      pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_s, pn_str("var")), pn_str("int"));
      PVal pv_out = ({ PVal _l1551 = ({ PVal _l1552 = ({ PVal _l1553 = ({ PVal _l1554 = ({ PVal _l1555 = ({ PVal _l1556 = ({ PVal _l1557 = ({ PVal _l1558 = ({ PVal _l1559 = ({ PVal _l1560 = ({ PVal _l1561 = pv_indent; PVal _r1561 = pn_str("for (long long "); pn_add(_l1561, _r1561); }); PVal _r1560 = pn_get(pv_s, pn_str("var")); pn_add(_l1560, _r1560); }); PVal _r1559 = pn_str(" = "); pn_add(_l1559, _r1559); }); PVal _r1558 = pv_start; pn_add(_l1558, _r1558); }); PVal _r1557 = pn_str("; "); pn_add(_l1557, _r1557); }); PVal _r1556 = pn_get(pv_s, pn_str("var")); pn_add(_l1556, _r1556); }); PVal _r1555 = pn_str(" < "); pn_add(_l1555, _r1555); }); PVal _r1554 = pv_stop; pn_add(_l1554, _r1554); }); PVal _r1553 = pn_str("; "); pn_add(_l1553, _r1553); }); PVal _r1552 = pn_get(pv_s, pn_str("var")); pn_add(_l1552, _r1552); }); PVal _r1551 = pn_str("++) {\n"); pn_add(_l1551, _r1551); });
      PVal pv_i = pn_int(0LL);
      while (pn_truthy(({ PVal _l1562 = pv_i; PVal _r1562 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1562, _r1562) < 0); }))) {
        pv_out = ({ PVal _l1563 = pv_out; PVal _r1563 = pf_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l1564 = pv_indent; PVal _r1564 = pn_str("  "); pn_add(_l1564, _r1564); })); pn_add(_l1563, _r1563); });
        pv_i = ({ PVal _l1565 = pv_i; PVal _r1565 = pn_int(1LL); pn_add(_l1565, _r1565); });
      }
      { PVal _rv = ({ PVal _l1566 = ({ PVal _l1567 = pv_out; PVal _r1567 = pv_indent; pn_add(_l1567, _r1567); }); PVal _r1566 = pn_str("}\n"); pn_add(_l1566, _r1566); }); return _rv; }
    }
    pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
    pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_s, pn_str("var")), pn_str("int"));
    PVal pv_arr_expr = pf_emit_expr(pv_state, pv_it);
    PVal pv_out = ({ PVal _l1568 = ({ PVal _l1569 = ({ PVal _l1570 = ({ PVal _l1571 = ({ PVal _l1572 = pv_indent; PVal _r1572 = pn_str("{ PanoArr _arr = "); pn_add(_l1572, _r1572); }); PVal _r1571 = pv_arr_expr; pn_add(_l1571, _r1571); }); PVal _r1570 = pn_str("; for (long long _i = 0; _i < _arr.len; _i++) { long long "); pn_add(_l1570, _r1570); }); PVal _r1569 = pn_get(pv_s, pn_str("var")); pn_add(_l1569, _r1569); }); PVal _r1568 = pn_str(" = _arr.data[_i];\n"); pn_add(_l1568, _r1568); });
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l1573 = pv_j; PVal _r1573 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1573, _r1573) < 0); }))) {
      pv_out = ({ PVal _l1574 = pv_out; PVal _r1574 = pf_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_j), ({ PVal _l1575 = pv_indent; PVal _r1575 = pn_str("  "); pn_add(_l1575, _r1575); })); pn_add(_l1574, _r1574); });
      pv_j = ({ PVal _l1576 = pv_j; PVal _r1576 = pn_int(1LL); pn_add(_l1576, _r1576); });
    }
    { PVal _rv = ({ PVal _l1577 = ({ PVal _l1578 = pv_out; PVal _r1578 = pv_indent; pn_add(_l1578, _r1578); }); PVal _r1577 = pn_str("} }\n"); pn_add(_l1577, _r1577); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1579 = pv_k; PVal _r1579 = pn_str("ExprStmt"); pn_bool(pn_eq(_l1579, _r1579)); }))) {
    { PVal _rv = ({ PVal _l1580 = ({ PVal _l1581 = pv_indent; PVal _r1581 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("expr"))); pn_add(_l1581, _r1581); }); PVal _r1580 = pn_str(";\n"); pn_add(_l1580, _r1580); }); return _rv; }
  }
  { PVal _rv = pn_str(""); return _rv; }
  return pn_null();
}

static PVal pf_emit_c(PVal pv_prog) {
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_fn_rets = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1582 = pv_i; PVal _r1582 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1582, _r1582) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1583 = pn_get(pv_s, pn_str("k")); PVal _r1583 = pn_str("Fn"); pn_bool(pn_eq(_l1583, _r1583)); }))) {
      PVal pv_ret = pn_get(pv_s, pn_str("ret"));
      if (pn_truthy(({ PVal _o1584 = ({ PVal _l1585 = pv_ret; PVal _r1585 = pn_str("any"); pn_bool(pn_eq(_l1585, _r1585)); }); pn_truthy(_o1584) ? _o1584 : (({ PVal _l1586 = pv_ret; PVal _r1586 = pn_str("null"); pn_bool(pn_eq(_l1586, _r1586)); })); }))) {
        pv_ret = pn_str("int");
      }
      pn_set(pv_fn_rets, pn_get(pv_s, pn_str("name")), pv_ret);
    }
    pv_i = ({ PVal _l1587 = pv_i; PVal _r1587 = pn_int(1LL); pn_add(_l1587, _r1587); });
  }
  PVal pv_protos = pn_str("");
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1588 = pv_i; PVal _r1588 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1588, _r1588) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1589 = pn_get(pv_s, pn_str("k")); PVal _r1589 = pn_str("Fn"); pn_bool(pn_eq(_l1589, _r1589)); }))) {
      PVal pv_ptypes = pn_list_new();
      PVal pv_pi = pn_int(0LL);
      while (pn_truthy(({ PVal _l1590 = pv_pi; PVal _r1590 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l1590, _r1590) < 0); }))) {
        (void)(pn_list_push(pv_ptypes, pf_c_type(pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_pi), pn_str("ty")))));
        pv_pi = ({ PVal _l1591 = pv_pi; PVal _r1591 = pn_int(1LL); pn_add(_l1591, _r1591); });
      }
      PVal pv_pret = pn_get(pv_s, pn_str("ret"));
      if (pn_truthy(({ PVal _o1592 = ({ PVal _l1593 = pv_pret; PVal _r1593 = pn_str("any"); pn_bool(pn_eq(_l1593, _r1593)); }); pn_truthy(_o1592) ? _o1592 : (({ PVal _l1594 = pv_pret; PVal _r1594 = pn_str("null"); pn_bool(pn_eq(_l1594, _r1594)); })); }))) {
        pv_pret = pn_str("int");
      }
      pv_protos = ({ PVal _l1595 = ({ PVal _l1596 = ({ PVal _l1597 = ({ PVal _l1598 = ({ PVal _l1599 = ({ PVal _l1600 = pv_protos; PVal _r1600 = pf_c_type(pv_pret); pn_add(_l1600, _r1600); }); PVal _r1599 = pn_str(" "); pn_add(_l1599, _r1599); }); PVal _r1598 = pn_get(pv_s, pn_str("name")); pn_add(_l1598, _r1598); }); PVal _r1597 = pn_str("("); pn_add(_l1597, _r1597); }); PVal _r1596 = pn_join(pv_ptypes, pn_str(", ")); pn_add(_l1596, _r1596); }); PVal _r1595 = pn_str(");\n"); pn_add(_l1595, _r1595); });
    }
    pv_i = ({ PVal _l1601 = pv_i; PVal _r1601 = pn_int(1LL); pn_add(_l1601, _r1601); });
  }
  if (pn_truthy(({ PVal _l1602 = pn_len(pv_protos); PVal _r1602 = pn_int(0LL); pn_bool(pn_cmp(_l1602, _r1602) > 0); }))) {
    pv_protos = ({ PVal _l1603 = pv_protos; PVal _r1603 = pn_str("\n"); pn_add(_l1603, _r1603); });
  }
  PVal pv_state = ({ PVal _d1604 = pn_dict_new(); pn_dict_set(_d1604, pn_str("vars"), pn_dict_new()); pn_dict_set(_d1604, pn_str("fn_rets"), pv_fn_rets); pn_dict_set(_d1604, pn_str("need_puts"), pn_bool(0)); pn_dict_set(_d1604, pn_str("need_printf"), pn_bool(0)); pn_dict_set(_d1604, pn_str("need_llabs"), pn_bool(0)); pn_dict_set(_d1604, pn_str("need_strlen"), pn_bool(0)); pn_dict_set(_d1604, pn_str("need_strcmp"), pn_bool(0)); pn_dict_set(_d1604, pn_str("need_strcat"), pn_bool(0)); pn_dict_set(_d1604, pn_str("need_arr"), pn_bool(0)); pn_dict_set(_d1604, pn_str("need_exit"), pn_bool(0)); pn_dict_set(_d1604, pn_str("need_idiv"), pn_bool(0)); pn_dict_set(_d1604, pn_str("need_imod"), pn_bool(0)); _d1604; });
  PVal pv_body = pn_str("");
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1605 = pv_i; PVal _r1605 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1605, _r1605) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1606 = pn_get(pv_s, pn_str("k")); PVal _r1606 = pn_str("Fn"); pn_bool(pn_eq(_l1606, _r1606)); }))) {
      pn_set(pv_state, pn_str("vars"), pn_dict_new());
      PVal pv_params = pn_list_new();
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l1607 = pv_j; PVal _r1607 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l1607, _r1607) < 0); }))) {
        PVal pv_prm = pn_get(pn_get(pv_s, pn_str("params")), pv_j);
        pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_prm, pn_str("name")), pn_get(pv_prm, pn_str("ty")));
        (void)(pn_list_push(pv_params, ({ PVal _l1608 = ({ PVal _l1609 = pf_c_type(pn_get(pv_prm, pn_str("ty"))); PVal _r1609 = pn_str(" "); pn_add(_l1609, _r1609); }); PVal _r1608 = pn_get(pv_prm, pn_str("name")); pn_add(_l1608, _r1608); })));
        pv_j = ({ PVal _l1610 = pv_j; PVal _r1610 = pn_int(1LL); pn_add(_l1610, _r1610); });
      }
      PVal pv_ret = pn_get(pv_s, pn_str("ret"));
      if (pn_truthy(({ PVal _o1611 = ({ PVal _l1612 = pv_ret; PVal _r1612 = pn_str("any"); pn_bool(pn_eq(_l1612, _r1612)); }); pn_truthy(_o1611) ? _o1611 : (({ PVal _l1613 = pv_ret; PVal _r1613 = pn_str("null"); pn_bool(pn_eq(_l1613, _r1613)); })); }))) {
        pv_ret = pn_str("int");
      }
      pv_body = ({ PVal _l1614 = ({ PVal _l1615 = ({ PVal _l1616 = ({ PVal _l1617 = ({ PVal _l1618 = ({ PVal _l1619 = pv_body; PVal _r1619 = pf_c_type(pv_ret); pn_add(_l1619, _r1619); }); PVal _r1618 = pn_str(" "); pn_add(_l1618, _r1618); }); PVal _r1617 = pn_get(pv_s, pn_str("name")); pn_add(_l1617, _r1617); }); PVal _r1616 = pn_str("("); pn_add(_l1616, _r1616); }); PVal _r1615 = pn_join(pv_params, pn_str(", ")); pn_add(_l1615, _r1615); }); PVal _r1614 = pn_str(") {\n"); pn_add(_l1614, _r1614); });
      PVal pv_b = pn_int(0LL);
      while (pn_truthy(({ PVal _l1620 = pv_b; PVal _r1620 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1620, _r1620) < 0); }))) {
        pv_body = ({ PVal _l1621 = pv_body; PVal _r1621 = pf_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_b), pn_str("  ")); pn_add(_l1621, _r1621); });
        pv_b = ({ PVal _l1622 = pv_b; PVal _r1622 = pn_int(1LL); pn_add(_l1622, _r1622); });
      }
      pv_body = ({ PVal _l1623 = pv_body; PVal _r1623 = pn_str("}\n\n"); pn_add(_l1623, _r1623); });
    }
    pv_i = ({ PVal _l1624 = pv_i; PVal _r1624 = pn_int(1LL); pn_add(_l1624, _r1624); });
  }
  pn_set(pv_state, pn_str("vars"), pn_dict_new());
  pv_body = ({ PVal _l1625 = pv_body; PVal _r1625 = pn_str("int main(void) {\n"); pn_add(_l1625, _r1625); });
  PVal pv_m = pn_int(0LL);
  while (pn_truthy(({ PVal _l1626 = pv_m; PVal _r1626 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1626, _r1626) < 0); }))) {
    PVal pv_sm = pn_get(pv_stmts, pv_m);
    if (pn_truthy(({ PVal _a1627 = ({ PVal _a1628 = ({ PVal _l1629 = pn_get(pv_sm, pn_str("k")); PVal _r1629 = pn_str("Fn"); pn_bool(!pn_eq(_l1629, _r1629)); }); pn_truthy(_a1628) ? (({ PVal _l1630 = pn_get(pv_sm, pn_str("k")); PVal _r1630 = pn_str("Struct"); pn_bool(!pn_eq(_l1630, _r1630)); })) : _a1628; }); pn_truthy(_a1627) ? (({ PVal _l1631 = pn_get(pv_sm, pn_str("k")); PVal _r1631 = pn_str("Import"); pn_bool(!pn_eq(_l1631, _r1631)); })) : _a1627; }))) {
      pv_body = ({ PVal _l1632 = pv_body; PVal _r1632 = pf_emit_stmt(pv_state, pv_sm, pn_str("  ")); pn_add(_l1632, _r1632); });
    }
    pv_m = ({ PVal _l1633 = pv_m; PVal _r1633 = pn_int(1LL); pn_add(_l1633, _r1633); });
  }
  pv_body = ({ PVal _l1634 = pv_body; PVal _r1634 = pn_str("  return 0;\n}\n"); pn_add(_l1634, _r1634); });
  PVal pv_head = pn_str("");
  if (pn_truthy(pn_get(pv_state, pn_str("need_puts")))) {
    pv_head = ({ PVal _l1635 = pv_head; PVal _r1635 = pn_str("extern int puts(const char*);\n"); pn_add(_l1635, _r1635); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_printf")))) {
    pv_head = ({ PVal _l1636 = pv_head; PVal _r1636 = pn_str("extern int printf(const char*, ...);\n"); pn_add(_l1636, _r1636); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_llabs")))) {
    pv_head = ({ PVal _l1637 = pv_head; PVal _r1637 = pn_str("extern long long llabs(long long);\n"); pn_add(_l1637, _r1637); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_exit")))) {
    pv_head = ({ PVal _l1638 = pv_head; PVal _r1638 = pn_str("extern void exit(int);\n"); pn_add(_l1638, _r1638); });
  }
  if (pn_truthy(({ PVal _o1639 = pn_get(pv_state, pn_str("need_strlen")); pn_truthy(_o1639) ? _o1639 : (pn_get(pv_state, pn_str("need_strcat"))); }))) {
    pv_head = ({ PVal _l1640 = pv_head; PVal _r1640 = pn_str("extern unsigned long strlen(const char*);\n"); pn_add(_l1640, _r1640); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_strcmp")))) {
    pv_head = ({ PVal _l1641 = pv_head; PVal _r1641 = pn_str("extern int strcmp(const char*, const char*);\n"); pn_add(_l1641, _r1641); });
  }
  if (pn_truthy(({ PVal _o1642 = pn_get(pv_state, pn_str("need_strcat")); pn_truthy(_o1642) ? _o1642 : (pn_get(pv_state, pn_str("need_arr"))); }))) {
    pv_head = ({ PVal _l1643 = pv_head; PVal _r1643 = pn_str("extern void* malloc(unsigned long);\n"); pn_add(_l1643, _r1643); });
    pv_head = ({ PVal _l1644 = pv_head; PVal _r1644 = pn_str("extern void* memcpy(void*, const void*, unsigned long);\n"); pn_add(_l1644, _r1644); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_arr")))) {
    pv_head = ({ PVal _l1645 = pv_head; PVal _r1645 = pn_str("extern void* realloc(void*, unsigned long);\n"); pn_add(_l1645, _r1645); });
    pv_head = ({ PVal _l1646 = pv_head; PVal _r1646 = pn_str("typedef struct { long long *data; long long len; long long cap; } PanoArr;\n"); pn_add(_l1646, _r1646); });
    pv_head = ({ PVal _l1647 = pv_head; PVal _r1647 = pn_str("static PanoArr pano_arr_new(long long cap) { PanoArr a; a.len = 0; a.cap = cap > 0 ? cap : 8; a.data = (long long*)malloc((unsigned long)a.cap * 8UL); return a; }\n"); pn_add(_l1647, _r1647); });
    pv_head = ({ PVal _l1648 = pv_head; PVal _r1648 = pn_str("static PanoArr pano_arr_of(long long n, long long *vals) { PanoArr a = pano_arr_new(n); a.len = n; memcpy(a.data, vals, (unsigned long)n * 8UL); return a; }\n"); pn_add(_l1648, _r1648); });
    pv_head = ({ PVal _l1649 = pv_head; PVal _r1649 = pn_str("static void pano_arr_push(PanoArr *a, long long v) { if (a->len >= a->cap) { a->cap *= 2; a->data = (long long*)realloc(a->data, (unsigned long)a->cap * 8UL); } a->data[a->len++] = v; }\n"); pn_add(_l1649, _r1649); });
    pv_head = ({ PVal _l1650 = pv_head; PVal _r1650 = pn_str("static long long pano_arr_pop(PanoArr *a) { return a->len > 0 ? a->data[--a->len] : 0; }\n"); pn_add(_l1650, _r1650); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_strcat")))) {
    pv_head = ({ PVal _l1651 = pv_head; PVal _r1651 = pn_str("static const char* pano_str_cat(const char* a, const char* b) { unsigned long la = strlen(a), lb = strlen(b); char* out = (char*)malloc(la + lb + 1); memcpy(out, a, la); memcpy(out + la, b, lb + 1); return out; }\n"); pn_add(_l1651, _r1651); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_idiv")))) {
    pv_head = ({ PVal _l1652 = pv_head; PVal _r1652 = pn_str("static long long pano_idiv(long long a, long long b) { if (b == 0) exit(1); if (b == -1) return (long long)(0ULL - (unsigned long long)a); long long q = a / b, r = a % b; if (r != 0 && ((r < 0) != (b < 0))) q--; return q; }\n"); pn_add(_l1652, _r1652); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_imod")))) {
    pv_head = ({ PVal _l1653 = pv_head; PVal _r1653 = pn_str("static long long pano_imod(long long a, long long b) { if (b == 0) exit(1); long long r = a % b; if (r != 0 && ((r < 0) != (b < 0))) r += b; return r; }\n"); pn_add(_l1653, _r1653); });
  }
  if (pn_truthy(({ PVal _l1654 = pn_len(pv_head); PVal _r1654 = pn_int(0LL); pn_bool(pn_cmp(_l1654, _r1654) > 0); }))) {
    pv_head = ({ PVal _l1655 = pv_head; PVal _r1655 = pn_str("\n"); pn_add(_l1655, _r1655); });
  }
  { PVal _rv = ({ PVal _l1656 = ({ PVal _l1657 = pv_head; PVal _r1657 = pv_protos; pn_add(_l1657, _r1657); }); PVal _r1656 = pv_body; pn_add(_l1656, _r1656); }); return _rv; }
  return pn_null();
}

static PVal pf_fast_scalar(PVal pv_t) {
  { PVal _rv = ({ PVal _o1658 = ({ PVal _o1659 = ({ PVal _o1660 = ({ PVal _l1661 = pv_t; PVal _r1661 = pn_str("int"); pn_bool(pn_eq(_l1661, _r1661)); }); pn_truthy(_o1660) ? _o1660 : (({ PVal _l1662 = pv_t; PVal _r1662 = pn_str("float"); pn_bool(pn_eq(_l1662, _r1662)); })); }); pn_truthy(_o1659) ? _o1659 : (({ PVal _l1663 = pv_t; PVal _r1663 = pn_str("bool"); pn_bool(pn_eq(_l1663, _r1663)); })); }); pn_truthy(_o1658) ? _o1658 : (({ PVal _l1664 = pv_t; PVal _r1664 = pn_str("string"); pn_bool(pn_eq(_l1664, _r1664)); })); }); return _rv; }
  return pn_null();
}

static PVal pf_fast_num(PVal pv_t) {
  { PVal _rv = ({ PVal _o1665 = ({ PVal _l1666 = pv_t; PVal _r1666 = pn_str("int"); pn_bool(pn_eq(_l1666, _r1666)); }); pn_truthy(_o1665) ? _o1665 : (({ PVal _l1667 = pv_t; PVal _r1667 = pn_str("float"); pn_bool(pn_eq(_l1667, _r1667)); })); }); return _rv; }
  return pn_null();
}

static PVal pf_fast_copy(PVal pv_d) {
  PVal pv_out = pn_dict_new();
  { PVal _it1668 = pn_iter_keys(pv_d); for (int64_t _i1668 = 0; _i1668 < _it1668.u.l->len; _i1668++) { PVal pv_k = _it1668.u.l->items[_i1668];
    pn_set(pv_out, pv_k, pn_get(pv_d, pv_k));
  } }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_fast_expr(PVal pv_st, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1669 = pv_k; PVal _r1669 = pn_str("Int"); pn_bool(pn_eq(_l1669, _r1669)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1670 = pv_k; PVal _r1670 = pn_str("Float"); pn_bool(pn_eq(_l1670, _r1670)); }))) {
    { PVal _rv = pn_str("float"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1671 = pv_k; PVal _r1671 = pn_str("Bool"); pn_bool(pn_eq(_l1671, _r1671)); }))) {
    { PVal _rv = pn_str("bool"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1672 = pv_k; PVal _r1672 = pn_str("Str"); pn_bool(pn_eq(_l1672, _r1672)); }))) {
    { PVal _rv = pn_str("string"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1673 = pv_k; PVal _r1673 = pn_str("Ident"); pn_bool(pn_eq(_l1673, _r1673)); }))) {
    if (pn_truthy(pn_dict_has(pn_get(pv_st, pn_str("vars")), pn_get(pv_e, pn_str("name"))))) {
      { PVal _rv = pn_get(pn_get(pv_st, pn_str("vars")), pn_get(pv_e, pn_str("name"))); return _rv; }
    }
    { PVal _rv = pn_str("bad"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1674 = pv_k; PVal _r1674 = pn_str("Un"); pn_bool(pn_eq(_l1674, _r1674)); }))) {
    PVal pv_t = pf_fast_expr(pv_st, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _o1675 = ({ PVal _l1676 = pv_t; PVal _r1676 = pn_str("bad"); pn_bool(pn_eq(_l1676, _r1676)); }); pn_truthy(_o1675) ? _o1675 : (({ PVal _l1677 = pv_t; PVal _r1677 = pn_str("void"); pn_bool(pn_eq(_l1677, _r1677)); })); }))) {
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1678 = pn_get(pv_e, pn_str("op")); PVal _r1678 = pn_str("not"); pn_bool(pn_eq(_l1678, _r1678)); }))) {
      if (pn_truthy(({ PVal _o1679 = ({ PVal _l1680 = pv_t; PVal _r1680 = pn_str("int"); pn_bool(pn_eq(_l1680, _r1680)); }); pn_truthy(_o1679) ? _o1679 : (({ PVal _l1681 = pv_t; PVal _r1681 = pn_str("bool"); pn_bool(pn_eq(_l1681, _r1681)); })); }))) {
        { PVal _rv = pn_str("bool"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(pf_fast_num(pv_t))) {
      { PVal _rv = pv_t; return _rv; }
    }
    { PVal _rv = pn_str("bad"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1682 = pv_k; PVal _r1682 = pn_str("Bin"); pn_bool(pn_eq(_l1682, _r1682)); }))) {
    PVal pv_lt = pf_fast_expr(pv_st, pn_get(pv_e, pn_str("l")));
    if (pn_truthy(({ PVal _o1683 = ({ PVal _l1684 = pv_lt; PVal _r1684 = pn_str("bad"); pn_bool(pn_eq(_l1684, _r1684)); }); pn_truthy(_o1683) ? _o1683 : (({ PVal _l1685 = pv_lt; PVal _r1685 = pn_str("void"); pn_bool(pn_eq(_l1685, _r1685)); })); }))) {
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    PVal pv_rt = pf_fast_expr(pv_st, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _o1686 = ({ PVal _l1687 = pv_rt; PVal _r1687 = pn_str("bad"); pn_bool(pn_eq(_l1687, _r1687)); }); pn_truthy(_o1686) ? _o1686 : (({ PVal _l1688 = pv_rt; PVal _r1688 = pn_str("void"); pn_bool(pn_eq(_l1688, _r1688)); })); }))) {
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _l1689 = pv_op; PVal _r1689 = pn_str("+"); pn_bool(pn_eq(_l1689, _r1689)); }))) {
      if (pn_truthy(({ PVal _o1690 = ({ PVal _l1691 = pv_lt; PVal _r1691 = pn_str("string"); pn_bool(pn_eq(_l1691, _r1691)); }); pn_truthy(_o1690) ? _o1690 : (({ PVal _l1692 = pv_rt; PVal _r1692 = pn_str("string"); pn_bool(pn_eq(_l1692, _r1692)); })); }))) {
        if (pn_truthy(({ PVal _a1693 = ({ PVal _l1694 = pv_lt; PVal _r1694 = pn_str("string"); pn_bool(pn_eq(_l1694, _r1694)); }); pn_truthy(_a1693) ? (({ PVal _l1695 = pv_rt; PVal _r1695 = pn_str("string"); pn_bool(pn_eq(_l1695, _r1695)); })) : _a1693; }))) {
          { PVal _rv = pn_str("string"); return _rv; }
        }
        { PVal _rv = pn_str("bad"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1696 = ({ PVal _l1697 = pv_lt; PVal _r1697 = pn_str("int"); pn_bool(pn_eq(_l1697, _r1697)); }); pn_truthy(_a1696) ? (({ PVal _l1698 = pv_rt; PVal _r1698 = pn_str("int"); pn_bool(pn_eq(_l1698, _r1698)); })) : _a1696; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1699 = pf_fast_num(pv_lt); pn_truthy(_a1699) ? (pf_fast_num(pv_rt)) : _a1699; }))) {
        { PVal _rv = pn_str("float"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1700 = ({ PVal _o1701 = ({ PVal _o1702 = ({ PVal _o1703 = ({ PVal _l1704 = pv_op; PVal _r1704 = pn_str("-"); pn_bool(pn_eq(_l1704, _r1704)); }); pn_truthy(_o1703) ? _o1703 : (({ PVal _l1705 = pv_op; PVal _r1705 = pn_str("*"); pn_bool(pn_eq(_l1705, _r1705)); })); }); pn_truthy(_o1702) ? _o1702 : (({ PVal _l1706 = pv_op; PVal _r1706 = pn_str("/"); pn_bool(pn_eq(_l1706, _r1706)); })); }); pn_truthy(_o1701) ? _o1701 : (({ PVal _l1707 = pv_op; PVal _r1707 = pn_str("div"); pn_bool(pn_eq(_l1707, _r1707)); })); }); pn_truthy(_o1700) ? _o1700 : (({ PVal _l1708 = pv_op; PVal _r1708 = pn_str("%"); pn_bool(pn_eq(_l1708, _r1708)); })); }))) {
      if (pn_truthy(pn_bool(!pn_truthy(({ PVal _a1709 = pf_fast_num(pv_lt); pn_truthy(_a1709) ? (pf_fast_num(pv_rt)) : _a1709; }))))) {
        { PVal _rv = pn_str("bad"); return _rv; }
      }
      if (pn_truthy(({ PVal _l1710 = pv_op; PVal _r1710 = pn_str("%"); pn_bool(pn_eq(_l1710, _r1710)); }))) {
        if (pn_truthy(({ PVal _a1711 = ({ PVal _l1712 = pv_lt; PVal _r1712 = pn_str("int"); pn_bool(pn_eq(_l1712, _r1712)); }); pn_truthy(_a1711) ? (({ PVal _l1713 = pv_rt; PVal _r1713 = pn_str("int"); pn_bool(pn_eq(_l1713, _r1713)); })) : _a1711; }))) {
          { PVal _rv = pn_str("int"); return _rv; }
        }
        { PVal _rv = pn_str("bad"); return _rv; }
      }
      if (pn_truthy(({ PVal _l1714 = pv_op; PVal _r1714 = pn_str("div"); pn_bool(pn_eq(_l1714, _r1714)); }))) {
        if (pn_truthy(({ PVal _a1715 = ({ PVal _l1716 = pv_lt; PVal _r1716 = pn_str("int"); pn_bool(pn_eq(_l1716, _r1716)); }); pn_truthy(_a1715) ? (({ PVal _l1717 = pv_rt; PVal _r1717 = pn_str("int"); pn_bool(pn_eq(_l1717, _r1717)); })) : _a1715; }))) {
          { PVal _rv = pn_str("int"); return _rv; }
        }
        { PVal _rv = pn_str("bad"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1718 = ({ PVal _l1719 = pv_lt; PVal _r1719 = pn_str("int"); pn_bool(pn_eq(_l1719, _r1719)); }); pn_truthy(_a1718) ? (({ PVal _l1720 = pv_rt; PVal _r1720 = pn_str("int"); pn_bool(pn_eq(_l1720, _r1720)); })) : _a1718; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      { PVal _rv = pn_str("float"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1721 = ({ PVal _l1722 = pv_op; PVal _r1722 = pn_str("=="); pn_bool(pn_eq(_l1722, _r1722)); }); pn_truthy(_o1721) ? _o1721 : (({ PVal _l1723 = pv_op; PVal _r1723 = pn_str("!="); pn_bool(pn_eq(_l1723, _r1723)); })); }))) {
      if (pn_truthy(({ PVal _a1724 = ({ PVal _l1725 = pv_lt; PVal _r1725 = pn_str("string"); pn_bool(pn_eq(_l1725, _r1725)); }); pn_truthy(_a1724) ? (({ PVal _l1726 = pv_rt; PVal _r1726 = pn_str("string"); pn_bool(pn_eq(_l1726, _r1726)); })) : _a1724; }))) {
        { PVal _rv = pn_str("bool"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1727 = pf_fast_num(pv_lt); pn_truthy(_a1727) ? (pf_fast_num(pv_rt)) : _a1727; }))) {
        { PVal _rv = pn_str("bool"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1728 = ({ PVal _l1729 = pv_lt; PVal _r1729 = pn_str("bool"); pn_bool(pn_eq(_l1729, _r1729)); }); pn_truthy(_a1728) ? (({ PVal _l1730 = pv_rt; PVal _r1730 = pn_str("bool"); pn_bool(pn_eq(_l1730, _r1730)); })) : _a1728; }))) {
        { PVal _rv = pn_str("bool"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1731 = ({ PVal _o1732 = ({ PVal _o1733 = ({ PVal _l1734 = pv_op; PVal _r1734 = pn_str("<"); pn_bool(pn_eq(_l1734, _r1734)); }); pn_truthy(_o1733) ? _o1733 : (({ PVal _l1735 = pv_op; PVal _r1735 = pn_str("<="); pn_bool(pn_eq(_l1735, _r1735)); })); }); pn_truthy(_o1732) ? _o1732 : (({ PVal _l1736 = pv_op; PVal _r1736 = pn_str(">"); pn_bool(pn_eq(_l1736, _r1736)); })); }); pn_truthy(_o1731) ? _o1731 : (({ PVal _l1737 = pv_op; PVal _r1737 = pn_str(">="); pn_bool(pn_eq(_l1737, _r1737)); })); }))) {
      if (pn_truthy(({ PVal _a1738 = pf_fast_num(pv_lt); pn_truthy(_a1738) ? (pf_fast_num(pv_rt)) : _a1738; }))) {
        { PVal _rv = pn_str("bool"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1739 = ({ PVal _l1740 = pv_op; PVal _r1740 = pn_str("and"); pn_bool(pn_eq(_l1740, _r1740)); }); pn_truthy(_o1739) ? _o1739 : (({ PVal _l1741 = pv_op; PVal _r1741 = pn_str("or"); pn_bool(pn_eq(_l1741, _r1741)); })); }))) {
      if (pn_truthy(({ PVal _a1742 = ({ PVal _o1743 = ({ PVal _l1744 = pv_lt; PVal _r1744 = pn_str("bool"); pn_bool(pn_eq(_l1744, _r1744)); }); pn_truthy(_o1743) ? _o1743 : (({ PVal _l1745 = pv_lt; PVal _r1745 = pn_str("int"); pn_bool(pn_eq(_l1745, _r1745)); })); }); pn_truthy(_a1742) ? (({ PVal _o1746 = ({ PVal _l1747 = pv_rt; PVal _r1747 = pn_str("bool"); pn_bool(pn_eq(_l1747, _r1747)); }); pn_truthy(_o1746) ? _o1746 : (({ PVal _l1748 = pv_rt; PVal _r1748 = pn_str("int"); pn_bool(pn_eq(_l1748, _r1748)); })); })) : _a1742; }))) {
        { PVal _rv = pn_str("bool"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    { PVal _rv = pn_str("bad"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1749 = pv_k; PVal _r1749 = pn_str("Call"); pn_bool(pn_eq(_l1749, _r1749)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    if (pn_truthy(({ PVal _l1750 = pn_get(pv_callee, pn_str("k")); PVal _r1750 = pn_str("Ident"); pn_bool(!pn_eq(_l1750, _r1750)); }))) {
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    PVal pv_name = pn_get(pv_callee, pn_str("name"));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    PVal pv_ats = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1751 = pv_i; PVal _r1751 = pn_len(pv_args); pn_bool(pn_cmp(_l1751, _r1751) < 0); }))) {
      PVal pv_at = pf_fast_expr(pv_st, pn_get(pv_args, pv_i));
      if (pn_truthy(({ PVal _o1752 = ({ PVal _l1753 = pv_at; PVal _r1753 = pn_str("bad"); pn_bool(pn_eq(_l1753, _r1753)); }); pn_truthy(_o1752) ? _o1752 : (({ PVal _l1754 = pv_at; PVal _r1754 = pn_str("void"); pn_bool(pn_eq(_l1754, _r1754)); })); }))) {
        { PVal _rv = pn_str("bad"); return _rv; }
      }
      (void)(pn_list_push(pv_ats, pv_at));
      pv_i = ({ PVal _l1755 = pv_i; PVal _r1755 = pn_int(1LL); pn_add(_l1755, _r1755); });
    }
    if (pn_truthy(({ PVal _l1756 = pv_name; PVal _r1756 = pn_str("print"); pn_bool(pn_eq(_l1756, _r1756)); }))) {
      { PVal _rv = pn_str("void"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1757 = pv_name; PVal _r1757 = pn_str("len"); pn_bool(pn_eq(_l1757, _r1757)); }))) {
      if (pn_truthy(({ PVal _a1758 = ({ PVal _l1759 = pn_len(pv_ats); PVal _r1759 = pn_int(1LL); pn_bool(pn_eq(_l1759, _r1759)); }); pn_truthy(_a1758) ? (({ PVal _l1760 = pn_get(pv_ats, pn_int(0LL)); PVal _r1760 = pn_str("string"); pn_bool(pn_eq(_l1760, _r1760)); })) : _a1758; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1761 = pv_name; PVal _r1761 = pn_str("abs"); pn_bool(pn_eq(_l1761, _r1761)); }))) {
      if (pn_truthy(({ PVal _a1762 = ({ PVal _l1763 = pn_len(pv_ats); PVal _r1763 = pn_int(1LL); pn_bool(pn_eq(_l1763, _r1763)); }); pn_truthy(_a1762) ? (({ PVal _l1764 = pn_get(pv_ats, pn_int(0LL)); PVal _r1764 = pn_str("int"); pn_bool(pn_eq(_l1764, _r1764)); })) : _a1762; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1765 = pv_name; PVal _r1765 = pn_str("int"); pn_bool(pn_eq(_l1765, _r1765)); }))) {
      if (pn_truthy(({ PVal _a1766 = ({ PVal _l1767 = pn_len(pv_ats); PVal _r1767 = pn_int(1LL); pn_bool(pn_eq(_l1767, _r1767)); }); pn_truthy(_a1766) ? (({ PVal _o1768 = ({ PVal _o1769 = ({ PVal _l1770 = pn_get(pv_ats, pn_int(0LL)); PVal _r1770 = pn_str("int"); pn_bool(pn_eq(_l1770, _r1770)); }); pn_truthy(_o1769) ? _o1769 : (({ PVal _l1771 = pn_get(pv_ats, pn_int(0LL)); PVal _r1771 = pn_str("float"); pn_bool(pn_eq(_l1771, _r1771)); })); }); pn_truthy(_o1768) ? _o1768 : (({ PVal _l1772 = pn_get(pv_ats, pn_int(0LL)); PVal _r1772 = pn_str("bool"); pn_bool(pn_eq(_l1772, _r1772)); })); })) : _a1766; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1773 = pv_name; PVal _r1773 = pn_str("float"); pn_bool(pn_eq(_l1773, _r1773)); }))) {
      if (pn_truthy(({ PVal _a1774 = ({ PVal _l1775 = pn_len(pv_ats); PVal _r1775 = pn_int(1LL); pn_bool(pn_eq(_l1775, _r1775)); }); pn_truthy(_a1774) ? (({ PVal _o1776 = ({ PVal _o1777 = ({ PVal _l1778 = pn_get(pv_ats, pn_int(0LL)); PVal _r1778 = pn_str("int"); pn_bool(pn_eq(_l1778, _r1778)); }); pn_truthy(_o1777) ? _o1777 : (({ PVal _l1779 = pn_get(pv_ats, pn_int(0LL)); PVal _r1779 = pn_str("float"); pn_bool(pn_eq(_l1779, _r1779)); })); }); pn_truthy(_o1776) ? _o1776 : (({ PVal _l1780 = pn_get(pv_ats, pn_int(0LL)); PVal _r1780 = pn_str("bool"); pn_bool(pn_eq(_l1780, _r1780)); })); })) : _a1774; }))) {
        { PVal _rv = pn_str("float"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(pn_bool(!pn_truthy(pn_dict_has(pn_get(pv_st, pn_str("fns")), pv_name))))) {
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    PVal pv_fdef = pn_get(pn_get(pv_st, pn_str("fns")), pv_name);
    PVal pv_params = pn_get(pv_fdef, pn_str("params"));
    if (pn_truthy(({ PVal _l1781 = pn_len(pv_params); PVal _r1781 = pn_len(pv_ats); pn_bool(!pn_eq(_l1781, _r1781)); }))) {
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l1782 = pv_j; PVal _r1782 = pn_len(pv_params); pn_bool(pn_cmp(_l1782, _r1782) < 0); }))) {
      if (pn_truthy(({ PVal _l1783 = pn_get(pn_get(pv_params, pv_j), pn_str("ty")); PVal _r1783 = pn_get(pv_ats, pv_j); pn_bool(!pn_eq(_l1783, _r1783)); }))) {
        { PVal _rv = pn_str("bad"); return _rv; }
      }
      pv_j = ({ PVal _l1784 = pv_j; PVal _r1784 = pn_int(1LL); pn_add(_l1784, _r1784); });
    }
    { PVal _rv = pn_get(pv_fdef, pn_str("ret")); return _rv; }
  }
  { PVal _rv = pn_str("bad"); return _rv; }
  return pn_null();
}

static PVal pf_fast_block(PVal pv_st, PVal pv_stmts) {
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1785 = pv_i; PVal _r1785 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1785, _r1785) < 0); }))) {
    if (pn_truthy(pn_bool(!pn_truthy(pf_fast_stmt(pv_st, pn_get(pv_stmts, pv_i)))))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    pv_i = ({ PVal _l1786 = pv_i; PVal _r1786 = pn_int(1LL); pn_add(_l1786, _r1786); });
  }
  { PVal _rv = pn_bool(1); return _rv; }
  return pn_null();
}

static PVal pf_fast_stmt(PVal pv_st, PVal pv_s) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l1787 = pv_k; PVal _r1787 = pn_str("Let"); pn_bool(pn_eq(_l1787, _r1787)); }))) {
    PVal pv_ty = pn_get(pv_s, pn_str("ty"));
    PVal pv_vt = pf_fast_expr(pv_st, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _o1788 = ({ PVal _l1789 = pv_vt; PVal _r1789 = pn_str("bad"); pn_bool(pn_eq(_l1789, _r1789)); }); pn_truthy(_o1788) ? _o1788 : (({ PVal _l1790 = pv_vt; PVal _r1790 = pn_str("void"); pn_bool(pn_eq(_l1790, _r1790)); })); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    if (pn_truthy(({ PVal _l1791 = pv_ty; PVal _r1791 = pn_str(""); pn_bool(pn_eq(_l1791, _r1791)); }))) {
      pn_set(pn_get(pv_st, pn_str("vars")), pn_get(pv_s, pn_str("name")), pv_vt);
      { PVal _rv = pn_bool(1); return _rv; }
    }
    if (pn_truthy(pn_bool(!pn_truthy(pf_fast_scalar(pv_ty))))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    if (pn_truthy(({ PVal _l1792 = pv_ty; PVal _r1792 = pv_vt; pn_bool(!pn_eq(_l1792, _r1792)); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    pn_set(pn_get(pv_st, pn_str("vars")), pn_get(pv_s, pn_str("name")), pv_ty);
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l1793 = pv_k; PVal _r1793 = pn_str("Assign"); pn_bool(pn_eq(_l1793, _r1793)); }))) {
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    if (pn_truthy(({ PVal _l1794 = pn_get(pv_tgt, pn_str("k")); PVal _r1794 = pn_str("Ident"); pn_bool(!pn_eq(_l1794, _r1794)); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    if (pn_truthy(pn_bool(!pn_truthy(pn_dict_has(pn_get(pv_st, pn_str("vars")), pn_get(pv_tgt, pn_str("name"))))))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    PVal pv_tt = pn_get(pn_get(pv_st, pn_str("vars")), pn_get(pv_tgt, pn_str("name")));
    PVal pv_vt = pf_fast_expr(pv_st, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _o1795 = ({ PVal _l1796 = pv_vt; PVal _r1796 = pn_str("bad"); pn_bool(pn_eq(_l1796, _r1796)); }); pn_truthy(_o1795) ? _o1795 : (({ PVal _l1797 = pv_vt; PVal _r1797 = pn_str("void"); pn_bool(pn_eq(_l1797, _r1797)); })); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    PVal pv_op = pn_get(pv_s, pn_str("op"));
    if (pn_truthy(({ PVal _l1798 = pv_op; PVal _r1798 = pn_str("="); pn_bool(pn_eq(_l1798, _r1798)); }))) {
      { PVal _rv = ({ PVal _l1799 = pv_tt; PVal _r1799 = pv_vt; pn_bool(pn_eq(_l1799, _r1799)); }); return _rv; }
    }
    if (pn_truthy(({ PVal _o1800 = pn_bool(!pn_truthy(pf_fast_num(pv_tt))); pn_truthy(_o1800) ? _o1800 : (pn_bool(!pn_truthy(pf_fast_num(pv_vt)))); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    { PVal _rv = ({ PVal _o1801 = ({ PVal _o1802 = ({ PVal _o1803 = ({ PVal _l1804 = pv_op; PVal _r1804 = pn_str("+="); pn_bool(pn_eq(_l1804, _r1804)); }); pn_truthy(_o1803) ? _o1803 : (({ PVal _l1805 = pv_op; PVal _r1805 = pn_str("-="); pn_bool(pn_eq(_l1805, _r1805)); })); }); pn_truthy(_o1802) ? _o1802 : (({ PVal _l1806 = pv_op; PVal _r1806 = pn_str("*="); pn_bool(pn_eq(_l1806, _r1806)); })); }); pn_truthy(_o1801) ? _o1801 : (({ PVal _l1807 = pv_op; PVal _r1807 = pn_str("/="); pn_bool(pn_eq(_l1807, _r1807)); })); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1808 = pv_k; PVal _r1808 = pn_str("Return"); pn_bool(pn_eq(_l1808, _r1808)); }))) {
    if (pn_truthy(({ PVal _l1809 = pn_get(pv_st, pn_str("ret")); PVal _r1809 = pn_str(""); pn_bool(pn_eq(_l1809, _r1809)); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    if (pn_truthy(({ PVal _l1810 = pn_get(pv_s, pn_str("val")); PVal _r1810 = pn_null(); pn_bool(pn_eq(_l1810, _r1810)); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    PVal pv_vt = pf_fast_expr(pv_st, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _o1811 = ({ PVal _l1812 = pv_vt; PVal _r1812 = pn_str("bad"); pn_bool(pn_eq(_l1812, _r1812)); }); pn_truthy(_o1811) ? _o1811 : (({ PVal _l1813 = pv_vt; PVal _r1813 = pn_str("void"); pn_bool(pn_eq(_l1813, _r1813)); })); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    { PVal _rv = ({ PVal _l1814 = pv_vt; PVal _r1814 = pn_get(pv_st, pn_str("ret")); pn_bool(pn_eq(_l1814, _r1814)); }); return _rv; }
  }
  if (pn_truthy(({ PVal _o1815 = ({ PVal _l1816 = pv_k; PVal _r1816 = pn_str("Break"); pn_bool(pn_eq(_l1816, _r1816)); }); pn_truthy(_o1815) ? _o1815 : (({ PVal _l1817 = pv_k; PVal _r1817 = pn_str("Continue"); pn_bool(pn_eq(_l1817, _r1817)); })); }))) {
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l1818 = pv_k; PVal _r1818 = pn_str("Assert"); pn_bool(pn_eq(_l1818, _r1818)); }))) {
    PVal pv_vt = pf_fast_expr(pv_st, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _o1819 = ({ PVal _o1820 = ({ PVal _l1821 = pv_vt; PVal _r1821 = pn_str("bad"); pn_bool(pn_eq(_l1821, _r1821)); }); pn_truthy(_o1820) ? _o1820 : (({ PVal _l1822 = pv_vt; PVal _r1822 = pn_str("void"); pn_bool(pn_eq(_l1822, _r1822)); })); }); pn_truthy(_o1819) ? _o1819 : (({ PVal _l1823 = pv_vt; PVal _r1823 = pn_str("string"); pn_bool(pn_eq(_l1823, _r1823)); })); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l1824 = pv_k; PVal _r1824 = pn_str("If"); pn_bool(pn_eq(_l1824, _r1824)); }))) {
    PVal pv_ct = pf_fast_expr(pv_st, pn_get(pv_s, pn_str("cond")));
    if (pn_truthy(({ PVal _o1825 = ({ PVal _o1826 = ({ PVal _l1827 = pv_ct; PVal _r1827 = pn_str("bad"); pn_bool(pn_eq(_l1827, _r1827)); }); pn_truthy(_o1826) ? _o1826 : (({ PVal _l1828 = pv_ct; PVal _r1828 = pn_str("void"); pn_bool(pn_eq(_l1828, _r1828)); })); }); pn_truthy(_o1825) ? _o1825 : (({ PVal _l1829 = pv_ct; PVal _r1829 = pn_str("string"); pn_bool(pn_eq(_l1829, _r1829)); })); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    PVal pv_saved = pf_fast_copy(pn_get(pv_st, pn_str("vars")));
    if (pn_truthy(pn_bool(!pn_truthy(pf_fast_block(pv_st, pn_get(pv_s, pn_str("then"))))))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    pn_set(pv_st, pn_str("vars"), pv_saved);
    if (pn_truthy(pn_bool(!pn_truthy(pf_fast_block(pv_st, pn_get(pv_s, pn_str("else"))))))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    pn_set(pv_st, pn_str("vars"), pv_saved);
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l1830 = pv_k; PVal _r1830 = pn_str("While"); pn_bool(pn_eq(_l1830, _r1830)); }))) {
    PVal pv_ct = pf_fast_expr(pv_st, pn_get(pv_s, pn_str("cond")));
    if (pn_truthy(({ PVal _o1831 = ({ PVal _o1832 = ({ PVal _l1833 = pv_ct; PVal _r1833 = pn_str("bad"); pn_bool(pn_eq(_l1833, _r1833)); }); pn_truthy(_o1832) ? _o1832 : (({ PVal _l1834 = pv_ct; PVal _r1834 = pn_str("void"); pn_bool(pn_eq(_l1834, _r1834)); })); }); pn_truthy(_o1831) ? _o1831 : (({ PVal _l1835 = pv_ct; PVal _r1835 = pn_str("string"); pn_bool(pn_eq(_l1835, _r1835)); })); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    PVal pv_saved = pf_fast_copy(pn_get(pv_st, pn_str("vars")));
    if (pn_truthy(pn_bool(!pn_truthy(pf_fast_block(pv_st, pn_get(pv_s, pn_str("body"))))))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    pn_set(pv_st, pn_str("vars"), pv_saved);
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l1836 = pv_k; PVal _r1836 = pn_str("For"); pn_bool(pn_eq(_l1836, _r1836)); }))) {
    PVal pv_it = pn_get(pv_s, pn_str("iter"));
    if (pn_truthy(({ PVal _l1837 = pn_get(pv_it, pn_str("k")); PVal _r1837 = pn_str("Call"); pn_bool(!pn_eq(_l1837, _r1837)); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    if (pn_truthy(({ PVal _o1838 = ({ PVal _l1839 = pn_get(pn_get(pv_it, pn_str("callee")), pn_str("k")); PVal _r1839 = pn_str("Ident"); pn_bool(!pn_eq(_l1839, _r1839)); }); pn_truthy(_o1838) ? _o1838 : (({ PVal _l1840 = pn_get(pn_get(pv_it, pn_str("callee")), pn_str("name")); PVal _r1840 = pn_str("range"); pn_bool(!pn_eq(_l1840, _r1840)); })); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    PVal pv_ia = pn_get(pv_it, pn_str("args"));
    if (pn_truthy(({ PVal _a1841 = ({ PVal _l1842 = pn_len(pv_ia); PVal _r1842 = pn_int(1LL); pn_bool(!pn_eq(_l1842, _r1842)); }); pn_truthy(_a1841) ? (({ PVal _l1843 = pn_len(pv_ia); PVal _r1843 = pn_int(2LL); pn_bool(!pn_eq(_l1843, _r1843)); })) : _a1841; }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    PVal pv_saved = pf_fast_copy(pn_get(pv_st, pn_str("vars")));
    PVal pv_q = pn_int(0LL);
    while (pn_truthy(({ PVal _l1844 = pv_q; PVal _r1844 = pn_len(pv_ia); pn_bool(pn_cmp(_l1844, _r1844) < 0); }))) {
      if (pn_truthy(({ PVal _l1845 = pf_fast_expr(pv_st, pn_get(pv_ia, pv_q)); PVal _r1845 = pn_str("int"); pn_bool(!pn_eq(_l1845, _r1845)); }))) {
        { PVal _rv = pn_bool(0); return _rv; }
      }
      pv_q = ({ PVal _l1846 = pv_q; PVal _r1846 = pn_int(1LL); pn_add(_l1846, _r1846); });
    }
    pn_set(pn_get(pv_st, pn_str("vars")), pn_get(pv_s, pn_str("var")), pn_str("int"));
    if (pn_truthy(pn_bool(!pn_truthy(pf_fast_block(pv_st, pn_get(pv_s, pn_str("body"))))))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    pn_set(pv_st, pn_str("vars"), pv_saved);
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l1847 = pv_k; PVal _r1847 = pn_str("ExprStmt"); pn_bool(pn_eq(_l1847, _r1847)); }))) {
    PVal pv_vt = pf_fast_expr(pv_st, pn_get(pv_s, pn_str("expr")));
    { PVal _rv = ({ PVal _l1848 = pv_vt; PVal _r1848 = pn_str("bad"); pn_bool(!pn_eq(_l1848, _r1848)); }); return _rv; }
  }
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_can_emit_fast(PVal pv_prog) {
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_fns = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1849 = pv_i; PVal _r1849 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1849, _r1849) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1850 = pn_get(pv_s, pn_str("k")); PVal _r1850 = pn_str("Fn"); pn_bool(pn_eq(_l1850, _r1850)); }))) {
      if (pn_truthy(pn_bool(!pn_truthy(pf_fast_scalar(pn_get(pv_s, pn_str("ret"))))))) {
        { PVal _rv = pn_bool(0); return _rv; }
      }
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l1851 = pv_j; PVal _r1851 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l1851, _r1851) < 0); }))) {
        if (pn_truthy(pn_bool(!pn_truthy(pf_fast_scalar(pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_j), pn_str("ty"))))))) {
          { PVal _rv = pn_bool(0); return _rv; }
        }
        pv_j = ({ PVal _l1852 = pv_j; PVal _r1852 = pn_int(1LL); pn_add(_l1852, _r1852); });
      }
      pn_set(pv_fns, pn_get(pv_s, pn_str("name")), pv_s);
    } else {
      if (pn_truthy(({ PVal _o1853 = ({ PVal _l1854 = pn_get(pv_s, pn_str("k")); PVal _r1854 = pn_str("Struct"); pn_bool(pn_eq(_l1854, _r1854)); }); pn_truthy(_o1853) ? _o1853 : (({ PVal _l1855 = pn_get(pv_s, pn_str("k")); PVal _r1855 = pn_str("Import"); pn_bool(pn_eq(_l1855, _r1855)); })); }))) {
        { PVal _rv = pn_bool(0); return _rv; }
      }
    }
    pv_i = ({ PVal _l1856 = pv_i; PVal _r1856 = pn_int(1LL); pn_add(_l1856, _r1856); });
  }
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1857 = pv_i; PVal _r1857 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1857, _r1857) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1858 = pn_get(pv_s, pn_str("k")); PVal _r1858 = pn_str("Fn"); pn_bool(pn_eq(_l1858, _r1858)); }))) {
      PVal pv_vars = pn_dict_new();
      PVal pv_p = pn_int(0LL);
      while (pn_truthy(({ PVal _l1859 = pv_p; PVal _r1859 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l1859, _r1859) < 0); }))) {
        pn_set(pv_vars, pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_p), pn_str("name")), pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_p), pn_str("ty")));
        pv_p = ({ PVal _l1860 = pv_p; PVal _r1860 = pn_int(1LL); pn_add(_l1860, _r1860); });
      }
      PVal pv_st = ({ PVal _d1861 = pn_dict_new(); pn_dict_set(_d1861, pn_str("vars"), pv_vars); pn_dict_set(_d1861, pn_str("fns"), pv_fns); pn_dict_set(_d1861, pn_str("ret"), pn_get(pv_s, pn_str("ret"))); _d1861; });
      if (pn_truthy(pn_bool(!pn_truthy(pf_fast_block(pv_st, pn_get(pv_s, pn_str("body"))))))) {
        { PVal _rv = pn_bool(0); return _rv; }
      }
    }
    pv_i = ({ PVal _l1862 = pv_i; PVal _r1862 = pn_int(1LL); pn_add(_l1862, _r1862); });
  }
  PVal pv_top = ({ PVal _d1863 = pn_dict_new(); pn_dict_set(_d1863, pn_str("vars"), pn_dict_new()); pn_dict_set(_d1863, pn_str("fns"), pv_fns); pn_dict_set(_d1863, pn_str("ret"), pn_str("")); _d1863; });
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1864 = pv_i; PVal _r1864 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1864, _r1864) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1865 = pn_get(pv_s, pn_str("k")); PVal _r1865 = pn_str("Fn"); pn_bool(!pn_eq(_l1865, _r1865)); }))) {
      if (pn_truthy(pn_bool(!pn_truthy(pf_fast_stmt(pv_top, pv_s))))) {
        { PVal _rv = pn_bool(0); return _rv; }
      }
    }
    pv_i = ({ PVal _l1866 = pv_i; PVal _r1866 = pn_int(1LL); pn_add(_l1866, _r1866); });
  }
  { PVal _rv = pn_bool(1); return _rv; }
  return pn_null();
}

static PVal pf_runtime_c_header(void) {
  PVal pv_s = pn_str("");
  pv_s = ({ PVal _l1867 = pv_s; PVal _r1867 = pn_str("#define _POSIX_C_SOURCE 200809L\n"); pn_add(_l1867, _r1867); });
  pv_s = ({ PVal _l1868 = pv_s; PVal _r1868 = pn_str("#include <stdio.h>\n"); pn_add(_l1868, _r1868); });
  pv_s = ({ PVal _l1869 = pv_s; PVal _r1869 = pn_str("#include <stdlib.h>\n"); pn_add(_l1869, _r1869); });
  pv_s = ({ PVal _l1870 = pv_s; PVal _r1870 = pn_str("#include <stdint.h>\n"); pn_add(_l1870, _r1870); });
  pv_s = ({ PVal _l1871 = pv_s; PVal _r1871 = pn_str("#include <string.h>\n"); pn_add(_l1871, _r1871); });
  pv_s = ({ PVal _l1872 = pv_s; PVal _r1872 = pn_str("#include <ctype.h>\n"); pn_add(_l1872, _r1872); });
  pv_s = ({ PVal _l1873 = pv_s; PVal _r1873 = pn_str("#include <math.h>\n"); pn_add(_l1873, _r1873); });
  pv_s = ({ PVal _l1874 = pv_s; PVal _r1874 = pn_str("#include <time.h>\n"); pn_add(_l1874, _r1874); });
  pv_s = ({ PVal _l1875 = pv_s; PVal _r1875 = pn_str("#include <errno.h>\n"); pn_add(_l1875, _r1875); });
  pv_s = ({ PVal _l1876 = pv_s; PVal _r1876 = pn_str("#include <setjmp.h>\n"); pn_add(_l1876, _r1876); });
  pv_s = ({ PVal _l1877 = pv_s; PVal _r1877 = pn_str("#include <dirent.h>\n"); pn_add(_l1877, _r1877); });
  pv_s = ({ PVal _l1878 = pv_s; PVal _r1878 = pn_str("#include <sys/stat.h>\n"); pn_add(_l1878, _r1878); });
  pv_s = ({ PVal _l1879 = pv_s; PVal _r1879 = pn_str("#include <sys/socket.h>\n"); pn_add(_l1879, _r1879); });
  pv_s = ({ PVal _l1880 = pv_s; PVal _r1880 = pn_str("#include <netinet/in.h>\n"); pn_add(_l1880, _r1880); });
  pv_s = ({ PVal _l1881 = pv_s; PVal _r1881 = pn_str("#include <arpa/inet.h>\n"); pn_add(_l1881, _r1881); });
  pv_s = ({ PVal _l1882 = pv_s; PVal _r1882 = pn_str("#include <unistd.h>\n"); pn_add(_l1882, _r1882); });
  pv_s = ({ PVal _l1883 = pv_s; PVal _r1883 = pn_str("#include <sys/time.h>\n"); pn_add(_l1883, _r1883); });
  pv_s = ({ PVal _l1884 = pv_s; PVal _r1884 = pn_str("#include <poll.h>\n\n"); pn_add(_l1884, _r1884); });
  pv_s = ({ PVal _l1885 = pv_s; PVal _r1885 = pn_str("static int pn_argc = 0;\nstatic char **pn_argv = NULL;\n\n"); pn_add(_l1885, _r1885); });
  pv_s = ({ PVal _l1886 = pv_s; PVal _r1886 = pn_str("typedef enum { PN_NULL=0, PN_BOOL, PN_INT, PN_FLOAT, PN_STR, PN_LIST, PN_DICT } PTag;\n"); pn_add(_l1886, _r1886); });
  pv_s = ({ PVal _l1887 = pv_s; PVal _r1887 = pn_str("typedef struct PVal PVal;\n"); pn_add(_l1887, _r1887); });
  pv_s = ({ PVal _l1888 = pv_s; PVal _r1888 = pn_str("typedef struct PStr { char *data; size_t len; } PStr;\n"); pn_add(_l1888, _r1888); });
  pv_s = ({ PVal _l1889 = pv_s; PVal _r1889 = pn_str("typedef struct PList { PVal *items; int64_t len; int64_t cap; } PList;\n"); pn_add(_l1889, _r1889); });
  pv_s = ({ PVal _l1890 = pv_s; PVal _r1890 = pn_str("typedef struct PEntry { PVal *key; PVal *val; } PEntry;\n"); pn_add(_l1890, _r1890); });
  pv_s = ({ PVal _l1891 = pv_s; PVal _r1891 = pn_str("typedef struct PDict { PVal *keys; PVal *vals; int64_t len; int64_t cap; int64_t *buckets; int64_t nbuckets; } PDict;\n"); pn_add(_l1891, _r1891); });
  pv_s = ({ PVal _l1892 = pv_s; PVal _r1892 = pn_str("struct PVal { PTag tag; union { int64_t i; double f; PStr *s; PList *l; PDict *d; } u; };\n\n"); pn_add(_l1892, _r1892); });
  pv_s = ({ PVal _l1893 = pv_s; PVal _r1893 = pn_str("static jmp_buf *pn_try_stack[128];\n"); pn_add(_l1893, _r1893); });
  pv_s = ({ PVal _l1894 = pv_s; PVal _r1894 = pn_str("static int pn_try_top = 0;\n"); pn_add(_l1894, _r1894); });
  pv_s = ({ PVal _l1895 = pv_s; PVal _r1895 = pn_str("static PVal pn_thrown_val;\n"); pn_add(_l1895, _r1895); });
  pv_s = ({ PVal _l1896 = pv_s; PVal _r1896 = pn_str("static const char *pn_thrown_msg = NULL;\n"); pn_add(_l1896, _r1896); });
  pv_s = ({ PVal _l1897 = pv_s; PVal _r1897 = pn_str("static void pn_throw_val(PVal v) {\n"); pn_add(_l1897, _r1897); });
  pv_s = ({ PVal _l1898 = pv_s; PVal _r1898 = pn_str("  pn_thrown_val = v; pn_thrown_msg = NULL;\n"); pn_add(_l1898, _r1898); });
  pv_s = ({ PVal _l1899 = pv_s; PVal _r1899 = pn_str("  if (pn_try_top > 0) longjmp(*pn_try_stack[--pn_try_top], 1);\n"); pn_add(_l1899, _r1899); });
  pv_s = ({ PVal _l1900 = pv_s; PVal _r1900 = pn_str("  fprintf(stderr, \"uncaught error\\n\"); exit(1);\n"); pn_add(_l1900, _r1900); });
  pv_s = ({ PVal _l1901 = pv_s; PVal _r1901 = pn_str("}\n"); pn_add(_l1901, _r1901); });
  pv_s = ({ PVal _l1902 = pv_s; PVal _r1902 = pn_str("static void pn_die(const char *msg) {\n"); pn_add(_l1902, _r1902); });
  pv_s = ({ PVal _l1903 = pv_s; PVal _r1903 = pn_str("  if (pn_try_top > 0) { pn_thrown_msg = msg; longjmp(*pn_try_stack[--pn_try_top], 1); }\n"); pn_add(_l1903, _r1903); });
  pv_s = ({ PVal _l1904 = pv_s; PVal _r1904 = pn_str("  fprintf(stderr, \"runtime error: %s\\n\", msg); exit(1);\n"); pn_add(_l1904, _r1904); });
  pv_s = ({ PVal _l1905 = pv_s; PVal _r1905 = pn_str("}\n"); pn_add(_l1905, _r1905); });
  pv_s = ({ PVal _l1906 = pv_s; PVal _r1906 = pn_str("static inline PVal pn_null(void) { PVal v; v.tag = PN_NULL; v.u.i = 0; return v; }\n"); pn_add(_l1906, _r1906); });
  pv_s = ({ PVal _l1907 = pv_s; PVal _r1907 = pn_str("static inline PVal pn_bool(int b) { PVal v; v.tag = PN_BOOL; v.u.i = b ? 1 : 0; return v; }\n"); pn_add(_l1907, _r1907); });
  pv_s = ({ PVal _l1908 = pv_s; PVal _r1908 = pn_str("static inline PVal pn_int(int64_t i) { PVal v; v.tag = PN_INT; v.u.i = i; return v; }\n"); pn_add(_l1908, _r1908); });
  pv_s = ({ PVal _l1909 = pv_s; PVal _r1909 = pn_str("static inline PVal pn_float(double f) { PVal v; v.tag = PN_FLOAT; v.u.f = f; return v; }\n"); pn_add(_l1909, _r1909); });
  pv_s = ({ PVal _l1910 = pv_s; PVal _r1910 = pn_str("static PStr pn_empty_str = { \"\", 0 };\n"); pn_add(_l1910, _r1910); });
  pv_s = ({ PVal _l1911 = pv_s; PVal _r1911 = pn_str("static PVal pn_str_n(const char *data, size_t len) {\n"); pn_add(_l1911, _r1911); });
  pv_s = ({ PVal _l1912 = pv_s; PVal _r1912 = pn_str("  if (len == 0) { PVal v; v.tag = PN_STR; v.u.s = &pn_empty_str; return v; }\n"); pn_add(_l1912, _r1912); });
  pv_s = ({ PVal _l1913 = pv_s; PVal _r1913 = pn_str("  PStr *ps = (PStr*)malloc(sizeof(PStr) + len + 1);\n"); pn_add(_l1913, _r1913); });
  pv_s = ({ PVal _l1914 = pv_s; PVal _r1914 = pn_str("  ps->data = (char*)(ps + 1);\n"); pn_add(_l1914, _r1914); });
  pv_s = ({ PVal _l1915 = pv_s; PVal _r1915 = pn_str("  memcpy(ps->data, data, len);\n"); pn_add(_l1915, _r1915); });
  pv_s = ({ PVal _l1916 = pv_s; PVal _r1916 = pn_str("  ps->data[len] = '\\0'; ps->len = len;\n"); pn_add(_l1916, _r1916); });
  pv_s = ({ PVal _l1917 = pv_s; PVal _r1917 = pn_str("  PVal v; v.tag = PN_STR; v.u.s = ps; return v;\n"); pn_add(_l1917, _r1917); });
  pv_s = ({ PVal _l1918 = pv_s; PVal _r1918 = pn_str("}\n"); pn_add(_l1918, _r1918); });
  pv_s = ({ PVal _l1919 = pv_s; PVal _r1919 = pn_str("static PVal pn_str(const char *c) { return pn_str_n(c ? c : \"\", c ? strlen(c) : 0); }\n"); pn_add(_l1919, _r1919); });
  pv_s = ({ PVal _l1920 = pv_s; PVal _r1920 = pn_str("static PVal pn_list_new(void) {\n"); pn_add(_l1920, _r1920); });
  pv_s = ({ PVal _l1921 = pv_s; PVal _r1921 = pn_str("  PList *pl = (PList*)malloc(sizeof(PList));\n"); pn_add(_l1921, _r1921); });
  pv_s = ({ PVal _l1922 = pv_s; PVal _r1922 = pn_str("  pl->len = 0; pl->cap = 8; pl->items = (PVal*)malloc(sizeof(PVal) * 8);\n"); pn_add(_l1922, _r1922); });
  pv_s = ({ PVal _l1923 = pv_s; PVal _r1923 = pn_str("  PVal v; v.tag = PN_LIST; v.u.l = pl; return v;\n"); pn_add(_l1923, _r1923); });
  pv_s = ({ PVal _l1924 = pv_s; PVal _r1924 = pn_str("}\n"); pn_add(_l1924, _r1924); });
  pv_s = ({ PVal _l1925 = pv_s; PVal _r1925 = pn_str("static PVal pn_list_push(PVal lv, PVal item) {\n"); pn_add(_l1925, _r1925); });
  pv_s = ({ PVal _l1926 = pv_s; PVal _r1926 = pn_str("  if (lv.tag != PN_LIST) pn_die(\"push expects array\");\n"); pn_add(_l1926, _r1926); });
  pv_s = ({ PVal _l1927 = pv_s; PVal _r1927 = pn_str("  PList *pl = lv.u.l;\n"); pn_add(_l1927, _r1927); });
  pv_s = ({ PVal _l1928 = pv_s; PVal _r1928 = pn_str("  if (pl->len >= pl->cap) { pl->cap *= 2; pl->items = (PVal*)realloc(pl->items, sizeof(PVal) * (size_t)pl->cap); }\n"); pn_add(_l1928, _r1928); });
  pv_s = ({ PVal _l1929 = pv_s; PVal _r1929 = pn_str("  pl->items[pl->len++] = item; return pn_null();\n"); pn_add(_l1929, _r1929); });
  pv_s = ({ PVal _l1930 = pv_s; PVal _r1930 = pn_str("}\n"); pn_add(_l1930, _r1930); });
  pv_s = ({ PVal _l1931 = pv_s; PVal _r1931 = pn_str("static PVal pn_list_pop(PVal lv) {\n"); pn_add(_l1931, _r1931); });
  pv_s = ({ PVal _l1932 = pv_s; PVal _r1932 = pn_str("  if (lv.tag != PN_LIST) pn_die(\"pop expects array\");\n"); pn_add(_l1932, _r1932); });
  pv_s = ({ PVal _l1933 = pv_s; PVal _r1933 = pn_str("  PList *pl = lv.u.l; if (pl->len <= 0) pn_die(\"pop from empty array\");\n"); pn_add(_l1933, _r1933); });
  pv_s = ({ PVal _l1934 = pv_s; PVal _r1934 = pn_str("  return pl->items[--pl->len];\n"); pn_add(_l1934, _r1934); });
  pv_s = ({ PVal _l1935 = pv_s; PVal _r1935 = pn_str("}\n"); pn_add(_l1935, _r1935); });
  pv_s = ({ PVal _l1936 = pv_s; PVal _r1936 = pn_str("static PVal pn_dict_new(void) {\n"); pn_add(_l1936, _r1936); });
  pv_s = ({ PVal _l1937 = pv_s; PVal _r1937 = pn_str("  PDict *pd = (PDict*)malloc(sizeof(PDict));\n"); pn_add(_l1937, _r1937); });
  pv_s = ({ PVal _l1938 = pv_s; PVal _r1938 = pn_str("  pd->len = 0; pd->cap = 8; pd->buckets = NULL; pd->nbuckets = 0;\n"); pn_add(_l1938, _r1938); });
  pv_s = ({ PVal _l1939 = pv_s; PVal _r1939 = pn_str("  pd->keys = (PVal*)malloc(sizeof(PVal) * 8);\n"); pn_add(_l1939, _r1939); });
  pv_s = ({ PVal _l1940 = pv_s; PVal _r1940 = pn_str("  pd->vals = (PVal*)malloc(sizeof(PVal) * 8);\n"); pn_add(_l1940, _r1940); });
  pv_s = ({ PVal _l1941 = pv_s; PVal _r1941 = pn_str("  PVal v; v.tag = PN_DICT; v.u.d = pd; return v;\n"); pn_add(_l1941, _r1941); });
  pv_s = ({ PVal _l1942 = pv_s; PVal _r1942 = pn_str("}\n"); pn_add(_l1942, _r1942); });
  pv_s = ({ PVal _l1943 = pv_s; PVal _r1943 = pn_str("static inline int pn_truthy(PVal v) {\n"); pn_add(_l1943, _r1943); });
  pv_s = ({ PVal _l1944 = pv_s; PVal _r1944 = pn_str("  switch (v.tag) {\n"); pn_add(_l1944, _r1944); });
  pv_s = ({ PVal _l1945 = pv_s; PVal _r1945 = pn_str("    case PN_NULL: return 0;\n"); pn_add(_l1945, _r1945); });
  pv_s = ({ PVal _l1946 = pv_s; PVal _r1946 = pn_str("    case PN_BOOL: case PN_INT: return v.u.i != 0;\n"); pn_add(_l1946, _r1946); });
  pv_s = ({ PVal _l1947 = pv_s; PVal _r1947 = pn_str("    case PN_FLOAT: return v.u.f != 0.0;\n"); pn_add(_l1947, _r1947); });
  pv_s = ({ PVal _l1948 = pv_s; PVal _r1948 = pn_str("    case PN_STR: return v.u.s->len != 0;\n"); pn_add(_l1948, _r1948); });
  pv_s = ({ PVal _l1949 = pv_s; PVal _r1949 = pn_str("    case PN_LIST: return v.u.l->len != 0;\n"); pn_add(_l1949, _r1949); });
  pv_s = ({ PVal _l1950 = pv_s; PVal _r1950 = pn_str("    case PN_DICT: return 1;\n"); pn_add(_l1950, _r1950); });
  pv_s = ({ PVal _l1951 = pv_s; PVal _r1951 = pn_str("  } return 0;\n"); pn_add(_l1951, _r1951); });
  pv_s = ({ PVal _l1952 = pv_s; PVal _r1952 = pn_str("}\n"); pn_add(_l1952, _r1952); });
  pv_s = ({ PVal _l1953 = pv_s; PVal _r1953 = pn_str("static int pn_eq(PVal a, PVal b) {\n"); pn_add(_l1953, _r1953); });
  pv_s = ({ PVal _l1954 = pv_s; PVal _r1954 = pn_str("  if (a.tag == PN_NULL && b.tag == PN_NULL) return 1;\n"); pn_add(_l1954, _r1954); });
  pv_s = ({ PVal _l1955 = pv_s; PVal _r1955 = pn_str("  if (a.tag == PN_BOOL && b.tag == PN_BOOL) return a.u.i == b.u.i;\n"); pn_add(_l1955, _r1955); });
  pv_s = ({ PVal _l1956 = pv_s; PVal _r1956 = pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) return a.u.i == b.u.i;\n"); pn_add(_l1956, _r1956); });
  pv_s = ({ PVal _l1957 = pv_s; PVal _r1957 = pn_str("  if (a.tag == PN_FLOAT && b.tag == PN_FLOAT) return a.u.f == b.u.f;\n"); pn_add(_l1957, _r1957); });
  pv_s = ({ PVal _l1958 = pv_s; PVal _r1958 = pn_str("  if (a.tag == PN_INT && b.tag == PN_FLOAT) return (double)a.u.i == b.u.f;\n"); pn_add(_l1958, _r1958); });
  pv_s = ({ PVal _l1959 = pv_s; PVal _r1959 = pn_str("  if (a.tag == PN_FLOAT && b.tag == PN_INT) return a.u.f == (double)b.u.i;\n"); pn_add(_l1959, _r1959); });
  pv_s = ({ PVal _l1960 = pv_s; PVal _r1960 = pn_str("  if (a.tag == PN_STR && b.tag == PN_STR) return a.u.s->len == b.u.s->len && (a.u.s->len == 0 || memcmp(a.u.s->data, b.u.s->data, a.u.s->len) == 0);\n"); pn_add(_l1960, _r1960); });
  pv_s = ({ PVal _l1961 = pv_s; PVal _r1961 = pn_str("  if (a.tag == PN_LIST && b.tag == PN_LIST) {\n"); pn_add(_l1961, _r1961); });
  pv_s = ({ PVal _l1962 = pv_s; PVal _r1962 = pn_str("    if (a.u.l->len != b.u.l->len) return 0;\n"); pn_add(_l1962, _r1962); });
  pv_s = ({ PVal _l1963 = pv_s; PVal _r1963 = pn_str("    for (int64_t i = 0; i < a.u.l->len; i++) if (!pn_eq(a.u.l->items[i], b.u.l->items[i])) return 0;\n"); pn_add(_l1963, _r1963); });
  pv_s = ({ PVal _l1964 = pv_s; PVal _r1964 = pn_str("    return 1;\n"); pn_add(_l1964, _r1964); });
  pv_s = ({ PVal _l1965 = pv_s; PVal _r1965 = pn_str("  }\n"); pn_add(_l1965, _r1965); });
  pv_s = ({ PVal _l1966 = pv_s; PVal _r1966 = pn_str("  if (a.tag == PN_DICT && b.tag == PN_DICT) {\n"); pn_add(_l1966, _r1966); });
  pv_s = ({ PVal _l1967 = pv_s; PVal _r1967 = pn_str("    if (a.u.d->len != b.u.d->len) return 0;\n"); pn_add(_l1967, _r1967); });
  pv_s = ({ PVal _l1968 = pv_s; PVal _r1968 = pn_str("    for (int64_t i = 0; i < a.u.d->len; i++) {\n"); pn_add(_l1968, _r1968); });
  pv_s = ({ PVal _l1969 = pv_s; PVal _r1969 = pn_str("      int found = 0;\n"); pn_add(_l1969, _r1969); });
  pv_s = ({ PVal _l1970 = pv_s; PVal _r1970 = pn_str("      for (int64_t j = 0; j < b.u.d->len; j++) if (pn_eq(a.u.d->keys[i], b.u.d->keys[j])) { if (!pn_eq(a.u.d->vals[i], b.u.d->vals[j])) return 0; found = 1; break; }\n"); pn_add(_l1970, _r1970); });
  pv_s = ({ PVal _l1971 = pv_s; PVal _r1971 = pn_str("      if (!found) return 0;\n"); pn_add(_l1971, _r1971); });
  pv_s = ({ PVal _l1972 = pv_s; PVal _r1972 = pn_str("    } return 1;\n"); pn_add(_l1972, _r1972); });
  pv_s = ({ PVal _l1973 = pv_s; PVal _r1973 = pn_str("  }\n"); pn_add(_l1973, _r1973); });
  pv_s = ({ PVal _l1974 = pv_s; PVal _r1974 = pn_str("  return 0;\n"); pn_add(_l1974, _r1974); });
  pv_s = ({ PVal _l1975 = pv_s; PVal _r1975 = pn_str("}\n"); pn_add(_l1975, _r1975); });
  pv_s = ({ PVal _l1976 = pv_s; PVal _r1976 = pn_str("static uint64_t pn_mix64(uint64_t x) {\n"); pn_add(_l1976, _r1976); });
  pv_s = ({ PVal _l1977 = pv_s; PVal _r1977 = pn_str("  x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;\n"); pn_add(_l1977, _r1977); });
  pv_s = ({ PVal _l1978 = pv_s; PVal _r1978 = pn_str("  x ^= x >> 27; x *= 0x94d049bb133111ebULL;\n"); pn_add(_l1978, _r1978); });
  pv_s = ({ PVal _l1979 = pv_s; PVal _r1979 = pn_str("  return x ^ (x >> 31);\n"); pn_add(_l1979, _r1979); });
  pv_s = ({ PVal _l1980 = pv_s; PVal _r1980 = pn_str("}\n"); pn_add(_l1980, _r1980); });
  pv_s = ({ PVal _l1981 = pv_s; PVal _r1981 = pn_str("static int pn_hash_key(PVal k, uint64_t *out) {\n"); pn_add(_l1981, _r1981); });
  pv_s = ({ PVal _l1982 = pv_s; PVal _r1982 = pn_str("  if (k.tag == PN_STR) {\n"); pn_add(_l1982, _r1982); });
  pv_s = ({ PVal _l1983 = pv_s; PVal _r1983 = pn_str("    uint64_t h = 1469598103934665603ULL;\n"); pn_add(_l1983, _r1983); });
  pv_s = ({ PVal _l1984 = pv_s; PVal _r1984 = pn_str("    const unsigned char *p = (const unsigned char*)k.u.s->data;\n"); pn_add(_l1984, _r1984); });
  pv_s = ({ PVal _l1985 = pv_s; PVal _r1985 = pn_str("    for (size_t i = 0; i < k.u.s->len; i++) { h ^= p[i]; h *= 1099511628211ULL; }\n"); pn_add(_l1985, _r1985); });
  pv_s = ({ PVal _l1986 = pv_s; PVal _r1986 = pn_str("    *out = h; return 1;\n"); pn_add(_l1986, _r1986); });
  pv_s = ({ PVal _l1987 = pv_s; PVal _r1987 = pn_str("  }\n"); pn_add(_l1987, _r1987); });
  pv_s = ({ PVal _l1988 = pv_s; PVal _r1988 = pn_str("  if (k.tag == PN_INT) { *out = pn_mix64((uint64_t)k.u.i ^ 0x11111111ULL); return 1; }\n"); pn_add(_l1988, _r1988); });
  pv_s = ({ PVal _l1989 = pv_s; PVal _r1989 = pn_str("  if (k.tag == PN_FLOAT) {\n"); pn_add(_l1989, _r1989); });
  pv_s = ({ PVal _l1990 = pv_s; PVal _r1990 = pn_str("    double f = k.u.f;\n"); pn_add(_l1990, _r1990); });
  pv_s = ({ PVal _l1991 = pv_s; PVal _r1991 = pn_str("    if (f == 0.0) f = 0.0;\n"); pn_add(_l1991, _r1991); });
  pv_s = ({ PVal _l1992 = pv_s; PVal _r1992 = pn_str("    if (isfinite(f) && floor(f) == f && f >= -9223372036854774784.0 && f <= 9223372036854774784.0) {\n"); pn_add(_l1992, _r1992); });
  pv_s = ({ PVal _l1993 = pv_s; PVal _r1993 = pn_str("      *out = pn_mix64((uint64_t)(int64_t)f ^ 0x11111111ULL); return 1;\n"); pn_add(_l1993, _r1993); });
  pv_s = ({ PVal _l1994 = pv_s; PVal _r1994 = pn_str("    }\n"); pn_add(_l1994, _r1994); });
  pv_s = ({ PVal _l1995 = pv_s; PVal _r1995 = pn_str("    uint64_t bits = 0; memcpy(&bits, &f, sizeof(bits));\n"); pn_add(_l1995, _r1995); });
  pv_s = ({ PVal _l1996 = pv_s; PVal _r1996 = pn_str("    *out = pn_mix64(bits ^ 0x22222222ULL); return 1;\n"); pn_add(_l1996, _r1996); });
  pv_s = ({ PVal _l1997 = pv_s; PVal _r1997 = pn_str("  }\n"); pn_add(_l1997, _r1997); });
  pv_s = ({ PVal _l1998 = pv_s; PVal _r1998 = pn_str("  if (k.tag == PN_BOOL) { *out = pn_mix64((uint64_t)k.u.i ^ 0x33333333ULL); return 1; }\n"); pn_add(_l1998, _r1998); });
  pv_s = ({ PVal _l1999 = pv_s; PVal _r1999 = pn_str("  if (k.tag == PN_NULL) { *out = 0x44444444ULL; return 1; }\n"); pn_add(_l1999, _r1999); });
  pv_s = ({ PVal _l2000 = pv_s; PVal _r2000 = pn_str("  return 0;\n"); pn_add(_l2000, _r2000); });
  pv_s = ({ PVal _l2001 = pv_s; PVal _r2001 = pn_str("}\n"); pn_add(_l2001, _r2001); });
  pv_s = ({ PVal _l2002 = pv_s; PVal _r2002 = pn_str("static void pn_dict_rehash(PDict *pd, int64_t nb) {\n"); pn_add(_l2002, _r2002); });
  pv_s = ({ PVal _l2003 = pv_s; PVal _r2003 = pn_str("  int64_t *b = (int64_t*)calloc((size_t)nb, sizeof(int64_t));\n"); pn_add(_l2003, _r2003); });
  pv_s = ({ PVal _l2004 = pv_s; PVal _r2004 = pn_str("  uint64_t mask = (uint64_t)(nb - 1);\n"); pn_add(_l2004, _r2004); });
  pv_s = ({ PVal _l2005 = pv_s; PVal _r2005 = pn_str("  for (int64_t i = 0; i < pd->len; i++) {\n"); pn_add(_l2005, _r2005); });
  pv_s = ({ PVal _l2006 = pv_s; PVal _r2006 = pn_str("    uint64_t h = 0; if (!pn_hash_key(pd->keys[i], &h)) continue;\n"); pn_add(_l2006, _r2006); });
  pv_s = ({ PVal _l2007 = pv_s; PVal _r2007 = pn_str("    uint64_t slot = h & mask;\n"); pn_add(_l2007, _r2007); });
  pv_s = ({ PVal _l2008 = pv_s; PVal _r2008 = pn_str("    while (b[slot] != 0) slot = (slot + 1) & mask;\n"); pn_add(_l2008, _r2008); });
  pv_s = ({ PVal _l2009 = pv_s; PVal _r2009 = pn_str("    b[slot] = i + 1;\n"); pn_add(_l2009, _r2009); });
  pv_s = ({ PVal _l2010 = pv_s; PVal _r2010 = pn_str("  }\n"); pn_add(_l2010, _r2010); });
  pv_s = ({ PVal _l2011 = pv_s; PVal _r2011 = pn_str("  free(pd->buckets); pd->buckets = b; pd->nbuckets = nb;\n"); pn_add(_l2011, _r2011); });
  pv_s = ({ PVal _l2012 = pv_s; PVal _r2012 = pn_str("}\n"); pn_add(_l2012, _r2012); });
  pv_s = ({ PVal _l2013 = pv_s; PVal _r2013 = pn_str("static int64_t pn_dict_find(PDict *pd, PVal k) {\n"); pn_add(_l2013, _r2013); });
  pv_s = ({ PVal _l2014 = pv_s; PVal _r2014 = pn_str("  if (pd->buckets) {\n"); pn_add(_l2014, _r2014); });
  pv_s = ({ PVal _l2015 = pv_s; PVal _r2015 = pn_str("    uint64_t h = 0;\n"); pn_add(_l2015, _r2015); });
  pv_s = ({ PVal _l2016 = pv_s; PVal _r2016 = pn_str("    if (pn_hash_key(k, &h)) {\n"); pn_add(_l2016, _r2016); });
  pv_s = ({ PVal _l2017 = pv_s; PVal _r2017 = pn_str("      uint64_t mask = (uint64_t)(pd->nbuckets - 1);\n"); pn_add(_l2017, _r2017); });
  pv_s = ({ PVal _l2018 = pv_s; PVal _r2018 = pn_str("      uint64_t slot = h & mask;\n"); pn_add(_l2018, _r2018); });
  pv_s = ({ PVal _l2019 = pv_s; PVal _r2019 = pn_str("      while (pd->buckets[slot] != 0) {\n"); pn_add(_l2019, _r2019); });
  pv_s = ({ PVal _l2020 = pv_s; PVal _r2020 = pn_str("        int64_t idx = pd->buckets[slot] - 1;\n"); pn_add(_l2020, _r2020); });
  pv_s = ({ PVal _l2021 = pv_s; PVal _r2021 = pn_str("        if (pn_eq(pd->keys[idx], k)) return idx;\n"); pn_add(_l2021, _r2021); });
  pv_s = ({ PVal _l2022 = pv_s; PVal _r2022 = pn_str("        slot = (slot + 1) & mask;\n"); pn_add(_l2022, _r2022); });
  pv_s = ({ PVal _l2023 = pv_s; PVal _r2023 = pn_str("      }\n"); pn_add(_l2023, _r2023); });
  pv_s = ({ PVal _l2024 = pv_s; PVal _r2024 = pn_str("      return -1;\n"); pn_add(_l2024, _r2024); });
  pv_s = ({ PVal _l2025 = pv_s; PVal _r2025 = pn_str("    }\n"); pn_add(_l2025, _r2025); });
  pv_s = ({ PVal _l2026 = pv_s; PVal _r2026 = pn_str("  }\n"); pn_add(_l2026, _r2026); });
  pv_s = ({ PVal _l2027 = pv_s; PVal _r2027 = pn_str("  for (int64_t i = 0; i < pd->len; i++) if (pn_eq(pd->keys[i], k)) return i;\n"); pn_add(_l2027, _r2027); });
  pv_s = ({ PVal _l2028 = pv_s; PVal _r2028 = pn_str("  return -1;\n"); pn_add(_l2028, _r2028); });
  pv_s = ({ PVal _l2029 = pv_s; PVal _r2029 = pn_str("}\n"); pn_add(_l2029, _r2029); });
  pv_s = ({ PVal _l2030 = pv_s; PVal _r2030 = pn_str("static PVal pn_dict_set(PVal dv, PVal k, PVal v) {\n"); pn_add(_l2030, _r2030); });
  pv_s = ({ PVal _l2031 = pv_s; PVal _r2031 = pn_str("  if (dv.tag != PN_DICT) pn_die(\"dict set expects dict\");\n"); pn_add(_l2031, _r2031); });
  pv_s = ({ PVal _l2032 = pv_s; PVal _r2032 = pn_str("  PDict *pd = dv.u.d;\n"); pn_add(_l2032, _r2032); });
  pv_s = ({ PVal _l2033 = pv_s; PVal _r2033 = pn_str("  int64_t idx = pn_dict_find(pd, k);\n"); pn_add(_l2033, _r2033); });
  pv_s = ({ PVal _l2034 = pv_s; PVal _r2034 = pn_str("  if (idx >= 0) { pd->vals[idx] = v; return v; }\n"); pn_add(_l2034, _r2034); });
  pv_s = ({ PVal _l2035 = pv_s; PVal _r2035 = pn_str("  if (pd->len >= pd->cap) { pd->cap *= 2; pd->keys = (PVal*)realloc(pd->keys, sizeof(PVal) * (size_t)pd->cap); pd->vals = (PVal*)realloc(pd->vals, sizeof(PVal) * (size_t)pd->cap); }\n"); pn_add(_l2035, _r2035); });
  pv_s = ({ PVal _l2036 = pv_s; PVal _r2036 = pn_str("  int64_t ni = pd->len;\n"); pn_add(_l2036, _r2036); });
  pv_s = ({ PVal _l2037 = pv_s; PVal _r2037 = pn_str("  pd->keys[ni] = k; pd->vals[ni] = v; pd->len++;\n"); pn_add(_l2037, _r2037); });
  pv_s = ({ PVal _l2038 = pv_s; PVal _r2038 = pn_str("  if (!pd->buckets && pd->len >= 12) { pn_dict_rehash(pd, 32); }\n"); pn_add(_l2038, _r2038); });
  pv_s = ({ PVal _l2039 = pv_s; PVal _r2039 = pn_str("  else if (pd->buckets) {\n"); pn_add(_l2039, _r2039); });
  pv_s = ({ PVal _l2040 = pv_s; PVal _r2040 = pn_str("    if (pd->len * 2 >= pd->nbuckets) pn_dict_rehash(pd, pd->nbuckets * 2);\n"); pn_add(_l2040, _r2040); });
  pv_s = ({ PVal _l2041 = pv_s; PVal _r2041 = pn_str("    else {\n"); pn_add(_l2041, _r2041); });
  pv_s = ({ PVal _l2042 = pv_s; PVal _r2042 = pn_str("      uint64_t h = 0;\n"); pn_add(_l2042, _r2042); });
  pv_s = ({ PVal _l2043 = pv_s; PVal _r2043 = pn_str("      if (pn_hash_key(k, &h)) {\n"); pn_add(_l2043, _r2043); });
  pv_s = ({ PVal _l2044 = pv_s; PVal _r2044 = pn_str("        uint64_t mask = (uint64_t)(pd->nbuckets - 1);\n"); pn_add(_l2044, _r2044); });
  pv_s = ({ PVal _l2045 = pv_s; PVal _r2045 = pn_str("        uint64_t slot = h & mask;\n"); pn_add(_l2045, _r2045); });
  pv_s = ({ PVal _l2046 = pv_s; PVal _r2046 = pn_str("        while (pd->buckets[slot] != 0) slot = (slot + 1) & mask;\n"); pn_add(_l2046, _r2046); });
  pv_s = ({ PVal _l2047 = pv_s; PVal _r2047 = pn_str("        pd->buckets[slot] = ni + 1;\n"); pn_add(_l2047, _r2047); });
  pv_s = ({ PVal _l2048 = pv_s; PVal _r2048 = pn_str("      }\n"); pn_add(_l2048, _r2048); });
  pv_s = ({ PVal _l2049 = pv_s; PVal _r2049 = pn_str("    }\n"); pn_add(_l2049, _r2049); });
  pv_s = ({ PVal _l2050 = pv_s; PVal _r2050 = pn_str("  }\n"); pn_add(_l2050, _r2050); });
  pv_s = ({ PVal _l2051 = pv_s; PVal _r2051 = pn_str("  return v;\n"); pn_add(_l2051, _r2051); });
  pv_s = ({ PVal _l2052 = pv_s; PVal _r2052 = pn_str("}\n"); pn_add(_l2052, _r2052); });
  pv_s = ({ PVal _l2053 = pv_s; PVal _r2053 = pn_str("static PVal pn_dict_get(PVal dv, PVal k) {\n"); pn_add(_l2053, _r2053); });
  pv_s = ({ PVal _l2054 = pv_s; PVal _r2054 = pn_str("  if (dv.tag != PN_DICT) pn_die(\"dict get expects dict\");\n"); pn_add(_l2054, _r2054); });
  pv_s = ({ PVal _l2055 = pv_s; PVal _r2055 = pn_str("  PDict *pd = dv.u.d;\n"); pn_add(_l2055, _r2055); });
  pv_s = ({ PVal _l2056 = pv_s; PVal _r2056 = pn_str("  int64_t idx = pn_dict_find(pd, k);\n"); pn_add(_l2056, _r2056); });
  pv_s = ({ PVal _l2057 = pv_s; PVal _r2057 = pn_str("  return idx >= 0 ? pd->vals[idx] : pn_null();\n"); pn_add(_l2057, _r2057); });
  pv_s = ({ PVal _l2058 = pv_s; PVal _r2058 = pn_str("}\n"); pn_add(_l2058, _r2058); });
  pv_s = ({ PVal _l2059 = pv_s; PVal _r2059 = pn_str("static PVal pn_dict_has(PVal dv, PVal k) {\n"); pn_add(_l2059, _r2059); });
  pv_s = ({ PVal _l2060 = pv_s; PVal _r2060 = pn_str("  if (dv.tag != PN_DICT) return pn_bool(0);\n"); pn_add(_l2060, _r2060); });
  pv_s = ({ PVal _l2061 = pv_s; PVal _r2061 = pn_str("  return pn_bool(pn_dict_find(dv.u.d, k) >= 0);\n"); pn_add(_l2061, _r2061); });
  pv_s = ({ PVal _l2062 = pv_s; PVal _r2062 = pn_str("}\n"); pn_add(_l2062, _r2062); });
  pv_s = ({ PVal _l2063 = pv_s; PVal _r2063 = pn_str("typedef struct PBuf { char *data; size_t len; size_t cap; } PBuf;\n"); pn_add(_l2063, _r2063); });
  pv_s = ({ PVal _l2064 = pv_s; PVal _r2064 = pn_str("static void pb_add(PBuf *b, const char *s, size_t n) {\n"); pn_add(_l2064, _r2064); });
  pv_s = ({ PVal _l2065 = pv_s; PVal _r2065 = pn_str("  if (b->len + n + 1 > b->cap) { size_t nc = b->cap ? b->cap * 2 : 64; while (nc < b->len + n + 1) nc *= 2; b->data = (char*)realloc(b->data, nc); b->cap = nc; }\n"); pn_add(_l2065, _r2065); });
  pv_s = ({ PVal _l2066 = pv_s; PVal _r2066 = pn_str("  if (n > 0) memcpy(b->data + b->len, s, n); b->len += n; b->data[b->len] = '\\0';\n"); pn_add(_l2066, _r2066); });
  pv_s = ({ PVal _l2067 = pv_s; PVal _r2067 = pn_str("}\n"); pn_add(_l2067, _r2067); });
  pv_s = ({ PVal _l2068 = pv_s; PVal _r2068 = pn_str("static void pn_fmt(PBuf *b, PVal v) {\n"); pn_add(_l2068, _r2068); });
  pv_s = ({ PVal _l2069 = pv_s; PVal _r2069 = pn_str("  char tmp[128];\n"); pn_add(_l2069, _r2069); });
  pv_s = ({ PVal _l2070 = pv_s; PVal _r2070 = pn_str("  switch (v.tag) {\n"); pn_add(_l2070, _r2070); });
  pv_s = ({ PVal _l2071 = pv_s; PVal _r2071 = pn_str("    case PN_NULL: pb_add(b, \"null\", 4); break;\n"); pn_add(_l2071, _r2071); });
  pv_s = ({ PVal _l2072 = pv_s; PVal _r2072 = pn_str("    case PN_BOOL: if (v.u.i) pb_add(b, \"true\", 4); else pb_add(b, \"false\", 5); break;\n"); pn_add(_l2072, _r2072); });
  pv_s = ({ PVal _l2073 = pv_s; PVal _r2073 = pn_str("    case PN_INT: snprintf(tmp, sizeof(tmp), \"%lld\", (long long)v.u.i); pb_add(b, tmp, strlen(tmp)); break;\n"); pn_add(_l2073, _r2073); });
  pv_s = ({ PVal _l2074 = pv_s; PVal _r2074 = pn_str("    case PN_FLOAT: {\n"); pn_add(_l2074, _r2074); });
  pv_s = ({ PVal _l2075 = pv_s; PVal _r2075 = pn_str("      snprintf(tmp, sizeof(tmp), \"%.15g\", v.u.f);\n"); pn_add(_l2075, _r2075); });
  pv_s = ({ PVal _l2076 = pv_s; PVal _r2076 = pn_str("      if (!strchr(tmp, '.') && !strchr(tmp, 'e') && !strchr(tmp, 'E') && isfinite(v.u.f)) strcat(tmp, \".0\");\n"); pn_add(_l2076, _r2076); });
  pv_s = ({ PVal _l2077 = pv_s; PVal _r2077 = pn_str("      pb_add(b, tmp, strlen(tmp)); break;\n"); pn_add(_l2077, _r2077); });
  pv_s = ({ PVal _l2078 = pv_s; PVal _r2078 = pn_str("    }\n"); pn_add(_l2078, _r2078); });
  pv_s = ({ PVal _l2079 = pv_s; PVal _r2079 = pn_str("    case PN_STR: pb_add(b, v.u.s->data, v.u.s->len); break;\n"); pn_add(_l2079, _r2079); });
  pv_s = ({ PVal _l2080 = pv_s; PVal _r2080 = pn_str("    case PN_LIST: {\n"); pn_add(_l2080, _r2080); });
  pv_s = ({ PVal _l2081 = pv_s; PVal _r2081 = pn_str("      pb_add(b, \"[\", 1);\n"); pn_add(_l2081, _r2081); });
  pv_s = ({ PVal _l2082 = pv_s; PVal _r2082 = pn_str("      for (int64_t i = 0; i < v.u.l->len; i++) { if (i > 0) pb_add(b, \", \", 2); pn_fmt(b, v.u.l->items[i]); }\n"); pn_add(_l2082, _r2082); });
  pv_s = ({ PVal _l2083 = pv_s; PVal _r2083 = pn_str("      pb_add(b, \"]\", 1); break;\n"); pn_add(_l2083, _r2083); });
  pv_s = ({ PVal _l2084 = pv_s; PVal _r2084 = pn_str("    }\n"); pn_add(_l2084, _r2084); });
  pv_s = ({ PVal _l2085 = pv_s; PVal _r2085 = pn_str("    case PN_DICT: {\n"); pn_add(_l2085, _r2085); });
  pv_s = ({ PVal _l2086 = pv_s; PVal _r2086 = pn_str("      pb_add(b, \"{\", 1);\n"); pn_add(_l2086, _r2086); });
  pv_s = ({ PVal _l2087 = pv_s; PVal _r2087 = pn_str("      for (int64_t i = 0; i < v.u.d->len; i++) { if (i > 0) pb_add(b, \", \", 2); pn_fmt(b, v.u.d->keys[i]); pb_add(b, \": \", 2); pn_fmt(b, v.u.d->vals[i]); }\n"); pn_add(_l2087, _r2087); });
  pv_s = ({ PVal _l2088 = pv_s; PVal _r2088 = pn_str("      pb_add(b, \"}\", 1); break;\n"); pn_add(_l2088, _r2088); });
  pv_s = ({ PVal _l2089 = pv_s; PVal _r2089 = pn_str("    }\n"); pn_add(_l2089, _r2089); });
  pv_s = ({ PVal _l2090 = pv_s; PVal _r2090 = pn_str("  }\n"); pn_add(_l2090, _r2090); });
  pv_s = ({ PVal _l2091 = pv_s; PVal _r2091 = pn_str("}\n"); pn_add(_l2091, _r2091); });
  pv_s = ({ PVal _l2092 = pv_s; PVal _r2092 = pn_str("static PVal pn_to_str(PVal v) { if (v.tag == PN_STR) return v; PBuf b = {NULL,0,0}; pn_fmt(&b, v); PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r; }\n"); pn_add(_l2092, _r2092); });
  pv_s = ({ PVal _l2093 = pv_s; PVal _r2093 = pn_str("static PVal pn_print(PVal *args, int n) {\n"); pn_add(_l2093, _r2093); });
  pv_s = ({ PVal _l2094 = pv_s; PVal _r2094 = pn_str("  for (int i = 0; i < n; i++) { if (i > 0) putchar(' '); PVal s = pn_to_str(args[i]); fwrite(s.u.s->data, 1, s.u.s->len, stdout); }\n"); pn_add(_l2094, _r2094); });
  pv_s = ({ PVal _l2095 = pv_s; PVal _r2095 = pn_str("  putchar('\\n'); fflush(stdout); return pn_null();\n"); pn_add(_l2095, _r2095); });
  pv_s = ({ PVal _l2096 = pv_s; PVal _r2096 = pn_str("}\n"); pn_add(_l2096, _r2096); });
  pv_s = ({ PVal _l2097 = pv_s; PVal _r2097 = pn_str("static double pn_num(PVal v) { if (v.tag == PN_INT) return (double)v.u.i; if (v.tag == PN_FLOAT) return v.u.f; pn_die(\"expected number\"); return 0.0; }\n"); pn_add(_l2097, _r2097); });
  pv_s = ({ PVal _l2098 = pv_s; PVal _r2098 = pn_str("static PVal pn_add(PVal a, PVal b) {\n"); pn_add(_l2098, _r2098); });
  pv_s = ({ PVal _l2099 = pv_s; PVal _r2099 = pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i + b.u.i);\n"); pn_add(_l2099, _r2099); });
  pv_s = ({ PVal _l2100 = pv_s; PVal _r2100 = pn_str("  if (a.tag == PN_STR || b.tag == PN_STR) {\n"); pn_add(_l2100, _r2100); });
  pv_s = ({ PVal _l2101 = pv_s; PVal _r2101 = pn_str("    PVal sa = pn_to_str(a), sb = pn_to_str(b);\n"); pn_add(_l2101, _r2101); });
  pv_s = ({ PVal _l2102 = pv_s; PVal _r2102 = pn_str("    size_t nl = sa.u.s->len + sb.u.s->len;\n"); pn_add(_l2102, _r2102); });
  pv_s = ({ PVal _l2103 = pv_s; PVal _r2103 = pn_str("    if (nl == 0) { PVal r; r.tag = PN_STR; r.u.s = &pn_empty_str; return r; }\n"); pn_add(_l2103, _r2103); });
  pv_s = ({ PVal _l2104 = pv_s; PVal _r2104 = pn_str("    PStr *ps = (PStr*)malloc(sizeof(PStr) + nl + 1);\n"); pn_add(_l2104, _r2104); });
  pv_s = ({ PVal _l2105 = pv_s; PVal _r2105 = pn_str("    ps->data = (char*)(ps + 1); ps->len = nl;\n"); pn_add(_l2105, _r2105); });
  pv_s = ({ PVal _l2106 = pv_s; PVal _r2106 = pn_str("    if (sa.u.s->len > 0) memcpy(ps->data, sa.u.s->data, sa.u.s->len);\n"); pn_add(_l2106, _r2106); });
  pv_s = ({ PVal _l2107 = pv_s; PVal _r2107 = pn_str("    if (sb.u.s->len > 0) memcpy(ps->data + sa.u.s->len, sb.u.s->data, sb.u.s->len);\n"); pn_add(_l2107, _r2107); });
  pv_s = ({ PVal _l2108 = pv_s; PVal _r2108 = pn_str("    ps->data[nl] = '\\0';\n"); pn_add(_l2108, _r2108); });
  pv_s = ({ PVal _l2109 = pv_s; PVal _r2109 = pn_str("    PVal r; r.tag = PN_STR; r.u.s = ps; return r;\n"); pn_add(_l2109, _r2109); });
  pv_s = ({ PVal _l2110 = pv_s; PVal _r2110 = pn_str("  }\n"); pn_add(_l2110, _r2110); });
  pv_s = ({ PVal _l2111 = pv_s; PVal _r2111 = pn_str("  if (a.tag == PN_LIST && b.tag == PN_LIST) {\n"); pn_add(_l2111, _r2111); });
  pv_s = ({ PVal _l2112 = pv_s; PVal _r2112 = pn_str("    PVal r = pn_list_new();\n"); pn_add(_l2112, _r2112); });
  pv_s = ({ PVal _l2113 = pv_s; PVal _r2113 = pn_str("    for (int64_t i = 0; i < a.u.l->len; i++) pn_list_push(r, a.u.l->items[i]);\n"); pn_add(_l2113, _r2113); });
  pv_s = ({ PVal _l2114 = pv_s; PVal _r2114 = pn_str("    for (int64_t i = 0; i < b.u.l->len; i++) pn_list_push(r, b.u.l->items[i]);\n"); pn_add(_l2114, _r2114); });
  pv_s = ({ PVal _l2115 = pv_s; PVal _r2115 = pn_str("    return r;\n"); pn_add(_l2115, _r2115); });
  pv_s = ({ PVal _l2116 = pv_s; PVal _r2116 = pn_str("  }\n"); pn_add(_l2116, _r2116); });
  pv_s = ({ PVal _l2117 = pv_s; PVal _r2117 = pn_str("  return pn_float(pn_num(a) + pn_num(b));\n"); pn_add(_l2117, _r2117); });
  pv_s = ({ PVal _l2118 = pv_s; PVal _r2118 = pn_str("}\n"); pn_add(_l2118, _r2118); });
  pv_s = ({ PVal _l2119 = pv_s; PVal _r2119 = pn_str("static PVal pn_sub(PVal a, PVal b) { if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i - b.u.i); return pn_float(pn_num(a) - pn_num(b)); }\n"); pn_add(_l2119, _r2119); });
  pv_s = ({ PVal _l2120 = pv_s; PVal _r2120 = pn_str("static PVal pn_mul(PVal a, PVal b) { if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i * b.u.i); return pn_float(pn_num(a) * pn_num(b)); }\n"); pn_add(_l2120, _r2120); });
  pv_s = ({ PVal _l2121 = pv_s; PVal _r2121 = pn_str("static PVal pn_div(PVal a, PVal b) {\n"); pn_add(_l2121, _r2121); });
  pv_s = ({ PVal _l2122 = pv_s; PVal _r2122 = pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) {\n"); pn_add(_l2122, _r2122); });
  pv_s = ({ PVal _l2123 = pv_s; PVal _r2123 = pn_str("    if (b.u.i == 0) pn_die(\"division by zero\");\n"); pn_add(_l2123, _r2123); });
  pv_s = ({ PVal _l2124 = pv_s; PVal _r2124 = pn_str("    int64_t q = a.u.i / b.u.i, r = a.u.i % b.u.i;\n"); pn_add(_l2124, _r2124); });
  pv_s = ({ PVal _l2125 = pv_s; PVal _r2125 = pn_str("    if (r != 0 && ((r < 0) != (b.u.i < 0))) q--;\n"); pn_add(_l2125, _r2125); });
  pv_s = ({ PVal _l2126 = pv_s; PVal _r2126 = pn_str("    return pn_int(q);\n"); pn_add(_l2126, _r2126); });
  pv_s = ({ PVal _l2127 = pv_s; PVal _r2127 = pn_str("  }\n"); pn_add(_l2127, _r2127); });
  pv_s = ({ PVal _l2128 = pv_s; PVal _r2128 = pn_str("  double y = pn_num(b); if (y == 0.0) pn_die(\"division by zero\");\n"); pn_add(_l2128, _r2128); });
  pv_s = ({ PVal _l2129 = pv_s; PVal _r2129 = pn_str("  return pn_float(pn_num(a) / y);\n"); pn_add(_l2129, _r2129); });
  pv_s = ({ PVal _l2130 = pv_s; PVal _r2130 = pn_str("}\n"); pn_add(_l2130, _r2130); });
  pv_s = ({ PVal _l2131 = pv_s; PVal _r2131 = pn_str("static PVal pn_fdiv(PVal a, PVal b) {\n"); pn_add(_l2131, _r2131); });
  pv_s = ({ PVal _l2132 = pv_s; PVal _r2132 = pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) {\n"); pn_add(_l2132, _r2132); });
  pv_s = ({ PVal _l2133 = pv_s; PVal _r2133 = pn_str("    if (b.u.i == 0) pn_die(\"division by zero\");\n"); pn_add(_l2133, _r2133); });
  pv_s = ({ PVal _l2134 = pv_s; PVal _r2134 = pn_str("    int64_t q = a.u.i / b.u.i, r = a.u.i % b.u.i;\n"); pn_add(_l2134, _r2134); });
  pv_s = ({ PVal _l2135 = pv_s; PVal _r2135 = pn_str("    if (r != 0 && ((r < 0) != (b.u.i < 0))) q--;\n"); pn_add(_l2135, _r2135); });
  pv_s = ({ PVal _l2136 = pv_s; PVal _r2136 = pn_str("    return pn_int(q);\n"); pn_add(_l2136, _r2136); });
  pv_s = ({ PVal _l2137 = pv_s; PVal _r2137 = pn_str("  }\n"); pn_add(_l2137, _r2137); });
  pv_s = ({ PVal _l2138 = pv_s; PVal _r2138 = pn_str("  double y = pn_num(b); if (y == 0.0) pn_die(\"division by zero\");\n"); pn_add(_l2138, _r2138); });
  pv_s = ({ PVal _l2139 = pv_s; PVal _r2139 = pn_str("  return pn_float(floor(pn_num(a) / y));\n"); pn_add(_l2139, _r2139); });
  pv_s = ({ PVal _l2140 = pv_s; PVal _r2140 = pn_str("}\n"); pn_add(_l2140, _r2140); });
  pv_s = ({ PVal _l2141 = pv_s; PVal _r2141 = pn_str("static PVal pn_mod(PVal a, PVal b) {\n"); pn_add(_l2141, _r2141); });
  pv_s = ({ PVal _l2142 = pv_s; PVal _r2142 = pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) {\n"); pn_add(_l2142, _r2142); });
  pv_s = ({ PVal _l2143 = pv_s; PVal _r2143 = pn_str("    if (b.u.i == 0) pn_die(\"modulo by zero\");\n"); pn_add(_l2143, _r2143); });
  pv_s = ({ PVal _l2144 = pv_s; PVal _r2144 = pn_str("    int64_t r = a.u.i % b.u.i;\n"); pn_add(_l2144, _r2144); });
  pv_s = ({ PVal _l2145 = pv_s; PVal _r2145 = pn_str("    if (r != 0 && ((r < 0) != (b.u.i < 0))) r += b.u.i;\n"); pn_add(_l2145, _r2145); });
  pv_s = ({ PVal _l2146 = pv_s; PVal _r2146 = pn_str("    return pn_int(r);\n"); pn_add(_l2146, _r2146); });
  pv_s = ({ PVal _l2147 = pv_s; PVal _r2147 = pn_str("  }\n"); pn_add(_l2147, _r2147); });
  pv_s = ({ PVal _l2148 = pv_s; PVal _r2148 = pn_str("  double x = pn_num(a), y = pn_num(b); double r = fmod(x, y);\n"); pn_add(_l2148, _r2148); });
  pv_s = ({ PVal _l2149 = pv_s; PVal _r2149 = pn_str("  if (r != 0.0 && ((r < 0.0) != (y < 0.0))) r += y;\n"); pn_add(_l2149, _r2149); });
  pv_s = ({ PVal _l2150 = pv_s; PVal _r2150 = pn_str("  return pn_float(r);\n"); pn_add(_l2150, _r2150); });
  pv_s = ({ PVal _l2151 = pv_s; PVal _r2151 = pn_str("}\n"); pn_add(_l2151, _r2151); });
  pv_s = ({ PVal _l2152 = pv_s; PVal _r2152 = pn_str("static int pn_cmp(PVal a, PVal b) {\n"); pn_add(_l2152, _r2152); });
  pv_s = ({ PVal _l2153 = pv_s; PVal _r2153 = pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) return a.u.i < b.u.i ? -1 : (a.u.i > b.u.i ? 1 : 0);\n"); pn_add(_l2153, _r2153); });
  pv_s = ({ PVal _l2154 = pv_s; PVal _r2154 = pn_str("  if (a.tag == PN_STR && b.tag == PN_STR) {\n"); pn_add(_l2154, _r2154); });
  pv_s = ({ PVal _l2155 = pv_s; PVal _r2155 = pn_str("    size_t m = a.u.s->len < b.u.s->len ? a.u.s->len : b.u.s->len;\n"); pn_add(_l2155, _r2155); });
  pv_s = ({ PVal _l2156 = pv_s; PVal _r2156 = pn_str("    int c = m ? memcmp(a.u.s->data, b.u.s->data, m) : 0;\n"); pn_add(_l2156, _r2156); });
  pv_s = ({ PVal _l2157 = pv_s; PVal _r2157 = pn_str("    return c != 0 ? c : (a.u.s->len < b.u.s->len ? -1 : (a.u.s->len > b.u.s->len ? 1 : 0));\n"); pn_add(_l2157, _r2157); });
  pv_s = ({ PVal _l2158 = pv_s; PVal _r2158 = pn_str("  }\n"); pn_add(_l2158, _r2158); });
  pv_s = ({ PVal _l2159 = pv_s; PVal _r2159 = pn_str("  double x = pn_num(a), y = pn_num(b); return x < y ? -1 : (x > y ? 1 : 0);\n"); pn_add(_l2159, _r2159); });
  pv_s = ({ PVal _l2160 = pv_s; PVal _r2160 = pn_str("}\n"); pn_add(_l2160, _r2160); });
  pv_s = ({ PVal _l2161 = pv_s; PVal _r2161 = pn_str("static PVal pn_neg(PVal a) { if (a.tag == PN_INT) return pn_int(-a.u.i); return pn_float(-pn_num(a)); }\n"); pn_add(_l2161, _r2161); });
  pv_s = ({ PVal _l2162 = pv_s; PVal _r2162 = pn_str("static size_t pn_utf8_len(const char *s, size_t n) { size_t c = 0; for (size_t i = 0; i < n; i++) if (((unsigned char)s[i] & 0xC0) != 0x80) c++; return c; }\n"); pn_add(_l2162, _r2162); });
  pv_s = ({ PVal _l2163 = pv_s; PVal _r2163 = pn_str("static size_t pn_utf8_byte_off(const char *s, size_t n, int64_t idx) {\n"); pn_add(_l2163, _r2163); });
  pv_s = ({ PVal _l2164 = pv_s; PVal _r2164 = pn_str("  if (idx <= 0) return 0; int64_t c = 0;\n"); pn_add(_l2164, _r2164); });
  pv_s = ({ PVal _l2165 = pv_s; PVal _r2165 = pn_str("  for (size_t i = 0; i < n; i++) { if (((unsigned char)s[i] & 0xC0) != 0x80) { if (c == idx) return i; c++; } }\n"); pn_add(_l2165, _r2165); });
  pv_s = ({ PVal _l2166 = pv_s; PVal _r2166 = pn_str("  return n;\n"); pn_add(_l2166, _r2166); });
  pv_s = ({ PVal _l2167 = pv_s; PVal _r2167 = pn_str("}\n"); pn_add(_l2167, _r2167); });
  pv_s = ({ PVal _l2168 = pv_s; PVal _r2168 = pn_str("static PVal pn_len(PVal v) {\n"); pn_add(_l2168, _r2168); });
  pv_s = ({ PVal _l2169 = pv_s; PVal _r2169 = pn_str("  if (v.tag == PN_STR) return pn_int((int64_t)pn_utf8_len(v.u.s->data, v.u.s->len));\n"); pn_add(_l2169, _r2169); });
  pv_s = ({ PVal _l2170 = pv_s; PVal _r2170 = pn_str("  if (v.tag == PN_LIST) return pn_int(v.u.l->len);\n"); pn_add(_l2170, _r2170); });
  pv_s = ({ PVal _l2171 = pv_s; PVal _r2171 = pn_str("  if (v.tag == PN_DICT) return pn_int(v.u.d->len);\n"); pn_add(_l2171, _r2171); });
  pv_s = ({ PVal _l2172 = pv_s; PVal _r2172 = pn_str("  pn_die(\"len() unsupported type\"); return pn_int(0);\n"); pn_add(_l2172, _r2172); });
  pv_s = ({ PVal _l2173 = pv_s; PVal _r2173 = pn_str("}\n"); pn_add(_l2173, _r2173); });
  pv_s = ({ PVal _l2174 = pv_s; PVal _r2174 = pn_str("static PVal pn_get(PVal obj, PVal idx) {\n"); pn_add(_l2174, _r2174); });
  pv_s = ({ PVal _l2175 = pv_s; PVal _r2175 = pn_str("  if (obj.tag == PN_LIST) { int64_t i = idx.u.i; if (i < 0 || i >= obj.u.l->len) pn_die(\"list index out of range\"); return obj.u.l->items[i]; }\n"); pn_add(_l2175, _r2175); });
  pv_s = ({ PVal _l2176 = pv_s; PVal _r2176 = pn_str("  if (obj.tag == PN_DICT) return pn_dict_get(obj, idx);\n"); pn_add(_l2176, _r2176); });
  pv_s = ({ PVal _l2177 = pv_s; PVal _r2177 = pn_str("  if (obj.tag == PN_STR) {\n"); pn_add(_l2177, _r2177); });
  pv_s = ({ PVal _l2178 = pv_s; PVal _r2178 = pn_str("    size_t b0 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, idx.u.i);\n"); pn_add(_l2178, _r2178); });
  pv_s = ({ PVal _l2179 = pv_s; PVal _r2179 = pn_str("    size_t b1 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, idx.u.i + 1);\n"); pn_add(_l2179, _r2179); });
  pv_s = ({ PVal _l2180 = pv_s; PVal _r2180 = pn_str("    if (b0 >= obj.u.s->len) pn_die(\"string index out of range\");\n"); pn_add(_l2180, _r2180); });
  pv_s = ({ PVal _l2181 = pv_s; PVal _r2181 = pn_str("    return pn_str_n(obj.u.s->data + b0, b1 - b0);\n"); pn_add(_l2181, _r2181); });
  pv_s = ({ PVal _l2182 = pv_s; PVal _r2182 = pn_str("  }\n"); pn_add(_l2182, _r2182); });
  pv_s = ({ PVal _l2183 = pv_s; PVal _r2183 = pn_str("  pn_die(\"cannot index value\"); return pn_null();\n"); pn_add(_l2183, _r2183); });
  pv_s = ({ PVal _l2184 = pv_s; PVal _r2184 = pn_str("}\n"); pn_add(_l2184, _r2184); });
  pv_s = ({ PVal _l2185 = pv_s; PVal _r2185 = pn_str("static PVal pn_set(PVal obj, PVal idx, PVal val) {\n"); pn_add(_l2185, _r2185); });
  pv_s = ({ PVal _l2186 = pv_s; PVal _r2186 = pn_str("  if (obj.tag == PN_LIST) { int64_t i = idx.u.i; if (i < 0 || i >= obj.u.l->len) pn_die(\"list index out of range\"); obj.u.l->items[i] = val; return val; }\n"); pn_add(_l2186, _r2186); });
  pv_s = ({ PVal _l2187 = pv_s; PVal _r2187 = pn_str("  if (obj.tag == PN_DICT) return pn_dict_set(obj, idx, val);\n"); pn_add(_l2187, _r2187); });
  pv_s = ({ PVal _l2188 = pv_s; PVal _r2188 = pn_str("  pn_die(\"cannot assign index\"); return pn_null();\n"); pn_add(_l2188, _r2188); });
  pv_s = ({ PVal _l2189 = pv_s; PVal _r2189 = pn_str("}\n"); pn_add(_l2189, _r2189); });
  pv_s = ({ PVal _l2190 = pv_s; PVal _r2190 = pn_str("static PVal pn_to_int(PVal v) {\n"); pn_add(_l2190, _r2190); });
  pv_s = ({ PVal _l2191 = pv_s; PVal _r2191 = pn_str("  if (v.tag == PN_INT) return v;\n"); pn_add(_l2191, _r2191); });
  pv_s = ({ PVal _l2192 = pv_s; PVal _r2192 = pn_str("  if (v.tag == PN_FLOAT) return pn_int((int64_t)v.u.f);\n"); pn_add(_l2192, _r2192); });
  pv_s = ({ PVal _l2193 = pv_s; PVal _r2193 = pn_str("  if (v.tag == PN_BOOL) return pn_int(v.u.i);\n"); pn_add(_l2193, _r2193); });
  pv_s = ({ PVal _l2194 = pv_s; PVal _r2194 = pn_str("  if (v.tag == PN_STR) return pn_int(strtoll(v.u.s->data, NULL, 10));\n"); pn_add(_l2194, _r2194); });
  pv_s = ({ PVal _l2195 = pv_s; PVal _r2195 = pn_str("  pn_die(\"int() unsupported type\"); return pn_int(0);\n"); pn_add(_l2195, _r2195); });
  pv_s = ({ PVal _l2196 = pv_s; PVal _r2196 = pn_str("}\n"); pn_add(_l2196, _r2196); });
  pv_s = ({ PVal _l2197 = pv_s; PVal _r2197 = pn_str("static PVal pn_to_float(PVal v) {\n"); pn_add(_l2197, _r2197); });
  pv_s = ({ PVal _l2198 = pv_s; PVal _r2198 = pn_str("  if (v.tag == PN_FLOAT) return v;\n"); pn_add(_l2198, _r2198); });
  pv_s = ({ PVal _l2199 = pv_s; PVal _r2199 = pn_str("  if (v.tag == PN_INT || v.tag == PN_BOOL) return pn_float((double)v.u.i);\n"); pn_add(_l2199, _r2199); });
  pv_s = ({ PVal _l2200 = pv_s; PVal _r2200 = pn_str("  if (v.tag == PN_STR) return pn_float(strtod(v.u.s->data, NULL));\n"); pn_add(_l2200, _r2200); });
  pv_s = ({ PVal _l2201 = pv_s; PVal _r2201 = pn_str("  pn_die(\"float() unsupported type\"); return pn_float(0.0);\n"); pn_add(_l2201, _r2201); });
  pv_s = ({ PVal _l2202 = pv_s; PVal _r2202 = pn_str("}\n"); pn_add(_l2202, _r2202); });
  pv_s = ({ PVal _l2203 = pv_s; PVal _r2203 = pn_str("static PVal pn_abs(PVal v) { if (v.tag == PN_INT) return pn_int(v.u.i < 0 ? -v.u.i : v.u.i); return pn_float(fabs(pn_num(v))); }\n"); pn_add(_l2203, _r2203); });
  pv_s = ({ PVal _l2204 = pv_s; PVal _r2204 = pn_str("static PVal pn_min(PVal *args, int n) {\n"); pn_add(_l2204, _r2204); });
  pv_s = ({ PVal _l2205 = pv_s; PVal _r2205 = pn_str("  if (n == 1 && args[0].tag == PN_LIST) { PList *l = args[0].u.l; PVal m = l->items[0]; for (int64_t i = 1; i < l->len; i++) if (pn_cmp(l->items[i], m) < 0) m = l->items[i]; return m; }\n"); pn_add(_l2205, _r2205); });
  pv_s = ({ PVal _l2206 = pv_s; PVal _r2206 = pn_str("  PVal m = args[0]; for (int i = 1; i < n; i++) if (pn_cmp(args[i], m) < 0) m = args[i]; return m;\n"); pn_add(_l2206, _r2206); });
  pv_s = ({ PVal _l2207 = pv_s; PVal _r2207 = pn_str("}\n"); pn_add(_l2207, _r2207); });
  pv_s = ({ PVal _l2208 = pv_s; PVal _r2208 = pn_str("static PVal pn_max(PVal *args, int n) {\n"); pn_add(_l2208, _r2208); });
  pv_s = ({ PVal _l2209 = pv_s; PVal _r2209 = pn_str("  if (n == 1 && args[0].tag == PN_LIST) { PList *l = args[0].u.l; PVal m = l->items[0]; for (int64_t i = 1; i < l->len; i++) if (pn_cmp(l->items[i], m) > 0) m = l->items[i]; return m; }\n"); pn_add(_l2209, _r2209); });
  pv_s = ({ PVal _l2210 = pv_s; PVal _r2210 = pn_str("  PVal m = args[0]; for (int i = 1; i < n; i++) if (pn_cmp(args[i], m) > 0) m = args[i]; return m;\n"); pn_add(_l2210, _r2210); });
  pv_s = ({ PVal _l2211 = pv_s; PVal _r2211 = pn_str("}\n"); pn_add(_l2211, _r2211); });
  pv_s = ({ PVal _l2212 = pv_s; PVal _r2212 = pn_str("static PVal pn_sum(PVal lv) {\n"); pn_add(_l2212, _r2212); });
  pv_s = ({ PVal _l2213 = pv_s; PVal _r2213 = pn_str("  int64_t si = 0; double sf = 0.0; int flt = 0;\n"); pn_add(_l2213, _r2213); });
  pv_s = ({ PVal _l2214 = pv_s; PVal _r2214 = pn_str("  for (int64_t i = 0; i < lv.u.l->len; i++) { PVal x = lv.u.l->items[i]; if (x.tag == PN_FLOAT) { if (!flt) { sf = (double)si; flt = 1; } sf += x.u.f; } else if (flt) sf += (double)x.u.i; else si += x.u.i; }\n"); pn_add(_l2214, _r2214); });
  pv_s = ({ PVal _l2215 = pv_s; PVal _r2215 = pn_str("  return flt ? pn_float(sf) : pn_int(si);\n"); pn_add(_l2215, _r2215); });
  pv_s = ({ PVal _l2216 = pv_s; PVal _r2216 = pn_str("}\n"); pn_add(_l2216, _r2216); });
  pv_s = ({ PVal _l2217 = pv_s; PVal _r2217 = pn_str("static PVal pn_type_of(PVal v) {\n"); pn_add(_l2217, _r2217); });
  pv_s = ({ PVal _l2218 = pv_s; PVal _r2218 = pn_str("  switch (v.tag) {\n"); pn_add(_l2218, _r2218); });
  pv_s = ({ PVal _l2219 = pv_s; PVal _r2219 = pn_str("    case PN_NULL: return pn_str(\"null\"); case PN_BOOL: return pn_str(\"bool\");\n"); pn_add(_l2219, _r2219); });
  pv_s = ({ PVal _l2220 = pv_s; PVal _r2220 = pn_str("    case PN_INT: return pn_str(\"int\"); case PN_FLOAT: return pn_str(\"float\");\n"); pn_add(_l2220, _r2220); });
  pv_s = ({ PVal _l2221 = pv_s; PVal _r2221 = pn_str("    case PN_STR: return pn_str(\"string\"); case PN_LIST: return pn_str(\"array\");\n"); pn_add(_l2221, _r2221); });
  pv_s = ({ PVal _l2222 = pv_s; PVal _r2222 = pn_str("    case PN_DICT: return pn_str(\"dict\");\n"); pn_add(_l2222, _r2222); });
  pv_s = ({ PVal _l2223 = pv_s; PVal _r2223 = pn_str("  } return pn_str(\"any\");\n"); pn_add(_l2223, _r2223); });
  pv_s = ({ PVal _l2224 = pv_s; PVal _r2224 = pn_str("}\n"); pn_add(_l2224, _r2224); });
  pv_s = ({ PVal _l2225 = pv_s; PVal _r2225 = pn_str("static PVal pn_ord(PVal s) { return pn_int((unsigned char)s.u.s->data[0]); }\n"); pn_add(_l2225, _r2225); });
  pv_s = ({ PVal _l2226 = pv_s; PVal _r2226 = pn_str("static PVal pn_chr(PVal c) {\n"); pn_add(_l2226, _r2226); });
  pv_s = ({ PVal _l2227 = pv_s; PVal _r2227 = pn_str("  int64_t cp = c.u.i;\n"); pn_add(_l2227, _r2227); });
  pv_s = ({ PVal _l2228 = pv_s; PVal _r2228 = pn_str("  char buf[4];\n"); pn_add(_l2228, _r2228); });
  pv_s = ({ PVal _l2229 = pv_s; PVal _r2229 = pn_str("  if (cp < 0) cp = 0;\n"); pn_add(_l2229, _r2229); });
  pv_s = ({ PVal _l2230 = pv_s; PVal _r2230 = pn_str("  if (cp < 0x80) { buf[0] = (char)cp; return pn_str_n(buf, 1); }\n"); pn_add(_l2230, _r2230); });
  pv_s = ({ PVal _l2231 = pv_s; PVal _r2231 = pn_str("  if (cp < 0x800) { buf[0] = (char)(0xC0 | (cp >> 6)); buf[1] = (char)(0x80 | (cp & 0x3F)); return pn_str_n(buf, 2); }\n"); pn_add(_l2231, _r2231); });
  pv_s = ({ PVal _l2232 = pv_s; PVal _r2232 = pn_str("  if (cp < 0x10000) { buf[0] = (char)(0xE0 | (cp >> 12)); buf[1] = (char)(0x80 | ((cp >> 6) & 0x3F)); buf[2] = (char)(0x80 | (cp & 0x3F)); return pn_str_n(buf, 3); }\n"); pn_add(_l2232, _r2232); });
  pv_s = ({ PVal _l2233 = pv_s; PVal _r2233 = pn_str("  if (cp <= 0x10FFFF) { buf[0] = (char)(0xF0 | (cp >> 18)); buf[1] = (char)(0x80 | ((cp >> 12) & 0x3F)); buf[2] = (char)(0x80 | ((cp >> 6) & 0x3F)); buf[3] = (char)(0x80 | (cp & 0x3F)); return pn_str_n(buf, 4); }\n"); pn_add(_l2233, _r2233); });
  pv_s = ({ PVal _l2234 = pv_s; PVal _r2234 = pn_str("  buf[0] = '?'; return pn_str_n(buf, 1);\n"); pn_add(_l2234, _r2234); });
  pv_s = ({ PVal _l2235 = pv_s; PVal _r2235 = pn_str("}\n"); pn_add(_l2235, _r2235); });
  pv_s = ({ PVal _l2236 = pv_s; PVal _r2236 = pn_str("static PVal pn_utf8_bytes(PVal s) {\n"); pn_add(_l2236, _r2236); });
  pv_s = ({ PVal _l2237 = pv_s; PVal _r2237 = pn_str("  PVal l = pn_list_new();\n"); pn_add(_l2237, _r2237); });
  pv_s = ({ PVal _l2238 = pv_s; PVal _r2238 = pn_str("  for (size_t i = 0; i < s.u.s->len; i++) pn_list_push(l, pn_int((unsigned char)s.u.s->data[i]));\n"); pn_add(_l2238, _r2238); });
  pv_s = ({ PVal _l2239 = pv_s; PVal _r2239 = pn_str("  return l;\n"); pn_add(_l2239, _r2239); });
  pv_s = ({ PVal _l2240 = pv_s; PVal _r2240 = pn_str("}\n"); pn_add(_l2240, _r2240); });
  pv_s = ({ PVal _l2241 = pv_s; PVal _r2241 = pn_str("static PVal pn_utf8_string(PVal l) {\n"); pn_add(_l2241, _r2241); });
  pv_s = ({ PVal _l2242 = pv_s; PVal _r2242 = pn_str("  size_t n = (size_t)l.u.l->len; char *buf = (char*)malloc(n + 1);\n"); pn_add(_l2242, _r2242); });
  pv_s = ({ PVal _l2243 = pv_s; PVal _r2243 = pn_str("  for (size_t i = 0; i < n; i++) buf[i] = (char)(l.u.l->items[i].u.i & 0xFF);\n"); pn_add(_l2243, _r2243); });
  pv_s = ({ PVal _l2244 = pv_s; PVal _r2244 = pn_str("  buf[n] = '\\0'; PVal r = pn_str_n(buf, n); free(buf); return r;\n"); pn_add(_l2244, _r2244); });
  pv_s = ({ PVal _l2245 = pv_s; PVal _r2245 = pn_str("}\n"); pn_add(_l2245, _r2245); });
  pv_s = ({ PVal _l2246 = pv_s; PVal _r2246 = pn_str("static PVal pn_substring(PVal s, PVal a, PVal b) {\n"); pn_add(_l2246, _r2246); });
  pv_s = ({ PVal _l2247 = pv_s; PVal _r2247 = pn_str("  size_t b0 = pn_utf8_byte_off(s.u.s->data, s.u.s->len, a.u.i);\n"); pn_add(_l2247, _r2247); });
  pv_s = ({ PVal _l2248 = pv_s; PVal _r2248 = pn_str("  size_t b1 = pn_utf8_byte_off(s.u.s->data, s.u.s->len, b.u.i);\n"); pn_add(_l2248, _r2248); });
  pv_s = ({ PVal _l2249 = pv_s; PVal _r2249 = pn_str("  if (b1 < b0) b1 = b0;\n"); pn_add(_l2249, _r2249); });
  pv_s = ({ PVal _l2250 = pv_s; PVal _r2250 = pn_str("  return pn_str_n(s.u.s->data + b0, b1 - b0);\n"); pn_add(_l2250, _r2250); });
  pv_s = ({ PVal _l2251 = pv_s; PVal _r2251 = pn_str("}\n"); pn_add(_l2251, _r2251); });
  pv_s = ({ PVal _l2252 = pv_s; PVal _r2252 = pn_str("static PVal pn_starts_with(PVal s, PVal p) {\n"); pn_add(_l2252, _r2252); });
  pv_s = ({ PVal _l2253 = pv_s; PVal _r2253 = pn_str("  if (p.u.s->len > s.u.s->len) return pn_bool(0);\n"); pn_add(_l2253, _r2253); });
  pv_s = ({ PVal _l2254 = pv_s; PVal _r2254 = pn_str("  return pn_bool(memcmp(s.u.s->data, p.u.s->data, p.u.s->len) == 0);\n"); pn_add(_l2254, _r2254); });
  pv_s = ({ PVal _l2255 = pv_s; PVal _r2255 = pn_str("}\n"); pn_add(_l2255, _r2255); });
  pv_s = ({ PVal _l2256 = pv_s; PVal _r2256 = pn_str("static PVal pn_ends_with(PVal s, PVal p) {\n"); pn_add(_l2256, _r2256); });
  pv_s = ({ PVal _l2257 = pv_s; PVal _r2257 = pn_str("  if (p.u.s->len > s.u.s->len) return pn_bool(0);\n"); pn_add(_l2257, _r2257); });
  pv_s = ({ PVal _l2258 = pv_s; PVal _r2258 = pn_str("  return pn_bool(memcmp(s.u.s->data + s.u.s->len - p.u.s->len, p.u.s->data, p.u.s->len) == 0);\n"); pn_add(_l2258, _r2258); });
  pv_s = ({ PVal _l2259 = pv_s; PVal _r2259 = pn_str("}\n"); pn_add(_l2259, _r2259); });
  pv_s = ({ PVal _l2260 = pv_s; PVal _r2260 = pn_str("static PVal pn_index_of(PVal s, PVal sub) {\n"); pn_add(_l2260, _r2260); });
  pv_s = ({ PVal _l2261 = pv_s; PVal _r2261 = pn_str("  size_t sn = s.u.s->len, tn = sub.u.s->len;\n"); pn_add(_l2261, _r2261); });
  pv_s = ({ PVal _l2262 = pv_s; PVal _r2262 = pn_str("  if (tn == 0) return pn_int(0);\n"); pn_add(_l2262, _r2262); });
  pv_s = ({ PVal _l2263 = pv_s; PVal _r2263 = pn_str("  if (tn > sn) return pn_int(-1);\n"); pn_add(_l2263, _r2263); });
  pv_s = ({ PVal _l2264 = pv_s; PVal _r2264 = pn_str("  const char *sp = s.u.s->data, *tp = sub.u.s->data;\n"); pn_add(_l2264, _r2264); });
  pv_s = ({ PVal _l2265 = pv_s; PVal _r2265 = pn_str("  size_t lim = sn - tn;\n"); pn_add(_l2265, _r2265); });
  pv_s = ({ PVal _l2266 = pv_s; PVal _r2266 = pn_str("  for (size_t i = 0; i <= lim; i++) {\n"); pn_add(_l2266, _r2266); });
  pv_s = ({ PVal _l2267 = pv_s; PVal _r2267 = pn_str("    if (sp[i] == tp[0] && (tn == 1 || memcmp(sp + i, tp, tn) == 0)) {\n"); pn_add(_l2267, _r2267); });
  pv_s = ({ PVal _l2268 = pv_s; PVal _r2268 = pn_str("      return pn_int((int64_t)pn_utf8_len(sp, i));\n"); pn_add(_l2268, _r2268); });
  pv_s = ({ PVal _l2269 = pv_s; PVal _r2269 = pn_str("    }\n"); pn_add(_l2269, _r2269); });
  pv_s = ({ PVal _l2270 = pv_s; PVal _r2270 = pn_str("  }\n"); pn_add(_l2270, _r2270); });
  pv_s = ({ PVal _l2271 = pv_s; PVal _r2271 = pn_str("  return pn_int(-1);\n"); pn_add(_l2271, _r2271); });
  pv_s = ({ PVal _l2272 = pv_s; PVal _r2272 = pn_str("}\n"); pn_add(_l2272, _r2272); });
  pv_s = ({ PVal _l2273 = pv_s; PVal _r2273 = pn_str("static PVal pn_trim(PVal s) {\n"); pn_add(_l2273, _r2273); });
  pv_s = ({ PVal _l2274 = pv_s; PVal _r2274 = pn_str("  size_t a = 0, b = s.u.s->len;\n"); pn_add(_l2274, _r2274); });
  pv_s = ({ PVal _l2275 = pv_s; PVal _r2275 = pn_str("  while (a < b && isspace((unsigned char)s.u.s->data[a])) a++;\n"); pn_add(_l2275, _r2275); });
  pv_s = ({ PVal _l2276 = pv_s; PVal _r2276 = pn_str("  while (b > a && isspace((unsigned char)s.u.s->data[b - 1])) b--;\n"); pn_add(_l2276, _r2276); });
  pv_s = ({ PVal _l2277 = pv_s; PVal _r2277 = pn_str("  return pn_str_n(s.u.s->data + a, b - a);\n"); pn_add(_l2277, _r2277); });
  pv_s = ({ PVal _l2278 = pv_s; PVal _r2278 = pn_str("}\n"); pn_add(_l2278, _r2278); });
  pv_s = ({ PVal _l2279 = pv_s; PVal _r2279 = pn_str("static PVal pn_lower(PVal s) {\n"); pn_add(_l2279, _r2279); });
  pv_s = ({ PVal _l2280 = pv_s; PVal _r2280 = pn_str("  size_t n = s.u.s->len; char *buf = (char*)malloc(n + 1);\n"); pn_add(_l2280, _r2280); });
  pv_s = ({ PVal _l2281 = pv_s; PVal _r2281 = pn_str("  for (size_t i = 0; i < n; i++) buf[i] = (char)tolower((unsigned char)s.u.s->data[i]);\n"); pn_add(_l2281, _r2281); });
  pv_s = ({ PVal _l2282 = pv_s; PVal _r2282 = pn_str("  buf[n] = '\\0'; PVal r = pn_str_n(buf, n); free(buf); return r;\n"); pn_add(_l2282, _r2282); });
  pv_s = ({ PVal _l2283 = pv_s; PVal _r2283 = pn_str("}\n"); pn_add(_l2283, _r2283); });
  pv_s = ({ PVal _l2284 = pv_s; PVal _r2284 = pn_str("static PVal pn_upper(PVal s) {\n"); pn_add(_l2284, _r2284); });
  pv_s = ({ PVal _l2285 = pv_s; PVal _r2285 = pn_str("  size_t n = s.u.s->len; char *buf = (char*)malloc(n + 1);\n"); pn_add(_l2285, _r2285); });
  pv_s = ({ PVal _l2286 = pv_s; PVal _r2286 = pn_str("  for (size_t i = 0; i < n; i++) buf[i] = (char)toupper((unsigned char)s.u.s->data[i]);\n"); pn_add(_l2286, _r2286); });
  pv_s = ({ PVal _l2287 = pv_s; PVal _r2287 = pn_str("  buf[n] = '\\0'; PVal r = pn_str_n(buf, n); free(buf); return r;\n"); pn_add(_l2287, _r2287); });
  pv_s = ({ PVal _l2288 = pv_s; PVal _r2288 = pn_str("}\n"); pn_add(_l2288, _r2288); });
  pv_s = ({ PVal _l2289 = pv_s; PVal _r2289 = pn_str("static PVal pn_split(PVal s, PVal sep) {\n"); pn_add(_l2289, _r2289); });
  pv_s = ({ PVal _l2290 = pv_s; PVal _r2290 = pn_str("  PVal out = pn_list_new(); const char *src = s.u.s->data; size_t sl = s.u.s->len;\n"); pn_add(_l2290, _r2290); });
  pv_s = ({ PVal _l2291 = pv_s; PVal _r2291 = pn_str("  const char *d = sep.u.s->data; size_t dl = sep.u.s->len;\n"); pn_add(_l2291, _r2291); });
  pv_s = ({ PVal _l2292 = pv_s; PVal _r2292 = pn_str("  if (dl == 0) { pn_list_push(out, s); return out; }\n"); pn_add(_l2292, _r2292); });
  pv_s = ({ PVal _l2293 = pv_s; PVal _r2293 = pn_str("  size_t start = 0;\n"); pn_add(_l2293, _r2293); });
  pv_s = ({ PVal _l2294 = pv_s; PVal _r2294 = pn_str("  for (size_t i = 0; i + dl <= sl; ) {\n"); pn_add(_l2294, _r2294); });
  pv_s = ({ PVal _l2295 = pv_s; PVal _r2295 = pn_str("    if (memcmp(src + i, d, dl) == 0) { pn_list_push(out, pn_str_n(src + start, i - start)); i += dl; start = i; }\n"); pn_add(_l2295, _r2295); });
  pv_s = ({ PVal _l2296 = pv_s; PVal _r2296 = pn_str("    else i++;\n"); pn_add(_l2296, _r2296); });
  pv_s = ({ PVal _l2297 = pv_s; PVal _r2297 = pn_str("  }\n"); pn_add(_l2297, _r2297); });
  pv_s = ({ PVal _l2298 = pv_s; PVal _r2298 = pn_str("  pn_list_push(out, pn_str_n(src + start, sl - start)); return out;\n"); pn_add(_l2298, _r2298); });
  pv_s = ({ PVal _l2299 = pv_s; PVal _r2299 = pn_str("}\n"); pn_add(_l2299, _r2299); });
  pv_s = ({ PVal _l2300 = pv_s; PVal _r2300 = pn_str("static PVal pn_join(PVal lv, PVal sep) {\n"); pn_add(_l2300, _r2300); });
  pv_s = ({ PVal _l2301 = pv_s; PVal _r2301 = pn_str("  PBuf b = {NULL,0,0};\n"); pn_add(_l2301, _r2301); });
  pv_s = ({ PVal _l2302 = pv_s; PVal _r2302 = pn_str("  for (int64_t i = 0; i < lv.u.l->len; i++) {\n"); pn_add(_l2302, _r2302); });
  pv_s = ({ PVal _l2303 = pv_s; PVal _r2303 = pn_str("    if (i > 0) pb_add(&b, sep.u.s->data, sep.u.s->len);\n"); pn_add(_l2303, _r2303); });
  pv_s = ({ PVal _l2304 = pv_s; PVal _r2304 = pn_str("    PVal s = pn_to_str(lv.u.l->items[i]); pb_add(&b, s.u.s->data, s.u.s->len);\n"); pn_add(_l2304, _r2304); });
  pv_s = ({ PVal _l2305 = pv_s; PVal _r2305 = pn_str("  }\n"); pn_add(_l2305, _r2305); });
  pv_s = ({ PVal _l2306 = pv_s; PVal _r2306 = pn_str("  PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r;\n"); pn_add(_l2306, _r2306); });
  pv_s = ({ PVal _l2307 = pv_s; PVal _r2307 = pn_str("}\n"); pn_add(_l2307, _r2307); });
  pv_s = ({ PVal _l2308 = pv_s; PVal _r2308 = pn_str("static PVal pn_replace(PVal s, PVal oldv, PVal newv) {\n"); pn_add(_l2308, _r2308); });
  pv_s = ({ PVal _l2309 = pv_s; PVal _r2309 = pn_str("  if (oldv.u.s->len == 0) return s;\n"); pn_add(_l2309, _r2309); });
  pv_s = ({ PVal _l2310 = pv_s; PVal _r2310 = pn_str("  PBuf b = {NULL,0,0}; const char *src = s.u.s->data; size_t sl = s.u.s->len, ol = oldv.u.s->len;\n"); pn_add(_l2310, _r2310); });
  pv_s = ({ PVal _l2311 = pv_s; PVal _r2311 = pn_str("  for (size_t i = 0; i < sl; ) {\n"); pn_add(_l2311, _r2311); });
  pv_s = ({ PVal _l2312 = pv_s; PVal _r2312 = pn_str("    if (i + ol <= sl && memcmp(src + i, oldv.u.s->data, ol) == 0) { pb_add(&b, newv.u.s->data, newv.u.s->len); i += ol; }\n"); pn_add(_l2312, _r2312); });
  pv_s = ({ PVal _l2313 = pv_s; PVal _r2313 = pn_str("    else { pb_add(&b, src + i, 1); i++; }\n"); pn_add(_l2313, _r2313); });
  pv_s = ({ PVal _l2314 = pv_s; PVal _r2314 = pn_str("  }\n"); pn_add(_l2314, _r2314); });
  pv_s = ({ PVal _l2315 = pv_s; PVal _r2315 = pn_str("  PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r;\n"); pn_add(_l2315, _r2315); });
  pv_s = ({ PVal _l2316 = pv_s; PVal _r2316 = pn_str("}\n"); pn_add(_l2316, _r2316); });
  pv_s = ({ PVal _l2317 = pv_s; PVal _r2317 = pn_str("static PVal pn_range(PVal *args, int n) {\n"); pn_add(_l2317, _r2317); });
  pv_s = ({ PVal _l2318 = pv_s; PVal _r2318 = pn_str("  int64_t start = 0, stop = 0, step = 1;\n"); pn_add(_l2318, _r2318); });
  pv_s = ({ PVal _l2319 = pv_s; PVal _r2319 = pn_str("  if (n == 1) stop = args[0].u.i;\n"); pn_add(_l2319, _r2319); });
  pv_s = ({ PVal _l2320 = pv_s; PVal _r2320 = pn_str("  else if (n == 2) { start = args[0].u.i; stop = args[1].u.i; }\n"); pn_add(_l2320, _r2320); });
  pv_s = ({ PVal _l2321 = pv_s; PVal _r2321 = pn_str("  else { start = args[0].u.i; stop = args[1].u.i; step = args[2].u.i; }\n"); pn_add(_l2321, _r2321); });
  pv_s = ({ PVal _l2322 = pv_s; PVal _r2322 = pn_str("  PVal out = pn_list_new();\n"); pn_add(_l2322, _r2322); });
  pv_s = ({ PVal _l2323 = pv_s; PVal _r2323 = pn_str("  if (step > 0) for (int64_t i = start; i < stop; i += step) pn_list_push(out, pn_int(i));\n"); pn_add(_l2323, _r2323); });
  pv_s = ({ PVal _l2324 = pv_s; PVal _r2324 = pn_str("  else if (step < 0) for (int64_t i = start; i > stop; i += step) pn_list_push(out, pn_int(i));\n"); pn_add(_l2324, _r2324); });
  pv_s = ({ PVal _l2325 = pv_s; PVal _r2325 = pn_str("  return out;\n"); pn_add(_l2325, _r2325); });
  pv_s = ({ PVal _l2326 = pv_s; PVal _r2326 = pn_str("}\n"); pn_add(_l2326, _r2326); });
  pv_s = ({ PVal _l2327 = pv_s; PVal _r2327 = pn_str("static PVal pn_file_exists(PVal p) { FILE *f = fopen(p.u.s->data, \"rb\"); if (f) { fclose(f); return pn_bool(1); } return pn_bool(0); }\n"); pn_add(_l2327, _r2327); });
  pv_s = ({ PVal _l2328 = pv_s; PVal _r2328 = pn_str("static PVal pn_read_file(PVal p) {\n"); pn_add(_l2328, _r2328); });
  pv_s = ({ PVal _l2329 = pv_s; PVal _r2329 = pn_str("  FILE *f = fopen(p.u.s->data, \"rb\"); if (!f) pn_die(\"cannot read file\");\n"); pn_add(_l2329, _r2329); });
  pv_s = ({ PVal _l2330 = pv_s; PVal _r2330 = pn_str("  PBuf b = {NULL,0,0}; char tmp[4096]; size_t g;\n"); pn_add(_l2330, _r2330); });
  pv_s = ({ PVal _l2331 = pv_s; PVal _r2331 = pn_str("  while ((g = fread(tmp, 1, sizeof(tmp), f)) > 0) pb_add(&b, tmp, g);\n"); pn_add(_l2331, _r2331); });
  pv_s = ({ PVal _l2332 = pv_s; PVal _r2332 = pn_str("  fclose(f); PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r;\n"); pn_add(_l2332, _r2332); });
  pv_s = ({ PVal _l2333 = pv_s; PVal _r2333 = pn_str("}\n"); pn_add(_l2333, _r2333); });
  pv_s = ({ PVal _l2334 = pv_s; PVal _r2334 = pn_str("static PVal pn_write_file(PVal p, PVal data) {\n"); pn_add(_l2334, _r2334); });
  pv_s = ({ PVal _l2335 = pv_s; PVal _r2335 = pn_str("  FILE *f = fopen(p.u.s->data, \"wb\"); if (!f) pn_die(\"cannot write file\");\n"); pn_add(_l2335, _r2335); });
  pv_s = ({ PVal _l2336 = pv_s; PVal _r2336 = pn_str("  if (data.u.s->len > 0) fwrite(data.u.s->data, 1, data.u.s->len, f);\n"); pn_add(_l2336, _r2336); });
  pv_s = ({ PVal _l2337 = pv_s; PVal _r2337 = pn_str("  fclose(f); return pn_null();\n"); pn_add(_l2337, _r2337); });
  pv_s = ({ PVal _l2338 = pv_s; PVal _r2338 = pn_str("}\n"); pn_add(_l2338, _r2338); });
  pv_s = ({ PVal _l2339 = pv_s; PVal _r2339 = pn_str("static PVal pn_append_file(PVal p, PVal data) {\n"); pn_add(_l2339, _r2339); });
  pv_s = ({ PVal _l2340 = pv_s; PVal _r2340 = pn_str("  FILE *f = fopen(p.u.s->data, \"ab\"); if (!f) pn_die(\"cannot append file\");\n"); pn_add(_l2340, _r2340); });
  pv_s = ({ PVal _l2341 = pv_s; PVal _r2341 = pn_str("  if (data.u.s->len > 0) fwrite(data.u.s->data, 1, data.u.s->len, f);\n"); pn_add(_l2341, _r2341); });
  pv_s = ({ PVal _l2342 = pv_s; PVal _r2342 = pn_str("  fclose(f); return pn_null();\n"); pn_add(_l2342, _r2342); });
  pv_s = ({ PVal _l2343 = pv_s; PVal _r2343 = pn_str("}\n"); pn_add(_l2343, _r2343); });
  pv_s = ({ PVal _l2344 = pv_s; PVal _r2344 = pn_str("static PVal pn_read_bytes(PVal p) {\n"); pn_add(_l2344, _r2344); });
  pv_s = ({ PVal _l2345 = pv_s; PVal _r2345 = pn_str("  FILE *f = fopen(p.u.s->data, \"rb\"); if (!f) pn_die(\"cannot read file\");\n"); pn_add(_l2345, _r2345); });
  pv_s = ({ PVal _l2346 = pv_s; PVal _r2346 = pn_str("  PVal out = pn_list_new(); unsigned char tmp[4096]; size_t g;\n"); pn_add(_l2346, _r2346); });
  pv_s = ({ PVal _l2347 = pv_s; PVal _r2347 = pn_str("  while ((g = fread(tmp, 1, sizeof(tmp), f)) > 0) for (size_t i = 0; i < g; i++) pn_list_push(out, pn_int((int64_t)tmp[i]));\n"); pn_add(_l2347, _r2347); });
  pv_s = ({ PVal _l2348 = pv_s; PVal _r2348 = pn_str("  fclose(f); return out;\n"); pn_add(_l2348, _r2348); });
  pv_s = ({ PVal _l2349 = pv_s; PVal _r2349 = pn_str("}\n"); pn_add(_l2349, _r2349); });
  pv_s = ({ PVal _l2350 = pv_s; PVal _r2350 = pn_str("static PVal pn_write_bytes(PVal p, PVal lv) {\n"); pn_add(_l2350, _r2350); });
  pv_s = ({ PVal _l2351 = pv_s; PVal _r2351 = pn_str("  FILE *f = fopen(p.u.s->data, \"wb\"); if (!f) pn_die(\"cannot write file\");\n"); pn_add(_l2351, _r2351); });
  pv_s = ({ PVal _l2352 = pv_s; PVal _r2352 = pn_str("  for (int64_t i = 0; i < lv.u.l->len; i++) { unsigned char b = (unsigned char)(lv.u.l->items[i].u.i & 0xFF); fwrite(&b, 1, 1, f); }\n"); pn_add(_l2352, _r2352); });
  pv_s = ({ PVal _l2353 = pv_s; PVal _r2353 = pn_str("  fclose(f); return pn_int(lv.u.l->len);\n"); pn_add(_l2353, _r2353); });
  pv_s = ({ PVal _l2354 = pv_s; PVal _r2354 = pn_str("}\n"); pn_add(_l2354, _r2354); });
  pv_s = ({ PVal _l2355 = pv_s; PVal _r2355 = pn_str("static PVal pn_list_dir(PVal p) {\n"); pn_add(_l2355, _r2355); });
  pv_s = ({ PVal _l2356 = pv_s; PVal _r2356 = pn_str("  DIR *d = opendir(p.u.s->data); if (!d) pn_die(\"cannot open directory\");\n"); pn_add(_l2356, _r2356); });
  pv_s = ({ PVal _l2357 = pv_s; PVal _r2357 = pn_str("  PVal out = pn_list_new(); struct dirent *ent;\n"); pn_add(_l2357, _r2357); });
  pv_s = ({ PVal _l2358 = pv_s; PVal _r2358 = pn_str("  while ((ent = readdir(d)) != NULL) { if (strcmp(ent->d_name, \".\") && strcmp(ent->d_name, \"..\")) pn_list_push(out, pn_str(ent->d_name)); }\n"); pn_add(_l2358, _r2358); });
  pv_s = ({ PVal _l2359 = pv_s; PVal _r2359 = pn_str("  closedir(d); return out;\n"); pn_add(_l2359, _r2359); });
  pv_s = ({ PVal _l2360 = pv_s; PVal _r2360 = pn_str("}\n"); pn_add(_l2360, _r2360); });
  pv_s = ({ PVal _l2361 = pv_s; PVal _r2361 = pn_str("static PVal pn_make_dir(PVal p) { mkdir(p.u.s->data, 0755); return pn_null(); }\n"); pn_add(_l2361, _r2361); });
  pv_s = ({ PVal _l2362 = pv_s; PVal _r2362 = pn_str("static PVal pn_getenv(PVal k) { const char *v = getenv(k.u.s->data); return v ? pn_str(v) : pn_null(); }\n"); pn_add(_l2362, _r2362); });
  pv_s = ({ PVal _l2363 = pv_s; PVal _r2363 = pn_str("static PVal pn_getenv_or(PVal k, PVal d) { const char *v = getenv(k.u.s->data); return v ? pn_str(v) : d; }\n"); pn_add(_l2363, _r2363); });
  pv_s = ({ PVal _l2364 = pv_s; PVal _r2364 = pn_str("static PVal pn_bit_and(PVal a, PVal b) { return pn_int(a.u.i & b.u.i); }\n"); pn_add(_l2364, _r2364); });
  pv_s = ({ PVal _l2365 = pv_s; PVal _r2365 = pn_str("static PVal pn_bit_or(PVal a, PVal b) { return pn_int(a.u.i | b.u.i); }\n"); pn_add(_l2365, _r2365); });
  pv_s = ({ PVal _l2366 = pv_s; PVal _r2366 = pn_str("static PVal pn_bit_xor(PVal a, PVal b) { return pn_int(a.u.i ^ b.u.i); }\n"); pn_add(_l2366, _r2366); });
  pv_s = ({ PVal _l2367 = pv_s; PVal _r2367 = pn_str("static PVal pn_bit_not(PVal a) { return pn_int(~a.u.i); }\n"); pn_add(_l2367, _r2367); });
  pv_s = ({ PVal _l2368 = pv_s; PVal _r2368 = pn_str("static PVal pn_bit_shl(PVal a, PVal b) { return pn_int((int64_t)((uint64_t)a.u.i << (b.u.i & 63))); }\n"); pn_add(_l2368, _r2368); });
  pv_s = ({ PVal _l2369 = pv_s; PVal _r2369 = pn_str("static PVal pn_bit_shr(PVal a, PVal b) { return pn_int((int64_t)((uint64_t)a.u.i >> (b.u.i & 63))); }\n"); pn_add(_l2369, _r2369); });
  pv_s = ({ PVal _l2370 = pv_s; PVal _r2370 = pn_str("static PVal pn_sqrt(PVal a) { return pn_float(sqrt(pn_num(a))); }\n"); pn_add(_l2370, _r2370); });
  pv_s = ({ PVal _l2371 = pv_s; PVal _r2371 = pn_str("static PVal pn_sin(PVal a) { return pn_float(sin(pn_num(a))); }\n"); pn_add(_l2371, _r2371); });
  pv_s = ({ PVal _l2372 = pv_s; PVal _r2372 = pn_str("static PVal pn_cos(PVal a) { return pn_float(cos(pn_num(a))); }\n"); pn_add(_l2372, _r2372); });
  pv_s = ({ PVal _l2373 = pv_s; PVal _r2373 = pn_str("static PVal pn_floor(PVal a) { return pn_int((int64_t)floor(pn_num(a))); }\n"); pn_add(_l2373, _r2373); });
  pv_s = ({ PVal _l2374 = pv_s; PVal _r2374 = pn_str("static PVal pn_ceil(PVal a) { return pn_int((int64_t)ceil(pn_num(a))); }\n"); pn_add(_l2374, _r2374); });
  pv_s = ({ PVal _l2375 = pv_s; PVal _r2375 = pn_str("static PVal pn_exp(PVal a) { return pn_float(exp(pn_num(a))); }\n"); pn_add(_l2375, _r2375); });
  pv_s = ({ PVal _l2376 = pv_s; PVal _r2376 = pn_str("static PVal pn_log(PVal a) { return pn_float(log(pn_num(a))); }\n"); pn_add(_l2376, _r2376); });
  pv_s = ({ PVal _l2377 = pv_s; PVal _r2377 = pn_str("static PVal pn_tan(PVal a) { return pn_float(tan(pn_num(a))); }\n"); pn_add(_l2377, _r2377); });
  pv_s = ({ PVal _l2378 = pv_s; PVal _r2378 = pn_str("static PVal pn_asin(PVal a) { return pn_float(asin(pn_num(a))); }\n"); pn_add(_l2378, _r2378); });
  pv_s = ({ PVal _l2379 = pv_s; PVal _r2379 = pn_str("static PVal pn_acos(PVal a) { return pn_float(acos(pn_num(a))); }\n"); pn_add(_l2379, _r2379); });
  pv_s = ({ PVal _l2380 = pv_s; PVal _r2380 = pn_str("static PVal pn_atan(PVal a) { return pn_float(atan(pn_num(a))); }\n"); pn_add(_l2380, _r2380); });
  pv_s = ({ PVal _l2381 = pv_s; PVal _r2381 = pn_str("static PVal pn_atan2(PVal a, PVal b) { return pn_float(atan2(pn_num(a), pn_num(b))); }\n"); pn_add(_l2381, _r2381); });
  pv_s = ({ PVal _l2382 = pv_s; PVal _r2382 = pn_str("static PVal pn_pow(PVal a, PVal b) { return pn_float(pow(pn_num(a), pn_num(b))); }\n"); pn_add(_l2382, _r2382); });
  pv_s = ({ PVal _l2383 = pv_s; PVal _r2383 = pn_str("static PVal pn_round(PVal a) { return pn_int((int64_t)llround(pn_num(a))); }\n"); pn_add(_l2383, _r2383); });
  pv_s = ({ PVal _l2384 = pv_s; PVal _r2384 = pn_str("static PVal pn_tcp_listen(PVal host, PVal port) {\n"); pn_add(_l2384, _r2384); });
  pv_s = ({ PVal _l2385 = pv_s; PVal _r2385 = pn_str("  int fd = socket(AF_INET, SOCK_STREAM, 0);\n"); pn_add(_l2385, _r2385); });
  pv_s = ({ PVal _l2386 = pv_s; PVal _r2386 = pn_str("  if (fd < 0) pn_die(\"socket() failed\");\n"); pn_add(_l2386, _r2386); });
  pv_s = ({ PVal _l2387 = pv_s; PVal _r2387 = pn_str("  int opt = 1; setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &opt, sizeof(opt));\n"); pn_add(_l2387, _r2387); });
  pv_s = ({ PVal _l2388 = pv_s; PVal _r2388 = pn_str("  struct sockaddr_in addr; memset(&addr, 0, sizeof(addr));\n"); pn_add(_l2388, _r2388); });
  pv_s = ({ PVal _l2389 = pv_s; PVal _r2389 = pn_str("  addr.sin_family = AF_INET; addr.sin_port = htons((uint16_t)port.u.i);\n"); pn_add(_l2389, _r2389); });
  pv_s = ({ PVal _l2390 = pv_s; PVal _r2390 = pn_str("  if (inet_pton(AF_INET, host.u.s->data, &addr.sin_addr) <= 0) addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);\n"); pn_add(_l2390, _r2390); });
  pv_s = ({ PVal _l2391 = pv_s; PVal _r2391 = pn_str("  if (bind(fd, (struct sockaddr*)&addr, sizeof(addr)) < 0) { close(fd); pn_die(\"bind() failed\"); }\n"); pn_add(_l2391, _r2391); });
  pv_s = ({ PVal _l2392 = pv_s; PVal _r2392 = pn_str("  if (listen(fd, 16) < 0) { close(fd); pn_die(\"listen() failed\"); }\n"); pn_add(_l2392, _r2392); });
  pv_s = ({ PVal _l2393 = pv_s; PVal _r2393 = pn_str("  return pn_int(fd);\n"); pn_add(_l2393, _r2393); });
  pv_s = ({ PVal _l2394 = pv_s; PVal _r2394 = pn_str("}\n"); pn_add(_l2394, _r2394); });
  pv_s = ({ PVal _l2395 = pv_s; PVal _r2395 = pn_str("static PVal pn_tcp_accept(PVal lfd) {\n"); pn_add(_l2395, _r2395); });
  pv_s = ({ PVal _l2396 = pv_s; PVal _r2396 = pn_str("  int cfd = accept((int)lfd.u.i, NULL, NULL);\n"); pn_add(_l2396, _r2396); });
  pv_s = ({ PVal _l2397 = pv_s; PVal _r2397 = pn_str("  if (cfd < 0) pn_die(\"accept() failed\");\n"); pn_add(_l2397, _r2397); });
  pv_s = ({ PVal _l2398 = pv_s; PVal _r2398 = pn_str("  return pn_int(cfd);\n"); pn_add(_l2398, _r2398); });
  pv_s = ({ PVal _l2399 = pv_s; PVal _r2399 = pn_str("}\n"); pn_add(_l2399, _r2399); });
  pv_s = ({ PVal _l2400 = pv_s; PVal _r2400 = pn_str("static PVal pn_tcp_connect(PVal host, PVal port) {\n"); pn_add(_l2400, _r2400); });
  pv_s = ({ PVal _l2401 = pv_s; PVal _r2401 = pn_str("  int fd = socket(AF_INET, SOCK_STREAM, 0);\n"); pn_add(_l2401, _r2401); });
  pv_s = ({ PVal _l2402 = pv_s; PVal _r2402 = pn_str("  if (fd < 0) pn_die(\"socket() failed\");\n"); pn_add(_l2402, _r2402); });
  pv_s = ({ PVal _l2403 = pv_s; PVal _r2403 = pn_str("  struct sockaddr_in addr; memset(&addr, 0, sizeof(addr));\n"); pn_add(_l2403, _r2403); });
  pv_s = ({ PVal _l2404 = pv_s; PVal _r2404 = pn_str("  addr.sin_family = AF_INET; addr.sin_port = htons((uint16_t)port.u.i);\n"); pn_add(_l2404, _r2404); });
  pv_s = ({ PVal _l2405 = pv_s; PVal _r2405 = pn_str("  if (inet_pton(AF_INET, host.u.s->data, &addr.sin_addr) <= 0) { close(fd); pn_die(\"invalid IPv4 address\"); }\n"); pn_add(_l2405, _r2405); });
  pv_s = ({ PVal _l2406 = pv_s; PVal _r2406 = pn_str("  if (connect(fd, (struct sockaddr*)&addr, sizeof(addr)) < 0) { close(fd); pn_die(\"connect() failed\"); }\n"); pn_add(_l2406, _r2406); });
  pv_s = ({ PVal _l2407 = pv_s; PVal _r2407 = pn_str("  return pn_int(fd);\n"); pn_add(_l2407, _r2407); });
  pv_s = ({ PVal _l2408 = pv_s; PVal _r2408 = pn_str("}\n"); pn_add(_l2408, _r2408); });
  pv_s = ({ PVal _l2409 = pv_s; PVal _r2409 = pn_str("static PVal pn_tcp_write(PVal fd, PVal data) {\n"); pn_add(_l2409, _r2409); });
  pv_s = ({ PVal _l2410 = pv_s; PVal _r2410 = pn_str("  ssize_t n = send((int)fd.u.i, data.u.s->data, data.u.s->len, 0);\n"); pn_add(_l2410, _r2410); });
  pv_s = ({ PVal _l2411 = pv_s; PVal _r2411 = pn_str("  if (n < 0) pn_die(\"send() failed\");\n"); pn_add(_l2411, _r2411); });
  pv_s = ({ PVal _l2412 = pv_s; PVal _r2412 = pn_str("  return pn_int((int64_t)n);\n"); pn_add(_l2412, _r2412); });
  pv_s = ({ PVal _l2413 = pv_s; PVal _r2413 = pn_str("}\n"); pn_add(_l2413, _r2413); });
  pv_s = ({ PVal _l2414 = pv_s; PVal _r2414 = pn_str("static PVal pn_tcp_read(PVal fd, PVal max_bytes) {\n"); pn_add(_l2414, _r2414); });
  pv_s = ({ PVal _l2415 = pv_s; PVal _r2415 = pn_str("  int64_t cap = max_bytes.u.i > 0 ? max_bytes.u.i : 4096;\n"); pn_add(_l2415, _r2415); });
  pv_s = ({ PVal _l2416 = pv_s; PVal _r2416 = pn_str("  if (cap > 65536) cap = 65536;\n"); pn_add(_l2416, _r2416); });
  pv_s = ({ PVal _l2417 = pv_s; PVal _r2417 = pn_str("  char *buf = (char*)malloc((size_t)cap + 1);\n"); pn_add(_l2417, _r2417); });
  pv_s = ({ PVal _l2418 = pv_s; PVal _r2418 = pn_str("  ssize_t n = recv((int)fd.u.i, buf, (size_t)cap, 0);\n"); pn_add(_l2418, _r2418); });
  pv_s = ({ PVal _l2419 = pv_s; PVal _r2419 = pn_str("  if (n < 0) { free(buf); pn_die(\"recv() failed\"); }\n"); pn_add(_l2419, _r2419); });
  pv_s = ({ PVal _l2420 = pv_s; PVal _r2420 = pn_str("  buf[n] = '\\0'; PVal r = pn_str_n(buf, (size_t)n); free(buf); return r;\n"); pn_add(_l2420, _r2420); });
  pv_s = ({ PVal _l2421 = pv_s; PVal _r2421 = pn_str("}\n"); pn_add(_l2421, _r2421); });
  pv_s = ({ PVal _l2422 = pv_s; PVal _r2422 = pn_str("static PVal pn_tcp_close(PVal fd) { close((int)fd.u.i); return pn_null(); }\n"); pn_add(_l2422, _r2422); });
  pv_s = ({ PVal _l2423 = pv_s; PVal _r2423 = pn_str("static PVal pn_tcp_set_timeout(PVal fd, PVal ms) {\n"); pn_add(_l2423, _r2423); });
  pv_s = ({ PVal _l2424 = pv_s; PVal _r2424 = pn_str("  struct timeval tv; tv.tv_sec = ms.u.i / 1000; tv.tv_usec = (ms.u.i % 1000) * 1000;\n"); pn_add(_l2424, _r2424); });
  pv_s = ({ PVal _l2425 = pv_s; PVal _r2425 = pn_str("  setsockopt((int)fd.u.i, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));\n"); pn_add(_l2425, _r2425); });
  pv_s = ({ PVal _l2426 = pv_s; PVal _r2426 = pn_str("  setsockopt((int)fd.u.i, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));\n"); pn_add(_l2426, _r2426); });
  pv_s = ({ PVal _l2427 = pv_s; PVal _r2427 = pn_str("  return pn_null();\n"); pn_add(_l2427, _r2427); });
  pv_s = ({ PVal _l2428 = pv_s; PVal _r2428 = pn_str("}\n"); pn_add(_l2428, _r2428); });
  pv_s = ({ PVal _l2429 = pv_s; PVal _r2429 = pn_str("static PVal pn_tcp_ready(PVal fd, PVal timeout_ms) {\n"); pn_add(_l2429, _r2429); });
  pv_s = ({ PVal _l2430 = pv_s; PVal _r2430 = pn_str("  struct pollfd pfd; pfd.fd = (int)fd.u.i; pfd.events = POLLIN; pfd.revents = 0;\n"); pn_add(_l2430, _r2430); });
  pv_s = ({ PVal _l2431 = pv_s; PVal _r2431 = pn_str("  int r = poll(&pfd, 1, (int)timeout_ms.u.i);\n"); pn_add(_l2431, _r2431); });
  pv_s = ({ PVal _l2432 = pv_s; PVal _r2432 = pn_str("  return pn_bool(r > 0 && (pfd.revents & (POLLIN | POLLHUP | POLLERR)));\n"); pn_add(_l2432, _r2432); });
  pv_s = ({ PVal _l2433 = pv_s; PVal _r2433 = pn_str("}\n"); pn_add(_l2433, _r2433); });
  pv_s = ({ PVal _l2434 = pv_s; PVal _r2434 = pn_str("static PVal pn_tcp_bound_port(PVal fd) {\n"); pn_add(_l2434, _r2434); });
  pv_s = ({ PVal _l2435 = pv_s; PVal _r2435 = pn_str("  struct sockaddr_in sa; socklen_t sl = sizeof(sa);\n"); pn_add(_l2435, _r2435); });
  pv_s = ({ PVal _l2436 = pv_s; PVal _r2436 = pn_str("  if (getsockname((int)fd.u.i, (struct sockaddr*)&sa, &sl) != 0) return pn_int(-1);\n"); pn_add(_l2436, _r2436); });
  pv_s = ({ PVal _l2437 = pv_s; PVal _r2437 = pn_str("  return pn_int((int64_t)ntohs(sa.sin_port));\n"); pn_add(_l2437, _r2437); });
  pv_s = ({ PVal _l2438 = pv_s; PVal _r2438 = pn_str("}\n"); pn_add(_l2438, _r2438); });
  pv_s = ({ PVal _l2439 = pv_s; PVal _r2439 = pn_str("static PVal pn_fs_rename(PVal src, PVal dst) { return pn_bool(rename(src.u.s->data, dst.u.s->data) == 0); }\n"); pn_add(_l2439, _r2439); });
  pv_s = ({ PVal _l2440 = pv_s; PVal _r2440 = pn_str("static PVal pn_fs_is_dir(PVal p) { struct stat st; if (stat(p.u.s->data, &st) != 0) return pn_bool(0); return pn_bool(S_ISDIR(st.st_mode)); }\n"); pn_add(_l2440, _r2440); });
  pv_s = ({ PVal _l2441 = pv_s; PVal _r2441 = pn_str("static PVal pn_fs_copy(PVal src, PVal dst) {\n"); pn_add(_l2441, _r2441); });
  pv_s = ({ PVal _l2442 = pv_s; PVal _r2442 = pn_str("  FILE *in = fopen(src.u.s->data, \"rb\"); if (!in) return pn_bool(0);\n"); pn_add(_l2442, _r2442); });
  pv_s = ({ PVal _l2443 = pv_s; PVal _r2443 = pn_str("  FILE *out = fopen(dst.u.s->data, \"wb\"); if (!out) { fclose(in); return pn_bool(0); }\n"); pn_add(_l2443, _r2443); });
  pv_s = ({ PVal _l2444 = pv_s; PVal _r2444 = pn_str("  char buf[8192]; size_t n; int ok = 1;\n"); pn_add(_l2444, _r2444); });
  pv_s = ({ PVal _l2445 = pv_s; PVal _r2445 = pn_str("  while ((n = fread(buf, 1, sizeof(buf), in)) > 0) { if (fwrite(buf, 1, n, out) != n) { ok = 0; break; } }\n"); pn_add(_l2445, _r2445); });
  pv_s = ({ PVal _l2446 = pv_s; PVal _r2446 = pn_str("  fclose(in); if (fclose(out) != 0) ok = 0;\n"); pn_add(_l2446, _r2446); });
  pv_s = ({ PVal _l2447 = pv_s; PVal _r2447 = pn_str("  return pn_bool(ok);\n"); pn_add(_l2447, _r2447); });
  pv_s = ({ PVal _l2448 = pv_s; PVal _r2448 = pn_str("}\n"); pn_add(_l2448, _r2448); });
  pv_s = ({ PVal _l2449 = pv_s; PVal _r2449 = pn_str("static PVal pn_tcp_poll_many(PVal fds, PVal timeout_ms) {\n"); pn_add(_l2449, _r2449); });
  pv_s = ({ PVal _l2450 = pv_s; PVal _r2450 = pn_str("  PVal out = pn_list_new();\n"); pn_add(_l2450, _r2450); });
  pv_s = ({ PVal _l2451 = pv_s; PVal _r2451 = pn_str("  if (fds.tag != PN_LIST || fds.u.l->len == 0) return out;\n"); pn_add(_l2451, _r2451); });
  pv_s = ({ PVal _l2452 = pv_s; PVal _r2452 = pn_str("  nfds_t nf = (nfds_t)fds.u.l->len;\n"); pn_add(_l2452, _r2452); });
  pv_s = ({ PVal _l2453 = pv_s; PVal _r2453 = pn_str("  struct pollfd *pfds = (struct pollfd*)malloc(sizeof(struct pollfd) * nf);\n"); pn_add(_l2453, _r2453); });
  pv_s = ({ PVal _l2454 = pv_s; PVal _r2454 = pn_str("  for (nfds_t i = 0; i < nf; i++) { pfds[i].fd = (int)fds.u.l->items[i].u.i; pfds[i].events = POLLIN; pfds[i].revents = 0; }\n"); pn_add(_l2454, _r2454); });
  pv_s = ({ PVal _l2455 = pv_s; PVal _r2455 = pn_str("  int r = poll(pfds, nf, (int)timeout_ms.u.i);\n"); pn_add(_l2455, _r2455); });
  pv_s = ({ PVal _l2456 = pv_s; PVal _r2456 = pn_str("  if (r > 0) {\n"); pn_add(_l2456, _r2456); });
  pv_s = ({ PVal _l2457 = pv_s; PVal _r2457 = pn_str("    for (nfds_t i = 0; i < nf; i++) {\n"); pn_add(_l2457, _r2457); });
  pv_s = ({ PVal _l2458 = pv_s; PVal _r2458 = pn_str("      if (pfds[i].revents & (POLLIN | POLLHUP | POLLERR)) pn_list_push(out, fds.u.l->items[i]);\n"); pn_add(_l2458, _r2458); });
  pv_s = ({ PVal _l2459 = pv_s; PVal _r2459 = pn_str("    }\n"); pn_add(_l2459, _r2459); });
  pv_s = ({ PVal _l2460 = pv_s; PVal _r2460 = pn_str("  }\n"); pn_add(_l2460, _r2460); });
  pv_s = ({ PVal _l2461 = pv_s; PVal _r2461 = pn_str("  free(pfds); return out;\n"); pn_add(_l2461, _r2461); });
  pv_s = ({ PVal _l2462 = pv_s; PVal _r2462 = pn_str("}\n"); pn_add(_l2462, _r2462); });
  pv_s = ({ PVal _l2463 = pv_s; PVal _r2463 = pn_str("static PVal pn_env_set(PVal k, PVal v) { return pn_bool(setenv(k.u.s->data, v.u.s->data, 1) == 0); }\n"); pn_add(_l2463, _r2463); });
  pv_s = ({ PVal _l2464 = pv_s; PVal _r2464 = pn_str("static PVal pn_env_unset(PVal k) { return pn_bool(unsetenv(k.u.s->data) == 0); }\n"); pn_add(_l2464, _r2464); });
  pv_s = ({ PVal _l2465 = pv_s; PVal _r2465 = pn_str("static PVal pn_cwd(void) { char buf[4096]; if (!getcwd(buf, sizeof(buf))) return pn_str(\"\"); return pn_str(buf); }\n"); pn_add(_l2465, _r2465); });
  pv_s = ({ PVal _l2466 = pv_s; PVal _r2466 = pn_str("static PVal pn_chdir(PVal p) { return pn_bool(chdir(p.u.s->data) == 0); }\n"); pn_add(_l2466, _r2466); });
  pv_s = ({ PVal _l2467 = pv_s; PVal _r2467 = pn_str("static PVal pn_getpid(void) { return pn_int((int64_t)getpid()); }\n"); pn_add(_l2467, _r2467); });
  pv_s = ({ PVal _l2468 = pv_s; PVal _r2468 = pn_str("static PVal pn_mono_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return pn_int((int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec); }\n"); pn_add(_l2468, _r2468); });
  pv_s = ({ PVal _l2469 = pv_s; PVal _r2469 = pn_str("static PVal pn_random_bytes(PVal count) {\n"); pn_add(_l2469, _r2469); });
  pv_s = ({ PVal _l2470 = pv_s; PVal _r2470 = pn_str("  int64_t n = count.u.i; if (n < 0) n = 0; if (n > 65536) n = 65536;\n"); pn_add(_l2470, _r2470); });
  pv_s = ({ PVal _l2471 = pv_s; PVal _r2471 = pn_str("  FILE *f = fopen(\"/dev/urandom\", \"rb\"); if (!f) pn_die(\"cannot open /dev/urandom\");\n"); pn_add(_l2471, _r2471); });
  pv_s = ({ PVal _l2472 = pv_s; PVal _r2472 = pn_str("  PVal out = pn_list_new(); unsigned char buf[256]; int64_t left = n;\n"); pn_add(_l2472, _r2472); });
  pv_s = ({ PVal _l2473 = pv_s; PVal _r2473 = pn_str("  while (left > 0) {\n"); pn_add(_l2473, _r2473); });
  pv_s = ({ PVal _l2474 = pv_s; PVal _r2474 = pn_str("    size_t want = (size_t)(left > 256 ? 256 : left);\n"); pn_add(_l2474, _r2474); });
  pv_s = ({ PVal _l2475 = pv_s; PVal _r2475 = pn_str("    size_t got = fread(buf, 1, want, f); if (got == 0) { fclose(f); pn_die(\"urandom read failed\"); }\n"); pn_add(_l2475, _r2475); });
  pv_s = ({ PVal _l2476 = pv_s; PVal _r2476 = pn_str("    for (size_t i = 0; i < got; i++) pn_list_push(out, pn_int((int64_t)buf[i]));\n"); pn_add(_l2476, _r2476); });
  pv_s = ({ PVal _l2477 = pv_s; PVal _r2477 = pn_str("    left -= (int64_t)got;\n"); pn_add(_l2477, _r2477); });
  pv_s = ({ PVal _l2478 = pv_s; PVal _r2478 = pn_str("  } fclose(f); return out;\n"); pn_add(_l2478, _r2478); });
  pv_s = ({ PVal _l2479 = pv_s; PVal _r2479 = pn_str("}\n"); pn_add(_l2479, _r2479); });
  pv_s = ({ PVal _l2480 = pv_s; PVal _r2480 = pn_str("static PVal pn_random_int(PVal lo, PVal hi) {\n"); pn_add(_l2480, _r2480); });
  pv_s = ({ PVal _l2481 = pv_s; PVal _r2481 = pn_str("  if (hi.u.i <= lo.u.i) return lo;\n"); pn_add(_l2481, _r2481); });
  pv_s = ({ PVal _l2482 = pv_s; PVal _r2482 = pn_str("  uint64_t span = (uint64_t)hi.u.i - (uint64_t)lo.u.i + 1ULL;\n"); pn_add(_l2482, _r2482); });
  pv_s = ({ PVal _l2483 = pv_s; PVal _r2483 = pn_str("  FILE *f = fopen(\"/dev/urandom\", \"rb\"); if (!f) pn_die(\"cannot open /dev/urandom\");\n"); pn_add(_l2483, _r2483); });
  pv_s = ({ PVal _l2484 = pv_s; PVal _r2484 = pn_str("  uint64_t r = 0; if (fread(&r, 1, sizeof(r), f) != sizeof(r)) { fclose(f); pn_die(\"urandom read failed\"); }\n"); pn_add(_l2484, _r2484); });
  pv_s = ({ PVal _l2485 = pv_s; PVal _r2485 = pn_str("  fclose(f); return pn_int((int64_t)((uint64_t)lo.u.i + (span ? (r % span) : r)));\n"); pn_add(_l2485, _r2485); });
  pv_s = ({ PVal _l2486 = pv_s; PVal _r2486 = pn_str("}\n"); pn_add(_l2486, _r2486); });
  pv_s = ({ PVal _l2487 = pv_s; PVal _r2487 = pn_str("static PVal pn_sleep_ms(PVal ms) {\n"); pn_add(_l2487, _r2487); });
  pv_s = ({ PVal _l2488 = pv_s; PVal _r2488 = pn_str("  if (ms.u.i <= 0) return pn_null();\n"); pn_add(_l2488, _r2488); });
  pv_s = ({ PVal _l2489 = pv_s; PVal _r2489 = pn_str("  struct timespec req; req.tv_sec = ms.u.i / 1000; req.tv_nsec = (ms.u.i % 1000) * 1000000L;\n"); pn_add(_l2489, _r2489); });
  pv_s = ({ PVal _l2490 = pv_s; PVal _r2490 = pn_str("  nanosleep(&req, NULL); return pn_null();\n"); pn_add(_l2490, _r2490); });
  pv_s = ({ PVal _l2491 = pv_s; PVal _r2491 = pn_str("}\n"); pn_add(_l2491, _r2491); });
  pv_s = ({ PVal _l2492 = pv_s; PVal _r2492 = pn_str("static PVal pn_fs_remove(PVal p) { return pn_bool(remove(p.u.s->data) == 0); }\n"); pn_add(_l2492, _r2492); });
  pv_s = ({ PVal _l2493 = pv_s; PVal _r2493 = pn_str("static PVal pn_fs_size(PVal p) { struct stat st; if (stat(p.u.s->data, &st) != 0) return pn_int(-1); return pn_int((int64_t)st.st_size); }\n"); pn_add(_l2493, _r2493); });
  pv_s = ({ PVal _l2494 = pv_s; PVal _r2494 = pn_str("static PVal pn_stdin_line(void) {\n"); pn_add(_l2494, _r2494); });
  pv_s = ({ PVal _l2495 = pv_s; PVal _r2495 = pn_str("  PBuf b = {NULL,0,0}; int ch;\n"); pn_add(_l2495, _r2495); });
  pv_s = ({ PVal _l2496 = pv_s; PVal _r2496 = pn_str("  while ((ch = fgetc(stdin)) != EOF && ch != '\\n') { char c = (char)ch; pb_add(&b, &c, 1); }\n"); pn_add(_l2496, _r2496); });
  pv_s = ({ PVal _l2497 = pv_s; PVal _r2497 = pn_str("  if (ch == EOF && b.len == 0) return pn_null();\n"); pn_add(_l2497, _r2497); });
  pv_s = ({ PVal _l2498 = pv_s; PVal _r2498 = pn_str("  PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r;\n"); pn_add(_l2498, _r2498); });
  pv_s = ({ PVal _l2499 = pv_s; PVal _r2499 = pn_str("}\n"); pn_add(_l2499, _r2499); });
  pv_s = ({ PVal _l2500 = pv_s; PVal _r2500 = pn_str("static PVal pn_stdin_bytes(PVal count) {\n"); pn_add(_l2500, _r2500); });
  pv_s = ({ PVal _l2501 = pv_s; PVal _r2501 = pn_str("  int64_t n = count.u.i; if (n <= 0) return pn_str(\"\");\n"); pn_add(_l2501, _r2501); });
  pv_s = ({ PVal _l2502 = pv_s; PVal _r2502 = pn_str("  char *buf = (char*)malloc((size_t)n + 1); size_t got = fread(buf, 1, (size_t)n, stdin);\n"); pn_add(_l2502, _r2502); });
  pv_s = ({ PVal _l2503 = pv_s; PVal _r2503 = pn_str("  PVal r = pn_str_n(buf, got); free(buf); return r;\n"); pn_add(_l2503, _r2503); });
  pv_s = ({ PVal _l2504 = pv_s; PVal _r2504 = pn_str("}\n"); pn_add(_l2504, _r2504); });
  pv_s = ({ PVal _l2505 = pv_s; PVal _r2505 = pn_str("static PVal pn_stdout_raw(PVal s) {\n"); pn_add(_l2505, _r2505); });
  pv_s = ({ PVal _l2506 = pv_s; PVal _r2506 = pn_str("  if (s.tag == PN_STR) { fwrite(s.u.s->data, 1, s.u.s->len, stdout); }\n"); pn_add(_l2506, _r2506); });
  pv_s = ({ PVal _l2507 = pv_s; PVal _r2507 = pn_str("  else { PVal t = pn_to_str(s); fwrite(t.u.s->data, 1, t.u.s->len, stdout); }\n"); pn_add(_l2507, _r2507); });
  pv_s = ({ PVal _l2508 = pv_s; PVal _r2508 = pn_str("  fflush(stdout); return pn_null();\n"); pn_add(_l2508, _r2508); });
  pv_s = ({ PVal _l2509 = pv_s; PVal _r2509 = pn_str("}\n"); pn_add(_l2509, _r2509); });
  pv_s = ({ PVal _l2510 = pv_s; PVal _r2510 = pn_str("static PVal pn_process_run(PVal cmd) {\n"); pn_add(_l2510, _r2510); });
  pv_s = ({ PVal _l2511 = pv_s; PVal _r2511 = pn_str("  FILE *p = popen(cmd.u.s->data, \"r\");\n"); pn_add(_l2511, _r2511); });
  pv_s = ({ PVal _l2512 = pv_s; PVal _r2512 = pn_str("  if (!p) pn_die(\"popen() failed\");\n"); pn_add(_l2512, _r2512); });
  pv_s = ({ PVal _l2513 = pv_s; PVal _r2513 = pn_str("  PBuf b = {NULL,0,0}; char tmp[1024]; size_t g;\n"); pn_add(_l2513, _r2513); });
  pv_s = ({ PVal _l2514 = pv_s; PVal _r2514 = pn_str("  while ((g = fread(tmp, 1, sizeof(tmp), p)) > 0) pb_add(&b, tmp, g);\n"); pn_add(_l2514, _r2514); });
  pv_s = ({ PVal _l2515 = pv_s; PVal _r2515 = pn_str("  int st = pclose(p);\n"); pn_add(_l2515, _r2515); });
  pv_s = ({ PVal _l2516 = pv_s; PVal _r2516 = pn_str("  PVal out = pn_dict_new();\n"); pn_add(_l2516, _r2516); });
  pv_s = ({ PVal _l2517 = pv_s; PVal _r2517 = pn_str("  pn_dict_set(out, pn_str(\"code\"), pn_int(st));\n"); pn_add(_l2517, _r2517); });
  pv_s = ({ PVal _l2518 = pv_s; PVal _r2518 = pn_str("  pn_dict_set(out, pn_str(\"stdout\"), pn_str_n(b.data ? b.data : \"\", b.len));\n"); pn_add(_l2518, _r2518); });
  pv_s = ({ PVal _l2519 = pv_s; PVal _r2519 = pn_str("  free(b.data); return out;\n"); pn_add(_l2519, _r2519); });
  pv_s = ({ PVal _l2520 = pv_s; PVal _r2520 = pn_str("}\n"); pn_add(_l2520, _r2520); });
  pv_s = ({ PVal _l2521 = pv_s; PVal _r2521 = pn_str("static PVal pn_args(void) {\n"); pn_add(_l2521, _r2521); });
  pv_s = ({ PVal _l2522 = pv_s; PVal _r2522 = pn_str("  PVal out = pn_list_new();\n"); pn_add(_l2522, _r2522); });
  pv_s = ({ PVal _l2523 = pv_s; PVal _r2523 = pn_str("  for (int i = 1; i < pn_argc; i++) pn_list_push(out, pn_str(pn_argv[i]));\n"); pn_add(_l2523, _r2523); });
  pv_s = ({ PVal _l2524 = pv_s; PVal _r2524 = pn_str("  return out;\n"); pn_add(_l2524, _r2524); });
  pv_s = ({ PVal _l2525 = pv_s; PVal _r2525 = pn_str("}\n"); pn_add(_l2525, _r2525); });
  pv_s = ({ PVal _l2526 = pv_s; PVal _r2526 = pn_str("static PVal pn_now(void) {\n"); pn_add(_l2526, _r2526); });
  pv_s = ({ PVal _l2527 = pv_s; PVal _r2527 = pn_str("  struct timespec ts; clock_gettime(CLOCK_REALTIME, &ts);\n"); pn_add(_l2527, _r2527); });
  pv_s = ({ PVal _l2528 = pv_s; PVal _r2528 = pn_str("  return pn_float((double)ts.tv_sec + (double)ts.tv_nsec / 1e9);\n"); pn_add(_l2528, _r2528); });
  pv_s = ({ PVal _l2529 = pv_s; PVal _r2529 = pn_str("}\n"); pn_add(_l2529, _r2529); });
  pv_s = ({ PVal _l2530 = pv_s; PVal _r2530 = pn_str("static PVal pn_exit(PVal code) { fflush(stdout); fflush(stderr); exit((int)code.u.i); return pn_null(); }\n"); pn_add(_l2530, _r2530); });
  pv_s = ({ PVal _l2531 = pv_s; PVal _r2531 = pn_str("static PVal pn_iter_keys(PVal v) {\n"); pn_add(_l2531, _r2531); });
  pv_s = ({ PVal _l2532 = pv_s; PVal _r2532 = pn_str("  if (v.tag == PN_LIST) return v;\n"); pn_add(_l2532, _r2532); });
  pv_s = ({ PVal _l2533 = pv_s; PVal _r2533 = pn_str("  if (v.tag == PN_DICT) { PVal l = pn_list_new(); for (int64_t i = 0; i < v.u.d->len; i++) pn_list_push(l, v.u.d->keys[i]); return l; }\n"); pn_add(_l2533, _r2533); });
  pv_s = ({ PVal _l2534 = pv_s; PVal _r2534 = pn_str("  if (v.tag == PN_STR) { PVal l = pn_list_new(); int64_t n = (int64_t)pn_utf8_len(v.u.s->data, v.u.s->len); for (int64_t i = 0; i < n; i++) pn_list_push(l, pn_get(v, pn_int(i))); return l; }\n"); pn_add(_l2534, _r2534); });
  pv_s = ({ PVal _l2535 = pv_s; PVal _r2535 = pn_str("  pn_die(\"value is not iterable\"); return pn_list_new();\n"); pn_add(_l2535, _r2535); });
  pv_s = ({ PVal _l2536 = pv_s; PVal _r2536 = pn_str("}\n\n"); pn_add(_l2536, _r2536); });
  { PVal _rv = pv_s; return _rv; }
  return pn_null();
}

static PVal pf_c_str_escape(PVal pv_text) {
  PVal pv_raw = pn_utf8_bytes(pv_text);
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  PVal pv_n = pn_len(pv_raw);
  while (pn_truthy(({ PVal _l2537 = pv_i; PVal _r2537 = pv_n; pn_bool(pn_cmp(_l2537, _r2537) < 0); }))) {
    PVal pv_b = pn_get(pv_raw, pv_i);
    if (pn_truthy(({ PVal _l2538 = pv_b; PVal _r2538 = pn_int(92LL); pn_bool(pn_eq(_l2538, _r2538)); }))) {
      pv_out = ({ PVal _l2539 = pv_out; PVal _r2539 = pn_str("\\\\"); pn_add(_l2539, _r2539); });
    } else {
      if (pn_truthy(({ PVal _l2540 = pv_b; PVal _r2540 = pn_int(34LL); pn_bool(pn_eq(_l2540, _r2540)); }))) {
        pv_out = ({ PVal _l2541 = pv_out; PVal _r2541 = pn_str("\\\""); pn_add(_l2541, _r2541); });
      } else {
        if (pn_truthy(({ PVal _l2542 = pv_b; PVal _r2542 = pn_int(10LL); pn_bool(pn_eq(_l2542, _r2542)); }))) {
          pv_out = ({ PVal _l2543 = pv_out; PVal _r2543 = pn_str("\\n"); pn_add(_l2543, _r2543); });
        } else {
          if (pn_truthy(({ PVal _l2544 = pv_b; PVal _r2544 = pn_int(13LL); pn_bool(pn_eq(_l2544, _r2544)); }))) {
            pv_out = ({ PVal _l2545 = pv_out; PVal _r2545 = pn_str("\\r"); pn_add(_l2545, _r2545); });
          } else {
            if (pn_truthy(({ PVal _l2546 = pv_b; PVal _r2546 = pn_int(9LL); pn_bool(pn_eq(_l2546, _r2546)); }))) {
              pv_out = ({ PVal _l2547 = pv_out; PVal _r2547 = pn_str("\\t"); pn_add(_l2547, _r2547); });
            } else {
              if (pn_truthy(({ PVal _l2548 = pv_b; PVal _r2548 = pn_int(0LL); pn_bool(pn_eq(_l2548, _r2548)); }))) {
                pv_out = ({ PVal _l2549 = pv_out; PVal _r2549 = pn_str("\\0"); pn_add(_l2549, _r2549); });
              } else {
                if (pn_truthy(({ PVal _a2550 = ({ PVal _l2551 = pv_b; PVal _r2551 = pn_int(32LL); pn_bool(pn_cmp(_l2551, _r2551) >= 0); }); pn_truthy(_a2550) ? (({ PVal _l2552 = pv_b; PVal _r2552 = pn_int(126LL); pn_bool(pn_cmp(_l2552, _r2552) <= 0); })) : _a2550; }))) {
                  pv_out = ({ PVal _l2553 = pv_out; PVal _r2553 = pn_chr(pv_b); pn_add(_l2553, _r2553); });
                } else {
                  PVal pv_hex = pn_str("0123456789abcdef");
                  pv_out = ({ PVal _l2554 = ({ PVal _l2555 = ({ PVal _l2556 = pv_out; PVal _r2556 = pn_str("\\x"); pn_add(_l2556, _r2556); }); PVal _r2555 = pn_get(pv_hex, ({ PVal _l2557 = pv_b; PVal _r2557 = pn_int(16LL); pn_fdiv(_l2557, _r2557); })); pn_add(_l2555, _r2555); }); PVal _r2554 = pn_get(pv_hex, ({ PVal _l2558 = pv_b; PVal _r2558 = pn_int(16LL); pn_mod(_l2558, _r2558); })); pn_add(_l2554, _r2554); });
                }
              }
            }
          }
        }
      }
    }
    pv_i = ({ PVal _l2559 = pv_i; PVal _r2559 = pn_int(1LL); pn_add(_l2559, _r2559); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_c_var(PVal pv_name) {
  { PVal _rv = ({ PVal _l2560 = pn_str("pv_"); PVal _r2560 = pv_name; pn_add(_l2560, _r2560); }); return _rv; }
  return pn_null();
}

static PVal pf_c_fn(PVal pv_name) {
  { PVal _rv = ({ PVal _l2561 = pn_str("pf_"); PVal _r2561 = pv_name; pn_add(_l2561, _r2561); }); return _rv; }
  return pn_null();
}

static PVal pf_next_tmp(PVal pv_state) {
  PVal pv_id = pn_get(pv_state, pn_str("tmp"));
  pn_set(pv_state, pn_str("tmp"), ({ PVal _l2562 = pv_id; PVal _r2562 = pn_int(1LL); pn_add(_l2562, _r2562); }));
  { PVal _rv = pn_to_str(pv_id); return _rv; }
  return pn_null();
}

static PVal pf_dirname_simple(PVal pv_path) {
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  if (pn_truthy(({ PVal _l2563 = pn_len(pv_parts); PVal _r2563 = pn_int(1LL); pn_bool(pn_cmp(_l2563, _r2563) <= 0); }))) {
    { PVal _rv = pn_str("."); return _rv; }
  }
  (void)(pn_list_pop(pv_parts));
  PVal pv_joined = pn_join(pv_parts, pn_str("/"));
  if (pn_truthy(({ PVal _l2564 = pn_len(pv_joined); PVal _r2564 = pn_int(0LL); pn_bool(pn_eq(_l2564, _r2564)); }))) {
    { PVal _rv = pn_str("/"); return _rv; }
  }
  { PVal _rv = pv_joined; return _rv; }
  return pn_null();
}

static PVal pf_normalize_path(PVal pv_path) {
  PVal pv_absolute = pn_starts_with(pv_path, pn_str("/"));
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  PVal pv_stack = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2565 = pv_i; PVal _r2565 = pn_len(pv_parts); pn_bool(pn_cmp(_l2565, _r2565) < 0); }))) {
    PVal pv_p = pn_get(pv_parts, pv_i);
    if (pn_truthy(({ PVal _o2566 = ({ PVal _l2567 = pv_p; PVal _r2567 = pn_str(""); pn_bool(pn_eq(_l2567, _r2567)); }); pn_truthy(_o2566) ? _o2566 : (({ PVal _l2568 = pv_p; PVal _r2568 = pn_str("."); pn_bool(pn_eq(_l2568, _r2568)); })); }))) {
      pv_i = ({ PVal _l2569 = pv_i; PVal _r2569 = pn_int(1LL); pn_add(_l2569, _r2569); });
      continue;
    }
    if (pn_truthy(({ PVal _l2570 = pv_p; PVal _r2570 = pn_str(".."); pn_bool(pn_eq(_l2570, _r2570)); }))) {
      if (pn_truthy(({ PVal _a2571 = ({ PVal _l2572 = pn_len(pv_stack); PVal _r2572 = pn_int(0LL); pn_bool(pn_cmp(_l2572, _r2572) > 0); }); pn_truthy(_a2571) ? (({ PVal _l2573 = pn_get(pv_stack, ({ PVal _l2574 = pn_len(pv_stack); PVal _r2574 = pn_int(1LL); pn_sub(_l2574, _r2574); })); PVal _r2573 = pn_str(".."); pn_bool(!pn_eq(_l2573, _r2573)); })) : _a2571; }))) {
        (void)(pn_list_pop(pv_stack));
      } else {
        if (pn_truthy(pn_bool(!pn_truthy(pv_absolute)))) {
          (void)(pn_list_push(pv_stack, pn_str("..")));
        }
      }
    } else {
      (void)(pn_list_push(pv_stack, pv_p));
    }
    pv_i = ({ PVal _l2575 = pv_i; PVal _r2575 = pn_int(1LL); pn_add(_l2575, _r2575); });
  }
  PVal pv_out = pn_join(pv_stack, pn_str("/"));
  if (pn_truthy(pv_absolute)) {
    { PVal _rv = ({ PVal _l2576 = pn_str("/"); PVal _r2576 = pv_out; pn_add(_l2576, _r2576); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2577 = pn_len(pv_out); PVal _r2577 = pn_int(0LL); pn_bool(pn_eq(_l2577, _r2577)); }))) {
    { PVal _rv = pn_str("."); return _rv; }
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_resolve_module(PVal pv_base_file, PVal pv_imp_path) {
  PVal pv_target = pv_imp_path;
  if (pn_truthy(pn_bool(!pn_truthy(pn_starts_with(pv_target, pn_str("/")))))) {
    pv_target = ({ PVal _l2578 = ({ PVal _l2579 = pf_dirname_simple(pv_base_file); PVal _r2579 = pn_str("/"); pn_add(_l2579, _r2579); }); PVal _r2578 = pv_target; pn_add(_l2578, _r2578); });
  }
  if (pn_truthy(pn_bool(!pn_truthy(pn_ends_with(pv_target, pn_str(".pn")))))) {
    pv_target = ({ PVal _l2580 = pv_target; PVal _r2580 = pn_str(".pn"); pn_add(_l2580, _r2580); });
  }
  { PVal _rv = pf_normalize_path(pv_target); return _rv; }
  return pn_null();
}

static PVal pf_collect_modules(PVal pv_file_path, PVal pv_visited, PVal pv_fn_nodes, PVal pv_main_stmts, PVal pv_is_entry) {
  PVal pv_norm = pf_normalize_path(pv_file_path);
  if (pn_truthy(pn_dict_has(pv_visited, pv_norm))) {
    return pn_null();
  }
  pn_set(pv_visited, pv_norm, pn_bool(1));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_norm))))) {
    (void)(pn_print((PVal[]){({ PVal _l2581 = pn_str("error: imported module not found: "); PVal _r2581 = pv_norm; pn_add(_l2581, _r2581); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  PVal pv_src = pn_read_file(pv_norm);
  PVal pv_ctx = pf_make_context(pv_norm, pv_src);
  PVal pv_toks = pf_tokenize(pv_ctx);
  PVal pv_prog = pf_parse(pv_ctx, pv_toks);
  if (pn_truthy(({ PVal _l2582 = pn_get(pv_ctx, pn_str("errors")); PVal _r2582 = pn_int(0LL); pn_bool(pn_cmp(_l2582, _r2582) > 0); }))) {
    (void)(pn_print((PVal[]){pf_format_human(pv_ctx)}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2583 = pv_i; PVal _r2583 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2583, _r2583) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _a2584 = ({ PVal _a2585 = ({ PVal _l2586 = pn_get(pv_s, pn_str("k")); PVal _r2586 = pn_str("Import"); pn_bool(pn_eq(_l2586, _r2586)); }); pn_truthy(_a2585) ? (pn_dict_has(pv_s, pn_str("path"))) : _a2585; }); pn_truthy(_a2584) ? (({ PVal _l2587 = pn_len(pn_get(pv_s, pn_str("path"))); PVal _r2587 = pn_int(0LL); pn_bool(pn_cmp(_l2587, _r2587) > 0); })) : _a2584; }))) {
      PVal pv_dep = pf_resolve_module(pv_norm, pn_get(pv_s, pn_str("path")));
      (void)(pf_collect_modules(pv_dep, pv_visited, pv_fn_nodes, pv_main_stmts, pn_bool(0)));
    }
    pv_i = ({ PVal _l2588 = pv_i; PVal _r2588 = pn_int(1LL); pn_add(_l2588, _r2588); });
  }
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2589 = pv_i; PVal _r2589 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2589, _r2589) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l2590 = pn_get(pv_s, pn_str("k")); PVal _r2590 = pn_str("Fn"); pn_bool(pn_eq(_l2590, _r2590)); }))) {
      (void)(pn_list_push(pv_fn_nodes, pv_s));
    } else {
      if (pn_truthy(({ PVal _a2591 = ({ PVal _a2592 = pv_is_entry; pn_truthy(_a2592) ? (({ PVal _l2593 = pn_get(pv_s, pn_str("k")); PVal _r2593 = pn_str("Import"); pn_bool(!pn_eq(_l2593, _r2593)); })) : _a2592; }); pn_truthy(_a2591) ? (({ PVal _l2594 = pn_get(pv_s, pn_str("k")); PVal _r2594 = pn_str("Struct"); pn_bool(!pn_eq(_l2594, _r2594)); })) : _a2591; }))) {
        (void)(pn_list_push(pv_main_stmts, pv_s));
      } else {
        if (pn_truthy(({ PVal _a2595 = pn_bool(!pn_truthy(pv_is_entry)); pn_truthy(_a2595) ? (({ PVal _l2596 = pn_get(pv_s, pn_str("k")); PVal _r2596 = pn_str("Let"); pn_bool(pn_eq(_l2596, _r2596)); })) : _a2595; }))) {
          (void)(pn_list_push(pv_main_stmts, pv_s));
        }
      }
    }
    pv_i = ({ PVal _l2597 = pv_i; PVal _r2597 = pn_int(1LL); pn_add(_l2597, _r2597); });
  }
  return pn_null();
}

static PVal pf_emit_full_expr(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l2598 = pv_k; PVal _r2598 = pn_str("Null"); pn_bool(pn_eq(_l2598, _r2598)); }))) {
    { PVal _rv = pn_str("pn_null()"); return _rv; }
  }
  if (pn_truthy(({ PVal _l2599 = pv_k; PVal _r2599 = pn_str("Bool"); pn_bool(pn_eq(_l2599, _r2599)); }))) {
    if (pn_truthy(pn_get(pv_e, pn_str("v")))) {
      { PVal _rv = pn_str("pn_bool(1)"); return _rv; }
    }
    { PVal _rv = pn_str("pn_bool(0)"); return _rv; }
  }
  if (pn_truthy(({ PVal _l2600 = pv_k; PVal _r2600 = pn_str("Int"); pn_bool(pn_eq(_l2600, _r2600)); }))) {
    { PVal _rv = ({ PVal _l2601 = ({ PVal _l2602 = pn_str("pn_int("); PVal _r2602 = pn_to_str(pn_get(pv_e, pn_str("v"))); pn_add(_l2602, _r2602); }); PVal _r2601 = pn_str("LL)"); pn_add(_l2601, _r2601); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2603 = pv_k; PVal _r2603 = pn_str("Float"); pn_bool(pn_eq(_l2603, _r2603)); }))) {
    { PVal _rv = ({ PVal _l2604 = ({ PVal _l2605 = pn_str("pn_float("); PVal _r2605 = pn_to_str(pn_get(pv_e, pn_str("v"))); pn_add(_l2605, _r2605); }); PVal _r2604 = pn_str(")"); pn_add(_l2604, _r2604); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2606 = pv_k; PVal _r2606 = pn_str("Str"); pn_bool(pn_eq(_l2606, _r2606)); }))) {
    PVal pv_sv = pn_get(pv_e, pn_str("v"));
    PVal pv_sbytes = pn_utf8_bytes(pv_sv);
    if (pn_truthy(({ PVal _l2607 = pn_len(pv_sbytes); PVal _r2607 = pn_int(0LL); pn_bool(pn_eq(_l2607, _r2607)); }))) {
      { PVal _rv = pn_str("pn_str(\"\")"); return _rv; }
    }
    PVal pv_has_nul = pn_bool(0);
    PVal pv_bi = pn_int(0LL);
    while (pn_truthy(({ PVal _l2608 = pv_bi; PVal _r2608 = pn_len(pv_sbytes); pn_bool(pn_cmp(_l2608, _r2608) < 0); }))) {
      if (pn_truthy(({ PVal _l2609 = pn_get(pv_sbytes, pv_bi); PVal _r2609 = pn_int(0LL); pn_bool(pn_eq(_l2609, _r2609)); }))) {
        pv_has_nul = pn_bool(1);
        break;
      }
      pv_bi = ({ PVal _l2610 = pv_bi; PVal _r2610 = pn_int(1LL); pn_add(_l2610, _r2610); });
    }
    if (pn_truthy(pv_has_nul)) {
      { PVal _rv = ({ PVal _l2611 = ({ PVal _l2612 = ({ PVal _l2613 = ({ PVal _l2614 = pn_str("pn_str_n(\""); PVal _r2614 = pf_c_str_escape(pv_sv); pn_add(_l2614, _r2614); }); PVal _r2613 = pn_str("\", "); pn_add(_l2613, _r2613); }); PVal _r2612 = pn_to_str(pn_len(pv_sbytes)); pn_add(_l2612, _r2612); }); PVal _r2611 = pn_str(")"); pn_add(_l2611, _r2611); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l2615 = ({ PVal _l2616 = pn_str("pn_str(\""); PVal _r2616 = pf_c_str_escape(pv_sv); pn_add(_l2616, _r2616); }); PVal _r2615 = pn_str("\")"); pn_add(_l2615, _r2615); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2617 = pv_k; PVal _r2617 = pn_str("Ident"); pn_bool(pn_eq(_l2617, _r2617)); }))) {
    { PVal _rv = pf_c_var(pn_get(pv_e, pn_str("name"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l2618 = pv_k; PVal _r2618 = pn_str("Array"); pn_bool(pn_eq(_l2618, _r2618)); }))) {
    PVal pv_items = pn_get(pv_e, pn_str("items"));
    if (pn_truthy(({ PVal _l2619 = pn_len(pv_items); PVal _r2619 = pn_int(0LL); pn_bool(pn_eq(_l2619, _r2619)); }))) {
      { PVal _rv = pn_str("pn_list_new()"); return _rv; }
    }
    PVal pv_t = pf_next_tmp(pv_state);
    PVal pv_s = ({ PVal _l2620 = ({ PVal _l2621 = pn_str("({ PVal _l"); PVal _r2621 = pv_t; pn_add(_l2621, _r2621); }); PVal _r2620 = pn_str(" = pn_list_new(); "); pn_add(_l2620, _r2620); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2622 = pv_i; PVal _r2622 = pn_len(pv_items); pn_bool(pn_cmp(_l2622, _r2622) < 0); }))) {
      pv_s = ({ PVal _l2623 = ({ PVal _l2624 = ({ PVal _l2625 = ({ PVal _l2626 = ({ PVal _l2627 = pv_s; PVal _r2627 = pn_str("pn_list_push(_l"); pn_add(_l2627, _r2627); }); PVal _r2626 = pv_t; pn_add(_l2626, _r2626); }); PVal _r2625 = pn_str(", "); pn_add(_l2625, _r2625); }); PVal _r2624 = pf_emit_full_expr(pv_state, pn_get(pv_items, pv_i)); pn_add(_l2624, _r2624); }); PVal _r2623 = pn_str("); "); pn_add(_l2623, _r2623); });
      pv_i = ({ PVal _l2628 = pv_i; PVal _r2628 = pn_int(1LL); pn_add(_l2628, _r2628); });
    }
    { PVal _rv = ({ PVal _l2629 = ({ PVal _l2630 = ({ PVal _l2631 = pv_s; PVal _r2631 = pn_str("_l"); pn_add(_l2631, _r2631); }); PVal _r2630 = pv_t; pn_add(_l2630, _r2630); }); PVal _r2629 = pn_str("; })"); pn_add(_l2629, _r2629); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2632 = pv_k; PVal _r2632 = pn_str("Dict"); pn_bool(pn_eq(_l2632, _r2632)); }))) {
    PVal pv_entries = pn_get(pv_e, pn_str("entries"));
    if (pn_truthy(({ PVal _l2633 = pn_len(pv_entries); PVal _r2633 = pn_int(0LL); pn_bool(pn_eq(_l2633, _r2633)); }))) {
      { PVal _rv = pn_str("pn_dict_new()"); return _rv; }
    }
    PVal pv_t = pf_next_tmp(pv_state);
    PVal pv_s = ({ PVal _l2634 = ({ PVal _l2635 = pn_str("({ PVal _d"); PVal _r2635 = pv_t; pn_add(_l2635, _r2635); }); PVal _r2634 = pn_str(" = pn_dict_new(); "); pn_add(_l2634, _r2634); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2636 = pv_i; PVal _r2636 = pn_len(pv_entries); pn_bool(pn_cmp(_l2636, _r2636) < 0); }))) {
      PVal pv_pair = pn_get(pv_entries, pv_i);
      pv_s = ({ PVal _l2637 = ({ PVal _l2638 = ({ PVal _l2639 = ({ PVal _l2640 = ({ PVal _l2641 = ({ PVal _l2642 = ({ PVal _l2643 = pv_s; PVal _r2643 = pn_str("pn_dict_set(_d"); pn_add(_l2643, _r2643); }); PVal _r2642 = pv_t; pn_add(_l2642, _r2642); }); PVal _r2641 = pn_str(", "); pn_add(_l2641, _r2641); }); PVal _r2640 = pf_emit_full_expr(pv_state, pn_get(pv_pair, pn_int(0LL))); pn_add(_l2640, _r2640); }); PVal _r2639 = pn_str(", "); pn_add(_l2639, _r2639); }); PVal _r2638 = pf_emit_full_expr(pv_state, pn_get(pv_pair, pn_int(1LL))); pn_add(_l2638, _r2638); }); PVal _r2637 = pn_str("); "); pn_add(_l2637, _r2637); });
      pv_i = ({ PVal _l2644 = pv_i; PVal _r2644 = pn_int(1LL); pn_add(_l2644, _r2644); });
    }
    { PVal _rv = ({ PVal _l2645 = ({ PVal _l2646 = ({ PVal _l2647 = pv_s; PVal _r2647 = pn_str("_d"); pn_add(_l2647, _r2647); }); PVal _r2646 = pv_t; pn_add(_l2646, _r2646); }); PVal _r2645 = pn_str("; })"); pn_add(_l2645, _r2645); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2648 = pv_k; PVal _r2648 = pn_str("Un"); pn_bool(pn_eq(_l2648, _r2648)); }))) {
    PVal pv_inner = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l2649 = pn_get(pv_e, pn_str("op")); PVal _r2649 = pn_str("not"); pn_bool(pn_eq(_l2649, _r2649)); }))) {
      { PVal _rv = ({ PVal _l2650 = ({ PVal _l2651 = pn_str("pn_bool(!pn_truthy("); PVal _r2651 = pv_inner; pn_add(_l2651, _r2651); }); PVal _r2650 = pn_str("))"); pn_add(_l2650, _r2650); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l2652 = ({ PVal _l2653 = pn_str("pn_neg("); PVal _r2653 = pv_inner; pn_add(_l2653, _r2653); }); PVal _r2652 = pn_str(")"); pn_add(_l2652, _r2652); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2654 = pv_k; PVal _r2654 = pn_str("Bin"); pn_bool(pn_eq(_l2654, _r2654)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _l2655 = pv_op; PVal _r2655 = pn_str("and"); pn_bool(pn_eq(_l2655, _r2655)); }))) {
      PVal pv_t = pf_next_tmp(pv_state);
      PVal pv_lv = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("l")));
      PVal pv_rv = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("r")));
      { PVal _rv = ({ PVal _l2656 = ({ PVal _l2657 = ({ PVal _l2658 = ({ PVal _l2659 = ({ PVal _l2660 = ({ PVal _l2661 = ({ PVal _l2662 = ({ PVal _l2663 = ({ PVal _l2664 = ({ PVal _l2665 = pn_str("({ PVal _a"); PVal _r2665 = pv_t; pn_add(_l2665, _r2665); }); PVal _r2664 = pn_str(" = "); pn_add(_l2664, _r2664); }); PVal _r2663 = pv_lv; pn_add(_l2663, _r2663); }); PVal _r2662 = pn_str("; pn_truthy(_a"); pn_add(_l2662, _r2662); }); PVal _r2661 = pv_t; pn_add(_l2661, _r2661); }); PVal _r2660 = pn_str(") ? ("); pn_add(_l2660, _r2660); }); PVal _r2659 = pv_rv; pn_add(_l2659, _r2659); }); PVal _r2658 = pn_str(") : _a"); pn_add(_l2658, _r2658); }); PVal _r2657 = pv_t; pn_add(_l2657, _r2657); }); PVal _r2656 = pn_str("; })"); pn_add(_l2656, _r2656); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2666 = pv_op; PVal _r2666 = pn_str("or"); pn_bool(pn_eq(_l2666, _r2666)); }))) {
      PVal pv_t = pf_next_tmp(pv_state);
      PVal pv_lv = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("l")));
      PVal pv_rv = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("r")));
      { PVal _rv = ({ PVal _l2667 = ({ PVal _l2668 = ({ PVal _l2669 = ({ PVal _l2670 = ({ PVal _l2671 = ({ PVal _l2672 = ({ PVal _l2673 = ({ PVal _l2674 = ({ PVal _l2675 = ({ PVal _l2676 = pn_str("({ PVal _o"); PVal _r2676 = pv_t; pn_add(_l2676, _r2676); }); PVal _r2675 = pn_str(" = "); pn_add(_l2675, _r2675); }); PVal _r2674 = pv_lv; pn_add(_l2674, _r2674); }); PVal _r2673 = pn_str("; pn_truthy(_o"); pn_add(_l2673, _r2673); }); PVal _r2672 = pv_t; pn_add(_l2672, _r2672); }); PVal _r2671 = pn_str(") ? _o"); pn_add(_l2671, _r2671); }); PVal _r2670 = pv_t; pn_add(_l2670, _r2670); }); PVal _r2669 = pn_str(" : ("); pn_add(_l2669, _r2669); }); PVal _r2668 = pv_rv; pn_add(_l2668, _r2668); }); PVal _r2667 = pn_str("); })"); pn_add(_l2667, _r2667); }); return _rv; }
    }
    PVal pv_t = pf_next_tmp(pv_state);
    PVal pv_lc = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rc = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("r")));
    PVal pv_wrap = ({ PVal _l2677 = ({ PVal _l2678 = ({ PVal _l2679 = ({ PVal _l2680 = ({ PVal _l2681 = ({ PVal _l2682 = ({ PVal _l2683 = ({ PVal _l2684 = pn_str("({ PVal _l"); PVal _r2684 = pv_t; pn_add(_l2684, _r2684); }); PVal _r2683 = pn_str(" = "); pn_add(_l2683, _r2683); }); PVal _r2682 = pv_lc; pn_add(_l2682, _r2682); }); PVal _r2681 = pn_str("; PVal _r"); pn_add(_l2681, _r2681); }); PVal _r2680 = pv_t; pn_add(_l2680, _r2680); }); PVal _r2679 = pn_str(" = "); pn_add(_l2679, _r2679); }); PVal _r2678 = pv_rc; pn_add(_l2678, _r2678); }); PVal _r2677 = pn_str("; "); pn_add(_l2677, _r2677); });
    PVal pv_lv = ({ PVal _l2685 = pn_str("_l"); PVal _r2685 = pv_t; pn_add(_l2685, _r2685); });
    PVal pv_rv = ({ PVal _l2686 = pn_str("_r"); PVal _r2686 = pv_t; pn_add(_l2686, _r2686); });
    if (pn_truthy(({ PVal _l2687 = pv_op; PVal _r2687 = pn_str("+"); pn_bool(pn_eq(_l2687, _r2687)); }))) {
      { PVal _rv = ({ PVal _l2688 = ({ PVal _l2689 = ({ PVal _l2690 = ({ PVal _l2691 = ({ PVal _l2692 = pv_wrap; PVal _r2692 = pn_str("pn_add("); pn_add(_l2692, _r2692); }); PVal _r2691 = pv_lv; pn_add(_l2691, _r2691); }); PVal _r2690 = pn_str(", "); pn_add(_l2690, _r2690); }); PVal _r2689 = pv_rv; pn_add(_l2689, _r2689); }); PVal _r2688 = pn_str("); })"); pn_add(_l2688, _r2688); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2693 = pv_op; PVal _r2693 = pn_str("-"); pn_bool(pn_eq(_l2693, _r2693)); }))) {
      { PVal _rv = ({ PVal _l2694 = ({ PVal _l2695 = ({ PVal _l2696 = ({ PVal _l2697 = ({ PVal _l2698 = pv_wrap; PVal _r2698 = pn_str("pn_sub("); pn_add(_l2698, _r2698); }); PVal _r2697 = pv_lv; pn_add(_l2697, _r2697); }); PVal _r2696 = pn_str(", "); pn_add(_l2696, _r2696); }); PVal _r2695 = pv_rv; pn_add(_l2695, _r2695); }); PVal _r2694 = pn_str("); })"); pn_add(_l2694, _r2694); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2699 = pv_op; PVal _r2699 = pn_str("*"); pn_bool(pn_eq(_l2699, _r2699)); }))) {
      { PVal _rv = ({ PVal _l2700 = ({ PVal _l2701 = ({ PVal _l2702 = ({ PVal _l2703 = ({ PVal _l2704 = pv_wrap; PVal _r2704 = pn_str("pn_mul("); pn_add(_l2704, _r2704); }); PVal _r2703 = pv_lv; pn_add(_l2703, _r2703); }); PVal _r2702 = pn_str(", "); pn_add(_l2702, _r2702); }); PVal _r2701 = pv_rv; pn_add(_l2701, _r2701); }); PVal _r2700 = pn_str("); })"); pn_add(_l2700, _r2700); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2705 = pv_op; PVal _r2705 = pn_str("/"); pn_bool(pn_eq(_l2705, _r2705)); }))) {
      { PVal _rv = ({ PVal _l2706 = ({ PVal _l2707 = ({ PVal _l2708 = ({ PVal _l2709 = ({ PVal _l2710 = pv_wrap; PVal _r2710 = pn_str("pn_div("); pn_add(_l2710, _r2710); }); PVal _r2709 = pv_lv; pn_add(_l2709, _r2709); }); PVal _r2708 = pn_str(", "); pn_add(_l2708, _r2708); }); PVal _r2707 = pv_rv; pn_add(_l2707, _r2707); }); PVal _r2706 = pn_str("); })"); pn_add(_l2706, _r2706); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2711 = pv_op; PVal _r2711 = pn_str("div"); pn_bool(pn_eq(_l2711, _r2711)); }))) {
      { PVal _rv = ({ PVal _l2712 = ({ PVal _l2713 = ({ PVal _l2714 = ({ PVal _l2715 = ({ PVal _l2716 = pv_wrap; PVal _r2716 = pn_str("pn_fdiv("); pn_add(_l2716, _r2716); }); PVal _r2715 = pv_lv; pn_add(_l2715, _r2715); }); PVal _r2714 = pn_str(", "); pn_add(_l2714, _r2714); }); PVal _r2713 = pv_rv; pn_add(_l2713, _r2713); }); PVal _r2712 = pn_str("); })"); pn_add(_l2712, _r2712); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2717 = pv_op; PVal _r2717 = pn_str("%"); pn_bool(pn_eq(_l2717, _r2717)); }))) {
      { PVal _rv = ({ PVal _l2718 = ({ PVal _l2719 = ({ PVal _l2720 = ({ PVal _l2721 = ({ PVal _l2722 = pv_wrap; PVal _r2722 = pn_str("pn_mod("); pn_add(_l2722, _r2722); }); PVal _r2721 = pv_lv; pn_add(_l2721, _r2721); }); PVal _r2720 = pn_str(", "); pn_add(_l2720, _r2720); }); PVal _r2719 = pv_rv; pn_add(_l2719, _r2719); }); PVal _r2718 = pn_str("); })"); pn_add(_l2718, _r2718); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2723 = pv_op; PVal _r2723 = pn_str("=="); pn_bool(pn_eq(_l2723, _r2723)); }))) {
      { PVal _rv = ({ PVal _l2724 = ({ PVal _l2725 = ({ PVal _l2726 = ({ PVal _l2727 = ({ PVal _l2728 = pv_wrap; PVal _r2728 = pn_str("pn_bool(pn_eq("); pn_add(_l2728, _r2728); }); PVal _r2727 = pv_lv; pn_add(_l2727, _r2727); }); PVal _r2726 = pn_str(", "); pn_add(_l2726, _r2726); }); PVal _r2725 = pv_rv; pn_add(_l2725, _r2725); }); PVal _r2724 = pn_str(")); })"); pn_add(_l2724, _r2724); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2729 = pv_op; PVal _r2729 = pn_str("!="); pn_bool(pn_eq(_l2729, _r2729)); }))) {
      { PVal _rv = ({ PVal _l2730 = ({ PVal _l2731 = ({ PVal _l2732 = ({ PVal _l2733 = ({ PVal _l2734 = pv_wrap; PVal _r2734 = pn_str("pn_bool(!pn_eq("); pn_add(_l2734, _r2734); }); PVal _r2733 = pv_lv; pn_add(_l2733, _r2733); }); PVal _r2732 = pn_str(", "); pn_add(_l2732, _r2732); }); PVal _r2731 = pv_rv; pn_add(_l2731, _r2731); }); PVal _r2730 = pn_str(")); })"); pn_add(_l2730, _r2730); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2735 = pv_op; PVal _r2735 = pn_str("<"); pn_bool(pn_eq(_l2735, _r2735)); }))) {
      { PVal _rv = ({ PVal _l2736 = ({ PVal _l2737 = ({ PVal _l2738 = ({ PVal _l2739 = ({ PVal _l2740 = pv_wrap; PVal _r2740 = pn_str("pn_bool(pn_cmp("); pn_add(_l2740, _r2740); }); PVal _r2739 = pv_lv; pn_add(_l2739, _r2739); }); PVal _r2738 = pn_str(", "); pn_add(_l2738, _r2738); }); PVal _r2737 = pv_rv; pn_add(_l2737, _r2737); }); PVal _r2736 = pn_str(") < 0); })"); pn_add(_l2736, _r2736); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2741 = pv_op; PVal _r2741 = pn_str("<="); pn_bool(pn_eq(_l2741, _r2741)); }))) {
      { PVal _rv = ({ PVal _l2742 = ({ PVal _l2743 = ({ PVal _l2744 = ({ PVal _l2745 = ({ PVal _l2746 = pv_wrap; PVal _r2746 = pn_str("pn_bool(pn_cmp("); pn_add(_l2746, _r2746); }); PVal _r2745 = pv_lv; pn_add(_l2745, _r2745); }); PVal _r2744 = pn_str(", "); pn_add(_l2744, _r2744); }); PVal _r2743 = pv_rv; pn_add(_l2743, _r2743); }); PVal _r2742 = pn_str(") <= 0); })"); pn_add(_l2742, _r2742); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2747 = pv_op; PVal _r2747 = pn_str(">"); pn_bool(pn_eq(_l2747, _r2747)); }))) {
      { PVal _rv = ({ PVal _l2748 = ({ PVal _l2749 = ({ PVal _l2750 = ({ PVal _l2751 = ({ PVal _l2752 = pv_wrap; PVal _r2752 = pn_str("pn_bool(pn_cmp("); pn_add(_l2752, _r2752); }); PVal _r2751 = pv_lv; pn_add(_l2751, _r2751); }); PVal _r2750 = pn_str(", "); pn_add(_l2750, _r2750); }); PVal _r2749 = pv_rv; pn_add(_l2749, _r2749); }); PVal _r2748 = pn_str(") > 0); })"); pn_add(_l2748, _r2748); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2753 = pv_op; PVal _r2753 = pn_str(">="); pn_bool(pn_eq(_l2753, _r2753)); }))) {
      { PVal _rv = ({ PVal _l2754 = ({ PVal _l2755 = ({ PVal _l2756 = ({ PVal _l2757 = ({ PVal _l2758 = pv_wrap; PVal _r2758 = pn_str("pn_bool(pn_cmp("); pn_add(_l2758, _r2758); }); PVal _r2757 = pv_lv; pn_add(_l2757, _r2757); }); PVal _r2756 = pn_str(", "); pn_add(_l2756, _r2756); }); PVal _r2755 = pv_rv; pn_add(_l2755, _r2755); }); PVal _r2754 = pn_str(") >= 0); })"); pn_add(_l2754, _r2754); }); return _rv; }
    }
  }
  if (pn_truthy(({ PVal _l2759 = pv_k; PVal _r2759 = pn_str("Index"); pn_bool(pn_eq(_l2759, _r2759)); }))) {
    { PVal _rv = ({ PVal _l2760 = ({ PVal _l2761 = ({ PVal _l2762 = ({ PVal _l2763 = pn_str("pn_get("); PVal _r2763 = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l2763, _r2763); }); PVal _r2762 = pn_str(", "); pn_add(_l2762, _r2762); }); PVal _r2761 = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("idx"))); pn_add(_l2761, _r2761); }); PVal _r2760 = pn_str(")"); pn_add(_l2760, _r2760); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2764 = pv_k; PVal _r2764 = pn_str("Field"); pn_bool(pn_eq(_l2764, _r2764)); }))) {
    { PVal _rv = ({ PVal _l2765 = ({ PVal _l2766 = ({ PVal _l2767 = ({ PVal _l2768 = pn_str("pn_dict_get("); PVal _r2768 = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l2768, _r2768); }); PVal _r2767 = pn_str(", pn_str(\""); pn_add(_l2767, _r2767); }); PVal _r2766 = pf_c_str_escape(pn_get(pv_e, pn_str("name"))); pn_add(_l2766, _r2766); }); PVal _r2765 = pn_str("\"))"); pn_add(_l2765, _r2765); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2769 = pv_k; PVal _r2769 = pn_str("Method"); pn_bool(pn_eq(_l2769, _r2769)); }))) {
    PVal pv_obj = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("obj")));
    PVal pv_name = pn_get(pv_e, pn_str("name"));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    if (pn_truthy(({ PVal _l2770 = pv_name; PVal _r2770 = pn_str("push"); pn_bool(pn_eq(_l2770, _r2770)); }))) {
      { PVal _rv = ({ PVal _l2771 = ({ PVal _l2772 = ({ PVal _l2773 = ({ PVal _l2774 = pn_str("pn_list_push("); PVal _r2774 = pv_obj; pn_add(_l2774, _r2774); }); PVal _r2773 = pn_str(", "); pn_add(_l2773, _r2773); }); PVal _r2772 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2772, _r2772); }); PVal _r2771 = pn_str(")"); pn_add(_l2771, _r2771); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2775 = pv_name; PVal _r2775 = pn_str("pop"); pn_bool(pn_eq(_l2775, _r2775)); }))) {
      { PVal _rv = ({ PVal _l2776 = ({ PVal _l2777 = pn_str("pn_list_pop("); PVal _r2777 = pv_obj; pn_add(_l2777, _r2777); }); PVal _r2776 = pn_str(")"); pn_add(_l2776, _r2776); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2778 = pv_name; PVal _r2778 = pn_str("len"); pn_bool(pn_eq(_l2778, _r2778)); }))) {
      { PVal _rv = ({ PVal _l2779 = ({ PVal _l2780 = pn_str("pn_len("); PVal _r2780 = pv_obj; pn_add(_l2780, _r2780); }); PVal _r2779 = pn_str(")"); pn_add(_l2779, _r2779); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2781 = pv_name; PVal _r2781 = pn_str("has"); pn_bool(pn_eq(_l2781, _r2781)); }))) {
      { PVal _rv = ({ PVal _l2782 = ({ PVal _l2783 = ({ PVal _l2784 = ({ PVal _l2785 = pn_str("pn_dict_has("); PVal _r2785 = pv_obj; pn_add(_l2785, _r2785); }); PVal _r2784 = pn_str(", "); pn_add(_l2784, _r2784); }); PVal _r2783 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2783, _r2783); }); PVal _r2782 = pn_str(")"); pn_add(_l2782, _r2782); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2786 = pv_name; PVal _r2786 = pn_str("split"); pn_bool(pn_eq(_l2786, _r2786)); }))) {
      if (pn_truthy(({ PVal _l2787 = pn_len(pv_args); PVal _r2787 = pn_int(0LL); pn_bool(pn_eq(_l2787, _r2787)); }))) {
        { PVal _rv = ({ PVal _l2788 = ({ PVal _l2789 = pn_str("pn_split("); PVal _r2789 = pv_obj; pn_add(_l2789, _r2789); }); PVal _r2788 = pn_str(", pn_str(\" \"))"); pn_add(_l2788, _r2788); }); return _rv; }
      }
      { PVal _rv = ({ PVal _l2790 = ({ PVal _l2791 = ({ PVal _l2792 = ({ PVal _l2793 = pn_str("pn_split("); PVal _r2793 = pv_obj; pn_add(_l2793, _r2793); }); PVal _r2792 = pn_str(", "); pn_add(_l2792, _r2792); }); PVal _r2791 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2791, _r2791); }); PVal _r2790 = pn_str(")"); pn_add(_l2790, _r2790); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2794 = pv_name; PVal _r2794 = pn_str("join"); pn_bool(pn_eq(_l2794, _r2794)); }))) {
      if (pn_truthy(({ PVal _l2795 = pn_len(pv_args); PVal _r2795 = pn_int(0LL); pn_bool(pn_eq(_l2795, _r2795)); }))) {
        { PVal _rv = ({ PVal _l2796 = ({ PVal _l2797 = pn_str("pn_join("); PVal _r2797 = pv_obj; pn_add(_l2797, _r2797); }); PVal _r2796 = pn_str(", pn_str(\" \"))"); pn_add(_l2796, _r2796); }); return _rv; }
      }
      { PVal _rv = ({ PVal _l2798 = ({ PVal _l2799 = ({ PVal _l2800 = ({ PVal _l2801 = pn_str("pn_join("); PVal _r2801 = pv_obj; pn_add(_l2801, _r2801); }); PVal _r2800 = pn_str(", "); pn_add(_l2800, _r2800); }); PVal _r2799 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2799, _r2799); }); PVal _r2798 = pn_str(")"); pn_add(_l2798, _r2798); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2802 = pv_name; PVal _r2802 = pn_str("trim"); pn_bool(pn_eq(_l2802, _r2802)); }))) {
      { PVal _rv = ({ PVal _l2803 = ({ PVal _l2804 = pn_str("pn_trim("); PVal _r2804 = pv_obj; pn_add(_l2804, _r2804); }); PVal _r2803 = pn_str(")"); pn_add(_l2803, _r2803); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2805 = pv_name; PVal _r2805 = pn_str("lower"); pn_bool(pn_eq(_l2805, _r2805)); }))) {
      { PVal _rv = ({ PVal _l2806 = ({ PVal _l2807 = pn_str("pn_lower("); PVal _r2807 = pv_obj; pn_add(_l2807, _r2807); }); PVal _r2806 = pn_str(")"); pn_add(_l2806, _r2806); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2808 = pv_name; PVal _r2808 = pn_str("upper"); pn_bool(pn_eq(_l2808, _r2808)); }))) {
      { PVal _rv = ({ PVal _l2809 = ({ PVal _l2810 = pn_str("pn_upper("); PVal _r2810 = pv_obj; pn_add(_l2810, _r2810); }); PVal _r2809 = pn_str(")"); pn_add(_l2809, _r2809); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2811 = pv_name; PVal _r2811 = pn_str("replace"); pn_bool(pn_eq(_l2811, _r2811)); }))) {
      { PVal _rv = ({ PVal _l2812 = ({ PVal _l2813 = ({ PVal _l2814 = ({ PVal _l2815 = ({ PVal _l2816 = ({ PVal _l2817 = pn_str("pn_replace("); PVal _r2817 = pv_obj; pn_add(_l2817, _r2817); }); PVal _r2816 = pn_str(", "); pn_add(_l2816, _r2816); }); PVal _r2815 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2815, _r2815); }); PVal _r2814 = pn_str(", "); pn_add(_l2814, _r2814); }); PVal _r2813 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(1LL))); pn_add(_l2813, _r2813); }); PVal _r2812 = pn_str(")"); pn_add(_l2812, _r2812); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2818 = pv_name; PVal _r2818 = pn_str("index_of"); pn_bool(pn_eq(_l2818, _r2818)); }))) {
      { PVal _rv = ({ PVal _l2819 = ({ PVal _l2820 = ({ PVal _l2821 = ({ PVal _l2822 = pn_str("pn_index_of("); PVal _r2822 = pv_obj; pn_add(_l2822, _r2822); }); PVal _r2821 = pn_str(", "); pn_add(_l2821, _r2821); }); PVal _r2820 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2820, _r2820); }); PVal _r2819 = pn_str(")"); pn_add(_l2819, _r2819); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2823 = pv_name; PVal _r2823 = pn_str("starts_with"); pn_bool(pn_eq(_l2823, _r2823)); }))) {
      { PVal _rv = ({ PVal _l2824 = ({ PVal _l2825 = ({ PVal _l2826 = ({ PVal _l2827 = pn_str("pn_starts_with("); PVal _r2827 = pv_obj; pn_add(_l2827, _r2827); }); PVal _r2826 = pn_str(", "); pn_add(_l2826, _r2826); }); PVal _r2825 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2825, _r2825); }); PVal _r2824 = pn_str(")"); pn_add(_l2824, _r2824); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2828 = pv_name; PVal _r2828 = pn_str("ends_with"); pn_bool(pn_eq(_l2828, _r2828)); }))) {
      { PVal _rv = ({ PVal _l2829 = ({ PVal _l2830 = ({ PVal _l2831 = ({ PVal _l2832 = pn_str("pn_ends_with("); PVal _r2832 = pv_obj; pn_add(_l2832, _r2832); }); PVal _r2831 = pn_str(", "); pn_add(_l2831, _r2831); }); PVal _r2830 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2830, _r2830); }); PVal _r2829 = pn_str(")"); pn_add(_l2829, _r2829); }); return _rv; }
    }
    { PVal _rv = pn_str("pn_null()"); return _rv; }
  }
  if (pn_truthy(({ PVal _l2833 = pv_k; PVal _r2833 = pn_str("Call"); pn_bool(pn_eq(_l2833, _r2833)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    PVal pv_ac = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2834 = pv_i; PVal _r2834 = pn_len(pv_args); pn_bool(pn_cmp(_l2834, _r2834) < 0); }))) {
      (void)(pn_list_push(pv_ac, pf_emit_full_expr(pv_state, pn_get(pv_args, pv_i))));
      pv_i = ({ PVal _l2835 = pv_i; PVal _r2835 = pn_int(1LL); pn_add(_l2835, _r2835); });
    }
    if (pn_truthy(({ PVal _l2836 = pn_get(pv_callee, pn_str("k")); PVal _r2836 = pn_str("Ident"); pn_bool(pn_eq(_l2836, _r2836)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(({ PVal _l2837 = pv_name; PVal _r2837 = pn_str("print"); pn_bool(pn_eq(_l2837, _r2837)); }))) {
        if (pn_truthy(({ PVal _l2838 = pn_len(pv_ac); PVal _r2838 = pn_int(0LL); pn_bool(pn_eq(_l2838, _r2838)); }))) {
          { PVal _rv = pn_str("pn_print(NULL, 0)"); return _rv; }
        }
        { PVal _rv = ({ PVal _l2839 = ({ PVal _l2840 = ({ PVal _l2841 = ({ PVal _l2842 = pn_str("pn_print((PVal[]){"); PVal _r2842 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2842, _r2842); }); PVal _r2841 = pn_str("}, "); pn_add(_l2841, _r2841); }); PVal _r2840 = pn_to_str(pn_len(pv_ac)); pn_add(_l2840, _r2840); }); PVal _r2839 = pn_str(")"); pn_add(_l2839, _r2839); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2843 = pv_name; PVal _r2843 = pn_str("len"); pn_bool(pn_eq(_l2843, _r2843)); }))) {
        { PVal _rv = ({ PVal _l2844 = ({ PVal _l2845 = pn_str("pn_len("); PVal _r2845 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2845, _r2845); }); PVal _r2844 = pn_str(")"); pn_add(_l2844, _r2844); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2846 = pv_name; PVal _r2846 = pn_str("str"); pn_bool(pn_eq(_l2846, _r2846)); }))) {
        { PVal _rv = ({ PVal _l2847 = ({ PVal _l2848 = pn_str("pn_to_str("); PVal _r2848 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2848, _r2848); }); PVal _r2847 = pn_str(")"); pn_add(_l2847, _r2847); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2849 = pv_name; PVal _r2849 = pn_str("int"); pn_bool(pn_eq(_l2849, _r2849)); }))) {
        { PVal _rv = ({ PVal _l2850 = ({ PVal _l2851 = pn_str("pn_to_int("); PVal _r2851 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2851, _r2851); }); PVal _r2850 = pn_str(")"); pn_add(_l2850, _r2850); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2852 = pv_name; PVal _r2852 = pn_str("float"); pn_bool(pn_eq(_l2852, _r2852)); }))) {
        { PVal _rv = ({ PVal _l2853 = ({ PVal _l2854 = pn_str("pn_to_float("); PVal _r2854 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2854, _r2854); }); PVal _r2853 = pn_str(")"); pn_add(_l2853, _r2853); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2855 = pv_name; PVal _r2855 = pn_str("bool"); pn_bool(pn_eq(_l2855, _r2855)); }))) {
        { PVal _rv = ({ PVal _l2856 = ({ PVal _l2857 = pn_str("pn_bool(pn_truthy("); PVal _r2857 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2857, _r2857); }); PVal _r2856 = pn_str("))"); pn_add(_l2856, _r2856); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2858 = pv_name; PVal _r2858 = pn_str("abs"); pn_bool(pn_eq(_l2858, _r2858)); }))) {
        { PVal _rv = ({ PVal _l2859 = ({ PVal _l2860 = pn_str("pn_abs("); PVal _r2860 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2860, _r2860); }); PVal _r2859 = pn_str(")"); pn_add(_l2859, _r2859); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2861 = pv_name; PVal _r2861 = pn_str("min"); pn_bool(pn_eq(_l2861, _r2861)); }))) {
        { PVal _rv = ({ PVal _l2862 = ({ PVal _l2863 = ({ PVal _l2864 = ({ PVal _l2865 = pn_str("pn_min((PVal[]){"); PVal _r2865 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2865, _r2865); }); PVal _r2864 = pn_str("}, "); pn_add(_l2864, _r2864); }); PVal _r2863 = pn_to_str(pn_len(pv_ac)); pn_add(_l2863, _r2863); }); PVal _r2862 = pn_str(")"); pn_add(_l2862, _r2862); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2866 = pv_name; PVal _r2866 = pn_str("max"); pn_bool(pn_eq(_l2866, _r2866)); }))) {
        { PVal _rv = ({ PVal _l2867 = ({ PVal _l2868 = ({ PVal _l2869 = ({ PVal _l2870 = pn_str("pn_max((PVal[]){"); PVal _r2870 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2870, _r2870); }); PVal _r2869 = pn_str("}, "); pn_add(_l2869, _r2869); }); PVal _r2868 = pn_to_str(pn_len(pv_ac)); pn_add(_l2868, _r2868); }); PVal _r2867 = pn_str(")"); pn_add(_l2867, _r2867); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2871 = pv_name; PVal _r2871 = pn_str("sum"); pn_bool(pn_eq(_l2871, _r2871)); }))) {
        { PVal _rv = ({ PVal _l2872 = ({ PVal _l2873 = pn_str("pn_sum("); PVal _r2873 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2873, _r2873); }); PVal _r2872 = pn_str(")"); pn_add(_l2872, _r2872); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2874 = pv_name; PVal _r2874 = pn_str("type_of"); pn_bool(pn_eq(_l2874, _r2874)); }))) {
        { PVal _rv = ({ PVal _l2875 = ({ PVal _l2876 = pn_str("pn_type_of("); PVal _r2876 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2876, _r2876); }); PVal _r2875 = pn_str(")"); pn_add(_l2875, _r2875); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2877 = pv_name; PVal _r2877 = pn_str("ord"); pn_bool(pn_eq(_l2877, _r2877)); }))) {
        { PVal _rv = ({ PVal _l2878 = ({ PVal _l2879 = pn_str("pn_ord("); PVal _r2879 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2879, _r2879); }); PVal _r2878 = pn_str(")"); pn_add(_l2878, _r2878); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2880 = pv_name; PVal _r2880 = pn_str("chr"); pn_bool(pn_eq(_l2880, _r2880)); }))) {
        { PVal _rv = ({ PVal _l2881 = ({ PVal _l2882 = pn_str("pn_chr("); PVal _r2882 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2882, _r2882); }); PVal _r2881 = pn_str(")"); pn_add(_l2881, _r2881); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2883 = pv_name; PVal _r2883 = pn_str("utf8_bytes"); pn_bool(pn_eq(_l2883, _r2883)); }))) {
        { PVal _rv = ({ PVal _l2884 = ({ PVal _l2885 = pn_str("pn_utf8_bytes("); PVal _r2885 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2885, _r2885); }); PVal _r2884 = pn_str(")"); pn_add(_l2884, _r2884); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2886 = pv_name; PVal _r2886 = pn_str("utf8_string"); pn_bool(pn_eq(_l2886, _r2886)); }))) {
        { PVal _rv = ({ PVal _l2887 = ({ PVal _l2888 = pn_str("pn_utf8_string("); PVal _r2888 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2888, _r2888); }); PVal _r2887 = pn_str(")"); pn_add(_l2887, _r2887); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2889 = pv_name; PVal _r2889 = pn_str("substring"); pn_bool(pn_eq(_l2889, _r2889)); }))) {
        { PVal _rv = ({ PVal _l2890 = ({ PVal _l2891 = ({ PVal _l2892 = ({ PVal _l2893 = ({ PVal _l2894 = ({ PVal _l2895 = pn_str("pn_substring("); PVal _r2895 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2895, _r2895); }); PVal _r2894 = pn_str(", "); pn_add(_l2894, _r2894); }); PVal _r2893 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2893, _r2893); }); PVal _r2892 = pn_str(", "); pn_add(_l2892, _r2892); }); PVal _r2891 = pn_get(pv_ac, pn_int(2LL)); pn_add(_l2891, _r2891); }); PVal _r2890 = pn_str(")"); pn_add(_l2890, _r2890); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2896 = pv_name; PVal _r2896 = pn_str("starts_with"); pn_bool(pn_eq(_l2896, _r2896)); }))) {
        { PVal _rv = ({ PVal _l2897 = ({ PVal _l2898 = ({ PVal _l2899 = ({ PVal _l2900 = pn_str("pn_starts_with("); PVal _r2900 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2900, _r2900); }); PVal _r2899 = pn_str(", "); pn_add(_l2899, _r2899); }); PVal _r2898 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2898, _r2898); }); PVal _r2897 = pn_str(")"); pn_add(_l2897, _r2897); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2901 = pv_name; PVal _r2901 = pn_str("ends_with"); pn_bool(pn_eq(_l2901, _r2901)); }))) {
        { PVal _rv = ({ PVal _l2902 = ({ PVal _l2903 = ({ PVal _l2904 = ({ PVal _l2905 = pn_str("pn_ends_with("); PVal _r2905 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2905, _r2905); }); PVal _r2904 = pn_str(", "); pn_add(_l2904, _r2904); }); PVal _r2903 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2903, _r2903); }); PVal _r2902 = pn_str(")"); pn_add(_l2902, _r2902); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2906 = pv_name; PVal _r2906 = pn_str("index_of"); pn_bool(pn_eq(_l2906, _r2906)); }))) {
        { PVal _rv = ({ PVal _l2907 = ({ PVal _l2908 = ({ PVal _l2909 = ({ PVal _l2910 = pn_str("pn_index_of("); PVal _r2910 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2910, _r2910); }); PVal _r2909 = pn_str(", "); pn_add(_l2909, _r2909); }); PVal _r2908 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2908, _r2908); }); PVal _r2907 = pn_str(")"); pn_add(_l2907, _r2907); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2911 = pv_name; PVal _r2911 = pn_str("trim"); pn_bool(pn_eq(_l2911, _r2911)); }))) {
        { PVal _rv = ({ PVal _l2912 = ({ PVal _l2913 = pn_str("pn_trim("); PVal _r2913 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2913, _r2913); }); PVal _r2912 = pn_str(")"); pn_add(_l2912, _r2912); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2914 = pv_name; PVal _r2914 = pn_str("lower"); pn_bool(pn_eq(_l2914, _r2914)); }))) {
        { PVal _rv = ({ PVal _l2915 = ({ PVal _l2916 = pn_str("pn_lower("); PVal _r2916 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2916, _r2916); }); PVal _r2915 = pn_str(")"); pn_add(_l2915, _r2915); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2917 = pv_name; PVal _r2917 = pn_str("upper"); pn_bool(pn_eq(_l2917, _r2917)); }))) {
        { PVal _rv = ({ PVal _l2918 = ({ PVal _l2919 = pn_str("pn_upper("); PVal _r2919 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2919, _r2919); }); PVal _r2918 = pn_str(")"); pn_add(_l2918, _r2918); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2920 = pv_name; PVal _r2920 = pn_str("replace"); pn_bool(pn_eq(_l2920, _r2920)); }))) {
        { PVal _rv = ({ PVal _l2921 = ({ PVal _l2922 = ({ PVal _l2923 = ({ PVal _l2924 = ({ PVal _l2925 = ({ PVal _l2926 = pn_str("pn_replace("); PVal _r2926 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2926, _r2926); }); PVal _r2925 = pn_str(", "); pn_add(_l2925, _r2925); }); PVal _r2924 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2924, _r2924); }); PVal _r2923 = pn_str(", "); pn_add(_l2923, _r2923); }); PVal _r2922 = pn_get(pv_ac, pn_int(2LL)); pn_add(_l2922, _r2922); }); PVal _r2921 = pn_str(")"); pn_add(_l2921, _r2921); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2927 = pv_name; PVal _r2927 = pn_str("split"); pn_bool(pn_eq(_l2927, _r2927)); }))) {
        { PVal _rv = ({ PVal _l2928 = ({ PVal _l2929 = ({ PVal _l2930 = ({ PVal _l2931 = pn_str("pn_split("); PVal _r2931 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2931, _r2931); }); PVal _r2930 = pn_str(", "); pn_add(_l2930, _r2930); }); PVal _r2929 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2929, _r2929); }); PVal _r2928 = pn_str(")"); pn_add(_l2928, _r2928); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2932 = pv_name; PVal _r2932 = pn_str("join"); pn_bool(pn_eq(_l2932, _r2932)); }))) {
        { PVal _rv = ({ PVal _l2933 = ({ PVal _l2934 = ({ PVal _l2935 = ({ PVal _l2936 = pn_str("pn_join("); PVal _r2936 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2936, _r2936); }); PVal _r2935 = pn_str(", "); pn_add(_l2935, _r2935); }); PVal _r2934 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2934, _r2934); }); PVal _r2933 = pn_str(")"); pn_add(_l2933, _r2933); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2937 = pv_name; PVal _r2937 = pn_str("range"); pn_bool(pn_eq(_l2937, _r2937)); }))) {
        { PVal _rv = ({ PVal _l2938 = ({ PVal _l2939 = ({ PVal _l2940 = ({ PVal _l2941 = pn_str("pn_range((PVal[]){"); PVal _r2941 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2941, _r2941); }); PVal _r2940 = pn_str("}, "); pn_add(_l2940, _r2940); }); PVal _r2939 = pn_to_str(pn_len(pv_ac)); pn_add(_l2939, _r2939); }); PVal _r2938 = pn_str(")"); pn_add(_l2938, _r2938); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2942 = pv_name; PVal _r2942 = pn_str("read_file"); pn_bool(pn_eq(_l2942, _r2942)); }))) {
        { PVal _rv = ({ PVal _l2943 = ({ PVal _l2944 = pn_str("pn_read_file("); PVal _r2944 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2944, _r2944); }); PVal _r2943 = pn_str(")"); pn_add(_l2943, _r2943); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2945 = pv_name; PVal _r2945 = pn_str("write_file"); pn_bool(pn_eq(_l2945, _r2945)); }))) {
        { PVal _rv = ({ PVal _l2946 = ({ PVal _l2947 = ({ PVal _l2948 = ({ PVal _l2949 = pn_str("pn_write_file("); PVal _r2949 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2949, _r2949); }); PVal _r2948 = pn_str(", "); pn_add(_l2948, _r2948); }); PVal _r2947 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2947, _r2947); }); PVal _r2946 = pn_str(")"); pn_add(_l2946, _r2946); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2950 = pv_name; PVal _r2950 = pn_str("append_file"); pn_bool(pn_eq(_l2950, _r2950)); }))) {
        { PVal _rv = ({ PVal _l2951 = ({ PVal _l2952 = ({ PVal _l2953 = ({ PVal _l2954 = pn_str("pn_append_file("); PVal _r2954 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2954, _r2954); }); PVal _r2953 = pn_str(", "); pn_add(_l2953, _r2953); }); PVal _r2952 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2952, _r2952); }); PVal _r2951 = pn_str(")"); pn_add(_l2951, _r2951); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2955 = pv_name; PVal _r2955 = pn_str("read_bytes"); pn_bool(pn_eq(_l2955, _r2955)); }))) {
        { PVal _rv = ({ PVal _l2956 = ({ PVal _l2957 = pn_str("pn_read_bytes("); PVal _r2957 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2957, _r2957); }); PVal _r2956 = pn_str(")"); pn_add(_l2956, _r2956); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2958 = pv_name; PVal _r2958 = pn_str("write_bytes"); pn_bool(pn_eq(_l2958, _r2958)); }))) {
        { PVal _rv = ({ PVal _l2959 = ({ PVal _l2960 = ({ PVal _l2961 = ({ PVal _l2962 = pn_str("pn_write_bytes("); PVal _r2962 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2962, _r2962); }); PVal _r2961 = pn_str(", "); pn_add(_l2961, _r2961); }); PVal _r2960 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2960, _r2960); }); PVal _r2959 = pn_str(")"); pn_add(_l2959, _r2959); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2963 = pv_name; PVal _r2963 = pn_str("list_dir"); pn_bool(pn_eq(_l2963, _r2963)); }))) {
        { PVal _rv = ({ PVal _l2964 = ({ PVal _l2965 = pn_str("pn_list_dir("); PVal _r2965 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2965, _r2965); }); PVal _r2964 = pn_str(")"); pn_add(_l2964, _r2964); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2966 = pv_name; PVal _r2966 = pn_str("make_dir"); pn_bool(pn_eq(_l2966, _r2966)); }))) {
        { PVal _rv = ({ PVal _l2967 = ({ PVal _l2968 = pn_str("pn_make_dir("); PVal _r2968 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2968, _r2968); }); PVal _r2967 = pn_str(")"); pn_add(_l2967, _r2967); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2969 = pv_name; PVal _r2969 = pn_str("getenv"); pn_bool(pn_eq(_l2969, _r2969)); }))) {
        { PVal _rv = ({ PVal _l2970 = ({ PVal _l2971 = pn_str("pn_getenv("); PVal _r2971 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2971, _r2971); }); PVal _r2970 = pn_str(")"); pn_add(_l2970, _r2970); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2972 = pv_name; PVal _r2972 = pn_str("getenv_or"); pn_bool(pn_eq(_l2972, _r2972)); }))) {
        { PVal _rv = ({ PVal _l2973 = ({ PVal _l2974 = ({ PVal _l2975 = ({ PVal _l2976 = pn_str("pn_getenv_or("); PVal _r2976 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2976, _r2976); }); PVal _r2975 = pn_str(", "); pn_add(_l2975, _r2975); }); PVal _r2974 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2974, _r2974); }); PVal _r2973 = pn_str(")"); pn_add(_l2973, _r2973); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2977 = pv_name; PVal _r2977 = pn_str("bit_and"); pn_bool(pn_eq(_l2977, _r2977)); }))) {
        { PVal _rv = ({ PVal _l2978 = ({ PVal _l2979 = ({ PVal _l2980 = ({ PVal _l2981 = pn_str("pn_bit_and("); PVal _r2981 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2981, _r2981); }); PVal _r2980 = pn_str(", "); pn_add(_l2980, _r2980); }); PVal _r2979 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2979, _r2979); }); PVal _r2978 = pn_str(")"); pn_add(_l2978, _r2978); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2982 = pv_name; PVal _r2982 = pn_str("bit_or"); pn_bool(pn_eq(_l2982, _r2982)); }))) {
        { PVal _rv = ({ PVal _l2983 = ({ PVal _l2984 = ({ PVal _l2985 = ({ PVal _l2986 = pn_str("pn_bit_or("); PVal _r2986 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2986, _r2986); }); PVal _r2985 = pn_str(", "); pn_add(_l2985, _r2985); }); PVal _r2984 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2984, _r2984); }); PVal _r2983 = pn_str(")"); pn_add(_l2983, _r2983); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2987 = pv_name; PVal _r2987 = pn_str("bit_xor"); pn_bool(pn_eq(_l2987, _r2987)); }))) {
        { PVal _rv = ({ PVal _l2988 = ({ PVal _l2989 = ({ PVal _l2990 = ({ PVal _l2991 = pn_str("pn_bit_xor("); PVal _r2991 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2991, _r2991); }); PVal _r2990 = pn_str(", "); pn_add(_l2990, _r2990); }); PVal _r2989 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2989, _r2989); }); PVal _r2988 = pn_str(")"); pn_add(_l2988, _r2988); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2992 = pv_name; PVal _r2992 = pn_str("bit_not"); pn_bool(pn_eq(_l2992, _r2992)); }))) {
        { PVal _rv = ({ PVal _l2993 = ({ PVal _l2994 = pn_str("pn_bit_not("); PVal _r2994 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2994, _r2994); }); PVal _r2993 = pn_str(")"); pn_add(_l2993, _r2993); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2995 = pv_name; PVal _r2995 = pn_str("bit_shl"); pn_bool(pn_eq(_l2995, _r2995)); }))) {
        { PVal _rv = ({ PVal _l2996 = ({ PVal _l2997 = ({ PVal _l2998 = ({ PVal _l2999 = pn_str("pn_bit_shl("); PVal _r2999 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2999, _r2999); }); PVal _r2998 = pn_str(", "); pn_add(_l2998, _r2998); }); PVal _r2997 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2997, _r2997); }); PVal _r2996 = pn_str(")"); pn_add(_l2996, _r2996); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3000 = pv_name; PVal _r3000 = pn_str("bit_shr"); pn_bool(pn_eq(_l3000, _r3000)); }))) {
        { PVal _rv = ({ PVal _l3001 = ({ PVal _l3002 = ({ PVal _l3003 = ({ PVal _l3004 = pn_str("pn_bit_shr("); PVal _r3004 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3004, _r3004); }); PVal _r3003 = pn_str(", "); pn_add(_l3003, _r3003); }); PVal _r3002 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l3002, _r3002); }); PVal _r3001 = pn_str(")"); pn_add(_l3001, _r3001); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3005 = pv_name; PVal _r3005 = pn_str("sqrt"); pn_bool(pn_eq(_l3005, _r3005)); }))) {
        { PVal _rv = ({ PVal _l3006 = ({ PVal _l3007 = pn_str("pn_sqrt("); PVal _r3007 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3007, _r3007); }); PVal _r3006 = pn_str(")"); pn_add(_l3006, _r3006); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3008 = pv_name; PVal _r3008 = pn_str("sin"); pn_bool(pn_eq(_l3008, _r3008)); }))) {
        { PVal _rv = ({ PVal _l3009 = ({ PVal _l3010 = pn_str("pn_sin("); PVal _r3010 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3010, _r3010); }); PVal _r3009 = pn_str(")"); pn_add(_l3009, _r3009); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3011 = pv_name; PVal _r3011 = pn_str("cos"); pn_bool(pn_eq(_l3011, _r3011)); }))) {
        { PVal _rv = ({ PVal _l3012 = ({ PVal _l3013 = pn_str("pn_cos("); PVal _r3013 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3013, _r3013); }); PVal _r3012 = pn_str(")"); pn_add(_l3012, _r3012); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3014 = pv_name; PVal _r3014 = pn_str("floor"); pn_bool(pn_eq(_l3014, _r3014)); }))) {
        { PVal _rv = ({ PVal _l3015 = ({ PVal _l3016 = pn_str("pn_floor("); PVal _r3016 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3016, _r3016); }); PVal _r3015 = pn_str(")"); pn_add(_l3015, _r3015); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3017 = pv_name; PVal _r3017 = pn_str("ceil"); pn_bool(pn_eq(_l3017, _r3017)); }))) {
        { PVal _rv = ({ PVal _l3018 = ({ PVal _l3019 = pn_str("pn_ceil("); PVal _r3019 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3019, _r3019); }); PVal _r3018 = pn_str(")"); pn_add(_l3018, _r3018); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3020 = pv_name; PVal _r3020 = pn_str("exp"); pn_bool(pn_eq(_l3020, _r3020)); }))) {
        { PVal _rv = ({ PVal _l3021 = ({ PVal _l3022 = pn_str("pn_exp("); PVal _r3022 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3022, _r3022); }); PVal _r3021 = pn_str(")"); pn_add(_l3021, _r3021); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3023 = pv_name; PVal _r3023 = pn_str("log"); pn_bool(pn_eq(_l3023, _r3023)); }))) {
        { PVal _rv = ({ PVal _l3024 = ({ PVal _l3025 = pn_str("pn_log("); PVal _r3025 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3025, _r3025); }); PVal _r3024 = pn_str(")"); pn_add(_l3024, _r3024); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3026 = pv_name; PVal _r3026 = pn_str("tan"); pn_bool(pn_eq(_l3026, _r3026)); }))) {
        { PVal _rv = ({ PVal _l3027 = ({ PVal _l3028 = pn_str("pn_tan("); PVal _r3028 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3028, _r3028); }); PVal _r3027 = pn_str(")"); pn_add(_l3027, _r3027); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3029 = pv_name; PVal _r3029 = pn_str("asin"); pn_bool(pn_eq(_l3029, _r3029)); }))) {
        { PVal _rv = ({ PVal _l3030 = ({ PVal _l3031 = pn_str("pn_asin("); PVal _r3031 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3031, _r3031); }); PVal _r3030 = pn_str(")"); pn_add(_l3030, _r3030); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3032 = pv_name; PVal _r3032 = pn_str("acos"); pn_bool(pn_eq(_l3032, _r3032)); }))) {
        { PVal _rv = ({ PVal _l3033 = ({ PVal _l3034 = pn_str("pn_acos("); PVal _r3034 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3034, _r3034); }); PVal _r3033 = pn_str(")"); pn_add(_l3033, _r3033); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3035 = pv_name; PVal _r3035 = pn_str("atan"); pn_bool(pn_eq(_l3035, _r3035)); }))) {
        { PVal _rv = ({ PVal _l3036 = ({ PVal _l3037 = pn_str("pn_atan("); PVal _r3037 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3037, _r3037); }); PVal _r3036 = pn_str(")"); pn_add(_l3036, _r3036); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3038 = pv_name; PVal _r3038 = pn_str("atan2"); pn_bool(pn_eq(_l3038, _r3038)); }))) {
        { PVal _rv = ({ PVal _l3039 = ({ PVal _l3040 = ({ PVal _l3041 = ({ PVal _l3042 = pn_str("pn_atan2("); PVal _r3042 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3042, _r3042); }); PVal _r3041 = pn_str(", "); pn_add(_l3041, _r3041); }); PVal _r3040 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l3040, _r3040); }); PVal _r3039 = pn_str(")"); pn_add(_l3039, _r3039); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3043 = pv_name; PVal _r3043 = pn_str("pow"); pn_bool(pn_eq(_l3043, _r3043)); }))) {
        { PVal _rv = ({ PVal _l3044 = ({ PVal _l3045 = ({ PVal _l3046 = ({ PVal _l3047 = pn_str("pn_pow("); PVal _r3047 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3047, _r3047); }); PVal _r3046 = pn_str(", "); pn_add(_l3046, _r3046); }); PVal _r3045 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l3045, _r3045); }); PVal _r3044 = pn_str(")"); pn_add(_l3044, _r3044); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3048 = pv_name; PVal _r3048 = pn_str("round"); pn_bool(pn_eq(_l3048, _r3048)); }))) {
        { PVal _rv = ({ PVal _l3049 = ({ PVal _l3050 = pn_str("pn_round("); PVal _r3050 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3050, _r3050); }); PVal _r3049 = pn_str(")"); pn_add(_l3049, _r3049); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3051 = pv_name; PVal _r3051 = pn_str("tcp_listen"); pn_bool(pn_eq(_l3051, _r3051)); }))) {
        { PVal _rv = ({ PVal _l3052 = ({ PVal _l3053 = ({ PVal _l3054 = ({ PVal _l3055 = pn_str("pn_tcp_listen("); PVal _r3055 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3055, _r3055); }); PVal _r3054 = pn_str(", "); pn_add(_l3054, _r3054); }); PVal _r3053 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l3053, _r3053); }); PVal _r3052 = pn_str(")"); pn_add(_l3052, _r3052); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3056 = pv_name; PVal _r3056 = pn_str("tcp_accept"); pn_bool(pn_eq(_l3056, _r3056)); }))) {
        { PVal _rv = ({ PVal _l3057 = ({ PVal _l3058 = pn_str("pn_tcp_accept("); PVal _r3058 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3058, _r3058); }); PVal _r3057 = pn_str(")"); pn_add(_l3057, _r3057); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3059 = pv_name; PVal _r3059 = pn_str("tcp_connect"); pn_bool(pn_eq(_l3059, _r3059)); }))) {
        { PVal _rv = ({ PVal _l3060 = ({ PVal _l3061 = ({ PVal _l3062 = ({ PVal _l3063 = pn_str("pn_tcp_connect("); PVal _r3063 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3063, _r3063); }); PVal _r3062 = pn_str(", "); pn_add(_l3062, _r3062); }); PVal _r3061 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l3061, _r3061); }); PVal _r3060 = pn_str(")"); pn_add(_l3060, _r3060); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3064 = pv_name; PVal _r3064 = pn_str("tcp_write"); pn_bool(pn_eq(_l3064, _r3064)); }))) {
        { PVal _rv = ({ PVal _l3065 = ({ PVal _l3066 = ({ PVal _l3067 = ({ PVal _l3068 = pn_str("pn_tcp_write("); PVal _r3068 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3068, _r3068); }); PVal _r3067 = pn_str(", "); pn_add(_l3067, _r3067); }); PVal _r3066 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l3066, _r3066); }); PVal _r3065 = pn_str(")"); pn_add(_l3065, _r3065); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3069 = pv_name; PVal _r3069 = pn_str("tcp_read"); pn_bool(pn_eq(_l3069, _r3069)); }))) {
        { PVal _rv = ({ PVal _l3070 = ({ PVal _l3071 = ({ PVal _l3072 = ({ PVal _l3073 = pn_str("pn_tcp_read("); PVal _r3073 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3073, _r3073); }); PVal _r3072 = pn_str(", "); pn_add(_l3072, _r3072); }); PVal _r3071 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l3071, _r3071); }); PVal _r3070 = pn_str(")"); pn_add(_l3070, _r3070); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3074 = pv_name; PVal _r3074 = pn_str("tcp_close"); pn_bool(pn_eq(_l3074, _r3074)); }))) {
        { PVal _rv = ({ PVal _l3075 = ({ PVal _l3076 = pn_str("pn_tcp_close("); PVal _r3076 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3076, _r3076); }); PVal _r3075 = pn_str(")"); pn_add(_l3075, _r3075); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3077 = pv_name; PVal _r3077 = pn_str("tcp_set_timeout"); pn_bool(pn_eq(_l3077, _r3077)); }))) {
        { PVal _rv = ({ PVal _l3078 = ({ PVal _l3079 = ({ PVal _l3080 = ({ PVal _l3081 = pn_str("pn_tcp_set_timeout("); PVal _r3081 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3081, _r3081); }); PVal _r3080 = pn_str(", "); pn_add(_l3080, _r3080); }); PVal _r3079 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l3079, _r3079); }); PVal _r3078 = pn_str(")"); pn_add(_l3078, _r3078); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3082 = pv_name; PVal _r3082 = pn_str("tcp_ready"); pn_bool(pn_eq(_l3082, _r3082)); }))) {
        { PVal _rv = ({ PVal _l3083 = ({ PVal _l3084 = ({ PVal _l3085 = ({ PVal _l3086 = pn_str("pn_tcp_ready("); PVal _r3086 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3086, _r3086); }); PVal _r3085 = pn_str(", "); pn_add(_l3085, _r3085); }); PVal _r3084 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l3084, _r3084); }); PVal _r3083 = pn_str(")"); pn_add(_l3083, _r3083); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3087 = pv_name; PVal _r3087 = pn_str("tcp_bound_port"); pn_bool(pn_eq(_l3087, _r3087)); }))) {
        { PVal _rv = ({ PVal _l3088 = ({ PVal _l3089 = pn_str("pn_tcp_bound_port("); PVal _r3089 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3089, _r3089); }); PVal _r3088 = pn_str(")"); pn_add(_l3088, _r3088); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3090 = pv_name; PVal _r3090 = pn_str("fs_rename"); pn_bool(pn_eq(_l3090, _r3090)); }))) {
        { PVal _rv = ({ PVal _l3091 = ({ PVal _l3092 = ({ PVal _l3093 = ({ PVal _l3094 = pn_str("pn_fs_rename("); PVal _r3094 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3094, _r3094); }); PVal _r3093 = pn_str(", "); pn_add(_l3093, _r3093); }); PVal _r3092 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l3092, _r3092); }); PVal _r3091 = pn_str(")"); pn_add(_l3091, _r3091); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3095 = pv_name; PVal _r3095 = pn_str("fs_is_dir"); pn_bool(pn_eq(_l3095, _r3095)); }))) {
        { PVal _rv = ({ PVal _l3096 = ({ PVal _l3097 = pn_str("pn_fs_is_dir("); PVal _r3097 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3097, _r3097); }); PVal _r3096 = pn_str(")"); pn_add(_l3096, _r3096); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3098 = pv_name; PVal _r3098 = pn_str("fs_copy"); pn_bool(pn_eq(_l3098, _r3098)); }))) {
        { PVal _rv = ({ PVal _l3099 = ({ PVal _l3100 = ({ PVal _l3101 = ({ PVal _l3102 = pn_str("pn_fs_copy("); PVal _r3102 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3102, _r3102); }); PVal _r3101 = pn_str(", "); pn_add(_l3101, _r3101); }); PVal _r3100 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l3100, _r3100); }); PVal _r3099 = pn_str(")"); pn_add(_l3099, _r3099); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3103 = pv_name; PVal _r3103 = pn_str("tcp_poll_many"); pn_bool(pn_eq(_l3103, _r3103)); }))) {
        { PVal _rv = ({ PVal _l3104 = ({ PVal _l3105 = ({ PVal _l3106 = ({ PVal _l3107 = pn_str("pn_tcp_poll_many("); PVal _r3107 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3107, _r3107); }); PVal _r3106 = pn_str(", "); pn_add(_l3106, _r3106); }); PVal _r3105 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l3105, _r3105); }); PVal _r3104 = pn_str(")"); pn_add(_l3104, _r3104); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3108 = pv_name; PVal _r3108 = pn_str("env_set"); pn_bool(pn_eq(_l3108, _r3108)); }))) {
        { PVal _rv = ({ PVal _l3109 = ({ PVal _l3110 = ({ PVal _l3111 = ({ PVal _l3112 = pn_str("pn_env_set("); PVal _r3112 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3112, _r3112); }); PVal _r3111 = pn_str(", "); pn_add(_l3111, _r3111); }); PVal _r3110 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l3110, _r3110); }); PVal _r3109 = pn_str(")"); pn_add(_l3109, _r3109); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3113 = pv_name; PVal _r3113 = pn_str("env_unset"); pn_bool(pn_eq(_l3113, _r3113)); }))) {
        { PVal _rv = ({ PVal _l3114 = ({ PVal _l3115 = pn_str("pn_env_unset("); PVal _r3115 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3115, _r3115); }); PVal _r3114 = pn_str(")"); pn_add(_l3114, _r3114); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3116 = pv_name; PVal _r3116 = pn_str("cwd"); pn_bool(pn_eq(_l3116, _r3116)); }))) {
        { PVal _rv = pn_str("pn_cwd()"); return _rv; }
      }
      if (pn_truthy(({ PVal _l3117 = pv_name; PVal _r3117 = pn_str("chdir"); pn_bool(pn_eq(_l3117, _r3117)); }))) {
        { PVal _rv = ({ PVal _l3118 = ({ PVal _l3119 = pn_str("pn_chdir("); PVal _r3119 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3119, _r3119); }); PVal _r3118 = pn_str(")"); pn_add(_l3118, _r3118); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3120 = pv_name; PVal _r3120 = pn_str("getpid"); pn_bool(pn_eq(_l3120, _r3120)); }))) {
        { PVal _rv = pn_str("pn_getpid()"); return _rv; }
      }
      if (pn_truthy(({ PVal _l3121 = pv_name; PVal _r3121 = pn_str("mono_ns"); pn_bool(pn_eq(_l3121, _r3121)); }))) {
        { PVal _rv = pn_str("pn_mono_ns()"); return _rv; }
      }
      if (pn_truthy(({ PVal _l3122 = pv_name; PVal _r3122 = pn_str("random_bytes"); pn_bool(pn_eq(_l3122, _r3122)); }))) {
        { PVal _rv = ({ PVal _l3123 = ({ PVal _l3124 = pn_str("pn_random_bytes("); PVal _r3124 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3124, _r3124); }); PVal _r3123 = pn_str(")"); pn_add(_l3123, _r3123); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3125 = pv_name; PVal _r3125 = pn_str("random_int"); pn_bool(pn_eq(_l3125, _r3125)); }))) {
        { PVal _rv = ({ PVal _l3126 = ({ PVal _l3127 = ({ PVal _l3128 = ({ PVal _l3129 = pn_str("pn_random_int("); PVal _r3129 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3129, _r3129); }); PVal _r3128 = pn_str(", "); pn_add(_l3128, _r3128); }); PVal _r3127 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l3127, _r3127); }); PVal _r3126 = pn_str(")"); pn_add(_l3126, _r3126); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3130 = pv_name; PVal _r3130 = pn_str("sleep_ms"); pn_bool(pn_eq(_l3130, _r3130)); }))) {
        { PVal _rv = ({ PVal _l3131 = ({ PVal _l3132 = pn_str("pn_sleep_ms("); PVal _r3132 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3132, _r3132); }); PVal _r3131 = pn_str(")"); pn_add(_l3131, _r3131); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3133 = pv_name; PVal _r3133 = pn_str("fs_remove"); pn_bool(pn_eq(_l3133, _r3133)); }))) {
        { PVal _rv = ({ PVal _l3134 = ({ PVal _l3135 = pn_str("pn_fs_remove("); PVal _r3135 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3135, _r3135); }); PVal _r3134 = pn_str(")"); pn_add(_l3134, _r3134); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3136 = pv_name; PVal _r3136 = pn_str("fs_size"); pn_bool(pn_eq(_l3136, _r3136)); }))) {
        { PVal _rv = ({ PVal _l3137 = ({ PVal _l3138 = pn_str("pn_fs_size("); PVal _r3138 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3138, _r3138); }); PVal _r3137 = pn_str(")"); pn_add(_l3137, _r3137); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3139 = pv_name; PVal _r3139 = pn_str("stdin_line"); pn_bool(pn_eq(_l3139, _r3139)); }))) {
        { PVal _rv = pn_str("pn_stdin_line()"); return _rv; }
      }
      if (pn_truthy(({ PVal _l3140 = pv_name; PVal _r3140 = pn_str("stdin_bytes"); pn_bool(pn_eq(_l3140, _r3140)); }))) {
        { PVal _rv = ({ PVal _l3141 = ({ PVal _l3142 = pn_str("pn_stdin_bytes("); PVal _r3142 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3142, _r3142); }); PVal _r3141 = pn_str(")"); pn_add(_l3141, _r3141); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3143 = pv_name; PVal _r3143 = pn_str("stdout_raw"); pn_bool(pn_eq(_l3143, _r3143)); }))) {
        { PVal _rv = ({ PVal _l3144 = ({ PVal _l3145 = pn_str("pn_stdout_raw("); PVal _r3145 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3145, _r3145); }); PVal _r3144 = pn_str(")"); pn_add(_l3144, _r3144); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3146 = pv_name; PVal _r3146 = pn_str("process_run"); pn_bool(pn_eq(_l3146, _r3146)); }))) {
        { PVal _rv = ({ PVal _l3147 = ({ PVal _l3148 = pn_str("pn_process_run("); PVal _r3148 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3148, _r3148); }); PVal _r3147 = pn_str(")"); pn_add(_l3147, _r3147); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3149 = pv_name; PVal _r3149 = pn_str("file_exists"); pn_bool(pn_eq(_l3149, _r3149)); }))) {
        { PVal _rv = ({ PVal _l3150 = ({ PVal _l3151 = pn_str("pn_file_exists("); PVal _r3151 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3151, _r3151); }); PVal _r3150 = pn_str(")"); pn_add(_l3150, _r3150); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3152 = pv_name; PVal _r3152 = pn_str("args"); pn_bool(pn_eq(_l3152, _r3152)); }))) {
        { PVal _rv = pn_str("pn_args()"); return _rv; }
      }
      if (pn_truthy(({ PVal _l3153 = pv_name; PVal _r3153 = pn_str("now"); pn_bool(pn_eq(_l3153, _r3153)); }))) {
        { PVal _rv = pn_str("pn_now()"); return _rv; }
      }
      if (pn_truthy(({ PVal _l3154 = pv_name; PVal _r3154 = pn_str("exit"); pn_bool(pn_eq(_l3154, _r3154)); }))) {
        if (pn_truthy(({ PVal _l3155 = pn_len(pv_ac); PVal _r3155 = pn_int(0LL); pn_bool(pn_eq(_l3155, _r3155)); }))) {
          { PVal _rv = pn_str("pn_exit(pn_int(0))"); return _rv; }
        }
        { PVal _rv = ({ PVal _l3156 = ({ PVal _l3157 = pn_str("pn_exit("); PVal _r3157 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l3157, _r3157); }); PVal _r3156 = pn_str(")"); pn_add(_l3156, _r3156); }); return _rv; }
      }
      if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("fn_names")), pv_name))) {
        { PVal _rv = ({ PVal _l3158 = ({ PVal _l3159 = ({ PVal _l3160 = pf_c_fn(pv_name); PVal _r3160 = pn_str("("); pn_add(_l3160, _r3160); }); PVal _r3159 = pn_join(pv_ac, pn_str(", ")); pn_add(_l3159, _r3159); }); PVal _r3158 = pn_str(")"); pn_add(_l3158, _r3158); }); return _rv; }
      }
    }
  }
  { PVal _rv = pn_str("pn_null()"); return _rv; }
  return pn_null();
}

static PVal pf_emit_full_stmt(PVal pv_state, PVal pv_s, PVal pv_indent, PVal pv_top_level) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l3161 = pv_k; PVal _r3161 = pn_str("Let"); pn_bool(pn_eq(_l3161, _r3161)); }))) {
    PVal pv_vexpr = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(pv_top_level)) {
      { PVal _rv = ({ PVal _l3162 = ({ PVal _l3163 = ({ PVal _l3164 = ({ PVal _l3165 = pv_indent; PVal _r3165 = pf_c_var(pn_get(pv_s, pn_str("name"))); pn_add(_l3165, _r3165); }); PVal _r3164 = pn_str(" = "); pn_add(_l3164, _r3164); }); PVal _r3163 = pv_vexpr; pn_add(_l3163, _r3163); }); PVal _r3162 = pn_str(";\n"); pn_add(_l3162, _r3162); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l3166 = ({ PVal _l3167 = ({ PVal _l3168 = ({ PVal _l3169 = ({ PVal _l3170 = pv_indent; PVal _r3170 = pn_str("PVal "); pn_add(_l3170, _r3170); }); PVal _r3169 = pf_c_var(pn_get(pv_s, pn_str("name"))); pn_add(_l3169, _r3169); }); PVal _r3168 = pn_str(" = "); pn_add(_l3168, _r3168); }); PVal _r3167 = pv_vexpr; pn_add(_l3167, _r3167); }); PVal _r3166 = pn_str(";\n"); pn_add(_l3166, _r3166); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3171 = pv_k; PVal _r3171 = pn_str("Assign"); pn_bool(pn_eq(_l3171, _r3171)); }))) {
    PVal pv_op = pn_get(pv_s, pn_str("op"));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    PVal pv_rhs = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _l3172 = pn_get(pv_tgt, pn_str("k")); PVal _r3172 = pn_str("Ident"); pn_bool(pn_eq(_l3172, _r3172)); }))) {
      PVal pv_vn = pf_c_var(pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l3173 = pv_op; PVal _r3173 = pn_str("="); pn_bool(pn_eq(_l3173, _r3173)); }))) {
        { PVal _rv = ({ PVal _l3174 = ({ PVal _l3175 = ({ PVal _l3176 = ({ PVal _l3177 = pv_indent; PVal _r3177 = pv_vn; pn_add(_l3177, _r3177); }); PVal _r3176 = pn_str(" = "); pn_add(_l3176, _r3176); }); PVal _r3175 = pv_rhs; pn_add(_l3175, _r3175); }); PVal _r3174 = pn_str(";\n"); pn_add(_l3174, _r3174); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3178 = pv_op; PVal _r3178 = pn_str("+="); pn_bool(pn_eq(_l3178, _r3178)); }))) {
        { PVal _rv = ({ PVal _l3179 = ({ PVal _l3180 = ({ PVal _l3181 = ({ PVal _l3182 = ({ PVal _l3183 = ({ PVal _l3184 = pv_indent; PVal _r3184 = pv_vn; pn_add(_l3184, _r3184); }); PVal _r3183 = pn_str(" = pn_add("); pn_add(_l3183, _r3183); }); PVal _r3182 = pv_vn; pn_add(_l3182, _r3182); }); PVal _r3181 = pn_str(", "); pn_add(_l3181, _r3181); }); PVal _r3180 = pv_rhs; pn_add(_l3180, _r3180); }); PVal _r3179 = pn_str(");\n"); pn_add(_l3179, _r3179); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3185 = pv_op; PVal _r3185 = pn_str("-="); pn_bool(pn_eq(_l3185, _r3185)); }))) {
        { PVal _rv = ({ PVal _l3186 = ({ PVal _l3187 = ({ PVal _l3188 = ({ PVal _l3189 = ({ PVal _l3190 = ({ PVal _l3191 = pv_indent; PVal _r3191 = pv_vn; pn_add(_l3191, _r3191); }); PVal _r3190 = pn_str(" = pn_sub("); pn_add(_l3190, _r3190); }); PVal _r3189 = pv_vn; pn_add(_l3189, _r3189); }); PVal _r3188 = pn_str(", "); pn_add(_l3188, _r3188); }); PVal _r3187 = pv_rhs; pn_add(_l3187, _r3187); }); PVal _r3186 = pn_str(");\n"); pn_add(_l3186, _r3186); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3192 = pv_op; PVal _r3192 = pn_str("*="); pn_bool(pn_eq(_l3192, _r3192)); }))) {
        { PVal _rv = ({ PVal _l3193 = ({ PVal _l3194 = ({ PVal _l3195 = ({ PVal _l3196 = ({ PVal _l3197 = ({ PVal _l3198 = pv_indent; PVal _r3198 = pv_vn; pn_add(_l3198, _r3198); }); PVal _r3197 = pn_str(" = pn_mul("); pn_add(_l3197, _r3197); }); PVal _r3196 = pv_vn; pn_add(_l3196, _r3196); }); PVal _r3195 = pn_str(", "); pn_add(_l3195, _r3195); }); PVal _r3194 = pv_rhs; pn_add(_l3194, _r3194); }); PVal _r3193 = pn_str(");\n"); pn_add(_l3193, _r3193); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3199 = pv_op; PVal _r3199 = pn_str("/="); pn_bool(pn_eq(_l3199, _r3199)); }))) {
        { PVal _rv = ({ PVal _l3200 = ({ PVal _l3201 = ({ PVal _l3202 = ({ PVal _l3203 = ({ PVal _l3204 = ({ PVal _l3205 = pv_indent; PVal _r3205 = pv_vn; pn_add(_l3205, _r3205); }); PVal _r3204 = pn_str(" = pn_div("); pn_add(_l3204, _r3204); }); PVal _r3203 = pv_vn; pn_add(_l3203, _r3203); }); PVal _r3202 = pn_str(", "); pn_add(_l3202, _r3202); }); PVal _r3201 = pv_rhs; pn_add(_l3201, _r3201); }); PVal _r3200 = pn_str(");\n"); pn_add(_l3200, _r3200); }); return _rv; }
      }
    }
    if (pn_truthy(({ PVal _l3206 = pn_get(pv_tgt, pn_str("k")); PVal _r3206 = pn_str("Index"); pn_bool(pn_eq(_l3206, _r3206)); }))) {
      PVal pv_obj = pf_emit_full_expr(pv_state, pn_get(pv_tgt, pn_str("obj")));
      PVal pv_idx = pf_emit_full_expr(pv_state, pn_get(pv_tgt, pn_str("idx")));
      if (pn_truthy(({ PVal _l3207 = pv_op; PVal _r3207 = pn_str("="); pn_bool(pn_eq(_l3207, _r3207)); }))) {
        { PVal _rv = ({ PVal _l3208 = ({ PVal _l3209 = ({ PVal _l3210 = ({ PVal _l3211 = ({ PVal _l3212 = ({ PVal _l3213 = ({ PVal _l3214 = pv_indent; PVal _r3214 = pn_str("pn_set("); pn_add(_l3214, _r3214); }); PVal _r3213 = pv_obj; pn_add(_l3213, _r3213); }); PVal _r3212 = pn_str(", "); pn_add(_l3212, _r3212); }); PVal _r3211 = pv_idx; pn_add(_l3211, _r3211); }); PVal _r3210 = pn_str(", "); pn_add(_l3210, _r3210); }); PVal _r3209 = pv_rhs; pn_add(_l3209, _r3209); }); PVal _r3208 = pn_str(");\n"); pn_add(_l3208, _r3208); }); return _rv; }
      }
      PVal pv_t = pf_next_tmp(pv_state);
      PVal pv_comb = ({ PVal _l3215 = ({ PVal _l3216 = ({ PVal _l3217 = ({ PVal _l3218 = ({ PVal _l3219 = ({ PVal _l3220 = pn_str("pn_add(pn_get(_o"); PVal _r3220 = pv_t; pn_add(_l3220, _r3220); }); PVal _r3219 = pn_str(", _i"); pn_add(_l3219, _r3219); }); PVal _r3218 = pv_t; pn_add(_l3218, _r3218); }); PVal _r3217 = pn_str("), "); pn_add(_l3217, _r3217); }); PVal _r3216 = pv_rhs; pn_add(_l3216, _r3216); }); PVal _r3215 = pn_str(")"); pn_add(_l3215, _r3215); });
      if (pn_truthy(({ PVal _l3221 = pv_op; PVal _r3221 = pn_str("-="); pn_bool(pn_eq(_l3221, _r3221)); }))) {
        pv_comb = ({ PVal _l3222 = ({ PVal _l3223 = ({ PVal _l3224 = ({ PVal _l3225 = ({ PVal _l3226 = ({ PVal _l3227 = pn_str("pn_sub(pn_get(_o"); PVal _r3227 = pv_t; pn_add(_l3227, _r3227); }); PVal _r3226 = pn_str(", _i"); pn_add(_l3226, _r3226); }); PVal _r3225 = pv_t; pn_add(_l3225, _r3225); }); PVal _r3224 = pn_str("), "); pn_add(_l3224, _r3224); }); PVal _r3223 = pv_rhs; pn_add(_l3223, _r3223); }); PVal _r3222 = pn_str(")"); pn_add(_l3222, _r3222); });
      }
      if (pn_truthy(({ PVal _l3228 = pv_op; PVal _r3228 = pn_str("*="); pn_bool(pn_eq(_l3228, _r3228)); }))) {
        pv_comb = ({ PVal _l3229 = ({ PVal _l3230 = ({ PVal _l3231 = ({ PVal _l3232 = ({ PVal _l3233 = ({ PVal _l3234 = pn_str("pn_mul(pn_get(_o"); PVal _r3234 = pv_t; pn_add(_l3234, _r3234); }); PVal _r3233 = pn_str(", _i"); pn_add(_l3233, _r3233); }); PVal _r3232 = pv_t; pn_add(_l3232, _r3232); }); PVal _r3231 = pn_str("), "); pn_add(_l3231, _r3231); }); PVal _r3230 = pv_rhs; pn_add(_l3230, _r3230); }); PVal _r3229 = pn_str(")"); pn_add(_l3229, _r3229); });
      }
      if (pn_truthy(({ PVal _l3235 = pv_op; PVal _r3235 = pn_str("/="); pn_bool(pn_eq(_l3235, _r3235)); }))) {
        pv_comb = ({ PVal _l3236 = ({ PVal _l3237 = ({ PVal _l3238 = ({ PVal _l3239 = ({ PVal _l3240 = ({ PVal _l3241 = pn_str("pn_div(pn_get(_o"); PVal _r3241 = pv_t; pn_add(_l3241, _r3241); }); PVal _r3240 = pn_str(", _i"); pn_add(_l3240, _r3240); }); PVal _r3239 = pv_t; pn_add(_l3239, _r3239); }); PVal _r3238 = pn_str("), "); pn_add(_l3238, _r3238); }); PVal _r3237 = pv_rhs; pn_add(_l3237, _r3237); }); PVal _r3236 = pn_str(")"); pn_add(_l3236, _r3236); });
      }
      { PVal _rv = ({ PVal _l3242 = ({ PVal _l3243 = ({ PVal _l3244 = ({ PVal _l3245 = ({ PVal _l3246 = ({ PVal _l3247 = ({ PVal _l3248 = ({ PVal _l3249 = ({ PVal _l3250 = ({ PVal _l3251 = ({ PVal _l3252 = ({ PVal _l3253 = ({ PVal _l3254 = ({ PVal _l3255 = ({ PVal _l3256 = pv_indent; PVal _r3256 = pn_str("{ PVal _o"); pn_add(_l3256, _r3256); }); PVal _r3255 = pv_t; pn_add(_l3255, _r3255); }); PVal _r3254 = pn_str(" = "); pn_add(_l3254, _r3254); }); PVal _r3253 = pv_obj; pn_add(_l3253, _r3253); }); PVal _r3252 = pn_str("; PVal _i"); pn_add(_l3252, _r3252); }); PVal _r3251 = pv_t; pn_add(_l3251, _r3251); }); PVal _r3250 = pn_str(" = "); pn_add(_l3250, _r3250); }); PVal _r3249 = pv_idx; pn_add(_l3249, _r3249); }); PVal _r3248 = pn_str("; pn_set(_o"); pn_add(_l3248, _r3248); }); PVal _r3247 = pv_t; pn_add(_l3247, _r3247); }); PVal _r3246 = pn_str(", _i"); pn_add(_l3246, _r3246); }); PVal _r3245 = pv_t; pn_add(_l3245, _r3245); }); PVal _r3244 = pn_str(", "); pn_add(_l3244, _r3244); }); PVal _r3243 = pv_comb; pn_add(_l3243, _r3243); }); PVal _r3242 = pn_str("); }\n"); pn_add(_l3242, _r3242); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3257 = pn_get(pv_tgt, pn_str("k")); PVal _r3257 = pn_str("Field"); pn_bool(pn_eq(_l3257, _r3257)); }))) {
      PVal pv_obj = pf_emit_full_expr(pv_state, pn_get(pv_tgt, pn_str("obj")));
      PVal pv_key = ({ PVal _l3258 = ({ PVal _l3259 = pn_str("pn_str(\""); PVal _r3259 = pf_c_str_escape(pn_get(pv_tgt, pn_str("name"))); pn_add(_l3259, _r3259); }); PVal _r3258 = pn_str("\")"); pn_add(_l3258, _r3258); });
      if (pn_truthy(({ PVal _l3260 = pv_op; PVal _r3260 = pn_str("="); pn_bool(pn_eq(_l3260, _r3260)); }))) {
        { PVal _rv = ({ PVal _l3261 = ({ PVal _l3262 = ({ PVal _l3263 = ({ PVal _l3264 = ({ PVal _l3265 = ({ PVal _l3266 = ({ PVal _l3267 = pv_indent; PVal _r3267 = pn_str("pn_dict_set("); pn_add(_l3267, _r3267); }); PVal _r3266 = pv_obj; pn_add(_l3266, _r3266); }); PVal _r3265 = pn_str(", "); pn_add(_l3265, _r3265); }); PVal _r3264 = pv_key; pn_add(_l3264, _r3264); }); PVal _r3263 = pn_str(", "); pn_add(_l3263, _r3263); }); PVal _r3262 = pv_rhs; pn_add(_l3262, _r3262); }); PVal _r3261 = pn_str(");\n"); pn_add(_l3261, _r3261); }); return _rv; }
      }
      PVal pv_t = pf_next_tmp(pv_state);
      PVal pv_comb = ({ PVal _l3268 = ({ PVal _l3269 = ({ PVal _l3270 = ({ PVal _l3271 = ({ PVal _l3272 = ({ PVal _l3273 = pn_str("pn_add(pn_get(_o"); PVal _r3273 = pv_t; pn_add(_l3273, _r3273); }); PVal _r3272 = pn_str(", "); pn_add(_l3272, _r3272); }); PVal _r3271 = pv_key; pn_add(_l3271, _r3271); }); PVal _r3270 = pn_str("), "); pn_add(_l3270, _r3270); }); PVal _r3269 = pv_rhs; pn_add(_l3269, _r3269); }); PVal _r3268 = pn_str(")"); pn_add(_l3268, _r3268); });
      if (pn_truthy(({ PVal _l3274 = pv_op; PVal _r3274 = pn_str("-="); pn_bool(pn_eq(_l3274, _r3274)); }))) {
        pv_comb = ({ PVal _l3275 = ({ PVal _l3276 = ({ PVal _l3277 = ({ PVal _l3278 = ({ PVal _l3279 = ({ PVal _l3280 = pn_str("pn_sub(pn_get(_o"); PVal _r3280 = pv_t; pn_add(_l3280, _r3280); }); PVal _r3279 = pn_str(", "); pn_add(_l3279, _r3279); }); PVal _r3278 = pv_key; pn_add(_l3278, _r3278); }); PVal _r3277 = pn_str("), "); pn_add(_l3277, _r3277); }); PVal _r3276 = pv_rhs; pn_add(_l3276, _r3276); }); PVal _r3275 = pn_str(")"); pn_add(_l3275, _r3275); });
      }
      if (pn_truthy(({ PVal _l3281 = pv_op; PVal _r3281 = pn_str("*="); pn_bool(pn_eq(_l3281, _r3281)); }))) {
        pv_comb = ({ PVal _l3282 = ({ PVal _l3283 = ({ PVal _l3284 = ({ PVal _l3285 = ({ PVal _l3286 = ({ PVal _l3287 = pn_str("pn_mul(pn_get(_o"); PVal _r3287 = pv_t; pn_add(_l3287, _r3287); }); PVal _r3286 = pn_str(", "); pn_add(_l3286, _r3286); }); PVal _r3285 = pv_key; pn_add(_l3285, _r3285); }); PVal _r3284 = pn_str("), "); pn_add(_l3284, _r3284); }); PVal _r3283 = pv_rhs; pn_add(_l3283, _r3283); }); PVal _r3282 = pn_str(")"); pn_add(_l3282, _r3282); });
      }
      if (pn_truthy(({ PVal _l3288 = pv_op; PVal _r3288 = pn_str("/="); pn_bool(pn_eq(_l3288, _r3288)); }))) {
        pv_comb = ({ PVal _l3289 = ({ PVal _l3290 = ({ PVal _l3291 = ({ PVal _l3292 = ({ PVal _l3293 = ({ PVal _l3294 = pn_str("pn_div(pn_get(_o"); PVal _r3294 = pv_t; pn_add(_l3294, _r3294); }); PVal _r3293 = pn_str(", "); pn_add(_l3293, _r3293); }); PVal _r3292 = pv_key; pn_add(_l3292, _r3292); }); PVal _r3291 = pn_str("), "); pn_add(_l3291, _r3291); }); PVal _r3290 = pv_rhs; pn_add(_l3290, _r3290); }); PVal _r3289 = pn_str(")"); pn_add(_l3289, _r3289); });
      }
      { PVal _rv = ({ PVal _l3295 = ({ PVal _l3296 = ({ PVal _l3297 = ({ PVal _l3298 = ({ PVal _l3299 = ({ PVal _l3300 = ({ PVal _l3301 = ({ PVal _l3302 = ({ PVal _l3303 = ({ PVal _l3304 = ({ PVal _l3305 = pv_indent; PVal _r3305 = pn_str("{ PVal _o"); pn_add(_l3305, _r3305); }); PVal _r3304 = pv_t; pn_add(_l3304, _r3304); }); PVal _r3303 = pn_str(" = "); pn_add(_l3303, _r3303); }); PVal _r3302 = pv_obj; pn_add(_l3302, _r3302); }); PVal _r3301 = pn_str("; pn_dict_set(_o"); pn_add(_l3301, _r3301); }); PVal _r3300 = pv_t; pn_add(_l3300, _r3300); }); PVal _r3299 = pn_str(", "); pn_add(_l3299, _r3299); }); PVal _r3298 = pv_key; pn_add(_l3298, _r3298); }); PVal _r3297 = pn_str(", "); pn_add(_l3297, _r3297); }); PVal _r3296 = pv_comb; pn_add(_l3296, _r3296); }); PVal _r3295 = pn_str("); }\n"); pn_add(_l3295, _r3295); }); return _rv; }
    }
    { PVal _rv = pn_str(""); return _rv; }
  }
  if (pn_truthy(({ PVal _l3306 = pv_k; PVal _r3306 = pn_str("Return"); pn_bool(pn_eq(_l3306, _r3306)); }))) {
    PVal pv_pop = pn_str("");
    if (pn_truthy(({ PVal _l3307 = pn_get(pv_state, pn_str("try_depth")); PVal _r3307 = pn_int(0LL); pn_bool(pn_cmp(_l3307, _r3307) > 0); }))) {
      pv_pop = ({ PVal _l3308 = ({ PVal _l3309 = pn_str("pn_try_top -= "); PVal _r3309 = pn_to_str(pn_get(pv_state, pn_str("try_depth"))); pn_add(_l3309, _r3309); }); PVal _r3308 = pn_str("; "); pn_add(_l3308, _r3308); });
    }
    if (pn_truthy(({ PVal _l3310 = pn_get(pv_s, pn_str("val")); PVal _r3310 = pn_null(); pn_bool(pn_eq(_l3310, _r3310)); }))) {
      { PVal _rv = ({ PVal _l3311 = ({ PVal _l3312 = pv_indent; PVal _r3312 = pv_pop; pn_add(_l3312, _r3312); }); PVal _r3311 = pn_str("return pn_null();\n"); pn_add(_l3311, _r3311); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l3313 = ({ PVal _l3314 = ({ PVal _l3315 = ({ PVal _l3316 = ({ PVal _l3317 = pv_indent; PVal _r3317 = pn_str("{ PVal _rv = "); pn_add(_l3317, _r3317); }); PVal _r3316 = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l3316, _r3316); }); PVal _r3315 = pn_str("; "); pn_add(_l3315, _r3315); }); PVal _r3314 = pv_pop; pn_add(_l3314, _r3314); }); PVal _r3313 = pn_str("return _rv; }\n"); pn_add(_l3313, _r3313); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3318 = pv_k; PVal _r3318 = pn_str("Break"); pn_bool(pn_eq(_l3318, _r3318)); }))) {
    { PVal _rv = ({ PVal _l3319 = pv_indent; PVal _r3319 = pn_str("break;\n"); pn_add(_l3319, _r3319); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3320 = pv_k; PVal _r3320 = pn_str("Continue"); pn_bool(pn_eq(_l3320, _r3320)); }))) {
    { PVal _rv = ({ PVal _l3321 = pv_indent; PVal _r3321 = pn_str("continue;\n"); pn_add(_l3321, _r3321); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3322 = pv_k; PVal _r3322 = pn_str("Throw"); pn_bool(pn_eq(_l3322, _r3322)); }))) {
    { PVal _rv = ({ PVal _l3323 = ({ PVal _l3324 = ({ PVal _l3325 = pv_indent; PVal _r3325 = pn_str("pn_throw_val("); pn_add(_l3325, _r3325); }); PVal _r3324 = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l3324, _r3324); }); PVal _r3323 = pn_str(");\n"); pn_add(_l3323, _r3323); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3326 = pv_k; PVal _r3326 = pn_str("Try"); pn_bool(pn_eq(_l3326, _r3326)); }))) {
    PVal pv_t = pf_next_tmp(pv_state);
    PVal pv_out = ({ PVal _l3327 = ({ PVal _l3328 = ({ PVal _l3329 = ({ PVal _l3330 = ({ PVal _l3331 = ({ PVal _l3332 = ({ PVal _l3333 = pv_indent; PVal _r3333 = pn_str("{ jmp_buf _jb"); pn_add(_l3333, _r3333); }); PVal _r3332 = pv_t; pn_add(_l3332, _r3332); }); PVal _r3331 = pn_str("; pn_try_stack[pn_try_top++] = &_jb"); pn_add(_l3331, _r3331); }); PVal _r3330 = pv_t; pn_add(_l3330, _r3330); }); PVal _r3329 = pn_str("; if (setjmp(_jb"); pn_add(_l3329, _r3329); }); PVal _r3328 = pv_t; pn_add(_l3328, _r3328); }); PVal _r3327 = pn_str(") == 0) {\n"); pn_add(_l3327, _r3327); });
    pn_set(pv_state, pn_str("try_depth"), ({ PVal _l3334 = pn_get(pv_state, pn_str("try_depth")); PVal _r3334 = pn_int(1LL); pn_add(_l3334, _r3334); }));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3335 = pv_i; PVal _r3335 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l3335, _r3335) < 0); }))) {
      pv_out = ({ PVal _l3336 = pv_out; PVal _r3336 = pf_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l3337 = pv_indent; PVal _r3337 = pn_str("  "); pn_add(_l3337, _r3337); }), pn_bool(0)); pn_add(_l3336, _r3336); });
      pv_i = ({ PVal _l3338 = pv_i; PVal _r3338 = pn_int(1LL); pn_add(_l3338, _r3338); });
    }
    pn_set(pv_state, pn_str("try_depth"), ({ PVal _l3339 = pn_get(pv_state, pn_str("try_depth")); PVal _r3339 = pn_int(1LL); pn_sub(_l3339, _r3339); }));
    pv_out = ({ PVal _l3340 = ({ PVal _l3341 = pv_out; PVal _r3341 = pv_indent; pn_add(_l3341, _r3341); }); PVal _r3340 = pn_str("  pn_try_top--;\n"); pn_add(_l3340, _r3340); });
    pv_out = ({ PVal _l3342 = ({ PVal _l3343 = pv_out; PVal _r3343 = pv_indent; pn_add(_l3343, _r3343); }); PVal _r3342 = pn_str("} else {\n"); pn_add(_l3342, _r3342); });
    pv_out = ({ PVal _l3344 = ({ PVal _l3345 = ({ PVal _l3346 = ({ PVal _l3347 = pv_out; PVal _r3347 = pv_indent; pn_add(_l3347, _r3347); }); PVal _r3346 = pn_str("  PVal "); pn_add(_l3346, _r3346); }); PVal _r3345 = pf_c_var(pn_get(pv_s, pn_str("err"))); pn_add(_l3345, _r3345); }); PVal _r3344 = pn_str(" = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;\n"); pn_add(_l3344, _r3344); });
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l3348 = pv_j; PVal _r3348 = pn_len(pn_get(pv_s, pn_str("catch"))); pn_bool(pn_cmp(_l3348, _r3348) < 0); }))) {
      pv_out = ({ PVal _l3349 = pv_out; PVal _r3349 = pf_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("catch")), pv_j), ({ PVal _l3350 = pv_indent; PVal _r3350 = pn_str("  "); pn_add(_l3350, _r3350); }), pn_bool(0)); pn_add(_l3349, _r3349); });
      pv_j = ({ PVal _l3351 = pv_j; PVal _r3351 = pn_int(1LL); pn_add(_l3351, _r3351); });
    }
    { PVal _rv = ({ PVal _l3352 = ({ PVal _l3353 = pv_out; PVal _r3353 = pv_indent; pn_add(_l3353, _r3353); }); PVal _r3352 = pn_str("} }\n"); pn_add(_l3352, _r3352); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3354 = pv_k; PVal _r3354 = pn_str("Assert"); pn_bool(pn_eq(_l3354, _r3354)); }))) {
    { PVal _rv = ({ PVal _l3355 = ({ PVal _l3356 = ({ PVal _l3357 = pv_indent; PVal _r3357 = pn_str("if (!pn_truthy("); pn_add(_l3357, _r3357); }); PVal _r3356 = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l3356, _r3356); }); PVal _r3355 = pn_str(")) pn_die(\"assertion failed\");\n"); pn_add(_l3355, _r3355); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3358 = pv_k; PVal _r3358 = pn_str("If"); pn_bool(pn_eq(_l3358, _r3358)); }))) {
    PVal pv_out = ({ PVal _l3359 = ({ PVal _l3360 = ({ PVal _l3361 = pv_indent; PVal _r3361 = pn_str("if (pn_truthy("); pn_add(_l3361, _r3361); }); PVal _r3360 = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l3360, _r3360); }); PVal _r3359 = pn_str(")) {\n"); pn_add(_l3359, _r3359); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3362 = pv_i; PVal _r3362 = pn_len(pn_get(pv_s, pn_str("then"))); pn_bool(pn_cmp(_l3362, _r3362) < 0); }))) {
      pv_out = ({ PVal _l3363 = pv_out; PVal _r3363 = pf_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("then")), pv_i), ({ PVal _l3364 = pv_indent; PVal _r3364 = pn_str("  "); pn_add(_l3364, _r3364); }), pn_bool(0)); pn_add(_l3363, _r3363); });
      pv_i = ({ PVal _l3365 = pv_i; PVal _r3365 = pn_int(1LL); pn_add(_l3365, _r3365); });
    }
    pv_out = ({ PVal _l3366 = ({ PVal _l3367 = pv_out; PVal _r3367 = pv_indent; pn_add(_l3367, _r3367); }); PVal _r3366 = pn_str("}"); pn_add(_l3366, _r3366); });
    if (pn_truthy(({ PVal _l3368 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r3368 = pn_int(0LL); pn_bool(pn_cmp(_l3368, _r3368) > 0); }))) {
      pv_out = ({ PVal _l3369 = pv_out; PVal _r3369 = pn_str(" else {\n"); pn_add(_l3369, _r3369); });
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l3370 = pv_j; PVal _r3370 = pn_len(pn_get(pv_s, pn_str("else"))); pn_bool(pn_cmp(_l3370, _r3370) < 0); }))) {
        pv_out = ({ PVal _l3371 = pv_out; PVal _r3371 = pf_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("else")), pv_j), ({ PVal _l3372 = pv_indent; PVal _r3372 = pn_str("  "); pn_add(_l3372, _r3372); }), pn_bool(0)); pn_add(_l3371, _r3371); });
        pv_j = ({ PVal _l3373 = pv_j; PVal _r3373 = pn_int(1LL); pn_add(_l3373, _r3373); });
      }
      pv_out = ({ PVal _l3374 = ({ PVal _l3375 = pv_out; PVal _r3375 = pv_indent; pn_add(_l3375, _r3375); }); PVal _r3374 = pn_str("}"); pn_add(_l3374, _r3374); });
    }
    { PVal _rv = ({ PVal _l3376 = pv_out; PVal _r3376 = pn_str("\n"); pn_add(_l3376, _r3376); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3377 = pv_k; PVal _r3377 = pn_str("While"); pn_bool(pn_eq(_l3377, _r3377)); }))) {
    PVal pv_out = ({ PVal _l3378 = ({ PVal _l3379 = ({ PVal _l3380 = pv_indent; PVal _r3380 = pn_str("while (pn_truthy("); pn_add(_l3380, _r3380); }); PVal _r3379 = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l3379, _r3379); }); PVal _r3378 = pn_str(")) {\n"); pn_add(_l3378, _r3378); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3381 = pv_i; PVal _r3381 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l3381, _r3381) < 0); }))) {
      pv_out = ({ PVal _l3382 = pv_out; PVal _r3382 = pf_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l3383 = pv_indent; PVal _r3383 = pn_str("  "); pn_add(_l3383, _r3383); }), pn_bool(0)); pn_add(_l3382, _r3382); });
      pv_i = ({ PVal _l3384 = pv_i; PVal _r3384 = pn_int(1LL); pn_add(_l3384, _r3384); });
    }
    { PVal _rv = ({ PVal _l3385 = ({ PVal _l3386 = pv_out; PVal _r3386 = pv_indent; pn_add(_l3386, _r3386); }); PVal _r3385 = pn_str("}\n"); pn_add(_l3385, _r3385); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3387 = pv_k; PVal _r3387 = pn_str("For"); pn_bool(pn_eq(_l3387, _r3387)); }))) {
    PVal pv_t = pf_next_tmp(pv_state);
    PVal pv_it_expr = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("iter")));
    PVal pv_out = ({ PVal _l3388 = ({ PVal _l3389 = ({ PVal _l3390 = ({ PVal _l3391 = ({ PVal _l3392 = ({ PVal _l3393 = ({ PVal _l3394 = ({ PVal _l3395 = ({ PVal _l3396 = ({ PVal _l3397 = ({ PVal _l3398 = ({ PVal _l3399 = ({ PVal _l3400 = ({ PVal _l3401 = ({ PVal _l3402 = ({ PVal _l3403 = ({ PVal _l3404 = ({ PVal _l3405 = ({ PVal _l3406 = pv_indent; PVal _r3406 = pn_str("{ PVal _it"); pn_add(_l3406, _r3406); }); PVal _r3405 = pv_t; pn_add(_l3405, _r3405); }); PVal _r3404 = pn_str(" = pn_iter_keys("); pn_add(_l3404, _r3404); }); PVal _r3403 = pv_it_expr; pn_add(_l3403, _r3403); }); PVal _r3402 = pn_str("); for (int64_t _i"); pn_add(_l3402, _r3402); }); PVal _r3401 = pv_t; pn_add(_l3401, _r3401); }); PVal _r3400 = pn_str(" = 0; _i"); pn_add(_l3400, _r3400); }); PVal _r3399 = pv_t; pn_add(_l3399, _r3399); }); PVal _r3398 = pn_str(" < _it"); pn_add(_l3398, _r3398); }); PVal _r3397 = pv_t; pn_add(_l3397, _r3397); }); PVal _r3396 = pn_str(".u.l->len; _i"); pn_add(_l3396, _r3396); }); PVal _r3395 = pv_t; pn_add(_l3395, _r3395); }); PVal _r3394 = pn_str("++) { PVal "); pn_add(_l3394, _r3394); }); PVal _r3393 = pf_c_var(pn_get(pv_s, pn_str("var"))); pn_add(_l3393, _r3393); }); PVal _r3392 = pn_str(" = _it"); pn_add(_l3392, _r3392); }); PVal _r3391 = pv_t; pn_add(_l3391, _r3391); }); PVal _r3390 = pn_str(".u.l->items[_i"); pn_add(_l3390, _r3390); }); PVal _r3389 = pv_t; pn_add(_l3389, _r3389); }); PVal _r3388 = pn_str("];\n"); pn_add(_l3388, _r3388); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3407 = pv_i; PVal _r3407 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l3407, _r3407) < 0); }))) {
      pv_out = ({ PVal _l3408 = pv_out; PVal _r3408 = pf_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l3409 = pv_indent; PVal _r3409 = pn_str("  "); pn_add(_l3409, _r3409); }), pn_bool(0)); pn_add(_l3408, _r3408); });
      pv_i = ({ PVal _l3410 = pv_i; PVal _r3410 = pn_int(1LL); pn_add(_l3410, _r3410); });
    }
    { PVal _rv = ({ PVal _l3411 = ({ PVal _l3412 = pv_out; PVal _r3412 = pv_indent; pn_add(_l3412, _r3412); }); PVal _r3411 = pn_str("} }\n"); pn_add(_l3411, _r3411); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3413 = pv_k; PVal _r3413 = pn_str("ExprStmt"); pn_bool(pn_eq(_l3413, _r3413)); }))) {
    { PVal _rv = ({ PVal _l3414 = ({ PVal _l3415 = ({ PVal _l3416 = pv_indent; PVal _r3416 = pn_str("(void)("); pn_add(_l3416, _r3416); }); PVal _r3415 = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("expr"))); pn_add(_l3415, _r3415); }); PVal _r3414 = pn_str(");\n"); pn_add(_l3414, _r3414); }); return _rv; }
  }
  { PVal _rv = pn_str(""); return _rv; }
  return pn_null();
}

static PVal pf_emit_full_bundle(PVal pv_entry_path) {
  PVal pv_visited = pn_dict_new();
  PVal pv_fn_nodes = pn_list_new();
  PVal pv_main_stmts = pn_list_new();
  (void)(pf_collect_modules(pv_entry_path, pv_visited, pv_fn_nodes, pv_main_stmts, pn_bool(1)));
  PVal pv_fn_names = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3417 = pv_i; PVal _r3417 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l3417, _r3417) < 0); }))) {
    pn_set(pv_fn_names, pn_get(pn_get(pv_fn_nodes, pv_i), pn_str("name")), pn_bool(1));
    pv_i = ({ PVal _l3418 = pv_i; PVal _r3418 = pn_int(1LL); pn_add(_l3418, _r3418); });
  }
  PVal pv_state = ({ PVal _d3419 = pn_dict_new(); pn_dict_set(_d3419, pn_str("fn_names"), pv_fn_names); pn_dict_set(_d3419, pn_str("tmp"), pn_int(0LL)); pn_dict_set(_d3419, pn_str("try_depth"), pn_int(0LL)); _d3419; });
  PVal pv_out = pf_runtime_c_header();
  PVal pv_seen_globals = pn_dict_new();
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3420 = pv_i; PVal _r3420 = pn_len(pv_main_stmts); pn_bool(pn_cmp(_l3420, _r3420) < 0); }))) {
    PVal pv_ms = pn_get(pv_main_stmts, pv_i);
    if (pn_truthy(({ PVal _a3421 = ({ PVal _l3422 = pn_get(pv_ms, pn_str("k")); PVal _r3422 = pn_str("Let"); pn_bool(pn_eq(_l3422, _r3422)); }); pn_truthy(_a3421) ? (pn_bool(!pn_truthy(pn_dict_has(pv_seen_globals, pn_get(pv_ms, pn_str("name")))))) : _a3421; }))) {
      pn_set(pv_seen_globals, pn_get(pv_ms, pn_str("name")), pn_bool(1));
      pv_out = ({ PVal _l3423 = ({ PVal _l3424 = ({ PVal _l3425 = pv_out; PVal _r3425 = pn_str("static PVal "); pn_add(_l3425, _r3425); }); PVal _r3424 = pf_c_var(pn_get(pv_ms, pn_str("name"))); pn_add(_l3424, _r3424); }); PVal _r3423 = pn_str(";\n"); pn_add(_l3423, _r3423); });
    }
    pv_i = ({ PVal _l3426 = pv_i; PVal _r3426 = pn_int(1LL); pn_add(_l3426, _r3426); });
  }
  pv_out = ({ PVal _l3427 = pv_out; PVal _r3427 = pn_str("\n"); pn_add(_l3427, _r3427); });
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3428 = pv_i; PVal _r3428 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l3428, _r3428) < 0); }))) {
    PVal pv_f = pn_get(pv_fn_nodes, pv_i);
    PVal pv_ps = pn_list_new();
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l3429 = pv_j; PVal _r3429 = pn_len(pn_get(pv_f, pn_str("params"))); pn_bool(pn_cmp(_l3429, _r3429) < 0); }))) {
      (void)(pn_list_push(pv_ps, ({ PVal _l3430 = pn_str("PVal "); PVal _r3430 = pf_c_var(pn_get(pn_get(pn_get(pv_f, pn_str("params")), pv_j), pn_str("name"))); pn_add(_l3430, _r3430); })));
      pv_j = ({ PVal _l3431 = pv_j; PVal _r3431 = pn_int(1LL); pn_add(_l3431, _r3431); });
    }
    PVal pv_sig = pn_str("void");
    if (pn_truthy(({ PVal _l3432 = pn_len(pv_ps); PVal _r3432 = pn_int(0LL); pn_bool(pn_cmp(_l3432, _r3432) > 0); }))) {
      pv_sig = pn_join(pv_ps, pn_str(", "));
    }
    pv_out = ({ PVal _l3433 = ({ PVal _l3434 = ({ PVal _l3435 = ({ PVal _l3436 = ({ PVal _l3437 = pv_out; PVal _r3437 = pn_str("static PVal "); pn_add(_l3437, _r3437); }); PVal _r3436 = pf_c_fn(pn_get(pv_f, pn_str("name"))); pn_add(_l3436, _r3436); }); PVal _r3435 = pn_str("("); pn_add(_l3435, _r3435); }); PVal _r3434 = pv_sig; pn_add(_l3434, _r3434); }); PVal _r3433 = pn_str(");\n"); pn_add(_l3433, _r3433); });
    pv_i = ({ PVal _l3438 = pv_i; PVal _r3438 = pn_int(1LL); pn_add(_l3438, _r3438); });
  }
  pv_out = ({ PVal _l3439 = pv_out; PVal _r3439 = pn_str("\n"); pn_add(_l3439, _r3439); });
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3440 = pv_i; PVal _r3440 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l3440, _r3440) < 0); }))) {
    PVal pv_f = pn_get(pv_fn_nodes, pv_i);
    PVal pv_ps = pn_list_new();
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l3441 = pv_j; PVal _r3441 = pn_len(pn_get(pv_f, pn_str("params"))); pn_bool(pn_cmp(_l3441, _r3441) < 0); }))) {
      (void)(pn_list_push(pv_ps, ({ PVal _l3442 = pn_str("PVal "); PVal _r3442 = pf_c_var(pn_get(pn_get(pn_get(pv_f, pn_str("params")), pv_j), pn_str("name"))); pn_add(_l3442, _r3442); })));
      pv_j = ({ PVal _l3443 = pv_j; PVal _r3443 = pn_int(1LL); pn_add(_l3443, _r3443); });
    }
    PVal pv_sig = pn_str("void");
    if (pn_truthy(({ PVal _l3444 = pn_len(pv_ps); PVal _r3444 = pn_int(0LL); pn_bool(pn_cmp(_l3444, _r3444) > 0); }))) {
      pv_sig = pn_join(pv_ps, pn_str(", "));
    }
    pv_out = ({ PVal _l3445 = ({ PVal _l3446 = ({ PVal _l3447 = ({ PVal _l3448 = ({ PVal _l3449 = pv_out; PVal _r3449 = pn_str("static PVal "); pn_add(_l3449, _r3449); }); PVal _r3448 = pf_c_fn(pn_get(pv_f, pn_str("name"))); pn_add(_l3448, _r3448); }); PVal _r3447 = pn_str("("); pn_add(_l3447, _r3447); }); PVal _r3446 = pv_sig; pn_add(_l3446, _r3446); }); PVal _r3445 = pn_str(") {\n"); pn_add(_l3445, _r3445); });
    PVal pv_b = pn_int(0LL);
    while (pn_truthy(({ PVal _l3450 = pv_b; PVal _r3450 = pn_len(pn_get(pv_f, pn_str("body"))); pn_bool(pn_cmp(_l3450, _r3450) < 0); }))) {
      pv_out = ({ PVal _l3451 = pv_out; PVal _r3451 = pf_emit_full_stmt(pv_state, pn_get(pn_get(pv_f, pn_str("body")), pv_b), pn_str("  "), pn_bool(0)); pn_add(_l3451, _r3451); });
      pv_b = ({ PVal _l3452 = pv_b; PVal _r3452 = pn_int(1LL); pn_add(_l3452, _r3452); });
    }
    pv_out = ({ PVal _l3453 = pv_out; PVal _r3453 = pn_str("  return pn_null();\n}\n\n"); pn_add(_l3453, _r3453); });
    pv_i = ({ PVal _l3454 = pv_i; PVal _r3454 = pn_int(1LL); pn_add(_l3454, _r3454); });
  }
  pv_out = ({ PVal _l3455 = pv_out; PVal _r3455 = pn_str("int main(int argc, char **argv) {\n"); pn_add(_l3455, _r3455); });
  pv_out = ({ PVal _l3456 = pv_out; PVal _r3456 = pn_str("  pn_argc = argc;\n  pn_argv = argv;\n"); pn_add(_l3456, _r3456); });
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3457 = pv_i; PVal _r3457 = pn_len(pv_main_stmts); pn_bool(pn_cmp(_l3457, _r3457) < 0); }))) {
    pv_out = ({ PVal _l3458 = pv_out; PVal _r3458 = pf_emit_full_stmt(pv_state, pn_get(pv_main_stmts, pv_i), pn_str("  "), pn_bool(1)); pn_add(_l3458, _r3458); });
    pv_i = ({ PVal _l3459 = pv_i; PVal _r3459 = pn_int(1LL); pn_add(_l3459, _r3459); });
  }
  pv_out = ({ PVal _l3460 = pv_out; PVal _r3460 = pn_str("  return 0;\n}\n"); pn_add(_l3460, _r3460); });
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_make_runtime(PVal pv_prog) {
  PVal pv_funcs = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3461 = pv_i; PVal _r3461 = pn_len(pn_get(pv_prog, pn_str("stmts"))); pn_bool(pn_cmp(_l3461, _r3461) < 0); }))) {
    PVal pv_s = pn_get(pn_get(pv_prog, pn_str("stmts")), pv_i);
    if (pn_truthy(({ PVal _l3462 = pn_get(pv_s, pn_str("k")); PVal _r3462 = pn_str("Fn"); pn_bool(pn_eq(_l3462, _r3462)); }))) {
      pn_set(pv_funcs, pn_get(pv_s, pn_str("name")), pv_s);
    }
    pv_i = ({ PVal _l3463 = pv_i; PVal _r3463 = pn_int(1LL); pn_add(_l3463, _r3463); });
  }
  { PVal _rv = ({ PVal _d3464 = pn_dict_new(); pn_dict_set(_d3464, pn_str("envs"), ({ PVal _l3465 = pn_list_new(); pn_list_push(_l3465, pn_dict_new()); _l3465; })); pn_dict_set(_d3464, pn_str("funcs"), pv_funcs); pn_dict_set(_d3464, pn_str("ret"), pn_bool(0)); pn_dict_set(_d3464, pn_str("ret_val"), pn_null()); pn_dict_set(_d3464, pn_str("brk"), pn_bool(0)); pn_dict_set(_d3464, pn_str("cont"), pn_bool(0)); pn_dict_set(_d3464, pn_str("throwing"), pn_bool(0)); pn_dict_set(_d3464, pn_str("err_val"), pn_null()); _d3464; }); return _rv; }
  return pn_null();
}

static PVal pf_vm_env_get(PVal pv_rt, PVal pv_name) {
  PVal pv_i = ({ PVal _l3466 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3466 = pn_int(1LL); pn_sub(_l3466, _r3466); });
  while (pn_truthy(({ PVal _l3467 = pv_i; PVal _r3467 = pn_int(0LL); pn_bool(pn_cmp(_l3467, _r3467) >= 0); }))) {
    PVal pv_frame = pn_get(pn_get(pv_rt, pn_str("envs")), pv_i);
    if (pn_truthy(pn_dict_has(pv_frame, pv_name))) {
      { PVal _rv = pn_get(pv_frame, pv_name); return _rv; }
    }
    pv_i = ({ PVal _l3468 = pv_i; PVal _r3468 = pn_int(1LL); pn_sub(_l3468, _r3468); });
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_vm_env_set(PVal pv_rt, PVal pv_name, PVal pv_value) {
  PVal pv_i = ({ PVal _l3469 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3469 = pn_int(1LL); pn_sub(_l3469, _r3469); });
  while (pn_truthy(({ PVal _l3470 = pv_i; PVal _r3470 = pn_int(0LL); pn_bool(pn_cmp(_l3470, _r3470) >= 0); }))) {
    PVal pv_frame = pn_get(pn_get(pv_rt, pn_str("envs")), pv_i);
    if (pn_truthy(pn_dict_has(pv_frame, pv_name))) {
      pn_set(pv_frame, pv_name, pv_value);
      return pn_null();
    }
    pv_i = ({ PVal _l3471 = pv_i; PVal _r3471 = pn_int(1LL); pn_sub(_l3471, _r3471); });
  }
  pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l3472 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3472 = pn_int(1LL); pn_sub(_l3472, _r3472); })), pv_name, pv_value);
  return pn_null();
}

static PVal pf_run_block(PVal pv_rt, PVal pv_stmts) {
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3473 = pv_i; PVal _r3473 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3473, _r3473) < 0); }))) {
    (void)(pf_run_stmt(pv_rt, pn_get(pv_stmts, pv_i)));
    if (pn_truthy(({ PVal _o3474 = ({ PVal _o3475 = ({ PVal _o3476 = pn_get(pv_rt, pn_str("ret")); pn_truthy(_o3476) ? _o3476 : (pn_get(pv_rt, pn_str("brk"))); }); pn_truthy(_o3475) ? _o3475 : (pn_get(pv_rt, pn_str("cont"))); }); pn_truthy(_o3474) ? _o3474 : (pn_get(pv_rt, pn_str("throwing"))); }))) {
      return pn_null();
    }
    pv_i = ({ PVal _l3477 = pv_i; PVal _r3477 = pn_int(1LL); pn_add(_l3477, _r3477); });
  }
  return pn_null();
}

static PVal pf_run_stmt(PVal pv_rt, PVal pv_s) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l3478 = pv_k; PVal _r3478 = pn_str("Let"); pn_bool(pn_eq(_l3478, _r3478)); }))) {
    pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l3479 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3479 = pn_int(1LL); pn_sub(_l3479, _r3479); })), pn_get(pv_s, pn_str("name")), pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3480 = pv_k; PVal _r3480 = pn_str("Assign"); pn_bool(pn_eq(_l3480, _r3480)); }))) {
    PVal pv_val = pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("val")));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    PVal pv_op = pn_get(pv_s, pn_str("op"));
    if (pn_truthy(({ PVal _l3481 = pn_get(pv_tgt, pn_str("k")); PVal _r3481 = pn_str("Ident"); pn_bool(pn_eq(_l3481, _r3481)); }))) {
      PVal pv_cur = pf_vm_env_get(pv_rt, pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l3482 = pv_op; PVal _r3482 = pn_str("="); pn_bool(pn_eq(_l3482, _r3482)); }))) {
        (void)(pf_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), pv_val));
      } else {
        if (pn_truthy(({ PVal _l3483 = pv_op; PVal _r3483 = pn_str("+="); pn_bool(pn_eq(_l3483, _r3483)); }))) {
          (void)(pf_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l3484 = pv_cur; PVal _r3484 = pv_val; pn_add(_l3484, _r3484); })));
        } else {
          if (pn_truthy(({ PVal _l3485 = pv_op; PVal _r3485 = pn_str("-="); pn_bool(pn_eq(_l3485, _r3485)); }))) {
            (void)(pf_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l3486 = pv_cur; PVal _r3486 = pv_val; pn_sub(_l3486, _r3486); })));
          } else {
            if (pn_truthy(({ PVal _l3487 = pv_op; PVal _r3487 = pn_str("*="); pn_bool(pn_eq(_l3487, _r3487)); }))) {
              (void)(pf_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l3488 = pv_cur; PVal _r3488 = pv_val; pn_mul(_l3488, _r3488); })));
            } else {
              if (pn_truthy(({ PVal _l3489 = pv_op; PVal _r3489 = pn_str("/="); pn_bool(pn_eq(_l3489, _r3489)); }))) {
                (void)(pf_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l3490 = pv_cur; PVal _r3490 = pv_val; pn_div(_l3490, _r3490); })));
              }
            }
          }
        }
      }
    } else {
      if (pn_truthy(({ PVal _l3491 = pn_get(pv_tgt, pn_str("k")); PVal _r3491 = pn_str("Index"); pn_bool(pn_eq(_l3491, _r3491)); }))) {
        PVal pv_obj = pf_eval_expr(pv_rt, pn_get(pv_tgt, pn_str("obj")));
        PVal pv_idx = pf_eval_expr(pv_rt, pn_get(pv_tgt, pn_str("idx")));
        if (pn_truthy(({ PVal _l3492 = pv_op; PVal _r3492 = pn_str("="); pn_bool(pn_eq(_l3492, _r3492)); }))) {
          pn_set(pv_obj, pv_idx, pv_val);
        } else {
          if (pn_truthy(({ PVal _l3493 = pv_op; PVal _r3493 = pn_str("+="); pn_bool(pn_eq(_l3493, _r3493)); }))) {
            pn_set(pv_obj, pv_idx, ({ PVal _l3494 = pn_get(pv_obj, pv_idx); PVal _r3494 = pv_val; pn_add(_l3494, _r3494); }));
          } else {
            if (pn_truthy(({ PVal _l3495 = pv_op; PVal _r3495 = pn_str("-="); pn_bool(pn_eq(_l3495, _r3495)); }))) {
              pn_set(pv_obj, pv_idx, ({ PVal _l3496 = pn_get(pv_obj, pv_idx); PVal _r3496 = pv_val; pn_sub(_l3496, _r3496); }));
            } else {
              if (pn_truthy(({ PVal _l3497 = pv_op; PVal _r3497 = pn_str("*="); pn_bool(pn_eq(_l3497, _r3497)); }))) {
                pn_set(pv_obj, pv_idx, ({ PVal _l3498 = pn_get(pv_obj, pv_idx); PVal _r3498 = pv_val; pn_mul(_l3498, _r3498); }));
              } else {
                if (pn_truthy(({ PVal _l3499 = pv_op; PVal _r3499 = pn_str("/="); pn_bool(pn_eq(_l3499, _r3499)); }))) {
                  pn_set(pv_obj, pv_idx, ({ PVal _l3500 = pn_get(pv_obj, pv_idx); PVal _r3500 = pv_val; pn_div(_l3500, _r3500); }));
                }
              }
            }
          }
        }
      } else {
        if (pn_truthy(({ PVal _l3501 = pn_get(pv_tgt, pn_str("k")); PVal _r3501 = pn_str("Field"); pn_bool(pn_eq(_l3501, _r3501)); }))) {
          PVal pv_obj = pf_eval_expr(pv_rt, pn_get(pv_tgt, pn_str("obj")));
          PVal pv_key = pn_get(pv_tgt, pn_str("name"));
          if (pn_truthy(({ PVal _l3502 = pv_op; PVal _r3502 = pn_str("="); pn_bool(pn_eq(_l3502, _r3502)); }))) {
            pn_set(pv_obj, pv_key, pv_val);
          } else {
            if (pn_truthy(({ PVal _l3503 = pv_op; PVal _r3503 = pn_str("+="); pn_bool(pn_eq(_l3503, _r3503)); }))) {
              pn_set(pv_obj, pv_key, ({ PVal _l3504 = pn_get(pv_obj, pv_key); PVal _r3504 = pv_val; pn_add(_l3504, _r3504); }));
            } else {
              if (pn_truthy(({ PVal _l3505 = pv_op; PVal _r3505 = pn_str("-="); pn_bool(pn_eq(_l3505, _r3505)); }))) {
                pn_set(pv_obj, pv_key, ({ PVal _l3506 = pn_get(pv_obj, pv_key); PVal _r3506 = pv_val; pn_sub(_l3506, _r3506); }));
              } else {
                if (pn_truthy(({ PVal _l3507 = pv_op; PVal _r3507 = pn_str("*="); pn_bool(pn_eq(_l3507, _r3507)); }))) {
                  pn_set(pv_obj, pv_key, ({ PVal _l3508 = pn_get(pv_obj, pv_key); PVal _r3508 = pv_val; pn_mul(_l3508, _r3508); }));
                } else {
                  if (pn_truthy(({ PVal _l3509 = pv_op; PVal _r3509 = pn_str("/="); pn_bool(pn_eq(_l3509, _r3509)); }))) {
                    pn_set(pv_obj, pv_key, ({ PVal _l3510 = pn_get(pv_obj, pv_key); PVal _r3510 = pv_val; pn_div(_l3510, _r3510); }));
                  }
                }
              }
            }
          }
        }
      }
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3511 = pv_k; PVal _r3511 = pn_str("Return"); pn_bool(pn_eq(_l3511, _r3511)); }))) {
    if (pn_truthy(({ PVal _l3512 = pn_get(pv_s, pn_str("val")); PVal _r3512 = pn_null(); pn_bool(!pn_eq(_l3512, _r3512)); }))) {
      pn_set(pv_rt, pn_str("ret_val"), pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))));
    } else {
      pn_set(pv_rt, pn_str("ret_val"), pn_null());
    }
    pn_set(pv_rt, pn_str("ret"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3513 = pv_k; PVal _r3513 = pn_str("Break"); pn_bool(pn_eq(_l3513, _r3513)); }))) {
    pn_set(pv_rt, pn_str("brk"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3514 = pv_k; PVal _r3514 = pn_str("Continue"); pn_bool(pn_eq(_l3514, _r3514)); }))) {
    pn_set(pv_rt, pn_str("cont"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3515 = pv_k; PVal _r3515 = pn_str("If"); pn_bool(pn_eq(_l3515, _r3515)); }))) {
    if (pn_truthy(pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("cond"))))) {
      (void)(pf_run_block(pv_rt, pn_get(pv_s, pn_str("then"))));
    } else {
      if (pn_truthy(({ PVal _l3516 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r3516 = pn_int(0LL); pn_bool(pn_cmp(_l3516, _r3516) > 0); }))) {
        (void)(pf_run_block(pv_rt, pn_get(pv_s, pn_str("else"))));
      }
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3517 = pv_k; PVal _r3517 = pn_str("While"); pn_bool(pn_eq(_l3517, _r3517)); }))) {
    while (pn_truthy(pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("cond"))))) {
      (void)(pf_run_block(pv_rt, pn_get(pv_s, pn_str("body"))));
      if (pn_truthy(({ PVal _o3518 = pn_get(pv_rt, pn_str("ret")); pn_truthy(_o3518) ? _o3518 : (pn_get(pv_rt, pn_str("throwing"))); }))) {
        return pn_null();
      }
      if (pn_truthy(pn_get(pv_rt, pn_str("brk")))) {
        pn_set(pv_rt, pn_str("brk"), pn_bool(0));
        break;
      }
      if (pn_truthy(pn_get(pv_rt, pn_str("cont")))) {
        pn_set(pv_rt, pn_str("cont"), pn_bool(0));
      }
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3519 = pv_k; PVal _r3519 = pn_str("For"); pn_bool(pn_eq(_l3519, _r3519)); }))) {
    PVal pv_iter = pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("iter")));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3520 = pv_i; PVal _r3520 = pn_len(pv_iter); pn_bool(pn_cmp(_l3520, _r3520) < 0); }))) {
      pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l3521 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3521 = pn_int(1LL); pn_sub(_l3521, _r3521); })), pn_get(pv_s, pn_str("var")), pn_get(pv_iter, pv_i));
      (void)(pf_run_block(pv_rt, pn_get(pv_s, pn_str("body"))));
      if (pn_truthy(({ PVal _o3522 = pn_get(pv_rt, pn_str("ret")); pn_truthy(_o3522) ? _o3522 : (pn_get(pv_rt, pn_str("throwing"))); }))) {
        return pn_null();
      }
      if (pn_truthy(pn_get(pv_rt, pn_str("brk")))) {
        pn_set(pv_rt, pn_str("brk"), pn_bool(0));
        break;
      }
      if (pn_truthy(pn_get(pv_rt, pn_str("cont")))) {
        pn_set(pv_rt, pn_str("cont"), pn_bool(0));
      }
      pv_i = ({ PVal _l3523 = pv_i; PVal _r3523 = pn_int(1LL); pn_add(_l3523, _r3523); });
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3524 = pv_k; PVal _r3524 = pn_str("Throw"); pn_bool(pn_eq(_l3524, _r3524)); }))) {
    pn_set(pv_rt, pn_str("err_val"), pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))));
    pn_set(pv_rt, pn_str("throwing"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3525 = pv_k; PVal _r3525 = pn_str("Try"); pn_bool(pn_eq(_l3525, _r3525)); }))) {
    (void)(pf_run_block(pv_rt, pn_get(pv_s, pn_str("body"))));
    if (pn_truthy(pn_get(pv_rt, pn_str("throwing")))) {
      PVal pv_err = pn_get(pv_rt, pn_str("err_val"));
      pn_set(pv_rt, pn_str("throwing"), pn_bool(0));
      pn_set(pv_rt, pn_str("err_val"), pn_null());
      if (pn_truthy(({ PVal _l3526 = pn_len(pn_get(pv_s, pn_str("catch"))); PVal _r3526 = pn_int(0LL); pn_bool(pn_cmp(_l3526, _r3526) > 0); }))) {
        pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l3527 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3527 = pn_int(1LL); pn_sub(_l3527, _r3527); })), pn_get(pv_s, pn_str("err")), pv_err);
        (void)(pf_run_block(pv_rt, pn_get(pv_s, pn_str("catch"))));
      }
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3528 = pv_k; PVal _r3528 = pn_str("Assert"); pn_bool(pn_eq(_l3528, _r3528)); }))) {
    if (pn_truthy(pn_bool(!pn_truthy(pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))))))) {
      (void)(pn_print((PVal[]){({ PVal _l3529 = pn_str("assertion failed at line "); PVal _r3529 = pn_to_str(pn_get(pv_s, pn_str("line"))); pn_add(_l3529, _r3529); })}, 1));
      (void)(pn_exit(pn_int(1LL)));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3530 = pv_k; PVal _r3530 = pn_str("ExprStmt"); pn_bool(pn_eq(_l3530, _r3530)); }))) {
    (void)(pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("expr"))));
    return pn_null();
  }
  return pn_null();
}

static PVal pf_eval_expr(PVal pv_rt, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _o3531 = ({ PVal _o3532 = ({ PVal _o3533 = ({ PVal _l3534 = pv_k; PVal _r3534 = pn_str("Int"); pn_bool(pn_eq(_l3534, _r3534)); }); pn_truthy(_o3533) ? _o3533 : (({ PVal _l3535 = pv_k; PVal _r3535 = pn_str("Float"); pn_bool(pn_eq(_l3535, _r3535)); })); }); pn_truthy(_o3532) ? _o3532 : (({ PVal _l3536 = pv_k; PVal _r3536 = pn_str("Str"); pn_bool(pn_eq(_l3536, _r3536)); })); }); pn_truthy(_o3531) ? _o3531 : (({ PVal _l3537 = pv_k; PVal _r3537 = pn_str("Bool"); pn_bool(pn_eq(_l3537, _r3537)); })); }))) {
    { PVal _rv = pn_get(pv_e, pn_str("v")); return _rv; }
  }
  if (pn_truthy(({ PVal _l3538 = pv_k; PVal _r3538 = pn_str("Null"); pn_bool(pn_eq(_l3538, _r3538)); }))) {
    { PVal _rv = pn_null(); return _rv; }
  }
  if (pn_truthy(({ PVal _l3539 = pv_k; PVal _r3539 = pn_str("Ident"); pn_bool(pn_eq(_l3539, _r3539)); }))) {
    { PVal _rv = pf_vm_env_get(pv_rt, pn_get(pv_e, pn_str("name"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l3540 = pv_k; PVal _r3540 = pn_str("Array"); pn_bool(pn_eq(_l3540, _r3540)); }))) {
    PVal pv_out = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3541 = pv_i; PVal _r3541 = pn_len(pn_get(pv_e, pn_str("items"))); pn_bool(pn_cmp(_l3541, _r3541) < 0); }))) {
      (void)(pn_list_push(pv_out, pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("items")), pv_i))));
      pv_i = ({ PVal _l3542 = pv_i; PVal _r3542 = pn_int(1LL); pn_add(_l3542, _r3542); });
    }
    { PVal _rv = pv_out; return _rv; }
  }
  if (pn_truthy(({ PVal _l3543 = pv_k; PVal _r3543 = pn_str("Dict"); pn_bool(pn_eq(_l3543, _r3543)); }))) {
    PVal pv_out = pn_dict_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3544 = pv_i; PVal _r3544 = pn_len(pn_get(pv_e, pn_str("entries"))); pn_bool(pn_cmp(_l3544, _r3544) < 0); }))) {
      PVal pv_pair = pn_get(pn_get(pv_e, pn_str("entries")), pv_i);
      pn_set(pv_out, pf_eval_expr(pv_rt, pn_get(pv_pair, pn_int(0LL))), pf_eval_expr(pv_rt, pn_get(pv_pair, pn_int(1LL))));
      pv_i = ({ PVal _l3545 = pv_i; PVal _r3545 = pn_int(1LL); pn_add(_l3545, _r3545); });
    }
    { PVal _rv = pv_out; return _rv; }
  }
  if (pn_truthy(({ PVal _l3546 = pv_k; PVal _r3546 = pn_str("Un"); pn_bool(pn_eq(_l3546, _r3546)); }))) {
    PVal pv_val = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l3547 = pn_get(pv_e, pn_str("op")); PVal _r3547 = pn_str("not"); pn_bool(pn_eq(_l3547, _r3547)); }))) {
      { PVal _rv = pn_bool(!pn_truthy(pv_val)); return _rv; }
    }
    { PVal _rv = pn_neg(pv_val); return _rv; }
  }
  if (pn_truthy(({ PVal _l3548 = pv_k; PVal _r3548 = pn_str("Bin"); pn_bool(pn_eq(_l3548, _r3548)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _l3549 = pv_op; PVal _r3549 = pn_str("and"); pn_bool(pn_eq(_l3549, _r3549)); }))) {
      PVal pv_lv = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("l")));
      if (pn_truthy(pn_bool(!pn_truthy(pv_lv)))) {
        { PVal _rv = pn_bool(0); return _rv; }
      }
      { PVal _rv = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("r"))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3550 = pv_op; PVal _r3550 = pn_str("or"); pn_bool(pn_eq(_l3550, _r3550)); }))) {
      PVal pv_lv = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("l")));
      if (pn_truthy(pv_lv)) {
        { PVal _rv = pn_bool(1); return _rv; }
      }
      { PVal _rv = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("r"))); return _rv; }
    }
    PVal pv_l = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("l")));
    PVal pv_r = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _l3551 = pv_op; PVal _r3551 = pn_str("+"); pn_bool(pn_eq(_l3551, _r3551)); }))) {
      { PVal _rv = ({ PVal _l3552 = pv_l; PVal _r3552 = pv_r; pn_add(_l3552, _r3552); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3553 = pv_op; PVal _r3553 = pn_str("-"); pn_bool(pn_eq(_l3553, _r3553)); }))) {
      { PVal _rv = ({ PVal _l3554 = pv_l; PVal _r3554 = pv_r; pn_sub(_l3554, _r3554); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3555 = pv_op; PVal _r3555 = pn_str("*"); pn_bool(pn_eq(_l3555, _r3555)); }))) {
      { PVal _rv = ({ PVal _l3556 = pv_l; PVal _r3556 = pv_r; pn_mul(_l3556, _r3556); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3557 = pv_op; PVal _r3557 = pn_str("/"); pn_bool(pn_eq(_l3557, _r3557)); }))) {
      if (pn_truthy(({ PVal _o3558 = ({ PVal _l3559 = pn_type_of(pv_l); PVal _r3559 = pn_str("float"); pn_bool(pn_eq(_l3559, _r3559)); }); pn_truthy(_o3558) ? _o3558 : (({ PVal _l3560 = pn_type_of(pv_r); PVal _r3560 = pn_str("float"); pn_bool(pn_eq(_l3560, _r3560)); })); }))) {
        { PVal _rv = ({ PVal _l3561 = pn_to_float(pv_l); PVal _r3561 = pn_to_float(pv_r); pn_div(_l3561, _r3561); }); return _rv; }
      }
      { PVal _rv = ({ PVal _l3562 = pv_l; PVal _r3562 = pv_r; pn_fdiv(_l3562, _r3562); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3563 = pv_op; PVal _r3563 = pn_str("div"); pn_bool(pn_eq(_l3563, _r3563)); }))) {
      { PVal _rv = ({ PVal _l3564 = pv_l; PVal _r3564 = pv_r; pn_fdiv(_l3564, _r3564); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3565 = pv_op; PVal _r3565 = pn_str("%"); pn_bool(pn_eq(_l3565, _r3565)); }))) {
      { PVal _rv = ({ PVal _l3566 = pv_l; PVal _r3566 = pv_r; pn_mod(_l3566, _r3566); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3567 = pv_op; PVal _r3567 = pn_str("=="); pn_bool(pn_eq(_l3567, _r3567)); }))) {
      { PVal _rv = ({ PVal _l3568 = pv_l; PVal _r3568 = pv_r; pn_bool(pn_eq(_l3568, _r3568)); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3569 = pv_op; PVal _r3569 = pn_str("!="); pn_bool(pn_eq(_l3569, _r3569)); }))) {
      { PVal _rv = ({ PVal _l3570 = pv_l; PVal _r3570 = pv_r; pn_bool(!pn_eq(_l3570, _r3570)); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3571 = pv_op; PVal _r3571 = pn_str("<"); pn_bool(pn_eq(_l3571, _r3571)); }))) {
      { PVal _rv = ({ PVal _l3572 = pv_l; PVal _r3572 = pv_r; pn_bool(pn_cmp(_l3572, _r3572) < 0); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3573 = pv_op; PVal _r3573 = pn_str("<="); pn_bool(pn_eq(_l3573, _r3573)); }))) {
      { PVal _rv = ({ PVal _l3574 = pv_l; PVal _r3574 = pv_r; pn_bool(pn_cmp(_l3574, _r3574) <= 0); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3575 = pv_op; PVal _r3575 = pn_str(">"); pn_bool(pn_eq(_l3575, _r3575)); }))) {
      { PVal _rv = ({ PVal _l3576 = pv_l; PVal _r3576 = pv_r; pn_bool(pn_cmp(_l3576, _r3576) > 0); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3577 = pv_op; PVal _r3577 = pn_str(">="); pn_bool(pn_eq(_l3577, _r3577)); }))) {
      { PVal _rv = ({ PVal _l3578 = pv_l; PVal _r3578 = pv_r; pn_bool(pn_cmp(_l3578, _r3578) >= 0); }); return _rv; }
    }
  }
  if (pn_truthy(({ PVal _l3579 = pv_k; PVal _r3579 = pn_str("Index"); pn_bool(pn_eq(_l3579, _r3579)); }))) {
    { PVal _rv = pn_get(pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("obj"))), pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("idx")))); return _rv; }
  }
  if (pn_truthy(({ PVal _l3580 = pv_k; PVal _r3580 = pn_str("Field"); pn_bool(pn_eq(_l3580, _r3580)); }))) {
    { PVal _rv = pn_get(pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("obj"))), pn_get(pv_e, pn_str("name"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l3581 = pv_k; PVal _r3581 = pn_str("Call"); pn_bool(pn_eq(_l3581, _r3581)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_vals = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3582 = pv_i; PVal _r3582 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l3582, _r3582) < 0); }))) {
      (void)(pn_list_push(pv_vals, pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pv_i))));
      pv_i = ({ PVal _l3583 = pv_i; PVal _r3583 = pn_int(1LL); pn_add(_l3583, _r3583); });
    }
    if (pn_truthy(({ PVal _l3584 = pn_get(pv_callee, pn_str("k")); PVal _r3584 = pn_str("Ident"); pn_bool(pn_eq(_l3584, _r3584)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(({ PVal _l3585 = pv_name; PVal _r3585 = pn_str("print"); pn_bool(pn_eq(_l3585, _r3585)); }))) {
        PVal pv_parts = pn_list_new();
        PVal pv_j = pn_int(0LL);
        while (pn_truthy(({ PVal _l3586 = pv_j; PVal _r3586 = pn_len(pv_vals); pn_bool(pn_cmp(_l3586, _r3586) < 0); }))) {
          (void)(pn_list_push(pv_parts, pn_to_str(pn_get(pv_vals, pv_j))));
          pv_j = ({ PVal _l3587 = pv_j; PVal _r3587 = pn_int(1LL); pn_add(_l3587, _r3587); });
        }
        (void)(pn_print((PVal[]){pn_join(pv_parts, pn_str(" "))}, 1));
        { PVal _rv = pn_null(); return _rv; }
      }
      if (pn_truthy(({ PVal _l3588 = pv_name; PVal _r3588 = pn_str("len"); pn_bool(pn_eq(_l3588, _r3588)); }))) {
        { PVal _rv = pn_len(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3589 = pv_name; PVal _r3589 = pn_str("str"); pn_bool(pn_eq(_l3589, _r3589)); }))) {
        { PVal _rv = pn_to_str(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3590 = pv_name; PVal _r3590 = pn_str("int"); pn_bool(pn_eq(_l3590, _r3590)); }))) {
        { PVal _rv = pn_to_int(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3591 = pv_name; PVal _r3591 = pn_str("float"); pn_bool(pn_eq(_l3591, _r3591)); }))) {
        { PVal _rv = pn_to_float(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3592 = pv_name; PVal _r3592 = pn_str("bool"); pn_bool(pn_eq(_l3592, _r3592)); }))) {
        { PVal _rv = pn_bool(pn_truthy(pn_get(pv_vals, pn_int(0LL)))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3593 = pv_name; PVal _r3593 = pn_str("abs"); pn_bool(pn_eq(_l3593, _r3593)); }))) {
        { PVal _rv = pn_abs(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3594 = pv_name; PVal _r3594 = pn_str("min"); pn_bool(pn_eq(_l3594, _r3594)); }))) {
        PVal pv_m = pn_get(pv_vals, pn_int(0LL));
        PVal pv_mi = pn_int(1LL);
        while (pn_truthy(({ PVal _l3595 = pv_mi; PVal _r3595 = pn_len(pv_vals); pn_bool(pn_cmp(_l3595, _r3595) < 0); }))) {
          if (pn_truthy(({ PVal _l3596 = pn_get(pv_vals, pv_mi); PVal _r3596 = pv_m; pn_bool(pn_cmp(_l3596, _r3596) < 0); }))) {
            pv_m = pn_get(pv_vals, pv_mi);
          }
          pv_mi = ({ PVal _l3597 = pv_mi; PVal _r3597 = pn_int(1LL); pn_add(_l3597, _r3597); });
        }
        { PVal _rv = pv_m; return _rv; }
      }
      if (pn_truthy(({ PVal _l3598 = pv_name; PVal _r3598 = pn_str("max"); pn_bool(pn_eq(_l3598, _r3598)); }))) {
        PVal pv_mx = pn_get(pv_vals, pn_int(0LL));
        PVal pv_xi = pn_int(1LL);
        while (pn_truthy(({ PVal _l3599 = pv_xi; PVal _r3599 = pn_len(pv_vals); pn_bool(pn_cmp(_l3599, _r3599) < 0); }))) {
          if (pn_truthy(({ PVal _l3600 = pn_get(pv_vals, pv_xi); PVal _r3600 = pv_mx; pn_bool(pn_cmp(_l3600, _r3600) > 0); }))) {
            pv_mx = pn_get(pv_vals, pv_xi);
          }
          pv_xi = ({ PVal _l3601 = pv_xi; PVal _r3601 = pn_int(1LL); pn_add(_l3601, _r3601); });
        }
        { PVal _rv = pv_mx; return _rv; }
      }
      if (pn_truthy(({ PVal _l3602 = pv_name; PVal _r3602 = pn_str("sum"); pn_bool(pn_eq(_l3602, _r3602)); }))) {
        PVal pv_total = pn_int(0LL);
        PVal pv_si = pn_int(0LL);
        while (pn_truthy(({ PVal _l3603 = pv_si; PVal _r3603 = pn_len(pn_get(pv_vals, pn_int(0LL))); pn_bool(pn_cmp(_l3603, _r3603) < 0); }))) {
          pv_total = ({ PVal _l3604 = pv_total; PVal _r3604 = pn_get(pn_get(pv_vals, pn_int(0LL)), pv_si); pn_add(_l3604, _r3604); });
          pv_si = ({ PVal _l3605 = pv_si; PVal _r3605 = pn_int(1LL); pn_add(_l3605, _r3605); });
        }
        { PVal _rv = pv_total; return _rv; }
      }
      if (pn_truthy(({ PVal _l3606 = pv_name; PVal _r3606 = pn_str("ord"); pn_bool(pn_eq(_l3606, _r3606)); }))) {
        { PVal _rv = pn_ord(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3607 = pv_name; PVal _r3607 = pn_str("chr"); pn_bool(pn_eq(_l3607, _r3607)); }))) {
        { PVal _rv = pn_chr(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3608 = pv_name; PVal _r3608 = pn_str("substring"); pn_bool(pn_eq(_l3608, _r3608)); }))) {
        { PVal _rv = pn_substring(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)), pn_get(pv_vals, pn_int(2LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3609 = pv_name; PVal _r3609 = pn_str("index_of"); pn_bool(pn_eq(_l3609, _r3609)); }))) {
        { PVal _rv = pn_index_of(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3610 = pv_name; PVal _r3610 = pn_str("starts_with"); pn_bool(pn_eq(_l3610, _r3610)); }))) {
        { PVal _rv = pn_starts_with(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3611 = pv_name; PVal _r3611 = pn_str("ends_with"); pn_bool(pn_eq(_l3611, _r3611)); }))) {
        { PVal _rv = pn_ends_with(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3612 = pv_name; PVal _r3612 = pn_str("trim"); pn_bool(pn_eq(_l3612, _r3612)); }))) {
        { PVal _rv = pn_trim(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3613 = pv_name; PVal _r3613 = pn_str("lower"); pn_bool(pn_eq(_l3613, _r3613)); }))) {
        { PVal _rv = pn_lower(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3614 = pv_name; PVal _r3614 = pn_str("upper"); pn_bool(pn_eq(_l3614, _r3614)); }))) {
        { PVal _rv = pn_upper(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3615 = pv_name; PVal _r3615 = pn_str("replace"); pn_bool(pn_eq(_l3615, _r3615)); }))) {
        { PVal _rv = pn_replace(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)), pn_get(pv_vals, pn_int(2LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3616 = pv_name; PVal _r3616 = pn_str("split"); pn_bool(pn_eq(_l3616, _r3616)); }))) {
        if (pn_truthy(({ PVal _l3617 = pn_len(pv_vals); PVal _r3617 = pn_int(2LL); pn_bool(pn_cmp(_l3617, _r3617) < 0); }))) {
          { PVal _rv = pn_split(pn_get(pv_vals, pn_int(0LL)), pn_str(" ")); return _rv; }
        }
        { PVal _rv = pn_split(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3618 = pv_name; PVal _r3618 = pn_str("join"); pn_bool(pn_eq(_l3618, _r3618)); }))) {
        if (pn_truthy(({ PVal _l3619 = pn_len(pv_vals); PVal _r3619 = pn_int(2LL); pn_bool(pn_cmp(_l3619, _r3619) < 0); }))) {
          { PVal _rv = pn_join(pn_get(pv_vals, pn_int(0LL)), pn_str(" ")); return _rv; }
        }
        { PVal _rv = pn_join(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3620 = pv_name; PVal _r3620 = pn_str("type_of"); pn_bool(pn_eq(_l3620, _r3620)); }))) {
        { PVal _rv = pn_type_of(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3621 = pv_name; PVal _r3621 = pn_str("sqrt"); pn_bool(pn_eq(_l3621, _r3621)); }))) {
        { PVal _rv = pn_sqrt(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3622 = pv_name; PVal _r3622 = pn_str("sin"); pn_bool(pn_eq(_l3622, _r3622)); }))) {
        { PVal _rv = pn_sin(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3623 = pv_name; PVal _r3623 = pn_str("cos"); pn_bool(pn_eq(_l3623, _r3623)); }))) {
        { PVal _rv = pn_cos(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3624 = pv_name; PVal _r3624 = pn_str("tan"); pn_bool(pn_eq(_l3624, _r3624)); }))) {
        { PVal _rv = pn_tan(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3625 = pv_name; PVal _r3625 = pn_str("asin"); pn_bool(pn_eq(_l3625, _r3625)); }))) {
        { PVal _rv = pn_asin(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3626 = pv_name; PVal _r3626 = pn_str("acos"); pn_bool(pn_eq(_l3626, _r3626)); }))) {
        { PVal _rv = pn_acos(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3627 = pv_name; PVal _r3627 = pn_str("atan"); pn_bool(pn_eq(_l3627, _r3627)); }))) {
        { PVal _rv = pn_atan(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3628 = pv_name; PVal _r3628 = pn_str("atan2"); pn_bool(pn_eq(_l3628, _r3628)); }))) {
        { PVal _rv = pn_atan2(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3629 = pv_name; PVal _r3629 = pn_str("pow"); pn_bool(pn_eq(_l3629, _r3629)); }))) {
        { PVal _rv = pn_pow(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3630 = pv_name; PVal _r3630 = pn_str("floor"); pn_bool(pn_eq(_l3630, _r3630)); }))) {
        { PVal _rv = pn_floor(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3631 = pv_name; PVal _r3631 = pn_str("ceil"); pn_bool(pn_eq(_l3631, _r3631)); }))) {
        { PVal _rv = pn_ceil(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3632 = pv_name; PVal _r3632 = pn_str("round"); pn_bool(pn_eq(_l3632, _r3632)); }))) {
        { PVal _rv = pn_round(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3633 = pv_name; PVal _r3633 = pn_str("exp"); pn_bool(pn_eq(_l3633, _r3633)); }))) {
        { PVal _rv = pn_exp(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3634 = pv_name; PVal _r3634 = pn_str("log"); pn_bool(pn_eq(_l3634, _r3634)); }))) {
        { PVal _rv = pn_log(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3635 = pv_name; PVal _r3635 = pn_str("range"); pn_bool(pn_eq(_l3635, _r3635)); }))) {
        if (pn_truthy(({ PVal _l3636 = pn_len(pv_vals); PVal _r3636 = pn_int(1LL); pn_bool(pn_eq(_l3636, _r3636)); }))) {
          { PVal _rv = pn_range((PVal[]){pn_get(pv_vals, pn_int(0LL))}, 1); return _rv; }
        }
        if (pn_truthy(({ PVal _l3637 = pn_len(pv_vals); PVal _r3637 = pn_int(2LL); pn_bool(pn_eq(_l3637, _r3637)); }))) {
          { PVal _rv = pn_range((PVal[]){pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))}, 2); return _rv; }
        }
        { PVal _rv = pn_range((PVal[]){pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)), pn_get(pv_vals, pn_int(2LL))}, 3); return _rv; }
      }
      if (pn_truthy(pn_dict_has(pn_get(pv_rt, pn_str("funcs")), pv_name))) {
        PVal pv_fn_node = pn_get(pn_get(pv_rt, pn_str("funcs")), pv_name);
        PVal pv_frame = pn_dict_new();
        PVal pv_p = pn_int(0LL);
        while (pn_truthy(({ PVal _l3638 = pv_p; PVal _r3638 = pn_len(pn_get(pv_fn_node, pn_str("params"))); pn_bool(pn_cmp(_l3638, _r3638) < 0); }))) {
          pn_set(pv_frame, pn_get(pn_get(pn_get(pv_fn_node, pn_str("params")), pv_p), pn_str("name")), pn_get(pv_vals, pv_p));
          pv_p = ({ PVal _l3639 = pv_p; PVal _r3639 = pn_int(1LL); pn_add(_l3639, _r3639); });
        }
        (void)(pn_list_push(pn_get(pv_rt, pn_str("envs")), pv_frame));
        (void)(pf_run_block(pv_rt, pn_get(pv_fn_node, pn_str("body"))));
        PVal pv_result = pn_get(pv_rt, pn_str("ret_val"));
        pn_set(pv_rt, pn_str("ret"), pn_bool(0));
        pn_set(pv_rt, pn_str("ret_val"), pn_null());
        (void)(pn_list_pop(pn_get(pv_rt, pn_str("envs"))));
        if (pn_truthy(pn_get(pv_rt, pn_str("throwing")))) {
          { PVal _rv = pn_null(); return _rv; }
        }
        { PVal _rv = pv_result; return _rv; }
      }
    }
  }
  if (pn_truthy(({ PVal _l3640 = pv_k; PVal _r3640 = pn_str("Method"); pn_bool(pn_eq(_l3640, _r3640)); }))) {
    PVal pv_obj = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("obj")));
    PVal pv_mname = pn_get(pv_e, pn_str("name"));
    if (pn_truthy(({ PVal _l3641 = pv_mname; PVal _r3641 = pn_str("push"); pn_bool(pn_eq(_l3641, _r3641)); }))) {
      (void)(pn_list_push(pv_obj, pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))));
      { PVal _rv = pn_null(); return _rv; }
    }
    if (pn_truthy(({ PVal _l3642 = pv_mname; PVal _r3642 = pn_str("pop"); pn_bool(pn_eq(_l3642, _r3642)); }))) {
      { PVal _rv = pn_list_pop(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l3643 = pv_mname; PVal _r3643 = pn_str("len"); pn_bool(pn_eq(_l3643, _r3643)); }))) {
      { PVal _rv = pn_len(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l3644 = pv_mname; PVal _r3644 = pn_str("has"); pn_bool(pn_eq(_l3644, _r3644)); }))) {
      { PVal _rv = pn_dict_has(pv_obj, pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3645 = pv_mname; PVal _r3645 = pn_str("upper"); pn_bool(pn_eq(_l3645, _r3645)); }))) {
      { PVal _rv = pn_upper(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l3646 = pv_mname; PVal _r3646 = pn_str("lower"); pn_bool(pn_eq(_l3646, _r3646)); }))) {
      { PVal _rv = pn_lower(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l3647 = pv_mname; PVal _r3647 = pn_str("trim"); pn_bool(pn_eq(_l3647, _r3647)); }))) {
      { PVal _rv = pn_trim(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l3648 = pv_mname; PVal _r3648 = pn_str("split"); pn_bool(pn_eq(_l3648, _r3648)); }))) {
      if (pn_truthy(({ PVal _l3649 = pn_len(pn_get(pv_e, pn_str("args"))); PVal _r3649 = pn_int(0LL); pn_bool(pn_eq(_l3649, _r3649)); }))) {
        { PVal _rv = pn_split(pv_obj, pn_str(" ")); return _rv; }
      }
      { PVal _rv = pn_split(pv_obj, pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3650 = pv_mname; PVal _r3650 = pn_str("join"); pn_bool(pn_eq(_l3650, _r3650)); }))) {
      if (pn_truthy(({ PVal _l3651 = pn_len(pn_get(pv_e, pn_str("args"))); PVal _r3651 = pn_int(0LL); pn_bool(pn_eq(_l3651, _r3651)); }))) {
        { PVal _rv = pn_join(pv_obj, pn_str(" ")); return _rv; }
      }
      { PVal _rv = pn_join(pv_obj, pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3652 = pv_mname; PVal _r3652 = pn_str("replace"); pn_bool(pn_eq(_l3652, _r3652)); }))) {
      { PVal _rv = pn_replace(pv_obj, pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))), pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(1LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3653 = pv_mname; PVal _r3653 = pn_str("index_of"); pn_bool(pn_eq(_l3653, _r3653)); }))) {
      { PVal _rv = pn_index_of(pv_obj, pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3654 = pv_mname; PVal _r3654 = pn_str("starts_with"); pn_bool(pn_eq(_l3654, _r3654)); }))) {
      { PVal _rv = pn_starts_with(pv_obj, pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3655 = pv_mname; PVal _r3655 = pn_str("ends_with"); pn_bool(pn_eq(_l3655, _r3655)); }))) {
      { PVal _rv = pn_ends_with(pv_obj, pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_execute(PVal pv_prog) {
  PVal pv_rt = pf_make_runtime(pv_prog);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3656 = pv_i; PVal _r3656 = pn_len(pn_get(pv_prog, pn_str("stmts"))); pn_bool(pn_cmp(_l3656, _r3656) < 0); }))) {
    PVal pv_s = pn_get(pn_get(pv_prog, pn_str("stmts")), pv_i);
    if (pn_truthy(({ PVal _a3657 = ({ PVal _a3658 = ({ PVal _l3659 = pn_get(pv_s, pn_str("k")); PVal _r3659 = pn_str("Fn"); pn_bool(!pn_eq(_l3659, _r3659)); }); pn_truthy(_a3658) ? (({ PVal _l3660 = pn_get(pv_s, pn_str("k")); PVal _r3660 = pn_str("Struct"); pn_bool(!pn_eq(_l3660, _r3660)); })) : _a3658; }); pn_truthy(_a3657) ? (({ PVal _l3661 = pn_get(pv_s, pn_str("k")); PVal _r3661 = pn_str("Import"); pn_bool(!pn_eq(_l3661, _r3661)); })) : _a3657; }))) {
      (void)(pf_run_stmt(pv_rt, pv_s));
      if (pn_truthy(({ PVal _o3662 = pn_get(pv_rt, pn_str("ret")); pn_truthy(_o3662) ? _o3662 : (pn_get(pv_rt, pn_str("throwing"))); }))) {
        break;
      }
    }
    pv_i = ({ PVal _l3663 = pv_i; PVal _r3663 = pn_int(1LL); pn_add(_l3663, _r3663); });
  }
  if (pn_truthy(pn_get(pv_rt, pn_str("throwing")))) {
    (void)(pn_print((PVal[]){({ PVal _l3664 = pn_str("uncaught error: "); PVal _r3664 = pn_to_str(pn_get(pv_rt, pn_str("err_val"))); pn_add(_l3664, _r3664); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  return pn_null();
}

static PVal pf_vm_new_session(void) {
  { PVal _rv = ({ PVal _d3665 = pn_dict_new(); pn_dict_set(_d3665, pn_str("envs"), ({ PVal _l3666 = pn_list_new(); pn_list_push(_l3666, pn_dict_new()); _l3666; })); pn_dict_set(_d3665, pn_str("funcs"), pn_dict_new()); pn_dict_set(_d3665, pn_str("ret"), pn_bool(0)); pn_dict_set(_d3665, pn_str("ret_val"), pn_null()); pn_dict_set(_d3665, pn_str("brk"), pn_bool(0)); pn_dict_set(_d3665, pn_str("cont"), pn_bool(0)); pn_dict_set(_d3665, pn_str("throwing"), pn_bool(0)); pn_dict_set(_d3665, pn_str("err_val"), pn_null()); _d3665; }); return _rv; }
  return pn_null();
}

static PVal pf_vm_eval_program(PVal pv_rt, PVal pv_prog) {
  PVal pv_last = pn_null();
  PVal pv_i = pn_int(0LL);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  while (pn_truthy(({ PVal _l3667 = pv_i; PVal _r3667 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3667, _r3667) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l3668 = pn_get(pv_s, pn_str("k")); PVal _r3668 = pn_str("Fn"); pn_bool(pn_eq(_l3668, _r3668)); }))) {
      pn_set(pn_get(pv_rt, pn_str("funcs")), pn_get(pv_s, pn_str("name")), pv_s);
      pv_last = pn_null();
    } else {
      if (pn_truthy(({ PVal _l3669 = pn_get(pv_s, pn_str("k")); PVal _r3669 = pn_str("ExprStmt"); pn_bool(pn_eq(_l3669, _r3669)); }))) {
        pv_last = pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("expr")));
      } else {
        (void)(pf_run_stmt(pv_rt, pv_s));
        pv_last = pn_null();
      }
    }
    if (pn_truthy(pn_get(pv_rt, pn_str("throwing")))) {
      PVal pv_err = pn_get(pv_rt, pn_str("err_val"));
      pn_set(pv_rt, pn_str("throwing"), pn_bool(0));
      pn_set(pv_rt, pn_str("err_val"), pn_null());
      { PVal _rv = ({ PVal _d3670 = pn_dict_new(); pn_dict_set(_d3670, pn_str("ok"), pn_bool(0)); pn_dict_set(_d3670, pn_str("err"), pv_err); _d3670; }); return _rv; }
    }
    pv_i = ({ PVal _l3671 = pv_i; PVal _r3671 = pn_int(1LL); pn_add(_l3671, _r3671); });
  }
  { PVal _rv = ({ PVal _d3672 = pn_dict_new(); pn_dict_set(_d3672, pn_str("ok"), pn_bool(1)); pn_dict_set(_d3672, pn_str("value"), pv_last); _d3672; }); return _rv; }
  return pn_null();
}

static PVal pf_web_runtime_js(void) {
  PVal pv_s = pn_str("");
  pv_s = ({ PVal _l3673 = pv_s; PVal _r3673 = pn_str("// Pano WebGL2 + browser runtime (Pano 3D).\n// Generated by Pano toolchain: pano web / pano emit-js.\n(function () {\n  \"use strict\";\n\n  function fmt(v) {\n    if (v === null || v === undefined) return \"null\";\n    if (typeof v === \"boolean\") return v ? \"true\" : \"false\";\n    if (typeof v === \"number\") {\n      if (Number.isInteger(v)) return String(v);\n      return String(Number(v.toPrecision(15)));\n    }\n    if (typeof v === \"string\") return v;\n    if (Array.isArray(v)) {\n      var parts = [];\n      for (var i = 0; i < v.length; i++) parts.push(fmt(v[i]));\n      return \"[\" + parts.join(\", \") + \"]\";\n    }\n    if (typeof v === \"object\") {\n      var keys = Object.keys(v);\n      var out = [];\n      for (var k = 0; k < keys.length; k++) out.push(keys[k] + \": \" + fmt(v[keys[k]]));\n      return \"{\" + out.join(\", \") + \"}\";\n    }\n    return String(v);\n  }\n  function truthy(v) {\n    if (v === null || v === undefined || v === false) return false;\n    if (typeof v === \"number\") return v !== 0 && !Number.isNaN(v);\n    if (typeof v === \"string\") return v.length > 0;\n    return true;\n  }\n  function deepEq(a, b) {\n    if (a === b) return true;\n    if (a === null || b === null || a === undefined || b === undefined) return false;\n    if (Array.isArray(a) && Array.isArray(b)) {\n      if (a.length !== b.length) return false;\n      for (var i = 0; i < a.length; i++) if (!deepEq(a[i], b[i])) return false;\n      return true;\n    }\n    if (typeof a === \"object\" && typeof b === \"object\" && !Array.isArray(a) && !Array.isArray(b)) {\n      var ka = Object.keys(a), kb = Object.keys(b);\n      if (ka.length !== kb.length) return false;\n      for (var j = 0; j < ka.length; j++) {\n        if (!Object.prototype.hasOwnProperty.call(b, ka[j])) return false;\n        if (!deepEq(a[ka[j]], b[ka[j]])) return false;\n      }\n      return true;\n    }\n    return false;\n  }\n  function num(v) {\n    if (typeof v === \"number\") return v;\n    if (typeof v === \"boolean\") return v ? 1 : 0;\n    if (typeof v === \"string\") return Number(v);\n    return 0;\n  }\n  function add(a, b) {\n    if (typeof a === \"string\" || typeof b === \"string\") return fmt(a) + fmt(b);\n    return num(a) + num(b);\n  }\n  function sub(a, b) { return num(a) - num(b); }\n  function mul(a, b) { return num(a) * num(b); }\n  function div(a, b) {\n    var x = num(a), y = num(b);\n    if (y === 0) throw new Error(\"division by zero\");\n    if (Number.isInteger(x) && Number.isInteger(y)) return Math.floor(x / y);\n    return x / y;\n  }\n  function fdiv(a, b) {\n    var x = num(a), y = num(b);\n    if (y === 0) throw new Error(\"division by zero\");\n    return x / y;\n  }\n  function idiv(a, b) {\n    var x = num(a), y = num(b);\n    if (y === 0) throw new Error(\"division by zero\");\n    return Math.floor(x / y);\n  }\n  function mod(a, b) {\n    var x = num(a), y = num(b);\n    if (y === 0) throw new Error(\"modulo by zero\");\n    if (Number.isInteger(x) && Number.isInteger(y)) {\n      var r = ((x % y) + y) % y;\n      return r;\n    }\n    return x % y;\n  }\n  function cmp(a, b) {\n    if (typeof a === \"string\" && typeof b === \"string\") return a < b ? -1 : (a > b ? 1 : 0);\n    var x = num(a), y = num(b);\n    return x < y ? -1 : (x > y ? 1 : 0);\n  }\n  function get(obj, idx) {\n    if (obj === null || obj === undefined) return null;\n    if (typeof obj === \"string\") {\n      var i = num(idx);\n      if (i < 0) i = obj.length + i;\n      var c = obj.charAt(i);\n      return c === \"\" ? null : c;\n    }\n"); pn_add(_l3673, _r3673); });
  pv_s = ({ PVal _l3674 = pv_s; PVal _r3674 = pn_str("    if (Array.isArray(obj)) {\n      var j = num(idx);\n      if (j < 0) j = obj.length + j;\n      return j >= 0 && j < obj.length ? obj[j] : null;\n    }\n    if (typeof obj === \"object\") {\n      var key = String(idx);\n      return Object.prototype.hasOwnProperty.call(obj, key) ? obj[key] : null;\n    }\n    return null;\n  }\n  function set(obj, idx, val) {\n    if (Array.isArray(obj)) {\n      var j = num(idx);\n      if (j < 0) j = obj.length + j;\n      obj[j] = val;\n      return val;\n    }\n    if (typeof obj === \"object\" && obj !== null) {\n      obj[String(idx)] = val;\n      return val;\n    }\n    return val;\n  }\n  function field(obj, name) {\n    if (obj === null || obj === undefined) return null;\n    if (typeof obj === \"object\") {\n      if (Object.prototype.hasOwnProperty.call(obj, name)) return obj[name];\n      return null;\n    }\n    return null;\n  }\n  function makeDict(entries) {\n    var d = {};\n    for (var i = 0; i < entries.length; i++) d[String(entries[i][0])] = entries[i][1];\n    return d;\n  }\n  function iterable(v) {\n    if (v === null || v === undefined) return [];\n    if (Array.isArray(v)) return v;\n    if (typeof v === \"string\") return v.split(\"\");\n    if (typeof v === \"object\") return Object.keys(v);\n    return [];\n  }\n  function range(args) {\n    var a = 0, b = 0, step = 1;\n    if (args.length === 1) { b = num(args[0]); }\n    else if (args.length === 2) { a = num(args[0]); b = num(args[1]); }\n    else if (args.length >= 3) { a = num(args[0]); b = num(args[1]); step = num(args[2]); }\n    var out = [];\n    if (step === 0) return out;\n    if (step > 0) { for (var i = a; i < b; i += step) out.push(i); }\n    else { for (var j = a; j > b; j += step) out.push(j); }\n    return out;\n  }\n  function method(obj, name, args) {\n    if (name === \"len\") return len(obj);\n    if (name === \"push\") { obj.push(args[0]); return null; }\n    if (name === \"pop\") return obj.length > 0 ? obj.pop() : null;\n    if (name === \"has\") {\n      if (Array.isArray(obj)) return obj.some(function (x) { return deepEq(x, args[0]); });\n      if (typeof obj === \"object\" && obj !== null) return Object.prototype.hasOwnProperty.call(obj, String(args[0]));\n      if (typeof obj === \"string\") return obj.indexOf(String(args[0])) >= 0;\n      return false;\n    }\n    if (name === \"split\") {\n      var sep = args.length > 0 ? String(args[0]) : \" \";\n      return String(obj).split(sep);\n    }\n    if (name === \"join\") return obj.map(fmt).join(args.length > 0 ? String(args[0]) : \" \");\n    if (name === \"trim\") return String(obj).trim();\n    if (name === \"lower\") return String(obj).toLowerCase();\n    if (name === \"upper\") return String(obj).toUpperCase();\n    if (name === \"replace\") {\n      if (args.length >= 3 && fmt(args[2]) === \"1\") return String(obj).replace(String(args[0]), String(args[1]));\n      return String(obj).split(String(args[0])).join(String(args[1]));\n    }\n    if (name === \"index_of\") return String(obj).indexOf(String(args[0]));\n    if (name === \"starts_with\") return String(obj).startsWith(String(args[0]));\n    if (name === \"ends_with\") return String(obj).endsWith(String(args[0]));\n    if (name === \"keys\") return Object.keys(obj);\n    if (name === \"values\") return Object.keys(obj).map(function (k) { return obj[k]; });\n    if (name === \"remove\") {\n      if (Array.isArray(obj)) {\n        var idx = num(args[0]);\n        if (idx < 0) idx = obj.length + idx;\n        if (idx >= 0 && idx < obj.length) return obj.splice(idx, 1)[0];\n"); pn_add(_l3674, _r3674); });
  pv_s = ({ PVal _l3675 = pv_s; PVal _r3675 = pn_str("        return null;\n      }\n      if (typeof obj === \"object\" && obj !== null) {\n        var key = String(args[0]);\n        var val = obj[key];\n        delete obj[key];\n        return val === undefined ? null : val;\n      }\n      return null;\n    }\n    if (name === \"reverse\") { if (Array.isArray(obj)) obj.reverse(); return obj; }\n    if (name === \"sort\") {\n      if (Array.isArray(obj)) {\n        if (args.length > 0 && typeof args[0] === \"function\") obj.sort(args[0]);\n        else obj.sort(function (a, b) { return cmp(a, b); });\n      }\n      return obj;\n    }\n    if (name === \"extend\") {\n      if (Array.isArray(obj)) { for (var i = 0; i < args[0].length; i++) obj.push(args[0][i]); }\n      return null;\n    }\n    if (name === \"map\") return obj.map(function (x, i) { return args[0](x, i); });\n    if (name === \"filter\") return obj.filter(function (x, i) { return truthy(args[0](x, i)); });\n    throw new Error(\"unsupported Pano method in JS backend: \" + name);\n  }\n  function len(v) {\n    if (v === null || v === undefined) return 0;\n    if (typeof v === \"string\" || Array.isArray(v)) return v.length;\n    if (typeof v === \"object\") return Object.keys(v).length;\n    return 0;\n  }\n  function utf8Bytes(s) {\n    var out = [];\n    var str = String(s);\n    for (var i = 0; i < str.length; i++) {\n      var code = str.codePointAt(i);\n      if (code > 0xffff) i++;\n      if (code < 0x80) out.push(code);\n      else if (code < 0x800) { out.push(0xc0 | (code >> 6)); out.push(0x80 | (code & 63)); }\n      else if (code < 0x10000) { out.push(0xe0 | (code >> 12)); out.push(0x80 | ((code >> 6) & 63)); out.push(0x80 | (code & 63)); }\n      else { out.push(0xf0 | (code >> 18)); out.push(0x80 | ((code >> 12) & 63)); out.push(0x80 | ((code >> 6) & 63)); out.push(0x80 | (code & 63)); }\n    }\n    return out;\n  }\n  function utf8String(arr) {\n    var bytes = arr.map(function (x) { return num(x) & 255; });\n    if (typeof TextDecoder !== \"undefined\") return new TextDecoder(\"utf-8\").decode(new Uint8Array(bytes));\n    var s = \"\";\n    for (var i = 0; i < bytes.length; i++) s += String.fromCharCode(bytes[i]);\n    return s;\n  }\n  function print(args) {\n    var str = args.map(fmt).join(\" \");\n    if (typeof console !== \"undefined\") console.log(str);\n    if (typeof document !== \"undefined\") {\n      var el = document.getElementById(\"pano-log\");\n      if (el) {\n        el.textContent += (el.textContent ? \"\\n\" : \"\") + str;\n        el.scrollTop = el.scrollHeight;\n      }\n    }\n  }\n\n  // ----- WebGL2 runtime -----\n  var G = {\n    gl: null, canvas: null, width: 0, height: 0, title: \"Pano 3D\",\n    shaders: [], programs: [], uniforms: [], attribs: [], buffers: [],\n    textures: [], framebuffers: [], renderbuffers: [],\n    currentProgram: null, enabledAttribs: [], errorHooks: false,\n    frames: 0, startMs: 0, lastMs: 0, fps: 0, animating: false,\n    keys: {}, mouseX: 0, mouseY: 0, mouseDX: 0, mouseDY: 0, mouseDown: false, wheelDelta: 0,\n    dragX: 0, dragY: 0, logLine: \"\"\n  };\n\n  function showFatal(msg) {\n    if (typeof console !== \"undefined\") console.error(msg);\n    if (typeof document !== \"undefined\") {\n      var el = document.getElementById(\"pano-error\");\n      if (el) { el.style.display = \"block\"; el.textContent = msg; }\n    }\n  }\n  function hudText(msg) {\n    G.logLine = msg;\n    if (typeof document !== \"undefined\") {\n      var el = document.getElementById(\"pano-status\");\n      if (el) el.textContent = msg;\n    }\n  }\n"); pn_add(_l3675, _r3675); });
  pv_s = ({ PVal _l3676 = pv_s; PVal _r3676 = pn_str("  function updateDataset() {\n    if (typeof document === \"undefined\" || !document.body) return;\n    document.body.dataset.panoFrames = String(G.frames);\n    document.body.dataset.panoTime = ((typeof performance !== \"undefined\" ? performance.now() : Date.now()) / 1000).toFixed(3);\n    document.body.dataset.panoGl = G.gl ? \"ok\" : \"none\";\n    if (G.logLine) document.body.dataset.panoStatus = G.logLine;\n  }\n\n  function installErrorHooks() {\n    if (G.errorHooks || typeof window === \"undefined\") return;\n    G.errorHooks = true;\n    window.addEventListener(\"error\", function (ev) {\n      var detail = ev && ev.error && ev.error.stack ? ev.error.stack : (ev && ev.message ? ev.message : \"unknown runtime error\");\n      showFatal(\"Uncaught error:\\n\" + detail);\n    });\n    window.addEventListener(\"unhandledrejection\", function (ev) {\n      var reason = ev && ev.reason;\n      var detail = reason && reason.stack ? reason.stack : String(reason || \"unhandled promise rejection\");\n      showFatal(\"Unhandled rejection:\\n\" + detail);\n    });\n  }\n  function glInit(title, w, h) {\n    if (typeof document === \"undefined\") return false;\n    installErrorHooks();\n    G.title = String(title);\n    G.width = Math.max(1, Math.floor(num(w)));\n    G.height = Math.max(1, Math.floor(num(h)));\n    document.title = G.title;\n    if (document.body) document.body.style.cssText = \"margin:0;overflow:hidden;background:#0b0e14;color:#dbe4f0;font-family:ui-monospace,Menlo,Consolas,monospace;\";\n    var old = document.getElementById(\"pano-canvas\");\n    if (old) old.remove();\n    var canvas = document.createElement(\"canvas\");\n    canvas.id = \"pano-canvas\";\n    canvas.width = G.width;\n    canvas.height = G.height;\n    canvas.style.cssText = \"display:block;width:100vw;height:100vh;object-fit:contain;background:#0b0e14;touch-action:none;\";\n    document.body.appendChild(canvas);\n    G.canvas = canvas;\n    var hud = document.getElementById(\"pano-hud\");\n    if (!hud) {\n      hud = document.createElement(\"div\");\n      hud.id = \"pano-hud\";\n      hud.style.cssText = \"position:fixed;left:12px;bottom:10px;font-size:12px;line-height:1.45;color:#dbe4f0;background:rgba(11,14,20,0.62);padding:8px 11px;border:1px solid rgba(219,228,240,0.18);border-radius:7px;pointer-events:none;white-space:pre;\";\n      hud.innerHTML = \"<b id=\\\"pano-title\\\"></b>\\n<span id=\\\"pano-status\\\"></span>\";\n      document.body.appendChild(hud);\n    }\n    var titleEl = document.getElementById(\"pano-title\");\n    if (titleEl) titleEl.textContent = G.title;\n    var err = document.getElementById(\"pano-error\");\n    if (!err) {\n      err = document.createElement(\"pre\");\n      err.id = \"pano-error\";\n      err.style.cssText = \"display:none;position:fixed;top:8px;left:8px;right:8px;max-height:40vh;overflow:auto;background:#3b0d0d;color:#ffd7d7;padding:10px;font-size:12px;z-index:10;white-space:pre-wrap;\";\n      document.body.appendChild(err);\n    }\n    var log = document.getElementById(\"pano-log\");\n    if (!log) {\n      log = document.createElement(\"pre\");\n      log.id = \"pano-log\";\n      log.style.cssText = \"display:none;\";\n      document.body.appendChild(log);\n    }\n    var gl = canvas.getContext(\"webgl2\", { antialias: true, alpha: false, powerPreference: \"high-performance\" });\n    if (!gl) {\n      showFatal(\"WebGL2 is not available in this browser/environment.\");\n      updateDataset();\n      return false;\n    }\n    G.gl = gl;\n"); pn_add(_l3676, _r3676); });
  pv_s = ({ PVal _l3677 = pv_s; PVal _r3677 = pn_str("    G.shaders = []; G.programs = []; G.uniforms = []; G.attribs = []; G.buffers = [];\n    G.textures = []; G.framebuffers = []; G.renderbuffers = [];\n    G.currentProgram = null;\n    G.enabledAttribs = [];\n    gl.viewport(0, 0, G.width, G.height);\n    window.addEventListener(\"keydown\", function (ev) {\n      G.keys[String(ev.key).toLowerCase()] = true;\n      if ([\"ArrowUp\", \"ArrowDown\", \"ArrowLeft\", \"ArrowRight\", \" \"].indexOf(ev.key) >= 0) ev.preventDefault();\n    });\n    window.addEventListener(\"keyup\", function (ev) { G.keys[String(ev.key).toLowerCase()] = false; });\n    window.addEventListener(\"blur\", function () { G.keys = {}; G.mouseDown = false; });\n    canvas.addEventListener(\"pointerdown\", function (ev) {\n      G.mouseDown = true; G.mouseX = ev.clientX; G.mouseY = ev.clientY; G.dragX = ev.clientX; G.dragY = ev.clientY;\n      if (canvas.setPointerCapture) { try { canvas.setPointerCapture(ev.pointerId); } catch (e) {} }\n    });\n    window.addEventListener(\"pointerup\", function () { G.mouseDown = false; });\n    window.addEventListener(\"pointermove\", function (ev) {\n      var rect = canvas.getBoundingClientRect();\n      G.mouseX = ev.clientX - rect.left;\n      G.mouseY = ev.clientY - rect.top;\n      if (G.mouseDown) { G.mouseDX += ev.clientX - G.dragX; G.mouseDY += ev.clientY - G.dragY; }\n      G.dragX = ev.clientX; G.dragY = ev.clientY;\n    });\n    canvas.addEventListener(\"wheel\", function (ev) { G.wheelDelta += ev.deltaY; ev.preventDefault(); }, { passive: false });\n    G.startMs = (typeof performance !== \"undefined\" ? performance.now() : Date.now());\n    G.lastMs = G.startMs;\n    updateDataset();\n    return true;\n  }\n  function glShader(type, src) {\n    var gl = G.gl; if (!gl) return -1;\n    var sh = gl.createShader(num(type));\n    gl.shaderSource(sh, String(src));\n    gl.compileShader(sh);\n    if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) {\n      var info = gl.getShaderInfoLog(sh) || \"unknown shader compile error\";\n      gl.deleteShader(sh);\n      showFatal(\"Shader compile error:\\n\" + info);\n      throw new Error(\"shader compile error: \" + info);\n    }\n    G.shaders.push(sh);\n    return G.shaders.length - 1;\n  }\n  function glProgram(vsId, fsId) {\n    var gl = G.gl; if (!gl) return -1;\n    var vs = G.shaders[num(vsId)];\n    var fs = G.shaders[num(fsId)];\n    if (!vs || !fs) {\n      showFatal(\"Program link error:\\ninvalid shader handle (\" + vsId + \", \" + fsId + \")\");\n      throw new Error(\"program link error: invalid shader handle\");\n    }\n    var p = gl.createProgram();\n    gl.attachShader(p, vs);\n    gl.attachShader(p, fs);\n    gl.linkProgram(p);\n    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) {\n      var info = gl.getProgramInfoLog(p) || \"unknown program link error\";\n      gl.deleteProgram(p);\n      showFatal(\"Program link error:\\n\" + info);\n      throw new Error(\"program link error: \" + info);\n    }\n    G.programs.push(p);\n    return G.programs.length - 1;\n  }\n  function glUseProgram(progId) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(progId);\n    var p = idx >= 0 && idx < G.programs.length ? G.programs[idx] : null;\n    if (!p) return null;\n    if (G.currentProgram !== null && G.currentProgram !== p) {\n      for (var i = 0; i < G.enabledAttribs.length; i++) {\n        gl.disableVertexAttribArray(G.enabledAttribs[i]);\n      }\n      G.enabledAttribs = [];\n    }\n    gl.useProgram(p);\n    G.currentProgram = p;\n    return null;\n  }\n  function glUniformLoc(progId, name) {\n"); pn_add(_l3677, _r3677); });
  pv_s = ({ PVal _l3678 = pv_s; PVal _r3678 = pn_str("    var gl = G.gl; if (!gl) return -1;\n    var p = G.programs[num(progId)];\n    if (!p) return -1;\n    G.uniforms.push(gl.getUniformLocation(p, String(name)));\n    return G.uniforms.length - 1;\n  }\n  function glAttribLoc(progId, name) {\n    var gl = G.gl; if (!gl) return -1;\n    var p = G.programs[num(progId)];\n    if (!p) return -1;\n    G.attribs.push(gl.getAttribLocation(p, String(name)));\n    return G.attribs.length - 1;\n  }\n  function glBufferWithUsage(data, usage) {\n    var gl = G.gl; if (!gl) return -1;\n    var buf = gl.createBuffer();\n    var arr = new Float32Array(data.map(num));\n    gl.bindBuffer(gl.ARRAY_BUFFER, buf);\n    gl.bufferData(gl.ARRAY_BUFFER, arr, usage);\n    G.buffers.push({ buf: buf, kind: \"array\", usage: usage, byteLen: arr.byteLength });\n    return G.buffers.length - 1;\n  }\n  function glBuffer(data) {\n    var gl = G.gl; if (!gl) return -1;\n    return glBufferWithUsage(data, gl.STATIC_DRAW);\n  }\n  function glBufferDynamic(data) {\n    var gl = G.gl; if (!gl) return -1;\n    return glBufferWithUsage(data, gl.DYNAMIC_DRAW);\n  }\n  function glBufferUpdate(id, data) {\n    var gl = G.gl; if (!gl) return null;\n    var b = G.buffers[num(id)];\n    if (!b || b.kind !== \"array\") return null;\n    var arr = new Float32Array(data.map(num));\n    gl.bindBuffer(gl.ARRAY_BUFFER, b.buf);\n    if (arr.byteLength === b.byteLen) {\n      gl.bufferSubData(gl.ARRAY_BUFFER, 0, arr);\n    } else {\n      gl.bufferData(gl.ARRAY_BUFFER, arr, b.usage || gl.DYNAMIC_DRAW);\n      b.byteLen = arr.byteLength;\n    }\n    return null;\n  }\n  function glIndexBuffer(data) {\n    var gl = G.gl; if (!gl) return -1;\n    var buf = gl.createBuffer();\n    var arr = new Uint32Array(data.map(function (x) { return num(x) >>> 0; }));\n    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, buf);\n    gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, arr, gl.STATIC_DRAW);\n    G.buffers.push({ buf: buf, kind: \"element\", usage: gl.STATIC_DRAW, byteLen: arr.byteLength });\n    return G.buffers.length - 1;\n  }\n  function glBindIndex(id) {\n    var gl = G.gl; if (!gl) return null;\n    var b = G.buffers[num(id)];\n    if (b && b.kind === \"element\") gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, b.buf);\n    return null;\n  }\n  function glBindAttrib(locId, bufId, size) {\n    var gl = G.gl; if (!gl) return null;\n    var loc = G.attribs[num(locId)];\n    if (typeof loc !== \"number\" || loc < 0) return null;\n    var b = G.buffers[num(bufId)];\n    if (!b || b.kind !== \"array\") return null;\n    gl.bindBuffer(gl.ARRAY_BUFFER, b.buf);\n    gl.enableVertexAttribArray(loc);\n    if (G.enabledAttribs.indexOf(loc) < 0) G.enabledAttribs.push(loc);\n    gl.vertexAttribPointer(loc, Math.max(1, num(size)), gl.FLOAT, false, 0, 0);\n    return null;\n  }\n  function glDisableAttrib(locId) {\n    var gl = G.gl; if (!gl) return null;\n    var loc = G.attribs[num(locId)];\n    if (typeof loc !== \"number\" || loc < 0) return null;\n    gl.disableVertexAttribArray(loc);\n    var pos = G.enabledAttribs.indexOf(loc);\n    if (pos >= 0) G.enabledAttribs.splice(pos, 1);\n    return null;\n  }\n  function glDeleteBuffer(id) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(id);\n    var b = idx >= 0 && idx < G.buffers.length ? G.buffers[idx] : null;\n    if (b && b.buf) { gl.deleteBuffer(b.buf); G.buffers[idx] = null; }\n    return null;\n  }\n  function glTextureRgba(w, h, pixels) {\n    var gl = G.gl; if (!gl) return -1;\n    var tw = Math.max(1, Math.floor(num(w)));\n    var th = Math.max(1, Math.floor(num(h)));\n    var tex = gl.createTexture();\n"); pn_add(_l3678, _r3678); });
  pv_s = ({ PVal _l3679 = pv_s; PVal _r3679 = pn_str("    gl.bindTexture(gl.TEXTURE_2D, tex);\n    var data = new Uint8Array(tw * th * 4);\n    if (Array.isArray(pixels)) {\n      var lim = Math.min(data.length, pixels.length);\n      for (var i = 0; i < lim; i++) {\n        var v = num(pixels[i]);\n        data[i] = v < 0 ? 0 : (v > 255 ? 255 : Math.floor(v));\n      }\n    }\n    gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1);\n    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, tw, th, 0, gl.RGBA, gl.UNSIGNED_BYTE, data);\n    gl.generateMipmap(gl.TEXTURE_2D);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.REPEAT);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.REPEAT);\n    G.textures.push({ tex: tex, width: tw, height: th });\n    return G.textures.length - 1;\n  }\n  function glTextureEmpty(w, h) {\n    var gl = G.gl; if (!gl) return -1;\n    var tw = Math.max(1, Math.floor(num(w)));\n    var th = Math.max(1, Math.floor(num(h)));\n    var tex = gl.createTexture();\n    gl.bindTexture(gl.TEXTURE_2D, tex);\n    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, tw, th, 0, gl.RGBA, gl.UNSIGNED_BYTE, null);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);\n    G.textures.push({ tex: tex, width: tw, height: th });\n    return G.textures.length - 1;\n  }\n  function glTextureParams(texId, minF, magF, wrapS, wrapT) {\n    var gl = G.gl; if (!gl) return null;\n    var t = G.textures[num(texId)];\n    if (!t || !t.tex) return null;\n    gl.bindTexture(gl.TEXTURE_2D, t.tex);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, num(minF));\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, num(magF));\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, num(wrapS));\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, num(wrapT));\n    return null;\n  }\n  function glBindTexture(texId, unit) {\n    var gl = G.gl; if (!gl) return null;\n    var u = Math.max(0, Math.floor(num(unit)));\n    gl.activeTexture(gl.TEXTURE0 + u);\n    var idx = num(texId);\n    var t = idx >= 0 && idx < G.textures.length ? G.textures[idx] : null;\n    gl.bindTexture(gl.TEXTURE_2D, t && t.tex ? t.tex : null);\n    return null;\n  }\n  function glDeleteTexture(texId) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(texId);\n    var t = idx >= 0 && idx < G.textures.length ? G.textures[idx] : null;\n    if (t && t.tex) { gl.deleteTexture(t.tex); G.textures[idx] = null; }\n    return null;\n  }\n  function glFramebuffer(texId) {\n    var gl = G.gl; if (!gl) return -1;\n    var t = G.textures[num(texId)];\n    if (!t || !t.tex) return -1;\n    var fb = gl.createFramebuffer();\n    gl.bindFramebuffer(gl.FRAMEBUFFER, fb);\n    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, t.tex, 0);\n    var rb = gl.createRenderbuffer();\n    gl.bindRenderbuffer(gl.RENDERBUFFER, rb);\n    gl.renderbufferStorage(gl.RENDERBUFFER, gl.DEPTH_COMPONENT24, t.width, t.height);\n    gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.RENDERBUFFER, rb);\n    var status = gl.checkFramebufferStatus(gl.FRAMEBUFFER);\n    gl.bindFramebuffer(gl.FRAMEBUFFER, null);\n    if (status !== gl.FRAMEBUFFER_COMPLETE) {\n      gl.deleteFramebuffer(fb);\n      gl.deleteRenderbuffer(rb);\n"); pn_add(_l3679, _r3679); });
  pv_s = ({ PVal _l3680 = pv_s; PVal _r3680 = pn_str("      return -1;\n    }\n    G.renderbuffers.push(rb);\n    G.framebuffers.push({ fb: fb, rb: rb, width: t.width, height: t.height });\n    return G.framebuffers.length - 1;\n  }\n  function glBindFramebuffer(fbId) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(fbId);\n    if (idx < 0) {\n      gl.bindFramebuffer(gl.FRAMEBUFFER, null);\n      gl.viewport(0, 0, G.width, G.height);\n      return null;\n    }\n    var f = idx < G.framebuffers.length ? G.framebuffers[idx] : null;\n    if (!f || !f.fb) return null;\n    gl.bindFramebuffer(gl.FRAMEBUFFER, f.fb);\n    gl.viewport(0, 0, f.width, f.height);\n    return null;\n  }\n  function glReadPixel(x, y) {\n    var gl = G.gl; if (!gl) return [0, 0, 0, 0];\n    var out = new Uint8Array(4);\n    gl.readPixels(Math.floor(num(x)), Math.floor(num(y)), 1, 1, gl.RGBA, gl.UNSIGNED_BYTE, out);\n    return [out[0], out[1], out[2], out[3]];\n  }\n  function loc(id) { return G.uniforms[num(id)]; }\n  function glAnimate(name) {\n    if (G.animating) return null;\n    var fnName = \"pf_\" + String(name);\n    var fn = typeof globalThis !== \"undefined\" ? globalThis[fnName] : undefined;\n    if (typeof fn !== \"function\") {\n      showFatal(\"webgl_animate: function not found: \" + String(name));\n      throw new Error(\"webgl_animate: function not found: \" + String(name));\n    }\n    G.animating = true;\n    G.startMs = (typeof performance !== \"undefined\" ? performance.now() : Date.now());\n    G.lastMs = G.startMs;\n    function tick(ms) {\n      if (!G.animating) return;\n      var t = (ms - G.startMs) / 1000.0;\n      var dt = (ms - G.lastMs) / 1000.0;\n      if (dt > 0.1) dt = 0.1;\n      if (dt > 0) {\n        var instFps = 1.0 / dt;\n        G.fps = G.fps <= 0 ? instFps : (G.fps * 0.9 + instFps * 0.1);\n      }\n      G.lastMs = ms;\n      G.frames++;\n      try {\n        fn(t, dt);\n      } catch (err) {\n        G.animating = false;\n        showFatal(\"Runtime error in frame \" + G.frames + \":\\n\" + (err && err.stack ? err.stack : String(err)));\n        return;\n      }\n      G.mouseDX = 0; G.mouseDY = 0; G.wheelDelta = 0;\n      updateDataset();\n      if (typeof requestAnimationFrame === \"function\") requestAnimationFrame(tick);\n    }\n    if (typeof requestAnimationFrame === \"function\") requestAnimationFrame(tick);\n    return null;\n  }\n  function glCall(name, args) {\n    var gl = G.gl;\n    if (name === \"webgl_init\") return glInit(args[0], args[1], args[2]);\n    if (name === \"webgl_canvas_width\") return G.width;\n    if (name === \"webgl_canvas_height\") return G.height;\n    if (name === \"webgl_set_title\") { G.title = String(args[0]); if (typeof document !== \"undefined\") document.title = G.title; var el = document.getElementById(\"pano-title\"); if (el) el.textContent = G.title; updateDataset(); return null; }\n    if (name === \"webgl_log\") { hudText(String(args[0])); return null; }\n    if (name === \"webgl_elapsed\") { return ((typeof performance !== \"undefined\" ? performance.now() : Date.now()) - G.startMs) / 1000.0; }\n    if (name === \"webgl_fps\") return G.fps;\n    if (name === \"webgl_animate\") return glAnimate(args[0]);\n    if (name === \"webgl_key_down\") return !!G.keys[String(args[0]).toLowerCase()];\n    if (name === \"webgl_mouse_down\") return G.mouseDown;\n    if (name === \"webgl_mouse_x\") return G.mouseX;\n    if (name === \"webgl_mouse_y\") return G.mouseY;\n    if (name === \"webgl_mouse_dx\") return G.mouseDX;\n    if (name === \"webgl_mouse_dy\") return G.mouseDY;\n"); pn_add(_l3680, _r3680); });
  pv_s = ({ PVal _l3681 = pv_s; PVal _r3681 = pn_str("    if (name === \"webgl_wheel\") return G.wheelDelta;\n    if (!gl) {\n      if (name === \"webgl_shader\" || name === \"webgl_program\" || name === \"webgl_uniform\" || name === \"webgl_attrib\" || name === \"webgl_buffer\" || name === \"webgl_buffer_dynamic\" || name === \"webgl_index_buffer\" || name === \"webgl_texture_rgba\" || name === \"webgl_texture_empty\" || name === \"webgl_framebuffer\") return -1;\n      if (name === \"webgl_read_pixel\") return [0, 0, 0, 0];\n      if (name === \"webgl_gl_error\") return -1;\n      return null;\n    }\n    if (name === \"webgl_viewport\") { G.width = Math.floor(num(args[0])); G.height = Math.floor(num(args[1])); if (G.canvas) { G.canvas.width = G.width; G.canvas.height = G.height; } gl.viewport(0, 0, G.width, G.height); return null; }\n    if (name === \"webgl_viewport_auto\") {\n      var dpr = Math.min((typeof devicePixelRatio !== \"undefined\" ? devicePixelRatio : 1), 2);\n      var cw = Math.max(1, Math.floor(window.innerWidth * dpr));\n      var ch = Math.max(1, Math.floor(window.innerHeight * dpr));\n      G.width = cw; G.height = ch;\n      if (G.canvas) { G.canvas.width = cw; G.canvas.height = ch; G.canvas.style.objectFit = \"fill\"; }\n      gl.viewport(0, 0, cw, ch);\n      return null;\n    }\n    if (name === \"webgl_fullscreen\") {\n      if (document.documentElement.requestFullscreen) document.documentElement.requestFullscreen().catch(function () {});\n      return null;\n    }\n    if (name === \"webgl_clear_color\") { gl.clearColor(num(args[0]), num(args[1]), num(args[2]), num(args[3])); return null; }\n    if (name === \"webgl_clear_depth\") { gl.clearDepth(num(args[0])); return null; }\n    if (name === \"webgl_clear\") { gl.clear(num(args[0])); return null; }\n    if (name === \"webgl_enable\") { gl.enable(num(args[0])); return null; }\n    if (name === \"webgl_disable\") { gl.disable(num(args[0])); return null; }\n    if (name === \"webgl_blend_func\") { gl.blendFunc(num(args[0]), num(args[1])); return null; }\n    if (name === \"webgl_blend_func_separate\") { gl.blendFuncSeparate(num(args[0]), num(args[1]), num(args[2]), num(args[3])); return null; }\n    if (name === \"webgl_depth_mask\") { gl.depthMask(truthy(args[0])); return null; }\n    if (name === \"webgl_color_mask\") { gl.colorMask(truthy(args[0]), truthy(args[1]), truthy(args[2]), truthy(args[3])); return null; }\n    if (name === \"webgl_depth_func\") { gl.depthFunc(num(args[0])); return null; }\n    if (name === \"webgl_cull_face\") { gl.cullFace(num(args[0])); return null; }\n    if (name === \"webgl_front_face\") { gl.frontFace(num(args[0])); return null; }\n    if (name === \"webgl_line_width\") { gl.lineWidth(num(args[0])); return null; }\n    if (name === \"webgl_gl_error\") return gl.getError();\n    if (name === \"webgl_shader\") return glShader(args[0], args[1]);\n    if (name === \"webgl_program\") return glProgram(args[0], args[1]);\n    if (name === \"webgl_use_program\") return glUseProgram(args[0]);\n    if (name === \"webgl_uniform\") return glUniformLoc(args[0], args[1]);\n    if (name === \"webgl_attrib\") return glAttribLoc(args[0], args[1]);\n    if (name === \"webgl_uniform1i\") { gl.uniform1i(loc(args[0]), num(args[1]) | 0); return null; }\n    if (name === \"webgl_uniform1f\") { gl.uniform1f(loc(args[0]), num(args[1])); return null; }\n    if (name === \"webgl_uniform2f\") { gl.uniform2f(loc(args[0]), num(args[1]), num(args[2])); return null; }\n    if (name === \"webgl_uniform3f\") { gl.uniform3f(loc(args[0]), num(args[1]), num(args[2]), num(args[3])); return null; }\n"); pn_add(_l3681, _r3681); });
  pv_s = ({ PVal _l3682 = pv_s; PVal _r3682 = pn_str("    if (name === \"webgl_uniform4f\") { gl.uniform4f(loc(args[0]), num(args[1]), num(args[2]), num(args[3]), num(args[4])); return null; }\n    if (name === \"webgl_uniform_matrix4\") { gl.uniformMatrix4fv(loc(args[0]), false, new Float32Array(args[1].map(num))); return null; }\n    if (name === \"webgl_buffer\") return glBuffer(args[0]);\n    if (name === \"webgl_buffer_dynamic\") return glBufferDynamic(args[0]);\n    if (name === \"webgl_buffer_update\") return glBufferUpdate(args[0], args[1]);\n    if (name === \"webgl_index_buffer\") return glIndexBuffer(args[0]);\n    if (name === \"webgl_bind_index_buffer\") return glBindIndex(args[0]);\n    if (name === \"webgl_bind_attrib\") return glBindAttrib(args[0], args[1], args[2]);\n    if (name === \"webgl_disable_attrib\") return glDisableAttrib(args[0]);\n    if (name === \"webgl_delete_buffer\") return glDeleteBuffer(args[0]);\n    if (name === \"webgl_texture_rgba\") return glTextureRgba(args[0], args[1], args[2]);\n    if (name === \"webgl_texture_empty\") return glTextureEmpty(args[0], args[1]);\n    if (name === \"webgl_texture_params\") return glTextureParams(args[0], args[1], args[2], args[3], args[4]);\n    if (name === \"webgl_bind_texture\") return glBindTexture(args[0], args[1]);\n    if (name === \"webgl_delete_texture\") return glDeleteTexture(args[0]);\n    if (name === \"webgl_framebuffer\") return glFramebuffer(args[0]);\n    if (name === \"webgl_bind_framebuffer\") return glBindFramebuffer(args[0]);\n    if (name === \"webgl_read_pixel\") return glReadPixel(args[0], args[1]);\n    if (name === \"webgl_scissor\") { gl.scissor(Math.floor(num(args[0])), Math.floor(num(args[1])), Math.max(0, Math.floor(num(args[2]))), Math.max(0, Math.floor(num(args[3])))); return null; }\n    if (name === \"webgl_draw_arrays\") { gl.drawArrays(num(args[0]), num(args[1]), num(args[2])); return null; }\n    if (name === \"webgl_draw_elements\") { gl.drawElements(num(args[0]), num(args[1]), gl.UNSIGNED_INT, 0); return null; }\n    throw new Error(\"unknown webgl builtin: \" + name);\n  }\n\n  // ----- Generic builtins -----\n  function call(name, args) {\n    if (name.indexOf(\"webgl_\") === 0) return glCall(name, args);\n    switch (name) {\n      case \"print\": print(args); return null;\n      case \"len\": return len(args[0]);\n      case \"str\": return fmt(args[0]);\n      case \"int\": if (args.length > 1) return parseInt(String(args[0]), num(args[1])) | 0; return Math.trunc(num(args[0]));\n      case \"float\": return num(args[0]);\n      case \"bool\": return truthy(args[0]);\n      case \"abs\": return Math.abs(num(args[0]));\n      case \"min\": { var m = args[0]; for (var i = 1; i < args.length; i++) if (cmp(args[i], m) < 0) m = args[i]; return m; }\n      case \"max\": { var mx = args[0]; for (var j = 1; j < args.length; j++) if (cmp(args[j], mx) > 0) mx = args[j]; return mx; }\n      case \"sum\": { var s = 0; for (var k = 0; k < args[0].length; k++) s = add(s, args[0][k]); return s; }\n      case \"range\": return range(args);\n      case \"type_of\":\n        if (args[0] === null || args[0] === undefined) return \"null\";\n        if (typeof args[0] === \"boolean\") return \"bool\";\n        if (typeof args[0] === \"number\") return Number.isInteger(args[0]) ? \"int\" : \"float\";\n        if (typeof args[0] === \"string\") return \"string\";\n        if (Array.isArray(args[0])) return \"array\";\n        if (typeof args[0] === \"object\") return \"dict\";\n        return \"null\";\n"); pn_add(_l3682, _r3682); });
  pv_s = ({ PVal _l3683 = pv_s; PVal _r3683 = pn_str("      case \"ord\": { var st = String(args[0]); return st.length > 0 ? st.codePointAt(0) : 0; }\n      case \"chr\": return String.fromCodePoint(num(args[0]));\n      case \"utf8_bytes\": return utf8Bytes(args[0]);\n      case \"utf8_string\": return utf8String(args[0]);\n      case \"substring\": {\n        var ss = String(args[0]); var a = Math.max(0, num(args[1])); var b = Math.min(ss.length, num(args[2]));\n        return b > a ? ss.slice(a, b) : \"\";\n      }\n      case \"starts_with\": return String(args[0]).startsWith(String(args[1]));\n      case \"ends_with\": return String(args[0]).endsWith(String(args[1]));\n      case \"index_of\": {\n        var hay = String(args[0]); var needle = String(args[1]);\n        var from = args.length > 2 ? num(args[2]) : 0;\n        var pos = hay.indexOf(needle, from);\n        return pos;\n      }\n      case \"trim\": return String(args[0]).trim();\n      case \"lower\": return String(args[0]).toLowerCase();\n      case \"upper\": return String(args[0]).toUpperCase();\n      case \"replace\":\n        if (args.length >= 4 && num(args[3]) === 1) return String(args[0]).replace(String(args[1]), String(args[2]));\n        return String(args[0]).split(String(args[1])).join(String(args[2]));\n      case \"split\": {\n        if (args.length < 2) {\n          var ss2 = String(args[0]).trim(); return ss2 === \"\" ? [] : ss2.split(/\\s+/);\n        }\n        return String(args[0]).split(String(args[1]));\n      }\n      case \"join\": return args[0].map(fmt).join(String(args[1]));\n      case \"sqrt\": return Math.sqrt(num(args[0]));\n      case \"sin\": return Math.sin(num(args[0]));\n      case \"cos\": return Math.cos(num(args[0]));\n      case \"tan\": return Math.tan(num(args[0]));\n      case \"asin\": return Math.asin(num(args[0]));\n      case \"acos\": return Math.acos(num(args[0]));\n      case \"atan\": return Math.atan(num(args[0]));\n      case \"atan2\": return Math.atan2(num(args[0]), num(args[1]));\n      case \"pow\": return Math.pow(num(args[0]), num(args[1]));\n      case \"floor\": return Math.floor(num(args[0]));\n      case \"ceil\": return Math.ceil(num(args[0]));\n      case \"round\": return Math.round(num(args[0]));\n      case \"exp\": return Math.exp(num(args[0]));\n      case \"log\": return Math.log(num(args[0]));\n      case \"now\": return (typeof performance !== \"undefined\" ? performance.now() : Date.now()) / 1000.0;\n      case \"getpid\": return 1;\n      case \"exit\": if (typeof console !== \"undefined\") console.warn(\"Pano program exited with code \" + num(args[0] || 0)); return null;\n      case \"bit_and\": return num(args[0]) & num(args[1]);\n      case \"bit_or\": return num(args[0]) | num(args[1]);\n      case \"bit_xor\": return num(args[0]) ^ num(args[1]);\n      case \"bit_not\": return ~num(args[0]);\n      case \"bit_shl\": return num(args[0]) << num(args[1]);\n      case \"bit_shr\": return num(args[0]) >> num(args[1]);\n      default: throw new Error(\"unsupported Pano builtin in JS backend: \" + name);\n    }\n  }\n\n  var api = {\n    debug: function () { return {frames:G.frames, fps:G.fps, animating:G.animating, cw:G.width, ch:G.height, programs:G.programs.length, textures:G.textures.length, buffers:G.buffers.length, glErr:G.gl ? G.gl.getError() : -1}; },\n    fmt: fmt, truthy: truthy, deepEq: deepEq, num: num,\n    add: add, sub: sub, mul: mul, div: div, fdiv: fdiv, idiv: idiv, mod: mod, cmp: cmp,\n    get: get, set: set, field: field, makeDict: makeDict,\n    iterable: iterable, range: range, method: method, len: len,\n"); pn_add(_l3683, _r3683); });
  pv_s = ({ PVal _l3684 = pv_s; PVal _r3684 = pn_str("    utf8Bytes: utf8Bytes, utf8String: utf8String, print: print,\n    call: call, gl: G\n  };\n  if (typeof globalThis !== \"undefined\") globalThis.__pano = api;\n  if (typeof module !== \"undefined\" && module.exports) module.exports = api;\n})();\n"); pn_add(_l3684, _r3684); });
  { PVal _rv = pv_s; return _rv; }
  return pn_null();
}

static PVal pf_js_hex4(PVal pv_n) {
  PVal pv_hex = pn_str("0123456789abcdef");
  { PVal _rv = ({ PVal _l3685 = ({ PVal _l3686 = ({ PVal _l3687 = ({ PVal _l3688 = pn_str(""); PVal _r3688 = pn_get(pv_hex, ({ PVal _l3689 = pv_n; PVal _r3689 = pn_int(4096LL); pn_fdiv(_l3689, _r3689); })); pn_add(_l3688, _r3688); }); PVal _r3687 = pn_get(pv_hex, ({ PVal _l3690 = ({ PVal _l3691 = pv_n; PVal _r3691 = pn_int(256LL); pn_fdiv(_l3691, _r3691); }); PVal _r3690 = pn_int(16LL); pn_mod(_l3690, _r3690); })); pn_add(_l3687, _r3687); }); PVal _r3686 = pn_get(pv_hex, ({ PVal _l3692 = ({ PVal _l3693 = pv_n; PVal _r3693 = pn_int(16LL); pn_fdiv(_l3693, _r3693); }); PVal _r3692 = pn_int(16LL); pn_mod(_l3692, _r3692); })); pn_add(_l3686, _r3686); }); PVal _r3685 = pn_get(pv_hex, ({ PVal _l3694 = pv_n; PVal _r3694 = pn_int(16LL); pn_mod(_l3694, _r3694); })); pn_add(_l3685, _r3685); }); return _rv; }
  return pn_null();
}

static PVal pf_js_u_escape(PVal pv_cp) {
  if (pn_truthy(({ PVal _l3695 = pv_cp; PVal _r3695 = pn_int(65536LL); pn_bool(pn_cmp(_l3695, _r3695) < 0); }))) {
    { PVal _rv = ({ PVal _l3696 = pn_str("\\u"); PVal _r3696 = pf_js_hex4(pv_cp); pn_add(_l3696, _r3696); }); return _rv; }
  }
  PVal pv_v = ({ PVal _l3697 = pv_cp; PVal _r3697 = pn_int(65536LL); pn_sub(_l3697, _r3697); });
  { PVal _rv = ({ PVal _l3698 = ({ PVal _l3699 = ({ PVal _l3700 = pn_str("\\u"); PVal _r3700 = pf_js_hex4(({ PVal _l3701 = pn_int(55296LL); PVal _r3701 = ({ PVal _l3702 = pv_v; PVal _r3702 = pn_int(1024LL); pn_fdiv(_l3702, _r3702); }); pn_add(_l3701, _r3701); })); pn_add(_l3700, _r3700); }); PVal _r3699 = pn_str("\\u"); pn_add(_l3699, _r3699); }); PVal _r3698 = pf_js_hex4(({ PVal _l3703 = pn_int(56320LL); PVal _r3703 = ({ PVal _l3704 = pv_v; PVal _r3704 = pn_int(1024LL); pn_mod(_l3704, _r3704); }); pn_add(_l3703, _r3703); })); pn_add(_l3698, _r3698); }); return _rv; }
  return pn_null();
}

static PVal pf_js_str_escape(PVal pv_text) {
  PVal pv_raw = pn_utf8_bytes(pv_text);
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  PVal pv_n = pn_len(pv_raw);
  while (pn_truthy(({ PVal _l3705 = pv_i; PVal _r3705 = pv_n; pn_bool(pn_cmp(_l3705, _r3705) < 0); }))) {
    PVal pv_b = pn_get(pv_raw, pv_i);
    if (pn_truthy(({ PVal _l3706 = pv_b; PVal _r3706 = pn_int(92LL); pn_bool(pn_eq(_l3706, _r3706)); }))) {
      pv_out = ({ PVal _l3707 = pv_out; PVal _r3707 = pn_str("\\\\"); pn_add(_l3707, _r3707); });
    } else {
      if (pn_truthy(({ PVal _l3708 = pv_b; PVal _r3708 = pn_int(34LL); pn_bool(pn_eq(_l3708, _r3708)); }))) {
        pv_out = ({ PVal _l3709 = pv_out; PVal _r3709 = pn_str("\\\""); pn_add(_l3709, _r3709); });
      } else {
        if (pn_truthy(({ PVal _l3710 = pv_b; PVal _r3710 = pn_int(10LL); pn_bool(pn_eq(_l3710, _r3710)); }))) {
          pv_out = ({ PVal _l3711 = pv_out; PVal _r3711 = pn_str("\\n"); pn_add(_l3711, _r3711); });
        } else {
          if (pn_truthy(({ PVal _l3712 = pv_b; PVal _r3712 = pn_int(13LL); pn_bool(pn_eq(_l3712, _r3712)); }))) {
            pv_out = ({ PVal _l3713 = pv_out; PVal _r3713 = pn_str("\\r"); pn_add(_l3713, _r3713); });
          } else {
            if (pn_truthy(({ PVal _l3714 = pv_b; PVal _r3714 = pn_int(9LL); pn_bool(pn_eq(_l3714, _r3714)); }))) {
              pv_out = ({ PVal _l3715 = pv_out; PVal _r3715 = pn_str("\\t"); pn_add(_l3715, _r3715); });
            } else {
              if (pn_truthy(({ PVal _l3716 = pv_b; PVal _r3716 = pn_int(0LL); pn_bool(pn_eq(_l3716, _r3716)); }))) {
                pv_out = ({ PVal _l3717 = pv_out; PVal _r3717 = pn_str("\\0"); pn_add(_l3717, _r3717); });
              } else {
                if (pn_truthy(({ PVal _a3718 = ({ PVal _a3719 = ({ PVal _l3720 = pv_b; PVal _r3720 = pn_int(60LL); pn_bool(pn_eq(_l3720, _r3720)); }); pn_truthy(_a3719) ? (({ PVal _l3721 = ({ PVal _l3722 = pv_i; PVal _r3722 = pn_int(1LL); pn_add(_l3722, _r3722); }); PVal _r3721 = pv_n; pn_bool(pn_cmp(_l3721, _r3721) < 0); })) : _a3719; }); pn_truthy(_a3718) ? (({ PVal _o3723 = ({ PVal _l3724 = pn_get(pv_raw, ({ PVal _l3725 = pv_i; PVal _r3725 = pn_int(1LL); pn_add(_l3725, _r3725); })); PVal _r3724 = pn_int(47LL); pn_bool(pn_eq(_l3724, _r3724)); }); pn_truthy(_o3723) ? _o3723 : (({ PVal _l3726 = pn_get(pv_raw, ({ PVal _l3727 = pv_i; PVal _r3727 = pn_int(1LL); pn_add(_l3727, _r3727); })); PVal _r3726 = pn_int(33LL); pn_bool(pn_eq(_l3726, _r3726)); })); })) : _a3718; }))) {
                  pv_out = ({ PVal _l3728 = pv_out; PVal _r3728 = pn_str("\\u003c"); pn_add(_l3728, _r3728); });
                } else {
                  if (pn_truthy(({ PVal _a3729 = ({ PVal _l3730 = pv_b; PVal _r3730 = pn_int(32LL); pn_bool(pn_cmp(_l3730, _r3730) >= 0); }); pn_truthy(_a3729) ? (({ PVal _l3731 = pv_b; PVal _r3731 = pn_int(126LL); pn_bool(pn_cmp(_l3731, _r3731) <= 0); })) : _a3729; }))) {
                    pv_out = ({ PVal _l3732 = pv_out; PVal _r3732 = pn_chr(pv_b); pn_add(_l3732, _r3732); });
                  } else {
                    if (pn_truthy(({ PVal _a3733 = ({ PVal _a3734 = ({ PVal _l3735 = pv_b; PVal _r3735 = pn_int(194LL); pn_bool(pn_cmp(_l3735, _r3735) >= 0); }); pn_truthy(_a3734) ? (({ PVal _l3736 = pv_b; PVal _r3736 = pn_int(223LL); pn_bool(pn_cmp(_l3736, _r3736) <= 0); })) : _a3734; }); pn_truthy(_a3733) ? (({ PVal _l3737 = ({ PVal _l3738 = pv_i; PVal _r3738 = pn_int(1LL); pn_add(_l3738, _r3738); }); PVal _r3737 = pv_n; pn_bool(pn_cmp(_l3737, _r3737) < 0); })) : _a3733; }))) {
                      PVal pv_cp = ({ PVal _l3739 = ({ PVal _l3740 = ({ PVal _l3741 = pv_b; PVal _r3741 = pn_int(192LL); pn_sub(_l3741, _r3741); }); PVal _r3740 = pn_int(64LL); pn_mul(_l3740, _r3740); }); PVal _r3739 = ({ PVal _l3742 = pn_get(pv_raw, ({ PVal _l3743 = pv_i; PVal _r3743 = pn_int(1LL); pn_add(_l3743, _r3743); })); PVal _r3742 = pn_int(128LL); pn_sub(_l3742, _r3742); }); pn_add(_l3739, _r3739); });
                      pv_out = ({ PVal _l3744 = pv_out; PVal _r3744 = pf_js_u_escape(pv_cp); pn_add(_l3744, _r3744); });
                      pv_i = ({ PVal _l3745 = pv_i; PVal _r3745 = pn_int(1LL); pn_add(_l3745, _r3745); });
                    } else {
                      if (pn_truthy(({ PVal _a3746 = ({ PVal _a3747 = ({ PVal _l3748 = pv_b; PVal _r3748 = pn_int(224LL); pn_bool(pn_cmp(_l3748, _r3748) >= 0); }); pn_truthy(_a3747) ? (({ PVal _l3749 = pv_b; PVal _r3749 = pn_int(239LL); pn_bool(pn_cmp(_l3749, _r3749) <= 0); })) : _a3747; }); pn_truthy(_a3746) ? (({ PVal _l3750 = ({ PVal _l3751 = pv_i; PVal _r3751 = pn_int(2LL); pn_add(_l3751, _r3751); }); PVal _r3750 = pv_n; pn_bool(pn_cmp(_l3750, _r3750) < 0); })) : _a3746; }))) {
                        PVal pv_cp = ({ PVal _l3752 = ({ PVal _l3753 = ({ PVal _l3754 = ({ PVal _l3755 = pv_b; PVal _r3755 = pn_int(224LL); pn_sub(_l3755, _r3755); }); PVal _r3754 = pn_int(4096LL); pn_mul(_l3754, _r3754); }); PVal _r3753 = ({ PVal _l3756 = ({ PVal _l3757 = pn_get(pv_raw, ({ PVal _l3758 = pv_i; PVal _r3758 = pn_int(1LL); pn_add(_l3758, _r3758); })); PVal _r3757 = pn_int(128LL); pn_sub(_l3757, _r3757); }); PVal _r3756 = pn_int(64LL); pn_mul(_l3756, _r3756); }); pn_add(_l3753, _r3753); }); PVal _r3752 = ({ PVal _l3759 = pn_get(pv_raw, ({ PVal _l3760 = pv_i; PVal _r3760 = pn_int(2LL); pn_add(_l3760, _r3760); })); PVal _r3759 = pn_int(128LL); pn_sub(_l3759, _r3759); }); pn_add(_l3752, _r3752); });
                        pv_out = ({ PVal _l3761 = pv_out; PVal _r3761 = pf_js_u_escape(pv_cp); pn_add(_l3761, _r3761); });
                        pv_i = ({ PVal _l3762 = pv_i; PVal _r3762 = pn_int(2LL); pn_add(_l3762, _r3762); });
                      } else {
                        if (pn_truthy(({ PVal _a3763 = ({ PVal _a3764 = ({ PVal _l3765 = pv_b; PVal _r3765 = pn_int(240LL); pn_bool(pn_cmp(_l3765, _r3765) >= 0); }); pn_truthy(_a3764) ? (({ PVal _l3766 = pv_b; PVal _r3766 = pn_int(244LL); pn_bool(pn_cmp(_l3766, _r3766) <= 0); })) : _a3764; }); pn_truthy(_a3763) ? (({ PVal _l3767 = ({ PVal _l3768 = pv_i; PVal _r3768 = pn_int(3LL); pn_add(_l3768, _r3768); }); PVal _r3767 = pv_n; pn_bool(pn_cmp(_l3767, _r3767) < 0); })) : _a3763; }))) {
                          PVal pv_cp = ({ PVal _l3769 = ({ PVal _l3770 = ({ PVal _l3771 = ({ PVal _l3772 = ({ PVal _l3773 = pv_b; PVal _r3773 = pn_int(240LL); pn_sub(_l3773, _r3773); }); PVal _r3772 = pn_int(262144LL); pn_mul(_l3772, _r3772); }); PVal _r3771 = ({ PVal _l3774 = ({ PVal _l3775 = pn_get(pv_raw, ({ PVal _l3776 = pv_i; PVal _r3776 = pn_int(1LL); pn_add(_l3776, _r3776); })); PVal _r3775 = pn_int(128LL); pn_sub(_l3775, _r3775); }); PVal _r3774 = pn_int(4096LL); pn_mul(_l3774, _r3774); }); pn_add(_l3771, _r3771); }); PVal _r3770 = ({ PVal _l3777 = ({ PVal _l3778 = pn_get(pv_raw, ({ PVal _l3779 = pv_i; PVal _r3779 = pn_int(2LL); pn_add(_l3779, _r3779); })); PVal _r3778 = pn_int(128LL); pn_sub(_l3778, _r3778); }); PVal _r3777 = pn_int(64LL); pn_mul(_l3777, _r3777); }); pn_add(_l3770, _r3770); }); PVal _r3769 = ({ PVal _l3780 = pn_get(pv_raw, ({ PVal _l3781 = pv_i; PVal _r3781 = pn_int(3LL); pn_add(_l3781, _r3781); })); PVal _r3780 = pn_int(128LL); pn_sub(_l3780, _r3780); }); pn_add(_l3769, _r3769); });
                          pv_out = ({ PVal _l3782 = pv_out; PVal _r3782 = pf_js_u_escape(pv_cp); pn_add(_l3782, _r3782); });
                          pv_i = ({ PVal _l3783 = pv_i; PVal _r3783 = pn_int(3LL); pn_add(_l3783, _r3783); });
                        } else {
                          pv_out = ({ PVal _l3784 = pv_out; PVal _r3784 = pf_js_u_escape(pn_int(65533LL)); pn_add(_l3784, _r3784); });
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
    pv_i = ({ PVal _l3785 = pv_i; PVal _r3785 = pn_int(1LL); pn_add(_l3785, _r3785); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_js_var(PVal pv_name) {
  { PVal _rv = ({ PVal _l3786 = pn_str("pv_"); PVal _r3786 = pv_name; pn_add(_l3786, _r3786); }); return _rv; }
  return pn_null();
}

static PVal pf_js_fn(PVal pv_name) {
  { PVal _rv = ({ PVal _l3787 = pn_str("pf_"); PVal _r3787 = pv_name; pn_add(_l3787, _r3787); }); return _rv; }
  return pn_null();
}

static PVal pf_js_num_lit(PVal pv_v) {
  PVal pv_s = pn_to_str(pv_v);
  PVal pv_has_dot = pn_bool(0);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3788 = pv_i; PVal _r3788 = pn_len(pv_s); pn_bool(pn_cmp(_l3788, _r3788) < 0); }))) {
    PVal pv_c = pn_substring(pv_s, pv_i, ({ PVal _l3789 = pv_i; PVal _r3789 = pn_int(1LL); pn_add(_l3789, _r3789); }));
    if (pn_truthy(({ PVal _o3790 = ({ PVal _o3791 = ({ PVal _l3792 = pv_c; PVal _r3792 = pn_str("."); pn_bool(pn_eq(_l3792, _r3792)); }); pn_truthy(_o3791) ? _o3791 : (({ PVal _l3793 = pv_c; PVal _r3793 = pn_str("e"); pn_bool(pn_eq(_l3793, _r3793)); })); }); pn_truthy(_o3790) ? _o3790 : (({ PVal _l3794 = pv_c; PVal _r3794 = pn_str("E"); pn_bool(pn_eq(_l3794, _r3794)); })); }))) {
      pv_has_dot = pn_bool(1);
    }
    pv_i = ({ PVal _l3795 = pv_i; PVal _r3795 = pn_int(1LL); pn_add(_l3795, _r3795); });
  }
  if (pn_truthy(pn_bool(!pn_truthy(pv_has_dot)))) {
    pv_s = ({ PVal _l3796 = pv_s; PVal _r3796 = pn_str(".0"); pn_add(_l3796, _r3796); });
  }
  { PVal _rv = pv_s; return _rv; }
  return pn_null();
}

static PVal pf_js_dirname(PVal pv_path) {
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  if (pn_truthy(({ PVal _l3797 = pn_len(pv_parts); PVal _r3797 = pn_int(1LL); pn_bool(pn_cmp(_l3797, _r3797) <= 0); }))) {
    { PVal _rv = pn_str("."); return _rv; }
  }
  (void)(pn_list_pop(pv_parts));
  PVal pv_joined = pn_join(pv_parts, pn_str("/"));
  if (pn_truthy(({ PVal _l3798 = pn_len(pv_joined); PVal _r3798 = pn_int(0LL); pn_bool(pn_eq(_l3798, _r3798)); }))) {
    { PVal _rv = pn_str("/"); return _rv; }
  }
  { PVal _rv = pv_joined; return _rv; }
  return pn_null();
}

static PVal pf_js_normalize(PVal pv_path) {
  PVal pv_absolute = pn_starts_with(pv_path, pn_str("/"));
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  PVal pv_stack = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3799 = pv_i; PVal _r3799 = pn_len(pv_parts); pn_bool(pn_cmp(_l3799, _r3799) < 0); }))) {
    PVal pv_p = pn_get(pv_parts, pv_i);
    if (pn_truthy(({ PVal _o3800 = ({ PVal _l3801 = pv_p; PVal _r3801 = pn_str(""); pn_bool(pn_eq(_l3801, _r3801)); }); pn_truthy(_o3800) ? _o3800 : (({ PVal _l3802 = pv_p; PVal _r3802 = pn_str("."); pn_bool(pn_eq(_l3802, _r3802)); })); }))) {
      pv_i = ({ PVal _l3803 = pv_i; PVal _r3803 = pn_int(1LL); pn_add(_l3803, _r3803); });
      continue;
    }
    if (pn_truthy(({ PVal _l3804 = pv_p; PVal _r3804 = pn_str(".."); pn_bool(pn_eq(_l3804, _r3804)); }))) {
      if (pn_truthy(({ PVal _a3805 = ({ PVal _l3806 = pn_len(pv_stack); PVal _r3806 = pn_int(0LL); pn_bool(pn_cmp(_l3806, _r3806) > 0); }); pn_truthy(_a3805) ? (({ PVal _l3807 = pn_get(pv_stack, ({ PVal _l3808 = pn_len(pv_stack); PVal _r3808 = pn_int(1LL); pn_sub(_l3808, _r3808); })); PVal _r3807 = pn_str(".."); pn_bool(!pn_eq(_l3807, _r3807)); })) : _a3805; }))) {
        (void)(pn_list_pop(pv_stack));
      } else {
        if (pn_truthy(pn_bool(!pn_truthy(pv_absolute)))) {
          (void)(pn_list_push(pv_stack, pn_str("..")));
        }
      }
    } else {
      (void)(pn_list_push(pv_stack, pv_p));
    }
    pv_i = ({ PVal _l3809 = pv_i; PVal _r3809 = pn_int(1LL); pn_add(_l3809, _r3809); });
  }
  PVal pv_out = pn_join(pv_stack, pn_str("/"));
  if (pn_truthy(pv_absolute)) {
    { PVal _rv = ({ PVal _l3810 = pn_str("/"); PVal _r3810 = pv_out; pn_add(_l3810, _r3810); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3811 = pn_len(pv_out); PVal _r3811 = pn_int(0LL); pn_bool(pn_eq(_l3811, _r3811)); }))) {
    { PVal _rv = pn_str("."); return _rv; }
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_js_resolve_module(PVal pv_base_file, PVal pv_imp_path) {
  PVal pv_target = pv_imp_path;
  if (pn_truthy(pn_bool(!pn_truthy(pn_starts_with(pv_target, pn_str("/")))))) {
    pv_target = ({ PVal _l3812 = ({ PVal _l3813 = pf_js_dirname(pv_base_file); PVal _r3813 = pn_str("/"); pn_add(_l3813, _r3813); }); PVal _r3812 = pv_target; pn_add(_l3812, _r3812); });
  }
  if (pn_truthy(pn_bool(!pn_truthy(pn_ends_with(pv_target, pn_str(".pn")))))) {
    pv_target = ({ PVal _l3814 = pv_target; PVal _r3814 = pn_str(".pn"); pn_add(_l3814, _r3814); });
  }
  { PVal _rv = pf_js_normalize(pv_target); return _rv; }
  return pn_null();
}

static PVal pf_js_collect(PVal pv_file_path, PVal pv_visited, PVal pv_fn_nodes, PVal pv_main_stmts, PVal pv_is_entry) {
  PVal pv_norm = pf_js_normalize(pv_file_path);
  if (pn_truthy(pn_dict_has(pv_visited, pv_norm))) {
    return pn_null();
  }
  pn_set(pv_visited, pv_norm, pn_bool(1));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_norm))))) {
    (void)(pn_print((PVal[]){({ PVal _l3815 = pn_str("error: imported module not found: "); PVal _r3815 = pv_norm; pn_add(_l3815, _r3815); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  PVal pv_src = pn_read_file(pv_norm);
  PVal pv_ctx = pf_make_context(pv_norm, pv_src);
  PVal pv_prog = pf_parse(pv_ctx, pf_tokenize(pv_ctx));
  if (pn_truthy(({ PVal _l3816 = pn_get(pv_ctx, pn_str("errors")); PVal _r3816 = pn_int(0LL); pn_bool(pn_eq(_l3816, _r3816)); }))) {
    (void)(pf_check(pv_ctx, pv_prog));
  }
  if (pn_truthy(({ PVal _l3817 = pn_get(pv_ctx, pn_str("errors")); PVal _r3817 = pn_int(0LL); pn_bool(pn_cmp(_l3817, _r3817) > 0); }))) {
    (void)(pn_print((PVal[]){pf_format_human(pv_ctx)}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3818 = pv_i; PVal _r3818 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3818, _r3818) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _a3819 = ({ PVal _a3820 = ({ PVal _l3821 = pn_get(pv_s, pn_str("k")); PVal _r3821 = pn_str("Import"); pn_bool(pn_eq(_l3821, _r3821)); }); pn_truthy(_a3820) ? (pn_dict_has(pv_s, pn_str("path"))) : _a3820; }); pn_truthy(_a3819) ? (({ PVal _l3822 = pn_len(pn_get(pv_s, pn_str("path"))); PVal _r3822 = pn_int(0LL); pn_bool(pn_cmp(_l3822, _r3822) > 0); })) : _a3819; }))) {
      PVal pv_dep = pf_js_resolve_module(pv_norm, pn_get(pv_s, pn_str("path")));
      (void)(pf_js_collect(pv_dep, pv_visited, pv_fn_nodes, pv_main_stmts, pn_bool(0)));
    }
    pv_i = ({ PVal _l3823 = pv_i; PVal _r3823 = pn_int(1LL); pn_add(_l3823, _r3823); });
  }
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3824 = pv_i; PVal _r3824 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3824, _r3824) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l3825 = pn_get(pv_s, pn_str("k")); PVal _r3825 = pn_str("Fn"); pn_bool(pn_eq(_l3825, _r3825)); }))) {
      (void)(pn_list_push(pv_fn_nodes, pv_s));
    } else {
      if (pn_truthy(({ PVal _a3826 = ({ PVal _a3827 = pv_is_entry; pn_truthy(_a3827) ? (({ PVal _l3828 = pn_get(pv_s, pn_str("k")); PVal _r3828 = pn_str("Import"); pn_bool(!pn_eq(_l3828, _r3828)); })) : _a3827; }); pn_truthy(_a3826) ? (({ PVal _l3829 = pn_get(pv_s, pn_str("k")); PVal _r3829 = pn_str("Struct"); pn_bool(!pn_eq(_l3829, _r3829)); })) : _a3826; }))) {
        (void)(pn_list_push(pv_main_stmts, pv_s));
      } else {
        if (pn_truthy(({ PVal _a3830 = pn_bool(!pn_truthy(pv_is_entry)); pn_truthy(_a3830) ? (({ PVal _l3831 = pn_get(pv_s, pn_str("k")); PVal _r3831 = pn_str("Let"); pn_bool(pn_eq(_l3831, _r3831)); })) : _a3830; }))) {
          (void)(pn_list_push(pv_main_stmts, pv_s));
        }
      }
    }
    pv_i = ({ PVal _l3832 = pv_i; PVal _r3832 = pn_int(1LL); pn_add(_l3832, _r3832); });
  }
  return pn_null();
}

static PVal pf_js_emit_expr(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l3833 = pv_k; PVal _r3833 = pn_str("Null"); pn_bool(pn_eq(_l3833, _r3833)); }))) {
    { PVal _rv = pn_str("null"); return _rv; }
  }
  if (pn_truthy(({ PVal _l3834 = pv_k; PVal _r3834 = pn_str("Bool"); pn_bool(pn_eq(_l3834, _r3834)); }))) {
    if (pn_truthy(pn_get(pv_e, pn_str("v")))) {
      { PVal _rv = pn_str("true"); return _rv; }
    }
    { PVal _rv = pn_str("false"); return _rv; }
  }
  if (pn_truthy(({ PVal _l3835 = pv_k; PVal _r3835 = pn_str("Int"); pn_bool(pn_eq(_l3835, _r3835)); }))) {
    { PVal _rv = pn_to_str(pn_get(pv_e, pn_str("v"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l3836 = pv_k; PVal _r3836 = pn_str("Float"); pn_bool(pn_eq(_l3836, _r3836)); }))) {
    { PVal _rv = pf_js_num_lit(pn_get(pv_e, pn_str("v"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l3837 = pv_k; PVal _r3837 = pn_str("Str"); pn_bool(pn_eq(_l3837, _r3837)); }))) {
    { PVal _rv = ({ PVal _l3838 = ({ PVal _l3839 = pn_str("\""); PVal _r3839 = pf_js_str_escape(pn_get(pv_e, pn_str("v"))); pn_add(_l3839, _r3839); }); PVal _r3838 = pn_str("\""); pn_add(_l3838, _r3838); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3840 = pv_k; PVal _r3840 = pn_str("Ident"); pn_bool(pn_eq(_l3840, _r3840)); }))) {
    { PVal _rv = pf_js_var(pn_get(pv_e, pn_str("name"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l3841 = pv_k; PVal _r3841 = pn_str("Array"); pn_bool(pn_eq(_l3841, _r3841)); }))) {
    PVal pv_items = pn_get(pv_e, pn_str("items"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3842 = pv_i; PVal _r3842 = pn_len(pv_items); pn_bool(pn_cmp(_l3842, _r3842) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_js_emit_expr(pv_state, pn_get(pv_items, pv_i))));
      pv_i = ({ PVal _l3843 = pv_i; PVal _r3843 = pn_int(1LL); pn_add(_l3843, _r3843); });
    }
    { PVal _rv = ({ PVal _l3844 = ({ PVal _l3845 = pn_str("["); PVal _r3845 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3845, _r3845); }); PVal _r3844 = pn_str("]"); pn_add(_l3844, _r3844); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3846 = pv_k; PVal _r3846 = pn_str("Dict"); pn_bool(pn_eq(_l3846, _r3846)); }))) {
    PVal pv_entries = pn_get(pv_e, pn_str("entries"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3847 = pv_i; PVal _r3847 = pn_len(pv_entries); pn_bool(pn_cmp(_l3847, _r3847) < 0); }))) {
      PVal pv_pair = pn_get(pv_entries, pv_i);
      (void)(pn_list_push(pv_parts, ({ PVal _l3848 = ({ PVal _l3849 = ({ PVal _l3850 = ({ PVal _l3851 = pn_str("["); PVal _r3851 = pf_js_emit_expr(pv_state, pn_get(pv_pair, pn_int(0LL))); pn_add(_l3851, _r3851); }); PVal _r3850 = pn_str(", "); pn_add(_l3850, _r3850); }); PVal _r3849 = pf_js_emit_expr(pv_state, pn_get(pv_pair, pn_int(1LL))); pn_add(_l3849, _r3849); }); PVal _r3848 = pn_str("]"); pn_add(_l3848, _r3848); })));
      pv_i = ({ PVal _l3852 = pv_i; PVal _r3852 = pn_int(1LL); pn_add(_l3852, _r3852); });
    }
    { PVal _rv = ({ PVal _l3853 = ({ PVal _l3854 = pn_str("__pano.makeDict(["); PVal _r3854 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3854, _r3854); }); PVal _r3853 = pn_str("])"); pn_add(_l3853, _r3853); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3855 = pv_k; PVal _r3855 = pn_str("Un"); pn_bool(pn_eq(_l3855, _r3855)); }))) {
    PVal pv_inner = pf_js_emit_expr(pv_state, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l3856 = pn_get(pv_e, pn_str("op")); PVal _r3856 = pn_str("not"); pn_bool(pn_eq(_l3856, _r3856)); }))) {
      { PVal _rv = ({ PVal _l3857 = ({ PVal _l3858 = pn_str("(!__pano.truthy("); PVal _r3858 = pv_inner; pn_add(_l3858, _r3858); }); PVal _r3857 = pn_str("))"); pn_add(_l3857, _r3857); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l3859 = ({ PVal _l3860 = pn_str("(-__pano.num("); PVal _r3860 = pv_inner; pn_add(_l3860, _r3860); }); PVal _r3859 = pn_str("))"); pn_add(_l3859, _r3859); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3861 = pv_k; PVal _r3861 = pn_str("Bin"); pn_bool(pn_eq(_l3861, _r3861)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    PVal pv_l = pf_js_emit_expr(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_r = pf_js_emit_expr(pv_state, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _l3862 = pv_op; PVal _r3862 = pn_str("and"); pn_bool(pn_eq(_l3862, _r3862)); }))) {
      { PVal _rv = ({ PVal _l3863 = ({ PVal _l3864 = ({ PVal _l3865 = ({ PVal _l3866 = pn_str("(function(_v){ return __pano.truthy(_v) ? ("); PVal _r3866 = pv_r; pn_add(_l3866, _r3866); }); PVal _r3865 = pn_str(") : _v; })("); pn_add(_l3865, _r3865); }); PVal _r3864 = pv_l; pn_add(_l3864, _r3864); }); PVal _r3863 = pn_str(")"); pn_add(_l3863, _r3863); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3867 = pv_op; PVal _r3867 = pn_str("or"); pn_bool(pn_eq(_l3867, _r3867)); }))) {
      { PVal _rv = ({ PVal _l3868 = ({ PVal _l3869 = ({ PVal _l3870 = ({ PVal _l3871 = pn_str("(function(_v){ return __pano.truthy(_v) ? _v : ("); PVal _r3871 = pv_r; pn_add(_l3871, _r3871); }); PVal _r3870 = pn_str("); })("); pn_add(_l3870, _r3870); }); PVal _r3869 = pv_l; pn_add(_l3869, _r3869); }); PVal _r3868 = pn_str(")"); pn_add(_l3868, _r3868); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3872 = pv_op; PVal _r3872 = pn_str("+"); pn_bool(pn_eq(_l3872, _r3872)); }))) {
      { PVal _rv = ({ PVal _l3873 = ({ PVal _l3874 = ({ PVal _l3875 = ({ PVal _l3876 = pn_str("__pano.add("); PVal _r3876 = pv_l; pn_add(_l3876, _r3876); }); PVal _r3875 = pn_str(", "); pn_add(_l3875, _r3875); }); PVal _r3874 = pv_r; pn_add(_l3874, _r3874); }); PVal _r3873 = pn_str(")"); pn_add(_l3873, _r3873); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3877 = pv_op; PVal _r3877 = pn_str("-"); pn_bool(pn_eq(_l3877, _r3877)); }))) {
      { PVal _rv = ({ PVal _l3878 = ({ PVal _l3879 = ({ PVal _l3880 = ({ PVal _l3881 = pn_str("__pano.sub("); PVal _r3881 = pv_l; pn_add(_l3881, _r3881); }); PVal _r3880 = pn_str(", "); pn_add(_l3880, _r3880); }); PVal _r3879 = pv_r; pn_add(_l3879, _r3879); }); PVal _r3878 = pn_str(")"); pn_add(_l3878, _r3878); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3882 = pv_op; PVal _r3882 = pn_str("*"); pn_bool(pn_eq(_l3882, _r3882)); }))) {
      { PVal _rv = ({ PVal _l3883 = ({ PVal _l3884 = ({ PVal _l3885 = ({ PVal _l3886 = pn_str("__pano.mul("); PVal _r3886 = pv_l; pn_add(_l3886, _r3886); }); PVal _r3885 = pn_str(", "); pn_add(_l3885, _r3885); }); PVal _r3884 = pv_r; pn_add(_l3884, _r3884); }); PVal _r3883 = pn_str(")"); pn_add(_l3883, _r3883); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3887 = pv_op; PVal _r3887 = pn_str("/"); pn_bool(pn_eq(_l3887, _r3887)); }))) {
      if (pn_truthy(({ PVal _a3888 = pn_dict_has(pv_e, pn_str("div_float")); pn_truthy(_a3888) ? (pn_get(pv_e, pn_str("div_float"))) : _a3888; }))) {
        { PVal _rv = ({ PVal _l3889 = ({ PVal _l3890 = ({ PVal _l3891 = ({ PVal _l3892 = pn_str("__pano.fdiv("); PVal _r3892 = pv_l; pn_add(_l3892, _r3892); }); PVal _r3891 = pn_str(", "); pn_add(_l3891, _r3891); }); PVal _r3890 = pv_r; pn_add(_l3890, _r3890); }); PVal _r3889 = pn_str(")"); pn_add(_l3889, _r3889); }); return _rv; }
      }
      { PVal _rv = ({ PVal _l3893 = ({ PVal _l3894 = ({ PVal _l3895 = ({ PVal _l3896 = pn_str("__pano.div("); PVal _r3896 = pv_l; pn_add(_l3896, _r3896); }); PVal _r3895 = pn_str(", "); pn_add(_l3895, _r3895); }); PVal _r3894 = pv_r; pn_add(_l3894, _r3894); }); PVal _r3893 = pn_str(")"); pn_add(_l3893, _r3893); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3897 = pv_op; PVal _r3897 = pn_str("div"); pn_bool(pn_eq(_l3897, _r3897)); }))) {
      { PVal _rv = ({ PVal _l3898 = ({ PVal _l3899 = ({ PVal _l3900 = ({ PVal _l3901 = pn_str("__pano.idiv("); PVal _r3901 = pv_l; pn_add(_l3901, _r3901); }); PVal _r3900 = pn_str(", "); pn_add(_l3900, _r3900); }); PVal _r3899 = pv_r; pn_add(_l3899, _r3899); }); PVal _r3898 = pn_str(")"); pn_add(_l3898, _r3898); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3902 = pv_op; PVal _r3902 = pn_str("%"); pn_bool(pn_eq(_l3902, _r3902)); }))) {
      { PVal _rv = ({ PVal _l3903 = ({ PVal _l3904 = ({ PVal _l3905 = ({ PVal _l3906 = pn_str("__pano.mod("); PVal _r3906 = pv_l; pn_add(_l3906, _r3906); }); PVal _r3905 = pn_str(", "); pn_add(_l3905, _r3905); }); PVal _r3904 = pv_r; pn_add(_l3904, _r3904); }); PVal _r3903 = pn_str(")"); pn_add(_l3903, _r3903); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3907 = pv_op; PVal _r3907 = pn_str("=="); pn_bool(pn_eq(_l3907, _r3907)); }))) {
      { PVal _rv = ({ PVal _l3908 = ({ PVal _l3909 = ({ PVal _l3910 = ({ PVal _l3911 = pn_str("__pano.deepEq("); PVal _r3911 = pv_l; pn_add(_l3911, _r3911); }); PVal _r3910 = pn_str(", "); pn_add(_l3910, _r3910); }); PVal _r3909 = pv_r; pn_add(_l3909, _r3909); }); PVal _r3908 = pn_str(")"); pn_add(_l3908, _r3908); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3912 = pv_op; PVal _r3912 = pn_str("!="); pn_bool(pn_eq(_l3912, _r3912)); }))) {
      { PVal _rv = ({ PVal _l3913 = ({ PVal _l3914 = ({ PVal _l3915 = ({ PVal _l3916 = pn_str("(!__pano.deepEq("); PVal _r3916 = pv_l; pn_add(_l3916, _r3916); }); PVal _r3915 = pn_str(", "); pn_add(_l3915, _r3915); }); PVal _r3914 = pv_r; pn_add(_l3914, _r3914); }); PVal _r3913 = pn_str("))"); pn_add(_l3913, _r3913); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3917 = pv_op; PVal _r3917 = pn_str("<"); pn_bool(pn_eq(_l3917, _r3917)); }))) {
      { PVal _rv = ({ PVal _l3918 = ({ PVal _l3919 = ({ PVal _l3920 = ({ PVal _l3921 = pn_str("(__pano.cmp("); PVal _r3921 = pv_l; pn_add(_l3921, _r3921); }); PVal _r3920 = pn_str(", "); pn_add(_l3920, _r3920); }); PVal _r3919 = pv_r; pn_add(_l3919, _r3919); }); PVal _r3918 = pn_str(") < 0)"); pn_add(_l3918, _r3918); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3922 = pv_op; PVal _r3922 = pn_str("<="); pn_bool(pn_eq(_l3922, _r3922)); }))) {
      { PVal _rv = ({ PVal _l3923 = ({ PVal _l3924 = ({ PVal _l3925 = ({ PVal _l3926 = pn_str("(__pano.cmp("); PVal _r3926 = pv_l; pn_add(_l3926, _r3926); }); PVal _r3925 = pn_str(", "); pn_add(_l3925, _r3925); }); PVal _r3924 = pv_r; pn_add(_l3924, _r3924); }); PVal _r3923 = pn_str(") <= 0)"); pn_add(_l3923, _r3923); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3927 = pv_op; PVal _r3927 = pn_str(">"); pn_bool(pn_eq(_l3927, _r3927)); }))) {
      { PVal _rv = ({ PVal _l3928 = ({ PVal _l3929 = ({ PVal _l3930 = ({ PVal _l3931 = pn_str("(__pano.cmp("); PVal _r3931 = pv_l; pn_add(_l3931, _r3931); }); PVal _r3930 = pn_str(", "); pn_add(_l3930, _r3930); }); PVal _r3929 = pv_r; pn_add(_l3929, _r3929); }); PVal _r3928 = pn_str(") > 0)"); pn_add(_l3928, _r3928); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3932 = pv_op; PVal _r3932 = pn_str(">="); pn_bool(pn_eq(_l3932, _r3932)); }))) {
      { PVal _rv = ({ PVal _l3933 = ({ PVal _l3934 = ({ PVal _l3935 = ({ PVal _l3936 = pn_str("(__pano.cmp("); PVal _r3936 = pv_l; pn_add(_l3936, _r3936); }); PVal _r3935 = pn_str(", "); pn_add(_l3935, _r3935); }); PVal _r3934 = pv_r; pn_add(_l3934, _r3934); }); PVal _r3933 = pn_str(") >= 0)"); pn_add(_l3933, _r3933); }); return _rv; }
    }
    { PVal _rv = pn_str("null"); return _rv; }
  }
  if (pn_truthy(({ PVal _l3937 = pv_k; PVal _r3937 = pn_str("Index"); pn_bool(pn_eq(_l3937, _r3937)); }))) {
    { PVal _rv = ({ PVal _l3938 = ({ PVal _l3939 = ({ PVal _l3940 = ({ PVal _l3941 = pn_str("__pano.get("); PVal _r3941 = pf_js_emit_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l3941, _r3941); }); PVal _r3940 = pn_str(", "); pn_add(_l3940, _r3940); }); PVal _r3939 = pf_js_emit_expr(pv_state, pn_get(pv_e, pn_str("idx"))); pn_add(_l3939, _r3939); }); PVal _r3938 = pn_str(")"); pn_add(_l3938, _r3938); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3942 = pv_k; PVal _r3942 = pn_str("Field"); pn_bool(pn_eq(_l3942, _r3942)); }))) {
    { PVal _rv = ({ PVal _l3943 = ({ PVal _l3944 = ({ PVal _l3945 = ({ PVal _l3946 = pn_str("__pano.field("); PVal _r3946 = pf_js_emit_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l3946, _r3946); }); PVal _r3945 = pn_str(", \""); pn_add(_l3945, _r3945); }); PVal _r3944 = pf_js_str_escape(pn_get(pv_e, pn_str("name"))); pn_add(_l3944, _r3944); }); PVal _r3943 = pn_str("\")"); pn_add(_l3943, _r3943); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3947 = pv_k; PVal _r3947 = pn_str("Method"); pn_bool(pn_eq(_l3947, _r3947)); }))) {
    PVal pv_obj = pf_js_emit_expr(pv_state, pn_get(pv_e, pn_str("obj")));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3948 = pv_i; PVal _r3948 = pn_len(pv_args); pn_bool(pn_cmp(_l3948, _r3948) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_js_emit_expr(pv_state, pn_get(pv_args, pv_i))));
      pv_i = ({ PVal _l3949 = pv_i; PVal _r3949 = pn_int(1LL); pn_add(_l3949, _r3949); });
    }
    { PVal _rv = ({ PVal _l3950 = ({ PVal _l3951 = ({ PVal _l3952 = ({ PVal _l3953 = ({ PVal _l3954 = ({ PVal _l3955 = pn_str("__pano.method("); PVal _r3955 = pv_obj; pn_add(_l3955, _r3955); }); PVal _r3954 = pn_str(", \""); pn_add(_l3954, _r3954); }); PVal _r3953 = pf_js_str_escape(pn_get(pv_e, pn_str("name"))); pn_add(_l3953, _r3953); }); PVal _r3952 = pn_str("\", ["); pn_add(_l3952, _r3952); }); PVal _r3951 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3951, _r3951); }); PVal _r3950 = pn_str("])"); pn_add(_l3950, _r3950); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3956 = pv_k; PVal _r3956 = pn_str("Call"); pn_bool(pn_eq(_l3956, _r3956)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3957 = pv_i; PVal _r3957 = pn_len(pv_args); pn_bool(pn_cmp(_l3957, _r3957) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_js_emit_expr(pv_state, pn_get(pv_args, pv_i))));
      pv_i = ({ PVal _l3958 = pv_i; PVal _r3958 = pn_int(1LL); pn_add(_l3958, _r3958); });
    }
    if (pn_truthy(({ PVal _l3959 = pn_get(pv_callee, pn_str("k")); PVal _r3959 = pn_str("Ident"); pn_bool(pn_eq(_l3959, _r3959)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("fn_names")), pv_name))) {
        { PVal _rv = ({ PVal _l3960 = ({ PVal _l3961 = ({ PVal _l3962 = pf_js_fn(pv_name); PVal _r3962 = pn_str("("); pn_add(_l3962, _r3962); }); PVal _r3961 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3961, _r3961); }); PVal _r3960 = pn_str(")"); pn_add(_l3960, _r3960); }); return _rv; }
      }
      { PVal _rv = ({ PVal _l3963 = ({ PVal _l3964 = ({ PVal _l3965 = ({ PVal _l3966 = pn_str("__pano.call(\""); PVal _r3966 = pf_js_str_escape(pv_name); pn_add(_l3966, _r3966); }); PVal _r3965 = pn_str("\", ["); pn_add(_l3965, _r3965); }); PVal _r3964 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3964, _r3964); }); PVal _r3963 = pn_str("])"); pn_add(_l3963, _r3963); }); return _rv; }
    }
  }
  { PVal _rv = pn_str("null"); return _rv; }
  return pn_null();
}

static PVal pf_js_emit_stmt(PVal pv_state, PVal pv_s, PVal pv_indent, PVal pv_top_level) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l3967 = pv_k; PVal _r3967 = pn_str("Let"); pn_bool(pn_eq(_l3967, _r3967)); }))) {
    PVal pv_vexpr = pf_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(pv_top_level)) {
      { PVal _rv = ({ PVal _l3968 = ({ PVal _l3969 = ({ PVal _l3970 = ({ PVal _l3971 = ({ PVal _l3972 = pv_indent; PVal _r3972 = pn_str("var "); pn_add(_l3972, _r3972); }); PVal _r3971 = pf_js_var(pn_get(pv_s, pn_str("name"))); pn_add(_l3971, _r3971); }); PVal _r3970 = pn_str(" = "); pn_add(_l3970, _r3970); }); PVal _r3969 = pv_vexpr; pn_add(_l3969, _r3969); }); PVal _r3968 = pn_str(";\n"); pn_add(_l3968, _r3968); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l3973 = ({ PVal _l3974 = ({ PVal _l3975 = ({ PVal _l3976 = ({ PVal _l3977 = pv_indent; PVal _r3977 = pn_str("let "); pn_add(_l3977, _r3977); }); PVal _r3976 = pf_js_var(pn_get(pv_s, pn_str("name"))); pn_add(_l3976, _r3976); }); PVal _r3975 = pn_str(" = "); pn_add(_l3975, _r3975); }); PVal _r3974 = pv_vexpr; pn_add(_l3974, _r3974); }); PVal _r3973 = pn_str(";\n"); pn_add(_l3973, _r3973); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3978 = pv_k; PVal _r3978 = pn_str("Assign"); pn_bool(pn_eq(_l3978, _r3978)); }))) {
    PVal pv_op = pn_get(pv_s, pn_str("op"));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    PVal pv_rhs = pf_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val")));
    PVal pv_use_fdiv = ({ PVal _a3979 = pn_dict_has(pv_s, pn_str("div_float")); pn_truthy(_a3979) ? (pn_get(pv_s, pn_str("div_float"))) : _a3979; });
    PVal pv_div_fn = pn_str("__pano.div");
    if (pn_truthy(pv_use_fdiv)) {
      pv_div_fn = pn_str("__pano.fdiv");
    }
    if (pn_truthy(({ PVal _l3980 = pn_get(pv_tgt, pn_str("k")); PVal _r3980 = pn_str("Ident"); pn_bool(pn_eq(_l3980, _r3980)); }))) {
      PVal pv_vn = pf_js_var(pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l3981 = pv_op; PVal _r3981 = pn_str("="); pn_bool(pn_eq(_l3981, _r3981)); }))) {
        { PVal _rv = ({ PVal _l3982 = ({ PVal _l3983 = ({ PVal _l3984 = ({ PVal _l3985 = pv_indent; PVal _r3985 = pv_vn; pn_add(_l3985, _r3985); }); PVal _r3984 = pn_str(" = "); pn_add(_l3984, _r3984); }); PVal _r3983 = pv_rhs; pn_add(_l3983, _r3983); }); PVal _r3982 = pn_str(";\n"); pn_add(_l3982, _r3982); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3986 = pv_op; PVal _r3986 = pn_str("+="); pn_bool(pn_eq(_l3986, _r3986)); }))) {
        { PVal _rv = ({ PVal _l3987 = ({ PVal _l3988 = ({ PVal _l3989 = ({ PVal _l3990 = ({ PVal _l3991 = ({ PVal _l3992 = pv_indent; PVal _r3992 = pv_vn; pn_add(_l3992, _r3992); }); PVal _r3991 = pn_str(" = __pano.add("); pn_add(_l3991, _r3991); }); PVal _r3990 = pv_vn; pn_add(_l3990, _r3990); }); PVal _r3989 = pn_str(", "); pn_add(_l3989, _r3989); }); PVal _r3988 = pv_rhs; pn_add(_l3988, _r3988); }); PVal _r3987 = pn_str(");\n"); pn_add(_l3987, _r3987); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3993 = pv_op; PVal _r3993 = pn_str("-="); pn_bool(pn_eq(_l3993, _r3993)); }))) {
        { PVal _rv = ({ PVal _l3994 = ({ PVal _l3995 = ({ PVal _l3996 = ({ PVal _l3997 = ({ PVal _l3998 = ({ PVal _l3999 = pv_indent; PVal _r3999 = pv_vn; pn_add(_l3999, _r3999); }); PVal _r3998 = pn_str(" = __pano.sub("); pn_add(_l3998, _r3998); }); PVal _r3997 = pv_vn; pn_add(_l3997, _r3997); }); PVal _r3996 = pn_str(", "); pn_add(_l3996, _r3996); }); PVal _r3995 = pv_rhs; pn_add(_l3995, _r3995); }); PVal _r3994 = pn_str(");\n"); pn_add(_l3994, _r3994); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l4000 = pv_op; PVal _r4000 = pn_str("*="); pn_bool(pn_eq(_l4000, _r4000)); }))) {
        { PVal _rv = ({ PVal _l4001 = ({ PVal _l4002 = ({ PVal _l4003 = ({ PVal _l4004 = ({ PVal _l4005 = ({ PVal _l4006 = pv_indent; PVal _r4006 = pv_vn; pn_add(_l4006, _r4006); }); PVal _r4005 = pn_str(" = __pano.mul("); pn_add(_l4005, _r4005); }); PVal _r4004 = pv_vn; pn_add(_l4004, _r4004); }); PVal _r4003 = pn_str(", "); pn_add(_l4003, _r4003); }); PVal _r4002 = pv_rhs; pn_add(_l4002, _r4002); }); PVal _r4001 = pn_str(");\n"); pn_add(_l4001, _r4001); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l4007 = pv_op; PVal _r4007 = pn_str("/="); pn_bool(pn_eq(_l4007, _r4007)); }))) {
        { PVal _rv = ({ PVal _l4008 = ({ PVal _l4009 = ({ PVal _l4010 = ({ PVal _l4011 = ({ PVal _l4012 = ({ PVal _l4013 = ({ PVal _l4014 = ({ PVal _l4015 = pv_indent; PVal _r4015 = pv_vn; pn_add(_l4015, _r4015); }); PVal _r4014 = pn_str(" = "); pn_add(_l4014, _r4014); }); PVal _r4013 = pv_div_fn; pn_add(_l4013, _r4013); }); PVal _r4012 = pn_str("("); pn_add(_l4012, _r4012); }); PVal _r4011 = pv_vn; pn_add(_l4011, _r4011); }); PVal _r4010 = pn_str(", "); pn_add(_l4010, _r4010); }); PVal _r4009 = pv_rhs; pn_add(_l4009, _r4009); }); PVal _r4008 = pn_str(");\n"); pn_add(_l4008, _r4008); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l4016 = pv_op; PVal _r4016 = pn_str("%="); pn_bool(pn_eq(_l4016, _r4016)); }))) {
        { PVal _rv = ({ PVal _l4017 = ({ PVal _l4018 = ({ PVal _l4019 = ({ PVal _l4020 = ({ PVal _l4021 = ({ PVal _l4022 = pv_indent; PVal _r4022 = pv_vn; pn_add(_l4022, _r4022); }); PVal _r4021 = pn_str(" = __pano.mod("); pn_add(_l4021, _r4021); }); PVal _r4020 = pv_vn; pn_add(_l4020, _r4020); }); PVal _r4019 = pn_str(", "); pn_add(_l4019, _r4019); }); PVal _r4018 = pv_rhs; pn_add(_l4018, _r4018); }); PVal _r4017 = pn_str(");\n"); pn_add(_l4017, _r4017); }); return _rv; }
      }
    }
    if (pn_truthy(({ PVal _l4023 = pn_get(pv_tgt, pn_str("k")); PVal _r4023 = pn_str("Index"); pn_bool(pn_eq(_l4023, _r4023)); }))) {
      PVal pv_obj = pf_js_emit_expr(pv_state, pn_get(pv_tgt, pn_str("obj")));
      PVal pv_idx = pf_js_emit_expr(pv_state, pn_get(pv_tgt, pn_str("idx")));
      if (pn_truthy(({ PVal _l4024 = pv_op; PVal _r4024 = pn_str("="); pn_bool(pn_eq(_l4024, _r4024)); }))) {
        { PVal _rv = ({ PVal _l4025 = ({ PVal _l4026 = ({ PVal _l4027 = ({ PVal _l4028 = ({ PVal _l4029 = ({ PVal _l4030 = ({ PVal _l4031 = pv_indent; PVal _r4031 = pn_str("__pano.set("); pn_add(_l4031, _r4031); }); PVal _r4030 = pv_obj; pn_add(_l4030, _r4030); }); PVal _r4029 = pn_str(", "); pn_add(_l4029, _r4029); }); PVal _r4028 = pv_idx; pn_add(_l4028, _r4028); }); PVal _r4027 = pn_str(", "); pn_add(_l4027, _r4027); }); PVal _r4026 = pv_rhs; pn_add(_l4026, _r4026); }); PVal _r4025 = pn_str(");\n"); pn_add(_l4025, _r4025); }); return _rv; }
      }
      PVal pv_getter = ({ PVal _l4032 = ({ PVal _l4033 = ({ PVal _l4034 = ({ PVal _l4035 = pn_str("__pano.get("); PVal _r4035 = pv_obj; pn_add(_l4035, _r4035); }); PVal _r4034 = pn_str(", "); pn_add(_l4034, _r4034); }); PVal _r4033 = pv_idx; pn_add(_l4033, _r4033); }); PVal _r4032 = pn_str(")"); pn_add(_l4032, _r4032); });
      PVal pv_comb = ({ PVal _l4036 = ({ PVal _l4037 = ({ PVal _l4038 = ({ PVal _l4039 = pn_str("__pano.add("); PVal _r4039 = pv_getter; pn_add(_l4039, _r4039); }); PVal _r4038 = pn_str(", "); pn_add(_l4038, _r4038); }); PVal _r4037 = pv_rhs; pn_add(_l4037, _r4037); }); PVal _r4036 = pn_str(")"); pn_add(_l4036, _r4036); });
      if (pn_truthy(({ PVal _l4040 = pv_op; PVal _r4040 = pn_str("-="); pn_bool(pn_eq(_l4040, _r4040)); }))) {
        pv_comb = ({ PVal _l4041 = ({ PVal _l4042 = ({ PVal _l4043 = ({ PVal _l4044 = pn_str("__pano.sub("); PVal _r4044 = pv_getter; pn_add(_l4044, _r4044); }); PVal _r4043 = pn_str(", "); pn_add(_l4043, _r4043); }); PVal _r4042 = pv_rhs; pn_add(_l4042, _r4042); }); PVal _r4041 = pn_str(")"); pn_add(_l4041, _r4041); });
      }
      if (pn_truthy(({ PVal _l4045 = pv_op; PVal _r4045 = pn_str("*="); pn_bool(pn_eq(_l4045, _r4045)); }))) {
        pv_comb = ({ PVal _l4046 = ({ PVal _l4047 = ({ PVal _l4048 = ({ PVal _l4049 = pn_str("__pano.mul("); PVal _r4049 = pv_getter; pn_add(_l4049, _r4049); }); PVal _r4048 = pn_str(", "); pn_add(_l4048, _r4048); }); PVal _r4047 = pv_rhs; pn_add(_l4047, _r4047); }); PVal _r4046 = pn_str(")"); pn_add(_l4046, _r4046); });
      }
      if (pn_truthy(({ PVal _l4050 = pv_op; PVal _r4050 = pn_str("/="); pn_bool(pn_eq(_l4050, _r4050)); }))) {
        pv_comb = ({ PVal _l4051 = ({ PVal _l4052 = ({ PVal _l4053 = ({ PVal _l4054 = ({ PVal _l4055 = pv_div_fn; PVal _r4055 = pn_str("("); pn_add(_l4055, _r4055); }); PVal _r4054 = pv_getter; pn_add(_l4054, _r4054); }); PVal _r4053 = pn_str(", "); pn_add(_l4053, _r4053); }); PVal _r4052 = pv_rhs; pn_add(_l4052, _r4052); }); PVal _r4051 = pn_str(")"); pn_add(_l4051, _r4051); });
      }
      if (pn_truthy(({ PVal _l4056 = pv_op; PVal _r4056 = pn_str("%="); pn_bool(pn_eq(_l4056, _r4056)); }))) {
        pv_comb = ({ PVal _l4057 = ({ PVal _l4058 = ({ PVal _l4059 = ({ PVal _l4060 = pn_str("__pano.mod("); PVal _r4060 = pv_getter; pn_add(_l4060, _r4060); }); PVal _r4059 = pn_str(", "); pn_add(_l4059, _r4059); }); PVal _r4058 = pv_rhs; pn_add(_l4058, _r4058); }); PVal _r4057 = pn_str(")"); pn_add(_l4057, _r4057); });
      }
      { PVal _rv = ({ PVal _l4061 = ({ PVal _l4062 = ({ PVal _l4063 = ({ PVal _l4064 = ({ PVal _l4065 = ({ PVal _l4066 = ({ PVal _l4067 = pv_indent; PVal _r4067 = pn_str("__pano.set("); pn_add(_l4067, _r4067); }); PVal _r4066 = pv_obj; pn_add(_l4066, _r4066); }); PVal _r4065 = pn_str(", "); pn_add(_l4065, _r4065); }); PVal _r4064 = pv_idx; pn_add(_l4064, _r4064); }); PVal _r4063 = pn_str(", "); pn_add(_l4063, _r4063); }); PVal _r4062 = pv_comb; pn_add(_l4062, _r4062); }); PVal _r4061 = pn_str(");\n"); pn_add(_l4061, _r4061); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l4068 = pn_get(pv_tgt, pn_str("k")); PVal _r4068 = pn_str("Field"); pn_bool(pn_eq(_l4068, _r4068)); }))) {
      PVal pv_obj = pf_js_emit_expr(pv_state, pn_get(pv_tgt, pn_str("obj")));
      PVal pv_key = ({ PVal _l4069 = ({ PVal _l4070 = pn_str("\""); PVal _r4070 = pf_js_str_escape(pn_get(pv_tgt, pn_str("name"))); pn_add(_l4070, _r4070); }); PVal _r4069 = pn_str("\""); pn_add(_l4069, _r4069); });
      if (pn_truthy(({ PVal _l4071 = pv_op; PVal _r4071 = pn_str("="); pn_bool(pn_eq(_l4071, _r4071)); }))) {
        { PVal _rv = ({ PVal _l4072 = ({ PVal _l4073 = ({ PVal _l4074 = ({ PVal _l4075 = ({ PVal _l4076 = ({ PVal _l4077 = ({ PVal _l4078 = pv_indent; PVal _r4078 = pn_str("__pano.set("); pn_add(_l4078, _r4078); }); PVal _r4077 = pv_obj; pn_add(_l4077, _r4077); }); PVal _r4076 = pn_str(", "); pn_add(_l4076, _r4076); }); PVal _r4075 = pv_key; pn_add(_l4075, _r4075); }); PVal _r4074 = pn_str(", "); pn_add(_l4074, _r4074); }); PVal _r4073 = pv_rhs; pn_add(_l4073, _r4073); }); PVal _r4072 = pn_str(");\n"); pn_add(_l4072, _r4072); }); return _rv; }
      }
      PVal pv_getter = ({ PVal _l4079 = ({ PVal _l4080 = ({ PVal _l4081 = ({ PVal _l4082 = pn_str("__pano.field("); PVal _r4082 = pv_obj; pn_add(_l4082, _r4082); }); PVal _r4081 = pn_str(", "); pn_add(_l4081, _r4081); }); PVal _r4080 = pv_key; pn_add(_l4080, _r4080); }); PVal _r4079 = pn_str(")"); pn_add(_l4079, _r4079); });
      PVal pv_comb = ({ PVal _l4083 = ({ PVal _l4084 = ({ PVal _l4085 = ({ PVal _l4086 = pn_str("__pano.add("); PVal _r4086 = pv_getter; pn_add(_l4086, _r4086); }); PVal _r4085 = pn_str(", "); pn_add(_l4085, _r4085); }); PVal _r4084 = pv_rhs; pn_add(_l4084, _r4084); }); PVal _r4083 = pn_str(")"); pn_add(_l4083, _r4083); });
      if (pn_truthy(({ PVal _l4087 = pv_op; PVal _r4087 = pn_str("-="); pn_bool(pn_eq(_l4087, _r4087)); }))) {
        pv_comb = ({ PVal _l4088 = ({ PVal _l4089 = ({ PVal _l4090 = ({ PVal _l4091 = pn_str("__pano.sub("); PVal _r4091 = pv_getter; pn_add(_l4091, _r4091); }); PVal _r4090 = pn_str(", "); pn_add(_l4090, _r4090); }); PVal _r4089 = pv_rhs; pn_add(_l4089, _r4089); }); PVal _r4088 = pn_str(")"); pn_add(_l4088, _r4088); });
      }
      if (pn_truthy(({ PVal _l4092 = pv_op; PVal _r4092 = pn_str("*="); pn_bool(pn_eq(_l4092, _r4092)); }))) {
        pv_comb = ({ PVal _l4093 = ({ PVal _l4094 = ({ PVal _l4095 = ({ PVal _l4096 = pn_str("__pano.mul("); PVal _r4096 = pv_getter; pn_add(_l4096, _r4096); }); PVal _r4095 = pn_str(", "); pn_add(_l4095, _r4095); }); PVal _r4094 = pv_rhs; pn_add(_l4094, _r4094); }); PVal _r4093 = pn_str(")"); pn_add(_l4093, _r4093); });
      }
      if (pn_truthy(({ PVal _l4097 = pv_op; PVal _r4097 = pn_str("/="); pn_bool(pn_eq(_l4097, _r4097)); }))) {
        pv_comb = ({ PVal _l4098 = ({ PVal _l4099 = ({ PVal _l4100 = ({ PVal _l4101 = ({ PVal _l4102 = pv_div_fn; PVal _r4102 = pn_str("("); pn_add(_l4102, _r4102); }); PVal _r4101 = pv_getter; pn_add(_l4101, _r4101); }); PVal _r4100 = pn_str(", "); pn_add(_l4100, _r4100); }); PVal _r4099 = pv_rhs; pn_add(_l4099, _r4099); }); PVal _r4098 = pn_str(")"); pn_add(_l4098, _r4098); });
      }
      if (pn_truthy(({ PVal _l4103 = pv_op; PVal _r4103 = pn_str("%="); pn_bool(pn_eq(_l4103, _r4103)); }))) {
        pv_comb = ({ PVal _l4104 = ({ PVal _l4105 = ({ PVal _l4106 = ({ PVal _l4107 = pn_str("__pano.mod("); PVal _r4107 = pv_getter; pn_add(_l4107, _r4107); }); PVal _r4106 = pn_str(", "); pn_add(_l4106, _r4106); }); PVal _r4105 = pv_rhs; pn_add(_l4105, _r4105); }); PVal _r4104 = pn_str(")"); pn_add(_l4104, _r4104); });
      }
      { PVal _rv = ({ PVal _l4108 = ({ PVal _l4109 = ({ PVal _l4110 = ({ PVal _l4111 = ({ PVal _l4112 = ({ PVal _l4113 = ({ PVal _l4114 = pv_indent; PVal _r4114 = pn_str("__pano.set("); pn_add(_l4114, _r4114); }); PVal _r4113 = pv_obj; pn_add(_l4113, _r4113); }); PVal _r4112 = pn_str(", "); pn_add(_l4112, _r4112); }); PVal _r4111 = pv_key; pn_add(_l4111, _r4111); }); PVal _r4110 = pn_str(", "); pn_add(_l4110, _r4110); }); PVal _r4109 = pv_comb; pn_add(_l4109, _r4109); }); PVal _r4108 = pn_str(");\n"); pn_add(_l4108, _r4108); }); return _rv; }
    }
    { PVal _rv = pn_str(""); return _rv; }
  }
  if (pn_truthy(({ PVal _l4115 = pv_k; PVal _r4115 = pn_str("Return"); pn_bool(pn_eq(_l4115, _r4115)); }))) {
    if (pn_truthy(({ PVal _l4116 = pn_get(pv_s, pn_str("val")); PVal _r4116 = pn_null(); pn_bool(pn_eq(_l4116, _r4116)); }))) {
      { PVal _rv = ({ PVal _l4117 = pv_indent; PVal _r4117 = pn_str("return null;\n"); pn_add(_l4117, _r4117); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l4118 = ({ PVal _l4119 = ({ PVal _l4120 = pv_indent; PVal _r4120 = pn_str("return "); pn_add(_l4120, _r4120); }); PVal _r4119 = pf_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l4119, _r4119); }); PVal _r4118 = pn_str(";\n"); pn_add(_l4118, _r4118); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l4121 = pv_k; PVal _r4121 = pn_str("Break"); pn_bool(pn_eq(_l4121, _r4121)); }))) {
    { PVal _rv = ({ PVal _l4122 = pv_indent; PVal _r4122 = pn_str("break;\n"); pn_add(_l4122, _r4122); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l4123 = pv_k; PVal _r4123 = pn_str("Continue"); pn_bool(pn_eq(_l4123, _r4123)); }))) {
    { PVal _rv = ({ PVal _l4124 = pv_indent; PVal _r4124 = pn_str("continue;\n"); pn_add(_l4124, _r4124); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l4125 = pv_k; PVal _r4125 = pn_str("Throw"); pn_bool(pn_eq(_l4125, _r4125)); }))) {
    { PVal _rv = ({ PVal _l4126 = ({ PVal _l4127 = ({ PVal _l4128 = pv_indent; PVal _r4128 = pn_str("throw "); pn_add(_l4128, _r4128); }); PVal _r4127 = pf_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l4127, _r4127); }); PVal _r4126 = pn_str(";\n"); pn_add(_l4126, _r4126); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l4129 = pv_k; PVal _r4129 = pn_str("Try"); pn_bool(pn_eq(_l4129, _r4129)); }))) {
    PVal pv_out = ({ PVal _l4130 = pv_indent; PVal _r4130 = pn_str("try {\n"); pn_add(_l4130, _r4130); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l4131 = pv_i; PVal _r4131 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l4131, _r4131) < 0); }))) {
      pv_out = ({ PVal _l4132 = pv_out; PVal _r4132 = pf_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l4133 = pv_indent; PVal _r4133 = pn_str("  "); pn_add(_l4133, _r4133); }), pn_bool(0)); pn_add(_l4132, _r4132); });
      pv_i = ({ PVal _l4134 = pv_i; PVal _r4134 = pn_int(1LL); pn_add(_l4134, _r4134); });
    }
    pv_out = ({ PVal _l4135 = ({ PVal _l4136 = pv_out; PVal _r4136 = pv_indent; pn_add(_l4136, _r4136); }); PVal _r4135 = pn_str("} catch (_e) {\n"); pn_add(_l4135, _r4135); });
    pv_out = ({ PVal _l4137 = ({ PVal _l4138 = ({ PVal _l4139 = ({ PVal _l4140 = pv_out; PVal _r4140 = pv_indent; pn_add(_l4140, _r4140); }); PVal _r4139 = pn_str("  let "); pn_add(_l4139, _r4139); }); PVal _r4138 = pf_js_var(pn_get(pv_s, pn_str("err"))); pn_add(_l4138, _r4138); }); PVal _r4137 = pn_str(" = (_e && typeof _e === \"object\" && \"__panoVal\" in _e) ? _e.__panoVal : _e;\n"); pn_add(_l4137, _r4137); });
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l4141 = pv_j; PVal _r4141 = pn_len(pn_get(pv_s, pn_str("catch"))); pn_bool(pn_cmp(_l4141, _r4141) < 0); }))) {
      pv_out = ({ PVal _l4142 = pv_out; PVal _r4142 = pf_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("catch")), pv_j), ({ PVal _l4143 = pv_indent; PVal _r4143 = pn_str("  "); pn_add(_l4143, _r4143); }), pn_bool(0)); pn_add(_l4142, _r4142); });
      pv_j = ({ PVal _l4144 = pv_j; PVal _r4144 = pn_int(1LL); pn_add(_l4144, _r4144); });
    }
    { PVal _rv = ({ PVal _l4145 = ({ PVal _l4146 = pv_out; PVal _r4146 = pv_indent; pn_add(_l4146, _r4146); }); PVal _r4145 = pn_str("}\n"); pn_add(_l4145, _r4145); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l4147 = pv_k; PVal _r4147 = pn_str("Assert"); pn_bool(pn_eq(_l4147, _r4147)); }))) {
    { PVal _rv = ({ PVal _l4148 = ({ PVal _l4149 = ({ PVal _l4150 = pv_indent; PVal _r4150 = pn_str("if (!__pano.truthy("); pn_add(_l4150, _r4150); }); PVal _r4149 = pf_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l4149, _r4149); }); PVal _r4148 = pn_str(")) throw new Error(\"assertion failed\");\n"); pn_add(_l4148, _r4148); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l4151 = pv_k; PVal _r4151 = pn_str("If"); pn_bool(pn_eq(_l4151, _r4151)); }))) {
    PVal pv_out = ({ PVal _l4152 = ({ PVal _l4153 = ({ PVal _l4154 = pv_indent; PVal _r4154 = pn_str("if (__pano.truthy("); pn_add(_l4154, _r4154); }); PVal _r4153 = pf_js_emit_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l4153, _r4153); }); PVal _r4152 = pn_str(")) {\n"); pn_add(_l4152, _r4152); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l4155 = pv_i; PVal _r4155 = pn_len(pn_get(pv_s, pn_str("then"))); pn_bool(pn_cmp(_l4155, _r4155) < 0); }))) {
      pv_out = ({ PVal _l4156 = pv_out; PVal _r4156 = pf_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("then")), pv_i), ({ PVal _l4157 = pv_indent; PVal _r4157 = pn_str("  "); pn_add(_l4157, _r4157); }), pn_bool(0)); pn_add(_l4156, _r4156); });
      pv_i = ({ PVal _l4158 = pv_i; PVal _r4158 = pn_int(1LL); pn_add(_l4158, _r4158); });
    }
    pv_out = ({ PVal _l4159 = ({ PVal _l4160 = pv_out; PVal _r4160 = pv_indent; pn_add(_l4160, _r4160); }); PVal _r4159 = pn_str("}"); pn_add(_l4159, _r4159); });
    if (pn_truthy(({ PVal _l4161 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r4161 = pn_int(0LL); pn_bool(pn_cmp(_l4161, _r4161) > 0); }))) {
      pv_out = ({ PVal _l4162 = pv_out; PVal _r4162 = pn_str(" else {\n"); pn_add(_l4162, _r4162); });
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l4163 = pv_j; PVal _r4163 = pn_len(pn_get(pv_s, pn_str("else"))); pn_bool(pn_cmp(_l4163, _r4163) < 0); }))) {
        pv_out = ({ PVal _l4164 = pv_out; PVal _r4164 = pf_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("else")), pv_j), ({ PVal _l4165 = pv_indent; PVal _r4165 = pn_str("  "); pn_add(_l4165, _r4165); }), pn_bool(0)); pn_add(_l4164, _r4164); });
        pv_j = ({ PVal _l4166 = pv_j; PVal _r4166 = pn_int(1LL); pn_add(_l4166, _r4166); });
      }
      pv_out = ({ PVal _l4167 = ({ PVal _l4168 = pv_out; PVal _r4168 = pv_indent; pn_add(_l4168, _r4168); }); PVal _r4167 = pn_str("}"); pn_add(_l4167, _r4167); });
    }
    { PVal _rv = ({ PVal _l4169 = pv_out; PVal _r4169 = pn_str("\n"); pn_add(_l4169, _r4169); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l4170 = pv_k; PVal _r4170 = pn_str("While"); pn_bool(pn_eq(_l4170, _r4170)); }))) {
    PVal pv_out = ({ PVal _l4171 = ({ PVal _l4172 = ({ PVal _l4173 = pv_indent; PVal _r4173 = pn_str("while (__pano.truthy("); pn_add(_l4173, _r4173); }); PVal _r4172 = pf_js_emit_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l4172, _r4172); }); PVal _r4171 = pn_str(")) {\n"); pn_add(_l4171, _r4171); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l4174 = pv_i; PVal _r4174 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l4174, _r4174) < 0); }))) {
      pv_out = ({ PVal _l4175 = pv_out; PVal _r4175 = pf_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l4176 = pv_indent; PVal _r4176 = pn_str("  "); pn_add(_l4176, _r4176); }), pn_bool(0)); pn_add(_l4175, _r4175); });
      pv_i = ({ PVal _l4177 = pv_i; PVal _r4177 = pn_int(1LL); pn_add(_l4177, _r4177); });
    }
    { PVal _rv = ({ PVal _l4178 = ({ PVal _l4179 = pv_out; PVal _r4179 = pv_indent; pn_add(_l4179, _r4179); }); PVal _r4178 = pn_str("}\n"); pn_add(_l4178, _r4178); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l4180 = pv_k; PVal _r4180 = pn_str("For"); pn_bool(pn_eq(_l4180, _r4180)); }))) {
    PVal pv_it_expr = pf_js_emit_expr(pv_state, pn_get(pv_s, pn_str("iter")));
    PVal pv_out = ({ PVal _l4181 = ({ PVal _l4182 = ({ PVal _l4183 = ({ PVal _l4184 = ({ PVal _l4185 = pv_indent; PVal _r4185 = pn_str("for (let "); pn_add(_l4185, _r4185); }); PVal _r4184 = pf_js_var(pn_get(pv_s, pn_str("var"))); pn_add(_l4184, _r4184); }); PVal _r4183 = pn_str(" of __pano.iterable("); pn_add(_l4183, _r4183); }); PVal _r4182 = pv_it_expr; pn_add(_l4182, _r4182); }); PVal _r4181 = pn_str(")) {\n"); pn_add(_l4181, _r4181); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l4186 = pv_i; PVal _r4186 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l4186, _r4186) < 0); }))) {
      pv_out = ({ PVal _l4187 = pv_out; PVal _r4187 = pf_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l4188 = pv_indent; PVal _r4188 = pn_str("  "); pn_add(_l4188, _r4188); }), pn_bool(0)); pn_add(_l4187, _r4187); });
      pv_i = ({ PVal _l4189 = pv_i; PVal _r4189 = pn_int(1LL); pn_add(_l4189, _r4189); });
    }
    { PVal _rv = ({ PVal _l4190 = ({ PVal _l4191 = pv_out; PVal _r4191 = pv_indent; pn_add(_l4191, _r4191); }); PVal _r4190 = pn_str("}\n"); pn_add(_l4190, _r4190); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l4192 = pv_k; PVal _r4192 = pn_str("ExprStmt"); pn_bool(pn_eq(_l4192, _r4192)); }))) {
    { PVal _rv = ({ PVal _l4193 = ({ PVal _l4194 = pv_indent; PVal _r4194 = pf_js_emit_expr(pv_state, pn_get(pv_s, pn_str("expr"))); pn_add(_l4194, _r4194); }); PVal _r4193 = pn_str(";\n"); pn_add(_l4193, _r4193); }); return _rv; }
  }
  { PVal _rv = pn_str(""); return _rv; }
  return pn_null();
}

static PVal pf_emit_js_program(PVal pv_entry_path) {
  PVal pv_visited = pn_dict_new();
  PVal pv_fn_nodes = pn_list_new();
  PVal pv_main_stmts = pn_list_new();
  (void)(pf_js_collect(pv_entry_path, pv_visited, pv_fn_nodes, pv_main_stmts, pn_bool(1)));
  PVal pv_fn_names = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4195 = pv_i; PVal _r4195 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l4195, _r4195) < 0); }))) {
    pn_set(pv_fn_names, pn_get(pn_get(pv_fn_nodes, pv_i), pn_str("name")), pn_bool(1));
    pv_i = ({ PVal _l4196 = pv_i; PVal _r4196 = pn_int(1LL); pn_add(_l4196, _r4196); });
  }
  PVal pv_state = ({ PVal _d4197 = pn_dict_new(); pn_dict_set(_d4197, pn_str("fn_names"), pv_fn_names); _d4197; });
  PVal pv_out = pn_str("// Generated by Pano JS backend (pano emit-js / pano web)\n");
  pv_out = ({ PVal _l4198 = pv_out; PVal _r4198 = pn_str("\"use strict\";\n"); pn_add(_l4198, _r4198); });
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4199 = pv_i; PVal _r4199 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l4199, _r4199) < 0); }))) {
    PVal pv_f = pn_get(pv_fn_nodes, pv_i);
    PVal pv_ps = pn_list_new();
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l4200 = pv_j; PVal _r4200 = pn_len(pn_get(pv_f, pn_str("params"))); pn_bool(pn_cmp(_l4200, _r4200) < 0); }))) {
      (void)(pn_list_push(pv_ps, pf_js_var(pn_get(pn_get(pn_get(pv_f, pn_str("params")), pv_j), pn_str("name")))));
      pv_j = ({ PVal _l4201 = pv_j; PVal _r4201 = pn_int(1LL); pn_add(_l4201, _r4201); });
    }
    pv_out = ({ PVal _l4202 = ({ PVal _l4203 = ({ PVal _l4204 = ({ PVal _l4205 = ({ PVal _l4206 = pv_out; PVal _r4206 = pn_str("function "); pn_add(_l4206, _r4206); }); PVal _r4205 = pf_js_fn(pn_get(pv_f, pn_str("name"))); pn_add(_l4205, _r4205); }); PVal _r4204 = pn_str("("); pn_add(_l4204, _r4204); }); PVal _r4203 = pn_join(pv_ps, pn_str(", ")); pn_add(_l4203, _r4203); }); PVal _r4202 = pn_str(") {\n"); pn_add(_l4202, _r4202); });
    PVal pv_b = pn_int(0LL);
    while (pn_truthy(({ PVal _l4207 = pv_b; PVal _r4207 = pn_len(pn_get(pv_f, pn_str("body"))); pn_bool(pn_cmp(_l4207, _r4207) < 0); }))) {
      pv_out = ({ PVal _l4208 = pv_out; PVal _r4208 = pf_js_emit_stmt(pv_state, pn_get(pn_get(pv_f, pn_str("body")), pv_b), pn_str("  "), pn_bool(0)); pn_add(_l4208, _r4208); });
      pv_b = ({ PVal _l4209 = pv_b; PVal _r4209 = pn_int(1LL); pn_add(_l4209, _r4209); });
    }
    pv_out = ({ PVal _l4210 = pv_out; PVal _r4210 = pn_str("}\n"); pn_add(_l4210, _r4210); });
    pv_i = ({ PVal _l4211 = pv_i; PVal _r4211 = pn_int(1LL); pn_add(_l4211, _r4211); });
  }
  pv_out = ({ PVal _l4212 = pv_out; PVal _r4212 = pn_str("\n// --- entry program ---\n"); pn_add(_l4212, _r4212); });
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4213 = pv_i; PVal _r4213 = pn_len(pv_main_stmts); pn_bool(pn_cmp(_l4213, _r4213) < 0); }))) {
    pv_out = ({ PVal _l4214 = pv_out; PVal _r4214 = pf_js_emit_stmt(pv_state, pn_get(pv_main_stmts, pv_i), pn_str(""), pn_bool(1)); pn_add(_l4214, _r4214); });
    pv_i = ({ PVal _l4215 = pv_i; PVal _r4215 = pn_int(1LL); pn_add(_l4215, _r4215); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_emit_js_bundle(PVal pv_entry_path) {
  { PVal _rv = ({ PVal _l4216 = ({ PVal _l4217 = pf_web_runtime_js(); PVal _r4217 = pn_str("\n"); pn_add(_l4217, _r4217); }); PVal _r4216 = pf_emit_js_program(pv_entry_path); pn_add(_l4216, _r4216); }); return _rv; }
  return pn_null();
}

static PVal pf_js_html_escape(PVal pv_text) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4218 = pv_i; PVal _r4218 = pn_len(pv_text); pn_bool(pn_cmp(_l4218, _r4218) < 0); }))) {
    PVal pv_c = pn_substring(pv_text, pv_i, ({ PVal _l4219 = pv_i; PVal _r4219 = pn_int(1LL); pn_add(_l4219, _r4219); }));
    if (pn_truthy(({ PVal _l4220 = pv_c; PVal _r4220 = pn_str("&"); pn_bool(pn_eq(_l4220, _r4220)); }))) {
      pv_out = ({ PVal _l4221 = pv_out; PVal _r4221 = pn_str("&amp;"); pn_add(_l4221, _r4221); });
    } else {
      if (pn_truthy(({ PVal _l4222 = pv_c; PVal _r4222 = pn_str("<"); pn_bool(pn_eq(_l4222, _r4222)); }))) {
        pv_out = ({ PVal _l4223 = pv_out; PVal _r4223 = pn_str("&lt;"); pn_add(_l4223, _r4223); });
      } else {
        if (pn_truthy(({ PVal _l4224 = pv_c; PVal _r4224 = pn_str(">"); pn_bool(pn_eq(_l4224, _r4224)); }))) {
          pv_out = ({ PVal _l4225 = pv_out; PVal _r4225 = pn_str("&gt;"); pn_add(_l4225, _r4225); });
        } else {
          if (pn_truthy(({ PVal _l4226 = pv_c; PVal _r4226 = pn_str("\""); pn_bool(pn_eq(_l4226, _r4226)); }))) {
            pv_out = ({ PVal _l4227 = pv_out; PVal _r4227 = pn_str("&quot;"); pn_add(_l4227, _r4227); });
          } else {
            pv_out = ({ PVal _l4228 = pv_out; PVal _r4228 = pv_c; pn_add(_l4228, _r4228); });
          }
        }
      }
    }
    pv_i = ({ PVal _l4229 = pv_i; PVal _r4229 = pn_int(1LL); pn_add(_l4229, _r4229); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_emit_web_bundle(PVal pv_entry_path, PVal pv_title, PVal pv_width, PVal pv_height) {
  PVal pv_program = pf_emit_js_program(pv_entry_path);
  PVal pv_out = pn_str("<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n");
  pv_out = ({ PVal _l4230 = pv_out; PVal _r4230 = pn_str("<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n"); pn_add(_l4230, _r4230); });
  pv_out = ({ PVal _l4231 = ({ PVal _l4232 = ({ PVal _l4233 = pv_out; PVal _r4233 = pn_str("<title>"); pn_add(_l4233, _r4233); }); PVal _r4232 = pf_js_html_escape(pv_title); pn_add(_l4232, _r4232); }); PVal _r4231 = pn_str("</title>\n"); pn_add(_l4231, _r4231); });
  pv_out = ({ PVal _l4234 = pv_out; PVal _r4234 = pn_str("<style>html,body{margin:0;height:100%;background:#0b0e14;overflow:hidden}#pano-error{font-family:ui-monospace,Menlo,Consolas,monospace}</style>\n"); pn_add(_l4234, _r4234); });
  pv_out = ({ PVal _l4235 = ({ PVal _l4236 = ({ PVal _l4237 = ({ PVal _l4238 = ({ PVal _l4239 = pv_out; PVal _r4239 = pn_str("</head>\n<body data-pano-width=\""); pn_add(_l4239, _r4239); }); PVal _r4238 = pn_to_str(pv_width); pn_add(_l4238, _r4238); }); PVal _r4237 = pn_str("\" data-pano-height=\""); pn_add(_l4237, _r4237); }); PVal _r4236 = pn_to_str(pv_height); pn_add(_l4236, _r4236); }); PVal _r4235 = pn_str("\">\n"); pn_add(_l4235, _r4235); });
  pv_out = ({ PVal _l4240 = ({ PVal _l4241 = ({ PVal _l4242 = ({ PVal _l4243 = ({ PVal _l4244 = pv_out; PVal _r4244 = pn_str("<script>\n"); pn_add(_l4244, _r4244); }); PVal _r4243 = pf_web_runtime_js(); pn_add(_l4243, _r4243); }); PVal _r4242 = pn_str("\n"); pn_add(_l4242, _r4242); }); PVal _r4241 = pv_program; pn_add(_l4241, _r4241); }); PVal _r4240 = pn_str("\n</script>\n</body>\n</html>\n"); pn_add(_l4240, _r4240); });
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_format_source(PVal pv_source) {
  PVal pv_lines = pn_split(pv_source, pn_str("\n"));
  PVal pv_out = pn_list_new();
  PVal pv_blank_run = pn_int(0LL);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4245 = pv_i; PVal _r4245 = pn_len(pv_lines); pn_bool(pn_cmp(_l4245, _r4245) < 0); }))) {
    PVal pv_line = pn_get(pv_lines, pv_i);
    PVal pv_end = pn_len(pv_line);
    while (pn_truthy(({ PVal _a4246 = ({ PVal _l4247 = pv_end; PVal _r4247 = pn_int(0LL); pn_bool(pn_cmp(_l4247, _r4247) > 0); }); pn_truthy(_a4246) ? (({ PVal _o4248 = ({ PVal _o4249 = ({ PVal _l4250 = pn_get(pv_line, ({ PVal _l4251 = pv_end; PVal _r4251 = pn_int(1LL); pn_sub(_l4251, _r4251); })); PVal _r4250 = pn_str(" "); pn_bool(pn_eq(_l4250, _r4250)); }); pn_truthy(_o4249) ? _o4249 : (({ PVal _l4252 = pn_get(pv_line, ({ PVal _l4253 = pv_end; PVal _r4253 = pn_int(1LL); pn_sub(_l4253, _r4253); })); PVal _r4252 = pn_str("\t"); pn_bool(pn_eq(_l4252, _r4252)); })); }); pn_truthy(_o4248) ? _o4248 : (({ PVal _l4254 = pn_get(pv_line, ({ PVal _l4255 = pv_end; PVal _r4255 = pn_int(1LL); pn_sub(_l4255, _r4255); })); PVal _r4254 = pn_str("\r"); pn_bool(pn_eq(_l4254, _r4254)); })); })) : _a4246; }))) {
      pv_end = ({ PVal _l4256 = pv_end; PVal _r4256 = pn_int(1LL); pn_sub(_l4256, _r4256); });
    }
    pv_line = pn_substring(pv_line, pn_int(0LL), pv_end);
    if (pn_truthy(({ PVal _l4257 = pn_len(pv_line); PVal _r4257 = pn_int(0LL); pn_bool(pn_eq(_l4257, _r4257)); }))) {
      pv_blank_run = ({ PVal _l4258 = pv_blank_run; PVal _r4258 = pn_int(1LL); pn_add(_l4258, _r4258); });
      if (pn_truthy(({ PVal _a4259 = ({ PVal _l4260 = pv_blank_run; PVal _r4260 = pn_int(1LL); pn_bool(pn_cmp(_l4260, _r4260) <= 0); }); pn_truthy(_a4259) ? (({ PVal _l4261 = pn_len(pv_out); PVal _r4261 = pn_int(0LL); pn_bool(pn_cmp(_l4261, _r4261) > 0); })) : _a4259; }))) {
        (void)(pn_list_push(pv_out, pn_str("")));
      }
    } else {
      pv_blank_run = pn_int(0LL);
      (void)(pn_list_push(pv_out, pv_line));
    }
    pv_i = ({ PVal _l4262 = pv_i; PVal _r4262 = pn_int(1LL); pn_add(_l4262, _r4262); });
  }
  while (pn_truthy(({ PVal _a4263 = ({ PVal _l4264 = pn_len(pv_out); PVal _r4264 = pn_int(0LL); pn_bool(pn_cmp(_l4264, _r4264) > 0); }); pn_truthy(_a4263) ? (({ PVal _l4265 = pn_get(pv_out, ({ PVal _l4266 = pn_len(pv_out); PVal _r4266 = pn_int(1LL); pn_sub(_l4266, _r4266); })); PVal _r4265 = pn_str(""); pn_bool(pn_eq(_l4265, _r4265)); })) : _a4263; }))) {
    (void)(pn_list_pop(pv_out));
  }
  { PVal _rv = ({ PVal _l4267 = pn_join(pv_out, pn_str("\n")); PVal _r4267 = pn_str("\n"); pn_add(_l4267, _r4267); }); return _rv; }
  return pn_null();
}

static PVal pf_mj_hex_val(PVal pv_ch) {
  PVal pv_c = pn_ord(pv_ch);
  if (pn_truthy(({ PVal _a4268 = ({ PVal _l4269 = pv_c; PVal _r4269 = pn_int(48LL); pn_bool(pn_cmp(_l4269, _r4269) >= 0); }); pn_truthy(_a4268) ? (({ PVal _l4270 = pv_c; PVal _r4270 = pn_int(57LL); pn_bool(pn_cmp(_l4270, _r4270) <= 0); })) : _a4268; }))) {
    { PVal _rv = ({ PVal _l4271 = pv_c; PVal _r4271 = pn_int(48LL); pn_sub(_l4271, _r4271); }); return _rv; }
  }
  if (pn_truthy(({ PVal _a4272 = ({ PVal _l4273 = pv_c; PVal _r4273 = pn_int(65LL); pn_bool(pn_cmp(_l4273, _r4273) >= 0); }); pn_truthy(_a4272) ? (({ PVal _l4274 = pv_c; PVal _r4274 = pn_int(70LL); pn_bool(pn_cmp(_l4274, _r4274) <= 0); })) : _a4272; }))) {
    { PVal _rv = ({ PVal _l4275 = pv_c; PVal _r4275 = pn_int(55LL); pn_sub(_l4275, _r4275); }); return _rv; }
  }
  if (pn_truthy(({ PVal _a4276 = ({ PVal _l4277 = pv_c; PVal _r4277 = pn_int(97LL); pn_bool(pn_cmp(_l4277, _r4277) >= 0); }); pn_truthy(_a4276) ? (({ PVal _l4278 = pv_c; PVal _r4278 = pn_int(102LL); pn_bool(pn_cmp(_l4278, _r4278) <= 0); })) : _a4276; }))) {
    { PVal _rv = ({ PVal _l4279 = pv_c; PVal _r4279 = pn_int(87LL); pn_sub(_l4279, _r4279); }); return _rv; }
  }
  { PVal _rv = pn_neg(pn_int(1LL)); return _rv; }
  return pn_null();
}

static PVal pf_mj_hex2(PVal pv_n) {
  PVal pv_h = pn_str("0123456789abcdef");
  { PVal _rv = ({ PVal _l4280 = pn_get(pv_h, ({ PVal _l4281 = ({ PVal _l4282 = pv_n; PVal _r4282 = pn_int(16LL); pn_fdiv(_l4282, _r4282); }); PVal _r4281 = pn_int(16LL); pn_mod(_l4281, _r4281); })); PVal _r4280 = pn_get(pv_h, ({ PVal _l4283 = pv_n; PVal _r4283 = pn_int(16LL); pn_mod(_l4283, _r4283); })); pn_add(_l4280, _r4280); }); return _rv; }
  return pn_null();
}

static PVal pf_mj_esc(PVal pv_text) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4284 = pv_i; PVal _r4284 = pn_len(pv_text); pn_bool(pn_cmp(_l4284, _r4284) < 0); }))) {
    PVal pv_ch = pn_get(pv_text, pv_i);
    PVal pv_code = pn_ord(pv_ch);
    if (pn_truthy(({ PVal _l4285 = pv_ch; PVal _r4285 = pn_str("\\"); pn_bool(pn_eq(_l4285, _r4285)); }))) {
      pv_out = ({ PVal _l4286 = pv_out; PVal _r4286 = pn_str("\\\\"); pn_add(_l4286, _r4286); });
    } else {
      if (pn_truthy(({ PVal _l4287 = pv_ch; PVal _r4287 = pn_str("\""); pn_bool(pn_eq(_l4287, _r4287)); }))) {
        pv_out = ({ PVal _l4288 = pv_out; PVal _r4288 = pn_str("\\\""); pn_add(_l4288, _r4288); });
      } else {
        if (pn_truthy(({ PVal _l4289 = pv_ch; PVal _r4289 = pn_str("\n"); pn_bool(pn_eq(_l4289, _r4289)); }))) {
          pv_out = ({ PVal _l4290 = pv_out; PVal _r4290 = pn_str("\\n"); pn_add(_l4290, _r4290); });
        } else {
          if (pn_truthy(({ PVal _l4291 = pv_ch; PVal _r4291 = pn_str("\r"); pn_bool(pn_eq(_l4291, _r4291)); }))) {
            pv_out = ({ PVal _l4292 = pv_out; PVal _r4292 = pn_str("\\r"); pn_add(_l4292, _r4292); });
          } else {
            if (pn_truthy(({ PVal _l4293 = pv_ch; PVal _r4293 = pn_str("\t"); pn_bool(pn_eq(_l4293, _r4293)); }))) {
              pv_out = ({ PVal _l4294 = pv_out; PVal _r4294 = pn_str("\\t"); pn_add(_l4294, _r4294); });
            } else {
              if (pn_truthy(({ PVal _l4295 = pv_code; PVal _r4295 = pn_int(8LL); pn_bool(pn_eq(_l4295, _r4295)); }))) {
                pv_out = ({ PVal _l4296 = pv_out; PVal _r4296 = pn_str("\\b"); pn_add(_l4296, _r4296); });
              } else {
                if (pn_truthy(({ PVal _l4297 = pv_code; PVal _r4297 = pn_int(12LL); pn_bool(pn_eq(_l4297, _r4297)); }))) {
                  pv_out = ({ PVal _l4298 = pv_out; PVal _r4298 = pn_str("\\f"); pn_add(_l4298, _r4298); });
                } else {
                  if (pn_truthy(({ PVal _a4299 = ({ PVal _l4300 = pv_code; PVal _r4300 = pn_int(0LL); pn_bool(pn_cmp(_l4300, _r4300) >= 0); }); pn_truthy(_a4299) ? (({ PVal _l4301 = pv_code; PVal _r4301 = pn_int(32LL); pn_bool(pn_cmp(_l4301, _r4301) < 0); })) : _a4299; }))) {
                    pv_out = ({ PVal _l4302 = ({ PVal _l4303 = pv_out; PVal _r4303 = pn_str("\\u00"); pn_add(_l4303, _r4303); }); PVal _r4302 = pf_mj_hex2(pv_code); pn_add(_l4302, _r4302); });
                  } else {
                    pv_out = ({ PVal _l4304 = pv_out; PVal _r4304 = pv_ch; pn_add(_l4304, _r4304); });
                  }
                }
              }
            }
          }
        }
      }
    }
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_mj_dump(PVal pv_v) {
  PVal pv_t = pn_type_of(pv_v);
  if (pn_truthy(({ PVal _l4305 = pv_t; PVal _r4305 = pn_str("null"); pn_bool(pn_eq(_l4305, _r4305)); }))) {
    { PVal _rv = pn_str("null"); return _rv; }
  }
  if (pn_truthy(({ PVal _l4306 = pv_t; PVal _r4306 = pn_str("bool"); pn_bool(pn_eq(_l4306, _r4306)); }))) {
    if (pn_truthy(pv_v)) {
      { PVal _rv = pn_str("true"); return _rv; }
    }
    { PVal _rv = pn_str("false"); return _rv; }
  }
  if (pn_truthy(({ PVal _o4307 = ({ PVal _l4308 = pv_t; PVal _r4308 = pn_str("int"); pn_bool(pn_eq(_l4308, _r4308)); }); pn_truthy(_o4307) ? _o4307 : (({ PVal _l4309 = pv_t; PVal _r4309 = pn_str("float"); pn_bool(pn_eq(_l4309, _r4309)); })); }))) {
    { PVal _rv = pn_to_str(pv_v); return _rv; }
  }
  if (pn_truthy(({ PVal _l4310 = pv_t; PVal _r4310 = pn_str("string"); pn_bool(pn_eq(_l4310, _r4310)); }))) {
    { PVal _rv = ({ PVal _l4311 = ({ PVal _l4312 = pn_str("\""); PVal _r4312 = pf_mj_esc(pv_v); pn_add(_l4312, _r4312); }); PVal _r4311 = pn_str("\""); pn_add(_l4311, _r4311); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l4313 = pv_t; PVal _r4313 = pn_str("array"); pn_bool(pn_eq(_l4313, _r4313)); }))) {
    PVal pv_ps = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l4314 = pv_i; PVal _r4314 = pn_len(pv_v); pn_bool(pn_cmp(_l4314, _r4314) < 0); }))) {
      (void)(pn_list_push(pv_ps, pf_mj_dump(pn_get(pv_v, pv_i))));
      pv_i = pn_add(pv_i, pn_int(1LL));
    }
    { PVal _rv = ({ PVal _l4315 = ({ PVal _l4316 = pn_str("["); PVal _r4316 = pn_join(pv_ps, pn_str(",")); pn_add(_l4316, _r4316); }); PVal _r4315 = pn_str("]"); pn_add(_l4315, _r4315); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l4317 = pv_t; PVal _r4317 = pn_str("dict"); pn_bool(pn_eq(_l4317, _r4317)); }))) {
    PVal pv_ps = pn_list_new();
    { PVal _it4318 = pn_iter_keys(pv_v); for (int64_t _i4318 = 0; _i4318 < _it4318.u.l->len; _i4318++) { PVal pv_k = _it4318.u.l->items[_i4318];
      (void)(pn_list_push(pv_ps, ({ PVal _l4319 = ({ PVal _l4320 = ({ PVal _l4321 = pn_str("\""); PVal _r4321 = pf_mj_esc(pn_to_str(pv_k)); pn_add(_l4321, _r4321); }); PVal _r4320 = pn_str("\":"); pn_add(_l4320, _r4320); }); PVal _r4319 = pf_mj_dump(pn_get(pv_v, pv_k)); pn_add(_l4319, _r4319); })));
    } }
    { PVal _rv = ({ PVal _l4322 = ({ PVal _l4323 = pn_str("{"); PVal _r4323 = pn_join(pv_ps, pn_str(",")); pn_add(_l4323, _r4323); }); PVal _r4322 = pn_str("}"); pn_add(_l4322, _r4322); }); return _rv; }
  }
  { PVal _rv = pn_str("null"); return _rv; }
  return pn_null();
}

static PVal pf_mj_skip(PVal pv_p) {
  PVal pv_s = pn_get(pv_p, pn_str("s"));
  PVal pv_n = pn_get(pv_p, pn_str("n"));
  while (pn_truthy(({ PVal _l4324 = pn_get(pv_p, pn_str("i")); PVal _r4324 = pv_n; pn_bool(pn_cmp(_l4324, _r4324) < 0); }))) {
    PVal pv_ch = pn_get(pv_s, pn_get(pv_p, pn_str("i")));
    if (pn_truthy(({ PVal _o4325 = ({ PVal _o4326 = ({ PVal _o4327 = ({ PVal _l4328 = pv_ch; PVal _r4328 = pn_str(" "); pn_bool(pn_eq(_l4328, _r4328)); }); pn_truthy(_o4327) ? _o4327 : (({ PVal _l4329 = pv_ch; PVal _r4329 = pn_str("\t"); pn_bool(pn_eq(_l4329, _r4329)); })); }); pn_truthy(_o4326) ? _o4326 : (({ PVal _l4330 = pv_ch; PVal _r4330 = pn_str("\r"); pn_bool(pn_eq(_l4330, _r4330)); })); }); pn_truthy(_o4325) ? _o4325 : (({ PVal _l4331 = pv_ch; PVal _r4331 = pn_str("\n"); pn_bool(pn_eq(_l4331, _r4331)); })); }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4332 = pn_get(pv_p, pn_str("i")); PVal _r4332 = pn_int(1LL); pn_add(_l4332, _r4332); }));
    } else {
      break;
    }
  }
  return pn_null();
}

static PVal pf_mj_str(PVal pv_p) {
  PVal pv_s = pn_get(pv_p, pn_str("s"));
  PVal pv_n = pn_get(pv_p, pn_str("n"));
  pn_set(pv_p, pn_str("i"), ({ PVal _l4333 = pn_get(pv_p, pn_str("i")); PVal _r4333 = pn_int(1LL); pn_add(_l4333, _r4333); }));
  PVal pv_out = pn_str("");
  while (pn_truthy(({ PVal _l4334 = pn_get(pv_p, pn_str("i")); PVal _r4334 = pv_n; pn_bool(pn_cmp(_l4334, _r4334) < 0); }))) {
    PVal pv_ch = pn_get(pv_s, pn_get(pv_p, pn_str("i")));
    if (pn_truthy(({ PVal _a4335 = ({ PVal _l4336 = pv_ch; PVal _r4336 = pn_str("\\"); pn_bool(pn_eq(_l4336, _r4336)); }); pn_truthy(_a4335) ? (({ PVal _l4337 = ({ PVal _l4338 = pn_get(pv_p, pn_str("i")); PVal _r4338 = pn_int(1LL); pn_add(_l4338, _r4338); }); PVal _r4337 = pv_n; pn_bool(pn_cmp(_l4337, _r4337) < 0); })) : _a4335; }))) {
      PVal pv_nx = pn_get(pv_s, ({ PVal _l4339 = pn_get(pv_p, pn_str("i")); PVal _r4339 = pn_int(1LL); pn_add(_l4339, _r4339); }));
      if (pn_truthy(({ PVal _l4340 = pv_nx; PVal _r4340 = pn_str("n"); pn_bool(pn_eq(_l4340, _r4340)); }))) {
        pv_out = ({ PVal _l4341 = pv_out; PVal _r4341 = pn_str("\n"); pn_add(_l4341, _r4341); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4342 = pn_get(pv_p, pn_str("i")); PVal _r4342 = pn_int(2LL); pn_add(_l4342, _r4342); }));
        continue;
      }
      if (pn_truthy(({ PVal _l4343 = pv_nx; PVal _r4343 = pn_str("t"); pn_bool(pn_eq(_l4343, _r4343)); }))) {
        pv_out = ({ PVal _l4344 = pv_out; PVal _r4344 = pn_str("\t"); pn_add(_l4344, _r4344); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4345 = pn_get(pv_p, pn_str("i")); PVal _r4345 = pn_int(2LL); pn_add(_l4345, _r4345); }));
        continue;
      }
      if (pn_truthy(({ PVal _l4346 = pv_nx; PVal _r4346 = pn_str("r"); pn_bool(pn_eq(_l4346, _r4346)); }))) {
        pv_out = ({ PVal _l4347 = pv_out; PVal _r4347 = pn_str("\r"); pn_add(_l4347, _r4347); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4348 = pn_get(pv_p, pn_str("i")); PVal _r4348 = pn_int(2LL); pn_add(_l4348, _r4348); }));
        continue;
      }
      if (pn_truthy(({ PVal _l4349 = pv_nx; PVal _r4349 = pn_str("b"); pn_bool(pn_eq(_l4349, _r4349)); }))) {
        pv_out = ({ PVal _l4350 = pv_out; PVal _r4350 = pn_chr(pn_int(8LL)); pn_add(_l4350, _r4350); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4351 = pn_get(pv_p, pn_str("i")); PVal _r4351 = pn_int(2LL); pn_add(_l4351, _r4351); }));
        continue;
      }
      if (pn_truthy(({ PVal _l4352 = pv_nx; PVal _r4352 = pn_str("f"); pn_bool(pn_eq(_l4352, _r4352)); }))) {
        pv_out = ({ PVal _l4353 = pv_out; PVal _r4353 = pn_chr(pn_int(12LL)); pn_add(_l4353, _r4353); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4354 = pn_get(pv_p, pn_str("i")); PVal _r4354 = pn_int(2LL); pn_add(_l4354, _r4354); }));
        continue;
      }
      if (pn_truthy(({ PVal _a4355 = ({ PVal _l4356 = pv_nx; PVal _r4356 = pn_str("u"); pn_bool(pn_eq(_l4356, _r4356)); }); pn_truthy(_a4355) ? (({ PVal _l4357 = ({ PVal _l4358 = pn_get(pv_p, pn_str("i")); PVal _r4358 = pn_int(5LL); pn_add(_l4358, _r4358); }); PVal _r4357 = pv_n; pn_bool(pn_cmp(_l4357, _r4357) < 0); })) : _a4355; }))) {
        PVal pv_d0 = pf_mj_hex_val(pn_get(pv_s, ({ PVal _l4359 = pn_get(pv_p, pn_str("i")); PVal _r4359 = pn_int(2LL); pn_add(_l4359, _r4359); })));
        PVal pv_d1 = pf_mj_hex_val(pn_get(pv_s, ({ PVal _l4360 = pn_get(pv_p, pn_str("i")); PVal _r4360 = pn_int(3LL); pn_add(_l4360, _r4360); })));
        PVal pv_d2 = pf_mj_hex_val(pn_get(pv_s, ({ PVal _l4361 = pn_get(pv_p, pn_str("i")); PVal _r4361 = pn_int(4LL); pn_add(_l4361, _r4361); })));
        PVal pv_d3 = pf_mj_hex_val(pn_get(pv_s, ({ PVal _l4362 = pn_get(pv_p, pn_str("i")); PVal _r4362 = pn_int(5LL); pn_add(_l4362, _r4362); })));
        if (pn_truthy(({ PVal _a4363 = ({ PVal _a4364 = ({ PVal _a4365 = ({ PVal _l4366 = pv_d0; PVal _r4366 = pn_int(0LL); pn_bool(pn_cmp(_l4366, _r4366) >= 0); }); pn_truthy(_a4365) ? (({ PVal _l4367 = pv_d1; PVal _r4367 = pn_int(0LL); pn_bool(pn_cmp(_l4367, _r4367) >= 0); })) : _a4365; }); pn_truthy(_a4364) ? (({ PVal _l4368 = pv_d2; PVal _r4368 = pn_int(0LL); pn_bool(pn_cmp(_l4368, _r4368) >= 0); })) : _a4364; }); pn_truthy(_a4363) ? (({ PVal _l4369 = pv_d3; PVal _r4369 = pn_int(0LL); pn_bool(pn_cmp(_l4369, _r4369) >= 0); })) : _a4363; }))) {
          PVal pv_cp = ({ PVal _l4370 = ({ PVal _l4371 = ({ PVal _l4372 = ({ PVal _l4373 = pv_d0; PVal _r4373 = pn_int(4096LL); pn_mul(_l4373, _r4373); }); PVal _r4372 = ({ PVal _l4374 = pv_d1; PVal _r4374 = pn_int(256LL); pn_mul(_l4374, _r4374); }); pn_add(_l4372, _r4372); }); PVal _r4371 = ({ PVal _l4375 = pv_d2; PVal _r4375 = pn_int(16LL); pn_mul(_l4375, _r4375); }); pn_add(_l4371, _r4371); }); PVal _r4370 = pv_d3; pn_add(_l4370, _r4370); });
          pn_set(pv_p, pn_str("i"), ({ PVal _l4376 = pn_get(pv_p, pn_str("i")); PVal _r4376 = pn_int(6LL); pn_add(_l4376, _r4376); }));
          if (pn_truthy(({ PVal _a4377 = ({ PVal _a4378 = ({ PVal _a4379 = ({ PVal _a4380 = ({ PVal _l4381 = pv_cp; PVal _r4381 = pn_int(55296LL); pn_bool(pn_cmp(_l4381, _r4381) >= 0); }); pn_truthy(_a4380) ? (({ PVal _l4382 = pv_cp; PVal _r4382 = pn_int(56319LL); pn_bool(pn_cmp(_l4382, _r4382) <= 0); })) : _a4380; }); pn_truthy(_a4379) ? (({ PVal _l4383 = ({ PVal _l4384 = pn_get(pv_p, pn_str("i")); PVal _r4384 = pn_int(5LL); pn_add(_l4384, _r4384); }); PVal _r4383 = pv_n; pn_bool(pn_cmp(_l4383, _r4383) < 0); })) : _a4379; }); pn_truthy(_a4378) ? (({ PVal _l4385 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4385 = pn_str("\\"); pn_bool(pn_eq(_l4385, _r4385)); })) : _a4378; }); pn_truthy(_a4377) ? (({ PVal _l4386 = pn_get(pv_s, ({ PVal _l4387 = pn_get(pv_p, pn_str("i")); PVal _r4387 = pn_int(1LL); pn_add(_l4387, _r4387); })); PVal _r4386 = pn_str("u"); pn_bool(pn_eq(_l4386, _r4386)); })) : _a4377; }))) {
            PVal pv_e0 = pf_mj_hex_val(pn_get(pv_s, ({ PVal _l4388 = pn_get(pv_p, pn_str("i")); PVal _r4388 = pn_int(2LL); pn_add(_l4388, _r4388); })));
            PVal pv_e1 = pf_mj_hex_val(pn_get(pv_s, ({ PVal _l4389 = pn_get(pv_p, pn_str("i")); PVal _r4389 = pn_int(3LL); pn_add(_l4389, _r4389); })));
            PVal pv_e2 = pf_mj_hex_val(pn_get(pv_s, ({ PVal _l4390 = pn_get(pv_p, pn_str("i")); PVal _r4390 = pn_int(4LL); pn_add(_l4390, _r4390); })));
            PVal pv_e3 = pf_mj_hex_val(pn_get(pv_s, ({ PVal _l4391 = pn_get(pv_p, pn_str("i")); PVal _r4391 = pn_int(5LL); pn_add(_l4391, _r4391); })));
            if (pn_truthy(({ PVal _a4392 = ({ PVal _a4393 = ({ PVal _a4394 = ({ PVal _l4395 = pv_e0; PVal _r4395 = pn_int(0LL); pn_bool(pn_cmp(_l4395, _r4395) >= 0); }); pn_truthy(_a4394) ? (({ PVal _l4396 = pv_e1; PVal _r4396 = pn_int(0LL); pn_bool(pn_cmp(_l4396, _r4396) >= 0); })) : _a4394; }); pn_truthy(_a4393) ? (({ PVal _l4397 = pv_e2; PVal _r4397 = pn_int(0LL); pn_bool(pn_cmp(_l4397, _r4397) >= 0); })) : _a4393; }); pn_truthy(_a4392) ? (({ PVal _l4398 = pv_e3; PVal _r4398 = pn_int(0LL); pn_bool(pn_cmp(_l4398, _r4398) >= 0); })) : _a4392; }))) {
              PVal pv_low = ({ PVal _l4399 = ({ PVal _l4400 = ({ PVal _l4401 = ({ PVal _l4402 = pv_e0; PVal _r4402 = pn_int(4096LL); pn_mul(_l4402, _r4402); }); PVal _r4401 = ({ PVal _l4403 = pv_e1; PVal _r4403 = pn_int(256LL); pn_mul(_l4403, _r4403); }); pn_add(_l4401, _r4401); }); PVal _r4400 = ({ PVal _l4404 = pv_e2; PVal _r4404 = pn_int(16LL); pn_mul(_l4404, _r4404); }); pn_add(_l4400, _r4400); }); PVal _r4399 = pv_e3; pn_add(_l4399, _r4399); });
              if (pn_truthy(({ PVal _a4405 = ({ PVal _l4406 = pv_low; PVal _r4406 = pn_int(56320LL); pn_bool(pn_cmp(_l4406, _r4406) >= 0); }); pn_truthy(_a4405) ? (({ PVal _l4407 = pv_low; PVal _r4407 = pn_int(57343LL); pn_bool(pn_cmp(_l4407, _r4407) <= 0); })) : _a4405; }))) {
                pv_cp = ({ PVal _l4408 = ({ PVal _l4409 = pn_int(65536LL); PVal _r4409 = ({ PVal _l4410 = ({ PVal _l4411 = pv_cp; PVal _r4411 = pn_int(55296LL); pn_sub(_l4411, _r4411); }); PVal _r4410 = pn_int(1024LL); pn_mul(_l4410, _r4410); }); pn_add(_l4409, _r4409); }); PVal _r4408 = ({ PVal _l4412 = pv_low; PVal _r4412 = pn_int(56320LL); pn_sub(_l4412, _r4412); }); pn_add(_l4408, _r4408); });
                pn_set(pv_p, pn_str("i"), ({ PVal _l4413 = pn_get(pv_p, pn_str("i")); PVal _r4413 = pn_int(6LL); pn_add(_l4413, _r4413); }));
              }
            }
          }
          pv_out = ({ PVal _l4414 = pv_out; PVal _r4414 = pn_chr(pv_cp); pn_add(_l4414, _r4414); });
          continue;
        }
      }
      pv_out = ({ PVal _l4415 = pv_out; PVal _r4415 = pv_nx; pn_add(_l4415, _r4415); });
      pn_set(pv_p, pn_str("i"), ({ PVal _l4416 = pn_get(pv_p, pn_str("i")); PVal _r4416 = pn_int(2LL); pn_add(_l4416, _r4416); }));
      continue;
    }
    if (pn_truthy(({ PVal _l4417 = pv_ch; PVal _r4417 = pn_str("\""); pn_bool(pn_eq(_l4417, _r4417)); }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4418 = pn_get(pv_p, pn_str("i")); PVal _r4418 = pn_int(1LL); pn_add(_l4418, _r4418); }));
      { PVal _rv = pv_out; return _rv; }
    }
    pv_out = ({ PVal _l4419 = pv_out; PVal _r4419 = pv_ch; pn_add(_l4419, _r4419); });
    pn_set(pv_p, pn_str("i"), ({ PVal _l4420 = pn_get(pv_p, pn_str("i")); PVal _r4420 = pn_int(1LL); pn_add(_l4420, _r4420); }));
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_mj_val(PVal pv_p) {
  (void)(pf_mj_skip(pv_p));
  PVal pv_s = pn_get(pv_p, pn_str("s"));
  PVal pv_n = pn_get(pv_p, pn_str("n"));
  if (pn_truthy(({ PVal _l4421 = pn_get(pv_p, pn_str("i")); PVal _r4421 = pv_n; pn_bool(pn_cmp(_l4421, _r4421) >= 0); }))) {
    { PVal _rv = pn_null(); return _rv; }
  }
  PVal pv_ch = pn_get(pv_s, pn_get(pv_p, pn_str("i")));
  if (pn_truthy(({ PVal _l4422 = pv_ch; PVal _r4422 = pn_str("\""); pn_bool(pn_eq(_l4422, _r4422)); }))) {
    { PVal _rv = pf_mj_str(pv_p); return _rv; }
  }
  if (pn_truthy(({ PVal _l4423 = pv_ch; PVal _r4423 = pn_str("["); pn_bool(pn_eq(_l4423, _r4423)); }))) {
    pn_set(pv_p, pn_str("i"), ({ PVal _l4424 = pn_get(pv_p, pn_str("i")); PVal _r4424 = pn_int(1LL); pn_add(_l4424, _r4424); }));
    PVal pv_arr = pn_list_new();
    (void)(pf_mj_skip(pv_p));
    if (pn_truthy(({ PVal _a4425 = ({ PVal _l4426 = pn_get(pv_p, pn_str("i")); PVal _r4426 = pv_n; pn_bool(pn_cmp(_l4426, _r4426) < 0); }); pn_truthy(_a4425) ? (({ PVal _l4427 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4427 = pn_str("]"); pn_bool(pn_eq(_l4427, _r4427)); })) : _a4425; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4428 = pn_get(pv_p, pn_str("i")); PVal _r4428 = pn_int(1LL); pn_add(_l4428, _r4428); }));
      { PVal _rv = pv_arr; return _rv; }
    }
    while (pn_truthy(({ PVal _l4429 = pn_get(pv_p, pn_str("i")); PVal _r4429 = pv_n; pn_bool(pn_cmp(_l4429, _r4429) < 0); }))) {
      (void)(pn_list_push(pv_arr, pf_mj_val(pv_p)));
      (void)(pf_mj_skip(pv_p));
      if (pn_truthy(({ PVal _a4430 = ({ PVal _l4431 = pn_get(pv_p, pn_str("i")); PVal _r4431 = pv_n; pn_bool(pn_cmp(_l4431, _r4431) < 0); }); pn_truthy(_a4430) ? (({ PVal _l4432 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4432 = pn_str(","); pn_bool(pn_eq(_l4432, _r4432)); })) : _a4430; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4433 = pn_get(pv_p, pn_str("i")); PVal _r4433 = pn_int(1LL); pn_add(_l4433, _r4433); }));
        continue;
      }
      if (pn_truthy(({ PVal _a4434 = ({ PVal _l4435 = pn_get(pv_p, pn_str("i")); PVal _r4435 = pv_n; pn_bool(pn_cmp(_l4435, _r4435) < 0); }); pn_truthy(_a4434) ? (({ PVal _l4436 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4436 = pn_str("]"); pn_bool(pn_eq(_l4436, _r4436)); })) : _a4434; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4437 = pn_get(pv_p, pn_str("i")); PVal _r4437 = pn_int(1LL); pn_add(_l4437, _r4437); }));
        break;
      }
      break;
    }
    { PVal _rv = pv_arr; return _rv; }
  }
  if (pn_truthy(({ PVal _l4438 = pv_ch; PVal _r4438 = pn_str("{"); pn_bool(pn_eq(_l4438, _r4438)); }))) {
    pn_set(pv_p, pn_str("i"), ({ PVal _l4439 = pn_get(pv_p, pn_str("i")); PVal _r4439 = pn_int(1LL); pn_add(_l4439, _r4439); }));
    PVal pv_obj = pn_dict_new();
    (void)(pf_mj_skip(pv_p));
    if (pn_truthy(({ PVal _a4440 = ({ PVal _l4441 = pn_get(pv_p, pn_str("i")); PVal _r4441 = pv_n; pn_bool(pn_cmp(_l4441, _r4441) < 0); }); pn_truthy(_a4440) ? (({ PVal _l4442 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4442 = pn_str("}"); pn_bool(pn_eq(_l4442, _r4442)); })) : _a4440; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4443 = pn_get(pv_p, pn_str("i")); PVal _r4443 = pn_int(1LL); pn_add(_l4443, _r4443); }));
      { PVal _rv = pv_obj; return _rv; }
    }
    while (pn_truthy(({ PVal _l4444 = pn_get(pv_p, pn_str("i")); PVal _r4444 = pv_n; pn_bool(pn_cmp(_l4444, _r4444) < 0); }))) {
      (void)(pf_mj_skip(pv_p));
      PVal pv_k = pf_mj_str(pv_p);
      (void)(pf_mj_skip(pv_p));
      if (pn_truthy(({ PVal _a4445 = ({ PVal _l4446 = pn_get(pv_p, pn_str("i")); PVal _r4446 = pv_n; pn_bool(pn_cmp(_l4446, _r4446) < 0); }); pn_truthy(_a4445) ? (({ PVal _l4447 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4447 = pn_str(":"); pn_bool(pn_eq(_l4447, _r4447)); })) : _a4445; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4448 = pn_get(pv_p, pn_str("i")); PVal _r4448 = pn_int(1LL); pn_add(_l4448, _r4448); }));
      }
      pn_set(pv_obj, pv_k, pf_mj_val(pv_p));
      (void)(pf_mj_skip(pv_p));
      if (pn_truthy(({ PVal _a4449 = ({ PVal _l4450 = pn_get(pv_p, pn_str("i")); PVal _r4450 = pv_n; pn_bool(pn_cmp(_l4450, _r4450) < 0); }); pn_truthy(_a4449) ? (({ PVal _l4451 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4451 = pn_str(","); pn_bool(pn_eq(_l4451, _r4451)); })) : _a4449; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4452 = pn_get(pv_p, pn_str("i")); PVal _r4452 = pn_int(1LL); pn_add(_l4452, _r4452); }));
        continue;
      }
      if (pn_truthy(({ PVal _a4453 = ({ PVal _l4454 = pn_get(pv_p, pn_str("i")); PVal _r4454 = pv_n; pn_bool(pn_cmp(_l4454, _r4454) < 0); }); pn_truthy(_a4453) ? (({ PVal _l4455 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4455 = pn_str("}"); pn_bool(pn_eq(_l4455, _r4455)); })) : _a4453; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4456 = pn_get(pv_p, pn_str("i")); PVal _r4456 = pn_int(1LL); pn_add(_l4456, _r4456); }));
        break;
      }
      break;
    }
    { PVal _rv = pv_obj; return _rv; }
  }
  if (pn_truthy(({ PVal _l4457 = pv_ch; PVal _r4457 = pn_str("t"); pn_bool(pn_eq(_l4457, _r4457)); }))) {
    if (pn_truthy(({ PVal _a4458 = ({ PVal _l4459 = ({ PVal _l4460 = pn_get(pv_p, pn_str("i")); PVal _r4460 = pn_int(4LL); pn_add(_l4460, _r4460); }); PVal _r4459 = pv_n; pn_bool(pn_cmp(_l4459, _r4459) <= 0); }); pn_truthy(_a4458) ? (({ PVal _l4461 = pn_substring(pv_s, pn_get(pv_p, pn_str("i")), ({ PVal _l4462 = pn_get(pv_p, pn_str("i")); PVal _r4462 = pn_int(4LL); pn_add(_l4462, _r4462); })); PVal _r4461 = pn_str("true"); pn_bool(pn_eq(_l4461, _r4461)); })) : _a4458; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4463 = pn_get(pv_p, pn_str("i")); PVal _r4463 = pn_int(4LL); pn_add(_l4463, _r4463); }));
      { PVal _rv = pn_bool(1); return _rv; }
    }
    pn_throw_val(pn_str("invalid JSON literal"));
  }
  if (pn_truthy(({ PVal _l4464 = pv_ch; PVal _r4464 = pn_str("f"); pn_bool(pn_eq(_l4464, _r4464)); }))) {
    if (pn_truthy(({ PVal _a4465 = ({ PVal _l4466 = ({ PVal _l4467 = pn_get(pv_p, pn_str("i")); PVal _r4467 = pn_int(5LL); pn_add(_l4467, _r4467); }); PVal _r4466 = pv_n; pn_bool(pn_cmp(_l4466, _r4466) <= 0); }); pn_truthy(_a4465) ? (({ PVal _l4468 = pn_substring(pv_s, pn_get(pv_p, pn_str("i")), ({ PVal _l4469 = pn_get(pv_p, pn_str("i")); PVal _r4469 = pn_int(5LL); pn_add(_l4469, _r4469); })); PVal _r4468 = pn_str("false"); pn_bool(pn_eq(_l4468, _r4468)); })) : _a4465; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4470 = pn_get(pv_p, pn_str("i")); PVal _r4470 = pn_int(5LL); pn_add(_l4470, _r4470); }));
      { PVal _rv = pn_bool(0); return _rv; }
    }
    pn_throw_val(pn_str("invalid JSON literal"));
  }
  if (pn_truthy(({ PVal _l4471 = pv_ch; PVal _r4471 = pn_str("n"); pn_bool(pn_eq(_l4471, _r4471)); }))) {
    if (pn_truthy(({ PVal _a4472 = ({ PVal _l4473 = ({ PVal _l4474 = pn_get(pv_p, pn_str("i")); PVal _r4474 = pn_int(4LL); pn_add(_l4474, _r4474); }); PVal _r4473 = pv_n; pn_bool(pn_cmp(_l4473, _r4473) <= 0); }); pn_truthy(_a4472) ? (({ PVal _l4475 = pn_substring(pv_s, pn_get(pv_p, pn_str("i")), ({ PVal _l4476 = pn_get(pv_p, pn_str("i")); PVal _r4476 = pn_int(4LL); pn_add(_l4476, _r4476); })); PVal _r4475 = pn_str("null"); pn_bool(pn_eq(_l4475, _r4475)); })) : _a4472; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4477 = pn_get(pv_p, pn_str("i")); PVal _r4477 = pn_int(4LL); pn_add(_l4477, _r4477); }));
      { PVal _rv = pn_null(); return _rv; }
    }
    pn_throw_val(pn_str("invalid JSON literal"));
  }
  PVal pv_start = pn_get(pv_p, pn_str("i"));
  if (pn_truthy(({ PVal _l4478 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4478 = pn_str("-"); pn_bool(pn_eq(_l4478, _r4478)); }))) {
    pn_set(pv_p, pn_str("i"), ({ PVal _l4479 = pn_get(pv_p, pn_str("i")); PVal _r4479 = pn_int(1LL); pn_add(_l4479, _r4479); }));
  }
  PVal pv_is_float = pn_bool(0);
  while (pn_truthy(({ PVal _l4480 = pn_get(pv_p, pn_str("i")); PVal _r4480 = pv_n; pn_bool(pn_cmp(_l4480, _r4480) < 0); }))) {
    PVal pv_c = pn_ord(pn_get(pv_s, pn_get(pv_p, pn_str("i"))));
    if (pn_truthy(({ PVal _a4481 = ({ PVal _l4482 = pv_c; PVal _r4482 = pn_int(48LL); pn_bool(pn_cmp(_l4482, _r4482) >= 0); }); pn_truthy(_a4481) ? (({ PVal _l4483 = pv_c; PVal _r4483 = pn_int(57LL); pn_bool(pn_cmp(_l4483, _r4483) <= 0); })) : _a4481; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4484 = pn_get(pv_p, pn_str("i")); PVal _r4484 = pn_int(1LL); pn_add(_l4484, _r4484); }));
    } else {
      break;
    }
  }
  if (pn_truthy(({ PVal _a4485 = ({ PVal _l4486 = pn_get(pv_p, pn_str("i")); PVal _r4486 = pv_n; pn_bool(pn_cmp(_l4486, _r4486) < 0); }); pn_truthy(_a4485) ? (({ PVal _l4487 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4487 = pn_str("."); pn_bool(pn_eq(_l4487, _r4487)); })) : _a4485; }))) {
    pv_is_float = pn_bool(1);
    pn_set(pv_p, pn_str("i"), ({ PVal _l4488 = pn_get(pv_p, pn_str("i")); PVal _r4488 = pn_int(1LL); pn_add(_l4488, _r4488); }));
    while (pn_truthy(({ PVal _l4489 = pn_get(pv_p, pn_str("i")); PVal _r4489 = pv_n; pn_bool(pn_cmp(_l4489, _r4489) < 0); }))) {
      PVal pv_c = pn_ord(pn_get(pv_s, pn_get(pv_p, pn_str("i"))));
      if (pn_truthy(({ PVal _a4490 = ({ PVal _l4491 = pv_c; PVal _r4491 = pn_int(48LL); pn_bool(pn_cmp(_l4491, _r4491) >= 0); }); pn_truthy(_a4490) ? (({ PVal _l4492 = pv_c; PVal _r4492 = pn_int(57LL); pn_bool(pn_cmp(_l4492, _r4492) <= 0); })) : _a4490; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4493 = pn_get(pv_p, pn_str("i")); PVal _r4493 = pn_int(1LL); pn_add(_l4493, _r4493); }));
      } else {
        break;
      }
    }
  }
  if (pn_truthy(({ PVal _a4494 = ({ PVal _l4495 = pn_get(pv_p, pn_str("i")); PVal _r4495 = pv_n; pn_bool(pn_cmp(_l4495, _r4495) < 0); }); pn_truthy(_a4494) ? (({ PVal _o4496 = ({ PVal _l4497 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4497 = pn_str("e"); pn_bool(pn_eq(_l4497, _r4497)); }); pn_truthy(_o4496) ? _o4496 : (({ PVal _l4498 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4498 = pn_str("E"); pn_bool(pn_eq(_l4498, _r4498)); })); })) : _a4494; }))) {
    pv_is_float = pn_bool(1);
    pn_set(pv_p, pn_str("i"), ({ PVal _l4499 = pn_get(pv_p, pn_str("i")); PVal _r4499 = pn_int(1LL); pn_add(_l4499, _r4499); }));
    if (pn_truthy(({ PVal _a4500 = ({ PVal _l4501 = pn_get(pv_p, pn_str("i")); PVal _r4501 = pv_n; pn_bool(pn_cmp(_l4501, _r4501) < 0); }); pn_truthy(_a4500) ? (({ PVal _o4502 = ({ PVal _l4503 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4503 = pn_str("+"); pn_bool(pn_eq(_l4503, _r4503)); }); pn_truthy(_o4502) ? _o4502 : (({ PVal _l4504 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4504 = pn_str("-"); pn_bool(pn_eq(_l4504, _r4504)); })); })) : _a4500; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4505 = pn_get(pv_p, pn_str("i")); PVal _r4505 = pn_int(1LL); pn_add(_l4505, _r4505); }));
    }
    while (pn_truthy(({ PVal _l4506 = pn_get(pv_p, pn_str("i")); PVal _r4506 = pv_n; pn_bool(pn_cmp(_l4506, _r4506) < 0); }))) {
      PVal pv_c = pn_ord(pn_get(pv_s, pn_get(pv_p, pn_str("i"))));
      if (pn_truthy(({ PVal _a4507 = ({ PVal _l4508 = pv_c; PVal _r4508 = pn_int(48LL); pn_bool(pn_cmp(_l4508, _r4508) >= 0); }); pn_truthy(_a4507) ? (({ PVal _l4509 = pv_c; PVal _r4509 = pn_int(57LL); pn_bool(pn_cmp(_l4509, _r4509) <= 0); })) : _a4507; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4510 = pn_get(pv_p, pn_str("i")); PVal _r4510 = pn_int(1LL); pn_add(_l4510, _r4510); }));
      } else {
        break;
      }
    }
  }
  PVal pv_raw_num = pn_substring(pv_s, pv_start, pn_get(pv_p, pn_str("i")));
  if (pn_truthy(({ PVal _o4511 = ({ PVal _l4512 = pn_len(pv_raw_num); PVal _r4512 = pn_int(0LL); pn_bool(pn_eq(_l4512, _r4512)); }); pn_truthy(_o4511) ? _o4511 : (({ PVal _l4513 = pv_raw_num; PVal _r4513 = pn_str("-"); pn_bool(pn_eq(_l4513, _r4513)); })); }))) {
    pn_throw_val(pn_str("invalid JSON number"));
  }
  if (pn_truthy(pv_is_float)) {
    { PVal _rv = pn_to_float(pv_raw_num); return _rv; }
  }
  { PVal _rv = pn_to_int(pv_raw_num); return _rv; }
  return pn_null();
}

static PVal pf_mj_parse(PVal pv_text) {
  { PVal _rv = pf_mj_val(({ PVal _d4514 = pn_dict_new(); pn_dict_set(_d4514, pn_str("s"), pv_text); pn_dict_set(_d4514, pn_str("n"), pn_len(pv_text)); pn_dict_set(_d4514, pn_str("i"), pn_int(0LL)); _d4514; })); return _rv; }
  return pn_null();
}

static PVal pf_mcp_ok(PVal pv_id, PVal pv_result) {
  { PVal _rv = pf_mj_dump(({ PVal _d4515 = pn_dict_new(); pn_dict_set(_d4515, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4515, pn_str("id"), pv_id); pn_dict_set(_d4515, pn_str("result"), pv_result); _d4515; })); return _rv; }
  return pn_null();
}

static PVal pf_mcp_err(PVal pv_id, PVal pv_code, PVal pv_message) {
  { PVal _rv = pf_mj_dump(({ PVal _d4516 = pn_dict_new(); pn_dict_set(_d4516, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4516, pn_str("id"), pv_id); pn_dict_set(_d4516, pn_str("error"), ({ PVal _d4517 = pn_dict_new(); pn_dict_set(_d4517, pn_str("code"), pv_code); pn_dict_set(_d4517, pn_str("message"), pv_message); _d4517; })); _d4516; })); return _rv; }
  return pn_null();
}

static PVal pf_mcp_text_result(PVal pv_id, PVal pv_text, PVal pv_is_err) {
  { PVal _rv = pf_mcp_ok(pv_id, ({ PVal _d4518 = pn_dict_new(); pn_dict_set(_d4518, pn_str("content"), ({ PVal _l4519 = pn_list_new(); pn_list_push(_l4519, ({ PVal _d4520 = pn_dict_new(); pn_dict_set(_d4520, pn_str("type"), pn_str("text")); pn_dict_set(_d4520, pn_str("text"), pv_text); _d4520; })); _l4519; })); pn_dict_set(_d4518, pn_str("isError"), pv_is_err); _d4518; })); return _rv; }
  return pn_null();
}

static PVal pf_mcp_tools_list(void) {
  { PVal _rv = ({ PVal _l4521 = pn_list_new(); pn_list_push(_l4521, ({ PVal _d4522 = pn_dict_new(); pn_dict_set(_d4522, pn_str("name"), pn_str("pano_check")); pn_dict_set(_d4522, pn_str("description"), pn_str("Fast pre-compile static check of Pano source code")); pn_dict_set(_d4522, pn_str("inputSchema"), ({ PVal _d4523 = pn_dict_new(); pn_dict_set(_d4523, pn_str("type"), pn_str("object")); pn_dict_set(_d4523, pn_str("properties"), ({ PVal _d4524 = pn_dict_new(); pn_dict_set(_d4524, pn_str("source"), ({ PVal _d4525 = pn_dict_new(); pn_dict_set(_d4525, pn_str("type"), pn_str("string")); _d4525; })); _d4524; })); pn_dict_set(_d4523, pn_str("required"), ({ PVal _l4526 = pn_list_new(); pn_list_push(_l4526, pn_str("source")); _l4526; })); _d4523; })); _d4522; })); pn_list_push(_l4521, ({ PVal _d4527 = pn_dict_new(); pn_dict_set(_d4527, pn_str("name"), pn_str("pano_ast")); pn_dict_set(_d4527, pn_str("description"), pn_str("Summarize the AST of Pano source code")); pn_dict_set(_d4527, pn_str("inputSchema"), ({ PVal _d4528 = pn_dict_new(); pn_dict_set(_d4528, pn_str("type"), pn_str("object")); pn_dict_set(_d4528, pn_str("properties"), ({ PVal _d4529 = pn_dict_new(); pn_dict_set(_d4529, pn_str("source"), ({ PVal _d4530 = pn_dict_new(); pn_dict_set(_d4530, pn_str("type"), pn_str("string")); _d4530; })); _d4529; })); pn_dict_set(_d4528, pn_str("required"), ({ PVal _l4531 = pn_list_new(); pn_list_push(_l4531, pn_str("source")); _l4531; })); _d4528; })); _d4527; })); pn_list_push(_l4521, ({ PVal _d4532 = pn_dict_new(); pn_dict_set(_d4532, pn_str("name"), pn_str("pano_fmt")); pn_dict_set(_d4532, pn_str("description"), pn_str("Format Pano source code idempotently")); pn_dict_set(_d4532, pn_str("inputSchema"), ({ PVal _d4533 = pn_dict_new(); pn_dict_set(_d4533, pn_str("type"), pn_str("object")); pn_dict_set(_d4533, pn_str("properties"), ({ PVal _d4534 = pn_dict_new(); pn_dict_set(_d4534, pn_str("source"), ({ PVal _d4535 = pn_dict_new(); pn_dict_set(_d4535, pn_str("type"), pn_str("string")); _d4535; })); _d4534; })); pn_dict_set(_d4533, pn_str("required"), ({ PVal _l4536 = pn_list_new(); pn_list_push(_l4536, pn_str("source")); _l4536; })); _d4533; })); _d4532; })); pn_list_push(_l4521, ({ PVal _d4537 = pn_dict_new(); pn_dict_set(_d4537, pn_str("name"), pn_str("pano_doc")); pn_dict_set(_d4537, pn_str("description"), pn_str("List exported functions and constants from Pano source code")); pn_dict_set(_d4537, pn_str("inputSchema"), ({ PVal _d4538 = pn_dict_new(); pn_dict_set(_d4538, pn_str("type"), pn_str("object")); pn_dict_set(_d4538, pn_str("properties"), ({ PVal _d4539 = pn_dict_new(); pn_dict_set(_d4539, pn_str("source"), ({ PVal _d4540 = pn_dict_new(); pn_dict_set(_d4540, pn_str("type"), pn_str("string")); _d4540; })); _d4539; })); pn_dict_set(_d4538, pn_str("required"), ({ PVal _l4541 = pn_list_new(); pn_list_push(_l4541, pn_str("source")); _l4541; })); _d4538; })); _d4537; })); pn_list_push(_l4521, ({ PVal _d4542 = pn_dict_new(); pn_dict_set(_d4542, pn_str("name"), pn_str("pano_version")); pn_dict_set(_d4542, pn_str("description"), pn_str("Return Pano compiler version")); pn_dict_set(_d4542, pn_str("inputSchema"), ({ PVal _d4543 = pn_dict_new(); pn_dict_set(_d4543, pn_str("type"), pn_str("object")); pn_dict_set(_d4543, pn_str("properties"), pn_dict_new()); _d4543; })); _d4542; })); _l4521; }); return _rv; }
  return pn_null();
}

static PVal pf_mcp_handle_tool(PVal pv_id, PVal pv_name, PVal pv_tool_args, PVal pv_version) {
  if (pn_truthy(({ PVal _l4544 = pv_name; PVal _r4544 = pn_str("pano_version"); pn_bool(pn_eq(_l4544, _r4544)); }))) {
    { PVal _rv = pf_mcp_text_result(pv_id, ({ PVal _l4545 = ({ PVal _l4546 = pn_str("pano "); PVal _r4546 = pv_version; pn_add(_l4546, _r4546); }); PVal _r4545 = pn_str(" (Stage-2 self-hosted)"); pn_add(_l4545, _r4545); }), pn_bool(0)); return _rv; }
  }
  if (pn_truthy(({ PVal _o4547 = ({ PVal _l4548 = pn_type_of(pv_tool_args); PVal _r4548 = pn_str("dict"); pn_bool(!pn_eq(_l4548, _r4548)); }); pn_truthy(_o4547) ? _o4547 : (pn_bool(!pn_truthy(pn_dict_has(pv_tool_args, pn_str("source"))))); }))) {
    { PVal _rv = pf_mcp_err(pv_id, pn_neg(pn_int(32602LL)), pn_str("missing required 'source' argument")); return _rv; }
  }
  PVal pv_src = pn_to_str(pn_get(pv_tool_args, pn_str("source")));
  if (pn_truthy(({ PVal _l4549 = pv_name; PVal _r4549 = pn_str("pano_fmt"); pn_bool(pn_eq(_l4549, _r4549)); }))) {
    { PVal _rv = pf_mcp_text_result(pv_id, pf_format_source(pv_src), pn_bool(0)); return _rv; }
  }
  if (pn_truthy(({ PVal _l4550 = pv_name; PVal _r4550 = pn_str("pano_doc"); pn_bool(pn_eq(_l4550, _r4550)); }))) {
    PVal pv_lines = pn_split(pv_src, pn_str("\n"));
    PVal pv_out = pn_list_new();
    PVal pv_li = pn_int(0LL);
    while (pn_truthy(({ PVal _l4551 = pv_li; PVal _r4551 = pn_len(pv_lines); pn_bool(pn_cmp(_l4551, _r4551) < 0); }))) {
      PVal pv_tr = pn_trim(pn_get(pv_lines, pv_li));
      if (pn_truthy(({ PVal _o4552 = pn_starts_with(pv_tr, pn_str("export fn ")); pn_truthy(_o4552) ? _o4552 : (pn_starts_with(pv_tr, pn_str("export let "))); }))) {
        PVal pv_sig = pv_tr;
        PVal pv_brace = pn_index_of(pv_sig, pn_str("{"));
        if (pn_truthy(({ PVal _l4553 = pv_brace; PVal _r4553 = pn_int(0LL); pn_bool(pn_cmp(_l4553, _r4553) > 0); }))) {
          pv_sig = pn_trim(pn_substring(pv_sig, pn_int(0LL), pv_brace));
        }
        (void)(pn_list_push(pv_out, pv_sig));
      }
      pv_li = ({ PVal _l4554 = pv_li; PVal _r4554 = pn_int(1LL); pn_add(_l4554, _r4554); });
    }
    { PVal _rv = pf_mcp_text_result(pv_id, pn_join(pv_out, pn_str("\n")), pn_bool(0)); return _rv; }
  }
  PVal pv_t0 = pn_now();
  PVal pv_ctx = pf_make_context(pn_str("<mcp>"), pv_src);
  PVal pv_toks = pf_tokenize(pv_ctx);
  PVal pv_prog = pf_parse(pv_ctx, pv_toks);
  if (pn_truthy(({ PVal _l4555 = pv_name; PVal _r4555 = pn_str("pano_ast"); pn_bool(pn_eq(_l4555, _r4555)); }))) {
    { PVal _rv = pf_mcp_text_result(pv_id, pf_summarize_program(pv_prog), ({ PVal _l4556 = pn_get(pv_ctx, pn_str("errors")); PVal _r4556 = pn_int(0LL); pn_bool(pn_cmp(_l4556, _r4556) > 0); })); return _rv; }
  }
  if (pn_truthy(({ PVal _l4557 = pv_name; PVal _r4557 = pn_str("pano_check"); pn_bool(pn_eq(_l4557, _r4557)); }))) {
    (void)(pf_check(pv_ctx, pv_prog));
    PVal pv_ms = ({ PVal _l4558 = ({ PVal _l4559 = pn_now(); PVal _r4559 = pv_t0; pn_sub(_l4559, _r4559); }); PVal _r4558 = pn_float(1000.0); pn_mul(_l4558, _r4558); });
    { PVal _rv = pf_mcp_text_result(pv_id, pf_format_json(pv_ctx, pv_ms), ({ PVal _l4560 = pn_get(pv_ctx, pn_str("errors")); PVal _r4560 = pn_int(0LL); pn_bool(pn_cmp(_l4560, _r4560) > 0); })); return _rv; }
  }
  { PVal _rv = pf_mcp_err(pv_id, pn_neg(pn_int(32601LL)), ({ PVal _l4561 = pn_str("unknown tool: "); PVal _r4561 = pv_name; pn_add(_l4561, _r4561); })); return _rv; }
  return pn_null();
}

static PVal pf_run_mcp_server(PVal pv_version) {
  while (pn_truthy(pn_bool(1))) {
    PVal pv_line = pn_stdin_line();
    if (pn_truthy(({ PVal _l4562 = pv_line; PVal _r4562 = pn_null(); pn_bool(pn_eq(_l4562, _r4562)); }))) {
      break;
    }
    PVal pv_trimmed = pn_trim(pv_line);
    if (pn_truthy(({ PVal _l4563 = pn_len(pv_trimmed); PVal _r4563 = pn_int(0LL); pn_bool(pn_eq(_l4563, _r4563)); }))) {
      continue;
    }
    PVal pv_req = pn_null();
    { jmp_buf _jb4564; pn_try_stack[pn_try_top++] = &_jb4564; if (setjmp(_jb4564) == 0) {
      pv_req = pf_mj_parse(pv_trimmed);
      pn_try_top--;
    } else {
      PVal pv_e = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;
      (void)(pn_print((PVal[]){pf_mcp_err(pn_null(), pn_neg(pn_int(32700LL)), pn_str("parse error"))}, 1));
      continue;
    } }
    if (pn_truthy(({ PVal _o4565 = ({ PVal _l4566 = pn_type_of(pv_req); PVal _r4566 = pn_str("dict"); pn_bool(!pn_eq(_l4566, _r4566)); }); pn_truthy(_o4565) ? _o4565 : (pn_bool(!pn_truthy(pn_dict_has(pv_req, pn_str("method"))))); }))) {
      (void)(pn_print((PVal[]){pf_mcp_err(pn_null(), pn_neg(pn_int(32600LL)), pn_str("invalid request"))}, 1));
      continue;
    }
    PVal pv_method = pn_get(pv_req, pn_str("method"));
    PVal pv_id = pn_null();
    if (pn_truthy(pn_dict_has(pv_req, pn_str("id")))) {
      pv_id = pn_get(pv_req, pn_str("id"));
    }
    if (pn_truthy(({ PVal _l4567 = pv_method; PVal _r4567 = pn_str("notifications/initialized"); pn_bool(pn_eq(_l4567, _r4567)); }))) {
      continue;
    }
    if (pn_truthy(({ PVal _l4568 = pv_method; PVal _r4568 = pn_str("initialize"); pn_bool(pn_eq(_l4568, _r4568)); }))) {
      (void)(pn_print((PVal[]){pf_mcp_ok(pv_id, ({ PVal _d4569 = pn_dict_new(); pn_dict_set(_d4569, pn_str("protocolVersion"), pn_str("2024-11-05")); pn_dict_set(_d4569, pn_str("capabilities"), ({ PVal _d4570 = pn_dict_new(); pn_dict_set(_d4570, pn_str("tools"), pn_dict_new()); _d4570; })); pn_dict_set(_d4569, pn_str("serverInfo"), ({ PVal _d4571 = pn_dict_new(); pn_dict_set(_d4571, pn_str("name"), pn_str("pano-mcp")); pn_dict_set(_d4571, pn_str("version"), pv_version); _d4571; })); _d4569; }))}, 1));
      continue;
    }
    if (pn_truthy(({ PVal _l4572 = pv_method; PVal _r4572 = pn_str("tools/list"); pn_bool(pn_eq(_l4572, _r4572)); }))) {
      (void)(pn_print((PVal[]){pf_mcp_ok(pv_id, ({ PVal _d4573 = pn_dict_new(); pn_dict_set(_d4573, pn_str("tools"), pf_mcp_tools_list()); _d4573; }))}, 1));
      continue;
    }
    if (pn_truthy(({ PVal _l4574 = pv_method; PVal _r4574 = pn_str("tools/call"); pn_bool(pn_eq(_l4574, _r4574)); }))) {
      PVal pv_params = pn_get(pv_req, pn_str("params"));
      PVal pv_tname = pn_get(pv_params, pn_str("name"));
      PVal pv_targs = pn_dict_new();
      if (pn_truthy(pn_dict_has(pv_params, pn_str("arguments")))) {
        pv_targs = pn_get(pv_params, pn_str("arguments"));
      }
      (void)(pn_print((PVal[]){pf_mcp_handle_tool(pv_id, pv_tname, pv_targs, pv_version)}, 1));
      continue;
    }
    (void)(pn_print((PVal[]){pf_mcp_err(pv_id, pn_neg(pn_int(32601LL)), ({ PVal _l4575 = pn_str("method not found: "); PVal _r4575 = pn_to_str(pv_method); pn_add(_l4575, _r4575); }))}, 1));
  }
  return pn_null();
}

static PVal pf_lsp_send(PVal pv_msg, PVal pv_framed) {
  PVal pv_body = pf_mj_dump(pv_msg);
  if (pn_truthy(pv_framed)) {
    (void)(pn_stdout_raw(({ PVal _l4576 = ({ PVal _l4577 = ({ PVal _l4578 = pn_str("Content-Length: "); PVal _r4578 = pn_to_str(pn_len(pn_utf8_bytes(pv_body))); pn_add(_l4578, _r4578); }); PVal _r4577 = pn_str("\r\n\r\n"); pn_add(_l4577, _r4577); }); PVal _r4576 = pv_body; pn_add(_l4576, _r4576); })));
  } else {
    (void)(pn_print((PVal[]){pv_body}, 1));
  }
  return pn_null();
}

static PVal pf_lsp_reply(PVal pv_id, PVal pv_result, PVal pv_framed) {
  (void)(pf_lsp_send(({ PVal _d4579 = pn_dict_new(); pn_dict_set(_d4579, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4579, pn_str("id"), pv_id); pn_dict_set(_d4579, pn_str("result"), pv_result); _d4579; }), pv_framed));
  return pn_null();
}

static PVal pf_lsp_error(PVal pv_id, PVal pv_code, PVal pv_message, PVal pv_framed) {
  (void)(pf_lsp_send(({ PVal _d4580 = pn_dict_new(); pn_dict_set(_d4580, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4580, pn_str("id"), pv_id); pn_dict_set(_d4580, pn_str("error"), ({ PVal _d4581 = pn_dict_new(); pn_dict_set(_d4581, pn_str("code"), pv_code); pn_dict_set(_d4581, pn_str("message"), pv_message); _d4581; })); _d4580; }), pv_framed));
  return pn_null();
}

static PVal pf_lsp_publish_diagnostics(PVal pv_uri, PVal pv_source, PVal pv_framed) {
  PVal pv_ctx = pf_make_context(pv_uri, pv_source);
  PVal pv_toks = pf_tokenize(pv_ctx);
  PVal pv_prog = pf_parse(pv_ctx, pv_toks);
  (void)(pf_check(pv_ctx, pv_prog));
  PVal pv_diags = pn_list_new();
  PVal pv_items = pn_get(pv_ctx, pn_str("items"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4582 = pv_i; PVal _r4582 = pn_len(pv_items); pn_bool(pn_cmp(_l4582, _r4582) < 0); }))) {
    PVal pv_d = pn_get(pv_items, pv_i);
    PVal pv_line0 = ({ PVal _l4583 = pn_get(pv_d, pn_str("line")); PVal _r4583 = pn_int(1LL); pn_sub(_l4583, _r4583); });
    PVal pv_col0 = ({ PVal _l4584 = pn_get(pv_d, pn_str("col")); PVal _r4584 = pn_int(1LL); pn_sub(_l4584, _r4584); });
    if (pn_truthy(({ PVal _l4585 = pv_line0; PVal _r4585 = pn_int(0LL); pn_bool(pn_cmp(_l4585, _r4585) < 0); }))) {
      pv_line0 = pn_int(0LL);
    }
    if (pn_truthy(({ PVal _l4586 = pv_col0; PVal _r4586 = pn_int(0LL); pn_bool(pn_cmp(_l4586, _r4586) < 0); }))) {
      pv_col0 = pn_int(0LL);
    }
    PVal pv_sev = pn_int(1LL);
    if (pn_truthy(({ PVal _l4587 = pn_get(pv_d, pn_str("severity")); PVal _r4587 = pn_str("warning"); pn_bool(pn_eq(_l4587, _r4587)); }))) {
      pv_sev = pn_int(2LL);
    }
    PVal pv_message = pn_get(pv_d, pn_str("message"));
    if (pn_truthy(({ PVal _l4588 = pn_len(pn_get(pv_d, pn_str("help"))); PVal _r4588 = pn_int(0LL); pn_bool(pn_cmp(_l4588, _r4588) > 0); }))) {
      pv_message = ({ PVal _l4589 = ({ PVal _l4590 = ({ PVal _l4591 = pv_message; PVal _r4591 = pn_str(" (help: "); pn_add(_l4591, _r4591); }); PVal _r4590 = pn_get(pv_d, pn_str("help")); pn_add(_l4590, _r4590); }); PVal _r4589 = pn_str(")"); pn_add(_l4589, _r4589); });
    }
    (void)(pn_list_push(pv_diags, ({ PVal _d4592 = pn_dict_new(); pn_dict_set(_d4592, pn_str("range"), ({ PVal _d4593 = pn_dict_new(); pn_dict_set(_d4593, pn_str("start"), ({ PVal _d4594 = pn_dict_new(); pn_dict_set(_d4594, pn_str("line"), pv_line0); pn_dict_set(_d4594, pn_str("character"), pv_col0); _d4594; })); pn_dict_set(_d4593, pn_str("end"), ({ PVal _d4595 = pn_dict_new(); pn_dict_set(_d4595, pn_str("line"), pv_line0); pn_dict_set(_d4595, pn_str("character"), ({ PVal _l4596 = pv_col0; PVal _r4596 = pn_int(1LL); pn_add(_l4596, _r4596); })); _d4595; })); _d4593; })); pn_dict_set(_d4592, pn_str("severity"), pv_sev); pn_dict_set(_d4592, pn_str("code"), pn_get(pv_d, pn_str("code"))); pn_dict_set(_d4592, pn_str("source"), pn_str("pano")); pn_dict_set(_d4592, pn_str("message"), pv_message); _d4592; })));
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  (void)(pf_lsp_send(({ PVal _d4597 = pn_dict_new(); pn_dict_set(_d4597, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4597, pn_str("method"), pn_str("textDocument/publishDiagnostics")); pn_dict_set(_d4597, pn_str("params"), ({ PVal _d4598 = pn_dict_new(); pn_dict_set(_d4598, pn_str("uri"), pv_uri); pn_dict_set(_d4598, pn_str("diagnostics"), pv_diags); _d4598; })); _d4597; }), pv_framed));
  return pn_null();
}

static PVal pf_lsp_word_at(PVal pv_source, PVal pv_line0, PVal pv_col0) {
  PVal pv_lines = pn_split(pv_source, pn_str("\n"));
  if (pn_truthy(({ PVal _o4599 = ({ PVal _l4600 = pv_line0; PVal _r4600 = pn_int(0LL); pn_bool(pn_cmp(_l4600, _r4600) < 0); }); pn_truthy(_o4599) ? _o4599 : (({ PVal _l4601 = pv_line0; PVal _r4601 = pn_len(pv_lines); pn_bool(pn_cmp(_l4601, _r4601) >= 0); })); }))) {
    { PVal _rv = pn_str(""); return _rv; }
  }
  PVal pv_line = pn_get(pv_lines, pv_line0);
  PVal pv_n = pn_len(pv_line);
  if (pn_truthy(({ PVal _l4602 = pv_n; PVal _r4602 = pn_int(0LL); pn_bool(pn_eq(_l4602, _r4602)); }))) {
    { PVal _rv = pn_str(""); return _rv; }
  }
  PVal pv_pos = pv_col0;
  if (pn_truthy(({ PVal _l4603 = pv_pos; PVal _r4603 = pv_n; pn_bool(pn_cmp(_l4603, _r4603) >= 0); }))) {
    pv_pos = ({ PVal _l4604 = pv_n; PVal _r4604 = pn_int(1LL); pn_sub(_l4604, _r4604); });
  }
  if (pn_truthy(({ PVal _l4605 = pv_pos; PVal _r4605 = pn_int(0LL); pn_bool(pn_cmp(_l4605, _r4605) < 0); }))) {
    { PVal _rv = pn_str(""); return _rv; }
  }
  PVal pv_s = pv_pos;
  while (pn_truthy(({ PVal _l4606 = pv_s; PVal _r4606 = pn_int(0LL); pn_bool(pn_cmp(_l4606, _r4606) > 0); }))) {
    PVal pv_c = pn_ord(pn_get(pv_line, ({ PVal _l4607 = pv_s; PVal _r4607 = pn_int(1LL); pn_sub(_l4607, _r4607); })));
    if (pn_truthy(({ PVal _o4608 = ({ PVal _o4609 = ({ PVal _o4610 = ({ PVal _a4611 = ({ PVal _l4612 = pv_c; PVal _r4612 = pn_int(65LL); pn_bool(pn_cmp(_l4612, _r4612) >= 0); }); pn_truthy(_a4611) ? (({ PVal _l4613 = pv_c; PVal _r4613 = pn_int(90LL); pn_bool(pn_cmp(_l4613, _r4613) <= 0); })) : _a4611; }); pn_truthy(_o4610) ? _o4610 : (({ PVal _a4614 = ({ PVal _l4615 = pv_c; PVal _r4615 = pn_int(97LL); pn_bool(pn_cmp(_l4615, _r4615) >= 0); }); pn_truthy(_a4614) ? (({ PVal _l4616 = pv_c; PVal _r4616 = pn_int(122LL); pn_bool(pn_cmp(_l4616, _r4616) <= 0); })) : _a4614; })); }); pn_truthy(_o4609) ? _o4609 : (({ PVal _a4617 = ({ PVal _l4618 = pv_c; PVal _r4618 = pn_int(48LL); pn_bool(pn_cmp(_l4618, _r4618) >= 0); }); pn_truthy(_a4617) ? (({ PVal _l4619 = pv_c; PVal _r4619 = pn_int(57LL); pn_bool(pn_cmp(_l4619, _r4619) <= 0); })) : _a4617; })); }); pn_truthy(_o4608) ? _o4608 : (({ PVal _l4620 = pv_c; PVal _r4620 = pn_int(95LL); pn_bool(pn_eq(_l4620, _r4620)); })); }))) {
      pv_s = pn_sub(pv_s, pn_int(1LL));
    } else {
      break;
    }
  }
  PVal pv_e = pv_pos;
  while (pn_truthy(({ PVal _l4621 = pv_e; PVal _r4621 = pv_n; pn_bool(pn_cmp(_l4621, _r4621) < 0); }))) {
    PVal pv_c = pn_ord(pn_get(pv_line, pv_e));
    if (pn_truthy(({ PVal _o4622 = ({ PVal _o4623 = ({ PVal _o4624 = ({ PVal _a4625 = ({ PVal _l4626 = pv_c; PVal _r4626 = pn_int(65LL); pn_bool(pn_cmp(_l4626, _r4626) >= 0); }); pn_truthy(_a4625) ? (({ PVal _l4627 = pv_c; PVal _r4627 = pn_int(90LL); pn_bool(pn_cmp(_l4627, _r4627) <= 0); })) : _a4625; }); pn_truthy(_o4624) ? _o4624 : (({ PVal _a4628 = ({ PVal _l4629 = pv_c; PVal _r4629 = pn_int(97LL); pn_bool(pn_cmp(_l4629, _r4629) >= 0); }); pn_truthy(_a4628) ? (({ PVal _l4630 = pv_c; PVal _r4630 = pn_int(122LL); pn_bool(pn_cmp(_l4630, _r4630) <= 0); })) : _a4628; })); }); pn_truthy(_o4623) ? _o4623 : (({ PVal _a4631 = ({ PVal _l4632 = pv_c; PVal _r4632 = pn_int(48LL); pn_bool(pn_cmp(_l4632, _r4632) >= 0); }); pn_truthy(_a4631) ? (({ PVal _l4633 = pv_c; PVal _r4633 = pn_int(57LL); pn_bool(pn_cmp(_l4633, _r4633) <= 0); })) : _a4631; })); }); pn_truthy(_o4622) ? _o4622 : (({ PVal _l4634 = pv_c; PVal _r4634 = pn_int(95LL); pn_bool(pn_eq(_l4634, _r4634)); })); }))) {
      pv_e = pn_add(pv_e, pn_int(1LL));
    } else {
      break;
    }
  }
  if (pn_truthy(({ PVal _l4635 = pv_e; PVal _r4635 = pv_s; pn_bool(pn_cmp(_l4635, _r4635) <= 0); }))) {
    { PVal _rv = pn_str(""); return _rv; }
  }
  { PVal _rv = pn_substring(pv_line, pv_s, pv_e); return _rv; }
  return pn_null();
}

static PVal pf_lsp_builtin_docs(void) {
  { PVal _rv = ({ PVal _d4636 = pn_dict_new(); pn_dict_set(_d4636, pn_str("print"), pn_str("fn print(values...) -> null \xe2\x80\x94 Write values to stdout and flush.")); pn_dict_set(_d4636, pn_str("len"), pn_str("fn len(x) -> int \xe2\x80\x94 Return length of string, array, or dict.")); pn_dict_set(_d4636, pn_str("str"), pn_str("fn str(x) -> string \xe2\x80\x94 Convert any value to its string representation.")); pn_dict_set(_d4636, pn_str("int"), pn_str("fn int(x) -> int \xe2\x80\x94 Convert string/float/bool to 64-bit integer.")); pn_dict_set(_d4636, pn_str("float"), pn_str("fn float(x) -> float \xe2\x80\x94 Convert string/int to IEEE 754 float.")); pn_dict_set(_d4636, pn_str("type_of"), pn_str("fn type_of(x) -> string \xe2\x80\x94 Return runtime type tag.")); pn_dict_set(_d4636, pn_str("substring"), pn_str("fn substring(s: string, start: int, end: int) -> string")); pn_dict_set(_d4636, pn_str("index_of"), pn_str("fn index_of(s: string, needle: string) -> int")); pn_dict_set(_d4636, pn_str("starts_with"), pn_str("fn starts_with(s: string, prefix: string) -> bool")); pn_dict_set(_d4636, pn_str("ends_with"), pn_str("fn ends_with(s: string, suffix: string) -> bool")); pn_dict_set(_d4636, pn_str("trim"), pn_str("fn trim(s: string) -> string")); pn_dict_set(_d4636, pn_str("read_file"), pn_str("fn read_file(path: string) -> string")); pn_dict_set(_d4636, pn_str("write_file"), pn_str("fn write_file(path: string, content: string) -> null")); pn_dict_set(_d4636, pn_str("append_file"), pn_str("fn append_file(path: string, content: string) -> null")); pn_dict_set(_d4636, pn_str("file_exists"), pn_str("fn file_exists(path: string) -> bool")); pn_dict_set(_d4636, pn_str("list_dir"), pn_str("fn list_dir(path: string) -> array")); pn_dict_set(_d4636, pn_str("make_dir"), pn_str("fn make_dir(path: string) -> bool")); pn_dict_set(_d4636, pn_str("fs_remove"), pn_str("fn fs_remove(path: string) -> bool")); pn_dict_set(_d4636, pn_str("fs_size"), pn_str("fn fs_size(path: string) -> int")); pn_dict_set(_d4636, pn_str("tcp_listen"), pn_str("fn tcp_listen(host: string, port: int) -> int")); pn_dict_set(_d4636, pn_str("tcp_accept"), pn_str("fn tcp_accept(listen_fd: int) -> int")); pn_dict_set(_d4636, pn_str("tcp_connect"), pn_str("fn tcp_connect(host: string, port: int) -> int")); pn_dict_set(_d4636, pn_str("tcp_write"), pn_str("fn tcp_write(fd: int, data: string) -> int")); pn_dict_set(_d4636, pn_str("tcp_read"), pn_str("fn tcp_read(fd: int, max_bytes: int) -> string")); pn_dict_set(_d4636, pn_str("tcp_ready"), pn_str("fn tcp_ready(fd: int, timeout_ms: int) -> bool \xe2\x80\x94 Poll socket readability.")); pn_dict_set(_d4636, pn_str("tcp_bound_port"), pn_str("fn tcp_bound_port(fd: int) -> int \xe2\x80\x94 Return bound port via getsockname().")); pn_dict_set(_d4636, pn_str("fs_rename"), pn_str("fn fs_rename(src: string, dst: string) -> bool \xe2\x80\x94 Atomic POSIX rename().")); pn_dict_set(_d4636, pn_str("fs_is_dir"), pn_str("fn fs_is_dir(path: string) -> bool \xe2\x80\x94 Return true if path is a directory.")); pn_dict_set(_d4636, pn_str("fs_copy"), pn_str("fn fs_copy(src: string, dst: string) -> bool \xe2\x80\x94 Buffered binary file copy.")); pn_dict_set(_d4636, pn_str("tcp_poll_many"), pn_str("fn tcp_poll_many(fds: array, timeout_ms: int) -> array \xe2\x80\x94 Multiplex poll() across sockets.")); pn_dict_set(_d4636, pn_str("env_set"), pn_str("fn env_set(key: string, val: string) -> bool \xe2\x80\x94 Set environment variable.")); pn_dict_set(_d4636, pn_str("env_unset"), pn_str("fn env_unset(key: string) -> bool \xe2\x80\x94 Unset environment variable.")); pn_dict_set(_d4636, pn_str("cwd"), pn_str("fn cwd() -> string \xe2\x80\x94 Return current working directory.")); pn_dict_set(_d4636, pn_str("chdir"), pn_str("fn chdir(path: string) -> bool \xe2\x80\x94 Change working directory.")); pn_dict_set(_d4636, pn_str("getpid"), pn_str("fn getpid() -> int \xe2\x80\x94 Return current process ID.")); pn_dict_set(_d4636, pn_str("mono_ns"), pn_str("fn mono_ns() -> int \xe2\x80\x94 Return CLOCK_MONOTONIC nanoseconds.")); pn_dict_set(_d4636, pn_str("tcp_set_timeout"), pn_str("fn tcp_set_timeout(fd: int, timeout_ms: int) -> null")); pn_dict_set(_d4636, pn_str("tcp_close"), pn_str("fn tcp_close(fd: int) -> null")); pn_dict_set(_d4636, pn_str("random_bytes"), pn_str("fn random_bytes(count: int) -> array \xe2\x80\x94 CSPRNG bytes from /dev/urandom.")); pn_dict_set(_d4636, pn_str("random_int"), pn_str("fn random_int(lo: int, hi: int) -> int \xe2\x80\x94 CSPRNG integer in [lo, hi].")); pn_dict_set(_d4636, pn_str("sleep_ms"), pn_str("fn sleep_ms(ms: int) -> null")); pn_dict_set(_d4636, pn_str("process_run"), pn_str("fn process_run(cmd: string) -> dict \xe2\x80\x94 Execute command via popen.")); pn_dict_set(_d4636, pn_str("stdin_line"), pn_str("fn stdin_line() -> string|null")); pn_dict_set(_d4636, pn_str("stdin_bytes"), pn_str("fn stdin_bytes(count: int) -> string")); pn_dict_set(_d4636, pn_str("stdout_raw"), pn_str("fn stdout_raw(data: string) -> null")); pn_dict_set(_d4636, pn_str("now"), pn_str("fn now() -> float \xe2\x80\x94 Monotonic/epoch seconds.")); pn_dict_set(_d4636, pn_str("args"), pn_str("fn args() -> array \xe2\x80\x94 CLI arguments.")); pn_dict_set(_d4636, pn_str("exit"), pn_str("fn exit(code?: int) -> null")); pn_dict_set(_d4636, pn_str("sqrt"), pn_str("fn sqrt(x: float) -> float")); pn_dict_set(_d4636, pn_str("sin"), pn_str("fn sin(x: float) -> float")); pn_dict_set(_d4636, pn_str("cos"), pn_str("fn cos(x: float) -> float")); pn_dict_set(_d4636, pn_str("tan"), pn_str("fn tan(x: float) -> float")); pn_dict_set(_d4636, pn_str("asin"), pn_str("fn asin(x: float) -> float")); pn_dict_set(_d4636, pn_str("acos"), pn_str("fn acos(x: float) -> float")); pn_dict_set(_d4636, pn_str("atan"), pn_str("fn atan(x: float) -> float")); pn_dict_set(_d4636, pn_str("atan2"), pn_str("fn atan2(y: float, x: float) -> float")); pn_dict_set(_d4636, pn_str("pow"), pn_str("fn pow(x: float, y: float) -> float")); pn_dict_set(_d4636, pn_str("floor"), pn_str("fn floor(x: float) -> int")); pn_dict_set(_d4636, pn_str("ceil"), pn_str("fn ceil(x: float) -> int")); pn_dict_set(_d4636, pn_str("round"), pn_str("fn round(x: float) -> int")); pn_dict_set(_d4636, pn_str("exp"), pn_str("fn exp(x: float) -> float")); pn_dict_set(_d4636, pn_str("log"), pn_str("fn log(x: float) -> float")); pn_dict_set(_d4636, pn_str("webgl_init"), pn_str("fn webgl_init(title: string, width: int, height: int) -> bool \xe2\x80\x94 Initialize WebGL2 canvas & HUD.")); pn_dict_set(_d4636, pn_str("webgl_shader"), pn_str("fn webgl_shader(type: int, src: string) -> int \xe2\x80\x94 Compile GLSL ES 3.00 shader.")); pn_dict_set(_d4636, pn_str("webgl_program"), pn_str("fn webgl_program(vs: int, fs: int) -> int \xe2\x80\x94 Link WebGL2 shader program.")); pn_dict_set(_d4636, pn_str("webgl_use_program"), pn_str("fn webgl_use_program(prog: int) -> null \xe2\x80\x94 Activate program and disable stale attribs.")); pn_dict_set(_d4636, pn_str("webgl_blend_func"), pn_str("fn webgl_blend_func(src: int, dst: int) -> null \xe2\x80\x94 Configure blend factors.")); pn_dict_set(_d4636, pn_str("webgl_depth_mask"), pn_str("fn webgl_depth_mask(enabled: bool) -> null \xe2\x80\x94 Toggle depth buffer writes.")); pn_dict_set(_d4636, pn_str("webgl_buffer_dynamic"), pn_str("fn webgl_buffer_dynamic(data: array) -> int \xe2\x80\x94 Create DYNAMIC_DRAW float buffer.")); pn_dict_set(_d4636, pn_str("webgl_buffer_update"), pn_str("fn webgl_buffer_update(buf: int, data: array) -> null \xe2\x80\x94 Upload updated float data.")); pn_dict_set(_d4636, pn_str("webgl_texture_rgba"), pn_str("fn webgl_texture_rgba(w: int, h: int, pixels: array) -> int \xe2\x80\x94 Upload RGBA8 texture with mipmaps.")); pn_dict_set(_d4636, pn_str("webgl_framebuffer"), pn_str("fn webgl_framebuffer(tex_id: int) -> int \xe2\x80\x94 Create offscreen FBO with depth attachment.")); pn_dict_set(_d4636, pn_str("webgl_bind_framebuffer"), pn_str("fn webgl_bind_framebuffer(fb_id: int) -> null \xe2\x80\x94 Bind FBO (-1 for screen).")); pn_dict_set(_d4636, pn_str("webgl_read_pixel"), pn_str("fn webgl_read_pixel(x: int, y: int) -> array \xe2\x80\x94 Read RGBA pixel bytes.")); pn_dict_set(_d4636, pn_str("webgl_gl_error"), pn_str("fn webgl_gl_error() -> int \xe2\x80\x94 Return current WebGL error code (0 = OK).")); _d4636; }); return _rv; }
  return pn_null();
}

static PVal pf_lsp_fmt_fn_sig(PVal pv_s) {
  PVal pv_ps = pn_list_new();
  PVal pv_j = pn_int(0LL);
  while (pn_truthy(({ PVal _l4637 = pv_j; PVal _r4637 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l4637, _r4637) < 0); }))) {
    PVal pv_p = pn_get(pn_get(pv_s, pn_str("params")), pv_j);
    PVal pv_item = pn_get(pv_p, pn_str("name"));
    if (pn_truthy(({ PVal _l4638 = pn_len(pn_get(pv_p, pn_str("ty"))); PVal _r4638 = pn_int(0LL); pn_bool(pn_cmp(_l4638, _r4638) > 0); }))) {
      pv_item = ({ PVal _l4639 = ({ PVal _l4640 = pv_item; PVal _r4640 = pn_str(": "); pn_add(_l4640, _r4640); }); PVal _r4639 = pn_get(pv_p, pn_str("ty")); pn_add(_l4639, _r4639); });
    }
    (void)(pn_list_push(pv_ps, pv_item));
    pv_j = ({ PVal _l4641 = pv_j; PVal _r4641 = pn_int(1LL); pn_add(_l4641, _r4641); });
  }
  { PVal _rv = ({ PVal _l4642 = ({ PVal _l4643 = ({ PVal _l4644 = ({ PVal _l4645 = ({ PVal _l4646 = pn_str("fn "); PVal _r4646 = pn_get(pv_s, pn_str("name")); pn_add(_l4646, _r4646); }); PVal _r4645 = pn_str("("); pn_add(_l4645, _r4645); }); PVal _r4644 = pn_join(pv_ps, pn_str(", ")); pn_add(_l4644, _r4644); }); PVal _r4643 = pn_str(") -> "); pn_add(_l4643, _r4643); }); PVal _r4642 = pn_get(pv_s, pn_str("ret")); pn_add(_l4642, _r4642); }); return _rv; }
  return pn_null();
}

static PVal pf_lsp_definition(PVal pv_uri, PVal pv_source, PVal pv_line0, PVal pv_col0) {
  PVal pv_word = pf_lsp_word_at(pv_source, pv_line0, pv_col0);
  if (pn_truthy(({ PVal _l4647 = pn_len(pv_word); PVal _r4647 = pn_int(0LL); pn_bool(pn_eq(_l4647, _r4647)); }))) {
    { PVal _rv = pn_null(); return _rv; }
  }
  PVal pv_ctx = pf_make_context(pn_str("<def>"), pv_source);
  PVal pv_prog = pf_parse(pv_ctx, pf_tokenize(pv_ctx));
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4648 = pv_i; PVal _r4648 = pn_len(pv_stmts); pn_bool(pn_cmp(_l4648, _r4648) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    PVal pv_k = pn_get(pv_s, pn_str("k"));
    if (pn_truthy(({ PVal _a4649 = ({ PVal _o4650 = ({ PVal _o4651 = ({ PVal _l4652 = pv_k; PVal _r4652 = pn_str("Fn"); pn_bool(pn_eq(_l4652, _r4652)); }); pn_truthy(_o4651) ? _o4651 : (({ PVal _l4653 = pv_k; PVal _r4653 = pn_str("Struct"); pn_bool(pn_eq(_l4653, _r4653)); })); }); pn_truthy(_o4650) ? _o4650 : (({ PVal _l4654 = pv_k; PVal _r4654 = pn_str("Let"); pn_bool(pn_eq(_l4654, _r4654)); })); }); pn_truthy(_a4649) ? (({ PVal _l4655 = pn_get(pv_s, pn_str("name")); PVal _r4655 = pv_word; pn_bool(pn_eq(_l4655, _r4655)); })) : _a4649; }))) {
      PVal pv_dl = pn_int(0LL);
      if (pn_truthy(({ PVal _a4656 = pn_dict_has(pv_s, pn_str("line")); pn_truthy(_a4656) ? (({ PVal _l4657 = pn_get(pv_s, pn_str("line")); PVal _r4657 = pn_int(0LL); pn_bool(pn_cmp(_l4657, _r4657) > 0); })) : _a4656; }))) {
        pv_dl = ({ PVal _l4658 = pn_get(pv_s, pn_str("line")); PVal _r4658 = pn_int(1LL); pn_sub(_l4658, _r4658); });
      }
      { PVal _rv = ({ PVal _d4659 = pn_dict_new(); pn_dict_set(_d4659, pn_str("uri"), pv_uri); pn_dict_set(_d4659, pn_str("range"), ({ PVal _d4660 = pn_dict_new(); pn_dict_set(_d4660, pn_str("start"), ({ PVal _d4661 = pn_dict_new(); pn_dict_set(_d4661, pn_str("line"), pv_dl); pn_dict_set(_d4661, pn_str("character"), pn_int(0LL)); _d4661; })); pn_dict_set(_d4660, pn_str("end"), ({ PVal _d4662 = pn_dict_new(); pn_dict_set(_d4662, pn_str("line"), pv_dl); pn_dict_set(_d4662, pn_str("character"), pn_len(pv_word)); _d4662; })); _d4660; })); _d4659; }); return _rv; }
    }
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_lsp_hover(PVal pv_source, PVal pv_line0, PVal pv_col0) {
  PVal pv_word = pf_lsp_word_at(pv_source, pv_line0, pv_col0);
  if (pn_truthy(({ PVal _l4663 = pn_len(pv_word); PVal _r4663 = pn_int(0LL); pn_bool(pn_eq(_l4663, _r4663)); }))) {
    { PVal _rv = pn_null(); return _rv; }
  }
  PVal pv_docs = pf_lsp_builtin_docs();
  if (pn_truthy(pn_dict_has(pv_docs, pv_word))) {
    { PVal _rv = ({ PVal _d4664 = pn_dict_new(); pn_dict_set(_d4664, pn_str("contents"), ({ PVal _d4665 = pn_dict_new(); pn_dict_set(_d4665, pn_str("kind"), pn_str("markdown")); pn_dict_set(_d4665, pn_str("value"), ({ PVal _l4666 = ({ PVal _l4667 = pn_str("```pano\n"); PVal _r4667 = pn_get(pv_docs, pv_word); pn_add(_l4667, _r4667); }); PVal _r4666 = pn_str("\n```"); pn_add(_l4666, _r4666); })); _d4665; })); _d4664; }); return _rv; }
  }
  PVal pv_ctx = pf_make_context(pn_str("<hover>"), pv_source);
  PVal pv_toks = pf_tokenize(pv_ctx);
  PVal pv_prog = pf_parse(pv_ctx, pv_toks);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4668 = pv_i; PVal _r4668 = pn_len(pv_stmts); pn_bool(pn_cmp(_l4668, _r4668) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _a4669 = ({ PVal _l4670 = pn_get(pv_s, pn_str("k")); PVal _r4670 = pn_str("Fn"); pn_bool(pn_eq(_l4670, _r4670)); }); pn_truthy(_a4669) ? (({ PVal _l4671 = pn_get(pv_s, pn_str("name")); PVal _r4671 = pv_word; pn_bool(pn_eq(_l4671, _r4671)); })) : _a4669; }))) {
      PVal pv_sig = pf_lsp_fmt_fn_sig(pv_s);
      { PVal _rv = ({ PVal _d4672 = pn_dict_new(); pn_dict_set(_d4672, pn_str("contents"), ({ PVal _d4673 = pn_dict_new(); pn_dict_set(_d4673, pn_str("kind"), pn_str("markdown")); pn_dict_set(_d4673, pn_str("value"), ({ PVal _l4674 = ({ PVal _l4675 = pn_str("```pano\n"); PVal _r4675 = pv_sig; pn_add(_l4675, _r4675); }); PVal _r4674 = pn_str("\n```"); pn_add(_l4674, _r4674); })); _d4673; })); _d4672; }); return _rv; }
    }
    if (pn_truthy(({ PVal _a4676 = ({ PVal _l4677 = pn_get(pv_s, pn_str("k")); PVal _r4677 = pn_str("Struct"); pn_bool(pn_eq(_l4677, _r4677)); }); pn_truthy(_a4676) ? (({ PVal _l4678 = pn_get(pv_s, pn_str("name")); PVal _r4678 = pv_word; pn_bool(pn_eq(_l4678, _r4678)); })) : _a4676; }))) {
      PVal pv_sig = ({ PVal _l4679 = ({ PVal _l4680 = ({ PVal _l4681 = ({ PVal _l4682 = pn_str("struct "); PVal _r4682 = pn_get(pv_s, pn_str("name")); pn_add(_l4682, _r4682); }); PVal _r4681 = pn_str(" ("); pn_add(_l4681, _r4681); }); PVal _r4680 = pn_to_str(pn_len(pn_get(pv_s, pn_str("fields")))); pn_add(_l4680, _r4680); }); PVal _r4679 = pn_str(" fields)"); pn_add(_l4679, _r4679); });
      { PVal _rv = ({ PVal _d4683 = pn_dict_new(); pn_dict_set(_d4683, pn_str("contents"), ({ PVal _d4684 = pn_dict_new(); pn_dict_set(_d4684, pn_str("kind"), pn_str("markdown")); pn_dict_set(_d4684, pn_str("value"), ({ PVal _l4685 = ({ PVal _l4686 = pn_str("```pano\n"); PVal _r4686 = pv_sig; pn_add(_l4686, _r4686); }); PVal _r4685 = pn_str("\n```"); pn_add(_l4685, _r4685); })); _d4684; })); _d4683; }); return _rv; }
    }
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_lsp_completions(PVal pv_source) {
  PVal pv_items = pn_list_new();
  PVal pv_kws = ({ PVal _l4687 = pn_list_new(); pn_list_push(_l4687, pn_str("fn")); pn_list_push(_l4687, pn_str("let")); pn_list_push(_l4687, pn_str("var")); pn_list_push(_l4687, pn_str("const")); pn_list_push(_l4687, pn_str("return")); pn_list_push(_l4687, pn_str("if")); pn_list_push(_l4687, pn_str("else")); pn_list_push(_l4687, pn_str("while")); pn_list_push(_l4687, pn_str("for")); pn_list_push(_l4687, pn_str("in")); pn_list_push(_l4687, pn_str("break")); pn_list_push(_l4687, pn_str("continue")); pn_list_push(_l4687, pn_str("import")); pn_list_push(_l4687, pn_str("export")); pn_list_push(_l4687, pn_str("from")); pn_list_push(_l4687, pn_str("struct")); pn_list_push(_l4687, pn_str("try")); pn_list_push(_l4687, pn_str("catch")); pn_list_push(_l4687, pn_str("throw")); pn_list_push(_l4687, pn_str("and")); pn_list_push(_l4687, pn_str("or")); pn_list_push(_l4687, pn_str("not")); pn_list_push(_l4687, pn_str("div")); pn_list_push(_l4687, pn_str("true")); pn_list_push(_l4687, pn_str("false")); pn_list_push(_l4687, pn_str("null")); _l4687; });
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4688 = pv_i; PVal _r4688 = pn_len(pv_kws); pn_bool(pn_cmp(_l4688, _r4688) < 0); }))) {
    (void)(pn_list_push(pv_items, ({ PVal _d4689 = pn_dict_new(); pn_dict_set(_d4689, pn_str("label"), pn_get(pv_kws, pv_i)); pn_dict_set(_d4689, pn_str("kind"), pn_int(14LL)); _d4689; })));
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  PVal pv_docs = pf_lsp_builtin_docs();
  { PVal _it4690 = pn_iter_keys(pv_docs); for (int64_t _i4690 = 0; _i4690 < _it4690.u.l->len; _i4690++) { PVal pv_b = _it4690.u.l->items[_i4690];
    (void)(pn_list_push(pv_items, ({ PVal _d4691 = pn_dict_new(); pn_dict_set(_d4691, pn_str("label"), pv_b); pn_dict_set(_d4691, pn_str("kind"), pn_int(3LL)); pn_dict_set(_d4691, pn_str("detail"), pn_get(pv_docs, pv_b)); _d4691; })));
  } }
  PVal pv_ctx = pf_make_context(pn_str("<complete>"), pv_source);
  PVal pv_toks = pf_tokenize(pv_ctx);
  PVal pv_prog = pf_parse(pv_ctx, pv_toks);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_j = pn_int(0LL);
  while (pn_truthy(({ PVal _l4692 = pv_j; PVal _r4692 = pn_len(pv_stmts); pn_bool(pn_cmp(_l4692, _r4692) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_j);
    if (pn_truthy(({ PVal _l4693 = pn_get(pv_s, pn_str("k")); PVal _r4693 = pn_str("Fn"); pn_bool(pn_eq(_l4693, _r4693)); }))) {
      (void)(pn_list_push(pv_items, ({ PVal _d4694 = pn_dict_new(); pn_dict_set(_d4694, pn_str("label"), pn_get(pv_s, pn_str("name"))); pn_dict_set(_d4694, pn_str("kind"), pn_int(3LL)); pn_dict_set(_d4694, pn_str("detail"), ({ PVal _l4695 = pn_str("-> "); PVal _r4695 = pn_get(pv_s, pn_str("ret")); pn_add(_l4695, _r4695); })); _d4694; })));
    } else {
      if (pn_truthy(({ PVal _l4696 = pn_get(pv_s, pn_str("k")); PVal _r4696 = pn_str("Struct"); pn_bool(pn_eq(_l4696, _r4696)); }))) {
        (void)(pn_list_push(pv_items, ({ PVal _d4697 = pn_dict_new(); pn_dict_set(_d4697, pn_str("label"), pn_get(pv_s, pn_str("name"))); pn_dict_set(_d4697, pn_str("kind"), pn_int(22LL)); _d4697; })));
      } else {
        if (pn_truthy(({ PVal _l4698 = pn_get(pv_s, pn_str("k")); PVal _r4698 = pn_str("Let"); pn_bool(pn_eq(_l4698, _r4698)); }))) {
          (void)(pn_list_push(pv_items, ({ PVal _d4699 = pn_dict_new(); pn_dict_set(_d4699, pn_str("label"), pn_get(pv_s, pn_str("name"))); pn_dict_set(_d4699, pn_str("kind"), pn_int(6LL)); _d4699; })));
        }
      }
    }
    pv_j = pn_add(pv_j, pn_int(1LL));
  }
  { PVal _rv = pv_items; return _rv; }
  return pn_null();
}

static PVal pf_lsp_symbols(PVal pv_source) {
  PVal pv_syms = pn_list_new();
  PVal pv_ctx = pf_make_context(pn_str("<symbols>"), pv_source);
  PVal pv_toks = pf_tokenize(pv_ctx);
  PVal pv_prog = pf_parse(pv_ctx, pv_toks);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4700 = pv_i; PVal _r4700 = pn_len(pv_stmts); pn_bool(pn_cmp(_l4700, _r4700) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    PVal pv_k = pn_get(pv_s, pn_str("k"));
    if (pn_truthy(({ PVal _o4701 = ({ PVal _o4702 = ({ PVal _l4703 = pv_k; PVal _r4703 = pn_str("Fn"); pn_bool(pn_eq(_l4703, _r4703)); }); pn_truthy(_o4702) ? _o4702 : (({ PVal _l4704 = pv_k; PVal _r4704 = pn_str("Struct"); pn_bool(pn_eq(_l4704, _r4704)); })); }); pn_truthy(_o4701) ? _o4701 : (({ PVal _l4705 = pv_k; PVal _r4705 = pn_str("Let"); pn_bool(pn_eq(_l4705, _r4705)); })); }))) {
      PVal pv_line0 = pn_int(0LL);
      if (pn_truthy(({ PVal _a4706 = pn_dict_has(pv_s, pn_str("line")); pn_truthy(_a4706) ? (({ PVal _l4707 = pn_get(pv_s, pn_str("line")); PVal _r4707 = pn_int(0LL); pn_bool(pn_cmp(_l4707, _r4707) > 0); })) : _a4706; }))) {
        pv_line0 = ({ PVal _l4708 = pn_get(pv_s, pn_str("line")); PVal _r4708 = pn_int(1LL); pn_sub(_l4708, _r4708); });
      }
      PVal pv_skind = pn_int(12LL);
      if (pn_truthy(({ PVal _l4709 = pv_k; PVal _r4709 = pn_str("Struct"); pn_bool(pn_eq(_l4709, _r4709)); }))) {
        pv_skind = pn_int(23LL);
      } else {
        if (pn_truthy(({ PVal _l4710 = pv_k; PVal _r4710 = pn_str("Let"); pn_bool(pn_eq(_l4710, _r4710)); }))) {
          pv_skind = pn_int(13LL);
        }
      }
      (void)(pn_list_push(pv_syms, ({ PVal _d4711 = pn_dict_new(); pn_dict_set(_d4711, pn_str("name"), pn_get(pv_s, pn_str("name"))); pn_dict_set(_d4711, pn_str("kind"), pv_skind); pn_dict_set(_d4711, pn_str("range"), ({ PVal _d4712 = pn_dict_new(); pn_dict_set(_d4712, pn_str("start"), ({ PVal _d4713 = pn_dict_new(); pn_dict_set(_d4713, pn_str("line"), pv_line0); pn_dict_set(_d4713, pn_str("character"), pn_int(0LL)); _d4713; })); pn_dict_set(_d4712, pn_str("end"), ({ PVal _d4714 = pn_dict_new(); pn_dict_set(_d4714, pn_str("line"), pv_line0); pn_dict_set(_d4714, pn_str("character"), pn_int(1LL)); _d4714; })); _d4712; })); pn_dict_set(_d4711, pn_str("selectionRange"), ({ PVal _d4715 = pn_dict_new(); pn_dict_set(_d4715, pn_str("start"), ({ PVal _d4716 = pn_dict_new(); pn_dict_set(_d4716, pn_str("line"), pv_line0); pn_dict_set(_d4716, pn_str("character"), pn_int(0LL)); _d4716; })); pn_dict_set(_d4715, pn_str("end"), ({ PVal _d4717 = pn_dict_new(); pn_dict_set(_d4717, pn_str("line"), pv_line0); pn_dict_set(_d4717, pn_str("character"), pn_int(1LL)); _d4717; })); _d4715; })); _d4711; })));
    }
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  { PVal _rv = pv_syms; return _rv; }
  return pn_null();
}

static PVal pf_lsp_read_message(void) {
  while (pn_truthy(pn_bool(1))) {
    PVal pv_line = pn_stdin_line();
    if (pn_truthy(({ PVal _l4718 = pv_line; PVal _r4718 = pn_null(); pn_bool(pn_eq(_l4718, _r4718)); }))) {
      { PVal _rv = pn_null(); return _rv; }
    }
    PVal pv_tr = pn_trim(pv_line);
    if (pn_truthy(({ PVal _l4719 = pn_len(pv_tr); PVal _r4719 = pn_int(0LL); pn_bool(pn_eq(_l4719, _r4719)); }))) {
      continue;
    }
    if (pn_truthy(pn_starts_with(pv_tr, pn_str("Content-Length:")))) {
      PVal pv_cl_str = pn_trim(pn_substring(pv_tr, pn_int(15LL), pn_len(pv_tr)));
      PVal pv_cl = pn_to_int(pv_cl_str);
      while (pn_truthy(pn_bool(1))) {
        PVal pv_hdr = pn_stdin_line();
        if (pn_truthy(({ PVal _l4720 = pv_hdr; PVal _r4720 = pn_null(); pn_bool(pn_eq(_l4720, _r4720)); }))) {
          { PVal _rv = pn_null(); return _rv; }
        }
        if (pn_truthy(({ PVal _l4721 = pn_len(pn_trim(pv_hdr)); PVal _r4721 = pn_int(0LL); pn_bool(pn_eq(_l4721, _r4721)); }))) {
          break;
        }
      }
      PVal pv_body = pn_stdin_bytes(pv_cl);
      { PVal _rv = ({ PVal _d4722 = pn_dict_new(); pn_dict_set(_d4722, pn_str("body"), pv_body); pn_dict_set(_d4722, pn_str("framed"), pn_bool(1)); _d4722; }); return _rv; }
    }
    { PVal _rv = ({ PVal _d4723 = pn_dict_new(); pn_dict_set(_d4723, pn_str("body"), pv_tr); pn_dict_set(_d4723, pn_str("framed"), pn_bool(0)); _d4723; }); return _rv; }
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_run_lsp_server(PVal pv_version) {
  PVal pv_docs = pn_dict_new();
  PVal pv_shutdown_seen = pn_bool(0);
  while (pn_truthy(pn_bool(1))) {
    PVal pv_msg = pf_lsp_read_message();
    if (pn_truthy(({ PVal _l4724 = pv_msg; PVal _r4724 = pn_null(); pn_bool(pn_eq(_l4724, _r4724)); }))) {
      break;
    }
    PVal pv_framed = pn_get(pv_msg, pn_str("framed"));
    PVal pv_req = pn_null();
    { jmp_buf _jb4725; pn_try_stack[pn_try_top++] = &_jb4725; if (setjmp(_jb4725) == 0) {
      pv_req = pf_mj_parse(pn_get(pv_msg, pn_str("body")));
      pn_try_top--;
    } else {
      PVal pv_e = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;
      (void)(pf_lsp_error(pn_null(), pn_neg(pn_int(32700LL)), pn_str("parse error"), pv_framed));
      continue;
    } }
    if (pn_truthy(({ PVal _o4726 = ({ PVal _l4727 = pn_type_of(pv_req); PVal _r4727 = pn_str("dict"); pn_bool(!pn_eq(_l4727, _r4727)); }); pn_truthy(_o4726) ? _o4726 : (pn_bool(!pn_truthy(pn_dict_has(pv_req, pn_str("method"))))); }))) {
      (void)(pf_lsp_error(pn_null(), pn_neg(pn_int(32600LL)), pn_str("invalid request"), pv_framed));
      continue;
    }
    PVal pv_method = pn_get(pv_req, pn_str("method"));
    PVal pv_id = pn_null();
    PVal pv_has_id = pn_dict_has(pv_req, pn_str("id"));
    if (pn_truthy(pv_has_id)) {
      pv_id = pn_get(pv_req, pn_str("id"));
    }
    if (pn_truthy(({ PVal _l4728 = pv_method; PVal _r4728 = pn_str("initialize"); pn_bool(pn_eq(_l4728, _r4728)); }))) {
      (void)(pf_lsp_reply(pv_id, ({ PVal _d4729 = pn_dict_new(); pn_dict_set(_d4729, pn_str("capabilities"), ({ PVal _d4730 = pn_dict_new(); pn_dict_set(_d4730, pn_str("textDocumentSync"), pn_int(1LL)); pn_dict_set(_d4730, pn_str("hoverProvider"), pn_bool(1)); pn_dict_set(_d4730, pn_str("definitionProvider"), pn_bool(1)); pn_dict_set(_d4730, pn_str("completionProvider"), ({ PVal _d4731 = pn_dict_new(); pn_dict_set(_d4731, pn_str("triggerCharacters"), ({ PVal _l4732 = pn_list_new(); pn_list_push(_l4732, pn_str(".")); pn_list_push(_l4732, pn_str(":")); _l4732; })); _d4731; })); pn_dict_set(_d4730, pn_str("documentFormattingProvider"), pn_bool(1)); pn_dict_set(_d4730, pn_str("documentSymbolProvider"), pn_bool(1)); _d4730; })); pn_dict_set(_d4729, pn_str("serverInfo"), ({ PVal _d4733 = pn_dict_new(); pn_dict_set(_d4733, pn_str("name"), pn_str("pano-lsp")); pn_dict_set(_d4733, pn_str("version"), pv_version); _d4733; })); _d4729; }), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4734 = pv_method; PVal _r4734 = pn_str("initialized"); pn_bool(pn_eq(_l4734, _r4734)); }))) {
      continue;
    }
    if (pn_truthy(({ PVal _l4735 = pv_method; PVal _r4735 = pn_str("shutdown"); pn_bool(pn_eq(_l4735, _r4735)); }))) {
      pv_shutdown_seen = pn_bool(1);
      (void)(pf_lsp_reply(pv_id, pn_null(), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4736 = pv_method; PVal _r4736 = pn_str("exit"); pn_bool(pn_eq(_l4736, _r4736)); }))) {
      if (pn_truthy(pv_shutdown_seen)) {
        (void)(pn_exit(pn_int(0LL)));
      }
      (void)(pn_exit(pn_int(1LL)));
    }
    if (pn_truthy(({ PVal _o4737 = pn_bool(!pn_truthy(pn_dict_has(pv_req, pn_str("params")))); pn_truthy(_o4737) ? _o4737 : (({ PVal _l4738 = pn_type_of(pn_get(pv_req, pn_str("params"))); PVal _r4738 = pn_str("dict"); pn_bool(!pn_eq(_l4738, _r4738)); })); }))) {
      if (pn_truthy(pv_has_id)) {
        (void)(pf_lsp_error(pv_id, pn_neg(pn_int(32602LL)), pn_str("missing params"), pv_framed));
      }
      continue;
    }
    PVal pv_params = pn_get(pv_req, pn_str("params"));
    if (pn_truthy(({ PVal _l4739 = pv_method; PVal _r4739 = pn_str("textDocument/didOpen"); pn_bool(pn_eq(_l4739, _r4739)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_text = pn_get(pv_td, pn_str("text"));
      pn_set(pv_docs, pv_uri, pv_text);
      (void)(pf_lsp_publish_diagnostics(pv_uri, pv_text, pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4740 = pv_method; PVal _r4740 = pn_str("textDocument/didChange"); pn_bool(pn_eq(_l4740, _r4740)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_changes = pn_get(pv_params, pn_str("contentChanges"));
      if (pn_truthy(({ PVal _l4741 = pn_len(pv_changes); PVal _r4741 = pn_int(0LL); pn_bool(pn_cmp(_l4741, _r4741) > 0); }))) {
        PVal pv_text = pn_get(pn_get(pv_changes, pn_int(0LL)), pn_str("text"));
        pn_set(pv_docs, pv_uri, pv_text);
        (void)(pf_lsp_publish_diagnostics(pv_uri, pv_text, pv_framed));
      }
      continue;
    }
    if (pn_truthy(({ PVal _l4742 = pv_method; PVal _r4742 = pn_str("textDocument/didClose"); pn_bool(pn_eq(_l4742, _r4742)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      pn_set(pv_docs, pv_uri, pn_str(""));
      (void)(pf_lsp_send(({ PVal _d4743 = pn_dict_new(); pn_dict_set(_d4743, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4743, pn_str("method"), pn_str("textDocument/publishDiagnostics")); pn_dict_set(_d4743, pn_str("params"), ({ PVal _d4744 = pn_dict_new(); pn_dict_set(_d4744, pn_str("uri"), pv_uri); pn_dict_set(_d4744, pn_str("diagnostics"), pn_list_new()); _d4744; })); _d4743; }), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4745 = pv_method; PVal _r4745 = pn_str("textDocument/hover"); pn_bool(pn_eq(_l4745, _r4745)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_pos = pn_get(pv_params, pn_str("position"));
      PVal pv_src = pn_str("");
      if (pn_truthy(pn_dict_has(pv_docs, pv_uri))) {
        pv_src = pn_get(pv_docs, pv_uri);
      }
      (void)(pf_lsp_reply(pv_id, pf_lsp_hover(pv_src, pn_get(pv_pos, pn_str("line")), pn_get(pv_pos, pn_str("character"))), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4746 = pv_method; PVal _r4746 = pn_str("textDocument/definition"); pn_bool(pn_eq(_l4746, _r4746)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_pos = pn_get(pv_params, pn_str("position"));
      PVal pv_src = pn_str("");
      if (pn_truthy(pn_dict_has(pv_docs, pv_uri))) {
        pv_src = pn_get(pv_docs, pv_uri);
      }
      (void)(pf_lsp_reply(pv_id, pf_lsp_definition(pv_uri, pv_src, pn_get(pv_pos, pn_str("line")), pn_get(pv_pos, pn_str("character"))), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4747 = pv_method; PVal _r4747 = pn_str("textDocument/completion"); pn_bool(pn_eq(_l4747, _r4747)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_src = pn_str("");
      if (pn_truthy(pn_dict_has(pv_docs, pv_uri))) {
        pv_src = pn_get(pv_docs, pv_uri);
      }
      (void)(pf_lsp_reply(pv_id, pf_lsp_completions(pv_src), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4748 = pv_method; PVal _r4748 = pn_str("textDocument/formatting"); pn_bool(pn_eq(_l4748, _r4748)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_src = pn_str("");
      if (pn_truthy(pn_dict_has(pv_docs, pv_uri))) {
        pv_src = pn_get(pv_docs, pv_uri);
      }
      PVal pv_formatted = pf_format_source(pv_src);
      PVal pv_lines = pn_split(pv_src, pn_str("\n"));
      PVal pv_last_line = pn_len(pv_lines);
      if (pn_truthy(({ PVal _l4749 = pv_last_line; PVal _r4749 = pn_int(0LL); pn_bool(pn_cmp(_l4749, _r4749) > 0); }))) {
        pv_last_line = ({ PVal _l4750 = pv_last_line; PVal _r4750 = pn_int(1LL); pn_sub(_l4750, _r4750); });
      }
      (void)(pf_lsp_reply(pv_id, ({ PVal _l4751 = pn_list_new(); pn_list_push(_l4751, ({ PVal _d4752 = pn_dict_new(); pn_dict_set(_d4752, pn_str("range"), ({ PVal _d4753 = pn_dict_new(); pn_dict_set(_d4753, pn_str("start"), ({ PVal _d4754 = pn_dict_new(); pn_dict_set(_d4754, pn_str("line"), pn_int(0LL)); pn_dict_set(_d4754, pn_str("character"), pn_int(0LL)); _d4754; })); pn_dict_set(_d4753, pn_str("end"), ({ PVal _d4755 = pn_dict_new(); pn_dict_set(_d4755, pn_str("line"), ({ PVal _l4756 = pv_last_line; PVal _r4756 = pn_int(1LL); pn_add(_l4756, _r4756); })); pn_dict_set(_d4755, pn_str("character"), pn_int(0LL)); _d4755; })); _d4753; })); pn_dict_set(_d4752, pn_str("newText"), pv_formatted); _d4752; })); _l4751; }), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4757 = pv_method; PVal _r4757 = pn_str("textDocument/documentSymbol"); pn_bool(pn_eq(_l4757, _r4757)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_src = pn_str("");
      if (pn_truthy(pn_dict_has(pv_docs, pv_uri))) {
        pv_src = pn_get(pv_docs, pv_uri);
      }
      (void)(pf_lsp_reply(pv_id, pf_lsp_symbols(pv_src), pv_framed));
      continue;
    }
    if (pn_truthy(pv_has_id)) {
      (void)(pf_lsp_error(pv_id, pn_neg(pn_int(32601LL)), ({ PVal _l4758 = pn_str("method not found: "); PVal _r4758 = pn_to_str(pv_method); pn_add(_l4758, _r4758); }), pv_framed));
    }
  }
  return pn_null();
}

static PVal pf_u32(PVal pv_x) {
  { PVal _rv = pn_bit_and(pv_x, pv_SHA_MASK); return _rv; }
  return pn_null();
}

static PVal pf_rotr32(PVal pv_x, PVal pv_n) {
  PVal pv_v = pf_u32(pv_x);
  { PVal _rv = pf_u32(pn_bit_or(pn_bit_shr(pv_v, pv_n), pn_bit_shl(pv_v, ({ PVal _l4759 = pn_int(32LL); PVal _r4759 = pv_n; pn_sub(_l4759, _r4759); })))); return _rv; }
  return pn_null();
}

static PVal pf_sha256_bytes(PVal pv_input_bytes) {
  PVal pv_data = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4760 = pv_i; PVal _r4760 = pn_len(pv_input_bytes); pn_bool(pn_cmp(_l4760, _r4760) < 0); }))) {
    (void)(pn_list_push(pv_data, pn_bit_and(pn_get(pv_input_bytes, pv_i), pn_int(255LL))));
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  PVal pv_bit_len = ({ PVal _l4761 = pn_len(pv_data); PVal _r4761 = pn_int(8LL); pn_mul(_l4761, _r4761); });
  (void)(pn_list_push(pv_data, pn_int(128LL)));
  while (pn_truthy(({ PVal _l4762 = ({ PVal _l4763 = pn_len(pv_data); PVal _r4763 = pn_int(64LL); pn_mod(_l4763, _r4763); }); PVal _r4762 = pn_int(56LL); pn_bool(!pn_eq(_l4762, _r4762)); }))) {
    (void)(pn_list_push(pv_data, pn_int(0LL)));
  }
  PVal pv_bi = pn_int(7LL);
  while (pn_truthy(({ PVal _l4764 = pv_bi; PVal _r4764 = pn_int(0LL); pn_bool(pn_cmp(_l4764, _r4764) >= 0); }))) {
    (void)(pn_list_push(pv_data, pn_bit_and(pn_bit_shr(pv_bit_len, ({ PVal _l4765 = pv_bi; PVal _r4765 = pn_int(8LL); pn_mul(_l4765, _r4765); })), pn_int(255LL))));
    pv_bi = pn_sub(pv_bi, pn_int(1LL));
  }
  PVal pv_h0 = pn_int(1779033703LL);
  PVal pv_h1 = pn_int(3144134277LL);
  PVal pv_h2 = pn_int(1013904242LL);
  PVal pv_h3 = pn_int(2773480762LL);
  PVal pv_h4 = pn_int(1359893119LL);
  PVal pv_h5 = pn_int(2600822924LL);
  PVal pv_h6 = pn_int(528734635LL);
  PVal pv_h7 = pn_int(1541459225LL);
  PVal pv_off = pn_int(0LL);
  while (pn_truthy(({ PVal _l4766 = pv_off; PVal _r4766 = pn_len(pv_data); pn_bool(pn_cmp(_l4766, _r4766) < 0); }))) {
    PVal pv_w = pn_list_new();
    PVal pv_wi = pn_int(0LL);
    while (pn_truthy(({ PVal _l4767 = pv_wi; PVal _r4767 = pn_int(16LL); pn_bool(pn_cmp(_l4767, _r4767) < 0); }))) {
      PVal pv_p = ({ PVal _l4768 = pv_off; PVal _r4768 = ({ PVal _l4769 = pv_wi; PVal _r4769 = pn_int(4LL); pn_mul(_l4769, _r4769); }); pn_add(_l4768, _r4768); });
      PVal pv_word = pn_bit_or(pn_bit_or(pn_bit_shl(pn_get(pv_data, pv_p), pn_int(24LL)), pn_bit_shl(pn_get(pv_data, ({ PVal _l4770 = pv_p; PVal _r4770 = pn_int(1LL); pn_add(_l4770, _r4770); })), pn_int(16LL))), pn_bit_or(pn_bit_shl(pn_get(pv_data, ({ PVal _l4771 = pv_p; PVal _r4771 = pn_int(2LL); pn_add(_l4771, _r4771); })), pn_int(8LL)), pn_get(pv_data, ({ PVal _l4772 = pv_p; PVal _r4772 = pn_int(3LL); pn_add(_l4772, _r4772); }))));
      (void)(pn_list_push(pv_w, pf_u32(pv_word)));
      pv_wi = pn_add(pv_wi, pn_int(1LL));
    }
    while (pn_truthy(({ PVal _l4773 = pv_wi; PVal _r4773 = pn_int(64LL); pn_bool(pn_cmp(_l4773, _r4773) < 0); }))) {
      PVal pv_s0 = pn_bit_xor(pn_bit_xor(pf_rotr32(pn_get(pv_w, ({ PVal _l4774 = pv_wi; PVal _r4774 = pn_int(15LL); pn_sub(_l4774, _r4774); })), pn_int(7LL)), pf_rotr32(pn_get(pv_w, ({ PVal _l4775 = pv_wi; PVal _r4775 = pn_int(15LL); pn_sub(_l4775, _r4775); })), pn_int(18LL))), pn_bit_shr(pn_get(pv_w, ({ PVal _l4776 = pv_wi; PVal _r4776 = pn_int(15LL); pn_sub(_l4776, _r4776); })), pn_int(3LL)));
      PVal pv_s1 = pn_bit_xor(pn_bit_xor(pf_rotr32(pn_get(pv_w, ({ PVal _l4777 = pv_wi; PVal _r4777 = pn_int(2LL); pn_sub(_l4777, _r4777); })), pn_int(17LL)), pf_rotr32(pn_get(pv_w, ({ PVal _l4778 = pv_wi; PVal _r4778 = pn_int(2LL); pn_sub(_l4778, _r4778); })), pn_int(19LL))), pn_bit_shr(pn_get(pv_w, ({ PVal _l4779 = pv_wi; PVal _r4779 = pn_int(2LL); pn_sub(_l4779, _r4779); })), pn_int(10LL)));
      (void)(pn_list_push(pv_w, pf_u32(({ PVal _l4780 = ({ PVal _l4781 = ({ PVal _l4782 = pn_get(pv_w, ({ PVal _l4783 = pv_wi; PVal _r4783 = pn_int(16LL); pn_sub(_l4783, _r4783); })); PVal _r4782 = pv_s0; pn_add(_l4782, _r4782); }); PVal _r4781 = pn_get(pv_w, ({ PVal _l4784 = pv_wi; PVal _r4784 = pn_int(7LL); pn_sub(_l4784, _r4784); })); pn_add(_l4781, _r4781); }); PVal _r4780 = pv_s1; pn_add(_l4780, _r4780); }))));
      pv_wi = pn_add(pv_wi, pn_int(1LL));
    }
    PVal pv_a = pv_h0;
    PVal pv_b = pv_h1;
    PVal pv_c = pv_h2;
    PVal pv_d = pv_h3;
    PVal pv_e = pv_h4;
    PVal pv_f = pv_h5;
    PVal pv_g = pv_h6;
    PVal pv_h = pv_h7;
    PVal pv_r = pn_int(0LL);
    while (pn_truthy(({ PVal _l4785 = pv_r; PVal _r4785 = pn_int(64LL); pn_bool(pn_cmp(_l4785, _r4785) < 0); }))) {
      PVal pv_S1 = pn_bit_xor(pn_bit_xor(pf_rotr32(pv_e, pn_int(6LL)), pf_rotr32(pv_e, pn_int(11LL))), pf_rotr32(pv_e, pn_int(25LL)));
      PVal pv_ch = pn_bit_xor(pn_bit_and(pv_e, pv_f), pn_bit_and(pf_u32(pn_bit_not(pv_e)), pv_g));
      PVal pv_t1 = pf_u32(({ PVal _l4786 = ({ PVal _l4787 = ({ PVal _l4788 = ({ PVal _l4789 = pv_h; PVal _r4789 = pv_S1; pn_add(_l4789, _r4789); }); PVal _r4788 = pv_ch; pn_add(_l4788, _r4788); }); PVal _r4787 = pn_get(pv_SHA_K, pv_r); pn_add(_l4787, _r4787); }); PVal _r4786 = pn_get(pv_w, pv_r); pn_add(_l4786, _r4786); }));
      PVal pv_S0 = pn_bit_xor(pn_bit_xor(pf_rotr32(pv_a, pn_int(2LL)), pf_rotr32(pv_a, pn_int(13LL))), pf_rotr32(pv_a, pn_int(22LL)));
      PVal pv_maj = pn_bit_xor(pn_bit_xor(pn_bit_and(pv_a, pv_b), pn_bit_and(pv_a, pv_c)), pn_bit_and(pv_b, pv_c));
      PVal pv_t2 = pf_u32(({ PVal _l4790 = pv_S0; PVal _r4790 = pv_maj; pn_add(_l4790, _r4790); }));
      pv_h = pv_g;
      pv_g = pv_f;
      pv_f = pv_e;
      pv_e = pf_u32(({ PVal _l4791 = pv_d; PVal _r4791 = pv_t1; pn_add(_l4791, _r4791); }));
      pv_d = pv_c;
      pv_c = pv_b;
      pv_b = pv_a;
      pv_a = pf_u32(({ PVal _l4792 = pv_t1; PVal _r4792 = pv_t2; pn_add(_l4792, _r4792); }));
      pv_r = pn_add(pv_r, pn_int(1LL));
    }
    pv_h0 = pf_u32(({ PVal _l4793 = pv_h0; PVal _r4793 = pv_a; pn_add(_l4793, _r4793); }));
    pv_h1 = pf_u32(({ PVal _l4794 = pv_h1; PVal _r4794 = pv_b; pn_add(_l4794, _r4794); }));
    pv_h2 = pf_u32(({ PVal _l4795 = pv_h2; PVal _r4795 = pv_c; pn_add(_l4795, _r4795); }));
    pv_h3 = pf_u32(({ PVal _l4796 = pv_h3; PVal _r4796 = pv_d; pn_add(_l4796, _r4796); }));
    pv_h4 = pf_u32(({ PVal _l4797 = pv_h4; PVal _r4797 = pv_e; pn_add(_l4797, _r4797); }));
    pv_h5 = pf_u32(({ PVal _l4798 = pv_h5; PVal _r4798 = pv_f; pn_add(_l4798, _r4798); }));
    pv_h6 = pf_u32(({ PVal _l4799 = pv_h6; PVal _r4799 = pv_g; pn_add(_l4799, _r4799); }));
    pv_h7 = pf_u32(({ PVal _l4800 = pv_h7; PVal _r4800 = pv_h; pn_add(_l4800, _r4800); }));
    pv_off = pn_add(pv_off, pn_int(64LL));
  }
  PVal pv_words = ({ PVal _l4801 = pn_list_new(); pn_list_push(_l4801, pv_h0); pn_list_push(_l4801, pv_h1); pn_list_push(_l4801, pv_h2); pn_list_push(_l4801, pv_h3); pn_list_push(_l4801, pv_h4); pn_list_push(_l4801, pv_h5); pn_list_push(_l4801, pv_h6); pn_list_push(_l4801, pv_h7); _l4801; });
  PVal pv_out = pn_list_new();
  PVal pv_j = pn_int(0LL);
  while (pn_truthy(({ PVal _l4802 = pv_j; PVal _r4802 = pn_int(8LL); pn_bool(pn_cmp(_l4802, _r4802) < 0); }))) {
    PVal pv_val = pn_get(pv_words, pv_j);
    (void)(pn_list_push(pv_out, pn_bit_and(pn_bit_shr(pv_val, pn_int(24LL)), pn_int(255LL))));
    (void)(pn_list_push(pv_out, pn_bit_and(pn_bit_shr(pv_val, pn_int(16LL)), pn_int(255LL))));
    (void)(pn_list_push(pv_out, pn_bit_and(pn_bit_shr(pv_val, pn_int(8LL)), pn_int(255LL))));
    (void)(pn_list_push(pv_out, pn_bit_and(pv_val, pn_int(255LL))));
    pv_j = pn_add(pv_j, pn_int(1LL));
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_bytes_to_hex(PVal pv_bytes) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4803 = pv_i; PVal _r4803 = pn_len(pv_bytes); pn_bool(pn_cmp(_l4803, _r4803) < 0); }))) {
    PVal pv_b = pn_bit_and(pn_get(pv_bytes, pv_i), pn_int(255LL));
    pv_out = ({ PVal _l4804 = ({ PVal _l4805 = pv_out; PVal _r4805 = pn_get(pv_SHA_HEX, pn_bit_shr(pv_b, pn_int(4LL))); pn_add(_l4805, _r4805); }); PVal _r4804 = pn_get(pv_SHA_HEX, pn_bit_and(pv_b, pn_int(15LL))); pn_add(_l4804, _r4804); });
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_sha256_hex(PVal pv_text) {
  { PVal _rv = pf_bytes_to_hex(pf_sha256_bytes(pn_utf8_bytes(pv_text))); return _rv; }
  return pn_null();
}

static PVal pf_hmac_sha256_bytes(PVal pv_key_bytes, PVal pv_msg_bytes) {
  PVal pv_k = pn_list_new();
  if (pn_truthy(({ PVal _l4806 = pn_len(pv_key_bytes); PVal _r4806 = pn_int(64LL); pn_bool(pn_cmp(_l4806, _r4806) > 0); }))) {
    pv_k = pf_sha256_bytes(pv_key_bytes);
  } else {
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l4807 = pv_i; PVal _r4807 = pn_len(pv_key_bytes); pn_bool(pn_cmp(_l4807, _r4807) < 0); }))) {
      (void)(pn_list_push(pv_k, pn_get(pv_key_bytes, pv_i)));
      pv_i = pn_add(pv_i, pn_int(1LL));
    }
  }
  while (pn_truthy(({ PVal _l4808 = pn_len(pv_k); PVal _r4808 = pn_int(64LL); pn_bool(pn_cmp(_l4808, _r4808) < 0); }))) {
    (void)(pn_list_push(pv_k, pn_int(0LL)));
  }
  PVal pv_inner = pn_list_new();
  PVal pv_outer = pn_list_new();
  PVal pv_j = pn_int(0LL);
  while (pn_truthy(({ PVal _l4809 = pv_j; PVal _r4809 = pn_int(64LL); pn_bool(pn_cmp(_l4809, _r4809) < 0); }))) {
    (void)(pn_list_push(pv_inner, pn_bit_xor(pn_get(pv_k, pv_j), pn_int(54LL))));
    (void)(pn_list_push(pv_outer, pn_bit_xor(pn_get(pv_k, pv_j), pn_int(92LL))));
    pv_j = pn_add(pv_j, pn_int(1LL));
  }
  PVal pv_m = pn_int(0LL);
  while (pn_truthy(({ PVal _l4810 = pv_m; PVal _r4810 = pn_len(pv_msg_bytes); pn_bool(pn_cmp(_l4810, _r4810) < 0); }))) {
    (void)(pn_list_push(pv_inner, pn_get(pv_msg_bytes, pv_m)));
    pv_m = pn_add(pv_m, pn_int(1LL));
  }
  PVal pv_ih = pf_sha256_bytes(pv_inner);
  PVal pv_q = pn_int(0LL);
  while (pn_truthy(({ PVal _l4811 = pv_q; PVal _r4811 = pn_len(pv_ih); pn_bool(pn_cmp(_l4811, _r4811) < 0); }))) {
    (void)(pn_list_push(pv_outer, pn_get(pv_ih, pv_q)));
    pv_q = pn_add(pv_q, pn_int(1LL));
  }
  { PVal _rv = pf_sha256_bytes(pv_outer); return _rv; }
  return pn_null();
}

static PVal pf_hmac_sha256_hex(PVal pv_key, PVal pv_message) {
  { PVal _rv = pf_bytes_to_hex(pf_hmac_sha256_bytes(pn_utf8_bytes(pv_key), pn_utf8_bytes(pv_message))); return _rv; }
  return pn_null();
}

static PVal pf_pkc_join(PVal pv_dir, PVal pv_name) {
  if (pn_truthy(({ PVal _o4812 = ({ PVal _l4813 = pv_dir; PVal _r4813 = pn_str("."); pn_bool(pn_eq(_l4813, _r4813)); }); pn_truthy(_o4812) ? _o4812 : (({ PVal _l4814 = pn_len(pv_dir); PVal _r4814 = pn_int(0LL); pn_bool(pn_eq(_l4814, _r4814)); })); }))) {
    { PVal _rv = pv_name; return _rv; }
  }
  if (pn_truthy(pn_ends_with(pv_dir, pn_str("/")))) {
    { PVal _rv = ({ PVal _l4815 = pv_dir; PVal _r4815 = pv_name; pn_add(_l4815, _r4815); }); return _rv; }
  }
  { PVal _rv = ({ PVal _l4816 = ({ PVal _l4817 = pv_dir; PVal _r4817 = pn_str("/"); pn_add(_l4817, _r4817); }); PVal _r4816 = pv_name; pn_add(_l4816, _r4816); }); return _rv; }
  return pn_null();
}

static PVal pf_pkc_sort_strings(PVal pv_items) {
  PVal pv_out = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4818 = pv_i; PVal _r4818 = pn_len(pv_items); pn_bool(pn_cmp(_l4818, _r4818) < 0); }))) {
    (void)(pn_list_push(pv_out, pn_get(pv_items, pv_i)));
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  PVal pv_a = pn_int(0LL);
  while (pn_truthy(({ PVal _l4819 = pv_a; PVal _r4819 = pn_len(pv_out); pn_bool(pn_cmp(_l4819, _r4819) < 0); }))) {
    PVal pv_b = ({ PVal _l4820 = pv_a; PVal _r4820 = pn_int(1LL); pn_add(_l4820, _r4820); });
    while (pn_truthy(({ PVal _l4821 = pv_b; PVal _r4821 = pn_len(pv_out); pn_bool(pn_cmp(_l4821, _r4821) < 0); }))) {
      if (pn_truthy(({ PVal _l4822 = pn_get(pv_out, pv_b); PVal _r4822 = pn_get(pv_out, pv_a); pn_bool(pn_cmp(_l4822, _r4822) < 0); }))) {
        PVal pv_tmp = pn_get(pv_out, pv_a);
        pn_set(pv_out, pv_a, pn_get(pv_out, pv_b));
        pn_set(pv_out, pv_b, pv_tmp);
      }
      pv_b = pn_add(pv_b, pn_int(1LL));
    }
    pv_a = pn_add(pv_a, pn_int(1LL));
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_pkc_init(PVal pv_argv) {
  PVal pv_name = pn_str("pano-app");
  if (pn_truthy(({ PVal _l4823 = pn_len(pv_argv); PVal _r4823 = pn_int(3LL); pn_bool(pn_cmp(_l4823, _r4823) >= 0); }))) {
    pv_name = pn_get(pv_argv, pn_int(2LL));
  }
  PVal pv_manifest_path = pn_str("pano.toml");
  if (pn_truthy(pn_file_exists(pv_manifest_path))) {
    (void)(pn_print((PVal[]){({ PVal _l4824 = ({ PVal _l4825 = pn_str("error: "); PVal _r4825 = pv_manifest_path; pn_add(_l4825, _r4825); }); PVal _r4824 = pn_str(" already exists"); pn_add(_l4824, _r4824); })}, 1));
    { PVal _rv = pn_int(1LL); return _rv; }
  }
  PVal pv_content = ({ PVal _l4826 = ({ PVal _l4827 = pn_str("[package]\nname = \""); PVal _r4827 = pv_name; pn_add(_l4827, _r4827); }); PVal _r4826 = pn_str("\"\nversion = \"0.1.0\"\nentry = \"main.pn\"\n\n[dependencies]\n"); pn_add(_l4826, _r4826); });
  (void)(pn_write_file(pv_manifest_path, pv_content));
  (void)(pn_print((PVal[]){({ PVal _l4828 = ({ PVal _l4829 = ({ PVal _l4830 = ({ PVal _l4831 = pn_str("created "); PVal _r4831 = pv_manifest_path; pn_add(_l4831, _r4831); }); PVal _r4830 = pn_str(" for package '"); pn_add(_l4830, _r4830); }); PVal _r4829 = pv_name; pn_add(_l4829, _r4829); }); PVal _r4828 = pn_str("'"); pn_add(_l4828, _r4828); })}, 1));
  { PVal _rv = pn_int(0LL); return _rv; }
  return pn_null();
}

static PVal pf_pkc_hash(PVal pv_argv) {
  if (pn_truthy(({ PVal _l4832 = pn_len(pv_argv); PVal _r4832 = pn_int(3LL); pn_bool(pn_cmp(_l4832, _r4832) < 0); }))) {
    (void)(pn_print((PVal[]){pn_str("usage: pano pkg hash <file>")}, 1));
    { PVal _rv = pn_int(2LL); return _rv; }
  }
  PVal pv_fpath = pn_get(pv_argv, pn_int(2LL));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_fpath))))) {
    (void)(pn_print((PVal[]){({ PVal _l4833 = pn_str("error: file not found: "); PVal _r4833 = pv_fpath; pn_add(_l4833, _r4833); })}, 1));
    { PVal _rv = pn_int(1LL); return _rv; }
  }
  PVal pv_data = pn_read_file(pv_fpath);
  (void)(pn_print((PVal[]){({ PVal _l4834 = ({ PVal _l4835 = pf_sha256_hex(pv_data); PVal _r4835 = pn_str("  "); pn_add(_l4835, _r4835); }); PVal _r4834 = pv_fpath; pn_add(_l4834, _r4834); })}, 1));
  { PVal _rv = pn_int(0LL); return _rv; }
  return pn_null();
}

static PVal pf_pkc_lock(PVal pv_argv) {
  PVal pv_target_dir = pn_str(".");
  PVal pv_lock_path = pn_str("pano.lock.json");
  if (pn_truthy(({ PVal _l4836 = pn_len(pv_argv); PVal _r4836 = pn_int(3LL); pn_bool(pn_cmp(_l4836, _r4836) >= 0); }))) {
    pv_target_dir = pn_get(pv_argv, pn_int(2LL));
  }
  if (pn_truthy(({ PVal _l4837 = pn_len(pv_argv); PVal _r4837 = pn_int(4LL); pn_bool(pn_cmp(_l4837, _r4837) >= 0); }))) {
    pv_lock_path = pn_get(pv_argv, pn_int(3LL));
  }
  PVal pv_entries = pf_pkc_sort_strings(pn_list_dir(pv_target_dir));
  PVal pv_files = pn_dict_new();
  PVal pv_count = pn_int(0LL);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4838 = pv_i; PVal _r4838 = pn_len(pv_entries); pn_bool(pn_cmp(_l4838, _r4838) < 0); }))) {
    PVal pv_entry = pn_get(pv_entries, pv_i);
    if (pn_truthy(pn_ends_with(pv_entry, pn_str(".pn")))) {
      PVal pv_full = pf_pkc_join(pv_target_dir, pv_entry);
      PVal pv_data = pn_read_file(pv_full);
      pn_set(pv_files, pv_full, ({ PVal _d4839 = pn_dict_new(); pn_dict_set(_d4839, pn_str("sha256"), pf_sha256_hex(pv_data)); pn_dict_set(_d4839, pn_str("bytes"), pn_fs_size(pv_full)); _d4839; }));
      pv_count = pn_add(pv_count, pn_int(1LL));
    }
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  PVal pv_lock_obj = ({ PVal _d4840 = pn_dict_new(); pn_dict_set(_d4840, pn_str("version"), pn_int(1LL)); pn_dict_set(_d4840, pn_str("directory"), pv_target_dir); pn_dict_set(_d4840, pn_str("files"), pv_files); _d4840; });
  (void)(pn_write_file(pv_lock_path, ({ PVal _l4841 = pf_mj_dump(pv_lock_obj); PVal _r4841 = pn_str("\n"); pn_add(_l4841, _r4841); })));
  (void)(pn_print((PVal[]){({ PVal _l4842 = ({ PVal _l4843 = ({ PVal _l4844 = ({ PVal _l4845 = pn_str("wrote "); PVal _r4845 = pv_lock_path; pn_add(_l4845, _r4845); }); PVal _r4844 = pn_str(" ("); pn_add(_l4844, _r4844); }); PVal _r4843 = pn_to_str(pv_count); pn_add(_l4843, _r4843); }); PVal _r4842 = pn_str(" file(s) locked)"); pn_add(_l4842, _r4842); })}, 1));
  { PVal _rv = pn_int(0LL); return _rv; }
  return pn_null();
}

static PVal pf_pkc_verify(PVal pv_argv) {
  PVal pv_lock_path = pn_str("pano.lock.json");
  if (pn_truthy(({ PVal _l4846 = pn_len(pv_argv); PVal _r4846 = pn_int(3LL); pn_bool(pn_cmp(_l4846, _r4846) >= 0); }))) {
    pv_lock_path = pn_get(pv_argv, pn_int(2LL));
  }
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_lock_path))))) {
    (void)(pn_print((PVal[]){({ PVal _l4847 = pn_str("error: lockfile not found: "); PVal _r4847 = pv_lock_path; pn_add(_l4847, _r4847); })}, 1));
    { PVal _rv = pn_int(1LL); return _rv; }
  }
  PVal pv_raw = pn_read_file(pv_lock_path);
  PVal pv_lock_obj = pn_null();
  { jmp_buf _jb4848; pn_try_stack[pn_try_top++] = &_jb4848; if (setjmp(_jb4848) == 0) {
    pv_lock_obj = pf_mj_parse(pv_raw);
    pn_try_top--;
  } else {
    PVal pv_e = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;
    (void)(pn_print((PVal[]){({ PVal _l4849 = pn_str("error: invalid JSON in "); PVal _r4849 = pv_lock_path; pn_add(_l4849, _r4849); })}, 1));
    { PVal _rv = pn_int(1LL); return _rv; }
  } }
  if (pn_truthy(({ PVal _o4850 = ({ PVal _l4851 = pn_type_of(pv_lock_obj); PVal _r4851 = pn_str("dict"); pn_bool(!pn_eq(_l4851, _r4851)); }); pn_truthy(_o4850) ? _o4850 : (pn_bool(!pn_truthy(pn_dict_has(pv_lock_obj, pn_str("files"))))); }))) {
    (void)(pn_print((PVal[]){({ PVal _l4852 = pn_str("error: malformed lockfile: "); PVal _r4852 = pv_lock_path; pn_add(_l4852, _r4852); })}, 1));
    { PVal _rv = pn_int(1LL); return _rv; }
  }
  PVal pv_files = pn_get(pv_lock_obj, pn_str("files"));
  PVal pv_ok_count = pn_int(0LL);
  PVal pv_bad_count = pn_int(0LL);
  { PVal _it4853 = pn_iter_keys(pv_files); for (int64_t _i4853 = 0; _i4853 < _it4853.u.l->len; _i4853++) { PVal pv_fpath = _it4853.u.l->items[_i4853];
    PVal pv_meta = pn_get(pv_files, pv_fpath);
    if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_fpath))))) {
      (void)(pn_print((PVal[]){({ PVal _l4854 = pn_str("MISSING "); PVal _r4854 = pv_fpath; pn_add(_l4854, _r4854); })}, 1));
      pv_bad_count = pn_add(pv_bad_count, pn_int(1LL));
      continue;
    }
    PVal pv_actual = pf_sha256_hex(pn_read_file(pv_fpath));
    if (pn_truthy(({ PVal _l4855 = pv_actual; PVal _r4855 = pn_get(pv_meta, pn_str("sha256")); pn_bool(pn_eq(_l4855, _r4855)); }))) {
      pv_ok_count = pn_add(pv_ok_count, pn_int(1LL));
    } else {
      (void)(pn_print((PVal[]){({ PVal _l4856 = ({ PVal _l4857 = ({ PVal _l4858 = ({ PVal _l4859 = ({ PVal _l4860 = ({ PVal _l4861 = pn_str("MISMATCH "); PVal _r4861 = pv_fpath; pn_add(_l4861, _r4861); }); PVal _r4860 = pn_str(" (expected "); pn_add(_l4860, _r4860); }); PVal _r4859 = pn_get(pv_meta, pn_str("sha256")); pn_add(_l4859, _r4859); }); PVal _r4858 = pn_str(", got "); pn_add(_l4858, _r4858); }); PVal _r4857 = pv_actual; pn_add(_l4857, _r4857); }); PVal _r4856 = pn_str(")"); pn_add(_l4856, _r4856); })}, 1));
      pv_bad_count = pn_add(pv_bad_count, pn_int(1LL));
    }
  } }
  (void)(pn_print((PVal[]){({ PVal _l4862 = ({ PVal _l4863 = ({ PVal _l4864 = ({ PVal _l4865 = ({ PVal _l4866 = ({ PVal _l4867 = pn_str("verified "); PVal _r4867 = pv_lock_path; pn_add(_l4867, _r4867); }); PVal _r4866 = pn_str(": "); pn_add(_l4866, _r4866); }); PVal _r4865 = pn_to_str(pv_ok_count); pn_add(_l4865, _r4865); }); PVal _r4864 = pn_str(" ok, "); pn_add(_l4864, _r4864); }); PVal _r4863 = pn_to_str(pv_bad_count); pn_add(_l4863, _r4863); }); PVal _r4862 = pn_str(" failed"); pn_add(_l4862, _r4862); })}, 1));
  if (pn_truthy(({ PVal _l4868 = pv_bad_count; PVal _r4868 = pn_int(0LL); pn_bool(pn_cmp(_l4868, _r4868) > 0); }))) {
    { PVal _rv = pn_int(1LL); return _rv; }
  }
  { PVal _rv = pn_int(0LL); return _rv; }
  return pn_null();
}

static PVal pf_run_pkg_cli(PVal pv_argv) {
  if (pn_truthy(({ PVal _l4869 = pn_len(pv_argv); PVal _r4869 = pn_int(2LL); pn_bool(pn_cmp(_l4869, _r4869) < 0); }))) {
    (void)(pn_print((PVal[]){pn_str("usage: pano pkg <init [name] | hash <file> | lock [dir] [lockfile] | verify [lockfile]>")}, 1));
    { PVal _rv = pn_int(2LL); return _rv; }
  }
  PVal pv_sub = pn_get(pv_argv, pn_int(1LL));
  if (pn_truthy(({ PVal _l4870 = pv_sub; PVal _r4870 = pn_str("init"); pn_bool(pn_eq(_l4870, _r4870)); }))) {
    { PVal _rv = pf_pkc_init(pv_argv); return _rv; }
  }
  if (pn_truthy(({ PVal _l4871 = pv_sub; PVal _r4871 = pn_str("hash"); pn_bool(pn_eq(_l4871, _r4871)); }))) {
    { PVal _rv = pf_pkc_hash(pv_argv); return _rv; }
  }
  if (pn_truthy(({ PVal _l4872 = pv_sub; PVal _r4872 = pn_str("lock"); pn_bool(pn_eq(_l4872, _r4872)); }))) {
    { PVal _rv = pf_pkc_lock(pv_argv); return _rv; }
  }
  if (pn_truthy(({ PVal _l4873 = pv_sub; PVal _r4873 = pn_str("verify"); pn_bool(pn_eq(_l4873, _r4873)); }))) {
    { PVal _rv = pf_pkc_verify(pv_argv); return _rv; }
  }
  (void)(pn_print((PVal[]){({ PVal _l4874 = ({ PVal _l4875 = pn_str("error: unknown pkg subcommand '"); PVal _r4875 = pv_sub; pn_add(_l4875, _r4875); }); PVal _r4874 = pn_str("'"); pn_add(_l4874, _r4874); })}, 1));
  (void)(pn_print((PVal[]){pn_str("usage: pano pkg <init [name] | hash <file> | lock [dir] [lockfile] | verify [lockfile]>")}, 1));
  { PVal _rv = pn_int(2LL); return _rv; }
  return pn_null();
}

static PVal pf_print_usage(void) {
  (void)(pn_print((PVal[]){({ PVal _l4876 = ({ PVal _l4877 = pn_str("pano "); PVal _r4877 = pv_VERSION; pn_add(_l4877, _r4877); }); PVal _r4876 = pn_str(" \xe2\x80\x94 self-hosted Pano compiler"); pn_add(_l4876, _r4876); })}, 1));
  (void)(pn_print((PVal[]){pn_str("usage:")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano check <file.pn> [--json] [--strict] [--quiet]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano check --batch <file1.pn> <file2.pn> ...")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano lint <file.pn> [--json] [--strict]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano verify <file.pn>")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano explain <file.pn> [--json]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano run <file.pn>")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano repl")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano build <file.pn> [-o out] [--release] [--web] [--title T] [--width W] [--height H]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano web <file.pn> [-o out.html] [--title T] [--width W] [--height H]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano emit-js <file.pn> [-o out.js]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano test <file|dir ...>")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano emit-c <file.pn> [-o out.c]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano emit-full <file.pn> [-o out.c]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano ast <file.pn>")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano doc <file.pn>")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano fmt <file.pn> [--write]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano lex <file.pn>")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano syntax")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano doctor")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano mcp")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano lsp")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano pkg <init|hash|lock|verify>")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano version")}, 1));
  return pn_null();
}

static PVal pf_repl_brace_delta(PVal pv_line) {
  PVal pv_d = pn_int(0LL);
  PVal pv_in_str = pn_bool(0);
  PVal pv_i = pn_int(0LL);
  PVal pv_n = pn_len(pv_line);
  while (pn_truthy(({ PVal _l4878 = pv_i; PVal _r4878 = pv_n; pn_bool(pn_cmp(_l4878, _r4878) < 0); }))) {
    PVal pv_c = pn_get(pv_line, pv_i);
    if (pn_truthy(pv_in_str)) {
      if (pn_truthy(({ PVal _a4879 = ({ PVal _l4880 = pv_c; PVal _r4880 = pn_str("\\"); pn_bool(pn_eq(_l4880, _r4880)); }); pn_truthy(_a4879) ? (({ PVal _l4881 = ({ PVal _l4882 = pv_i; PVal _r4882 = pn_int(1LL); pn_add(_l4882, _r4882); }); PVal _r4881 = pv_n; pn_bool(pn_cmp(_l4881, _r4881) < 0); })) : _a4879; }))) {
        pv_i = ({ PVal _l4883 = pv_i; PVal _r4883 = pn_int(2LL); pn_add(_l4883, _r4883); });
        continue;
      }
      if (pn_truthy(({ PVal _l4884 = pv_c; PVal _r4884 = pn_str("\""); pn_bool(pn_eq(_l4884, _r4884)); }))) {
        pv_in_str = pn_bool(0);
      }
    } else {
      if (pn_truthy(({ PVal _l4885 = pv_c; PVal _r4885 = pn_str("\""); pn_bool(pn_eq(_l4885, _r4885)); }))) {
        pv_in_str = pn_bool(1);
      } else {
        if (pn_truthy(({ PVal _a4886 = ({ PVal _a4887 = ({ PVal _l4888 = pv_c; PVal _r4888 = pn_str("/"); pn_bool(pn_eq(_l4888, _r4888)); }); pn_truthy(_a4887) ? (({ PVal _l4889 = ({ PVal _l4890 = pv_i; PVal _r4890 = pn_int(1LL); pn_add(_l4890, _r4890); }); PVal _r4889 = pv_n; pn_bool(pn_cmp(_l4889, _r4889) < 0); })) : _a4887; }); pn_truthy(_a4886) ? (({ PVal _l4891 = pn_get(pv_line, ({ PVal _l4892 = pv_i; PVal _r4892 = pn_int(1LL); pn_add(_l4892, _r4892); })); PVal _r4891 = pn_str("/"); pn_bool(pn_eq(_l4891, _r4891)); })) : _a4886; }))) {
          break;
        } else {
          if (pn_truthy(({ PVal _l4893 = pv_c; PVal _r4893 = pn_str("{"); pn_bool(pn_eq(_l4893, _r4893)); }))) {
            pv_d = ({ PVal _l4894 = pv_d; PVal _r4894 = pn_int(1LL); pn_add(_l4894, _r4894); });
          } else {
            if (pn_truthy(({ PVal _l4895 = pv_c; PVal _r4895 = pn_str("}"); pn_bool(pn_eq(_l4895, _r4895)); }))) {
              pv_d = ({ PVal _l4896 = pv_d; PVal _r4896 = pn_int(1LL); pn_sub(_l4896, _r4896); });
            }
          }
        }
      }
    }
    pv_i = ({ PVal _l4897 = pv_i; PVal _r4897 = pn_int(1LL); pn_add(_l4897, _r4897); });
  }
  { PVal _rv = pv_d; return _rv; }
  return pn_null();
}

static PVal pf_sort_strings(PVal pv_arr) {
  PVal pv_i = pn_int(1LL);
  while (pn_truthy(({ PVal _l4898 = pv_i; PVal _r4898 = pn_len(pv_arr); pn_bool(pn_cmp(_l4898, _r4898) < 0); }))) {
    PVal pv_key = pn_get(pv_arr, pv_i);
    PVal pv_j = ({ PVal _l4899 = pv_i; PVal _r4899 = pn_int(1LL); pn_sub(_l4899, _r4899); });
    while (pn_truthy(({ PVal _a4900 = ({ PVal _l4901 = pv_j; PVal _r4901 = pn_int(0LL); pn_bool(pn_cmp(_l4901, _r4901) >= 0); }); pn_truthy(_a4900) ? (({ PVal _l4902 = pn_get(pv_arr, pv_j); PVal _r4902 = pv_key; pn_bool(pn_cmp(_l4902, _r4902) > 0); })) : _a4900; }))) {
      pn_set(pv_arr, ({ PVal _l4903 = pv_j; PVal _r4903 = pn_int(1LL); pn_add(_l4903, _r4903); }), pn_get(pv_arr, pv_j));
      pv_j = ({ PVal _l4904 = pv_j; PVal _r4904 = pn_int(1LL); pn_sub(_l4904, _r4904); });
    }
    pn_set(pv_arr, ({ PVal _l4905 = pv_j; PVal _r4905 = pn_int(1LL); pn_add(_l4905, _r4905); }), pv_key);
    pv_i = ({ PVal _l4906 = pv_i; PVal _r4906 = pn_int(1LL); pn_add(_l4906, _r4906); });
  }
  return pn_null();
}

int main(int argc, char **argv) {
  pn_argc = argc;
  pn_argv = argv;
  pv_SHA_MASK = pn_int(4294967295LL);
  pv_SHA_K = ({ PVal _l4907 = pn_list_new(); pn_list_push(_l4907, pn_int(1116352408LL)); pn_list_push(_l4907, pn_int(1899447441LL)); pn_list_push(_l4907, pn_int(3049323471LL)); pn_list_push(_l4907, pn_int(3921009573LL)); pn_list_push(_l4907, pn_int(961987163LL)); pn_list_push(_l4907, pn_int(1508970993LL)); pn_list_push(_l4907, pn_int(2453635748LL)); pn_list_push(_l4907, pn_int(2870763221LL)); pn_list_push(_l4907, pn_int(3624381080LL)); pn_list_push(_l4907, pn_int(310598401LL)); pn_list_push(_l4907, pn_int(607225278LL)); pn_list_push(_l4907, pn_int(1426881987LL)); pn_list_push(_l4907, pn_int(1925078388LL)); pn_list_push(_l4907, pn_int(2162078206LL)); pn_list_push(_l4907, pn_int(2614888103LL)); pn_list_push(_l4907, pn_int(3248222580LL)); pn_list_push(_l4907, pn_int(3835390401LL)); pn_list_push(_l4907, pn_int(4022224774LL)); pn_list_push(_l4907, pn_int(264347078LL)); pn_list_push(_l4907, pn_int(604807628LL)); pn_list_push(_l4907, pn_int(770255983LL)); pn_list_push(_l4907, pn_int(1249150122LL)); pn_list_push(_l4907, pn_int(1555081692LL)); pn_list_push(_l4907, pn_int(1996064986LL)); pn_list_push(_l4907, pn_int(2554220882LL)); pn_list_push(_l4907, pn_int(2821834349LL)); pn_list_push(_l4907, pn_int(2952996808LL)); pn_list_push(_l4907, pn_int(3210313671LL)); pn_list_push(_l4907, pn_int(3336571891LL)); pn_list_push(_l4907, pn_int(3584528711LL)); pn_list_push(_l4907, pn_int(113926993LL)); pn_list_push(_l4907, pn_int(338241895LL)); pn_list_push(_l4907, pn_int(666307205LL)); pn_list_push(_l4907, pn_int(773529912LL)); pn_list_push(_l4907, pn_int(1294757372LL)); pn_list_push(_l4907, pn_int(1396182291LL)); pn_list_push(_l4907, pn_int(1695183700LL)); pn_list_push(_l4907, pn_int(1986661051LL)); pn_list_push(_l4907, pn_int(2177026350LL)); pn_list_push(_l4907, pn_int(2456956037LL)); pn_list_push(_l4907, pn_int(2730485921LL)); pn_list_push(_l4907, pn_int(2820302411LL)); pn_list_push(_l4907, pn_int(3259730800LL)); pn_list_push(_l4907, pn_int(3345764771LL)); pn_list_push(_l4907, pn_int(3516065817LL)); pn_list_push(_l4907, pn_int(3600352804LL)); pn_list_push(_l4907, pn_int(4094571909LL)); pn_list_push(_l4907, pn_int(275423344LL)); pn_list_push(_l4907, pn_int(430227734LL)); pn_list_push(_l4907, pn_int(506948616LL)); pn_list_push(_l4907, pn_int(659060556LL)); pn_list_push(_l4907, pn_int(883997877LL)); pn_list_push(_l4907, pn_int(958139571LL)); pn_list_push(_l4907, pn_int(1322822218LL)); pn_list_push(_l4907, pn_int(1537002063LL)); pn_list_push(_l4907, pn_int(1747873779LL)); pn_list_push(_l4907, pn_int(1955562222LL)); pn_list_push(_l4907, pn_int(2024104815LL)); pn_list_push(_l4907, pn_int(2227730452LL)); pn_list_push(_l4907, pn_int(2361852424LL)); pn_list_push(_l4907, pn_int(2428436474LL)); pn_list_push(_l4907, pn_int(2756734187LL)); pn_list_push(_l4907, pn_int(3204031479LL)); pn_list_push(_l4907, pn_int(3329325298LL)); _l4907; });
  pv_SHA_HEX = pn_str("0123456789abcdef");
  pv_VERSION = pn_str("1.9.0");
  pv_argv = pn_args();
  if (pn_truthy(({ PVal _o4908 = ({ PVal _o4909 = ({ PVal _l4910 = pn_len(pv_argv); PVal _r4910 = pn_int(0LL); pn_bool(pn_eq(_l4910, _r4910)); }); pn_truthy(_o4909) ? _o4909 : (({ PVal _l4911 = pn_get(pv_argv, pn_int(0LL)); PVal _r4911 = pn_str("--help"); pn_bool(pn_eq(_l4911, _r4911)); })); }); pn_truthy(_o4908) ? _o4908 : (({ PVal _l4912 = pn_get(pv_argv, pn_int(0LL)); PVal _r4912 = pn_str("-h"); pn_bool(pn_eq(_l4912, _r4912)); })); }))) {
    (void)(pf_print_usage());
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_cmd = pn_get(pv_argv, pn_int(0LL));
  if (pn_truthy(({ PVal _l4913 = pv_cmd; PVal _r4913 = pn_str("version"); pn_bool(pn_eq(_l4913, _r4913)); }))) {
    (void)(pn_print((PVal[]){({ PVal _l4914 = pn_str("pano "); PVal _r4914 = pv_VERSION; pn_add(_l4914, _r4914); })}, 1));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4915 = pv_cmd; PVal _r4915 = pn_str("mcp"); pn_bool(pn_eq(_l4915, _r4915)); }))) {
    (void)(pf_run_mcp_server(pv_VERSION));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4916 = pv_cmd; PVal _r4916 = pn_str("lsp"); pn_bool(pn_eq(_l4916, _r4916)); }))) {
    (void)(pf_run_lsp_server(pv_VERSION));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4917 = pv_cmd; PVal _r4917 = pn_str("pkg"); pn_bool(pn_eq(_l4917, _r4917)); }))) {
    (void)(pn_exit(pf_run_pkg_cli(pv_argv)));
  }
  if (pn_truthy(({ PVal _l4918 = pv_cmd; PVal _r4918 = pn_str("repl"); pn_bool(pn_eq(_l4918, _r4918)); }))) {
    (void)(pn_print((PVal[]){({ PVal _l4919 = ({ PVal _l4920 = pn_str("pano "); PVal _r4920 = pv_VERSION; pn_add(_l4920, _r4920); }); PVal _r4919 = pn_str(" REPL \xe2\x80\x94 type :help for commands, :quit to exit"); pn_add(_l4919, _r4919); })}, 1));
    PVal pv_rt = pf_vm_new_session();
    PVal pv_buf = pn_str("");
    PVal pv_depth = pn_int(0LL);
    while (pn_truthy(pn_bool(1))) {
      if (pn_truthy(({ PVal _l4921 = pv_depth; PVal _r4921 = pn_int(0LL); pn_bool(pn_cmp(_l4921, _r4921) > 0); }))) {
        (void)(pn_stdout_raw(pn_str("... ")));
      } else {
        (void)(pn_stdout_raw(pn_str("pano> ")));
      }
      PVal pv_line = pn_stdin_line();
      if (pn_truthy(({ PVal _l4922 = pv_line; PVal _r4922 = pn_null(); pn_bool(pn_eq(_l4922, _r4922)); }))) {
        (void)(pn_print((PVal[]){pn_str("")}, 1));
        break;
      }
      PVal pv_tr = pn_trim(pv_line);
      if (pn_truthy(({ PVal _l4923 = pv_depth; PVal _r4923 = pn_int(0LL); pn_bool(pn_eq(_l4923, _r4923)); }))) {
        if (pn_truthy(({ PVal _l4924 = pn_len(pv_tr); PVal _r4924 = pn_int(0LL); pn_bool(pn_eq(_l4924, _r4924)); }))) {
          continue;
        }
        if (pn_truthy(({ PVal _o4925 = ({ PVal _o4926 = ({ PVal _l4927 = pv_tr; PVal _r4927 = pn_str(":quit"); pn_bool(pn_eq(_l4927, _r4927)); }); pn_truthy(_o4926) ? _o4926 : (({ PVal _l4928 = pv_tr; PVal _r4928 = pn_str(":exit"); pn_bool(pn_eq(_l4928, _r4928)); })); }); pn_truthy(_o4925) ? _o4925 : (({ PVal _l4929 = pv_tr; PVal _r4929 = pn_str(":q"); pn_bool(pn_eq(_l4929, _r4929)); })); }))) {
          break;
        }
        if (pn_truthy(({ PVal _l4930 = pv_tr; PVal _r4930 = pn_str(":help"); pn_bool(pn_eq(_l4930, _r4930)); }))) {
          (void)(pn_print((PVal[]){pn_str("REPL commands: :help  :vars  :reset  :quit")}, 1));
          continue;
        }
        if (pn_truthy(({ PVal _l4931 = pv_tr; PVal _r4931 = pn_str(":reset"); pn_bool(pn_eq(_l4931, _r4931)); }))) {
          pv_rt = pf_vm_new_session();
          (void)(pn_print((PVal[]){pn_str("session reset")}, 1));
          continue;
        }
        if (pn_truthy(({ PVal _l4932 = pv_tr; PVal _r4932 = pn_str(":vars"); pn_bool(pn_eq(_l4932, _r4932)); }))) {
          PVal pv_top = pn_get(pn_get(pv_rt, pn_str("envs")), pn_int(0LL));
          PVal pv_names = pn_list_new();
          { PVal _it4933 = pn_iter_keys(pv_top); for (int64_t _i4933 = 0; _i4933 < _it4933.u.l->len; _i4933++) { PVal pv_vn = _it4933.u.l->items[_i4933];
            (void)(pn_list_push(pv_names, pv_vn));
          } }
          PVal pv_fns = pn_list_new();
          { PVal _it4934 = pn_iter_keys(pn_get(pv_rt, pn_str("funcs"))); for (int64_t _i4934 = 0; _i4934 < _it4934.u.l->len; _i4934++) { PVal pv_fnm = _it4934.u.l->items[_i4934];
            (void)(pn_list_push(pv_fns, pv_fnm));
          } }
          (void)(pn_print((PVal[]){({ PVal _l4935 = pn_str("vars: "); PVal _r4935 = pn_join(pv_names, pn_str(", ")); pn_add(_l4935, _r4935); })}, 1));
          (void)(pn_print((PVal[]){({ PVal _l4936 = pn_str("funcs: "); PVal _r4936 = pn_join(pv_fns, pn_str(", ")); pn_add(_l4936, _r4936); })}, 1));
          continue;
        }
      }
      pv_buf = ({ PVal _l4937 = ({ PVal _l4938 = pv_buf; PVal _r4938 = pv_line; pn_add(_l4938, _r4938); }); PVal _r4937 = pn_str("\n"); pn_add(_l4937, _r4937); });
      pv_depth = ({ PVal _l4939 = pv_depth; PVal _r4939 = pf_repl_brace_delta(pv_line); pn_add(_l4939, _r4939); });
      if (pn_truthy(({ PVal _l4940 = pv_depth; PVal _r4940 = pn_int(0LL); pn_bool(pn_cmp(_l4940, _r4940) < 0); }))) {
        pv_depth = pn_int(0LL);
      }
      if (pn_truthy(({ PVal _l4941 = pv_depth; PVal _r4941 = pn_int(0LL); pn_bool(pn_cmp(_l4941, _r4941) > 0); }))) {
        continue;
      }
      PVal pv_rctx = pf_make_context(pn_str("<repl>"), pv_buf);
      PVal pv_rprog = pf_parse(pv_rctx, pf_tokenize(pv_rctx));
      pv_buf = pn_str("");
      if (pn_truthy(({ PVal _l4942 = pn_get(pv_rctx, pn_str("errors")); PVal _r4942 = pn_int(0LL); pn_bool(pn_cmp(_l4942, _r4942) > 0); }))) {
        (void)(pn_print((PVal[]){pf_format_human(pv_rctx)}, 1));
        continue;
      }
      PVal pv_res = pf_vm_eval_program(pv_rt, pv_rprog);
      if (pn_truthy(pn_bool(!pn_truthy(pn_get(pv_res, pn_str("ok")))))) {
        (void)(pn_print((PVal[]){({ PVal _l4943 = pn_str("error: "); PVal _r4943 = pn_to_str(pn_get(pv_res, pn_str("err"))); pn_add(_l4943, _r4943); })}, 1));
      } else {
        if (pn_truthy(({ PVal _l4944 = pn_get(pv_res, pn_str("value")); PVal _r4944 = pn_null(); pn_bool(!pn_eq(_l4944, _r4944)); }))) {
          (void)(pn_print((PVal[]){pn_to_str(pn_get(pv_res, pn_str("value")))}, 1));
        }
      }
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4945 = pv_cmd; PVal _r4945 = pn_str("test"); pn_bool(pn_eq(_l4945, _r4945)); }))) {
    if (pn_truthy(({ PVal _l4946 = pn_len(pv_argv); PVal _r4946 = pn_int(2LL); pn_bool(pn_cmp(_l4946, _r4946) < 0); }))) {
      (void)(pn_print((PVal[]){pn_str("usage: pano test <file|dir ...>")}, 1));
      (void)(pn_exit(pn_int(2LL)));
    }
    PVal pv_targets = pn_list_new();
    PVal pv_ai = pn_int(1LL);
    while (pn_truthy(({ PVal _l4947 = pv_ai; PVal _r4947 = pn_len(pv_argv); pn_bool(pn_cmp(_l4947, _r4947) < 0); }))) {
      PVal pv_argp = pn_get(pv_argv, pv_ai);
      if (pn_truthy(pn_fs_is_dir(pv_argp))) {
        PVal pv_entries = pn_list_dir(pv_argp);
        (void)(pf_sort_strings(pv_entries));
        PVal pv_ei = pn_int(0LL);
        while (pn_truthy(({ PVal _l4948 = pv_ei; PVal _r4948 = pn_len(pv_entries); pn_bool(pn_cmp(_l4948, _r4948) < 0); }))) {
          PVal pv_nm = pn_get(pv_entries, pv_ei);
          if (pn_truthy(({ PVal _a4949 = pn_starts_with(pv_nm, pn_str("test_")); pn_truthy(_a4949) ? (pn_ends_with(pv_nm, pn_str(".pn"))) : _a4949; }))) {
            if (pn_truthy(pn_ends_with(pv_argp, pn_str("/")))) {
              (void)(pn_list_push(pv_targets, ({ PVal _l4950 = pv_argp; PVal _r4950 = pv_nm; pn_add(_l4950, _r4950); })));
            } else {
              (void)(pn_list_push(pv_targets, ({ PVal _l4951 = ({ PVal _l4952 = pv_argp; PVal _r4952 = pn_str("/"); pn_add(_l4952, _r4952); }); PVal _r4951 = pv_nm; pn_add(_l4951, _r4951); })));
            }
          }
          pv_ei = ({ PVal _l4953 = pv_ei; PVal _r4953 = pn_int(1LL); pn_add(_l4953, _r4953); });
        }
      } else {
        (void)(pn_list_push(pv_targets, pv_argp));
      }
      pv_ai = ({ PVal _l4954 = pv_ai; PVal _r4954 = pn_int(1LL); pn_add(_l4954, _r4954); });
    }
    PVal pv_passed = pn_int(0LL);
    PVal pv_failed = pn_int(0LL);
    PVal pv_ti = pn_int(0LL);
    while (pn_truthy(({ PVal _l4955 = pv_ti; PVal _r4955 = pn_len(pv_targets); pn_bool(pn_cmp(_l4955, _r4955) < 0); }))) {
      PVal pv_tpath = pn_get(pv_targets, pv_ti);
      if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_tpath))))) {
        (void)(pn_print((PVal[]){({ PVal _l4956 = ({ PVal _l4957 = pn_str("FAIL  "); PVal _r4957 = pv_tpath; pn_add(_l4957, _r4957); }); PVal _r4956 = pn_str(": file not found"); pn_add(_l4956, _r4956); })}, 1));
        pv_failed = ({ PVal _l4958 = pv_failed; PVal _r4958 = pn_int(1LL); pn_add(_l4958, _r4958); });
        pv_ti = ({ PVal _l4959 = pv_ti; PVal _r4959 = pn_int(1LL); pn_add(_l4959, _r4959); });
        continue;
      }
      PVal pv_tctx = pf_make_context(pv_tpath, pn_read_file(pv_tpath));
      PVal pv_tprog = pf_parse(pv_tctx, pf_tokenize(pv_tctx));
      (void)(pf_check(pv_tctx, pv_tprog));
      if (pn_truthy(({ PVal _l4960 = pn_get(pv_tctx, pn_str("errors")); PVal _r4960 = pn_int(0LL); pn_bool(pn_cmp(_l4960, _r4960) > 0); }))) {
        (void)(pn_print((PVal[]){({ PVal _l4961 = ({ PVal _l4962 = ({ PVal _l4963 = pn_str("FAIL  "); PVal _r4963 = pv_tpath; pn_add(_l4963, _r4963); }); PVal _r4962 = pn_str(":\n"); pn_add(_l4962, _r4962); }); PVal _r4961 = pf_format_human(pv_tctx); pn_add(_l4961, _r4961); })}, 1));
        pv_failed = ({ PVal _l4964 = pv_failed; PVal _r4964 = pn_int(1LL); pn_add(_l4964, _r4964); });
        pv_ti = ({ PVal _l4965 = pv_ti; PVal _r4965 = pn_int(1LL); pn_add(_l4965, _r4965); });
        continue;
      }
      PVal pv_tc = ({ PVal _l4966 = ({ PVal _l4967 = pn_str("/tmp/pano_cli_test_"); PVal _r4967 = pn_to_str(pn_getpid()); pn_add(_l4967, _r4967); }); PVal _r4966 = pn_str(".c"); pn_add(_l4966, _r4966); });
      PVal pv_tb = ({ PVal _l4968 = pn_str("/tmp/pano_cli_test_"); PVal _r4968 = pn_to_str(pn_getpid()); pn_add(_l4968, _r4968); });
      PVal pv_c_bundle = pn_str("");
      if (pn_truthy(pf_can_emit_fast(pv_tprog))) {
        pv_c_bundle = pf_emit_c(pv_tprog);
      } else {
        pv_c_bundle = pf_emit_full_bundle(pv_tpath);
      }
      (void)(pn_write_file(pv_tc, pv_c_bundle));
      PVal pv_cr = pn_process_run(({ PVal _l4969 = ({ PVal _l4970 = ({ PVal _l4971 = ({ PVal _l4972 = pn_str("gcc -O0 -pipe "); PVal _r4972 = pv_tc; pn_add(_l4972, _r4972); }); PVal _r4971 = pn_str(" -lm -o "); pn_add(_l4971, _r4971); }); PVal _r4970 = pv_tb; pn_add(_l4970, _r4970); }); PVal _r4969 = pn_str(" 2>&1"); pn_add(_l4969, _r4969); }));
      if (pn_truthy(({ PVal _l4973 = pn_get(pv_cr, pn_str("code")); PVal _r4973 = pn_int(0LL); pn_bool(!pn_eq(_l4973, _r4973)); }))) {
        (void)(pn_print((PVal[]){({ PVal _l4974 = ({ PVal _l4975 = ({ PVal _l4976 = pn_str("FAIL  "); PVal _r4976 = pv_tpath; pn_add(_l4976, _r4976); }); PVal _r4975 = pn_str(": compile failed\n"); pn_add(_l4975, _r4975); }); PVal _r4974 = pn_get(pv_cr, pn_str("stdout")); pn_add(_l4974, _r4974); })}, 1));
        (void)(pn_fs_remove(pv_tc));
        pv_failed = ({ PVal _l4977 = pv_failed; PVal _r4977 = pn_int(1LL); pn_add(_l4977, _r4977); });
        pv_ti = ({ PVal _l4978 = pv_ti; PVal _r4978 = pn_int(1LL); pn_add(_l4978, _r4978); });
        continue;
      }
      PVal pv_rr = pn_process_run(({ PVal _l4979 = pv_tb; PVal _r4979 = pn_str(" 2>&1"); pn_add(_l4979, _r4979); }));
      (void)(pn_fs_remove(pv_tc));
      (void)(pn_fs_remove(pv_tb));
      if (pn_truthy(({ PVal _l4980 = pn_get(pv_rr, pn_str("code")); PVal _r4980 = pn_int(0LL); pn_bool(pn_eq(_l4980, _r4980)); }))) {
        (void)(pn_print((PVal[]){({ PVal _l4981 = pn_str("PASS  "); PVal _r4981 = pv_tpath; pn_add(_l4981, _r4981); })}, 1));
        pv_passed = ({ PVal _l4982 = pv_passed; PVal _r4982 = pn_int(1LL); pn_add(_l4982, _r4982); });
      } else {
        (void)(pn_print((PVal[]){({ PVal _l4983 = ({ PVal _l4984 = ({ PVal _l4985 = pn_str("FAIL  "); PVal _r4985 = pv_tpath; pn_add(_l4985, _r4985); }); PVal _r4984 = pn_str(":\n"); pn_add(_l4984, _r4984); }); PVal _r4983 = pn_get(pv_rr, pn_str("stdout")); pn_add(_l4983, _r4983); })}, 1));
        pv_failed = ({ PVal _l4986 = pv_failed; PVal _r4986 = pn_int(1LL); pn_add(_l4986, _r4986); });
      }
      pv_ti = ({ PVal _l4987 = pv_ti; PVal _r4987 = pn_int(1LL); pn_add(_l4987, _r4987); });
    }
    (void)(pn_print((PVal[]){({ PVal _l4988 = ({ PVal _l4989 = ({ PVal _l4990 = ({ PVal _l4991 = pn_str("test summary: "); PVal _r4991 = pn_to_str(pv_passed); pn_add(_l4991, _r4991); }); PVal _r4990 = pn_str(" passed, "); pn_add(_l4990, _r4990); }); PVal _r4989 = pn_to_str(pv_failed); pn_add(_l4989, _r4989); }); PVal _r4988 = pn_str(" failed"); pn_add(_l4988, _r4988); })}, 1));
    if (pn_truthy(({ PVal _l4992 = pv_failed; PVal _r4992 = pn_int(0LL); pn_bool(pn_cmp(_l4992, _r4992) > 0); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4993 = pv_cmd; PVal _r4993 = pn_str("syntax"); pn_bool(pn_eq(_l4993, _r4993)); }))) {
    (void)(pn_print((PVal[]){pn_str("Pano (.pn) syntax summary:")}, 1));
    (void)(pn_print((PVal[]){pn_str("  let x: int = 1          immutable binding (or const x = 1)")}, 1));
    (void)(pn_print((PVal[]){pn_str("  var y: int = 0          mutable binding; y++, y--, y += 2")}, 1));
    (void)(pn_print((PVal[]){pn_str("  fn add(a: int, b: int) -> int { return a + b }")}, 1));
    (void)(pn_print((PVal[]){pn_str("  if cond { ... } else if other { ... } else { ... }")}, 1));
    (void)(pn_print((PVal[]){pn_str("  while cond { ... }      for item in iter { ... }")}, 1));
    (void)(pn_print((PVal[]){pn_str("  try { ... } catch e { ... }    throw \"error\"")}, 1));
    (void)(pn_print((PVal[]){pn_str("  import { name } from \"./module\"    export fn name() { ... }")}, 1));
    (void)(pn_print((PVal[]){pn_str("  a div b                 integer floor division (// is comment)")}, 1));
    (void)(pn_print((PVal[]){pn_str("  and / or / not          logical operators (also &&, ||, !)")}, 1));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4994 = pv_cmd; PVal _r4994 = pn_str("doctor"); pn_bool(pn_eq(_l4994, _r4994)); }))) {
    (void)(pn_print((PVal[]){({ PVal _l4995 = ({ PVal _l4996 = pn_str("pano "); PVal _r4996 = pv_VERSION; pn_add(_l4996, _r4996); }); PVal _r4995 = pn_str(" (Stage-2 self-hosted native binary)"); pn_add(_l4995, _r4995); })}, 1));
    (void)(pn_print((PVal[]){pn_str("  compiler: pure Pano (.pn) \xe2\x80\x94 zero Python runtime")}, 1));
    PVal pv_std_count = pn_int(0LL);
    if (pn_truthy(pn_fs_is_dir(pn_str("std")))) {
      PVal pv_entries = pn_list_dir(pn_str("std"));
      pv_std_count = pn_len(pv_entries);
    }
    (void)(pn_print((PVal[]){({ PVal _l4997 = pn_str("  std modules detected: "); PVal _r4997 = pn_to_str(pv_std_count); pn_add(_l4997, _r4997); })}, 1));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4998 = pn_len(pv_argv); PVal _r4998 = pn_int(2LL); pn_bool(pn_cmp(_l4998, _r4998) < 0); }))) {
    (void)(pn_print((PVal[]){pn_str("error: missing input file path")}, 1));
    (void)(pf_print_usage());
    (void)(pn_exit(pn_int(2LL)));
  }
  if (pn_truthy(({ PVal _a4999 = ({ PVal _l5000 = pv_cmd; PVal _r5000 = pn_str("check"); pn_bool(pn_eq(_l5000, _r5000)); }); pn_truthy(_a4999) ? (({ PVal _l5001 = pn_get(pv_argv, pn_int(1LL)); PVal _r5001 = pn_str("--batch"); pn_bool(pn_eq(_l5001, _r5001)); })) : _a4999; }))) {
    PVal pv_t_all = pn_now();
    PVal pv_total_errors = pn_int(0LL);
    PVal pv_total_warnings = pn_int(0LL);
    PVal pv_checked = pn_int(0LL);
    PVal pv_fi = pn_int(2LL);
    while (pn_truthy(({ PVal _l5002 = pv_fi; PVal _r5002 = pn_len(pv_argv); pn_bool(pn_cmp(_l5002, _r5002) < 0); }))) {
      PVal pv_fpath = pn_get(pv_argv, pv_fi);
      if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_fpath))))) {
        (void)(pn_print((PVal[]){({ PVal _l5003 = pn_str("error: file not found: "); PVal _r5003 = pv_fpath; pn_add(_l5003, _r5003); })}, 1));
        pv_total_errors = ({ PVal _l5004 = pv_total_errors; PVal _r5004 = pn_int(1LL); pn_add(_l5004, _r5004); });
        pv_fi = ({ PVal _l5005 = pv_fi; PVal _r5005 = pn_int(1LL); pn_add(_l5005, _r5005); });
        continue;
      }
      PVal pv_src = pn_read_file(pv_fpath);
      PVal pv_fctx = pf_make_context(pv_fpath, pv_src);
      PVal pv_ftoks = pf_tokenize(pv_fctx);
      PVal pv_fprog = pf_parse(pv_fctx, pv_ftoks);
      (void)(pf_check(pv_fctx, pv_fprog));
      if (pn_truthy(({ PVal _o5006 = ({ PVal _l5007 = pn_get(pv_fctx, pn_str("errors")); PVal _r5007 = pn_int(0LL); pn_bool(pn_cmp(_l5007, _r5007) > 0); }); pn_truthy(_o5006) ? _o5006 : (({ PVal _l5008 = pn_get(pv_fctx, pn_str("warnings")); PVal _r5008 = pn_int(0LL); pn_bool(pn_cmp(_l5008, _r5008) > 0); })); }))) {
        PVal pv_rep = pf_format_human(pv_fctx);
        if (pn_truthy(({ PVal _l5009 = pn_len(pv_rep); PVal _r5009 = pn_int(0LL); pn_bool(pn_cmp(_l5009, _r5009) > 0); }))) {
          (void)(pn_print((PVal[]){pv_rep}, 1));
        }
      }
      pv_total_errors = ({ PVal _l5010 = pv_total_errors; PVal _r5010 = pn_get(pv_fctx, pn_str("errors")); pn_add(_l5010, _r5010); });
      pv_total_warnings = ({ PVal _l5011 = pv_total_warnings; PVal _r5011 = pn_get(pv_fctx, pn_str("warnings")); pn_add(_l5011, _r5011); });
      pv_checked = ({ PVal _l5012 = pv_checked; PVal _r5012 = pn_int(1LL); pn_add(_l5012, _r5012); });
      pv_fi = ({ PVal _l5013 = pv_fi; PVal _r5013 = pn_int(1LL); pn_add(_l5013, _r5013); });
    }
    PVal pv_dt_all = ({ PVal _l5014 = ({ PVal _l5015 = pn_now(); PVal _r5015 = pv_t_all; pn_sub(_l5015, _r5015); }); PVal _r5014 = pn_float(1000.0); pn_mul(_l5014, _r5014); });
    (void)(pn_print((PVal[]){({ PVal _l5016 = ({ PVal _l5017 = ({ PVal _l5018 = ({ PVal _l5019 = ({ PVal _l5020 = ({ PVal _l5021 = ({ PVal _l5022 = ({ PVal _l5023 = pn_str("checked "); PVal _r5023 = pn_to_str(pv_checked); pn_add(_l5023, _r5023); }); PVal _r5022 = pn_str(" file(s) in "); pn_add(_l5022, _r5022); }); PVal _r5021 = pn_to_str(pv_dt_all); pn_add(_l5021, _r5021); }); PVal _r5020 = pn_str(" ms \xe2\x80\x94 "); pn_add(_l5020, _r5020); }); PVal _r5019 = pn_to_str(pv_total_errors); pn_add(_l5019, _r5019); }); PVal _r5018 = pn_str(" error(s), "); pn_add(_l5018, _r5018); }); PVal _r5017 = pn_to_str(pv_total_warnings); pn_add(_l5017, _r5017); }); PVal _r5016 = pn_str(" warning(s)"); pn_add(_l5016, _r5016); })}, 1));
    if (pn_truthy(({ PVal _l5024 = pv_total_errors; PVal _r5024 = pn_int(0LL); pn_bool(pn_cmp(_l5024, _r5024) > 0); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_path = pn_get(pv_argv, pn_int(1LL));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_path))))) {
    (void)(pn_print((PVal[]){({ PVal _l5025 = pn_str("error: file not found: "); PVal _r5025 = pv_path; pn_add(_l5025, _r5025); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  pv_as_json = pn_bool(0);
  pv_strict = pn_bool(0);
  pv_quiet = pn_bool(0);
  pv_write_fmt = pn_bool(0);
  pv_release = pn_bool(0);
  pv_out_path = pn_str("");
  pv_web_mode = pn_bool(0);
  pv_web_title = pn_str("Pano 3D");
  pv_web_width = pn_int(960LL);
  pv_web_height = pn_int(600LL);
  pv_i = pn_int(2LL);
  while (pn_truthy(({ PVal _l5026 = pv_i; PVal _r5026 = pn_len(pv_argv); pn_bool(pn_cmp(_l5026, _r5026) < 0); }))) {
    if (pn_truthy(({ PVal _l5027 = pn_get(pv_argv, pv_i); PVal _r5027 = pn_str("--json"); pn_bool(pn_eq(_l5027, _r5027)); }))) {
      pv_as_json = pn_bool(1);
    } else {
      if (pn_truthy(({ PVal _l5028 = pn_get(pv_argv, pv_i); PVal _r5028 = pn_str("--strict"); pn_bool(pn_eq(_l5028, _r5028)); }))) {
        pv_strict = pn_bool(1);
      } else {
        if (pn_truthy(({ PVal _o5029 = ({ PVal _l5030 = pn_get(pv_argv, pv_i); PVal _r5030 = pn_str("--quiet"); pn_bool(pn_eq(_l5030, _r5030)); }); pn_truthy(_o5029) ? _o5029 : (({ PVal _l5031 = pn_get(pv_argv, pv_i); PVal _r5031 = pn_str("-q"); pn_bool(pn_eq(_l5031, _r5031)); })); }))) {
          pv_quiet = pn_bool(1);
        } else {
          if (pn_truthy(({ PVal _l5032 = pn_get(pv_argv, pv_i); PVal _r5032 = pn_str("--write"); pn_bool(pn_eq(_l5032, _r5032)); }))) {
            pv_write_fmt = pn_bool(1);
          } else {
            if (pn_truthy(({ PVal _o5033 = ({ PVal _l5034 = pn_get(pv_argv, pv_i); PVal _r5034 = pn_str("--release"); pn_bool(pn_eq(_l5034, _r5034)); }); pn_truthy(_o5033) ? _o5033 : (({ PVal _l5035 = pn_get(pv_argv, pv_i); PVal _r5035 = pn_str("-O"); pn_bool(pn_eq(_l5035, _r5035)); })); }))) {
              pv_release = pn_bool(1);
            } else {
              if (pn_truthy(({ PVal _a5036 = ({ PVal _l5037 = pn_get(pv_argv, pv_i); PVal _r5037 = pn_str("-o"); pn_bool(pn_eq(_l5037, _r5037)); }); pn_truthy(_a5036) ? (({ PVal _l5038 = ({ PVal _l5039 = pv_i; PVal _r5039 = pn_int(1LL); pn_add(_l5039, _r5039); }); PVal _r5038 = pn_len(pv_argv); pn_bool(pn_cmp(_l5038, _r5038) < 0); })) : _a5036; }))) {
                pv_out_path = pn_get(pv_argv, ({ PVal _l5040 = pv_i; PVal _r5040 = pn_int(1LL); pn_add(_l5040, _r5040); }));
                pv_i = ({ PVal _l5041 = pv_i; PVal _r5041 = pn_int(1LL); pn_add(_l5041, _r5041); });
              } else {
                if (pn_truthy(({ PVal _l5042 = pn_get(pv_argv, pv_i); PVal _r5042 = pn_str("--web"); pn_bool(pn_eq(_l5042, _r5042)); }))) {
                  pv_web_mode = pn_bool(1);
                } else {
                  if (pn_truthy(({ PVal _a5043 = ({ PVal _l5044 = pn_get(pv_argv, pv_i); PVal _r5044 = pn_str("--title"); pn_bool(pn_eq(_l5044, _r5044)); }); pn_truthy(_a5043) ? (({ PVal _l5045 = ({ PVal _l5046 = pv_i; PVal _r5046 = pn_int(1LL); pn_add(_l5046, _r5046); }); PVal _r5045 = pn_len(pv_argv); pn_bool(pn_cmp(_l5045, _r5045) < 0); })) : _a5043; }))) {
                    pv_web_title = pn_get(pv_argv, ({ PVal _l5047 = pv_i; PVal _r5047 = pn_int(1LL); pn_add(_l5047, _r5047); }));
                    pv_i = ({ PVal _l5048 = pv_i; PVal _r5048 = pn_int(1LL); pn_add(_l5048, _r5048); });
                  } else {
                    if (pn_truthy(({ PVal _a5049 = ({ PVal _l5050 = pn_get(pv_argv, pv_i); PVal _r5050 = pn_str("--width"); pn_bool(pn_eq(_l5050, _r5050)); }); pn_truthy(_a5049) ? (({ PVal _l5051 = ({ PVal _l5052 = pv_i; PVal _r5052 = pn_int(1LL); pn_add(_l5052, _r5052); }); PVal _r5051 = pn_len(pv_argv); pn_bool(pn_cmp(_l5051, _r5051) < 0); })) : _a5049; }))) {
                      pv_web_width = pn_to_int(pn_get(pv_argv, ({ PVal _l5053 = pv_i; PVal _r5053 = pn_int(1LL); pn_add(_l5053, _r5053); })));
                      pv_i = ({ PVal _l5054 = pv_i; PVal _r5054 = pn_int(1LL); pn_add(_l5054, _r5054); });
                    } else {
                      if (pn_truthy(({ PVal _a5055 = ({ PVal _l5056 = pn_get(pv_argv, pv_i); PVal _r5056 = pn_str("--height"); pn_bool(pn_eq(_l5056, _r5056)); }); pn_truthy(_a5055) ? (({ PVal _l5057 = ({ PVal _l5058 = pv_i; PVal _r5058 = pn_int(1LL); pn_add(_l5058, _r5058); }); PVal _r5057 = pn_len(pv_argv); pn_bool(pn_cmp(_l5057, _r5057) < 0); })) : _a5055; }))) {
                        pv_web_height = pn_to_int(pn_get(pv_argv, ({ PVal _l5059 = pv_i; PVal _r5059 = pn_int(1LL); pn_add(_l5059, _r5059); })));
                        pv_i = ({ PVal _l5060 = pv_i; PVal _r5060 = pn_int(1LL); pn_add(_l5060, _r5060); });
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
    pv_i = ({ PVal _l5061 = pv_i; PVal _r5061 = pn_int(1LL); pn_add(_l5061, _r5061); });
  }
  pv_source = pn_read_file(pv_path);
  if (pn_truthy(({ PVal _l5062 = pv_cmd; PVal _r5062 = pn_str("doc"); pn_bool(pn_eq(_l5062, _r5062)); }))) {
    PVal pv_lines = pn_split(pv_source, pn_str("\n"));
    (void)(pn_print((PVal[]){({ PVal _l5063 = pn_str("# "); PVal _r5063 = pv_path; pn_add(_l5063, _r5063); })}, 1));
    PVal pv_li = pn_int(0LL);
    while (pn_truthy(({ PVal _l5064 = pv_li; PVal _r5064 = pn_len(pv_lines); pn_bool(pn_cmp(_l5064, _r5064) < 0); }))) {
      PVal pv_tr = pn_trim(pn_get(pv_lines, pv_li));
      if (pn_truthy(({ PVal _o5065 = pn_starts_with(pv_tr, pn_str("export fn ")); pn_truthy(_o5065) ? _o5065 : (pn_starts_with(pv_tr, pn_str("export let "))); }))) {
        PVal pv_sig = pv_tr;
        PVal pv_brace = pn_index_of(pv_sig, pn_str("{"));
        if (pn_truthy(({ PVal _l5066 = pv_brace; PVal _r5066 = pn_int(0LL); pn_bool(pn_cmp(_l5066, _r5066) > 0); }))) {
          pv_sig = pn_trim(pn_substring(pv_sig, pn_int(0LL), pv_brace));
        }
        (void)(pn_print((PVal[]){({ PVal _l5067 = pn_str("  "); PVal _r5067 = pv_sig; pn_add(_l5067, _r5067); })}, 1));
      }
      pv_li = ({ PVal _l5068 = pv_li; PVal _r5068 = pn_int(1LL); pn_add(_l5068, _r5068); });
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5069 = pv_cmd; PVal _r5069 = pn_str("fmt"); pn_bool(pn_eq(_l5069, _r5069)); }))) {
    PVal pv_formatted = pf_format_source(pv_source);
    if (pn_truthy(pv_write_fmt)) {
      (void)(pn_write_file(pv_path, pv_formatted));
    } else {
      (void)(pn_print((PVal[]){pv_formatted}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_t0 = pn_now();
  pv_ctx = pf_make_context(pv_path, pv_source);
  pv_tokens = pf_tokenize(pv_ctx);
  if (pn_truthy(({ PVal _l5070 = pv_cmd; PVal _r5070 = pn_str("lex"); pn_bool(pn_eq(_l5070, _r5070)); }))) {
    PVal pv_k = pn_int(0LL);
    while (pn_truthy(({ PVal _l5071 = pv_k; PVal _r5071 = pn_len(pv_tokens); pn_bool(pn_cmp(_l5071, _r5071) < 0); }))) {
      PVal pv_tk = pn_get(pv_tokens, pv_k);
      (void)(pn_print((PVal[]){({ PVal _l5072 = ({ PVal _l5073 = ({ PVal _l5074 = ({ PVal _l5075 = ({ PVal _l5076 = ({ PVal _l5077 = pn_to_str(pn_get(pv_tk, pn_str("line"))); PVal _r5077 = pn_str(":"); pn_add(_l5077, _r5077); }); PVal _r5076 = pn_to_str(pn_get(pv_tk, pn_str("col"))); pn_add(_l5076, _r5076); }); PVal _r5075 = pn_str(" "); pn_add(_l5075, _r5075); }); PVal _r5074 = pn_get(pv_tk, pn_str("kind")); pn_add(_l5074, _r5074); }); PVal _r5073 = pn_str(" "); pn_add(_l5073, _r5073); }); PVal _r5072 = pn_get(pv_tk, pn_str("value")); pn_add(_l5072, _r5072); })}, 1));
      pv_k = ({ PVal _l5078 = pv_k; PVal _r5078 = pn_int(1LL); pn_add(_l5078, _r5078); });
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_prog = pf_parse(pv_ctx, pv_tokens);
  if (pn_truthy(({ PVal _l5079 = pv_cmd; PVal _r5079 = pn_str("ast"); pn_bool(pn_eq(_l5079, _r5079)); }))) {
    (void)(pn_print((PVal[]){pf_summarize_program(pv_prog)}, 1));
    (void)(pn_exit(pn_int(0LL)));
  }
  (void)(pf_check(pv_ctx, pv_prog));
  pv_elapsed_ms = ({ PVal _l5080 = ({ PVal _l5081 = pn_now(); PVal _r5081 = pv_t0; pn_sub(_l5081, _r5081); }); PVal _r5080 = pn_float(1000.0); pn_mul(_l5080, _r5080); });
  if (pn_truthy(({ PVal _o5082 = ({ PVal _o5083 = ({ PVal _l5084 = pv_cmd; PVal _r5084 = pn_str("check"); pn_bool(pn_eq(_l5084, _r5084)); }); pn_truthy(_o5083) ? _o5083 : (({ PVal _l5085 = pv_cmd; PVal _r5085 = pn_str("lint"); pn_bool(pn_eq(_l5085, _r5085)); })); }); pn_truthy(_o5082) ? _o5082 : (({ PVal _l5086 = pv_cmd; PVal _r5086 = pn_str("verify"); pn_bool(pn_eq(_l5086, _r5086)); })); }))) {
    if (pn_truthy(pv_as_json)) {
      (void)(pn_print((PVal[]){pf_format_json(pv_ctx, pv_elapsed_ms)}, 1));
    } else {
      PVal pv_report = pf_format_human(pv_ctx);
      if (pn_truthy(({ PVal _l5087 = pn_len(pv_report); PVal _r5087 = pn_int(0LL); pn_bool(pn_cmp(_l5087, _r5087) > 0); }))) {
        (void)(pn_print((PVal[]){pv_report}, 1));
      }
      if (pn_truthy(pn_bool(!pn_truthy(pv_quiet)))) {
        (void)(pn_print((PVal[]){({ PVal _l5088 = ({ PVal _l5089 = ({ PVal _l5090 = ({ PVal _l5091 = ({ PVal _l5092 = ({ PVal _l5093 = ({ PVal _l5094 = ({ PVal _l5095 = ({ PVal _l5096 = pv_cmd; PVal _r5096 = pn_str(" "); pn_add(_l5096, _r5096); }); PVal _r5095 = pv_path; pn_add(_l5095, _r5095); }); PVal _r5094 = pn_str(" in "); pn_add(_l5094, _r5094); }); PVal _r5093 = pn_to_str(pv_elapsed_ms); pn_add(_l5093, _r5093); }); PVal _r5092 = pn_str(" ms \xe2\x80\x94 "); pn_add(_l5092, _r5092); }); PVal _r5091 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l5091, _r5091); }); PVal _r5090 = pn_str(" error(s), "); pn_add(_l5090, _r5090); }); PVal _r5089 = pn_to_str(pn_get(pv_ctx, pn_str("warnings"))); pn_add(_l5089, _r5089); }); PVal _r5088 = pn_str(" warning(s)"); pn_add(_l5088, _r5088); })}, 1));
      }
    }
    PVal pv_fail_warn = ({ PVal _a5097 = ({ PVal _o5098 = pv_strict; pn_truthy(_o5098) ? _o5098 : (({ PVal _l5099 = pv_cmd; PVal _r5099 = pn_str("verify"); pn_bool(pn_eq(_l5099, _r5099)); })); }); pn_truthy(_a5097) ? (({ PVal _l5100 = pn_get(pv_ctx, pn_str("warnings")); PVal _r5100 = pn_int(0LL); pn_bool(pn_cmp(_l5100, _r5100) > 0); })) : _a5097; });
    if (pn_truthy(({ PVal _o5101 = ({ PVal _l5102 = pn_get(pv_ctx, pn_str("errors")); PVal _r5102 = pn_int(0LL); pn_bool(pn_cmp(_l5102, _r5102) > 0); }); pn_truthy(_o5101) ? _o5101 : (pv_fail_warn); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5103 = pv_cmd; PVal _r5103 = pn_str("explain"); pn_bool(pn_eq(_l5103, _r5103)); }))) {
    if (pn_truthy(pv_as_json)) {
      (void)(pn_print((PVal[]){pf_format_json(pv_ctx, pv_elapsed_ms)}, 1));
    } else {
      (void)(pn_print((PVal[]){({ PVal _l5104 = pn_str("# Explain: "); PVal _r5104 = pv_path; pn_add(_l5104, _r5104); })}, 1));
      (void)(pn_print((PVal[]){pf_summarize_program(pv_prog)}, 1));
      (void)(pn_print((PVal[]){({ PVal _l5105 = ({ PVal _l5106 = ({ PVal _l5107 = ({ PVal _l5108 = ({ PVal _l5109 = ({ PVal _l5110 = pn_str("diagnostics: "); PVal _r5110 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l5110, _r5110); }); PVal _r5109 = pn_str(" error(s), "); pn_add(_l5109, _r5109); }); PVal _r5108 = pn_to_str(pn_get(pv_ctx, pn_str("warnings"))); pn_add(_l5108, _r5108); }); PVal _r5107 = pn_str(" warning(s) ("); pn_add(_l5107, _r5107); }); PVal _r5106 = pn_to_str(pv_elapsed_ms); pn_add(_l5106, _r5106); }); PVal _r5105 = pn_str(" ms)"); pn_add(_l5105, _r5105); })}, 1));
      PVal pv_report = pf_format_human(pv_ctx);
      if (pn_truthy(({ PVal _l5111 = pn_len(pv_report); PVal _r5111 = pn_int(0LL); pn_bool(pn_cmp(_l5111, _r5111) > 0); }))) {
        (void)(pn_print((PVal[]){pv_report}, 1));
      }
    }
    if (pn_truthy(({ PVal _l5112 = pn_get(pv_ctx, pn_str("errors")); PVal _r5112 = pn_int(0LL); pn_bool(pn_cmp(_l5112, _r5112) > 0); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5113 = pn_get(pv_ctx, pn_str("errors")); PVal _r5113 = pn_int(0LL); pn_bool(pn_cmp(_l5113, _r5113) > 0); }))) {
    PVal pv_report = pf_format_human(pv_ctx);
    if (pn_truthy(({ PVal _l5114 = pn_len(pv_report); PVal _r5114 = pn_int(0LL); pn_bool(pn_cmp(_l5114, _r5114) > 0); }))) {
      (void)(pn_print((PVal[]){pv_report}, 1));
    }
    (void)(pn_print((PVal[]){({ PVal _l5115 = ({ PVal _l5116 = ({ PVal _l5117 = ({ PVal _l5118 = pn_str("aborted before compile \xe2\x80\x94 "); PVal _r5118 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l5118, _r5118); }); PVal _r5117 = pn_str(" error(s) caught in "); pn_add(_l5117, _r5117); }); PVal _r5116 = pn_to_str(pv_elapsed_ms); pn_add(_l5116, _r5116); }); PVal _r5115 = pn_str(" ms"); pn_add(_l5115, _r5115); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  if (pn_truthy(({ PVal _l5119 = pv_cmd; PVal _r5119 = pn_str("emit-js"); pn_bool(pn_eq(_l5119, _r5119)); }))) {
    PVal pv_js_src = pf_emit_js_bundle(pv_path);
    if (pn_truthy(({ PVal _l5120 = pv_out_path; PVal _r5120 = pn_str(""); pn_bool(!pn_eq(_l5120, _r5120)); }))) {
      (void)(pn_write_file(pv_out_path, pv_js_src));
    } else {
      (void)(pn_print((PVal[]){pv_js_src}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _o5121 = ({ PVal _l5122 = pv_cmd; PVal _r5122 = pn_str("web"); pn_bool(pn_eq(_l5122, _r5122)); }); pn_truthy(_o5121) ? _o5121 : (({ PVal _a5123 = ({ PVal _l5124 = pv_cmd; PVal _r5124 = pn_str("build"); pn_bool(pn_eq(_l5124, _r5124)); }); pn_truthy(_a5123) ? (pv_web_mode) : _a5123; })); }))) {
    PVal pv_target_html = pv_out_path;
    if (pn_truthy(({ PVal _l5125 = pv_target_html; PVal _r5125 = pn_str(""); pn_bool(pn_eq(_l5125, _r5125)); }))) {
      if (pn_truthy(pn_ends_with(pv_path, pn_str(".pn")))) {
        pv_target_html = ({ PVal _l5126 = pn_substring(pv_path, pn_int(0LL), ({ PVal _l5127 = pn_len(pv_path); PVal _r5127 = pn_int(3LL); pn_sub(_l5127, _r5127); })); PVal _r5126 = pn_str(".html"); pn_add(_l5126, _r5126); });
      } else {
        pv_target_html = ({ PVal _l5128 = pv_path; PVal _r5128 = pn_str(".html"); pn_add(_l5128, _r5128); });
      }
    }
    PVal pv_html = pf_emit_web_bundle(pv_path, pv_web_title, pv_web_width, pv_web_height);
    (void)(pn_write_file(pv_target_html, pv_html));
    if (pn_truthy(pn_bool(!pn_truthy(pv_quiet)))) {
      (void)(pn_print((PVal[]){({ PVal _l5129 = ({ PVal _l5130 = ({ PVal _l5131 = ({ PVal _l5132 = pn_str("built "); PVal _r5132 = pv_target_html; pn_add(_l5132, _r5132); }); PVal _r5131 = pn_str(" ("); pn_add(_l5131, _r5131); }); PVal _r5130 = pn_to_str(pn_fs_size(pv_target_html)); pn_add(_l5130, _r5130); }); PVal _r5129 = pn_str(" bytes, WebGL2)"); pn_add(_l5129, _r5129); })}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5133 = pv_cmd; PVal _r5133 = pn_str("emit-c"); pn_bool(pn_eq(_l5133, _r5133)); }))) {
    PVal pv_c_src = pf_emit_c(pv_prog);
    if (pn_truthy(({ PVal _l5134 = pv_out_path; PVal _r5134 = pn_str(""); pn_bool(!pn_eq(_l5134, _r5134)); }))) {
      (void)(pn_write_file(pv_out_path, pv_c_src));
    } else {
      (void)(pn_print((PVal[]){pv_c_src}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5135 = pv_cmd; PVal _r5135 = pn_str("emit-full"); pn_bool(pn_eq(_l5135, _r5135)); }))) {
    PVal pv_full_c = pf_emit_full_bundle(pv_path);
    if (pn_truthy(({ PVal _l5136 = pv_out_path; PVal _r5136 = pn_str(""); pn_bool(!pn_eq(_l5136, _r5136)); }))) {
      (void)(pn_write_file(pv_out_path, pv_full_c));
    } else {
      (void)(pn_print((PVal[]){pv_full_c}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5137 = pv_cmd; PVal _r5137 = pn_str("build"); pn_bool(pn_eq(_l5137, _r5137)); }))) {
    PVal pv_target_bin = pv_out_path;
    if (pn_truthy(({ PVal _l5138 = pv_target_bin; PVal _r5138 = pn_str(""); pn_bool(pn_eq(_l5138, _r5138)); }))) {
      if (pn_truthy(pn_ends_with(pv_path, pn_str(".pn")))) {
        pv_target_bin = pn_substring(pv_path, pn_int(0LL), ({ PVal _l5139 = pn_len(pv_path); PVal _r5139 = pn_int(3LL); pn_sub(_l5139, _r5139); }));
      } else {
        pv_target_bin = ({ PVal _l5140 = pv_path; PVal _r5140 = pn_str(".out"); pn_add(_l5140, _r5140); });
      }
    }
    PVal pv_tmp_c = ({ PVal _l5141 = ({ PVal _l5142 = pn_str("/tmp/pano_cli_build_"); PVal _r5142 = pn_to_str(pn_getpid()); pn_add(_l5142, _r5142); }); PVal _r5141 = pn_str(".c"); pn_add(_l5141, _r5141); });
    PVal pv_full_c = pn_str("");
    if (pn_truthy(pf_can_emit_fast(pv_prog))) {
      pv_full_c = pf_emit_c(pv_prog);
    } else {
      pv_full_c = pf_emit_full_bundle(pv_path);
    }
    (void)(pn_write_file(pv_tmp_c, pv_full_c));
    PVal pv_flags = pn_str("-O0 -pipe");
    if (pn_truthy(pv_release)) {
      pv_flags = pn_str("-O3 -march=native -pipe");
    }
    PVal pv_bres = pn_process_run(({ PVal _l5143 = ({ PVal _l5144 = ({ PVal _l5145 = ({ PVal _l5146 = ({ PVal _l5147 = ({ PVal _l5148 = pn_str("gcc "); PVal _r5148 = pv_flags; pn_add(_l5148, _r5148); }); PVal _r5147 = pn_str(" "); pn_add(_l5147, _r5147); }); PVal _r5146 = pv_tmp_c; pn_add(_l5146, _r5146); }); PVal _r5145 = pn_str(" -lm -o "); pn_add(_l5145, _r5145); }); PVal _r5144 = pv_target_bin; pn_add(_l5144, _r5144); }); PVal _r5143 = pn_str(" 2>&1"); pn_add(_l5143, _r5143); }));
    (void)(pn_fs_remove(pv_tmp_c));
    if (pn_truthy(({ PVal _l5149 = pn_get(pv_bres, pn_str("code")); PVal _r5149 = pn_int(0LL); pn_bool(!pn_eq(_l5149, _r5149)); }))) {
      (void)(pn_print((PVal[]){({ PVal _l5150 = pn_str("error: C compile failed:\n"); PVal _r5150 = pn_get(pv_bres, pn_str("stdout")); pn_add(_l5150, _r5150); })}, 1));
      (void)(pn_exit(pn_int(1LL)));
    }
    if (pn_truthy(pn_bool(!pn_truthy(pv_quiet)))) {
      (void)(pn_print((PVal[]){({ PVal _l5151 = ({ PVal _l5152 = ({ PVal _l5153 = ({ PVal _l5154 = pn_str("built "); PVal _r5154 = pv_target_bin; pn_add(_l5154, _r5154); }); PVal _r5153 = pn_str(" ("); pn_add(_l5153, _r5153); }); PVal _r5152 = pn_to_str(pn_fs_size(pv_target_bin)); pn_add(_l5152, _r5152); }); PVal _r5151 = pn_str(" bytes)"); pn_add(_l5151, _r5151); })}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5155 = pv_cmd; PVal _r5155 = pn_str("run"); pn_bool(pn_eq(_l5155, _r5155)); }))) {
    if (pn_truthy(pf_can_emit_fast(pv_prog))) {
      PVal pv_rtc = ({ PVal _l5156 = ({ PVal _l5157 = pn_str("/tmp/pano_cli_run_"); PVal _r5157 = pn_to_str(pn_getpid()); pn_add(_l5157, _r5157); }); PVal _r5156 = pn_str(".c"); pn_add(_l5156, _r5156); });
      PVal pv_rtb = ({ PVal _l5158 = pn_str("/tmp/pano_cli_run_"); PVal _r5158 = pn_to_str(pn_getpid()); pn_add(_l5158, _r5158); });
      (void)(pn_write_file(pv_rtc, pf_emit_c(pv_prog)));
      PVal pv_rcr = pn_process_run(({ PVal _l5159 = ({ PVal _l5160 = ({ PVal _l5161 = ({ PVal _l5162 = pn_str("gcc -O0 -pipe "); PVal _r5162 = pv_rtc; pn_add(_l5162, _r5162); }); PVal _r5161 = pn_str(" -o "); pn_add(_l5161, _r5161); }); PVal _r5160 = pv_rtb; pn_add(_l5160, _r5160); }); PVal _r5159 = pn_str(" 2>&1"); pn_add(_l5159, _r5159); }));
      (void)(pn_fs_remove(pv_rtc));
      if (pn_truthy(({ PVal _l5163 = pn_get(pv_rcr, pn_str("code")); PVal _r5163 = pn_int(0LL); pn_bool(pn_eq(_l5163, _r5163)); }))) {
        PVal pv_rrr = pn_process_run(({ PVal _l5164 = pv_rtb; PVal _r5164 = pn_str(" 2>&1"); pn_add(_l5164, _r5164); }));
        (void)(pn_fs_remove(pv_rtb));
        (void)(pn_stdout_raw(pn_get(pv_rrr, pn_str("stdout"))));
        if (pn_truthy(({ PVal _l5165 = pn_get(pv_rrr, pn_str("code")); PVal _r5165 = pn_int(0LL); pn_bool(!pn_eq(_l5165, _r5165)); }))) {
          (void)(pn_exit(pn_int(1LL)));
        }
        (void)(pn_exit(pn_int(0LL)));
      }
      (void)(pn_fs_remove(pv_rtb));
    }
    (void)(pf_execute(pv_prog));
    (void)(pn_exit(pn_int(0LL)));
  }
  (void)(pn_print((PVal[]){({ PVal _l5166 = ({ PVal _l5167 = pn_str("error: unknown command '"); PVal _r5167 = pv_cmd; pn_add(_l5167, _r5167); }); PVal _r5166 = pn_str("'"); pn_add(_l5166, _r5166); })}, 1));
  (void)(pf_print_usage());
  (void)(pn_exit(pn_int(2LL)));
  return 0;
}
