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
static PVal pn_list_new_cap(int64_t cap) {
  if (cap < 8) cap = 8;
  PList *pl = (PList*)malloc(sizeof(PList));
  pl->len = 0; pl->cap = cap; pl->items = (PVal*)malloc(sizeof(PVal) * (size_t)cap);
  PVal v; v.tag = PN_LIST; v.u.l = pl; return v;
}
static PVal pn_list_new(void) { return pn_list_new_cap(8); }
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
  if (dv.tag == PN_DICT) return pn_bool(pn_dict_find(dv.u.d, k) >= 0);
  if (dv.tag == PN_LIST) {
    for (int64_t i = 0; i < dv.u.l->len; i++) if (pn_eq(dv.u.l->items[i], k)) return pn_bool(1);
    return pn_bool(0);
  }
  if (dv.tag == PN_STR && k.tag == PN_STR) {
    size_t sn = dv.u.s->len, tn = k.u.s->len;
    if (tn == 0) return pn_bool(1);
    if (tn > sn) return pn_bool(0);
    const char *sp = dv.u.s->data, *tp = k.u.s->data;
    for (size_t i = 0; i <= sn - tn; i++) {
      if (sp[i] == tp[0] && (tn == 1 || memcmp(sp + i, tp, tn) == 0)) return pn_bool(1);
    }
    return pn_bool(0);
  }
  return pn_bool(0);
}
static PVal pn_keys(PVal dv) {
  PVal out = pn_list_new();
  if (dv.tag == PN_DICT) {
    for (int64_t i = 0; i < dv.u.d->len; i++) pn_list_push(out, dv.u.d->keys[i]);
  }
  return out;
}
static PVal pn_values(PVal dv) {
  PVal out = pn_list_new();
  if (dv.tag == PN_DICT) {
    for (int64_t i = 0; i < dv.u.d->len; i++) pn_list_push(out, dv.u.d->vals[i]);
  }
  return out;
}
static PVal pn_reverse(PVal lv) {
  if (lv.tag == PN_LIST) {
    int64_t i = 0, j = lv.u.l->len - 1;
    while (i < j) { PVal t = lv.u.l->items[i]; lv.u.l->items[i] = lv.u.l->items[j]; lv.u.l->items[j] = t; i++; j--; }
  }
  return lv;
}
static inline int pn_cmp(PVal a, PVal b);
static int pn_qsort_cmp(const void *pa, const void *pb) {
  return pn_cmp(*(const PVal*)pa, *(const PVal*)pb);
}
static PVal pn_sort(PVal lv) {
  if (lv.tag == PN_LIST && lv.u.l->len > 1) {
    qsort(lv.u.l->items, (size_t)lv.u.l->len, sizeof(PVal), pn_qsort_cmp);
  }
  return lv;
}
static PVal pn_extend(PVal lv, PVal other) {
  if (lv.tag == PN_LIST && other.tag == PN_LIST) {
    for (int64_t i = 0; i < other.u.l->len; i++) pn_list_push(lv, other.u.l->items[i]);
  }
  return pn_null();
}
static PVal pn_remove(PVal obj, PVal arg) {
  if (obj.tag == PN_LIST) {
    PList *pl = obj.u.l;
    int64_t idx = arg.u.i;
    if (idx < 0) idx += pl->len;
    if (idx < 0 || idx >= pl->len) return pn_null();
    PVal res = pl->items[idx];
    for (int64_t i = idx; i + 1 < pl->len; i++) pl->items[i] = pl->items[i + 1];
    pl->len--;
    return res;
  }
  if (obj.tag == PN_DICT) {
    PDict *pd = obj.u.d;
    int64_t idx = pn_dict_find(pd, arg);
    if (idx < 0) return pn_null();
    PVal res = pd->vals[idx];
    for (int64_t i = idx; i + 1 < pd->len; i++) { pd->keys[i] = pd->keys[i + 1]; pd->vals[i] = pd->vals[i + 1]; }
    pd->len--;
    if (pd->buckets) pn_dict_rehash(pd, pd->nbuckets);
    return res;
  }
  return pn_null();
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
    int64_t na = a.u.l->len, nb = b.u.l->len;
    PVal r = pn_list_new_cap(na + nb);
    if (na > 0) memcpy(r.u.l->items, a.u.l->items, sizeof(PVal) * (size_t)na);
    if (nb > 0) memcpy(r.u.l->items + na, b.u.l->items, sizeof(PVal) * (size_t)nb);
    r.u.l->len = na + nb;
    return r;
  }
  return pn_float(pn_num(a) + pn_num(b));
}
static inline PVal pn_sub(PVal a, PVal b) { if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i - b.u.i); return pn_float(pn_num(a) - pn_num(b)); }
static inline PVal pn_mul(PVal a, PVal b) { if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i * b.u.i); return pn_float(pn_num(a) * pn_num(b)); }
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
static inline int pn_cmp(PVal a, PVal b) {
  if (a.tag == PN_INT && b.tag == PN_INT) return a.u.i < b.u.i ? -1 : (a.u.i > b.u.i ? 1 : 0);
  if (a.tag == PN_STR && b.tag == PN_STR) {
    size_t m = a.u.s->len < b.u.s->len ? a.u.s->len : b.u.s->len;
    int c = m ? memcmp(a.u.s->data, b.u.s->data, m) : 0;
    return c != 0 ? c : (a.u.s->len < b.u.s->len ? -1 : (a.u.s->len > b.u.s->len ? 1 : 0));
  }
  double x = pn_num(a), y = pn_num(b); return x < y ? -1 : (x > y ? 1 : 0);
}
static inline PVal pn_neg(PVal a) { if (a.tag == PN_INT) return pn_int(-a.u.i); return pn_float(-pn_num(a)); }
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
  if (obj.tag == PN_LIST) { int64_t i = idx.u.i; if (i < 0) i += obj.u.l->len; if (i < 0 || i >= obj.u.l->len) pn_die("list index out of range"); return obj.u.l->items[i]; }
  if (obj.tag == PN_DICT) return pn_dict_get(obj, idx);
  if (obj.tag == PN_STR) {
    int64_t i = idx.u.i; if (i < 0) i += (int64_t)pn_utf8_len(obj.u.s->data, obj.u.s->len);
    if (i < 0) pn_die("string index out of range");
    size_t b0 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, i);
    size_t b1 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, i + 1);
    if (b0 >= obj.u.s->len) pn_die("string index out of range");
    return pn_str_n(obj.u.s->data + b0, b1 - b0);
  }
  pn_die("cannot index value"); return pn_null();
}
static PVal pn_set(PVal obj, PVal idx, PVal val) {
  if (obj.tag == PN_LIST) { int64_t i = idx.u.i; if (i < 0) i += obj.u.l->len; if (i < 0 || i >= obj.u.l->len) pn_die("list index out of range"); obj.u.l->items[i] = val; return val; }
  if (obj.tag == PN_DICT) return pn_dict_set(obj, idx, val);
  pn_die("cannot assign index"); return pn_null();
}
static PVal pn_slice(PVal obj, PVal start, PVal end, PVal stepv) {
  int64_t step = (stepv.tag == PN_NULL) ? 1 : stepv.u.i;
  if (step == 0) pn_die("slice step cannot be zero");
  if (obj.tag == PN_LIST) {
    int64_t n = obj.u.l->len;
    if (step == 1) {
      int64_t st = (start.tag == PN_NULL) ? 0 : start.u.i;
      int64_t en = (end.tag == PN_NULL) ? n : end.u.i;
      if (st < 0) st += n; if (en < 0) en += n;
      if (st < 0) st = 0; else if (st > n) st = n;
      if (en < 0) en = 0; else if (en > n) en = n;
      PVal out = pn_list_new_cap(en > st ? en - st : 8);
      if (en > st) { memcpy(out.u.l->items, obj.u.l->items + st, sizeof(PVal) * (size_t)(en - st)); out.u.l->len = en - st; }
      return out;
    }
    PVal out = pn_list_new();
    if (step > 0) {
      int64_t st = (start.tag == PN_NULL) ? 0 : start.u.i;
      int64_t en = (end.tag == PN_NULL) ? n : end.u.i;
      if (st < 0) st += n; if (en < 0) en += n;
      if (st < 0) st = 0; else if (st > n) st = n;
      if (en < 0) en = 0; else if (en > n) en = n;
      for (int64_t i = st; i < en; i += step) pn_list_push(out, obj.u.l->items[i]);
    } else {
      int64_t st = (start.tag == PN_NULL) ? n - 1 : start.u.i;
      int64_t en = (end.tag == PN_NULL) ? -1 : end.u.i;
      if (st < 0) st += n; if (end.tag != PN_NULL && en < 0) en += n;
      if (st < -1) st = -1; else if (st >= n) st = n - 1;
      if (en < -1) en = -1; else if (en >= n) en = n - 1;
      for (int64_t i = st; i > en; i += step) pn_list_push(out, obj.u.l->items[i]);
    }
    return out;
  }
  if (obj.tag == PN_STR) {
    int64_t n = (int64_t)pn_utf8_len(obj.u.s->data, obj.u.s->len);
    if (step == 1) {
      int64_t st = (start.tag == PN_NULL) ? 0 : start.u.i;
      int64_t en = (end.tag == PN_NULL) ? n : end.u.i;
      if (st < 0) st += n; if (en < 0) en += n;
      if (st < 0) st = 0; else if (st > n) st = n;
      if (en < 0) en = 0; else if (en > n) en = n;
      if (en <= st) return pn_str_n("", 0);
      size_t b0 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, st);
      size_t b1 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, en);
      return pn_str_n(obj.u.s->data + b0, b1 - b0);
    }
    if (n == 0) return pn_str_n("", 0);
    size_t *offs = (size_t*)malloc(sizeof(size_t) * (size_t)(n + 1));
    int64_t ci = 0;
    for (size_t bi = 0; bi < obj.u.s->len; bi++) { if (((unsigned char)obj.u.s->data[bi] & 0xC0) != 0x80) offs[ci++] = bi; }
    offs[n] = obj.u.s->len;
    char *tmp = (char*)malloc(obj.u.s->len + 1); size_t pos = 0;
    if (step > 0) {
      int64_t st = (start.tag == PN_NULL) ? 0 : start.u.i;
      int64_t en = (end.tag == PN_NULL) ? n : end.u.i;
      if (st < 0) st += n; if (en < 0) en += n;
      if (st < 0) st = 0; else if (st > n) st = n;
      if (en < 0) en = 0; else if (en > n) en = n;
      for (int64_t i = st; i < en; i += step) { size_t bl = offs[i+1] - offs[i]; memcpy(tmp + pos, obj.u.s->data + offs[i], bl); pos += bl; }
    } else {
      int64_t st = (start.tag == PN_NULL) ? n - 1 : start.u.i;
      int64_t en = (end.tag == PN_NULL) ? -1 : end.u.i;
      if (st < 0) st += n; if (end.tag != PN_NULL && en < 0) en += n;
      if (st < -1) st = -1; else if (st >= n) st = n - 1;
      if (en < -1) en = -1; else if (en >= n) en = n - 1;
      for (int64_t i = st; i > en; i += step) { size_t bl = offs[i+1] - offs[i]; memcpy(tmp + pos, obj.u.s->data + offs[i], bl); pos += bl; }
    }
    PVal r = pn_str_n(tmp, pos); free(tmp); free(offs); return r;
  }
  pn_die("cannot slice value"); return pn_null();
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
  size_t n = (size_t)l.u.l->len;
  if (n == 0) { PVal v; v.tag = PN_STR; v.u.s = &pn_empty_str; return v; }
  PStr *ps = (PStr*)malloc(sizeof(PStr) + n + 1);
  ps->data = (char*)(ps + 1); ps->len = n;
  for (size_t i = 0; i < n; i++) ps->data[i] = (char)(l.u.l->items[i].u.i & 0xFF);
  ps->data[n] = '\0';
  PVal r; r.tag = PN_STR; r.u.s = ps; return r;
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
static PVal pn_index_of_from(PVal s, PVal sub, PVal from) {
  size_t sn = s.u.s->len, tn = sub.u.s->len;
  size_t start = pn_utf8_byte_off(s.u.s->data, sn, from.u.i);
  if (tn == 0) return pn_int(from.u.i < 0 ? 0 : from.u.i);
  if (start + tn > sn) return pn_int(-1);
  const char *sp = s.u.s->data, *tp = sub.u.s->data;
  size_t lim = sn - tn;
  for (size_t i = start; i <= lim; i++) {
    if (sp[i] == tp[0] && (tn == 1 || memcmp(sp + i, tp, tn) == 0)) {
      return pn_int((int64_t)pn_utf8_len(sp, i));
    }
  }
  return pn_int(-1);
}
static PVal pn_to_int_base(PVal v, PVal base) {
  if (v.tag == PN_STR) return pn_int(strtoll(v.u.s->data, NULL, (int)base.u.i));
  if (v.tag == PN_INT) return v;
  if (v.tag == PN_FLOAT) return pn_int((int64_t)v.u.f);
  if (v.tag == PN_BOOL) return pn_int(v.u.i);
  pn_die("int() unsupported type"); return pn_int(0);
}
static PVal pn_split_ws(PVal s) {
  PVal out = pn_list_new();
  const char *p = s.u.s->data; size_t n = s.u.s->len, i = 0;
  while (i < n) {
    while (i < n && isspace((unsigned char)p[i])) i++;
    if (i >= n) break;
    size_t st = i;
    while (i < n && !isspace((unsigned char)p[i])) i++;
    pn_list_push(out, pn_str_n(p + st, i - st));
  }
  return out;
}
static PVal pn_replace_n(PVal s, PVal oldv, PVal newv, PVal maxv) {
  const char *sp = s.u.s->data, *op = oldv.u.s->data, *np = newv.u.s->data;
  size_t sn = s.u.s->len, on = oldv.u.s->len, nn = newv.u.s->len;
  int64_t limit = maxv.u.i, done = 0;
  if (on == 0 || limit == 0) return s;
  PBuf b = {NULL,0,0}; size_t i = 0;
  while (i < sn) {
    if ((limit < 0 || done < limit) && i + on <= sn && sp[i] == op[0] && (on == 1 || memcmp(sp + i, op, on) == 0)) {
      pb_add(&b, np, nn); i += on; done++;
    } else { pb_add(&b, sp + i, 1); i++; }
  }
  PVal r = pn_str_n(b.data ? b.data : "", b.len); free(b.data); return r;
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
  int64_t n = lv.u.l->len;
  if (n == 0) return pn_str_n("", 0);
  size_t sepl = sep.u.s->len, total = 0;
  int all_str = 1;
  for (int64_t i = 0; i < n; i++) {
    PVal it = lv.u.l->items[i];
    if (it.tag != PN_STR) { all_str = 0; break; }
    if (i > 0) total += sepl;
    total += it.u.s->len;
  }
  if (all_str) {
    if (total == 0) return pn_str_n("", 0);
    PStr *ps = (PStr*)malloc(sizeof(PStr) + total + 1);
    ps->data = (char*)(ps + 1); ps->len = total;
    size_t pos = 0;
    for (int64_t i = 0; i < n; i++) {
      if (i > 0 && sepl > 0) { memcpy(ps->data + pos, sep.u.s->data, sepl); pos += sepl; }
      PStr *it = lv.u.l->items[i].u.s;
      if (it->len > 0) { memcpy(ps->data + pos, it->data, it->len); pos += it->len; }
    }
    ps->data[total] = '\0';
    PVal r; r.tag = PN_STR; r.u.s = ps; return r;
  }
  PBuf b = {NULL,0,0};
  for (int64_t i = 0; i < n; i++) {
    if (i > 0) pb_add(&b, sep.u.s->data, sepl);
    PVal sv = pn_to_str(lv.u.l->items[i]); pb_add(&b, sv.u.s->data, sv.u.s->len);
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

static PVal pv_chk_export_cache;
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

static PVal pf_m1_make_context(PVal pv_path, PVal pv_source);
static PVal pf_m1_report_error(PVal pv_ctx, PVal pv_code, PVal pv_message, PVal pv_line, PVal pv_col, PVal pv_help);
static PVal pf_m1_report_warning(PVal pv_ctx, PVal pv_code, PVal pv_message, PVal pv_line, PVal pv_col, PVal pv_help);
static PVal pf_m1_repeat_char(PVal pv_ch, PVal pv_count);
static PVal pf_m1_json_escape(PVal pv_text);
static PVal pf_m1_edit_distance(PVal pv_a, PVal pv_b);
static PVal pf_m1_suggest_identifier(PVal pv_name, PVal pv_candidates);
static PVal pf_m1_format_human(PVal pv_ctx);
static PVal pf_m1_format_json(PVal pv_ctx, PVal pv_elapsed_ms);
static PVal pf_m3_make_token(PVal pv_kind, PVal pv_value, PVal pv_line, PVal pv_col);
static PVal pf_m3_is_keyword(PVal pv_word);
static PVal pf_m2_lex_hex_val(PVal pv_b);
static PVal pf_m2_lex_push_utf8(PVal pv_buf, PVal pv_cp);
static PVal pf_m2_slice_ascii(PVal pv_raw, PVal pv_start, PVal pv_end);
static PVal pf_m2_tokenize(PVal pv_ctx);
static PVal pf_m4_make_parser(PVal pv_ctx, PVal pv_tokens);
static PVal pf_m4_peek(PVal pv_p);
static PVal pf_m4_peek_nonl(PVal pv_p);
static PVal pf_m4_advance(PVal pv_p);
static PVal pf_m4_skip_newlines(PVal pv_p);
static PVal pf_m4_match_op(PVal pv_p, PVal pv_op);
static PVal pf_m4_match_kw(PVal pv_p, PVal pv_kw);
static PVal pf_m4_expect_op(PVal pv_p, PVal pv_op, PVal pv_code, PVal pv_help);
static PVal pf_m4_parse_type(PVal pv_p);
static PVal pf_m4_parse(PVal pv_ctx, PVal pv_tokens);
static PVal pf_m4_parse_block(PVal pv_p);
static PVal pf_m4_parse_stmt(PVal pv_p);
static PVal pf_m4_parse_expr(PVal pv_p);
static PVal pf_m4_parse_or(PVal pv_p);
static PVal pf_m4_parse_and(PVal pv_p);
static PVal pf_m4_parse_eq(PVal pv_p);
static PVal pf_m4_parse_cmp(PVal pv_p);
static PVal pf_m4_parse_add(PVal pv_p);
static PVal pf_m4_parse_mul(PVal pv_p);
static PVal pf_m4_parse_unary(PVal pv_p);
static PVal pf_m4_parse_postfix(PVal pv_p);
static PVal pf_m4_parse_primary(PVal pv_p);
static PVal pf_m5_summarize_program(PVal pv_prog);
static PVal pf_m6_chk_dirname(PVal pv_path);
static PVal pf_m6_chk_normalize(PVal pv_path);
static PVal pf_m6_chk_resolve_module(PVal pv_base_file, PVal pv_imp_path);
static PVal pf_m6_chk_literal_ty(PVal pv_val);
static PVal pf_m6_chk_invalidate_cache(PVal pv_path);
static PVal pf_m6_chk_load_exports(PVal pv_mod_path, PVal pv_visited);
static PVal pf_m6_builtin_signatures(void);
static PVal pf_m6_types_compatible(PVal pv_expected, PVal pv_actual);
static PVal pf_m6_make_checker(PVal pv_ctx);
static PVal pf_m6_push_scope(PVal pv_c);
static PVal pf_m6_pop_scope(PVal pv_c);
static PVal pf_m6_collect_names(PVal pv_c);
static PVal pf_m6_lookup_var(PVal pv_c, PVal pv_name);
static PVal pf_m6_define_var(PVal pv_c, PVal pv_name, PVal pv_ty, PVal pv_mutable, PVal pv_kind, PVal pv_line, PVal pv_col);
static PVal pf_m6_always_returns(PVal pv_stmts);
static PVal pf_m6_check(PVal pv_ctx, PVal pv_prog);
static PVal pf_m6_check_stmts(PVal pv_c, PVal pv_stmts);
static PVal pf_m6_check_stmt(PVal pv_c, PVal pv_s);
static PVal pf_m6_check_expr(PVal pv_c, PVal pv_e);
static PVal pf_m7_c_escape(PVal pv_text);
static PVal pf_m7_c_type(PVal pv_ty);
static PVal pf_m7_infer_type(PVal pv_state, PVal pv_e);
static PVal pf_m7_emit_print(PVal pv_state, PVal pv_args);
static PVal pf_m7_emit_expr(PVal pv_state, PVal pv_e);
static PVal pf_m7_emit_stmt(PVal pv_state, PVal pv_s, PVal pv_indent);
static PVal pf_m7_emit_c(PVal pv_prog);
static PVal pf_m7_fast_scalar(PVal pv_t);
static PVal pf_m7_fast_num(PVal pv_t);
static PVal pf_m7_fast_copy(PVal pv_d);
static PVal pf_m7_fast_expr(PVal pv_st, PVal pv_e);
static PVal pf_m7_fast_block(PVal pv_st, PVal pv_stmts);
static PVal pf_m7_fast_stmt(PVal pv_st, PVal pv_s);
static PVal pf_m7_can_emit_fast(PVal pv_prog);
static PVal pf_m9_runtime_c_header(void);
static PVal pf_m8_c_str_escape(PVal pv_text);
static PVal pf_m8_c_var(PVal pv_name);
static PVal pf_m8_c_fn(PVal pv_name);
static PVal pf_m8_next_tmp(PVal pv_state);
static PVal pf_m8_dirname_simple(PVal pv_path);
static PVal pf_m8_normalize_path(PVal pv_path);
static PVal pf_m8_resolve_module(PVal pv_base_file, PVal pv_imp_path);
static PVal pf_m8_collect_modules(PVal pv_file_path, PVal pv_visited, PVal pv_mod_exports, PVal pv_mod_counter, PVal pv_fn_nodes, PVal pv_main_stmts, PVal pv_is_entry);
static PVal pf_m8_emit_full_expr(PVal pv_state, PVal pv_e);
static PVal pf_m8_emit_unwind(PVal pv_state, PVal pv_indent, PVal pv_is_return);
static PVal pf_m8_emit_full_stmt(PVal pv_state, PVal pv_s, PVal pv_indent, PVal pv_top_level);
static PVal pf_m8_emit_full_bundle(PVal pv_entry_path);
static PVal pf_m10_make_runtime(PVal pv_prog);
static PVal pf_m10_vm_env_get(PVal pv_rt, PVal pv_name);
static PVal pf_m10_vm_env_set(PVal pv_rt, PVal pv_name, PVal pv_value);
static PVal pf_m10_run_block(PVal pv_rt, PVal pv_stmts);
static PVal pf_m10_run_stmt(PVal pv_rt, PVal pv_s);
static PVal pf_m10_eval_expr(PVal pv_rt, PVal pv_e);
static PVal pf_m10_execute(PVal pv_prog);
static PVal pf_m10_vm_new_session(void);
static PVal pf_m10_vm_eval_program(PVal pv_rt, PVal pv_prog);
static PVal pf_m12_web_runtime_js(void);
static PVal pf_m11_js_hex4(PVal pv_n);
static PVal pf_m11_js_u_escape(PVal pv_cp);
static PVal pf_m11_js_str_escape(PVal pv_text);
static PVal pf_m11_js_var(PVal pv_name);
static PVal pf_m11_js_fn(PVal pv_name);
static PVal pf_m11_js_num_lit(PVal pv_v);
static PVal pf_m11_js_dirname(PVal pv_path);
static PVal pf_m11_js_normalize(PVal pv_path);
static PVal pf_m11_js_resolve_module(PVal pv_base_file, PVal pv_imp_path);
static PVal pf_m11_js_collect(PVal pv_file_path, PVal pv_visited, PVal pv_mod_exports, PVal pv_mod_counter, PVal pv_fn_nodes, PVal pv_main_stmts, PVal pv_is_entry);
static PVal pf_m11_js_emit_expr(PVal pv_state, PVal pv_e);
static PVal pf_m11_js_emit_stmt(PVal pv_state, PVal pv_s, PVal pv_indent, PVal pv_top_level);
static PVal pf_m11_emit_js_program(PVal pv_entry_path);
static PVal pf_m11_emit_js_bundle(PVal pv_entry_path);
static PVal pf_m11_js_html_escape(PVal pv_text);
static PVal pf_m11_emit_web_bundle(PVal pv_entry_path, PVal pv_title, PVal pv_width, PVal pv_height);
static PVal pf_m13_fmt_repeat_spaces(PVal pv_count);
static PVal pf_m13_fmt_rtrim(PVal pv_line);
static PVal pf_m13_fmt_ltrim(PVal pv_line);
static PVal pf_m13_fmt_scan_line(PVal pv_line, PVal pv_in_block);
static PVal pf_m13_format_source(PVal pv_source);
static PVal pf_m14_mj_hex_val(PVal pv_ch);
static PVal pf_m14_mj_hex2(PVal pv_n);
static PVal pf_m14_mj_esc(PVal pv_text);
static PVal pf_m14_mj_dump(PVal pv_v);
static PVal pf_m14_mj_skip(PVal pv_p);
static PVal pf_m14_mj_str(PVal pv_p);
static PVal pf_m14_mj_val(PVal pv_p);
static PVal pf_m14_mj_parse(PVal pv_text);
static PVal pf_m14_mcp_ok(PVal pv_id, PVal pv_result);
static PVal pf_m14_mcp_err(PVal pv_id, PVal pv_code, PVal pv_message);
static PVal pf_m14_mcp_text_result(PVal pv_id, PVal pv_text, PVal pv_is_err);
static PVal pf_m14_mcp_tools_list(void);
static PVal pf_m14_mcp_handle_tool(PVal pv_id, PVal pv_name, PVal pv_tool_args, PVal pv_version);
static PVal pf_m14_run_mcp_server(PVal pv_version);
static PVal pf_m15_lsp_send(PVal pv_msg, PVal pv_framed);
static PVal pf_m15_lsp_reply(PVal pv_id, PVal pv_result, PVal pv_framed);
static PVal pf_m15_lsp_error(PVal pv_id, PVal pv_code, PVal pv_message, PVal pv_framed);
static PVal pf_m15_lsp_uri_to_path(PVal pv_uri);
static PVal pf_m15_lsp_publish_diagnostics(PVal pv_uri, PVal pv_source, PVal pv_framed);
static PVal pf_m15_lsp_word_at(PVal pv_source, PVal pv_line0, PVal pv_col0);
static PVal pf_m15_lsp_builtin_docs(void);
static PVal pf_m15_lsp_fmt_fn_sig(PVal pv_s);
static PVal pf_m15_lsp_definition(PVal pv_uri, PVal pv_source, PVal pv_line0, PVal pv_col0);
static PVal pf_m15_lsp_hover(PVal pv_source, PVal pv_line0, PVal pv_col0);
static PVal pf_m15_lsp_completions(PVal pv_source);
static PVal pf_m15_lsp_symbols(PVal pv_source);
static PVal pf_m15_lsp_read_message(void);
static PVal pf_m15_run_lsp_server(PVal pv_version);
static PVal pf_m17_u32(PVal pv_x);
static PVal pf_m17_rotr32(PVal pv_x, PVal pv_n);
static PVal pf_m17_sha256_bytes(PVal pv_input_bytes);
static PVal pf_m17_bytes_to_hex(PVal pv_bytes);
static PVal pf_m17_sha256_hex(PVal pv_text);
static PVal pf_m17_hmac_sha256_bytes(PVal pv_key_bytes, PVal pv_msg_bytes);
static PVal pf_m17_hmac_sha256_hex(PVal pv_key, PVal pv_message);
static PVal pf_m16_pkc_join(PVal pv_dir, PVal pv_name);
static PVal pf_m16_pkc_sort_strings(PVal pv_items);
static PVal pf_m16_pkc_init(PVal pv_argv);
static PVal pf_m16_pkc_hash(PVal pv_argv);
static PVal pf_m16_pkc_lock(PVal pv_argv);
static PVal pf_m16_pkc_verify(PVal pv_argv);
static PVal pf_m16_run_pkg_cli(PVal pv_argv);
static PVal pf_print_usage(void);
static PVal pf_repl_brace_delta(PVal pv_line);
static PVal pf_sort_strings(PVal pv_arr);

static PVal pf_m1_make_context(PVal pv_path, PVal pv_source) {
  return ({ PVal _d0 = pn_dict_new(); pn_dict_set(_d0, pn_str("path"), pv_path); pn_dict_set(_d0, pn_str("source"), pv_source); pn_dict_set(_d0, pn_str("lines"), pn_null()); pn_dict_set(_d0, pn_str("items"), pn_list_new()); pn_dict_set(_d0, pn_str("errors"), pn_int(0LL)); pn_dict_set(_d0, pn_str("warnings"), pn_int(0LL)); _d0; });
  return pn_null();
}

static PVal pf_m1_report_error(PVal pv_ctx, PVal pv_code, PVal pv_message, PVal pv_line, PVal pv_col, PVal pv_help) {
  (void)(pn_list_push(pn_get(pv_ctx, pn_str("items")), ({ PVal _d1 = pn_dict_new(); pn_dict_set(_d1, pn_str("severity"), pn_str("error")); pn_dict_set(_d1, pn_str("code"), pv_code); pn_dict_set(_d1, pn_str("message"), pv_message); pn_dict_set(_d1, pn_str("line"), pv_line); pn_dict_set(_d1, pn_str("col"), pv_col); pn_dict_set(_d1, pn_str("help"), pv_help); _d1; })));
  pn_set(pv_ctx, pn_str("errors"), ({ PVal _l2 = pn_get(pv_ctx, pn_str("errors")); PVal _r2 = pn_int(1LL); pn_add(_l2, _r2); }));
  return pn_null();
}

static PVal pf_m1_report_warning(PVal pv_ctx, PVal pv_code, PVal pv_message, PVal pv_line, PVal pv_col, PVal pv_help) {
  (void)(pn_list_push(pn_get(pv_ctx, pn_str("items")), ({ PVal _d3 = pn_dict_new(); pn_dict_set(_d3, pn_str("severity"), pn_str("warning")); pn_dict_set(_d3, pn_str("code"), pv_code); pn_dict_set(_d3, pn_str("message"), pv_message); pn_dict_set(_d3, pn_str("line"), pv_line); pn_dict_set(_d3, pn_str("col"), pv_col); pn_dict_set(_d3, pn_str("help"), pv_help); _d3; })));
  pn_set(pv_ctx, pn_str("warnings"), ({ PVal _l4 = pn_get(pv_ctx, pn_str("warnings")); PVal _r4 = pn_int(1LL); pn_add(_l4, _r4); }));
  return pn_null();
}

static PVal pf_m1_repeat_char(PVal pv_ch, PVal pv_count) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l5 = pv_i; PVal _r5 = pv_count; pn_bool(pn_cmp(_l5, _r5) < 0); }))) {
    pv_out = ({ PVal _l6 = pv_out; PVal _r6 = pv_ch; pn_add(_l6, _r6); });
    pv_i = ({ PVal _l7 = pv_i; PVal _r7 = pn_int(1LL); pn_add(_l7, _r7); });
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m1_json_escape(PVal pv_text) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  PVal pv_n = pn_len(pv_text);
  PVal pv_hex = pn_str("0123456789abcdef");
  while (pn_truthy(({ PVal _l8 = pv_i; PVal _r8 = pv_n; pn_bool(pn_cmp(_l8, _r8) < 0); }))) {
    PVal pv_ch = pn_get(pv_text, pv_i);
    PVal pv_code = pn_ord(pv_ch);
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
              if (pn_truthy(({ PVal _l19 = pv_code; PVal _r19 = pn_int(8LL); pn_bool(pn_eq(_l19, _r19)); }))) {
                pv_out = ({ PVal _l20 = pv_out; PVal _r20 = pn_str("\\b"); pn_add(_l20, _r20); });
              } else {
                if (pn_truthy(({ PVal _l21 = pv_code; PVal _r21 = pn_int(12LL); pn_bool(pn_eq(_l21, _r21)); }))) {
                  pv_out = ({ PVal _l22 = pv_out; PVal _r22 = pn_str("\\f"); pn_add(_l22, _r22); });
                } else {
                  if (pn_truthy(({ PVal _a23 = ({ PVal _l24 = pv_code; PVal _r24 = pn_int(0LL); pn_bool(pn_cmp(_l24, _r24) >= 0); }); pn_truthy(_a23) ? (({ PVal _l25 = pv_code; PVal _r25 = pn_int(32LL); pn_bool(pn_cmp(_l25, _r25) < 0); })) : _a23; }))) {
                    pv_out = ({ PVal _l26 = ({ PVal _l27 = ({ PVal _l28 = pv_out; PVal _r28 = pn_str("\\u00"); pn_add(_l28, _r28); }); PVal _r27 = pn_get(pv_hex, ({ PVal _l29 = ({ PVal _l30 = pv_code; PVal _r30 = pn_int(16LL); pn_fdiv(_l30, _r30); }); PVal _r29 = pn_int(16LL); pn_mod(_l29, _r29); })); pn_add(_l27, _r27); }); PVal _r26 = pn_get(pv_hex, ({ PVal _l31 = pv_code; PVal _r31 = pn_int(16LL); pn_mod(_l31, _r31); })); pn_add(_l26, _r26); });
                  } else {
                    pv_out = ({ PVal _l32 = pv_out; PVal _r32 = pv_ch; pn_add(_l32, _r32); });
                  }
                }
              }
            }
          }
        }
      }
    }
    pv_i = ({ PVal _l33 = pv_i; PVal _r33 = pn_int(1LL); pn_add(_l33, _r33); });
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m1_edit_distance(PVal pv_a, PVal pv_b) {
  PVal pv_la = pn_len(pv_a);
  PVal pv_lb = pn_len(pv_b);
  if (pn_truthy(({ PVal _l34 = pn_abs(({ PVal _l35 = pv_la; PVal _r35 = pv_lb; pn_sub(_l35, _r35); })); PVal _r34 = pn_int(2LL); pn_bool(pn_cmp(_l34, _r34) > 0); }))) {
    return pn_int(99LL);
  }
  PVal pv_prev = pn_list_new();
  PVal pv_j = pn_int(0LL);
  while (pn_truthy(({ PVal _l36 = pv_j; PVal _r36 = pv_lb; pn_bool(pn_cmp(_l36, _r36) <= 0); }))) {
    (void)(pn_list_push(pv_prev, pv_j));
    pv_j = ({ PVal _l37 = pv_j; PVal _r37 = pn_int(1LL); pn_add(_l37, _r37); });
  }
  PVal pv_i = pn_int(1LL);
  while (pn_truthy(({ PVal _l38 = pv_i; PVal _r38 = pv_la; pn_bool(pn_cmp(_l38, _r38) <= 0); }))) {
    PVal pv_cur = ({ PVal _l39 = pn_list_new(); pn_list_push(_l39, pv_i); _l39; });
    PVal pv_k = pn_int(1LL);
    while (pn_truthy(({ PVal _l40 = pv_k; PVal _r40 = pv_lb; pn_bool(pn_cmp(_l40, _r40) <= 0); }))) {
      PVal pv_cost = pn_int(1LL);
      if (pn_truthy(({ PVal _l41 = pn_get(pv_a, ({ PVal _l42 = pv_i; PVal _r42 = pn_int(1LL); pn_sub(_l42, _r42); })); PVal _r41 = pn_get(pv_b, ({ PVal _l43 = pv_k; PVal _r43 = pn_int(1LL); pn_sub(_l43, _r43); })); pn_bool(pn_eq(_l41, _r41)); }))) {
        pv_cost = pn_int(0LL);
      }
      (void)(pn_list_push(pv_cur, pn_min((PVal[]){({ PVal _l44 = pn_list_new(); pn_list_push(_l44, ({ PVal _l45 = pn_get(pv_prev, pv_k); PVal _r45 = pn_int(1LL); pn_add(_l45, _r45); })); pn_list_push(_l44, ({ PVal _l46 = pn_get(pv_cur, ({ PVal _l47 = pv_k; PVal _r47 = pn_int(1LL); pn_sub(_l47, _r47); })); PVal _r46 = pn_int(1LL); pn_add(_l46, _r46); })); pn_list_push(_l44, ({ PVal _l48 = pn_get(pv_prev, ({ PVal _l49 = pv_k; PVal _r49 = pn_int(1LL); pn_sub(_l49, _r49); })); PVal _r48 = pv_cost; pn_add(_l48, _r48); })); _l44; })}, 1)));
      pv_k = ({ PVal _l50 = pv_k; PVal _r50 = pn_int(1LL); pn_add(_l50, _r50); });
    }
    pv_prev = pv_cur;
    pv_i = ({ PVal _l51 = pv_i; PVal _r51 = pn_int(1LL); pn_add(_l51, _r51); });
  }
  return pn_get(pv_prev, pv_lb);
  return pn_null();
}

static PVal pf_m1_suggest_identifier(PVal pv_name, PVal pv_candidates) {
  PVal pv_best = pn_str("");
  PVal pv_best_dist = pn_int(3LL);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l52 = pv_i; PVal _r52 = pn_len(pv_candidates); pn_bool(pn_cmp(_l52, _r52) < 0); }))) {
    PVal pv_candidate = pn_get(pv_candidates, pv_i);
    if (pn_truthy(({ PVal _l53 = pv_candidate; PVal _r53 = pv_name; pn_bool(!pn_eq(_l53, _r53)); }))) {
      PVal pv_dist = pf_m1_edit_distance(pv_name, pv_candidate);
      if (pn_truthy(({ PVal _l54 = pv_dist; PVal _r54 = pv_best_dist; pn_bool(pn_cmp(_l54, _r54) < 0); }))) {
        pv_best_dist = pv_dist;
        pv_best = pv_candidate;
      }
    }
    pv_i = ({ PVal _l55 = pv_i; PVal _r55 = pn_int(1LL); pn_add(_l55, _r55); });
  }
  return pv_best;
  return pn_null();
}

static PVal pf_m1_format_human(PVal pv_ctx) {
  PVal pv_items = pn_get(pv_ctx, pn_str("items"));
  if (pn_truthy(({ PVal _l56 = pn_len(pv_items); PVal _r56 = pn_int(0LL); pn_bool(pn_eq(_l56, _r56)); }))) {
    return pn_str("");
  }
  if (pn_truthy(({ PVal _l57 = pn_get(pv_ctx, pn_str("lines")); PVal _r57 = pn_null(); pn_bool(pn_eq(_l57, _r57)); }))) {
    pn_set(pv_ctx, pn_str("lines"), pn_split(pn_get(pv_ctx, pn_str("source")), pn_str("\n")));
  }
  PVal pv_lines = pn_get(pv_ctx, pn_str("lines"));
  PVal pv_path = pn_get(pv_ctx, pn_str("path"));
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l58 = pv_i; PVal _r58 = pn_len(pv_items); pn_bool(pn_cmp(_l58, _r58) < 0); }))) {
    PVal pv_d = pn_get(pv_items, pv_i);
    PVal pv_line = pn_get(pv_d, pn_str("line"));
    PVal pv_col = pn_get(pv_d, pn_str("col"));
    pv_out = ({ PVal _l59 = ({ PVal _l60 = ({ PVal _l61 = ({ PVal _l62 = ({ PVal _l63 = ({ PVal _l64 = pv_out; PVal _r64 = pn_get(pv_d, pn_str("severity")); pn_add(_l64, _r64); }); PVal _r63 = pn_str("["); pn_add(_l63, _r63); }); PVal _r62 = pn_get(pv_d, pn_str("code")); pn_add(_l62, _r62); }); PVal _r61 = pn_str("]: "); pn_add(_l61, _r61); }); PVal _r60 = pn_get(pv_d, pn_str("message")); pn_add(_l60, _r60); }); PVal _r59 = pn_str("\n"); pn_add(_l59, _r59); });
    pv_out = ({ PVal _l65 = ({ PVal _l66 = ({ PVal _l67 = ({ PVal _l68 = ({ PVal _l69 = ({ PVal _l70 = ({ PVal _l71 = pv_out; PVal _r71 = pn_str("  --> "); pn_add(_l71, _r71); }); PVal _r70 = pv_path; pn_add(_l70, _r70); }); PVal _r69 = pn_str(":"); pn_add(_l69, _r69); }); PVal _r68 = pn_to_str(pv_line); pn_add(_l68, _r68); }); PVal _r67 = pn_str(":"); pn_add(_l67, _r67); }); PVal _r66 = pn_to_str(pv_col); pn_add(_l66, _r66); }); PVal _r65 = pn_str("\n"); pn_add(_l65, _r65); });
    if (pn_truthy(({ PVal _a72 = ({ PVal _l73 = pv_line; PVal _r73 = pn_int(1LL); pn_bool(pn_cmp(_l73, _r73) >= 0); }); pn_truthy(_a72) ? (({ PVal _l74 = pv_line; PVal _r74 = pn_len(pv_lines); pn_bool(pn_cmp(_l74, _r74) <= 0); })) : _a72; }))) {
      PVal pv_label = pn_to_str(pv_line);
      PVal pv_pad = pf_m1_repeat_char(pn_str(" "), pn_len(pv_label));
      PVal pv_caret = pf_m1_repeat_char(pn_str(" "), pn_max((PVal[]){({ PVal _l75 = pn_list_new(); pn_list_push(_l75, ({ PVal _l76 = pv_col; PVal _r76 = pn_int(1LL); pn_sub(_l76, _r76); })); pn_list_push(_l75, pn_int(0LL)); _l75; })}, 1));
      pv_out = ({ PVal _l77 = ({ PVal _l78 = pv_out; PVal _r78 = pv_pad; pn_add(_l78, _r78); }); PVal _r77 = pn_str(" |\n"); pn_add(_l77, _r77); });
      pv_out = ({ PVal _l79 = ({ PVal _l80 = ({ PVal _l81 = ({ PVal _l82 = pv_out; PVal _r82 = pv_label; pn_add(_l82, _r82); }); PVal _r81 = pn_str(" | "); pn_add(_l81, _r81); }); PVal _r80 = pn_get(pv_lines, ({ PVal _l83 = pv_line; PVal _r83 = pn_int(1LL); pn_sub(_l83, _r83); })); pn_add(_l80, _r80); }); PVal _r79 = pn_str("\n"); pn_add(_l79, _r79); });
      pv_out = ({ PVal _l84 = ({ PVal _l85 = ({ PVal _l86 = ({ PVal _l87 = pv_out; PVal _r87 = pv_pad; pn_add(_l87, _r87); }); PVal _r86 = pn_str(" | "); pn_add(_l86, _r86); }); PVal _r85 = pv_caret; pn_add(_l85, _r85); }); PVal _r84 = pn_str("^\n"); pn_add(_l84, _r84); });
    }
    if (pn_truthy(({ PVal _l88 = pn_len(pn_get(pv_d, pn_str("help"))); PVal _r88 = pn_int(0LL); pn_bool(pn_cmp(_l88, _r88) > 0); }))) {
      PVal pv_pad2 = pf_m1_repeat_char(pn_str(" "), pn_len(pn_to_str(pv_line)));
      pv_out = ({ PVal _l89 = ({ PVal _l90 = ({ PVal _l91 = ({ PVal _l92 = pv_out; PVal _r92 = pv_pad2; pn_add(_l92, _r92); }); PVal _r91 = pn_str(" = help: "); pn_add(_l91, _r91); }); PVal _r90 = pn_get(pv_d, pn_str("help")); pn_add(_l90, _r90); }); PVal _r89 = pn_str("\n"); pn_add(_l89, _r89); });
    }
    pv_out = ({ PVal _l93 = pv_out; PVal _r93 = pn_str("\n"); pn_add(_l93, _r93); });
    pv_i = ({ PVal _l94 = pv_i; PVal _r94 = pn_int(1LL); pn_add(_l94, _r94); });
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m1_format_json(PVal pv_ctx, PVal pv_elapsed_ms) {
  PVal pv_items = pn_get(pv_ctx, pn_str("items"));
  PVal pv_entries = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l95 = pv_i; PVal _r95 = pn_len(pv_items); pn_bool(pn_cmp(_l95, _r95) < 0); }))) {
    PVal pv_d = pn_get(pv_items, pv_i);
    (void)(pn_list_push(pv_entries, ({ PVal _l96 = ({ PVal _l97 = ({ PVal _l98 = ({ PVal _l99 = ({ PVal _l100 = ({ PVal _l101 = ({ PVal _l102 = ({ PVal _l103 = ({ PVal _l104 = ({ PVal _l105 = ({ PVal _l106 = ({ PVal _l107 = pn_str("{\"severity\":\""); PVal _r107 = pf_m1_json_escape(pn_get(pv_d, pn_str("severity"))); pn_add(_l107, _r107); }); PVal _r106 = pn_str("\",\"code\":\""); pn_add(_l106, _r106); }); PVal _r105 = pf_m1_json_escape(pn_get(pv_d, pn_str("code"))); pn_add(_l105, _r105); }); PVal _r104 = pn_str("\",\"message\":\""); pn_add(_l104, _r104); }); PVal _r103 = pf_m1_json_escape(pn_get(pv_d, pn_str("message"))); pn_add(_l103, _r103); }); PVal _r102 = pn_str("\",\"line\":"); pn_add(_l102, _r102); }); PVal _r101 = pn_to_str(pn_get(pv_d, pn_str("line"))); pn_add(_l101, _r101); }); PVal _r100 = pn_str(",\"col\":"); pn_add(_l100, _r100); }); PVal _r99 = pn_to_str(pn_get(pv_d, pn_str("col"))); pn_add(_l99, _r99); }); PVal _r98 = pn_str(",\"help\":\""); pn_add(_l98, _r98); }); PVal _r97 = pf_m1_json_escape(pn_get(pv_d, pn_str("help"))); pn_add(_l97, _r97); }); PVal _r96 = pn_str("\"}"); pn_add(_l96, _r96); })));
    pv_i = ({ PVal _l108 = pv_i; PVal _r108 = pn_int(1LL); pn_add(_l108, _r108); });
  }
  PVal pv_ok = pn_str("true");
  if (pn_truthy(({ PVal _l109 = pn_get(pv_ctx, pn_str("errors")); PVal _r109 = pn_int(0LL); pn_bool(pn_cmp(_l109, _r109) > 0); }))) {
    pv_ok = pn_str("false");
  }
  return ({ PVal _l110 = ({ PVal _l111 = ({ PVal _l112 = ({ PVal _l113 = ({ PVal _l114 = ({ PVal _l115 = ({ PVal _l116 = ({ PVal _l117 = ({ PVal _l118 = ({ PVal _l119 = ({ PVal _l120 = ({ PVal _l121 = pn_str("{\"ok\":"); PVal _r121 = pv_ok; pn_add(_l121, _r121); }); PVal _r120 = pn_str(",\"file\":\""); pn_add(_l120, _r120); }); PVal _r119 = pf_m1_json_escape(pn_get(pv_ctx, pn_str("path"))); pn_add(_l119, _r119); }); PVal _r118 = pn_str("\",\"errors\":"); pn_add(_l118, _r118); }); PVal _r117 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l117, _r117); }); PVal _r116 = pn_str(",\"warnings\":"); pn_add(_l116, _r116); }); PVal _r115 = pn_to_str(pn_get(pv_ctx, pn_str("warnings"))); pn_add(_l115, _r115); }); PVal _r114 = pn_str(",\"elapsed_ms\":"); pn_add(_l114, _r114); }); PVal _r113 = pn_to_str(pv_elapsed_ms); pn_add(_l113, _r113); }); PVal _r112 = pn_str(",\"diagnostics\":["); pn_add(_l112, _r112); }); PVal _r111 = pn_join(pv_entries, pn_str(",")); pn_add(_l111, _r111); }); PVal _r110 = pn_str("]}"); pn_add(_l110, _r110); });
  return pn_null();
}

static PVal pf_m3_make_token(PVal pv_kind, PVal pv_value, PVal pv_line, PVal pv_col) {
  return ({ PVal _d122 = pn_dict_new(); pn_dict_set(_d122, pn_str("kind"), pv_kind); pn_dict_set(_d122, pn_str("value"), pv_value); pn_dict_set(_d122, pn_str("line"), pv_line); pn_dict_set(_d122, pn_str("col"), pv_col); _d122; });
  return pn_null();
}

static PVal pf_m3_is_keyword(PVal pv_word) {
  PVal pv_n = pn_len(pv_word);
  if (pn_truthy(({ PVal _o123 = ({ PVal _l124 = pv_n; PVal _r124 = pn_int(2LL); pn_bool(pn_cmp(_l124, _r124) < 0); }); pn_truthy(_o123) ? _o123 : (({ PVal _l125 = pv_n; PVal _r125 = pn_int(9LL); pn_bool(pn_cmp(_l125, _r125) > 0); })); }))) {
    return pn_bool(0);
  }
  if (pn_truthy(({ PVal _l126 = pv_n; PVal _r126 = pn_int(2LL); pn_bool(pn_eq(_l126, _r126)); }))) {
    return ({ PVal _o127 = ({ PVal _o128 = ({ PVal _o129 = ({ PVal _o130 = ({ PVal _l131 = pv_word; PVal _r131 = pn_str("fn"); pn_bool(pn_eq(_l131, _r131)); }); pn_truthy(_o130) ? _o130 : (({ PVal _l132 = pv_word; PVal _r132 = pn_str("if"); pn_bool(pn_eq(_l132, _r132)); })); }); pn_truthy(_o129) ? _o129 : (({ PVal _l133 = pv_word; PVal _r133 = pn_str("in"); pn_bool(pn_eq(_l133, _r133)); })); }); pn_truthy(_o128) ? _o128 : (({ PVal _l134 = pv_word; PVal _r134 = pn_str("or"); pn_bool(pn_eq(_l134, _r134)); })); }); pn_truthy(_o127) ? _o127 : (({ PVal _l135 = pv_word; PVal _r135 = pn_str("as"); pn_bool(pn_eq(_l135, _r135)); })); });
  }
  if (pn_truthy(({ PVal _l136 = pv_n; PVal _r136 = pn_int(3LL); pn_bool(pn_eq(_l136, _r136)); }))) {
    return ({ PVal _o137 = ({ PVal _o138 = ({ PVal _o139 = ({ PVal _o140 = ({ PVal _o141 = ({ PVal _o142 = ({ PVal _l143 = pv_word; PVal _r143 = pn_str("let"); pn_bool(pn_eq(_l143, _r143)); }); pn_truthy(_o142) ? _o142 : (({ PVal _l144 = pv_word; PVal _r144 = pn_str("var"); pn_bool(pn_eq(_l144, _r144)); })); }); pn_truthy(_o141) ? _o141 : (({ PVal _l145 = pv_word; PVal _r145 = pn_str("for"); pn_bool(pn_eq(_l145, _r145)); })); }); pn_truthy(_o140) ? _o140 : (({ PVal _l146 = pv_word; PVal _r146 = pn_str("and"); pn_bool(pn_eq(_l146, _r146)); })); }); pn_truthy(_o139) ? _o139 : (({ PVal _l147 = pv_word; PVal _r147 = pn_str("not"); pn_bool(pn_eq(_l147, _r147)); })); }); pn_truthy(_o138) ? _o138 : (({ PVal _l148 = pv_word; PVal _r148 = pn_str("div"); pn_bool(pn_eq(_l148, _r148)); })); }); pn_truthy(_o137) ? _o137 : (({ PVal _l149 = pv_word; PVal _r149 = pn_str("try"); pn_bool(pn_eq(_l149, _r149)); })); });
  }
  if (pn_truthy(({ PVal _l150 = pv_n; PVal _r150 = pn_int(4LL); pn_bool(pn_eq(_l150, _r150)); }))) {
    return ({ PVal _o151 = ({ PVal _o152 = ({ PVal _o153 = ({ PVal _o154 = ({ PVal _o155 = ({ PVal _l156 = pv_word; PVal _r156 = pn_str("else"); pn_bool(pn_eq(_l156, _r156)); }); pn_truthy(_o155) ? _o155 : (({ PVal _l157 = pv_word; PVal _r157 = pn_str("true"); pn_bool(pn_eq(_l157, _r157)); })); }); pn_truthy(_o154) ? _o154 : (({ PVal _l158 = pv_word; PVal _r158 = pn_str("null"); pn_bool(pn_eq(_l158, _r158)); })); }); pn_truthy(_o153) ? _o153 : (({ PVal _l159 = pv_word; PVal _r159 = pn_str("enum"); pn_bool(pn_eq(_l159, _r159)); })); }); pn_truthy(_o152) ? _o152 : (({ PVal _l160 = pv_word; PVal _r160 = pn_str("impl"); pn_bool(pn_eq(_l160, _r160)); })); }); pn_truthy(_o151) ? _o151 : (({ PVal _l161 = pv_word; PVal _r161 = pn_str("from"); pn_bool(pn_eq(_l161, _r161)); })); });
  }
  if (pn_truthy(({ PVal _l162 = pv_n; PVal _r162 = pn_int(5LL); pn_bool(pn_eq(_l162, _r162)); }))) {
    return ({ PVal _o163 = ({ PVal _o164 = ({ PVal _o165 = ({ PVal _o166 = ({ PVal _o167 = ({ PVal _o168 = ({ PVal _l169 = pv_word; PVal _r169 = pn_str("const"); pn_bool(pn_eq(_l169, _r169)); }); pn_truthy(_o168) ? _o168 : (({ PVal _l170 = pv_word; PVal _r170 = pn_str("while"); pn_bool(pn_eq(_l170, _r170)); })); }); pn_truthy(_o167) ? _o167 : (({ PVal _l171 = pv_word; PVal _r171 = pn_str("break"); pn_bool(pn_eq(_l171, _r171)); })); }); pn_truthy(_o166) ? _o166 : (({ PVal _l172 = pv_word; PVal _r172 = pn_str("false"); pn_bool(pn_eq(_l172, _r172)); })); }); pn_truthy(_o165) ? _o165 : (({ PVal _l173 = pv_word; PVal _r173 = pn_str("match"); pn_bool(pn_eq(_l173, _r173)); })); }); pn_truthy(_o164) ? _o164 : (({ PVal _l174 = pv_word; PVal _r174 = pn_str("catch"); pn_bool(pn_eq(_l174, _r174)); })); }); pn_truthy(_o163) ? _o163 : (({ PVal _l175 = pv_word; PVal _r175 = pn_str("throw"); pn_bool(pn_eq(_l175, _r175)); })); });
  }
  if (pn_truthy(({ PVal _l176 = pv_n; PVal _r176 = pn_int(6LL); pn_bool(pn_eq(_l176, _r176)); }))) {
    return ({ PVal _o177 = ({ PVal _o178 = ({ PVal _o179 = ({ PVal _o180 = ({ PVal _l181 = pv_word; PVal _r181 = pn_str("return"); pn_bool(pn_eq(_l181, _r181)); }); pn_truthy(_o180) ? _o180 : (({ PVal _l182 = pv_word; PVal _r182 = pn_str("struct"); pn_bool(pn_eq(_l182, _r182)); })); }); pn_truthy(_o179) ? _o179 : (({ PVal _l183 = pv_word; PVal _r183 = pn_str("import"); pn_bool(pn_eq(_l183, _r183)); })); }); pn_truthy(_o178) ? _o178 : (({ PVal _l184 = pv_word; PVal _r184 = pn_str("export"); pn_bool(pn_eq(_l184, _r184)); })); }); pn_truthy(_o177) ? _o177 : (({ PVal _l185 = pv_word; PVal _r185 = pn_str("assert"); pn_bool(pn_eq(_l185, _r185)); })); });
  }
  if (pn_truthy(({ PVal _l186 = pv_n; PVal _r186 = pn_int(7LL); pn_bool(pn_eq(_l186, _r186)); }))) {
    return ({ PVal _l187 = pv_word; PVal _r187 = pn_str("finally"); pn_bool(pn_eq(_l187, _r187)); });
  }
  if (pn_truthy(({ PVal _l188 = pv_n; PVal _r188 = pn_int(8LL); pn_bool(pn_eq(_l188, _r188)); }))) {
    return ({ PVal _l189 = pv_word; PVal _r189 = pn_str("continue"); pn_bool(pn_eq(_l189, _r189)); });
  }
  return ({ PVal _l190 = pv_word; PVal _r190 = pn_str("interface"); pn_bool(pn_eq(_l190, _r190)); });
  return pn_null();
}

static PVal pf_m2_lex_hex_val(PVal pv_b) {
  if (pn_truthy(({ PVal _a191 = ({ PVal _l192 = pv_b; PVal _r192 = pn_int(48LL); pn_bool(pn_cmp(_l192, _r192) >= 0); }); pn_truthy(_a191) ? (({ PVal _l193 = pv_b; PVal _r193 = pn_int(57LL); pn_bool(pn_cmp(_l193, _r193) <= 0); })) : _a191; }))) {
    return ({ PVal _l194 = pv_b; PVal _r194 = pn_int(48LL); pn_sub(_l194, _r194); });
  }
  if (pn_truthy(({ PVal _a195 = ({ PVal _l196 = pv_b; PVal _r196 = pn_int(65LL); pn_bool(pn_cmp(_l196, _r196) >= 0); }); pn_truthy(_a195) ? (({ PVal _l197 = pv_b; PVal _r197 = pn_int(70LL); pn_bool(pn_cmp(_l197, _r197) <= 0); })) : _a195; }))) {
    return ({ PVal _l198 = pv_b; PVal _r198 = pn_int(55LL); pn_sub(_l198, _r198); });
  }
  if (pn_truthy(({ PVal _a199 = ({ PVal _l200 = pv_b; PVal _r200 = pn_int(97LL); pn_bool(pn_cmp(_l200, _r200) >= 0); }); pn_truthy(_a199) ? (({ PVal _l201 = pv_b; PVal _r201 = pn_int(102LL); pn_bool(pn_cmp(_l201, _r201) <= 0); })) : _a199; }))) {
    return ({ PVal _l202 = pv_b; PVal _r202 = pn_int(87LL); pn_sub(_l202, _r202); });
  }
  return pn_neg(pn_int(1LL));
  return pn_null();
}

static PVal pf_m2_lex_push_utf8(PVal pv_buf, PVal pv_cp) {
  if (pn_truthy(({ PVal _o203 = ({ PVal _l204 = pv_cp; PVal _r204 = pn_int(0LL); pn_bool(pn_cmp(_l204, _r204) < 0); }); pn_truthy(_o203) ? _o203 : (({ PVal _l205 = pv_cp; PVal _r205 = pn_int(1114111LL); pn_bool(pn_cmp(_l205, _r205) > 0); })); }))) {
    (void)(pn_list_push(pv_buf, pn_int(63LL)));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l206 = pv_cp; PVal _r206 = pn_int(128LL); pn_bool(pn_cmp(_l206, _r206) < 0); }))) {
    (void)(pn_list_push(pv_buf, pv_cp));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l207 = pv_cp; PVal _r207 = pn_int(2048LL); pn_bool(pn_cmp(_l207, _r207) < 0); }))) {
    (void)(pn_list_push(pv_buf, pn_bit_or(pn_int(192LL), pn_bit_shr(pv_cp, pn_int(6LL)))));
    (void)(pn_list_push(pv_buf, pn_bit_or(pn_int(128LL), pn_bit_and(pv_cp, pn_int(63LL)))));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l208 = pv_cp; PVal _r208 = pn_int(65536LL); pn_bool(pn_cmp(_l208, _r208) < 0); }))) {
    (void)(pn_list_push(pv_buf, pn_bit_or(pn_int(224LL), pn_bit_shr(pv_cp, pn_int(12LL)))));
    (void)(pn_list_push(pv_buf, pn_bit_or(pn_int(128LL), pn_bit_and(pn_bit_shr(pv_cp, pn_int(6LL)), pn_int(63LL)))));
    (void)(pn_list_push(pv_buf, pn_bit_or(pn_int(128LL), pn_bit_and(pv_cp, pn_int(63LL)))));
    return pn_null();
  }
  (void)(pn_list_push(pv_buf, pn_bit_or(pn_int(240LL), pn_bit_shr(pv_cp, pn_int(18LL)))));
  (void)(pn_list_push(pv_buf, pn_bit_or(pn_int(128LL), pn_bit_and(pn_bit_shr(pv_cp, pn_int(12LL)), pn_int(63LL)))));
  (void)(pn_list_push(pv_buf, pn_bit_or(pn_int(128LL), pn_bit_and(pn_bit_shr(pv_cp, pn_int(6LL)), pn_int(63LL)))));
  (void)(pn_list_push(pv_buf, pn_bit_or(pn_int(128LL), pn_bit_and(pv_cp, pn_int(63LL)))));
  return pn_null();
}

static PVal pf_m2_slice_ascii(PVal pv_raw, PVal pv_start, PVal pv_end) {
  return pn_utf8_string(pn_slice(pv_raw, pv_start, pv_end, pn_null()));
  return pn_null();
}

static PVal pf_m2_tokenize(PVal pv_ctx) {
  PVal pv_raw = pn_utf8_bytes(pn_get(pv_ctx, pn_str("source")));
  PVal pv_n = pn_len(pv_raw);
  PVal pv_tokens = pn_list_new();
  PVal pv_i = pn_int(0LL);
  PVal pv_line = pn_int(1LL);
  PVal pv_col = pn_int(1LL);
  while (pn_truthy(({ PVal _l209 = pv_i; PVal _r209 = pv_n; pn_bool(pn_cmp(_l209, _r209) < 0); }))) {
    PVal pv_c = pn_get(pv_raw, pv_i);
    if (pn_truthy(({ PVal _o210 = ({ PVal _o211 = ({ PVal _l212 = pv_c; PVal _r212 = pn_int(32LL); pn_bool(pn_eq(_l212, _r212)); }); pn_truthy(_o211) ? _o211 : (({ PVal _l213 = pv_c; PVal _r213 = pn_int(9LL); pn_bool(pn_eq(_l213, _r213)); })); }); pn_truthy(_o210) ? _o210 : (({ PVal _l214 = pv_c; PVal _r214 = pn_int(13LL); pn_bool(pn_eq(_l214, _r214)); })); }))) {
      pv_i = ({ PVal _l215 = pv_i; PVal _r215 = pn_int(1LL); pn_add(_l215, _r215); });
      pv_col = ({ PVal _l216 = pv_col; PVal _r216 = pn_int(1LL); pn_add(_l216, _r216); });
      continue;
    }
    if (pn_truthy(({ PVal _l217 = pv_c; PVal _r217 = pn_int(10LL); pn_bool(pn_eq(_l217, _r217)); }))) {
      (void)(pn_list_push(pv_tokens, pf_m3_make_token(pn_str("NEWLINE"), pn_str("\\n"), pv_line, pv_col)));
      pv_i = ({ PVal _l218 = pv_i; PVal _r218 = pn_int(1LL); pn_add(_l218, _r218); });
      pv_line = ({ PVal _l219 = pv_line; PVal _r219 = pn_int(1LL); pn_add(_l219, _r219); });
      pv_col = pn_int(1LL);
      continue;
    }
    if (pn_truthy(({ PVal _o220 = ({ PVal _a221 = ({ PVal _a222 = ({ PVal _l223 = pv_c; PVal _r223 = pn_int(47LL); pn_bool(pn_eq(_l223, _r223)); }); pn_truthy(_a222) ? (({ PVal _l224 = ({ PVal _l225 = pv_i; PVal _r225 = pn_int(1LL); pn_add(_l225, _r225); }); PVal _r224 = pv_n; pn_bool(pn_cmp(_l224, _r224) < 0); })) : _a222; }); pn_truthy(_a221) ? (({ PVal _l226 = pn_get(pv_raw, ({ PVal _l227 = pv_i; PVal _r227 = pn_int(1LL); pn_add(_l227, _r227); })); PVal _r226 = pn_int(47LL); pn_bool(pn_eq(_l226, _r226)); })) : _a221; }); pn_truthy(_o220) ? _o220 : (({ PVal _l228 = pv_c; PVal _r228 = pn_int(35LL); pn_bool(pn_eq(_l228, _r228)); })); }))) {
      while (pn_truthy(({ PVal _a229 = ({ PVal _l230 = pv_i; PVal _r230 = pv_n; pn_bool(pn_cmp(_l230, _r230) < 0); }); pn_truthy(_a229) ? (({ PVal _l231 = pn_get(pv_raw, pv_i); PVal _r231 = pn_int(10LL); pn_bool(!pn_eq(_l231, _r231)); })) : _a229; }))) {
        pv_i = ({ PVal _l232 = pv_i; PVal _r232 = pn_int(1LL); pn_add(_l232, _r232); });
      }
      continue;
    }
    if (pn_truthy(({ PVal _a233 = ({ PVal _a234 = ({ PVal _l235 = pv_c; PVal _r235 = pn_int(47LL); pn_bool(pn_eq(_l235, _r235)); }); pn_truthy(_a234) ? (({ PVal _l236 = ({ PVal _l237 = pv_i; PVal _r237 = pn_int(1LL); pn_add(_l237, _r237); }); PVal _r236 = pv_n; pn_bool(pn_cmp(_l236, _r236) < 0); })) : _a234; }); pn_truthy(_a233) ? (({ PVal _l238 = pn_get(pv_raw, ({ PVal _l239 = pv_i; PVal _r239 = pn_int(1LL); pn_add(_l239, _r239); })); PVal _r238 = pn_int(42LL); pn_bool(pn_eq(_l238, _r238)); })) : _a233; }))) {
      PVal pv_start_line = pv_line;
      PVal pv_start_col = pv_col;
      pv_i = ({ PVal _l240 = pv_i; PVal _r240 = pn_int(2LL); pn_add(_l240, _r240); });
      pv_col = ({ PVal _l241 = pv_col; PVal _r241 = pn_int(2LL); pn_add(_l241, _r241); });
      PVal pv_closed = pn_bool(0);
      while (pn_truthy(({ PVal _l242 = ({ PVal _l243 = pv_i; PVal _r243 = pn_int(1LL); pn_add(_l243, _r243); }); PVal _r242 = pv_n; pn_bool(pn_cmp(_l242, _r242) < 0); }))) {
        if (pn_truthy(({ PVal _a244 = ({ PVal _l245 = pn_get(pv_raw, pv_i); PVal _r245 = pn_int(42LL); pn_bool(pn_eq(_l245, _r245)); }); pn_truthy(_a244) ? (({ PVal _l246 = pn_get(pv_raw, ({ PVal _l247 = pv_i; PVal _r247 = pn_int(1LL); pn_add(_l247, _r247); })); PVal _r246 = pn_int(47LL); pn_bool(pn_eq(_l246, _r246)); })) : _a244; }))) {
          pv_i = ({ PVal _l248 = pv_i; PVal _r248 = pn_int(2LL); pn_add(_l248, _r248); });
          pv_col = ({ PVal _l249 = pv_col; PVal _r249 = pn_int(2LL); pn_add(_l249, _r249); });
          pv_closed = pn_bool(1);
          break;
        }
        if (pn_truthy(({ PVal _l250 = pn_get(pv_raw, pv_i); PVal _r250 = pn_int(10LL); pn_bool(pn_eq(_l250, _r250)); }))) {
          pv_line = ({ PVal _l251 = pv_line; PVal _r251 = pn_int(1LL); pn_add(_l251, _r251); });
          pv_col = pn_int(1LL);
        } else {
          pv_col = ({ PVal _l252 = pv_col; PVal _r252 = pn_int(1LL); pn_add(_l252, _r252); });
        }
        pv_i = ({ PVal _l253 = pv_i; PVal _r253 = pn_int(1LL); pn_add(_l253, _r253); });
      }
      if (pn_truthy(pn_bool(!pn_truthy(pv_closed)))) {
        (void)(pf_m1_report_error(pv_ctx, pn_str("E102"), pn_str("unterminated block comment"), pv_start_line, pv_start_col, pn_str("add closing '*/'")));
      }
      continue;
    }
    if (pn_truthy(({ PVal _l254 = pv_c; PVal _r254 = pn_int(34LL); pn_bool(pn_eq(_l254, _r254)); }))) {
      PVal pv_start_line = pv_line;
      PVal pv_start_col = pv_col;
      pv_i = ({ PVal _l255 = pv_i; PVal _r255 = pn_int(1LL); pn_add(_l255, _r255); });
      pv_col = ({ PVal _l256 = pv_col; PVal _r256 = pn_int(1LL); pn_add(_l256, _r256); });
      PVal pv_buf = pn_list_new();
      PVal pv_closed = pn_bool(0);
      while (pn_truthy(({ PVal _l257 = pv_i; PVal _r257 = pv_n; pn_bool(pn_cmp(_l257, _r257) < 0); }))) {
        PVal pv_sc = pn_get(pv_raw, pv_i);
        if (pn_truthy(({ PVal _a258 = ({ PVal _l259 = pv_sc; PVal _r259 = pn_int(92LL); pn_bool(pn_eq(_l259, _r259)); }); pn_truthy(_a258) ? (({ PVal _l260 = ({ PVal _l261 = pv_i; PVal _r261 = pn_int(1LL); pn_add(_l261, _r261); }); PVal _r260 = pv_n; pn_bool(pn_cmp(_l260, _r260) < 0); })) : _a258; }))) {
          PVal pv_nx = pn_get(pv_raw, ({ PVal _l262 = pv_i; PVal _r262 = pn_int(1LL); pn_add(_l262, _r262); }));
          if (pn_truthy(({ PVal _l263 = pv_nx; PVal _r263 = pn_int(110LL); pn_bool(pn_eq(_l263, _r263)); }))) {
            (void)(pn_list_push(pv_buf, pn_int(10LL)));
          } else {
            if (pn_truthy(({ PVal _l264 = pv_nx; PVal _r264 = pn_int(116LL); pn_bool(pn_eq(_l264, _r264)); }))) {
              (void)(pn_list_push(pv_buf, pn_int(9LL)));
            } else {
              if (pn_truthy(({ PVal _l265 = pv_nx; PVal _r265 = pn_int(114LL); pn_bool(pn_eq(_l265, _r265)); }))) {
                (void)(pn_list_push(pv_buf, pn_int(13LL)));
              } else {
                if (pn_truthy(({ PVal _l266 = pv_nx; PVal _r266 = pn_int(48LL); pn_bool(pn_eq(_l266, _r266)); }))) {
                  (void)(pn_list_push(pv_buf, pn_int(0LL)));
                } else {
                  if (pn_truthy(({ PVal _l267 = pv_nx; PVal _r267 = pn_int(92LL); pn_bool(pn_eq(_l267, _r267)); }))) {
                    (void)(pn_list_push(pv_buf, pn_int(92LL)));
                  } else {
                    if (pn_truthy(({ PVal _l268 = pv_nx; PVal _r268 = pn_int(34LL); pn_bool(pn_eq(_l268, _r268)); }))) {
                      (void)(pn_list_push(pv_buf, pn_int(34LL)));
                    } else {
                      if (pn_truthy(({ PVal _a269 = ({ PVal _l270 = pv_nx; PVal _r270 = pn_int(120LL); pn_bool(pn_eq(_l270, _r270)); }); pn_truthy(_a269) ? (({ PVal _l271 = ({ PVal _l272 = pv_i; PVal _r272 = pn_int(3LL); pn_add(_l272, _r272); }); PVal _r271 = pv_n; pn_bool(pn_cmp(_l271, _r271) < 0); })) : _a269; }))) {
                        PVal pv_h0 = pf_m2_lex_hex_val(pn_get(pv_raw, ({ PVal _l273 = pv_i; PVal _r273 = pn_int(2LL); pn_add(_l273, _r273); })));
                        PVal pv_h1 = pf_m2_lex_hex_val(pn_get(pv_raw, ({ PVal _l274 = pv_i; PVal _r274 = pn_int(3LL); pn_add(_l274, _r274); })));
                        if (pn_truthy(({ PVal _a275 = ({ PVal _l276 = pv_h0; PVal _r276 = pn_int(0LL); pn_bool(pn_cmp(_l276, _r276) >= 0); }); pn_truthy(_a275) ? (({ PVal _l277 = pv_h1; PVal _r277 = pn_int(0LL); pn_bool(pn_cmp(_l277, _r277) >= 0); })) : _a275; }))) {
                          (void)(pn_list_push(pv_buf, ({ PVal _l278 = ({ PVal _l279 = pv_h0; PVal _r279 = pn_int(16LL); pn_mul(_l279, _r279); }); PVal _r278 = pv_h1; pn_add(_l278, _r278); })));
                          pv_i = ({ PVal _l280 = pv_i; PVal _r280 = pn_int(4LL); pn_add(_l280, _r280); });
                          pv_col = ({ PVal _l281 = pv_col; PVal _r281 = pn_int(4LL); pn_add(_l281, _r281); });
                          continue;
                        }
                        (void)(pn_list_push(pv_buf, pv_nx));
                      } else {
                        if (pn_truthy(({ PVal _a282 = ({ PVal _l283 = pv_nx; PVal _r283 = pn_int(117LL); pn_bool(pn_eq(_l283, _r283)); }); pn_truthy(_a282) ? (({ PVal _l284 = ({ PVal _l285 = pv_i; PVal _r285 = pn_int(5LL); pn_add(_l285, _r285); }); PVal _r284 = pv_n; pn_bool(pn_cmp(_l284, _r284) < 0); })) : _a282; }))) {
                          PVal pv_u0 = pf_m2_lex_hex_val(pn_get(pv_raw, ({ PVal _l286 = pv_i; PVal _r286 = pn_int(2LL); pn_add(_l286, _r286); })));
                          PVal pv_u1 = pf_m2_lex_hex_val(pn_get(pv_raw, ({ PVal _l287 = pv_i; PVal _r287 = pn_int(3LL); pn_add(_l287, _r287); })));
                          PVal pv_u2 = pf_m2_lex_hex_val(pn_get(pv_raw, ({ PVal _l288 = pv_i; PVal _r288 = pn_int(4LL); pn_add(_l288, _r288); })));
                          PVal pv_u3 = pf_m2_lex_hex_val(pn_get(pv_raw, ({ PVal _l289 = pv_i; PVal _r289 = pn_int(5LL); pn_add(_l289, _r289); })));
                          if (pn_truthy(({ PVal _a290 = ({ PVal _a291 = ({ PVal _a292 = ({ PVal _l293 = pv_u0; PVal _r293 = pn_int(0LL); pn_bool(pn_cmp(_l293, _r293) >= 0); }); pn_truthy(_a292) ? (({ PVal _l294 = pv_u1; PVal _r294 = pn_int(0LL); pn_bool(pn_cmp(_l294, _r294) >= 0); })) : _a292; }); pn_truthy(_a291) ? (({ PVal _l295 = pv_u2; PVal _r295 = pn_int(0LL); pn_bool(pn_cmp(_l295, _r295) >= 0); })) : _a291; }); pn_truthy(_a290) ? (({ PVal _l296 = pv_u3; PVal _r296 = pn_int(0LL); pn_bool(pn_cmp(_l296, _r296) >= 0); })) : _a290; }))) {
                            PVal pv_cp = ({ PVal _l297 = ({ PVal _l298 = ({ PVal _l299 = ({ PVal _l300 = pv_u0; PVal _r300 = pn_int(4096LL); pn_mul(_l300, _r300); }); PVal _r299 = ({ PVal _l301 = pv_u1; PVal _r301 = pn_int(256LL); pn_mul(_l301, _r301); }); pn_add(_l299, _r299); }); PVal _r298 = ({ PVal _l302 = pv_u2; PVal _r302 = pn_int(16LL); pn_mul(_l302, _r302); }); pn_add(_l298, _r298); }); PVal _r297 = pv_u3; pn_add(_l297, _r297); });
                            pv_i = ({ PVal _l303 = pv_i; PVal _r303 = pn_int(6LL); pn_add(_l303, _r303); });
                            pv_col = ({ PVal _l304 = pv_col; PVal _r304 = pn_int(6LL); pn_add(_l304, _r304); });
                            if (pn_truthy(({ PVal _a305 = ({ PVal _a306 = ({ PVal _a307 = ({ PVal _a308 = ({ PVal _l309 = pv_cp; PVal _r309 = pn_int(55296LL); pn_bool(pn_cmp(_l309, _r309) >= 0); }); pn_truthy(_a308) ? (({ PVal _l310 = pv_cp; PVal _r310 = pn_int(56319LL); pn_bool(pn_cmp(_l310, _r310) <= 0); })) : _a308; }); pn_truthy(_a307) ? (({ PVal _l311 = ({ PVal _l312 = pv_i; PVal _r312 = pn_int(5LL); pn_add(_l312, _r312); }); PVal _r311 = pv_n; pn_bool(pn_cmp(_l311, _r311) < 0); })) : _a307; }); pn_truthy(_a306) ? (({ PVal _l313 = pn_get(pv_raw, pv_i); PVal _r313 = pn_int(92LL); pn_bool(pn_eq(_l313, _r313)); })) : _a306; }); pn_truthy(_a305) ? (({ PVal _l314 = pn_get(pv_raw, ({ PVal _l315 = pv_i; PVal _r315 = pn_int(1LL); pn_add(_l315, _r315); })); PVal _r314 = pn_int(117LL); pn_bool(pn_eq(_l314, _r314)); })) : _a305; }))) {
                              PVal pv_v0 = pf_m2_lex_hex_val(pn_get(pv_raw, ({ PVal _l316 = pv_i; PVal _r316 = pn_int(2LL); pn_add(_l316, _r316); })));
                              PVal pv_v1 = pf_m2_lex_hex_val(pn_get(pv_raw, ({ PVal _l317 = pv_i; PVal _r317 = pn_int(3LL); pn_add(_l317, _r317); })));
                              PVal pv_v2 = pf_m2_lex_hex_val(pn_get(pv_raw, ({ PVal _l318 = pv_i; PVal _r318 = pn_int(4LL); pn_add(_l318, _r318); })));
                              PVal pv_v3 = pf_m2_lex_hex_val(pn_get(pv_raw, ({ PVal _l319 = pv_i; PVal _r319 = pn_int(5LL); pn_add(_l319, _r319); })));
                              if (pn_truthy(({ PVal _a320 = ({ PVal _a321 = ({ PVal _a322 = ({ PVal _l323 = pv_v0; PVal _r323 = pn_int(0LL); pn_bool(pn_cmp(_l323, _r323) >= 0); }); pn_truthy(_a322) ? (({ PVal _l324 = pv_v1; PVal _r324 = pn_int(0LL); pn_bool(pn_cmp(_l324, _r324) >= 0); })) : _a322; }); pn_truthy(_a321) ? (({ PVal _l325 = pv_v2; PVal _r325 = pn_int(0LL); pn_bool(pn_cmp(_l325, _r325) >= 0); })) : _a321; }); pn_truthy(_a320) ? (({ PVal _l326 = pv_v3; PVal _r326 = pn_int(0LL); pn_bool(pn_cmp(_l326, _r326) >= 0); })) : _a320; }))) {
                                PVal pv_low = ({ PVal _l327 = ({ PVal _l328 = ({ PVal _l329 = ({ PVal _l330 = pv_v0; PVal _r330 = pn_int(4096LL); pn_mul(_l330, _r330); }); PVal _r329 = ({ PVal _l331 = pv_v1; PVal _r331 = pn_int(256LL); pn_mul(_l331, _r331); }); pn_add(_l329, _r329); }); PVal _r328 = ({ PVal _l332 = pv_v2; PVal _r332 = pn_int(16LL); pn_mul(_l332, _r332); }); pn_add(_l328, _r328); }); PVal _r327 = pv_v3; pn_add(_l327, _r327); });
                                if (pn_truthy(({ PVal _a333 = ({ PVal _l334 = pv_low; PVal _r334 = pn_int(56320LL); pn_bool(pn_cmp(_l334, _r334) >= 0); }); pn_truthy(_a333) ? (({ PVal _l335 = pv_low; PVal _r335 = pn_int(57343LL); pn_bool(pn_cmp(_l335, _r335) <= 0); })) : _a333; }))) {
                                  pv_cp = ({ PVal _l336 = ({ PVal _l337 = pn_int(65536LL); PVal _r337 = ({ PVal _l338 = ({ PVal _l339 = pv_cp; PVal _r339 = pn_int(55296LL); pn_sub(_l339, _r339); }); PVal _r338 = pn_int(1024LL); pn_mul(_l338, _r338); }); pn_add(_l337, _r337); }); PVal _r336 = ({ PVal _l340 = pv_low; PVal _r340 = pn_int(56320LL); pn_sub(_l340, _r340); }); pn_add(_l336, _r336); });
                                  pv_i = ({ PVal _l341 = pv_i; PVal _r341 = pn_int(6LL); pn_add(_l341, _r341); });
                                  pv_col = ({ PVal _l342 = pv_col; PVal _r342 = pn_int(6LL); pn_add(_l342, _r342); });
                                }
                              }
                            }
                            (void)(pf_m2_lex_push_utf8(pv_buf, pv_cp));
                            continue;
                          }
                          (void)(pn_list_push(pv_buf, pv_nx));
                        } else {
                          (void)(pn_list_push(pv_buf, pv_nx));
                        }
                      }
                    }
                  }
                }
              }
            }
          }
          pv_i = ({ PVal _l343 = pv_i; PVal _r343 = pn_int(2LL); pn_add(_l343, _r343); });
          pv_col = ({ PVal _l344 = pv_col; PVal _r344 = pn_int(2LL); pn_add(_l344, _r344); });
          continue;
        }
        if (pn_truthy(({ PVal _l345 = pv_sc; PVal _r345 = pn_int(34LL); pn_bool(pn_eq(_l345, _r345)); }))) {
          pv_i = ({ PVal _l346 = pv_i; PVal _r346 = pn_int(1LL); pn_add(_l346, _r346); });
          pv_col = ({ PVal _l347 = pv_col; PVal _r347 = pn_int(1LL); pn_add(_l347, _r347); });
          pv_closed = pn_bool(1);
          break;
        }
        if (pn_truthy(({ PVal _l348 = pv_sc; PVal _r348 = pn_int(10LL); pn_bool(pn_eq(_l348, _r348)); }))) {
          pv_line = ({ PVal _l349 = pv_line; PVal _r349 = pn_int(1LL); pn_add(_l349, _r349); });
          pv_col = pn_int(1LL);
        } else {
          pv_col = ({ PVal _l350 = pv_col; PVal _r350 = pn_int(1LL); pn_add(_l350, _r350); });
        }
        (void)(pn_list_push(pv_buf, pv_sc));
        pv_i = ({ PVal _l351 = pv_i; PVal _r351 = pn_int(1LL); pn_add(_l351, _r351); });
      }
      if (pn_truthy(pn_bool(!pn_truthy(pv_closed)))) {
        (void)(pf_m1_report_error(pv_ctx, pn_str("E101"), pn_str("unterminated string literal"), pv_start_line, pv_start_col, pn_str("add closing '\"'")));
      }
      (void)(pn_list_push(pv_tokens, pf_m3_make_token(pn_str("STR"), pn_utf8_string(pv_buf), pv_start_line, pv_start_col)));
      continue;
    }
    if (pn_truthy(({ PVal _a352 = ({ PVal _l353 = pv_c; PVal _r353 = pn_int(48LL); pn_bool(pn_cmp(_l353, _r353) >= 0); }); pn_truthy(_a352) ? (({ PVal _l354 = pv_c; PVal _r354 = pn_int(57LL); pn_bool(pn_cmp(_l354, _r354) <= 0); })) : _a352; }))) {
      PVal pv_start = pv_i;
      PVal pv_start_col = pv_col;
      PVal pv_is_float = pn_bool(0);
      while (pn_truthy(({ PVal _a355 = ({ PVal _a356 = ({ PVal _l357 = pv_i; PVal _r357 = pv_n; pn_bool(pn_cmp(_l357, _r357) < 0); }); pn_truthy(_a356) ? (({ PVal _l358 = pn_get(pv_raw, pv_i); PVal _r358 = pn_int(48LL); pn_bool(pn_cmp(_l358, _r358) >= 0); })) : _a356; }); pn_truthy(_a355) ? (({ PVal _l359 = pn_get(pv_raw, pv_i); PVal _r359 = pn_int(57LL); pn_bool(pn_cmp(_l359, _r359) <= 0); })) : _a355; }))) {
        pv_i = ({ PVal _l360 = pv_i; PVal _r360 = pn_int(1LL); pn_add(_l360, _r360); });
        pv_col = ({ PVal _l361 = pv_col; PVal _r361 = pn_int(1LL); pn_add(_l361, _r361); });
      }
      if (pn_truthy(({ PVal _a362 = ({ PVal _a363 = ({ PVal _a364 = ({ PVal _l365 = ({ PVal _l366 = pv_i; PVal _r366 = pn_int(1LL); pn_add(_l366, _r366); }); PVal _r365 = pv_n; pn_bool(pn_cmp(_l365, _r365) < 0); }); pn_truthy(_a364) ? (({ PVal _l367 = pn_get(pv_raw, pv_i); PVal _r367 = pn_int(46LL); pn_bool(pn_eq(_l367, _r367)); })) : _a364; }); pn_truthy(_a363) ? (({ PVal _l368 = pn_get(pv_raw, ({ PVal _l369 = pv_i; PVal _r369 = pn_int(1LL); pn_add(_l369, _r369); })); PVal _r368 = pn_int(48LL); pn_bool(pn_cmp(_l368, _r368) >= 0); })) : _a363; }); pn_truthy(_a362) ? (({ PVal _l370 = pn_get(pv_raw, ({ PVal _l371 = pv_i; PVal _r371 = pn_int(1LL); pn_add(_l371, _r371); })); PVal _r370 = pn_int(57LL); pn_bool(pn_cmp(_l370, _r370) <= 0); })) : _a362; }))) {
        pv_is_float = pn_bool(1);
        pv_i = ({ PVal _l372 = pv_i; PVal _r372 = pn_int(1LL); pn_add(_l372, _r372); });
        pv_col = ({ PVal _l373 = pv_col; PVal _r373 = pn_int(1LL); pn_add(_l373, _r373); });
        while (pn_truthy(({ PVal _a374 = ({ PVal _a375 = ({ PVal _l376 = pv_i; PVal _r376 = pv_n; pn_bool(pn_cmp(_l376, _r376) < 0); }); pn_truthy(_a375) ? (({ PVal _l377 = pn_get(pv_raw, pv_i); PVal _r377 = pn_int(48LL); pn_bool(pn_cmp(_l377, _r377) >= 0); })) : _a375; }); pn_truthy(_a374) ? (({ PVal _l378 = pn_get(pv_raw, pv_i); PVal _r378 = pn_int(57LL); pn_bool(pn_cmp(_l378, _r378) <= 0); })) : _a374; }))) {
          pv_i = ({ PVal _l379 = pv_i; PVal _r379 = pn_int(1LL); pn_add(_l379, _r379); });
          pv_col = ({ PVal _l380 = pv_col; PVal _r380 = pn_int(1LL); pn_add(_l380, _r380); });
        }
      }
      if (pn_truthy(({ PVal _a381 = ({ PVal _l382 = pv_i; PVal _r382 = pv_n; pn_bool(pn_cmp(_l382, _r382) < 0); }); pn_truthy(_a381) ? (({ PVal _o383 = ({ PVal _l384 = pn_get(pv_raw, pv_i); PVal _r384 = pn_int(101LL); pn_bool(pn_eq(_l384, _r384)); }); pn_truthy(_o383) ? _o383 : (({ PVal _l385 = pn_get(pv_raw, pv_i); PVal _r385 = pn_int(69LL); pn_bool(pn_eq(_l385, _r385)); })); })) : _a381; }))) {
        PVal pv_ei = ({ PVal _l386 = pv_i; PVal _r386 = pn_int(1LL); pn_add(_l386, _r386); });
        if (pn_truthy(({ PVal _a387 = ({ PVal _l388 = pv_ei; PVal _r388 = pv_n; pn_bool(pn_cmp(_l388, _r388) < 0); }); pn_truthy(_a387) ? (({ PVal _o389 = ({ PVal _l390 = pn_get(pv_raw, pv_ei); PVal _r390 = pn_int(43LL); pn_bool(pn_eq(_l390, _r390)); }); pn_truthy(_o389) ? _o389 : (({ PVal _l391 = pn_get(pv_raw, pv_ei); PVal _r391 = pn_int(45LL); pn_bool(pn_eq(_l391, _r391)); })); })) : _a387; }))) {
          pv_ei = ({ PVal _l392 = pv_ei; PVal _r392 = pn_int(1LL); pn_add(_l392, _r392); });
        }
        if (pn_truthy(({ PVal _a393 = ({ PVal _a394 = ({ PVal _l395 = pv_ei; PVal _r395 = pv_n; pn_bool(pn_cmp(_l395, _r395) < 0); }); pn_truthy(_a394) ? (({ PVal _l396 = pn_get(pv_raw, pv_ei); PVal _r396 = pn_int(48LL); pn_bool(pn_cmp(_l396, _r396) >= 0); })) : _a394; }); pn_truthy(_a393) ? (({ PVal _l397 = pn_get(pv_raw, pv_ei); PVal _r397 = pn_int(57LL); pn_bool(pn_cmp(_l397, _r397) <= 0); })) : _a393; }))) {
          pv_is_float = pn_bool(1);
          pv_col = ({ PVal _l398 = pv_col; PVal _r398 = ({ PVal _l399 = pv_ei; PVal _r399 = pv_i; pn_sub(_l399, _r399); }); pn_add(_l398, _r398); });
          pv_i = pv_ei;
          while (pn_truthy(({ PVal _a400 = ({ PVal _a401 = ({ PVal _l402 = pv_i; PVal _r402 = pv_n; pn_bool(pn_cmp(_l402, _r402) < 0); }); pn_truthy(_a401) ? (({ PVal _l403 = pn_get(pv_raw, pv_i); PVal _r403 = pn_int(48LL); pn_bool(pn_cmp(_l403, _r403) >= 0); })) : _a401; }); pn_truthy(_a400) ? (({ PVal _l404 = pn_get(pv_raw, pv_i); PVal _r404 = pn_int(57LL); pn_bool(pn_cmp(_l404, _r404) <= 0); })) : _a400; }))) {
            pv_i = ({ PVal _l405 = pv_i; PVal _r405 = pn_int(1LL); pn_add(_l405, _r405); });
            pv_col = ({ PVal _l406 = pv_col; PVal _r406 = pn_int(1LL); pn_add(_l406, _r406); });
          }
        }
      }
      PVal pv_text = pf_m2_slice_ascii(pv_raw, pv_start, pv_i);
      if (pn_truthy(pv_is_float)) {
        (void)(pn_list_push(pv_tokens, pf_m3_make_token(pn_str("FLOAT"), pv_text, pv_line, pv_start_col)));
      } else {
        (void)(pn_list_push(pv_tokens, pf_m3_make_token(pn_str("INT"), pv_text, pv_line, pv_start_col)));
      }
      continue;
    }
    if (pn_truthy(({ PVal _o407 = ({ PVal _o408 = ({ PVal _a409 = ({ PVal _l410 = pv_c; PVal _r410 = pn_int(65LL); pn_bool(pn_cmp(_l410, _r410) >= 0); }); pn_truthy(_a409) ? (({ PVal _l411 = pv_c; PVal _r411 = pn_int(90LL); pn_bool(pn_cmp(_l411, _r411) <= 0); })) : _a409; }); pn_truthy(_o408) ? _o408 : (({ PVal _a412 = ({ PVal _l413 = pv_c; PVal _r413 = pn_int(97LL); pn_bool(pn_cmp(_l413, _r413) >= 0); }); pn_truthy(_a412) ? (({ PVal _l414 = pv_c; PVal _r414 = pn_int(122LL); pn_bool(pn_cmp(_l414, _r414) <= 0); })) : _a412; })); }); pn_truthy(_o407) ? _o407 : (({ PVal _l415 = pv_c; PVal _r415 = pn_int(95LL); pn_bool(pn_eq(_l415, _r415)); })); }))) {
      PVal pv_start = pv_i;
      PVal pv_start_col = pv_col;
      while (pn_truthy(({ PVal _l416 = pv_i; PVal _r416 = pv_n; pn_bool(pn_cmp(_l416, _r416) < 0); }))) {
        PVal pv_nc = pn_get(pv_raw, pv_i);
        if (pn_truthy(({ PVal _o417 = ({ PVal _o418 = ({ PVal _o419 = ({ PVal _a420 = ({ PVal _l421 = pv_nc; PVal _r421 = pn_int(65LL); pn_bool(pn_cmp(_l421, _r421) >= 0); }); pn_truthy(_a420) ? (({ PVal _l422 = pv_nc; PVal _r422 = pn_int(90LL); pn_bool(pn_cmp(_l422, _r422) <= 0); })) : _a420; }); pn_truthy(_o419) ? _o419 : (({ PVal _a423 = ({ PVal _l424 = pv_nc; PVal _r424 = pn_int(97LL); pn_bool(pn_cmp(_l424, _r424) >= 0); }); pn_truthy(_a423) ? (({ PVal _l425 = pv_nc; PVal _r425 = pn_int(122LL); pn_bool(pn_cmp(_l425, _r425) <= 0); })) : _a423; })); }); pn_truthy(_o418) ? _o418 : (({ PVal _a426 = ({ PVal _l427 = pv_nc; PVal _r427 = pn_int(48LL); pn_bool(pn_cmp(_l427, _r427) >= 0); }); pn_truthy(_a426) ? (({ PVal _l428 = pv_nc; PVal _r428 = pn_int(57LL); pn_bool(pn_cmp(_l428, _r428) <= 0); })) : _a426; })); }); pn_truthy(_o417) ? _o417 : (({ PVal _l429 = pv_nc; PVal _r429 = pn_int(95LL); pn_bool(pn_eq(_l429, _r429)); })); }))) {
          pv_i = ({ PVal _l430 = pv_i; PVal _r430 = pn_int(1LL); pn_add(_l430, _r430); });
          pv_col = ({ PVal _l431 = pv_col; PVal _r431 = pn_int(1LL); pn_add(_l431, _r431); });
        } else {
          break;
        }
      }
      PVal pv_word = pf_m2_slice_ascii(pv_raw, pv_start, pv_i);
      if (pn_truthy(pf_m3_is_keyword(pv_word))) {
        (void)(pn_list_push(pv_tokens, pf_m3_make_token(pn_str("KW"), pv_word, pv_line, pv_start_col)));
      } else {
        (void)(pn_list_push(pv_tokens, pf_m3_make_token(pn_str("IDENT"), pv_word, pv_line, pv_start_col)));
      }
      continue;
    }
    if (pn_truthy(({ PVal _a432 = ({ PVal _l433 = ({ PVal _l434 = pv_i; PVal _r434 = pn_int(1LL); pn_add(_l434, _r434); }); PVal _r433 = pv_n; pn_bool(pn_cmp(_l433, _r433) < 0); }); pn_truthy(_a432) ? (({ PVal _o435 = ({ PVal _o436 = ({ PVal _o437 = ({ PVal _o438 = ({ PVal _o439 = ({ PVal _o440 = ({ PVal _o441 = ({ PVal _o442 = ({ PVal _o443 = ({ PVal _l444 = pv_c; PVal _r444 = pn_int(61LL); pn_bool(pn_eq(_l444, _r444)); }); pn_truthy(_o443) ? _o443 : (({ PVal _l445 = pv_c; PVal _r445 = pn_int(33LL); pn_bool(pn_eq(_l445, _r445)); })); }); pn_truthy(_o442) ? _o442 : (({ PVal _l446 = pv_c; PVal _r446 = pn_int(60LL); pn_bool(pn_eq(_l446, _r446)); })); }); pn_truthy(_o441) ? _o441 : (({ PVal _l447 = pv_c; PVal _r447 = pn_int(62LL); pn_bool(pn_eq(_l447, _r447)); })); }); pn_truthy(_o440) ? _o440 : (({ PVal _l448 = pv_c; PVal _r448 = pn_int(45LL); pn_bool(pn_eq(_l448, _r448)); })); }); pn_truthy(_o439) ? _o439 : (({ PVal _l449 = pv_c; PVal _r449 = pn_int(43LL); pn_bool(pn_eq(_l449, _r449)); })); }); pn_truthy(_o438) ? _o438 : (({ PVal _l450 = pv_c; PVal _r450 = pn_int(42LL); pn_bool(pn_eq(_l450, _r450)); })); }); pn_truthy(_o437) ? _o437 : (({ PVal _l451 = pv_c; PVal _r451 = pn_int(47LL); pn_bool(pn_eq(_l451, _r451)); })); }); pn_truthy(_o436) ? _o436 : (({ PVal _l452 = pv_c; PVal _r452 = pn_int(38LL); pn_bool(pn_eq(_l452, _r452)); })); }); pn_truthy(_o435) ? _o435 : (({ PVal _l453 = pv_c; PVal _r453 = pn_int(124LL); pn_bool(pn_eq(_l453, _r453)); })); })) : _a432; }))) {
      PVal pv_d = pn_get(pv_raw, ({ PVal _l454 = pv_i; PVal _r454 = pn_int(1LL); pn_add(_l454, _r454); }));
      if (pn_truthy(({ PVal _o455 = ({ PVal _o456 = ({ PVal _o457 = ({ PVal _o458 = ({ PVal _o459 = ({ PVal _o460 = ({ PVal _o461 = ({ PVal _o462 = ({ PVal _o463 = ({ PVal _o464 = ({ PVal _o465 = ({ PVal _o466 = ({ PVal _o467 = ({ PVal _a468 = ({ PVal _l469 = pv_c; PVal _r469 = pn_int(61LL); pn_bool(pn_eq(_l469, _r469)); }); pn_truthy(_a468) ? (({ PVal _l470 = pv_d; PVal _r470 = pn_int(61LL); pn_bool(pn_eq(_l470, _r470)); })) : _a468; }); pn_truthy(_o467) ? _o467 : (({ PVal _a471 = ({ PVal _l472 = pv_c; PVal _r472 = pn_int(33LL); pn_bool(pn_eq(_l472, _r472)); }); pn_truthy(_a471) ? (({ PVal _l473 = pv_d; PVal _r473 = pn_int(61LL); pn_bool(pn_eq(_l473, _r473)); })) : _a471; })); }); pn_truthy(_o466) ? _o466 : (({ PVal _a474 = ({ PVal _l475 = pv_c; PVal _r475 = pn_int(60LL); pn_bool(pn_eq(_l475, _r475)); }); pn_truthy(_a474) ? (({ PVal _l476 = pv_d; PVal _r476 = pn_int(61LL); pn_bool(pn_eq(_l476, _r476)); })) : _a474; })); }); pn_truthy(_o465) ? _o465 : (({ PVal _a477 = ({ PVal _l478 = pv_c; PVal _r478 = pn_int(62LL); pn_bool(pn_eq(_l478, _r478)); }); pn_truthy(_a477) ? (({ PVal _l479 = pv_d; PVal _r479 = pn_int(61LL); pn_bool(pn_eq(_l479, _r479)); })) : _a477; })); }); pn_truthy(_o464) ? _o464 : (({ PVal _a480 = ({ PVal _l481 = pv_c; PVal _r481 = pn_int(45LL); pn_bool(pn_eq(_l481, _r481)); }); pn_truthy(_a480) ? (({ PVal _l482 = pv_d; PVal _r482 = pn_int(62LL); pn_bool(pn_eq(_l482, _r482)); })) : _a480; })); }); pn_truthy(_o463) ? _o463 : (({ PVal _a483 = ({ PVal _l484 = pv_c; PVal _r484 = pn_int(61LL); pn_bool(pn_eq(_l484, _r484)); }); pn_truthy(_a483) ? (({ PVal _l485 = pv_d; PVal _r485 = pn_int(62LL); pn_bool(pn_eq(_l485, _r485)); })) : _a483; })); }); pn_truthy(_o462) ? _o462 : (({ PVal _a486 = ({ PVal _l487 = pv_c; PVal _r487 = pn_int(43LL); pn_bool(pn_eq(_l487, _r487)); }); pn_truthy(_a486) ? (({ PVal _l488 = pv_d; PVal _r488 = pn_int(61LL); pn_bool(pn_eq(_l488, _r488)); })) : _a486; })); }); pn_truthy(_o461) ? _o461 : (({ PVal _a489 = ({ PVal _l490 = pv_c; PVal _r490 = pn_int(45LL); pn_bool(pn_eq(_l490, _r490)); }); pn_truthy(_a489) ? (({ PVal _l491 = pv_d; PVal _r491 = pn_int(61LL); pn_bool(pn_eq(_l491, _r491)); })) : _a489; })); }); pn_truthy(_o460) ? _o460 : (({ PVal _a492 = ({ PVal _l493 = pv_c; PVal _r493 = pn_int(42LL); pn_bool(pn_eq(_l493, _r493)); }); pn_truthy(_a492) ? (({ PVal _l494 = pv_d; PVal _r494 = pn_int(61LL); pn_bool(pn_eq(_l494, _r494)); })) : _a492; })); }); pn_truthy(_o459) ? _o459 : (({ PVal _a495 = ({ PVal _l496 = pv_c; PVal _r496 = pn_int(47LL); pn_bool(pn_eq(_l496, _r496)); }); pn_truthy(_a495) ? (({ PVal _l497 = pv_d; PVal _r497 = pn_int(61LL); pn_bool(pn_eq(_l497, _r497)); })) : _a495; })); }); pn_truthy(_o458) ? _o458 : (({ PVal _a498 = ({ PVal _l499 = pv_c; PVal _r499 = pn_int(38LL); pn_bool(pn_eq(_l499, _r499)); }); pn_truthy(_a498) ? (({ PVal _l500 = pv_d; PVal _r500 = pn_int(38LL); pn_bool(pn_eq(_l500, _r500)); })) : _a498; })); }); pn_truthy(_o457) ? _o457 : (({ PVal _a501 = ({ PVal _l502 = pv_c; PVal _r502 = pn_int(124LL); pn_bool(pn_eq(_l502, _r502)); }); pn_truthy(_a501) ? (({ PVal _l503 = pv_d; PVal _r503 = pn_int(124LL); pn_bool(pn_eq(_l503, _r503)); })) : _a501; })); }); pn_truthy(_o456) ? _o456 : (({ PVal _a504 = ({ PVal _l505 = pv_c; PVal _r505 = pn_int(43LL); pn_bool(pn_eq(_l505, _r505)); }); pn_truthy(_a504) ? (({ PVal _l506 = pv_d; PVal _r506 = pn_int(43LL); pn_bool(pn_eq(_l506, _r506)); })) : _a504; })); }); pn_truthy(_o455) ? _o455 : (({ PVal _a507 = ({ PVal _l508 = pv_c; PVal _r508 = pn_int(45LL); pn_bool(pn_eq(_l508, _r508)); }); pn_truthy(_a507) ? (({ PVal _l509 = pv_d; PVal _r509 = pn_int(45LL); pn_bool(pn_eq(_l509, _r509)); })) : _a507; })); }))) {
        (void)(pn_list_push(pv_tokens, pf_m3_make_token(pn_str("OP"), ({ PVal _l510 = pn_chr(pv_c); PVal _r510 = pn_chr(pv_d); pn_add(_l510, _r510); }), pv_line, pv_col)));
        pv_i = ({ PVal _l511 = pv_i; PVal _r511 = pn_int(2LL); pn_add(_l511, _r511); });
        pv_col = ({ PVal _l512 = pv_col; PVal _r512 = pn_int(2LL); pn_add(_l512, _r512); });
        continue;
      }
    }
    if (pn_truthy(({ PVal _o513 = ({ PVal _o514 = ({ PVal _o515 = ({ PVal _o516 = ({ PVal _o517 = ({ PVal _o518 = ({ PVal _o519 = ({ PVal _o520 = ({ PVal _o521 = ({ PVal _o522 = ({ PVal _o523 = ({ PVal _o524 = ({ PVal _o525 = ({ PVal _o526 = ({ PVal _o527 = ({ PVal _o528 = ({ PVal _o529 = ({ PVal _o530 = ({ PVal _o531 = ({ PVal _l532 = pv_c; PVal _r532 = pn_int(43LL); pn_bool(pn_eq(_l532, _r532)); }); pn_truthy(_o531) ? _o531 : (({ PVal _l533 = pv_c; PVal _r533 = pn_int(45LL); pn_bool(pn_eq(_l533, _r533)); })); }); pn_truthy(_o530) ? _o530 : (({ PVal _l534 = pv_c; PVal _r534 = pn_int(42LL); pn_bool(pn_eq(_l534, _r534)); })); }); pn_truthy(_o529) ? _o529 : (({ PVal _l535 = pv_c; PVal _r535 = pn_int(47LL); pn_bool(pn_eq(_l535, _r535)); })); }); pn_truthy(_o528) ? _o528 : (({ PVal _l536 = pv_c; PVal _r536 = pn_int(37LL); pn_bool(pn_eq(_l536, _r536)); })); }); pn_truthy(_o527) ? _o527 : (({ PVal _l537 = pv_c; PVal _r537 = pn_int(61LL); pn_bool(pn_eq(_l537, _r537)); })); }); pn_truthy(_o526) ? _o526 : (({ PVal _l538 = pv_c; PVal _r538 = pn_int(60LL); pn_bool(pn_eq(_l538, _r538)); })); }); pn_truthy(_o525) ? _o525 : (({ PVal _l539 = pv_c; PVal _r539 = pn_int(62LL); pn_bool(pn_eq(_l539, _r539)); })); }); pn_truthy(_o524) ? _o524 : (({ PVal _l540 = pv_c; PVal _r540 = pn_int(33LL); pn_bool(pn_eq(_l540, _r540)); })); }); pn_truthy(_o523) ? _o523 : (({ PVal _l541 = pv_c; PVal _r541 = pn_int(63LL); pn_bool(pn_eq(_l541, _r541)); })); }); pn_truthy(_o522) ? _o522 : (({ PVal _l542 = pv_c; PVal _r542 = pn_int(40LL); pn_bool(pn_eq(_l542, _r542)); })); }); pn_truthy(_o521) ? _o521 : (({ PVal _l543 = pv_c; PVal _r543 = pn_int(41LL); pn_bool(pn_eq(_l543, _r543)); })); }); pn_truthy(_o520) ? _o520 : (({ PVal _l544 = pv_c; PVal _r544 = pn_int(123LL); pn_bool(pn_eq(_l544, _r544)); })); }); pn_truthy(_o519) ? _o519 : (({ PVal _l545 = pv_c; PVal _r545 = pn_int(125LL); pn_bool(pn_eq(_l545, _r545)); })); }); pn_truthy(_o518) ? _o518 : (({ PVal _l546 = pv_c; PVal _r546 = pn_int(91LL); pn_bool(pn_eq(_l546, _r546)); })); }); pn_truthy(_o517) ? _o517 : (({ PVal _l547 = pv_c; PVal _r547 = pn_int(93LL); pn_bool(pn_eq(_l547, _r547)); })); }); pn_truthy(_o516) ? _o516 : (({ PVal _l548 = pv_c; PVal _r548 = pn_int(44LL); pn_bool(pn_eq(_l548, _r548)); })); }); pn_truthy(_o515) ? _o515 : (({ PVal _l549 = pv_c; PVal _r549 = pn_int(58LL); pn_bool(pn_eq(_l549, _r549)); })); }); pn_truthy(_o514) ? _o514 : (({ PVal _l550 = pv_c; PVal _r550 = pn_int(59LL); pn_bool(pn_eq(_l550, _r550)); })); }); pn_truthy(_o513) ? _o513 : (({ PVal _l551 = pv_c; PVal _r551 = pn_int(46LL); pn_bool(pn_eq(_l551, _r551)); })); }))) {
      (void)(pn_list_push(pv_tokens, pf_m3_make_token(pn_str("OP"), pn_chr(pv_c), pv_line, pv_col)));
      pv_i = ({ PVal _l552 = pv_i; PVal _r552 = pn_int(1LL); pn_add(_l552, _r552); });
      pv_col = ({ PVal _l553 = pv_col; PVal _r553 = pn_int(1LL); pn_add(_l553, _r553); });
      continue;
    }
    if (pn_truthy(({ PVal _l554 = pv_c; PVal _r554 = pn_int(128LL); pn_bool(pn_cmp(_l554, _r554) >= 0); }))) {
      pv_i = ({ PVal _l555 = pv_i; PVal _r555 = pn_int(1LL); pn_add(_l555, _r555); });
      pv_col = ({ PVal _l556 = pv_col; PVal _r556 = pn_int(1LL); pn_add(_l556, _r556); });
      continue;
    }
    (void)(pf_m1_report_error(pv_ctx, pn_str("E103"), ({ PVal _l557 = ({ PVal _l558 = pn_str("unexpected character '"); PVal _r558 = pn_chr(pv_c); pn_add(_l558, _r558); }); PVal _r557 = pn_str("'"); pn_add(_l557, _r557); }), pv_line, pv_col, pn_str("remove or replace this character")));
    pv_i = ({ PVal _l559 = pv_i; PVal _r559 = pn_int(1LL); pn_add(_l559, _r559); });
    pv_col = ({ PVal _l560 = pv_col; PVal _r560 = pn_int(1LL); pn_add(_l560, _r560); });
  }
  (void)(pn_list_push(pv_tokens, pf_m3_make_token(pn_str("EOF"), pn_str(""), pv_line, pv_col)));
  return pv_tokens;
  return pn_null();
}

static PVal pf_m4_make_parser(PVal pv_ctx, PVal pv_tokens) {
  return ({ PVal _d561 = pn_dict_new(); pn_dict_set(_d561, pn_str("ctx"), pv_ctx); pn_dict_set(_d561, pn_str("tokens"), pv_tokens); pn_dict_set(_d561, pn_str("pos"), pn_int(0LL)); _d561; });
  return pn_null();
}

static PVal pf_m4_peek(PVal pv_p) {
  PVal pv_tokens = pn_get(pv_p, pn_str("tokens"));
  PVal pv_pos = pn_get(pv_p, pn_str("pos"));
  if (pn_truthy(({ PVal _l562 = pv_pos; PVal _r562 = pn_len(pv_tokens); pn_bool(pn_cmp(_l562, _r562) >= 0); }))) {
    return pn_get(pv_tokens, ({ PVal _l563 = pn_len(pv_tokens); PVal _r563 = pn_int(1LL); pn_sub(_l563, _r563); }));
  }
  return pn_get(pv_tokens, pv_pos);
  return pn_null();
}

static PVal pf_m4_peek_nonl(PVal pv_p) {
  PVal pv_tokens = pn_get(pv_p, pn_str("tokens"));
  PVal pv_pos = pn_get(pv_p, pn_str("pos"));
  while (pn_truthy(({ PVal _a564 = ({ PVal _l565 = pv_pos; PVal _r565 = pn_len(pv_tokens); pn_bool(pn_cmp(_l565, _r565) < 0); }); pn_truthy(_a564) ? (({ PVal _l566 = pn_get(pn_get(pv_tokens, pv_pos), pn_str("kind")); PVal _r566 = pn_str("NEWLINE"); pn_bool(pn_eq(_l566, _r566)); })) : _a564; }))) {
    pv_pos = ({ PVal _l567 = pv_pos; PVal _r567 = pn_int(1LL); pn_add(_l567, _r567); });
  }
  if (pn_truthy(({ PVal _l568 = pv_pos; PVal _r568 = pn_len(pv_tokens); pn_bool(pn_cmp(_l568, _r568) >= 0); }))) {
    return pn_get(pv_tokens, ({ PVal _l569 = pn_len(pv_tokens); PVal _r569 = pn_int(1LL); pn_sub(_l569, _r569); }));
  }
  return pn_get(pv_tokens, pv_pos);
  return pn_null();
}

static PVal pf_m4_advance(PVal pv_p) {
  PVal pv_t = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _l570 = pn_get(pv_p, pn_str("pos")); PVal _r570 = ({ PVal _l571 = pn_len(pn_get(pv_p, pn_str("tokens"))); PVal _r571 = pn_int(1LL); pn_sub(_l571, _r571); }); pn_bool(pn_cmp(_l570, _r570) < 0); }))) {
    pn_set(pv_p, pn_str("pos"), ({ PVal _l572 = pn_get(pv_p, pn_str("pos")); PVal _r572 = pn_int(1LL); pn_add(_l572, _r572); }));
  }
  return pv_t;
  return pn_null();
}

static PVal pf_m4_skip_newlines(PVal pv_p) {
  while (pn_truthy(({ PVal _o573 = ({ PVal _l574 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r574 = pn_str("NEWLINE"); pn_bool(pn_eq(_l574, _r574)); }); pn_truthy(_o573) ? _o573 : (({ PVal _a575 = ({ PVal _l576 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r576 = pn_str("OP"); pn_bool(pn_eq(_l576, _r576)); }); pn_truthy(_a575) ? (({ PVal _l577 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r577 = pn_str(";"); pn_bool(pn_eq(_l577, _r577)); })) : _a575; })); }))) {
    (void)(pf_m4_advance(pv_p));
  }
  return pn_null();
}

static PVal pf_m4_match_op(PVal pv_p, PVal pv_op) {
  PVal pv_t = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _a578 = ({ PVal _l579 = pn_get(pv_t, pn_str("kind")); PVal _r579 = pn_str("OP"); pn_bool(pn_eq(_l579, _r579)); }); pn_truthy(_a578) ? (({ PVal _l580 = pn_get(pv_t, pn_str("value")); PVal _r580 = pv_op; pn_bool(pn_eq(_l580, _r580)); })) : _a578; }))) {
    (void)(pf_m4_advance(pv_p));
    return pn_bool(1);
  }
  return pn_bool(0);
  return pn_null();
}

static PVal pf_m4_match_kw(PVal pv_p, PVal pv_kw) {
  PVal pv_t = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _a581 = ({ PVal _l582 = pn_get(pv_t, pn_str("kind")); PVal _r582 = pn_str("KW"); pn_bool(pn_eq(_l582, _r582)); }); pn_truthy(_a581) ? (({ PVal _l583 = pn_get(pv_t, pn_str("value")); PVal _r583 = pv_kw; pn_bool(pn_eq(_l583, _r583)); })) : _a581; }))) {
    (void)(pf_m4_advance(pv_p));
    return pn_bool(1);
  }
  return pn_bool(0);
  return pn_null();
}

static PVal pf_m4_expect_op(PVal pv_p, PVal pv_op, PVal pv_code, PVal pv_help) {
  PVal pv_t = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _a584 = ({ PVal _l585 = pn_get(pv_t, pn_str("kind")); PVal _r585 = pn_str("OP"); pn_bool(pn_eq(_l585, _r585)); }); pn_truthy(_a584) ? (({ PVal _l586 = pn_get(pv_t, pn_str("value")); PVal _r586 = pv_op; pn_bool(pn_eq(_l586, _r586)); })) : _a584; }))) {
    (void)(pf_m4_advance(pv_p));
    return pn_bool(1);
  }
  (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pv_code, ({ PVal _l587 = ({ PVal _l588 = ({ PVal _l589 = ({ PVal _l590 = pn_str("expected '"); PVal _r590 = pv_op; pn_add(_l590, _r590); }); PVal _r589 = pn_str("', found '"); pn_add(_l589, _r589); }); PVal _r588 = pn_get(pv_t, pn_str("value")); pn_add(_l588, _r588); }); PVal _r587 = pn_str("'"); pn_add(_l587, _r587); }), pn_get(pv_t, pn_str("line")), pn_get(pv_t, pn_str("col")), pv_help));
  return pn_bool(0);
  return pn_null();
}

static PVal pf_m4_parse_type(PVal pv_p) {
  PVal pv_t = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _o591 = ({ PVal _l592 = pn_get(pv_t, pn_str("kind")); PVal _r592 = pn_str("IDENT"); pn_bool(pn_eq(_l592, _r592)); }); pn_truthy(_o591) ? _o591 : (({ PVal _l593 = pn_get(pv_t, pn_str("kind")); PVal _r593 = pn_str("KW"); pn_bool(pn_eq(_l593, _r593)); })); }))) {
    (void)(pf_m4_advance(pv_p));
    PVal pv_name = pn_get(pv_t, pn_str("value"));
    if (pn_truthy(pf_m4_match_op(pv_p, pn_str("<")))) {
      PVal pv_depth = pn_int(1LL);
      while (pn_truthy(({ PVal _a594 = ({ PVal _l595 = pv_depth; PVal _r595 = pn_int(0LL); pn_bool(pn_cmp(_l595, _r595) > 0); }); pn_truthy(_a594) ? (({ PVal _l596 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r596 = pn_str("EOF"); pn_bool(!pn_eq(_l596, _r596)); })) : _a594; }))) {
        PVal pv_cur = pf_m4_advance(pv_p);
        if (pn_truthy(({ PVal _a597 = ({ PVal _l598 = pn_get(pv_cur, pn_str("kind")); PVal _r598 = pn_str("OP"); pn_bool(pn_eq(_l598, _r598)); }); pn_truthy(_a597) ? (({ PVal _l599 = pn_get(pv_cur, pn_str("value")); PVal _r599 = pn_str("<"); pn_bool(pn_eq(_l599, _r599)); })) : _a597; }))) {
          pv_depth = ({ PVal _l600 = pv_depth; PVal _r600 = pn_int(1LL); pn_add(_l600, _r600); });
        } else {
          if (pn_truthy(({ PVal _a601 = ({ PVal _l602 = pn_get(pv_cur, pn_str("kind")); PVal _r602 = pn_str("OP"); pn_bool(pn_eq(_l602, _r602)); }); pn_truthy(_a601) ? (({ PVal _l603 = pn_get(pv_cur, pn_str("value")); PVal _r603 = pn_str(">"); pn_bool(pn_eq(_l603, _r603)); })) : _a601; }))) {
            pv_depth = ({ PVal _l604 = pv_depth; PVal _r604 = pn_int(1LL); pn_sub(_l604, _r604); });
          }
        }
      }
    }
    return pv_name;
  }
  (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l605 = ({ PVal _l606 = pn_str("expected type name, found '"); PVal _r606 = pn_get(pv_t, pn_str("value")); pn_add(_l606, _r606); }); PVal _r605 = pn_str("'"); pn_add(_l605, _r605); }), pn_get(pv_t, pn_str("line")), pn_get(pv_t, pn_str("col")), pn_str("use int, float, string, bool, array, dict, or any")));
  return pn_str("any");
  return pn_null();
}

static PVal pf_m4_parse(PVal pv_ctx, PVal pv_tokens) {
  PVal pv_p = pf_m4_make_parser(pv_ctx, pv_tokens);
  PVal pv_stmts = pn_list_new();
  (void)(pf_m4_skip_newlines(pv_p));
  while (pn_truthy(({ PVal _l607 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r607 = pn_str("EOF"); pn_bool(!pn_eq(_l607, _r607)); }))) {
    PVal pv_before = pn_get(pv_p, pn_str("pos"));
    PVal pv_stmt = pf_m4_parse_stmt(pv_p);
    if (pn_truthy(({ PVal _l608 = pv_stmt; PVal _r608 = pn_null(); pn_bool(!pn_eq(_l608, _r608)); }))) {
      (void)(pn_list_push(pv_stmts, pv_stmt));
    }
    if (pn_truthy(({ PVal _l609 = pn_get(pv_p, pn_str("pos")); PVal _r609 = pv_before; pn_bool(pn_eq(_l609, _r609)); }))) {
      (void)(pf_m4_advance(pv_p));
    }
    (void)(pf_m4_skip_newlines(pv_p));
  }
  return ({ PVal _d610 = pn_dict_new(); pn_dict_set(_d610, pn_str("k"), pn_str("Program")); pn_dict_set(_d610, pn_str("stmts"), pv_stmts); _d610; });
  return pn_null();
}

static PVal pf_m4_parse_block(PVal pv_p) {
  if (pn_truthy(pn_bool(!pn_truthy(pf_m4_expect_op(pv_p, pn_str("{"), pn_str("E202"), pn_str("blocks start with '{'")))))) {
    return pn_list_new();
  }
  PVal pv_stmts = pn_list_new();
  (void)(pf_m4_skip_newlines(pv_p));
  while (pn_truthy(({ PVal _a611 = ({ PVal _l612 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r612 = pn_str("EOF"); pn_bool(!pn_eq(_l612, _r612)); }); pn_truthy(_a611) ? (pn_bool(!pn_truthy(({ PVal _a613 = ({ PVal _l614 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r614 = pn_str("OP"); pn_bool(pn_eq(_l614, _r614)); }); pn_truthy(_a613) ? (({ PVal _l615 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r615 = pn_str("}"); pn_bool(pn_eq(_l615, _r615)); })) : _a613; })))) : _a611; }))) {
    PVal pv_before = pn_get(pv_p, pn_str("pos"));
    PVal pv_stmt = pf_m4_parse_stmt(pv_p);
    if (pn_truthy(({ PVal _l616 = pv_stmt; PVal _r616 = pn_null(); pn_bool(!pn_eq(_l616, _r616)); }))) {
      (void)(pn_list_push(pv_stmts, pv_stmt));
    }
    if (pn_truthy(({ PVal _l617 = pn_get(pv_p, pn_str("pos")); PVal _r617 = pv_before; pn_bool(pn_eq(_l617, _r617)); }))) {
      (void)(pf_m4_advance(pv_p));
    }
    (void)(pf_m4_skip_newlines(pv_p));
  }
  (void)(pf_m4_expect_op(pv_p, pn_str("}"), pn_str("E202"), pn_str("add matching '}'")));
  return pv_stmts;
  return pn_null();
}

static PVal pf_m4_parse_stmt(PVal pv_p) {
  (void)(pf_m4_skip_newlines(pv_p));
  PVal pv_t = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _l618 = pn_get(pv_t, pn_str("kind")); PVal _r618 = pn_str("KW"); pn_bool(pn_eq(_l618, _r618)); }))) {
    if (pn_truthy(({ PVal _l619 = pn_get(pv_t, pn_str("value")); PVal _r619 = pn_str("export"); pn_bool(pn_eq(_l619, _r619)); }))) {
      (void)(pf_m4_advance(pv_p));
      return pf_m4_parse_stmt(pv_p);
    }
    if (pn_truthy(({ PVal _o620 = ({ PVal _o621 = ({ PVal _l622 = pn_get(pv_t, pn_str("value")); PVal _r622 = pn_str("let"); pn_bool(pn_eq(_l622, _r622)); }); pn_truthy(_o621) ? _o621 : (({ PVal _l623 = pn_get(pv_t, pn_str("value")); PVal _r623 = pn_str("var"); pn_bool(pn_eq(_l623, _r623)); })); }); pn_truthy(_o620) ? _o620 : (({ PVal _l624 = pn_get(pv_t, pn_str("value")); PVal _r624 = pn_str("const"); pn_bool(pn_eq(_l624, _r624)); })); }))) {
      PVal pv_kw = pn_get(pf_m4_advance(pv_p), pn_str("value"));
      PVal pv_nt = pf_m4_peek(pv_p);
      if (pn_truthy(({ PVal _l625 = pn_get(pv_nt, pn_str("kind")); PVal _r625 = pn_str("IDENT"); pn_bool(!pn_eq(_l625, _r625)); }))) {
        (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l626 = ({ PVal _l627 = pn_str("expected variable name after '"); PVal _r627 = pv_kw; pn_add(_l627, _r627); }); PVal _r626 = pn_str("'"); pn_add(_l626, _r626); }), pn_get(pv_nt, pn_str("line")), pn_get(pv_nt, pn_str("col")), pn_str("provide an identifier")));
        return pn_null();
      }
      PVal pv_name = pn_get(pf_m4_advance(pv_p), pn_str("value"));
      PVal pv_ty = pn_str("");
      if (pn_truthy(pf_m4_match_op(pv_p, pn_str(":")))) {
        pv_ty = pf_m4_parse_type(pv_p);
      }
      (void)(pf_m4_expect_op(pv_p, pn_str("="), pn_str("E201"), pn_str("initialize variable with '= <expr>'")));
      PVal pv_val = pf_m4_parse_expr(pv_p);
      return ({ PVal _d628 = pn_dict_new(); pn_dict_set(_d628, pn_str("k"), pn_str("Let")); pn_dict_set(_d628, pn_str("mutable"), ({ PVal _l629 = pv_kw; PVal _r629 = pn_str("var"); pn_bool(pn_eq(_l629, _r629)); })); pn_dict_set(_d628, pn_str("name"), pv_name); pn_dict_set(_d628, pn_str("ty"), pv_ty); pn_dict_set(_d628, pn_str("val"), pv_val); pn_dict_set(_d628, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d628, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d628; });
    }
    if (pn_truthy(({ PVal _l630 = pn_get(pv_t, pn_str("value")); PVal _r630 = pn_str("fn"); pn_bool(pn_eq(_l630, _r630)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_nt = pf_m4_peek(pv_p);
      if (pn_truthy(({ PVal _l631 = pn_get(pv_nt, pn_str("kind")); PVal _r631 = pn_str("IDENT"); pn_bool(!pn_eq(_l631, _r631)); }))) {
        (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected function name after 'fn'"), pn_get(pv_nt, pn_str("line")), pn_get(pv_nt, pn_str("col")), pn_str("give the function a name")));
        return pn_null();
      }
      PVal pv_name = pn_get(pf_m4_advance(pv_p), pn_str("value"));
      (void)(pf_m4_expect_op(pv_p, pn_str("("), pn_str("E202"), pn_str("add parameter list '(...)'")));
      PVal pv_params = pn_list_new();
      while (pn_truthy(({ PVal _a632 = ({ PVal _l633 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r633 = pn_str("EOF"); pn_bool(!pn_eq(_l633, _r633)); }); pn_truthy(_a632) ? (pn_bool(!pn_truthy(({ PVal _a634 = ({ PVal _l635 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r635 = pn_str("OP"); pn_bool(pn_eq(_l635, _r635)); }); pn_truthy(_a634) ? (({ PVal _l636 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r636 = pn_str(")"); pn_bool(pn_eq(_l636, _r636)); })) : _a634; })))) : _a632; }))) {
        PVal pv_pt = pf_m4_peek(pv_p);
        if (pn_truthy(({ PVal _l637 = pn_get(pv_pt, pn_str("kind")); PVal _r637 = pn_str("IDENT"); pn_bool(!pn_eq(_l637, _r637)); }))) {
          (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l638 = ({ PVal _l639 = pn_str("expected parameter name, found '"); PVal _r639 = pn_get(pv_pt, pn_str("value")); pn_add(_l639, _r639); }); PVal _r638 = pn_str("'"); pn_add(_l638, _r638); }), pn_get(pv_pt, pn_str("line")), pn_get(pv_pt, pn_str("col")), pn_str("use an identifier")));
          (void)(pf_m4_advance(pv_p));
          break;
        }
        PVal pv_pname = pn_get(pf_m4_advance(pv_p), pn_str("value"));
        PVal pv_pty = pn_str("any");
        if (pn_truthy(pf_m4_match_op(pv_p, pn_str(":")))) {
          pv_pty = pf_m4_parse_type(pv_p);
        }
        (void)(pn_list_push(pv_params, ({ PVal _d640 = pn_dict_new(); pn_dict_set(_d640, pn_str("name"), pv_pname); pn_dict_set(_d640, pn_str("ty"), pv_pty); pn_dict_set(_d640, pn_str("line"), pn_get(pv_pt, pn_str("line"))); pn_dict_set(_d640, pn_str("col"), pn_get(pv_pt, pn_str("col"))); _d640; })));
        if (pn_truthy(pn_bool(!pn_truthy(pf_m4_match_op(pv_p, pn_str(",")))))) {
          break;
        }
      }
      (void)(pf_m4_expect_op(pv_p, pn_str(")"), pn_str("E202"), pn_str("close parameter list with ')'")));
      PVal pv_ret = pn_str("any");
      if (pn_truthy(pf_m4_match_op(pv_p, pn_str("->")))) {
        pv_ret = pf_m4_parse_type(pv_p);
      }
      PVal pv_body = pf_m4_parse_block(pv_p);
      return ({ PVal _d641 = pn_dict_new(); pn_dict_set(_d641, pn_str("k"), pn_str("Fn")); pn_dict_set(_d641, pn_str("name"), pv_name); pn_dict_set(_d641, pn_str("params"), pv_params); pn_dict_set(_d641, pn_str("ret"), pv_ret); pn_dict_set(_d641, pn_str("body"), pv_body); pn_dict_set(_d641, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d641, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d641; });
    }
    if (pn_truthy(({ PVal _l642 = pn_get(pv_t, pn_str("value")); PVal _r642 = pn_str("struct"); pn_bool(pn_eq(_l642, _r642)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_nt = pf_m4_peek(pv_p);
      if (pn_truthy(({ PVal _l643 = pn_get(pv_nt, pn_str("kind")); PVal _r643 = pn_str("IDENT"); pn_bool(!pn_eq(_l643, _r643)); }))) {
        (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected struct name"), pn_get(pv_nt, pn_str("line")), pn_get(pv_nt, pn_str("col")), pn_str("give the struct a name")));
        return pn_null();
      }
      PVal pv_sname = pn_get(pf_m4_advance(pv_p), pn_str("value"));
      (void)(pf_m4_expect_op(pv_p, pn_str("{"), pn_str("E202"), pn_str("open struct body with '{'")));
      PVal pv_fields = pn_list_new();
      (void)(pf_m4_skip_newlines(pv_p));
      while (pn_truthy(({ PVal _a644 = ({ PVal _l645 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r645 = pn_str("EOF"); pn_bool(!pn_eq(_l645, _r645)); }); pn_truthy(_a644) ? (pn_bool(!pn_truthy(({ PVal _a646 = ({ PVal _l647 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r647 = pn_str("OP"); pn_bool(pn_eq(_l647, _r647)); }); pn_truthy(_a646) ? (({ PVal _l648 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r648 = pn_str("}"); pn_bool(pn_eq(_l648, _r648)); })) : _a646; })))) : _a644; }))) {
        PVal pv_ft = pf_m4_peek(pv_p);
        if (pn_truthy(({ PVal _l649 = pn_get(pv_ft, pn_str("kind")); PVal _r649 = pn_str("IDENT"); pn_bool(!pn_eq(_l649, _r649)); }))) {
          (void)(pf_m4_advance(pv_p));
          (void)(pf_m4_skip_newlines(pv_p));
          continue;
        }
        PVal pv_fname = pn_get(pf_m4_advance(pv_p), pn_str("value"));
        PVal pv_fty = pn_str("any");
        if (pn_truthy(pf_m4_match_op(pv_p, pn_str(":")))) {
          pv_fty = pf_m4_parse_type(pv_p);
        }
        (void)(pn_list_push(pv_fields, ({ PVal _d650 = pn_dict_new(); pn_dict_set(_d650, pn_str("name"), pv_fname); pn_dict_set(_d650, pn_str("ty"), pv_fty); pn_dict_set(_d650, pn_str("line"), pn_get(pv_ft, pn_str("line"))); pn_dict_set(_d650, pn_str("col"), pn_get(pv_ft, pn_str("col"))); _d650; })));
        (void)(pf_m4_match_op(pv_p, pn_str(",")));
        (void)(pf_m4_skip_newlines(pv_p));
      }
      (void)(pf_m4_expect_op(pv_p, pn_str("}"), pn_str("E202"), pn_str("close struct body with '}'")));
      return ({ PVal _d651 = pn_dict_new(); pn_dict_set(_d651, pn_str("k"), pn_str("Struct")); pn_dict_set(_d651, pn_str("name"), pv_sname); pn_dict_set(_d651, pn_str("fields"), pv_fields); pn_dict_set(_d651, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d651, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d651; });
    }
    if (pn_truthy(({ PVal _l652 = pn_get(pv_t, pn_str("value")); PVal _r652 = pn_str("return"); pn_bool(pn_eq(_l652, _r652)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_nxt = pf_m4_peek(pv_p);
      PVal pv_val = pn_null();
      if (pn_truthy(({ PVal _a653 = ({ PVal _a654 = ({ PVal _l655 = pn_get(pv_nxt, pn_str("kind")); PVal _r655 = pn_str("NEWLINE"); pn_bool(!pn_eq(_l655, _r655)); }); pn_truthy(_a654) ? (({ PVal _l656 = pn_get(pv_nxt, pn_str("kind")); PVal _r656 = pn_str("EOF"); pn_bool(!pn_eq(_l656, _r656)); })) : _a654; }); pn_truthy(_a653) ? (pn_bool(!pn_truthy(({ PVal _a657 = ({ PVal _l658 = pn_get(pv_nxt, pn_str("kind")); PVal _r658 = pn_str("OP"); pn_bool(pn_eq(_l658, _r658)); }); pn_truthy(_a657) ? (({ PVal _o659 = ({ PVal _l660 = pn_get(pv_nxt, pn_str("value")); PVal _r660 = pn_str("}"); pn_bool(pn_eq(_l660, _r660)); }); pn_truthy(_o659) ? _o659 : (({ PVal _l661 = pn_get(pv_nxt, pn_str("value")); PVal _r661 = pn_str(";"); pn_bool(pn_eq(_l661, _r661)); })); })) : _a657; })))) : _a653; }))) {
        pv_val = pf_m4_parse_expr(pv_p);
      }
      return ({ PVal _d662 = pn_dict_new(); pn_dict_set(_d662, pn_str("k"), pn_str("Return")); pn_dict_set(_d662, pn_str("val"), pv_val); pn_dict_set(_d662, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d662, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d662; });
    }
    if (pn_truthy(({ PVal _l663 = pn_get(pv_t, pn_str("value")); PVal _r663 = pn_str("break"); pn_bool(pn_eq(_l663, _r663)); }))) {
      (void)(pf_m4_advance(pv_p));
      return ({ PVal _d664 = pn_dict_new(); pn_dict_set(_d664, pn_str("k"), pn_str("Break")); pn_dict_set(_d664, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d664, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d664; });
    }
    if (pn_truthy(({ PVal _l665 = pn_get(pv_t, pn_str("value")); PVal _r665 = pn_str("continue"); pn_bool(pn_eq(_l665, _r665)); }))) {
      (void)(pf_m4_advance(pv_p));
      return ({ PVal _d666 = pn_dict_new(); pn_dict_set(_d666, pn_str("k"), pn_str("Continue")); pn_dict_set(_d666, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d666, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d666; });
    }
    if (pn_truthy(({ PVal _l667 = pn_get(pv_t, pn_str("value")); PVal _r667 = pn_str("if"); pn_bool(pn_eq(_l667, _r667)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_cond = pf_m4_parse_expr(pv_p);
      PVal pv_then_body = pf_m4_parse_block(pv_p);
      PVal pv_else_body = pn_list_new();
      (void)(pf_m4_skip_newlines(pv_p));
      if (pn_truthy(pf_m4_match_kw(pv_p, pn_str("else")))) {
        if (pn_truthy(({ PVal _a668 = ({ PVal _l669 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r669 = pn_str("KW"); pn_bool(pn_eq(_l669, _r669)); }); pn_truthy(_a668) ? (({ PVal _l670 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r670 = pn_str("if"); pn_bool(pn_eq(_l670, _r670)); })) : _a668; }))) {
          PVal pv_elif_stmt = pf_m4_parse_stmt(pv_p);
          if (pn_truthy(({ PVal _l671 = pv_elif_stmt; PVal _r671 = pn_null(); pn_bool(!pn_eq(_l671, _r671)); }))) {
            (void)(pn_list_push(pv_else_body, pv_elif_stmt));
          }
        } else {
          pv_else_body = pf_m4_parse_block(pv_p);
        }
      }
      return ({ PVal _d672 = pn_dict_new(); pn_dict_set(_d672, pn_str("k"), pn_str("If")); pn_dict_set(_d672, pn_str("cond"), pv_cond); pn_dict_set(_d672, pn_str("then"), pv_then_body); pn_dict_set(_d672, pn_str("else"), pv_else_body); pn_dict_set(_d672, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d672, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d672; });
    }
    if (pn_truthy(({ PVal _l673 = pn_get(pv_t, pn_str("value")); PVal _r673 = pn_str("while"); pn_bool(pn_eq(_l673, _r673)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_cond = pf_m4_parse_expr(pv_p);
      PVal pv_body = pf_m4_parse_block(pv_p);
      return ({ PVal _d674 = pn_dict_new(); pn_dict_set(_d674, pn_str("k"), pn_str("While")); pn_dict_set(_d674, pn_str("cond"), pv_cond); pn_dict_set(_d674, pn_str("body"), pv_body); pn_dict_set(_d674, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d674, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d674; });
    }
    if (pn_truthy(({ PVal _l675 = pn_get(pv_t, pn_str("value")); PVal _r675 = pn_str("for"); pn_bool(pn_eq(_l675, _r675)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_vt = pf_m4_peek(pv_p);
      if (pn_truthy(({ PVal _l676 = pn_get(pv_vt, pn_str("kind")); PVal _r676 = pn_str("IDENT"); pn_bool(!pn_eq(_l676, _r676)); }))) {
        (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected loop variable name"), pn_get(pv_vt, pn_str("line")), pn_get(pv_vt, pn_str("col")), pn_str("use 'for item in items { ... }'")));
        return pn_null();
      }
      PVal pv_vname = pn_get(pf_m4_advance(pv_p), pn_str("value"));
      if (pn_truthy(pn_bool(!pn_truthy(pf_m4_match_kw(pv_p, pn_str("in")))))) {
        PVal pv_it = pf_m4_peek(pv_p);
        (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected 'in' after loop variable"), pn_get(pv_it, pn_str("line")), pn_get(pv_it, pn_str("col")), ({ PVal _l677 = ({ PVal _l678 = pn_str("use 'for "); PVal _r678 = pv_vname; pn_add(_l678, _r678); }); PVal _r677 = pn_str(" in <iter> { ... }'"); pn_add(_l677, _r677); })));
      }
      PVal pv_iter_expr = pf_m4_parse_expr(pv_p);
      PVal pv_body = pf_m4_parse_block(pv_p);
      return ({ PVal _d679 = pn_dict_new(); pn_dict_set(_d679, pn_str("k"), pn_str("For")); pn_dict_set(_d679, pn_str("var"), pv_vname); pn_dict_set(_d679, pn_str("iter"), pv_iter_expr); pn_dict_set(_d679, pn_str("body"), pv_body); pn_dict_set(_d679, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d679, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d679; });
    }
    if (pn_truthy(({ PVal _l680 = pn_get(pv_t, pn_str("value")); PVal _r680 = pn_str("import"); pn_bool(pn_eq(_l680, _r680)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_names = pn_list_new();
      PVal pv_aliases = pn_dict_new();
      if (pn_truthy(pf_m4_match_op(pv_p, pn_str("{")))) {
        (void)(pf_m4_skip_newlines(pv_p));
        while (pn_truthy(({ PVal _a681 = ({ PVal _l682 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r682 = pn_str("EOF"); pn_bool(!pn_eq(_l682, _r682)); }); pn_truthy(_a681) ? (pn_bool(!pn_truthy(({ PVal _a683 = ({ PVal _l684 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r684 = pn_str("OP"); pn_bool(pn_eq(_l684, _r684)); }); pn_truthy(_a683) ? (({ PVal _l685 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r685 = pn_str("}"); pn_bool(pn_eq(_l685, _r685)); })) : _a683; })))) : _a681; }))) {
          PVal pv_it = pf_m4_peek(pv_p);
          if (pn_truthy(({ PVal _o686 = ({ PVal _l687 = pn_get(pv_it, pn_str("kind")); PVal _r687 = pn_str("IDENT"); pn_bool(pn_eq(_l687, _r687)); }); pn_truthy(_o686) ? _o686 : (({ PVal _l688 = pn_get(pv_it, pn_str("kind")); PVal _r688 = pn_str("KW"); pn_bool(pn_eq(_l688, _r688)); })); }))) {
            PVal pv_orig = pn_get(pf_m4_advance(pv_p), pn_str("value"));
            PVal pv_local_name = pv_orig;
            if (pn_truthy(({ PVal _a689 = ({ PVal _o690 = ({ PVal _l691 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r691 = pn_str("IDENT"); pn_bool(pn_eq(_l691, _r691)); }); pn_truthy(_o690) ? _o690 : (({ PVal _l692 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r692 = pn_str("KW"); pn_bool(pn_eq(_l692, _r692)); })); }); pn_truthy(_a689) ? (({ PVal _l693 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r693 = pn_str("as"); pn_bool(pn_eq(_l693, _r693)); })) : _a689; }))) {
              (void)(pf_m4_advance(pv_p));
              PVal pv_al = pf_m4_peek(pv_p);
              if (pn_truthy(({ PVal _o694 = ({ PVal _l695 = pn_get(pv_al, pn_str("kind")); PVal _r695 = pn_str("IDENT"); pn_bool(pn_eq(_l695, _r695)); }); pn_truthy(_o694) ? _o694 : (({ PVal _l696 = pn_get(pv_al, pn_str("kind")); PVal _r696 = pn_str("KW"); pn_bool(pn_eq(_l696, _r696)); })); }))) {
                pv_local_name = pn_get(pf_m4_advance(pv_p), pn_str("value"));
                if (pn_truthy(({ PVal _l697 = pv_local_name; PVal _r697 = pv_orig; pn_bool(!pn_eq(_l697, _r697)); }))) {
                  pn_set(pv_aliases, pv_local_name, pv_orig);
                }
              }
            }
            (void)(pn_list_push(pv_names, pv_local_name));
          } else {
            (void)(pf_m4_advance(pv_p));
          }
          (void)(pf_m4_skip_newlines(pv_p));
          if (pn_truthy(pn_bool(!pn_truthy(pf_m4_match_op(pv_p, pn_str(",")))))) {
            break;
          }
          (void)(pf_m4_skip_newlines(pv_p));
        }
        (void)(pf_m4_match_op(pv_p, pn_str("}")));
      }
      PVal pv_imp_path = pn_str("");
      while (pn_truthy(({ PVal _a698 = ({ PVal _l699 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r699 = pn_str("NEWLINE"); pn_bool(!pn_eq(_l699, _r699)); }); pn_truthy(_a698) ? (({ PVal _l700 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r700 = pn_str("EOF"); pn_bool(!pn_eq(_l700, _r700)); })) : _a698; }))) {
        PVal pv_pt = pf_m4_advance(pv_p);
        if (pn_truthy(({ PVal _a701 = ({ PVal _l702 = pn_get(pv_pt, pn_str("kind")); PVal _r702 = pn_str("STR"); pn_bool(pn_eq(_l702, _r702)); }); pn_truthy(_a701) ? (({ PVal _l703 = pv_imp_path; PVal _r703 = pn_str(""); pn_bool(pn_eq(_l703, _r703)); })) : _a701; }))) {
          pv_imp_path = pn_get(pv_pt, pn_str("value"));
        }
      }
      return ({ PVal _d704 = pn_dict_new(); pn_dict_set(_d704, pn_str("k"), pn_str("Import")); pn_dict_set(_d704, pn_str("names"), pv_names); pn_dict_set(_d704, pn_str("aliases"), pv_aliases); pn_dict_set(_d704, pn_str("path"), pv_imp_path); pn_dict_set(_d704, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d704, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d704; });
    }
    if (pn_truthy(({ PVal _l705 = pn_get(pv_t, pn_str("value")); PVal _r705 = pn_str("try"); pn_bool(pn_eq(_l705, _r705)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_try_body = pf_m4_parse_block(pv_p);
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_has_catch = pn_bool(0);
      PVal pv_err_name = pn_str("err");
      PVal pv_catch_body = pn_list_new();
      if (pn_truthy(pf_m4_match_kw(pv_p, pn_str("catch")))) {
        pv_has_catch = pn_bool(1);
        if (pn_truthy(({ PVal _l706 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r706 = pn_str("IDENT"); pn_bool(pn_eq(_l706, _r706)); }))) {
          pv_err_name = pn_get(pf_m4_advance(pv_p), pn_str("value"));
        }
        pv_catch_body = pf_m4_parse_block(pv_p);
      }
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_finally_body = pn_list_new();
      if (pn_truthy(pf_m4_match_kw(pv_p, pn_str("finally")))) {
        pv_finally_body = pf_m4_parse_block(pv_p);
      }
      return ({ PVal _d707 = pn_dict_new(); pn_dict_set(_d707, pn_str("k"), pn_str("Try")); pn_dict_set(_d707, pn_str("body"), pv_try_body); pn_dict_set(_d707, pn_str("has_catch"), pv_has_catch); pn_dict_set(_d707, pn_str("err"), pv_err_name); pn_dict_set(_d707, pn_str("catch"), pv_catch_body); pn_dict_set(_d707, pn_str("finally"), pv_finally_body); pn_dict_set(_d707, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d707, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d707; });
    }
    if (pn_truthy(({ PVal _l708 = pn_get(pv_t, pn_str("value")); PVal _r708 = pn_str("throw"); pn_bool(pn_eq(_l708, _r708)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_val = pf_m4_parse_expr(pv_p);
      return ({ PVal _d709 = pn_dict_new(); pn_dict_set(_d709, pn_str("k"), pn_str("Throw")); pn_dict_set(_d709, pn_str("val"), pv_val); pn_dict_set(_d709, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d709, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d709; });
    }
    if (pn_truthy(({ PVal _l710 = pn_get(pv_t, pn_str("value")); PVal _r710 = pn_str("assert"); pn_bool(pn_eq(_l710, _r710)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_val = pf_m4_parse_expr(pv_p);
      return ({ PVal _d711 = pn_dict_new(); pn_dict_set(_d711, pn_str("k"), pn_str("Assert")); pn_dict_set(_d711, pn_str("val"), pv_val); pn_dict_set(_d711, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d711, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d711; });
    }
    if (pn_truthy(({ PVal _l712 = pn_get(pv_t, pn_str("value")); PVal _r712 = pn_str("match"); pn_bool(pn_eq(_l712, _r712)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_subject = pf_m4_parse_expr(pv_p);
      (void)(pf_m4_skip_newlines(pv_p));
      (void)(pf_m4_expect_op(pv_p, pn_str("{"), pn_str("E202"), pn_str("open match block with '{'")));
      PVal pv_arms = pn_list_new();
      (void)(pf_m4_skip_newlines(pv_p));
      while (pn_truthy(({ PVal _a713 = ({ PVal _l714 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r714 = pn_str("EOF"); pn_bool(!pn_eq(_l714, _r714)); }); pn_truthy(_a713) ? (pn_bool(!pn_truthy(({ PVal _a715 = ({ PVal _l716 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r716 = pn_str("OP"); pn_bool(pn_eq(_l716, _r716)); }); pn_truthy(_a715) ? (({ PVal _l717 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r717 = pn_str("}"); pn_bool(pn_eq(_l717, _r717)); })) : _a715; })))) : _a713; }))) {
        PVal pv_is_wild = pn_bool(0);
        PVal pv_pats = pn_list_new();
        if (pn_truthy(({ PVal _a718 = ({ PVal _l719 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r719 = pn_str("IDENT"); pn_bool(pn_eq(_l719, _r719)); }); pn_truthy(_a718) ? (({ PVal _l720 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r720 = pn_str("_"); pn_bool(pn_eq(_l720, _r720)); })) : _a718; }))) {
          (void)(pf_m4_advance(pv_p));
          pv_is_wild = pn_bool(1);
        } else {
          while (pn_truthy(pn_bool(1))) {
            (void)(pn_list_push(pv_pats, pf_m4_parse_expr(pv_p)));
            if (pn_truthy(pn_bool(!pn_truthy(pf_m4_match_op(pv_p, pn_str(",")))))) {
              break;
            }
            (void)(pf_m4_skip_newlines(pv_p));
          }
        }
        (void)(pf_m4_skip_newlines(pv_p));
        PVal pv_body = pn_list_new();
        if (pn_truthy(pf_m4_match_op(pv_p, pn_str("=>")))) {
          (void)(pf_m4_skip_newlines(pv_p));
          PVal pv_arm_stmt = pf_m4_parse_stmt(pv_p);
          if (pn_truthy(({ PVal _l721 = pv_arm_stmt; PVal _r721 = pn_null(); pn_bool(!pn_eq(_l721, _r721)); }))) {
            (void)(pn_list_push(pv_body, pv_arm_stmt));
          }
        } else {
          pv_body = pf_m4_parse_block(pv_p);
        }
        (void)(pn_list_push(pv_arms, ({ PVal _d722 = pn_dict_new(); pn_dict_set(_d722, pn_str("wild"), pv_is_wild); pn_dict_set(_d722, pn_str("pats"), pv_pats); pn_dict_set(_d722, pn_str("body"), pv_body); _d722; })));
        (void)(pf_m4_skip_newlines(pv_p));
        (void)(pf_m4_match_op(pv_p, pn_str(",")));
        (void)(pf_m4_skip_newlines(pv_p));
      }
      (void)(pf_m4_expect_op(pv_p, pn_str("}"), pn_str("E202"), pn_str("close match block with '}'")));
      return ({ PVal _d723 = pn_dict_new(); pn_dict_set(_d723, pn_str("k"), pn_str("Match")); pn_dict_set(_d723, pn_str("subject"), pv_subject); pn_dict_set(_d723, pn_str("arms"), pv_arms); pn_dict_set(_d723, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d723, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d723; });
    }
  }
  PVal pv_expr = pf_m4_parse_expr(pv_p);
  PVal pv_nt = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _a724 = ({ PVal _l725 = pn_get(pv_nt, pn_str("kind")); PVal _r725 = pn_str("OP"); pn_bool(pn_eq(_l725, _r725)); }); pn_truthy(_a724) ? (({ PVal _o726 = ({ PVal _l727 = pn_get(pv_nt, pn_str("value")); PVal _r727 = pn_str("++"); pn_bool(pn_eq(_l727, _r727)); }); pn_truthy(_o726) ? _o726 : (({ PVal _l728 = pn_get(pv_nt, pn_str("value")); PVal _r728 = pn_str("--"); pn_bool(pn_eq(_l728, _r728)); })); })) : _a724; }))) {
    PVal pv_inc_op = pn_get(pf_m4_advance(pv_p), pn_str("value"));
    if (pn_truthy(({ PVal _a729 = ({ PVal _a730 = ({ PVal _l731 = pn_get(pv_expr, pn_str("k")); PVal _r731 = pn_str("Ident"); pn_bool(!pn_eq(_l731, _r731)); }); pn_truthy(_a730) ? (({ PVal _l732 = pn_get(pv_expr, pn_str("k")); PVal _r732 = pn_str("Index"); pn_bool(!pn_eq(_l732, _r732)); })) : _a730; }); pn_truthy(_a729) ? (({ PVal _l733 = pn_get(pv_expr, pn_str("k")); PVal _r733 = pn_str("Field"); pn_bool(!pn_eq(_l733, _r733)); })) : _a729; }))) {
      (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E203"), ({ PVal _l734 = ({ PVal _l735 = pn_str("invalid target for '"); PVal _r735 = pv_inc_op; pn_add(_l735, _r735); }); PVal _r734 = pn_str("'"); pn_add(_l734, _r734); }), pn_get(pv_expr, pn_str("line")), pn_get(pv_expr, pn_str("col")), pn_str("use on a variable, index, or field")));
      return pn_null();
    }
    PVal pv_aop = pn_str("+=");
    if (pn_truthy(({ PVal _l736 = pv_inc_op; PVal _r736 = pn_str("--"); pn_bool(pn_eq(_l736, _r736)); }))) {
      pv_aop = pn_str("-=");
    }
    return ({ PVal _d737 = pn_dict_new(); pn_dict_set(_d737, pn_str("k"), pn_str("Assign")); pn_dict_set(_d737, pn_str("op"), pv_aop); pn_dict_set(_d737, pn_str("target"), pv_expr); pn_dict_set(_d737, pn_str("val"), ({ PVal _d738 = pn_dict_new(); pn_dict_set(_d738, pn_str("k"), pn_str("Int")); pn_dict_set(_d738, pn_str("v"), pn_int(1LL)); pn_dict_set(_d738, pn_str("line"), pn_get(pv_nt, pn_str("line"))); pn_dict_set(_d738, pn_str("col"), pn_get(pv_nt, pn_str("col"))); _d738; })); pn_dict_set(_d737, pn_str("line"), pn_get(pv_nt, pn_str("line"))); pn_dict_set(_d737, pn_str("col"), pn_get(pv_nt, pn_str("col"))); _d737; });
  }
  if (pn_truthy(({ PVal _a739 = ({ PVal _l740 = pn_get(pv_nt, pn_str("kind")); PVal _r740 = pn_str("OP"); pn_bool(pn_eq(_l740, _r740)); }); pn_truthy(_a739) ? (({ PVal _o741 = ({ PVal _o742 = ({ PVal _o743 = ({ PVal _o744 = ({ PVal _l745 = pn_get(pv_nt, pn_str("value")); PVal _r745 = pn_str("="); pn_bool(pn_eq(_l745, _r745)); }); pn_truthy(_o744) ? _o744 : (({ PVal _l746 = pn_get(pv_nt, pn_str("value")); PVal _r746 = pn_str("+="); pn_bool(pn_eq(_l746, _r746)); })); }); pn_truthy(_o743) ? _o743 : (({ PVal _l747 = pn_get(pv_nt, pn_str("value")); PVal _r747 = pn_str("-="); pn_bool(pn_eq(_l747, _r747)); })); }); pn_truthy(_o742) ? _o742 : (({ PVal _l748 = pn_get(pv_nt, pn_str("value")); PVal _r748 = pn_str("*="); pn_bool(pn_eq(_l748, _r748)); })); }); pn_truthy(_o741) ? _o741 : (({ PVal _l749 = pn_get(pv_nt, pn_str("value")); PVal _r749 = pn_str("/="); pn_bool(pn_eq(_l749, _r749)); })); })) : _a739; }))) {
    PVal pv_op = pn_get(pf_m4_advance(pv_p), pn_str("value"));
    PVal pv_rhs = pf_m4_parse_expr(pv_p);
    if (pn_truthy(({ PVal _a750 = ({ PVal _a751 = ({ PVal _l752 = pn_get(pv_expr, pn_str("k")); PVal _r752 = pn_str("Ident"); pn_bool(!pn_eq(_l752, _r752)); }); pn_truthy(_a751) ? (({ PVal _l753 = pn_get(pv_expr, pn_str("k")); PVal _r753 = pn_str("Index"); pn_bool(!pn_eq(_l753, _r753)); })) : _a751; }); pn_truthy(_a750) ? (({ PVal _l754 = pn_get(pv_expr, pn_str("k")); PVal _r754 = pn_str("Field"); pn_bool(!pn_eq(_l754, _r754)); })) : _a750; }))) {
      (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E203"), pn_str("invalid assignment target"), pn_get(pv_expr, pn_str("line")), pn_get(pv_expr, pn_str("col")), pn_str("assign to a variable, index, or field")));
      return pn_null();
    }
    return ({ PVal _d755 = pn_dict_new(); pn_dict_set(_d755, pn_str("k"), pn_str("Assign")); pn_dict_set(_d755, pn_str("op"), pv_op); pn_dict_set(_d755, pn_str("target"), pv_expr); pn_dict_set(_d755, pn_str("val"), pv_rhs); pn_dict_set(_d755, pn_str("line"), pn_get(pv_nt, pn_str("line"))); pn_dict_set(_d755, pn_str("col"), pn_get(pv_nt, pn_str("col"))); _d755; });
  }
  return ({ PVal _d756 = pn_dict_new(); pn_dict_set(_d756, pn_str("k"), pn_str("ExprStmt")); pn_dict_set(_d756, pn_str("expr"), pv_expr); pn_dict_set(_d756, pn_str("line"), pn_get(pv_expr, pn_str("line"))); pn_dict_set(_d756, pn_str("col"), pn_get(pv_expr, pn_str("col"))); _d756; });
  return pn_null();
}

static PVal pf_m4_parse_expr(PVal pv_p) {
  return pf_m4_parse_or(pv_p);
  return pn_null();
}

static PVal pf_m4_parse_or(PVal pv_p) {
  PVal pv_left = pf_m4_parse_and(pv_p);
  while (pn_truthy(pn_bool(1))) {
    PVal pv_nxt = pf_m4_peek_nonl(pv_p);
    if (pn_truthy(({ PVal _o757 = ({ PVal _a758 = ({ PVal _l759 = pn_get(pv_nxt, pn_str("kind")); PVal _r759 = pn_str("KW"); pn_bool(pn_eq(_l759, _r759)); }); pn_truthy(_a758) ? (({ PVal _l760 = pn_get(pv_nxt, pn_str("value")); PVal _r760 = pn_str("or"); pn_bool(pn_eq(_l760, _r760)); })) : _a758; }); pn_truthy(_o757) ? _o757 : (({ PVal _a761 = ({ PVal _l762 = pn_get(pv_nxt, pn_str("kind")); PVal _r762 = pn_str("OP"); pn_bool(pn_eq(_l762, _r762)); }); pn_truthy(_a761) ? (({ PVal _l763 = pn_get(pv_nxt, pn_str("value")); PVal _r763 = pn_str("||"); pn_bool(pn_eq(_l763, _r763)); })) : _a761; })); }))) {
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_op = pf_m4_advance(pv_p);
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_right = pf_m4_parse_and(pv_p);
      pv_left = ({ PVal _d764 = pn_dict_new(); pn_dict_set(_d764, pn_str("k"), pn_str("Bin")); pn_dict_set(_d764, pn_str("op"), pn_str("or")); pn_dict_set(_d764, pn_str("l"), pv_left); pn_dict_set(_d764, pn_str("r"), pv_right); pn_dict_set(_d764, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d764, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d764; });
    } else {
      break;
    }
  }
  return pv_left;
  return pn_null();
}

static PVal pf_m4_parse_and(PVal pv_p) {
  PVal pv_left = pf_m4_parse_eq(pv_p);
  while (pn_truthy(pn_bool(1))) {
    PVal pv_nxt = pf_m4_peek_nonl(pv_p);
    if (pn_truthy(({ PVal _o765 = ({ PVal _a766 = ({ PVal _l767 = pn_get(pv_nxt, pn_str("kind")); PVal _r767 = pn_str("KW"); pn_bool(pn_eq(_l767, _r767)); }); pn_truthy(_a766) ? (({ PVal _l768 = pn_get(pv_nxt, pn_str("value")); PVal _r768 = pn_str("and"); pn_bool(pn_eq(_l768, _r768)); })) : _a766; }); pn_truthy(_o765) ? _o765 : (({ PVal _a769 = ({ PVal _l770 = pn_get(pv_nxt, pn_str("kind")); PVal _r770 = pn_str("OP"); pn_bool(pn_eq(_l770, _r770)); }); pn_truthy(_a769) ? (({ PVal _l771 = pn_get(pv_nxt, pn_str("value")); PVal _r771 = pn_str("&&"); pn_bool(pn_eq(_l771, _r771)); })) : _a769; })); }))) {
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_op = pf_m4_advance(pv_p);
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_right = pf_m4_parse_eq(pv_p);
      pv_left = ({ PVal _d772 = pn_dict_new(); pn_dict_set(_d772, pn_str("k"), pn_str("Bin")); pn_dict_set(_d772, pn_str("op"), pn_str("and")); pn_dict_set(_d772, pn_str("l"), pv_left); pn_dict_set(_d772, pn_str("r"), pv_right); pn_dict_set(_d772, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d772, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d772; });
    } else {
      break;
    }
  }
  return pv_left;
  return pn_null();
}

static PVal pf_m4_parse_eq(PVal pv_p) {
  PVal pv_left = pf_m4_parse_cmp(pv_p);
  while (pn_truthy(({ PVal _a773 = ({ PVal _l774 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r774 = pn_str("OP"); pn_bool(pn_eq(_l774, _r774)); }); pn_truthy(_a773) ? (({ PVal _o775 = ({ PVal _l776 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r776 = pn_str("=="); pn_bool(pn_eq(_l776, _r776)); }); pn_truthy(_o775) ? _o775 : (({ PVal _l777 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r777 = pn_str("!="); pn_bool(pn_eq(_l777, _r777)); })); })) : _a773; }))) {
    PVal pv_op = pf_m4_advance(pv_p);
    PVal pv_right = pf_m4_parse_cmp(pv_p);
    pv_left = ({ PVal _d778 = pn_dict_new(); pn_dict_set(_d778, pn_str("k"), pn_str("Bin")); pn_dict_set(_d778, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d778, pn_str("l"), pv_left); pn_dict_set(_d778, pn_str("r"), pv_right); pn_dict_set(_d778, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d778, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d778; });
  }
  return pv_left;
  return pn_null();
}

static PVal pf_m4_parse_cmp(PVal pv_p) {
  PVal pv_left = pf_m4_parse_add(pv_p);
  while (pn_truthy(pn_bool(1))) {
    PVal pv_tok = pf_m4_peek(pv_p);
    if (pn_truthy(({ PVal _a779 = ({ PVal _l780 = pn_get(pv_tok, pn_str("kind")); PVal _r780 = pn_str("OP"); pn_bool(pn_eq(_l780, _r780)); }); pn_truthy(_a779) ? (({ PVal _o781 = ({ PVal _o782 = ({ PVal _o783 = ({ PVal _l784 = pn_get(pv_tok, pn_str("value")); PVal _r784 = pn_str("<"); pn_bool(pn_eq(_l784, _r784)); }); pn_truthy(_o783) ? _o783 : (({ PVal _l785 = pn_get(pv_tok, pn_str("value")); PVal _r785 = pn_str("<="); pn_bool(pn_eq(_l785, _r785)); })); }); pn_truthy(_o782) ? _o782 : (({ PVal _l786 = pn_get(pv_tok, pn_str("value")); PVal _r786 = pn_str(">"); pn_bool(pn_eq(_l786, _r786)); })); }); pn_truthy(_o781) ? _o781 : (({ PVal _l787 = pn_get(pv_tok, pn_str("value")); PVal _r787 = pn_str(">="); pn_bool(pn_eq(_l787, _r787)); })); })) : _a779; }))) {
      PVal pv_op = pf_m4_advance(pv_p);
      PVal pv_right = pf_m4_parse_add(pv_p);
      pv_left = ({ PVal _d788 = pn_dict_new(); pn_dict_set(_d788, pn_str("k"), pn_str("Bin")); pn_dict_set(_d788, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d788, pn_str("l"), pv_left); pn_dict_set(_d788, pn_str("r"), pv_right); pn_dict_set(_d788, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d788, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d788; });
    } else {
      if (pn_truthy(({ PVal _a789 = ({ PVal _l790 = pn_get(pv_tok, pn_str("kind")); PVal _r790 = pn_str("KW"); pn_bool(pn_eq(_l790, _r790)); }); pn_truthy(_a789) ? (({ PVal _l791 = pn_get(pv_tok, pn_str("value")); PVal _r791 = pn_str("in"); pn_bool(pn_eq(_l791, _r791)); })) : _a789; }))) {
        PVal pv_op = pf_m4_advance(pv_p);
        PVal pv_right = pf_m4_parse_add(pv_p);
        pv_left = ({ PVal _d792 = pn_dict_new(); pn_dict_set(_d792, pn_str("k"), pn_str("Bin")); pn_dict_set(_d792, pn_str("op"), pn_str("in")); pn_dict_set(_d792, pn_str("l"), pv_left); pn_dict_set(_d792, pn_str("r"), pv_right); pn_dict_set(_d792, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d792, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d792; });
      } else {
        if (pn_truthy(({ PVal _a793 = ({ PVal _a794 = ({ PVal _a795 = ({ PVal _a796 = ({ PVal _l797 = pn_get(pv_tok, pn_str("kind")); PVal _r797 = pn_str("KW"); pn_bool(pn_eq(_l797, _r797)); }); pn_truthy(_a796) ? (({ PVal _l798 = pn_get(pv_tok, pn_str("value")); PVal _r798 = pn_str("not"); pn_bool(pn_eq(_l798, _r798)); })) : _a796; }); pn_truthy(_a795) ? (({ PVal _l799 = ({ PVal _l800 = pn_get(pv_p, pn_str("pos")); PVal _r800 = pn_int(1LL); pn_add(_l800, _r800); }); PVal _r799 = pn_len(pn_get(pv_p, pn_str("tokens"))); pn_bool(pn_cmp(_l799, _r799) < 0); })) : _a795; }); pn_truthy(_a794) ? (({ PVal _l801 = pn_get(pn_get(pn_get(pv_p, pn_str("tokens")), ({ PVal _l802 = pn_get(pv_p, pn_str("pos")); PVal _r802 = pn_int(1LL); pn_add(_l802, _r802); })), pn_str("kind")); PVal _r801 = pn_str("KW"); pn_bool(pn_eq(_l801, _r801)); })) : _a794; }); pn_truthy(_a793) ? (({ PVal _l803 = pn_get(pn_get(pn_get(pv_p, pn_str("tokens")), ({ PVal _l804 = pn_get(pv_p, pn_str("pos")); PVal _r804 = pn_int(1LL); pn_add(_l804, _r804); })), pn_str("value")); PVal _r803 = pn_str("in"); pn_bool(pn_eq(_l803, _r803)); })) : _a793; }))) {
          PVal pv_op = pf_m4_advance(pv_p);
          (void)(pf_m4_advance(pv_p));
          PVal pv_right = pf_m4_parse_add(pv_p);
          pv_left = ({ PVal _d805 = pn_dict_new(); pn_dict_set(_d805, pn_str("k"), pn_str("Bin")); pn_dict_set(_d805, pn_str("op"), pn_str("not_in")); pn_dict_set(_d805, pn_str("l"), pv_left); pn_dict_set(_d805, pn_str("r"), pv_right); pn_dict_set(_d805, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d805, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d805; });
        } else {
          break;
        }
      }
    }
  }
  return pv_left;
  return pn_null();
}

static PVal pf_m4_parse_add(PVal pv_p) {
  PVal pv_left = pf_m4_parse_mul(pv_p);
  while (pn_truthy(pn_bool(1))) {
    PVal pv_nxt = pf_m4_peek_nonl(pv_p);
    if (pn_truthy(({ PVal _a806 = ({ PVal _l807 = pn_get(pv_nxt, pn_str("kind")); PVal _r807 = pn_str("OP"); pn_bool(pn_eq(_l807, _r807)); }); pn_truthy(_a806) ? (({ PVal _o808 = ({ PVal _l809 = pn_get(pv_nxt, pn_str("value")); PVal _r809 = pn_str("+"); pn_bool(pn_eq(_l809, _r809)); }); pn_truthy(_o808) ? _o808 : (({ PVal _l810 = pn_get(pv_nxt, pn_str("value")); PVal _r810 = pn_str("-"); pn_bool(pn_eq(_l810, _r810)); })); })) : _a806; }))) {
      if (pn_truthy(({ PVal _a811 = ({ PVal _l812 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r812 = pn_str("NEWLINE"); pn_bool(pn_eq(_l812, _r812)); }); pn_truthy(_a811) ? (({ PVal _l813 = pn_get(pv_nxt, pn_str("value")); PVal _r813 = pn_str("-"); pn_bool(pn_eq(_l813, _r813)); })) : _a811; }))) {
        break;
      }
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_op = pf_m4_advance(pv_p);
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_right = pf_m4_parse_mul(pv_p);
      pv_left = ({ PVal _d814 = pn_dict_new(); pn_dict_set(_d814, pn_str("k"), pn_str("Bin")); pn_dict_set(_d814, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d814, pn_str("l"), pv_left); pn_dict_set(_d814, pn_str("r"), pv_right); pn_dict_set(_d814, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d814, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d814; });
    } else {
      break;
    }
  }
  return pv_left;
  return pn_null();
}

static PVal pf_m4_parse_mul(PVal pv_p) {
  PVal pv_left = pf_m4_parse_unary(pv_p);
  while (pn_truthy(({ PVal _o815 = ({ PVal _a816 = ({ PVal _l817 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r817 = pn_str("OP"); pn_bool(pn_eq(_l817, _r817)); }); pn_truthy(_a816) ? (({ PVal _o818 = ({ PVal _o819 = ({ PVal _l820 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r820 = pn_str("*"); pn_bool(pn_eq(_l820, _r820)); }); pn_truthy(_o819) ? _o819 : (({ PVal _l821 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r821 = pn_str("/"); pn_bool(pn_eq(_l821, _r821)); })); }); pn_truthy(_o818) ? _o818 : (({ PVal _l822 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r822 = pn_str("%"); pn_bool(pn_eq(_l822, _r822)); })); })) : _a816; }); pn_truthy(_o815) ? _o815 : (({ PVal _a823 = ({ PVal _l824 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r824 = pn_str("KW"); pn_bool(pn_eq(_l824, _r824)); }); pn_truthy(_a823) ? (({ PVal _l825 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r825 = pn_str("div"); pn_bool(pn_eq(_l825, _r825)); })) : _a823; })); }))) {
    PVal pv_op = pf_m4_advance(pv_p);
    PVal pv_right = pf_m4_parse_unary(pv_p);
    pv_left = ({ PVal _d826 = pn_dict_new(); pn_dict_set(_d826, pn_str("k"), pn_str("Bin")); pn_dict_set(_d826, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d826, pn_str("l"), pv_left); pn_dict_set(_d826, pn_str("r"), pv_right); pn_dict_set(_d826, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d826, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d826; });
  }
  return pv_left;
  return pn_null();
}

static PVal pf_m4_parse_unary(PVal pv_p) {
  PVal pv_t = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _o827 = ({ PVal _a828 = ({ PVal _l829 = pn_get(pv_t, pn_str("kind")); PVal _r829 = pn_str("OP"); pn_bool(pn_eq(_l829, _r829)); }); pn_truthy(_a828) ? (({ PVal _o830 = ({ PVal _l831 = pn_get(pv_t, pn_str("value")); PVal _r831 = pn_str("-"); pn_bool(pn_eq(_l831, _r831)); }); pn_truthy(_o830) ? _o830 : (({ PVal _l832 = pn_get(pv_t, pn_str("value")); PVal _r832 = pn_str("!"); pn_bool(pn_eq(_l832, _r832)); })); })) : _a828; }); pn_truthy(_o827) ? _o827 : (({ PVal _a833 = ({ PVal _l834 = pn_get(pv_t, pn_str("kind")); PVal _r834 = pn_str("KW"); pn_bool(pn_eq(_l834, _r834)); }); pn_truthy(_a833) ? (({ PVal _l835 = pn_get(pv_t, pn_str("value")); PVal _r835 = pn_str("not"); pn_bool(pn_eq(_l835, _r835)); })) : _a833; })); }))) {
    (void)(pf_m4_advance(pv_p));
    PVal pv_inner = pf_m4_parse_unary(pv_p);
    PVal pv_op = pn_get(pv_t, pn_str("value"));
    if (pn_truthy(({ PVal _l836 = pv_op; PVal _r836 = pn_str("!"); pn_bool(pn_eq(_l836, _r836)); }))) {
      pv_op = pn_str("not");
    }
    return ({ PVal _d837 = pn_dict_new(); pn_dict_set(_d837, pn_str("k"), pn_str("Un")); pn_dict_set(_d837, pn_str("op"), pv_op); pn_dict_set(_d837, pn_str("e"), pv_inner); pn_dict_set(_d837, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d837, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d837; });
  }
  return pf_m4_parse_postfix(pv_p);
  return pn_null();
}

static PVal pf_m4_parse_postfix(PVal pv_p) {
  PVal pv_expr = pf_m4_parse_primary(pv_p);
  while (pn_truthy(pn_bool(1))) {
    if (pn_truthy(pf_m4_match_op(pv_p, pn_str("(")))) {
      PVal pv_call_args = pn_list_new();
      while (pn_truthy(({ PVal _a838 = ({ PVal _l839 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r839 = pn_str("EOF"); pn_bool(!pn_eq(_l839, _r839)); }); pn_truthy(_a838) ? (pn_bool(!pn_truthy(({ PVal _a840 = ({ PVal _l841 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r841 = pn_str("OP"); pn_bool(pn_eq(_l841, _r841)); }); pn_truthy(_a840) ? (({ PVal _l842 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r842 = pn_str(")"); pn_bool(pn_eq(_l842, _r842)); })) : _a840; })))) : _a838; }))) {
        (void)(pn_list_push(pv_call_args, pf_m4_parse_expr(pv_p)));
        if (pn_truthy(pn_bool(!pn_truthy(pf_m4_match_op(pv_p, pn_str(",")))))) {
          break;
        }
      }
      (void)(pf_m4_expect_op(pv_p, pn_str(")"), pn_str("E202"), pn_str("close argument list with ')'")));
      pv_expr = ({ PVal _d843 = pn_dict_new(); pn_dict_set(_d843, pn_str("k"), pn_str("Call")); pn_dict_set(_d843, pn_str("callee"), pv_expr); pn_dict_set(_d843, pn_str("args"), pv_call_args); pn_dict_set(_d843, pn_str("line"), pn_get(pv_expr, pn_str("line"))); pn_dict_set(_d843, pn_str("col"), pn_get(pv_expr, pn_str("col"))); _d843; });
    } else {
      if (pn_truthy(pf_m4_match_op(pv_p, pn_str("[")))) {
        PVal pv_sstart = pn_null();
        PVal pv_is_slice = pn_bool(0);
        if (pn_truthy(pf_m4_match_op(pv_p, pn_str(":")))) {
          pv_is_slice = pn_bool(1);
        } else {
          pv_sstart = pf_m4_parse_expr(pv_p);
          if (pn_truthy(pf_m4_match_op(pv_p, pn_str(":")))) {
            pv_is_slice = pn_bool(1);
          }
        }
        if (pn_truthy(pv_is_slice)) {
          PVal pv_send = pn_null();
          PVal pv_sstep = pn_null();
          if (pn_truthy(pn_bool(!pn_truthy(({ PVal _a844 = ({ PVal _l845 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r845 = pn_str("OP"); pn_bool(pn_eq(_l845, _r845)); }); pn_truthy(_a844) ? (({ PVal _o846 = ({ PVal _l847 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r847 = pn_str("]"); pn_bool(pn_eq(_l847, _r847)); }); pn_truthy(_o846) ? _o846 : (({ PVal _l848 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r848 = pn_str(":"); pn_bool(pn_eq(_l848, _r848)); })); })) : _a844; }))))) {
            pv_send = pf_m4_parse_expr(pv_p);
          }
          if (pn_truthy(pf_m4_match_op(pv_p, pn_str(":")))) {
            if (pn_truthy(pn_bool(!pn_truthy(({ PVal _a849 = ({ PVal _l850 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r850 = pn_str("OP"); pn_bool(pn_eq(_l850, _r850)); }); pn_truthy(_a849) ? (({ PVal _l851 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r851 = pn_str("]"); pn_bool(pn_eq(_l851, _r851)); })) : _a849; }))))) {
              pv_sstep = pf_m4_parse_expr(pv_p);
            }
          }
          (void)(pf_m4_expect_op(pv_p, pn_str("]"), pn_str("E202"), pn_str("close slice with ']'")));
          pv_expr = ({ PVal _d852 = pn_dict_new(); pn_dict_set(_d852, pn_str("k"), pn_str("Slice")); pn_dict_set(_d852, pn_str("obj"), pv_expr); pn_dict_set(_d852, pn_str("start"), pv_sstart); pn_dict_set(_d852, pn_str("end"), pv_send); pn_dict_set(_d852, pn_str("step"), pv_sstep); pn_dict_set(_d852, pn_str("line"), pn_get(pv_expr, pn_str("line"))); pn_dict_set(_d852, pn_str("col"), pn_get(pv_expr, pn_str("col"))); _d852; });
        } else {
          (void)(pf_m4_expect_op(pv_p, pn_str("]"), pn_str("E202"), pn_str("close index with ']'")));
          pv_expr = ({ PVal _d853 = pn_dict_new(); pn_dict_set(_d853, pn_str("k"), pn_str("Index")); pn_dict_set(_d853, pn_str("obj"), pv_expr); pn_dict_set(_d853, pn_str("idx"), pv_sstart); pn_dict_set(_d853, pn_str("line"), pn_get(pv_expr, pn_str("line"))); pn_dict_set(_d853, pn_str("col"), pn_get(pv_expr, pn_str("col"))); _d853; });
        }
      } else {
        if (pn_truthy(pf_m4_match_op(pv_p, pn_str(".")))) {
          PVal pv_mt = pf_m4_peek(pv_p);
          if (pn_truthy(({ PVal _a854 = ({ PVal _l855 = pn_get(pv_mt, pn_str("kind")); PVal _r855 = pn_str("IDENT"); pn_bool(!pn_eq(_l855, _r855)); }); pn_truthy(_a854) ? (({ PVal _l856 = pn_get(pv_mt, pn_str("kind")); PVal _r856 = pn_str("KW"); pn_bool(!pn_eq(_l856, _r856)); })) : _a854; }))) {
            (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected member name after '.'"), pn_get(pv_mt, pn_str("line")), pn_get(pv_mt, pn_str("col")), pn_str("provide a field or method name")));
            break;
          }
          PVal pv_mname = pn_get(pf_m4_advance(pv_p), pn_str("value"));
          if (pn_truthy(pf_m4_match_op(pv_p, pn_str("(")))) {
            PVal pv_margs = pn_list_new();
            while (pn_truthy(({ PVal _a857 = ({ PVal _l858 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r858 = pn_str("EOF"); pn_bool(!pn_eq(_l858, _r858)); }); pn_truthy(_a857) ? (pn_bool(!pn_truthy(({ PVal _a859 = ({ PVal _l860 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r860 = pn_str("OP"); pn_bool(pn_eq(_l860, _r860)); }); pn_truthy(_a859) ? (({ PVal _l861 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r861 = pn_str(")"); pn_bool(pn_eq(_l861, _r861)); })) : _a859; })))) : _a857; }))) {
              (void)(pn_list_push(pv_margs, pf_m4_parse_expr(pv_p)));
              if (pn_truthy(pn_bool(!pn_truthy(pf_m4_match_op(pv_p, pn_str(",")))))) {
                break;
              }
            }
            (void)(pf_m4_expect_op(pv_p, pn_str(")"), pn_str("E202"), pn_str("close method arguments with ')'")));
            pv_expr = ({ PVal _d862 = pn_dict_new(); pn_dict_set(_d862, pn_str("k"), pn_str("Method")); pn_dict_set(_d862, pn_str("obj"), pv_expr); pn_dict_set(_d862, pn_str("name"), pv_mname); pn_dict_set(_d862, pn_str("args"), pv_margs); pn_dict_set(_d862, pn_str("line"), pn_get(pv_mt, pn_str("line"))); pn_dict_set(_d862, pn_str("col"), pn_get(pv_mt, pn_str("col"))); _d862; });
          } else {
            pv_expr = ({ PVal _d863 = pn_dict_new(); pn_dict_set(_d863, pn_str("k"), pn_str("Field")); pn_dict_set(_d863, pn_str("obj"), pv_expr); pn_dict_set(_d863, pn_str("name"), pv_mname); pn_dict_set(_d863, pn_str("line"), pn_get(pv_mt, pn_str("line"))); pn_dict_set(_d863, pn_str("col"), pn_get(pv_mt, pn_str("col"))); _d863; });
          }
        } else {
          break;
        }
      }
    }
  }
  return pv_expr;
  return pn_null();
}

static PVal pf_m4_parse_primary(PVal pv_p) {
  PVal pv_t = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _l864 = pn_get(pv_t, pn_str("kind")); PVal _r864 = pn_str("INT"); pn_bool(pn_eq(_l864, _r864)); }))) {
    (void)(pf_m4_advance(pv_p));
    return ({ PVal _d865 = pn_dict_new(); pn_dict_set(_d865, pn_str("k"), pn_str("Int")); pn_dict_set(_d865, pn_str("v"), pn_to_int(pn_get(pv_t, pn_str("value")))); pn_dict_set(_d865, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d865, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d865; });
  }
  if (pn_truthy(({ PVal _l866 = pn_get(pv_t, pn_str("kind")); PVal _r866 = pn_str("FLOAT"); pn_bool(pn_eq(_l866, _r866)); }))) {
    (void)(pf_m4_advance(pv_p));
    return ({ PVal _d867 = pn_dict_new(); pn_dict_set(_d867, pn_str("k"), pn_str("Float")); pn_dict_set(_d867, pn_str("v"), pn_to_float(pn_get(pv_t, pn_str("value")))); pn_dict_set(_d867, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d867, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d867; });
  }
  if (pn_truthy(({ PVal _l868 = pn_get(pv_t, pn_str("kind")); PVal _r868 = pn_str("STR"); pn_bool(pn_eq(_l868, _r868)); }))) {
    (void)(pf_m4_advance(pv_p));
    return ({ PVal _d869 = pn_dict_new(); pn_dict_set(_d869, pn_str("k"), pn_str("Str")); pn_dict_set(_d869, pn_str("v"), pn_get(pv_t, pn_str("value"))); pn_dict_set(_d869, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d869, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d869; });
  }
  if (pn_truthy(({ PVal _a870 = ({ PVal _l871 = pn_get(pv_t, pn_str("kind")); PVal _r871 = pn_str("KW"); pn_bool(pn_eq(_l871, _r871)); }); pn_truthy(_a870) ? (({ PVal _l872 = pn_get(pv_t, pn_str("value")); PVal _r872 = pn_str("true"); pn_bool(pn_eq(_l872, _r872)); })) : _a870; }))) {
    (void)(pf_m4_advance(pv_p));
    return ({ PVal _d873 = pn_dict_new(); pn_dict_set(_d873, pn_str("k"), pn_str("Bool")); pn_dict_set(_d873, pn_str("v"), pn_bool(1)); pn_dict_set(_d873, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d873, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d873; });
  }
  if (pn_truthy(({ PVal _a874 = ({ PVal _l875 = pn_get(pv_t, pn_str("kind")); PVal _r875 = pn_str("KW"); pn_bool(pn_eq(_l875, _r875)); }); pn_truthy(_a874) ? (({ PVal _l876 = pn_get(pv_t, pn_str("value")); PVal _r876 = pn_str("false"); pn_bool(pn_eq(_l876, _r876)); })) : _a874; }))) {
    (void)(pf_m4_advance(pv_p));
    return ({ PVal _d877 = pn_dict_new(); pn_dict_set(_d877, pn_str("k"), pn_str("Bool")); pn_dict_set(_d877, pn_str("v"), pn_bool(0)); pn_dict_set(_d877, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d877, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d877; });
  }
  if (pn_truthy(({ PVal _a878 = ({ PVal _l879 = pn_get(pv_t, pn_str("kind")); PVal _r879 = pn_str("KW"); pn_bool(pn_eq(_l879, _r879)); }); pn_truthy(_a878) ? (({ PVal _l880 = pn_get(pv_t, pn_str("value")); PVal _r880 = pn_str("null"); pn_bool(pn_eq(_l880, _r880)); })) : _a878; }))) {
    (void)(pf_m4_advance(pv_p));
    return ({ PVal _d881 = pn_dict_new(); pn_dict_set(_d881, pn_str("k"), pn_str("Null")); pn_dict_set(_d881, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d881, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d881; });
  }
  if (pn_truthy(({ PVal _l882 = pn_get(pv_t, pn_str("kind")); PVal _r882 = pn_str("IDENT"); pn_bool(pn_eq(_l882, _r882)); }))) {
    (void)(pf_m4_advance(pv_p));
    return ({ PVal _d883 = pn_dict_new(); pn_dict_set(_d883, pn_str("k"), pn_str("Ident")); pn_dict_set(_d883, pn_str("name"), pn_get(pv_t, pn_str("value"))); pn_dict_set(_d883, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d883, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d883; });
  }
  if (pn_truthy(pf_m4_match_op(pv_p, pn_str("(")))) {
    PVal pv_e = pf_m4_parse_expr(pv_p);
    (void)(pf_m4_expect_op(pv_p, pn_str(")"), pn_str("E202"), pn_str("add matching ')'")));
    return pv_e;
  }
  if (pn_truthy(pf_m4_match_op(pv_p, pn_str("[")))) {
    PVal pv_items = pn_list_new();
    (void)(pf_m4_skip_newlines(pv_p));
    while (pn_truthy(({ PVal _a884 = ({ PVal _l885 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r885 = pn_str("EOF"); pn_bool(!pn_eq(_l885, _r885)); }); pn_truthy(_a884) ? (pn_bool(!pn_truthy(({ PVal _a886 = ({ PVal _l887 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r887 = pn_str("OP"); pn_bool(pn_eq(_l887, _r887)); }); pn_truthy(_a886) ? (({ PVal _l888 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r888 = pn_str("]"); pn_bool(pn_eq(_l888, _r888)); })) : _a886; })))) : _a884; }))) {
      (void)(pn_list_push(pv_items, pf_m4_parse_expr(pv_p)));
      (void)(pf_m4_skip_newlines(pv_p));
      if (pn_truthy(pn_bool(!pn_truthy(pf_m4_match_op(pv_p, pn_str(",")))))) {
        break;
      }
      (void)(pf_m4_skip_newlines(pv_p));
    }
    (void)(pf_m4_expect_op(pv_p, pn_str("]"), pn_str("E202"), pn_str("add matching ']'")));
    return ({ PVal _d889 = pn_dict_new(); pn_dict_set(_d889, pn_str("k"), pn_str("Array")); pn_dict_set(_d889, pn_str("items"), pv_items); pn_dict_set(_d889, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d889, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d889; });
  }
  if (pn_truthy(pf_m4_match_op(pv_p, pn_str("{")))) {
    PVal pv_entries = pn_list_new();
    (void)(pf_m4_skip_newlines(pv_p));
    while (pn_truthy(({ PVal _a890 = ({ PVal _l891 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r891 = pn_str("EOF"); pn_bool(!pn_eq(_l891, _r891)); }); pn_truthy(_a890) ? (pn_bool(!pn_truthy(({ PVal _a892 = ({ PVal _l893 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r893 = pn_str("OP"); pn_bool(pn_eq(_l893, _r893)); }); pn_truthy(_a892) ? (({ PVal _l894 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r894 = pn_str("}"); pn_bool(pn_eq(_l894, _r894)); })) : _a892; })))) : _a890; }))) {
      PVal pv_dk = pf_m4_parse_expr(pv_p);
      (void)(pf_m4_skip_newlines(pv_p));
      (void)(pf_m4_expect_op(pv_p, pn_str(":"), pn_str("E201"), pn_str("separate dict key and value with ':'")));
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_dv = pf_m4_parse_expr(pv_p);
      (void)(pn_list_push(pv_entries, ({ PVal _l895 = pn_list_new(); pn_list_push(_l895, pv_dk); pn_list_push(_l895, pv_dv); _l895; })));
      (void)(pf_m4_skip_newlines(pv_p));
      if (pn_truthy(pn_bool(!pn_truthy(pf_m4_match_op(pv_p, pn_str(",")))))) {
        break;
      }
      (void)(pf_m4_skip_newlines(pv_p));
    }
    (void)(pf_m4_expect_op(pv_p, pn_str("}"), pn_str("E202"), pn_str("add matching '}'")));
    return ({ PVal _d896 = pn_dict_new(); pn_dict_set(_d896, pn_str("k"), pn_str("Dict")); pn_dict_set(_d896, pn_str("entries"), pv_entries); pn_dict_set(_d896, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d896, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d896; });
  }
  (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l897 = ({ PVal _l898 = pn_str("unexpected token '"); PVal _r898 = pn_get(pv_t, pn_str("value")); pn_add(_l898, _r898); }); PVal _r897 = pn_str("'"); pn_add(_l897, _r897); }), pn_get(pv_t, pn_str("line")), pn_get(pv_t, pn_str("col")), pn_str("expected an expression")));
  (void)(pf_m4_advance(pv_p));
  return ({ PVal _d899 = pn_dict_new(); pn_dict_set(_d899, pn_str("k"), pn_str("Null")); pn_dict_set(_d899, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d899, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d899; });
  return pn_null();
}

static PVal pf_m5_summarize_program(PVal pv_prog) {
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_lines = ({ PVal _l900 = pn_list_new(); pn_list_push(_l900, ({ PVal _l901 = ({ PVal _l902 = pn_str("Program("); PVal _r902 = pn_to_str(pn_len(pv_stmts)); pn_add(_l902, _r902); }); PVal _r901 = pn_str(" statements)"); pn_add(_l901, _r901); })); _l900; });
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l903 = pv_i; PVal _r903 = pn_len(pv_stmts); pn_bool(pn_cmp(_l903, _r903) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    PVal pv_kind = pn_get(pv_s, pn_str("k"));
    if (pn_truthy(({ PVal _l904 = pv_kind; PVal _r904 = pn_str("Fn"); pn_bool(pn_eq(_l904, _r904)); }))) {
      (void)(pn_list_push(pv_lines, ({ PVal _l905 = ({ PVal _l906 = ({ PVal _l907 = ({ PVal _l908 = ({ PVal _l909 = pn_str("  Fn "); PVal _r909 = pn_get(pv_s, pn_str("name")); pn_add(_l909, _r909); }); PVal _r908 = pn_str("("); pn_add(_l908, _r908); }); PVal _r907 = pn_to_str(pn_len(pn_get(pv_s, pn_str("params")))); pn_add(_l907, _r907); }); PVal _r906 = pn_str(" params) -> "); pn_add(_l906, _r906); }); PVal _r905 = pn_get(pv_s, pn_str("ret")); pn_add(_l905, _r905); })));
    } else {
      if (pn_truthy(({ PVal _l910 = pv_kind; PVal _r910 = pn_str("Let"); pn_bool(pn_eq(_l910, _r910)); }))) {
        PVal pv_kw = pn_str("let");
        if (pn_truthy(pn_get(pv_s, pn_str("mutable")))) {
          pv_kw = pn_str("var");
        }
        (void)(pn_list_push(pv_lines, ({ PVal _l911 = ({ PVal _l912 = ({ PVal _l913 = pn_str("  "); PVal _r913 = pv_kw; pn_add(_l913, _r913); }); PVal _r912 = pn_str(" "); pn_add(_l912, _r912); }); PVal _r911 = pn_get(pv_s, pn_str("name")); pn_add(_l911, _r911); })));
      } else {
        if (pn_truthy(({ PVal _l914 = pv_kind; PVal _r914 = pn_str("Struct"); pn_bool(pn_eq(_l914, _r914)); }))) {
          (void)(pn_list_push(pv_lines, ({ PVal _l915 = ({ PVal _l916 = ({ PVal _l917 = ({ PVal _l918 = pn_str("  Struct "); PVal _r918 = pn_get(pv_s, pn_str("name")); pn_add(_l918, _r918); }); PVal _r917 = pn_str("("); pn_add(_l917, _r917); }); PVal _r916 = pn_to_str(pn_len(pn_get(pv_s, pn_str("fields")))); pn_add(_l916, _r916); }); PVal _r915 = pn_str(" fields)"); pn_add(_l915, _r915); })));
        } else {
          (void)(pn_list_push(pv_lines, ({ PVal _l919 = pn_str("  "); PVal _r919 = pv_kind; pn_add(_l919, _r919); })));
        }
      }
    }
    pv_i = ({ PVal _l920 = pv_i; PVal _r920 = pn_int(1LL); pn_add(_l920, _r920); });
  }
  return pn_join(pv_lines, pn_str("\n"));
  return pn_null();
}

static PVal pf_m6_chk_dirname(PVal pv_path) {
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  if (pn_truthy(({ PVal _l921 = pn_len(pv_parts); PVal _r921 = pn_int(1LL); pn_bool(pn_cmp(_l921, _r921) <= 0); }))) {
    return pn_str(".");
  }
  (void)(pn_list_pop(pv_parts));
  PVal pv_joined = pn_join(pv_parts, pn_str("/"));
  if (pn_truthy(({ PVal _l922 = pn_len(pv_joined); PVal _r922 = pn_int(0LL); pn_bool(pn_eq(_l922, _r922)); }))) {
    return pn_str("/");
  }
  return pv_joined;
  return pn_null();
}

static PVal pf_m6_chk_normalize(PVal pv_path) {
  PVal pv_absolute = pn_starts_with(pv_path, pn_str("/"));
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  PVal pv_stack = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l923 = pv_i; PVal _r923 = pn_len(pv_parts); pn_bool(pn_cmp(_l923, _r923) < 0); }))) {
    PVal pv_p = pn_get(pv_parts, pv_i);
    if (pn_truthy(({ PVal _o924 = ({ PVal _l925 = pv_p; PVal _r925 = pn_str(""); pn_bool(pn_eq(_l925, _r925)); }); pn_truthy(_o924) ? _o924 : (({ PVal _l926 = pv_p; PVal _r926 = pn_str("."); pn_bool(pn_eq(_l926, _r926)); })); }))) {
      pv_i = ({ PVal _l927 = pv_i; PVal _r927 = pn_int(1LL); pn_add(_l927, _r927); });
      continue;
    }
    if (pn_truthy(({ PVal _l928 = pv_p; PVal _r928 = pn_str(".."); pn_bool(pn_eq(_l928, _r928)); }))) {
      if (pn_truthy(({ PVal _a929 = ({ PVal _l930 = pn_len(pv_stack); PVal _r930 = pn_int(0LL); pn_bool(pn_cmp(_l930, _r930) > 0); }); pn_truthy(_a929) ? (({ PVal _l931 = pn_get(pv_stack, ({ PVal _l932 = pn_len(pv_stack); PVal _r932 = pn_int(1LL); pn_sub(_l932, _r932); })); PVal _r931 = pn_str(".."); pn_bool(!pn_eq(_l931, _r931)); })) : _a929; }))) {
        (void)(pn_list_pop(pv_stack));
      } else {
        if (pn_truthy(pn_bool(!pn_truthy(pv_absolute)))) {
          (void)(pn_list_push(pv_stack, pn_str("..")));
        }
      }
    } else {
      (void)(pn_list_push(pv_stack, pv_p));
    }
    pv_i = ({ PVal _l933 = pv_i; PVal _r933 = pn_int(1LL); pn_add(_l933, _r933); });
  }
  PVal pv_out = pn_join(pv_stack, pn_str("/"));
  if (pn_truthy(pv_absolute)) {
    return ({ PVal _l934 = pn_str("/"); PVal _r934 = pv_out; pn_add(_l934, _r934); });
  }
  if (pn_truthy(({ PVal _l935 = pn_len(pv_out); PVal _r935 = pn_int(0LL); pn_bool(pn_eq(_l935, _r935)); }))) {
    return pn_str(".");
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m6_chk_resolve_module(PVal pv_base_file, PVal pv_imp_path) {
  PVal pv_target = pv_imp_path;
  if (pn_truthy(pn_bool(!pn_truthy(pn_starts_with(pv_target, pn_str("/")))))) {
    pv_target = ({ PVal _l936 = ({ PVal _l937 = pf_m6_chk_dirname(pv_base_file); PVal _r937 = pn_str("/"); pn_add(_l937, _r937); }); PVal _r936 = pv_target; pn_add(_l936, _r936); });
  }
  if (pn_truthy(pn_bool(!pn_truthy(pn_ends_with(pv_target, pn_str(".pn")))))) {
    pv_target = ({ PVal _l938 = pv_target; PVal _r938 = pn_str(".pn"); pn_add(_l938, _r938); });
  }
  return pf_m6_chk_normalize(pv_target);
  return pn_null();
}

static PVal pf_m6_chk_literal_ty(PVal pv_val) {
  if (pn_truthy(({ PVal _l939 = pv_val; PVal _r939 = pn_null(); pn_bool(pn_eq(_l939, _r939)); }))) {
    return pn_str("any");
  }
  PVal pv_k = pn_get(pv_val, pn_str("k"));
  if (pn_truthy(({ PVal _l940 = pv_k; PVal _r940 = pn_str("Int"); pn_bool(pn_eq(_l940, _r940)); }))) {
    return pn_str("int");
  }
  if (pn_truthy(({ PVal _l941 = pv_k; PVal _r941 = pn_str("Float"); pn_bool(pn_eq(_l941, _r941)); }))) {
    return pn_str("float");
  }
  if (pn_truthy(({ PVal _l942 = pv_k; PVal _r942 = pn_str("Str"); pn_bool(pn_eq(_l942, _r942)); }))) {
    return pn_str("string");
  }
  if (pn_truthy(({ PVal _l943 = pv_k; PVal _r943 = pn_str("Bool"); pn_bool(pn_eq(_l943, _r943)); }))) {
    return pn_str("bool");
  }
  if (pn_truthy(({ PVal _l944 = pv_k; PVal _r944 = pn_str("Array"); pn_bool(pn_eq(_l944, _r944)); }))) {
    return pn_str("array");
  }
  if (pn_truthy(({ PVal _l945 = pv_k; PVal _r945 = pn_str("Dict"); pn_bool(pn_eq(_l945, _r945)); }))) {
    return pn_str("dict");
  }
  return pn_str("any");
  return pn_null();
}

static PVal pf_m6_chk_invalidate_cache(PVal pv_path) {
  PVal pv_norm = pf_m6_chk_normalize(pv_path);
  if (pn_truthy(pn_dict_has(pv_chk_export_cache, pv_norm))) {
    (void)(pn_remove(pv_chk_export_cache, pv_norm));
  }
  return pn_null();
}

static PVal pf_m6_chk_load_exports(PVal pv_mod_path, PVal pv_visited) {
  PVal pv_norm = pf_m6_chk_normalize(pv_mod_path);
  if (pn_truthy(pn_dict_has(pv_chk_export_cache, pv_norm))) {
    return pn_get(pv_chk_export_cache, pv_norm);
  }
  if (pn_truthy(pn_dict_has(pv_visited, pv_norm))) {
    return pn_null();
  }
  pn_set(pv_visited, pv_norm, pn_bool(1));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_norm))))) {
    return pn_null();
  }
  PVal pv_src = pn_read_file(pv_norm);
  PVal pv_mctx = pf_m1_make_context(pv_norm, pv_src);
  PVal pv_mprog = pf_m4_parse(pv_mctx, pf_m2_tokenize(pv_mctx));
  if (pn_truthy(({ PVal _l946 = pn_get(pv_mctx, pn_str("errors")); PVal _r946 = pn_int(0LL); pn_bool(pn_cmp(_l946, _r946) > 0); }))) {
    return pn_null();
  }
  PVal pv_fns = pn_dict_new();
  PVal pv_vars = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  PVal pv_stmts = pn_get(pv_mprog, pn_str("stmts"));
  while (pn_truthy(({ PVal _l947 = pv_i; PVal _r947 = pn_len(pv_stmts); pn_bool(pn_cmp(_l947, _r947) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l948 = pn_get(pv_s, pn_str("k")); PVal _r948 = pn_str("Fn"); pn_bool(pn_eq(_l948, _r948)); }))) {
      PVal pv_ptypes = pn_list_new();
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l949 = pv_j; PVal _r949 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l949, _r949) < 0); }))) {
        (void)(pn_list_push(pv_ptypes, pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_j), pn_str("ty"))));
        pv_j = ({ PVal _l950 = pv_j; PVal _r950 = pn_int(1LL); pn_add(_l950, _r950); });
      }
      pn_set(pv_fns, pn_get(pv_s, pn_str("name")), ({ PVal _d951 = pn_dict_new(); pn_dict_set(_d951, pn_str("params"), pv_ptypes); pn_dict_set(_d951, pn_str("ret"), pn_get(pv_s, pn_str("ret"))); pn_dict_set(_d951, pn_str("line"), pn_get(pv_s, pn_str("line"))); pn_dict_set(_d951, pn_str("col"), pn_get(pv_s, pn_str("col"))); _d951; }));
    } else {
      if (pn_truthy(({ PVal _l952 = pn_get(pv_s, pn_str("k")); PVal _r952 = pn_str("Let"); pn_bool(pn_eq(_l952, _r952)); }))) {
        PVal pv_lty = pn_get(pv_s, pn_str("ty"));
        if (pn_truthy(({ PVal _l953 = pv_lty; PVal _r953 = pn_str(""); pn_bool(pn_eq(_l953, _r953)); }))) {
          pv_lty = pf_m6_chk_literal_ty(pn_get(pv_s, pn_str("val")));
        }
        pn_set(pv_vars, pn_get(pv_s, pn_str("name")), pv_lty);
      }
    }
    pv_i = ({ PVal _l954 = pv_i; PVal _r954 = pn_int(1LL); pn_add(_l954, _r954); });
  }
  PVal pv_res = ({ PVal _d955 = pn_dict_new(); pn_dict_set(_d955, pn_str("fns"), pv_fns); pn_dict_set(_d955, pn_str("vars"), pv_vars); _d955; });
  pn_set(pv_chk_export_cache, pv_norm, pv_res);
  return pv_res;
  return pn_null();
}

static PVal pf_m6_builtin_signatures(void) {
  return ({ PVal _d956 = pn_dict_new(); pn_dict_set(_d956, pn_str("print"), ({ PVal _d957 = pn_dict_new(); pn_dict_set(_d957, pn_str("min"), pn_int(0LL)); pn_dict_set(_d957, pn_str("max"), pn_int(99LL)); pn_dict_set(_d957, pn_str("ret"), pn_str("null")); _d957; })); pn_dict_set(_d956, pn_str("len"), ({ PVal _d958 = pn_dict_new(); pn_dict_set(_d958, pn_str("min"), pn_int(1LL)); pn_dict_set(_d958, pn_str("max"), pn_int(1LL)); pn_dict_set(_d958, pn_str("ret"), pn_str("int")); _d958; })); pn_dict_set(_d956, pn_str("str"), ({ PVal _d959 = pn_dict_new(); pn_dict_set(_d959, pn_str("min"), pn_int(1LL)); pn_dict_set(_d959, pn_str("max"), pn_int(1LL)); pn_dict_set(_d959, pn_str("ret"), pn_str("string")); _d959; })); pn_dict_set(_d956, pn_str("int"), ({ PVal _d960 = pn_dict_new(); pn_dict_set(_d960, pn_str("min"), pn_int(1LL)); pn_dict_set(_d960, pn_str("max"), pn_int(2LL)); pn_dict_set(_d960, pn_str("ret"), pn_str("int")); _d960; })); pn_dict_set(_d956, pn_str("float"), ({ PVal _d961 = pn_dict_new(); pn_dict_set(_d961, pn_str("min"), pn_int(1LL)); pn_dict_set(_d961, pn_str("max"), pn_int(1LL)); pn_dict_set(_d961, pn_str("ret"), pn_str("float")); _d961; })); pn_dict_set(_d956, pn_str("bool"), ({ PVal _d962 = pn_dict_new(); pn_dict_set(_d962, pn_str("min"), pn_int(1LL)); pn_dict_set(_d962, pn_str("max"), pn_int(1LL)); pn_dict_set(_d962, pn_str("ret"), pn_str("bool")); _d962; })); pn_dict_set(_d956, pn_str("abs"), ({ PVal _d963 = pn_dict_new(); pn_dict_set(_d963, pn_str("min"), pn_int(1LL)); pn_dict_set(_d963, pn_str("max"), pn_int(1LL)); pn_dict_set(_d963, pn_str("ret"), pn_str("any")); _d963; })); pn_dict_set(_d956, pn_str("min"), ({ PVal _d964 = pn_dict_new(); pn_dict_set(_d964, pn_str("min"), pn_int(1LL)); pn_dict_set(_d964, pn_str("max"), pn_int(99LL)); pn_dict_set(_d964, pn_str("ret"), pn_str("any")); _d964; })); pn_dict_set(_d956, pn_str("max"), ({ PVal _d965 = pn_dict_new(); pn_dict_set(_d965, pn_str("min"), pn_int(1LL)); pn_dict_set(_d965, pn_str("max"), pn_int(99LL)); pn_dict_set(_d965, pn_str("ret"), pn_str("any")); _d965; })); pn_dict_set(_d956, pn_str("sum"), ({ PVal _d966 = pn_dict_new(); pn_dict_set(_d966, pn_str("min"), pn_int(1LL)); pn_dict_set(_d966, pn_str("max"), pn_int(1LL)); pn_dict_set(_d966, pn_str("ret"), pn_str("any")); _d966; })); pn_dict_set(_d956, pn_str("range"), ({ PVal _d967 = pn_dict_new(); pn_dict_set(_d967, pn_str("min"), pn_int(1LL)); pn_dict_set(_d967, pn_str("max"), pn_int(3LL)); pn_dict_set(_d967, pn_str("ret"), pn_str("array")); _d967; })); pn_dict_set(_d956, pn_str("type_of"), ({ PVal _d968 = pn_dict_new(); pn_dict_set(_d968, pn_str("min"), pn_int(1LL)); pn_dict_set(_d968, pn_str("max"), pn_int(1LL)); pn_dict_set(_d968, pn_str("ret"), pn_str("string")); _d968; })); pn_dict_set(_d956, pn_str("ord"), ({ PVal _d969 = pn_dict_new(); pn_dict_set(_d969, pn_str("min"), pn_int(1LL)); pn_dict_set(_d969, pn_str("max"), pn_int(1LL)); pn_dict_set(_d969, pn_str("ret"), pn_str("int")); _d969; })); pn_dict_set(_d956, pn_str("chr"), ({ PVal _d970 = pn_dict_new(); pn_dict_set(_d970, pn_str("min"), pn_int(1LL)); pn_dict_set(_d970, pn_str("max"), pn_int(1LL)); pn_dict_set(_d970, pn_str("ret"), pn_str("string")); _d970; })); pn_dict_set(_d956, pn_str("utf8_bytes"), ({ PVal _d971 = pn_dict_new(); pn_dict_set(_d971, pn_str("min"), pn_int(1LL)); pn_dict_set(_d971, pn_str("max"), pn_int(1LL)); pn_dict_set(_d971, pn_str("ret"), pn_str("array")); _d971; })); pn_dict_set(_d956, pn_str("utf8_string"), ({ PVal _d972 = pn_dict_new(); pn_dict_set(_d972, pn_str("min"), pn_int(1LL)); pn_dict_set(_d972, pn_str("max"), pn_int(1LL)); pn_dict_set(_d972, pn_str("ret"), pn_str("string")); _d972; })); pn_dict_set(_d956, pn_str("substring"), ({ PVal _d973 = pn_dict_new(); pn_dict_set(_d973, pn_str("min"), pn_int(3LL)); pn_dict_set(_d973, pn_str("max"), pn_int(3LL)); pn_dict_set(_d973, pn_str("ret"), pn_str("string")); _d973; })); pn_dict_set(_d956, pn_str("index_of"), ({ PVal _d974 = pn_dict_new(); pn_dict_set(_d974, pn_str("min"), pn_int(2LL)); pn_dict_set(_d974, pn_str("max"), pn_int(3LL)); pn_dict_set(_d974, pn_str("ret"), pn_str("int")); _d974; })); pn_dict_set(_d956, pn_str("starts_with"), ({ PVal _d975 = pn_dict_new(); pn_dict_set(_d975, pn_str("min"), pn_int(2LL)); pn_dict_set(_d975, pn_str("max"), pn_int(2LL)); pn_dict_set(_d975, pn_str("ret"), pn_str("bool")); _d975; })); pn_dict_set(_d956, pn_str("ends_with"), ({ PVal _d976 = pn_dict_new(); pn_dict_set(_d976, pn_str("min"), pn_int(2LL)); pn_dict_set(_d976, pn_str("max"), pn_int(2LL)); pn_dict_set(_d976, pn_str("ret"), pn_str("bool")); _d976; })); pn_dict_set(_d956, pn_str("trim"), ({ PVal _d977 = pn_dict_new(); pn_dict_set(_d977, pn_str("min"), pn_int(1LL)); pn_dict_set(_d977, pn_str("max"), pn_int(1LL)); pn_dict_set(_d977, pn_str("ret"), pn_str("string")); _d977; })); pn_dict_set(_d956, pn_str("lower"), ({ PVal _d978 = pn_dict_new(); pn_dict_set(_d978, pn_str("min"), pn_int(1LL)); pn_dict_set(_d978, pn_str("max"), pn_int(1LL)); pn_dict_set(_d978, pn_str("ret"), pn_str("string")); _d978; })); pn_dict_set(_d956, pn_str("upper"), ({ PVal _d979 = pn_dict_new(); pn_dict_set(_d979, pn_str("min"), pn_int(1LL)); pn_dict_set(_d979, pn_str("max"), pn_int(1LL)); pn_dict_set(_d979, pn_str("ret"), pn_str("string")); _d979; })); pn_dict_set(_d956, pn_str("replace"), ({ PVal _d980 = pn_dict_new(); pn_dict_set(_d980, pn_str("min"), pn_int(3LL)); pn_dict_set(_d980, pn_str("max"), pn_int(4LL)); pn_dict_set(_d980, pn_str("ret"), pn_str("string")); _d980; })); pn_dict_set(_d956, pn_str("split"), ({ PVal _d981 = pn_dict_new(); pn_dict_set(_d981, pn_str("min"), pn_int(1LL)); pn_dict_set(_d981, pn_str("max"), pn_int(2LL)); pn_dict_set(_d981, pn_str("ret"), pn_str("array")); _d981; })); pn_dict_set(_d956, pn_str("join"), ({ PVal _d982 = pn_dict_new(); pn_dict_set(_d982, pn_str("min"), pn_int(2LL)); pn_dict_set(_d982, pn_str("max"), pn_int(2LL)); pn_dict_set(_d982, pn_str("ret"), pn_str("string")); _d982; })); pn_dict_set(_d956, pn_str("read_file"), ({ PVal _d983 = pn_dict_new(); pn_dict_set(_d983, pn_str("min"), pn_int(1LL)); pn_dict_set(_d983, pn_str("max"), pn_int(1LL)); pn_dict_set(_d983, pn_str("ret"), pn_str("string")); _d983; })); pn_dict_set(_d956, pn_str("write_file"), ({ PVal _d984 = pn_dict_new(); pn_dict_set(_d984, pn_str("min"), pn_int(2LL)); pn_dict_set(_d984, pn_str("max"), pn_int(2LL)); pn_dict_set(_d984, pn_str("ret"), pn_str("null")); _d984; })); pn_dict_set(_d956, pn_str("append_file"), ({ PVal _d985 = pn_dict_new(); pn_dict_set(_d985, pn_str("min"), pn_int(2LL)); pn_dict_set(_d985, pn_str("max"), pn_int(2LL)); pn_dict_set(_d985, pn_str("ret"), pn_str("null")); _d985; })); pn_dict_set(_d956, pn_str("file_exists"), ({ PVal _d986 = pn_dict_new(); pn_dict_set(_d986, pn_str("min"), pn_int(1LL)); pn_dict_set(_d986, pn_str("max"), pn_int(1LL)); pn_dict_set(_d986, pn_str("ret"), pn_str("bool")); _d986; })); pn_dict_set(_d956, pn_str("read_bytes"), ({ PVal _d987 = pn_dict_new(); pn_dict_set(_d987, pn_str("min"), pn_int(1LL)); pn_dict_set(_d987, pn_str("max"), pn_int(1LL)); pn_dict_set(_d987, pn_str("ret"), pn_str("array")); _d987; })); pn_dict_set(_d956, pn_str("write_bytes"), ({ PVal _d988 = pn_dict_new(); pn_dict_set(_d988, pn_str("min"), pn_int(2LL)); pn_dict_set(_d988, pn_str("max"), pn_int(2LL)); pn_dict_set(_d988, pn_str("ret"), pn_str("int")); _d988; })); pn_dict_set(_d956, pn_str("list_dir"), ({ PVal _d989 = pn_dict_new(); pn_dict_set(_d989, pn_str("min"), pn_int(1LL)); pn_dict_set(_d989, pn_str("max"), pn_int(1LL)); pn_dict_set(_d989, pn_str("ret"), pn_str("array")); _d989; })); pn_dict_set(_d956, pn_str("make_dir"), ({ PVal _d990 = pn_dict_new(); pn_dict_set(_d990, pn_str("min"), pn_int(1LL)); pn_dict_set(_d990, pn_str("max"), pn_int(1LL)); pn_dict_set(_d990, pn_str("ret"), pn_str("null")); _d990; })); pn_dict_set(_d956, pn_str("getenv"), ({ PVal _d991 = pn_dict_new(); pn_dict_set(_d991, pn_str("min"), pn_int(1LL)); pn_dict_set(_d991, pn_str("max"), pn_int(1LL)); pn_dict_set(_d991, pn_str("ret"), pn_str("any")); _d991; })); pn_dict_set(_d956, pn_str("getenv_or"), ({ PVal _d992 = pn_dict_new(); pn_dict_set(_d992, pn_str("min"), pn_int(2LL)); pn_dict_set(_d992, pn_str("max"), pn_int(2LL)); pn_dict_set(_d992, pn_str("ret"), pn_str("string")); _d992; })); pn_dict_set(_d956, pn_str("bit_and"), ({ PVal _d993 = pn_dict_new(); pn_dict_set(_d993, pn_str("min"), pn_int(2LL)); pn_dict_set(_d993, pn_str("max"), pn_int(2LL)); pn_dict_set(_d993, pn_str("ret"), pn_str("int")); _d993; })); pn_dict_set(_d956, pn_str("bit_or"), ({ PVal _d994 = pn_dict_new(); pn_dict_set(_d994, pn_str("min"), pn_int(2LL)); pn_dict_set(_d994, pn_str("max"), pn_int(2LL)); pn_dict_set(_d994, pn_str("ret"), pn_str("int")); _d994; })); pn_dict_set(_d956, pn_str("bit_xor"), ({ PVal _d995 = pn_dict_new(); pn_dict_set(_d995, pn_str("min"), pn_int(2LL)); pn_dict_set(_d995, pn_str("max"), pn_int(2LL)); pn_dict_set(_d995, pn_str("ret"), pn_str("int")); _d995; })); pn_dict_set(_d956, pn_str("bit_not"), ({ PVal _d996 = pn_dict_new(); pn_dict_set(_d996, pn_str("min"), pn_int(1LL)); pn_dict_set(_d996, pn_str("max"), pn_int(1LL)); pn_dict_set(_d996, pn_str("ret"), pn_str("int")); _d996; })); pn_dict_set(_d956, pn_str("bit_shl"), ({ PVal _d997 = pn_dict_new(); pn_dict_set(_d997, pn_str("min"), pn_int(2LL)); pn_dict_set(_d997, pn_str("max"), pn_int(2LL)); pn_dict_set(_d997, pn_str("ret"), pn_str("int")); _d997; })); pn_dict_set(_d956, pn_str("bit_shr"), ({ PVal _d998 = pn_dict_new(); pn_dict_set(_d998, pn_str("min"), pn_int(2LL)); pn_dict_set(_d998, pn_str("max"), pn_int(2LL)); pn_dict_set(_d998, pn_str("ret"), pn_str("int")); _d998; })); pn_dict_set(_d956, pn_str("sqrt"), ({ PVal _d999 = pn_dict_new(); pn_dict_set(_d999, pn_str("min"), pn_int(1LL)); pn_dict_set(_d999, pn_str("max"), pn_int(1LL)); pn_dict_set(_d999, pn_str("ret"), pn_str("float")); _d999; })); pn_dict_set(_d956, pn_str("sin"), ({ PVal _d1000 = pn_dict_new(); pn_dict_set(_d1000, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1000, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1000, pn_str("ret"), pn_str("float")); _d1000; })); pn_dict_set(_d956, pn_str("cos"), ({ PVal _d1001 = pn_dict_new(); pn_dict_set(_d1001, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1001, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1001, pn_str("ret"), pn_str("float")); _d1001; })); pn_dict_set(_d956, pn_str("floor"), ({ PVal _d1002 = pn_dict_new(); pn_dict_set(_d1002, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1002, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1002, pn_str("ret"), pn_str("int")); _d1002; })); pn_dict_set(_d956, pn_str("ceil"), ({ PVal _d1003 = pn_dict_new(); pn_dict_set(_d1003, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1003, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1003, pn_str("ret"), pn_str("int")); _d1003; })); pn_dict_set(_d956, pn_str("exp"), ({ PVal _d1004 = pn_dict_new(); pn_dict_set(_d1004, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1004, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1004, pn_str("ret"), pn_str("float")); _d1004; })); pn_dict_set(_d956, pn_str("log"), ({ PVal _d1005 = pn_dict_new(); pn_dict_set(_d1005, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1005, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1005, pn_str("ret"), pn_str("float")); _d1005; })); pn_dict_set(_d956, pn_str("tan"), ({ PVal _d1006 = pn_dict_new(); pn_dict_set(_d1006, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1006, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1006, pn_str("ret"), pn_str("float")); _d1006; })); pn_dict_set(_d956, pn_str("asin"), ({ PVal _d1007 = pn_dict_new(); pn_dict_set(_d1007, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1007, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1007, pn_str("ret"), pn_str("float")); _d1007; })); pn_dict_set(_d956, pn_str("acos"), ({ PVal _d1008 = pn_dict_new(); pn_dict_set(_d1008, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1008, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1008, pn_str("ret"), pn_str("float")); _d1008; })); pn_dict_set(_d956, pn_str("atan"), ({ PVal _d1009 = pn_dict_new(); pn_dict_set(_d1009, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1009, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1009, pn_str("ret"), pn_str("float")); _d1009; })); pn_dict_set(_d956, pn_str("atan2"), ({ PVal _d1010 = pn_dict_new(); pn_dict_set(_d1010, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1010, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1010, pn_str("ret"), pn_str("float")); _d1010; })); pn_dict_set(_d956, pn_str("pow"), ({ PVal _d1011 = pn_dict_new(); pn_dict_set(_d1011, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1011, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1011, pn_str("ret"), pn_str("float")); _d1011; })); pn_dict_set(_d956, pn_str("round"), ({ PVal _d1012 = pn_dict_new(); pn_dict_set(_d1012, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1012, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1012, pn_str("ret"), pn_str("int")); _d1012; })); pn_dict_set(_d956, pn_str("tcp_listen"), ({ PVal _d1013 = pn_dict_new(); pn_dict_set(_d1013, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1013, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1013, pn_str("ret"), pn_str("int")); _d1013; })); pn_dict_set(_d956, pn_str("tcp_accept"), ({ PVal _d1014 = pn_dict_new(); pn_dict_set(_d1014, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1014, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1014, pn_str("ret"), pn_str("int")); _d1014; })); pn_dict_set(_d956, pn_str("tcp_connect"), ({ PVal _d1015 = pn_dict_new(); pn_dict_set(_d1015, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1015, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1015, pn_str("ret"), pn_str("int")); _d1015; })); pn_dict_set(_d956, pn_str("tcp_write"), ({ PVal _d1016 = pn_dict_new(); pn_dict_set(_d1016, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1016, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1016, pn_str("ret"), pn_str("int")); _d1016; })); pn_dict_set(_d956, pn_str("tcp_read"), ({ PVal _d1017 = pn_dict_new(); pn_dict_set(_d1017, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1017, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1017, pn_str("ret"), pn_str("string")); _d1017; })); pn_dict_set(_d956, pn_str("tcp_close"), ({ PVal _d1018 = pn_dict_new(); pn_dict_set(_d1018, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1018, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1018, pn_str("ret"), pn_str("null")); _d1018; })); pn_dict_set(_d956, pn_str("tcp_set_timeout"), ({ PVal _d1019 = pn_dict_new(); pn_dict_set(_d1019, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1019, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1019, pn_str("ret"), pn_str("null")); _d1019; })); pn_dict_set(_d956, pn_str("tcp_ready"), ({ PVal _d1020 = pn_dict_new(); pn_dict_set(_d1020, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1020, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1020, pn_str("ret"), pn_str("bool")); _d1020; })); pn_dict_set(_d956, pn_str("tcp_bound_port"), ({ PVal _d1021 = pn_dict_new(); pn_dict_set(_d1021, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1021, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1021, pn_str("ret"), pn_str("int")); _d1021; })); pn_dict_set(_d956, pn_str("fs_rename"), ({ PVal _d1022 = pn_dict_new(); pn_dict_set(_d1022, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1022, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1022, pn_str("ret"), pn_str("bool")); _d1022; })); pn_dict_set(_d956, pn_str("fs_is_dir"), ({ PVal _d1023 = pn_dict_new(); pn_dict_set(_d1023, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1023, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1023, pn_str("ret"), pn_str("bool")); _d1023; })); pn_dict_set(_d956, pn_str("fs_copy"), ({ PVal _d1024 = pn_dict_new(); pn_dict_set(_d1024, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1024, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1024, pn_str("ret"), pn_str("bool")); _d1024; })); pn_dict_set(_d956, pn_str("tcp_poll_many"), ({ PVal _d1025 = pn_dict_new(); pn_dict_set(_d1025, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1025, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1025, pn_str("ret"), pn_str("array")); _d1025; })); pn_dict_set(_d956, pn_str("env_set"), ({ PVal _d1026 = pn_dict_new(); pn_dict_set(_d1026, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1026, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1026, pn_str("ret"), pn_str("bool")); _d1026; })); pn_dict_set(_d956, pn_str("env_unset"), ({ PVal _d1027 = pn_dict_new(); pn_dict_set(_d1027, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1027, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1027, pn_str("ret"), pn_str("bool")); _d1027; })); pn_dict_set(_d956, pn_str("cwd"), ({ PVal _d1028 = pn_dict_new(); pn_dict_set(_d1028, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1028, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1028, pn_str("ret"), pn_str("string")); _d1028; })); pn_dict_set(_d956, pn_str("chdir"), ({ PVal _d1029 = pn_dict_new(); pn_dict_set(_d1029, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1029, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1029, pn_str("ret"), pn_str("bool")); _d1029; })); pn_dict_set(_d956, pn_str("getpid"), ({ PVal _d1030 = pn_dict_new(); pn_dict_set(_d1030, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1030, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1030, pn_str("ret"), pn_str("int")); _d1030; })); pn_dict_set(_d956, pn_str("mono_ns"), ({ PVal _d1031 = pn_dict_new(); pn_dict_set(_d1031, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1031, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1031, pn_str("ret"), pn_str("int")); _d1031; })); pn_dict_set(_d956, pn_str("random_bytes"), ({ PVal _d1032 = pn_dict_new(); pn_dict_set(_d1032, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1032, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1032, pn_str("ret"), pn_str("array")); _d1032; })); pn_dict_set(_d956, pn_str("random_int"), ({ PVal _d1033 = pn_dict_new(); pn_dict_set(_d1033, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1033, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1033, pn_str("ret"), pn_str("int")); _d1033; })); pn_dict_set(_d956, pn_str("sleep_ms"), ({ PVal _d1034 = pn_dict_new(); pn_dict_set(_d1034, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1034, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1034, pn_str("ret"), pn_str("null")); _d1034; })); pn_dict_set(_d956, pn_str("fs_remove"), ({ PVal _d1035 = pn_dict_new(); pn_dict_set(_d1035, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1035, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1035, pn_str("ret"), pn_str("bool")); _d1035; })); pn_dict_set(_d956, pn_str("fs_size"), ({ PVal _d1036 = pn_dict_new(); pn_dict_set(_d1036, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1036, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1036, pn_str("ret"), pn_str("int")); _d1036; })); pn_dict_set(_d956, pn_str("stdin_line"), ({ PVal _d1037 = pn_dict_new(); pn_dict_set(_d1037, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1037, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1037, pn_str("ret"), pn_str("any")); _d1037; })); pn_dict_set(_d956, pn_str("stdin_bytes"), ({ PVal _d1038 = pn_dict_new(); pn_dict_set(_d1038, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1038, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1038, pn_str("ret"), pn_str("string")); _d1038; })); pn_dict_set(_d956, pn_str("stdout_raw"), ({ PVal _d1039 = pn_dict_new(); pn_dict_set(_d1039, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1039, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1039, pn_str("ret"), pn_str("null")); _d1039; })); pn_dict_set(_d956, pn_str("process_run"), ({ PVal _d1040 = pn_dict_new(); pn_dict_set(_d1040, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1040, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1040, pn_str("ret"), pn_str("dict")); _d1040; })); pn_dict_set(_d956, pn_str("args"), ({ PVal _d1041 = pn_dict_new(); pn_dict_set(_d1041, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1041, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1041, pn_str("ret"), pn_str("array")); _d1041; })); pn_dict_set(_d956, pn_str("now"), ({ PVal _d1042 = pn_dict_new(); pn_dict_set(_d1042, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1042, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1042, pn_str("ret"), pn_str("float")); _d1042; })); pn_dict_set(_d956, pn_str("webgl_init"), ({ PVal _d1043 = pn_dict_new(); pn_dict_set(_d1043, pn_str("min"), pn_int(3LL)); pn_dict_set(_d1043, pn_str("max"), pn_int(3LL)); pn_dict_set(_d1043, pn_str("ret"), pn_str("bool")); _d1043; })); pn_dict_set(_d956, pn_str("webgl_viewport"), ({ PVal _d1044 = pn_dict_new(); pn_dict_set(_d1044, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1044, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1044, pn_str("ret"), pn_str("null")); _d1044; })); pn_dict_set(_d956, pn_str("webgl_canvas_width"), ({ PVal _d1045 = pn_dict_new(); pn_dict_set(_d1045, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1045, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1045, pn_str("ret"), pn_str("int")); _d1045; })); pn_dict_set(_d956, pn_str("webgl_canvas_height"), ({ PVal _d1046 = pn_dict_new(); pn_dict_set(_d1046, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1046, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1046, pn_str("ret"), pn_str("int")); _d1046; })); pn_dict_set(_d956, pn_str("webgl_clear_color"), ({ PVal _d1047 = pn_dict_new(); pn_dict_set(_d1047, pn_str("min"), pn_int(4LL)); pn_dict_set(_d1047, pn_str("max"), pn_int(4LL)); pn_dict_set(_d1047, pn_str("ret"), pn_str("null")); _d1047; })); pn_dict_set(_d956, pn_str("webgl_clear_depth"), ({ PVal _d1048 = pn_dict_new(); pn_dict_set(_d1048, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1048, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1048, pn_str("ret"), pn_str("null")); _d1048; })); pn_dict_set(_d956, pn_str("webgl_clear_stencil"), ({ PVal _d1049 = pn_dict_new(); pn_dict_set(_d1049, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1049, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1049, pn_str("ret"), pn_str("null")); _d1049; })); pn_dict_set(_d956, pn_str("webgl_auto_resize"), ({ PVal _d1050 = pn_dict_new(); pn_dict_set(_d1050, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1050, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1050, pn_str("ret"), pn_str("null")); _d1050; })); pn_dict_set(_d956, pn_str("webgl_clear"), ({ PVal _d1051 = pn_dict_new(); pn_dict_set(_d1051, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1051, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1051, pn_str("ret"), pn_str("null")); _d1051; })); pn_dict_set(_d956, pn_str("webgl_enable"), ({ PVal _d1052 = pn_dict_new(); pn_dict_set(_d1052, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1052, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1052, pn_str("ret"), pn_str("null")); _d1052; })); pn_dict_set(_d956, pn_str("webgl_disable"), ({ PVal _d1053 = pn_dict_new(); pn_dict_set(_d1053, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1053, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1053, pn_str("ret"), pn_str("null")); _d1053; })); pn_dict_set(_d956, pn_str("webgl_blend_func"), ({ PVal _d1054 = pn_dict_new(); pn_dict_set(_d1054, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1054, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1054, pn_str("ret"), pn_str("null")); _d1054; })); pn_dict_set(_d956, pn_str("webgl_blend_func_separate"), ({ PVal _d1055 = pn_dict_new(); pn_dict_set(_d1055, pn_str("min"), pn_int(4LL)); pn_dict_set(_d1055, pn_str("max"), pn_int(4LL)); pn_dict_set(_d1055, pn_str("ret"), pn_str("null")); _d1055; })); pn_dict_set(_d956, pn_str("webgl_depth_mask"), ({ PVal _d1056 = pn_dict_new(); pn_dict_set(_d1056, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1056, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1056, pn_str("ret"), pn_str("null")); _d1056; })); pn_dict_set(_d956, pn_str("webgl_color_mask"), ({ PVal _d1057 = pn_dict_new(); pn_dict_set(_d1057, pn_str("min"), pn_int(4LL)); pn_dict_set(_d1057, pn_str("max"), pn_int(4LL)); pn_dict_set(_d1057, pn_str("ret"), pn_str("null")); _d1057; })); pn_dict_set(_d956, pn_str("webgl_depth_func"), ({ PVal _d1058 = pn_dict_new(); pn_dict_set(_d1058, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1058, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1058, pn_str("ret"), pn_str("null")); _d1058; })); pn_dict_set(_d956, pn_str("webgl_cull_face"), ({ PVal _d1059 = pn_dict_new(); pn_dict_set(_d1059, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1059, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1059, pn_str("ret"), pn_str("null")); _d1059; })); pn_dict_set(_d956, pn_str("webgl_front_face"), ({ PVal _d1060 = pn_dict_new(); pn_dict_set(_d1060, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1060, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1060, pn_str("ret"), pn_str("null")); _d1060; })); pn_dict_set(_d956, pn_str("webgl_line_width"), ({ PVal _d1061 = pn_dict_new(); pn_dict_set(_d1061, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1061, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1061, pn_str("ret"), pn_str("null")); _d1061; })); pn_dict_set(_d956, pn_str("webgl_gl_error"), ({ PVal _d1062 = pn_dict_new(); pn_dict_set(_d1062, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1062, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1062, pn_str("ret"), pn_str("int")); _d1062; })); pn_dict_set(_d956, pn_str("webgl_viewport_auto"), ({ PVal _d1063 = pn_dict_new(); pn_dict_set(_d1063, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1063, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1063, pn_str("ret"), pn_str("null")); _d1063; })); pn_dict_set(_d956, pn_str("webgl_shader"), ({ PVal _d1064 = pn_dict_new(); pn_dict_set(_d1064, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1064, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1064, pn_str("ret"), pn_str("int")); _d1064; })); pn_dict_set(_d956, pn_str("webgl_program"), ({ PVal _d1065 = pn_dict_new(); pn_dict_set(_d1065, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1065, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1065, pn_str("ret"), pn_str("int")); _d1065; })); pn_dict_set(_d956, pn_str("webgl_use_program"), ({ PVal _d1066 = pn_dict_new(); pn_dict_set(_d1066, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1066, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1066, pn_str("ret"), pn_str("null")); _d1066; })); pn_dict_set(_d956, pn_str("webgl_uniform"), ({ PVal _d1067 = pn_dict_new(); pn_dict_set(_d1067, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1067, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1067, pn_str("ret"), pn_str("int")); _d1067; })); pn_dict_set(_d956, pn_str("webgl_attrib"), ({ PVal _d1068 = pn_dict_new(); pn_dict_set(_d1068, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1068, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1068, pn_str("ret"), pn_str("int")); _d1068; })); pn_dict_set(_d956, pn_str("webgl_uniform1i"), ({ PVal _d1069 = pn_dict_new(); pn_dict_set(_d1069, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1069, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1069, pn_str("ret"), pn_str("null")); _d1069; })); pn_dict_set(_d956, pn_str("webgl_uniform1f"), ({ PVal _d1070 = pn_dict_new(); pn_dict_set(_d1070, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1070, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1070, pn_str("ret"), pn_str("null")); _d1070; })); pn_dict_set(_d956, pn_str("webgl_uniform2f"), ({ PVal _d1071 = pn_dict_new(); pn_dict_set(_d1071, pn_str("min"), pn_int(3LL)); pn_dict_set(_d1071, pn_str("max"), pn_int(3LL)); pn_dict_set(_d1071, pn_str("ret"), pn_str("null")); _d1071; })); pn_dict_set(_d956, pn_str("webgl_uniform3f"), ({ PVal _d1072 = pn_dict_new(); pn_dict_set(_d1072, pn_str("min"), pn_int(4LL)); pn_dict_set(_d1072, pn_str("max"), pn_int(4LL)); pn_dict_set(_d1072, pn_str("ret"), pn_str("null")); _d1072; })); pn_dict_set(_d956, pn_str("webgl_uniform4f"), ({ PVal _d1073 = pn_dict_new(); pn_dict_set(_d1073, pn_str("min"), pn_int(5LL)); pn_dict_set(_d1073, pn_str("max"), pn_int(5LL)); pn_dict_set(_d1073, pn_str("ret"), pn_str("null")); _d1073; })); pn_dict_set(_d956, pn_str("webgl_uniform_matrix4"), ({ PVal _d1074 = pn_dict_new(); pn_dict_set(_d1074, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1074, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1074, pn_str("ret"), pn_str("null")); _d1074; })); pn_dict_set(_d956, pn_str("webgl_buffer"), ({ PVal _d1075 = pn_dict_new(); pn_dict_set(_d1075, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1075, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1075, pn_str("ret"), pn_str("int")); _d1075; })); pn_dict_set(_d956, pn_str("webgl_buffer_dynamic"), ({ PVal _d1076 = pn_dict_new(); pn_dict_set(_d1076, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1076, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1076, pn_str("ret"), pn_str("int")); _d1076; })); pn_dict_set(_d956, pn_str("webgl_buffer_update"), ({ PVal _d1077 = pn_dict_new(); pn_dict_set(_d1077, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1077, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1077, pn_str("ret"), pn_str("null")); _d1077; })); pn_dict_set(_d956, pn_str("webgl_index_buffer"), ({ PVal _d1078 = pn_dict_new(); pn_dict_set(_d1078, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1078, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1078, pn_str("ret"), pn_str("int")); _d1078; })); pn_dict_set(_d956, pn_str("webgl_bind_attrib"), ({ PVal _d1079 = pn_dict_new(); pn_dict_set(_d1079, pn_str("min"), pn_int(3LL)); pn_dict_set(_d1079, pn_str("max"), pn_int(3LL)); pn_dict_set(_d1079, pn_str("ret"), pn_str("null")); _d1079; })); pn_dict_set(_d956, pn_str("webgl_attrib_divisor"), ({ PVal _d1080 = pn_dict_new(); pn_dict_set(_d1080, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1080, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1080, pn_str("ret"), pn_str("null")); _d1080; })); pn_dict_set(_d956, pn_str("webgl_disable_attrib"), ({ PVal _d1081 = pn_dict_new(); pn_dict_set(_d1081, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1081, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1081, pn_str("ret"), pn_str("null")); _d1081; })); pn_dict_set(_d956, pn_str("webgl_delete_buffer"), ({ PVal _d1082 = pn_dict_new(); pn_dict_set(_d1082, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1082, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1082, pn_str("ret"), pn_str("null")); _d1082; })); pn_dict_set(_d956, pn_str("webgl_delete_shader"), ({ PVal _d1083 = pn_dict_new(); pn_dict_set(_d1083, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1083, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1083, pn_str("ret"), pn_str("null")); _d1083; })); pn_dict_set(_d956, pn_str("webgl_delete_program"), ({ PVal _d1084 = pn_dict_new(); pn_dict_set(_d1084, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1084, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1084, pn_str("ret"), pn_str("null")); _d1084; })); pn_dict_set(_d956, pn_str("webgl_texture_rgba"), ({ PVal _d1085 = pn_dict_new(); pn_dict_set(_d1085, pn_str("min"), pn_int(3LL)); pn_dict_set(_d1085, pn_str("max"), pn_int(3LL)); pn_dict_set(_d1085, pn_str("ret"), pn_str("int")); _d1085; })); pn_dict_set(_d956, pn_str("webgl_texture_empty"), ({ PVal _d1086 = pn_dict_new(); pn_dict_set(_d1086, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1086, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1086, pn_str("ret"), pn_str("int")); _d1086; })); pn_dict_set(_d956, pn_str("webgl_texture_params"), ({ PVal _d1087 = pn_dict_new(); pn_dict_set(_d1087, pn_str("min"), pn_int(5LL)); pn_dict_set(_d1087, pn_str("max"), pn_int(5LL)); pn_dict_set(_d1087, pn_str("ret"), pn_str("null")); _d1087; })); pn_dict_set(_d956, pn_str("webgl_bind_texture"), ({ PVal _d1088 = pn_dict_new(); pn_dict_set(_d1088, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1088, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1088, pn_str("ret"), pn_str("null")); _d1088; })); pn_dict_set(_d956, pn_str("webgl_delete_texture"), ({ PVal _d1089 = pn_dict_new(); pn_dict_set(_d1089, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1089, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1089, pn_str("ret"), pn_str("null")); _d1089; })); pn_dict_set(_d956, pn_str("webgl_framebuffer"), ({ PVal _d1090 = pn_dict_new(); pn_dict_set(_d1090, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1090, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1090, pn_str("ret"), pn_str("int")); _d1090; })); pn_dict_set(_d956, pn_str("webgl_bind_framebuffer"), ({ PVal _d1091 = pn_dict_new(); pn_dict_set(_d1091, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1091, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1091, pn_str("ret"), pn_str("null")); _d1091; })); pn_dict_set(_d956, pn_str("webgl_read_pixel"), ({ PVal _d1092 = pn_dict_new(); pn_dict_set(_d1092, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1092, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1092, pn_str("ret"), pn_str("array")); _d1092; })); pn_dict_set(_d956, pn_str("webgl_scissor"), ({ PVal _d1093 = pn_dict_new(); pn_dict_set(_d1093, pn_str("min"), pn_int(4LL)); pn_dict_set(_d1093, pn_str("max"), pn_int(4LL)); pn_dict_set(_d1093, pn_str("ret"), pn_str("null")); _d1093; })); pn_dict_set(_d956, pn_str("webgl_bind_index_buffer"), ({ PVal _d1094 = pn_dict_new(); pn_dict_set(_d1094, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1094, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1094, pn_str("ret"), pn_str("null")); _d1094; })); pn_dict_set(_d956, pn_str("webgl_draw_arrays"), ({ PVal _d1095 = pn_dict_new(); pn_dict_set(_d1095, pn_str("min"), pn_int(3LL)); pn_dict_set(_d1095, pn_str("max"), pn_int(3LL)); pn_dict_set(_d1095, pn_str("ret"), pn_str("null")); _d1095; })); pn_dict_set(_d956, pn_str("webgl_draw_arrays_instanced"), ({ PVal _d1096 = pn_dict_new(); pn_dict_set(_d1096, pn_str("min"), pn_int(4LL)); pn_dict_set(_d1096, pn_str("max"), pn_int(4LL)); pn_dict_set(_d1096, pn_str("ret"), pn_str("null")); _d1096; })); pn_dict_set(_d956, pn_str("webgl_draw_elements"), ({ PVal _d1097 = pn_dict_new(); pn_dict_set(_d1097, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1097, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1097, pn_str("ret"), pn_str("null")); _d1097; })); pn_dict_set(_d956, pn_str("webgl_draw_elements_instanced"), ({ PVal _d1098 = pn_dict_new(); pn_dict_set(_d1098, pn_str("min"), pn_int(3LL)); pn_dict_set(_d1098, pn_str("max"), pn_int(3LL)); pn_dict_set(_d1098, pn_str("ret"), pn_str("null")); _d1098; })); pn_dict_set(_d956, pn_str("webgl_animate"), ({ PVal _d1099 = pn_dict_new(); pn_dict_set(_d1099, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1099, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1099, pn_str("ret"), pn_str("null")); _d1099; })); pn_dict_set(_d956, pn_str("webgl_key_down"), ({ PVal _d1100 = pn_dict_new(); pn_dict_set(_d1100, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1100, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1100, pn_str("ret"), pn_str("bool")); _d1100; })); pn_dict_set(_d956, pn_str("webgl_mouse_down"), ({ PVal _d1101 = pn_dict_new(); pn_dict_set(_d1101, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1101, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1101, pn_str("ret"), pn_str("bool")); _d1101; })); pn_dict_set(_d956, pn_str("webgl_mouse_x"), ({ PVal _d1102 = pn_dict_new(); pn_dict_set(_d1102, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1102, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1102, pn_str("ret"), pn_str("float")); _d1102; })); pn_dict_set(_d956, pn_str("webgl_mouse_y"), ({ PVal _d1103 = pn_dict_new(); pn_dict_set(_d1103, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1103, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1103, pn_str("ret"), pn_str("float")); _d1103; })); pn_dict_set(_d956, pn_str("webgl_mouse_dx"), ({ PVal _d1104 = pn_dict_new(); pn_dict_set(_d1104, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1104, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1104, pn_str("ret"), pn_str("float")); _d1104; })); pn_dict_set(_d956, pn_str("webgl_mouse_dy"), ({ PVal _d1105 = pn_dict_new(); pn_dict_set(_d1105, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1105, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1105, pn_str("ret"), pn_str("float")); _d1105; })); pn_dict_set(_d956, pn_str("webgl_wheel"), ({ PVal _d1106 = pn_dict_new(); pn_dict_set(_d1106, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1106, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1106, pn_str("ret"), pn_str("float")); _d1106; })); pn_dict_set(_d956, pn_str("webgl_elapsed"), ({ PVal _d1107 = pn_dict_new(); pn_dict_set(_d1107, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1107, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1107, pn_str("ret"), pn_str("float")); _d1107; })); pn_dict_set(_d956, pn_str("webgl_fps"), ({ PVal _d1108 = pn_dict_new(); pn_dict_set(_d1108, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1108, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1108, pn_str("ret"), pn_str("float")); _d1108; })); pn_dict_set(_d956, pn_str("webgl_fullscreen"), ({ PVal _d1109 = pn_dict_new(); pn_dict_set(_d1109, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1109, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1109, pn_str("ret"), pn_str("null")); _d1109; })); pn_dict_set(_d956, pn_str("webgl_set_title"), ({ PVal _d1110 = pn_dict_new(); pn_dict_set(_d1110, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1110, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1110, pn_str("ret"), pn_str("null")); _d1110; })); pn_dict_set(_d956, pn_str("webgl_log"), ({ PVal _d1111 = pn_dict_new(); pn_dict_set(_d1111, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1111, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1111, pn_str("ret"), pn_str("null")); _d1111; })); pn_dict_set(_d956, pn_str("exit"), ({ PVal _d1112 = pn_dict_new(); pn_dict_set(_d1112, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1112, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1112, pn_str("ret"), pn_str("null")); _d1112; })); _d956; });
  return pn_null();
}

static PVal pf_m6_types_compatible(PVal pv_expected, PVal pv_actual) {
  if (pn_truthy(({ PVal _o1113 = ({ PVal _o1114 = ({ PVal _o1115 = ({ PVal _l1116 = pv_expected; PVal _r1116 = pn_str(""); pn_bool(pn_eq(_l1116, _r1116)); }); pn_truthy(_o1115) ? _o1115 : (({ PVal _l1117 = pv_expected; PVal _r1117 = pn_str("any"); pn_bool(pn_eq(_l1117, _r1117)); })); }); pn_truthy(_o1114) ? _o1114 : (({ PVal _l1118 = pv_actual; PVal _r1118 = pn_str(""); pn_bool(pn_eq(_l1118, _r1118)); })); }); pn_truthy(_o1113) ? _o1113 : (({ PVal _l1119 = pv_actual; PVal _r1119 = pn_str("any"); pn_bool(pn_eq(_l1119, _r1119)); })); }))) {
    return pn_bool(1);
  }
  if (pn_truthy(({ PVal _l1120 = pv_expected; PVal _r1120 = pv_actual; pn_bool(pn_eq(_l1120, _r1120)); }))) {
    return pn_bool(1);
  }
  if (pn_truthy(({ PVal _a1121 = ({ PVal _l1122 = pv_expected; PVal _r1122 = pn_str("float"); pn_bool(pn_eq(_l1122, _r1122)); }); pn_truthy(_a1121) ? (({ PVal _l1123 = pv_actual; PVal _r1123 = pn_str("int"); pn_bool(pn_eq(_l1123, _r1123)); })) : _a1121; }))) {
    return pn_bool(1);
  }
  return pn_bool(0);
  return pn_null();
}

static PVal pf_m6_make_checker(PVal pv_ctx) {
  return ({ PVal _d1124 = pn_dict_new(); pn_dict_set(_d1124, pn_str("ctx"), pv_ctx); pn_dict_set(_d1124, pn_str("scopes"), ({ PVal _l1125 = pn_list_new(); pn_list_push(_l1125, pn_dict_new()); _l1125; })); pn_dict_set(_d1124, pn_str("funcs"), pn_dict_new()); pn_dict_set(_d1124, pn_str("structs"), pn_dict_new()); pn_dict_set(_d1124, pn_str("builtins"), pf_m6_builtin_signatures()); pn_dict_set(_d1124, pn_str("ret_stack"), pn_list_new()); pn_dict_set(_d1124, pn_str("loop_depth"), pn_int(0LL)); _d1124; });
  return pn_null();
}

static PVal pf_m6_push_scope(PVal pv_c) {
  (void)(pn_list_push(pn_get(pv_c, pn_str("scopes")), pn_dict_new()));
  return pn_null();
}

static PVal pf_m6_pop_scope(PVal pv_c) {
  PVal pv_sc = pn_list_pop(pn_get(pv_c, pn_str("scopes")));
  if (pn_truthy(({ PVal _l1126 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r1126 = pn_int(1LL); pn_bool(pn_cmp(_l1126, _r1126) >= 0); }))) {
    { PVal _it1127 = pn_iter_keys(pv_sc); for (int64_t _i1127 = 0; _i1127 < _it1127.u.l->len; _i1127++) { PVal pv_name = _it1127.u.l->items[_i1127];
      PVal pv_info = pn_get(pv_sc, pv_name);
      if (pn_truthy(({ PVal _a1128 = ({ PVal _a1129 = pn_bool(!pn_truthy(pn_get(pv_info, pn_str("used")))); pn_truthy(_a1129) ? (pn_bool(!pn_truthy(pn_starts_with(pv_name, pn_str("_"))))) : _a1129; }); pn_truthy(_a1128) ? (({ PVal _l1130 = pn_get(pv_info, pn_str("kind")); PVal _r1130 = pn_str("var"); pn_bool(pn_eq(_l1130, _r1130)); })) : _a1128; }))) {
        (void)(pf_m1_report_warning(pn_get(pv_c, pn_str("ctx")), pn_str("W402"), ({ PVal _l1131 = ({ PVal _l1132 = pn_str("unused variable '"); PVal _r1132 = pv_name; pn_add(_l1132, _r1132); }); PVal _r1131 = pn_str("'"); pn_add(_l1131, _r1131); }), pn_get(pv_info, pn_str("line")), pn_get(pv_info, pn_str("col")), pn_str("prefix with '_' if intentionally unused")));
      }
    } }
  }
  return pn_null();
}

static PVal pf_m6_collect_names(PVal pv_c) {
  PVal pv_names = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1133 = pv_i; PVal _r1133 = pn_len(pn_get(pv_c, pn_str("scopes"))); pn_bool(pn_cmp(_l1133, _r1133) < 0); }))) {
    PVal pv_sc = pn_get(pn_get(pv_c, pn_str("scopes")), pv_i);
    { PVal _it1134 = pn_iter_keys(pv_sc); for (int64_t _i1134 = 0; _i1134 < _it1134.u.l->len; _i1134++) { PVal pv_k = _it1134.u.l->items[_i1134];
      (void)(pn_list_push(pv_names, pv_k));
    } }
    pv_i = ({ PVal _l1135 = pv_i; PVal _r1135 = pn_int(1LL); pn_add(_l1135, _r1135); });
  }
  { PVal _it1136 = pn_iter_keys(pn_get(pv_c, pn_str("funcs"))); for (int64_t _i1136 = 0; _i1136 < _it1136.u.l->len; _i1136++) { PVal pv_fk = _it1136.u.l->items[_i1136];
    (void)(pn_list_push(pv_names, pv_fk));
  } }
  { PVal _it1137 = pn_iter_keys(pn_get(pv_c, pn_str("builtins"))); for (int64_t _i1137 = 0; _i1137 < _it1137.u.l->len; _i1137++) { PVal pv_bk = _it1137.u.l->items[_i1137];
    (void)(pn_list_push(pv_names, pv_bk));
  } }
  return pv_names;
  return pn_null();
}

static PVal pf_m6_lookup_var(PVal pv_c, PVal pv_name) {
  PVal pv_i = ({ PVal _l1138 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r1138 = pn_int(1LL); pn_sub(_l1138, _r1138); });
  while (pn_truthy(({ PVal _l1139 = pv_i; PVal _r1139 = pn_int(0LL); pn_bool(pn_cmp(_l1139, _r1139) >= 0); }))) {
    PVal pv_sc = pn_get(pn_get(pv_c, pn_str("scopes")), pv_i);
    if (pn_truthy(pn_dict_has(pv_sc, pv_name))) {
      return pn_get(pv_sc, pv_name);
    }
    pv_i = ({ PVal _l1140 = pv_i; PVal _r1140 = pn_int(1LL); pn_sub(_l1140, _r1140); });
  }
  return pn_null();
  return pn_null();
}

static PVal pf_m6_define_var(PVal pv_c, PVal pv_name, PVal pv_ty, PVal pv_mutable, PVal pv_kind, PVal pv_line, PVal pv_col) {
  PVal pv_top = pn_get(pn_get(pv_c, pn_str("scopes")), ({ PVal _l1141 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r1141 = pn_int(1LL); pn_sub(_l1141, _r1141); }));
  if (pn_truthy(pn_dict_has(pv_top, pv_name))) {
    (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E302"), ({ PVal _l1142 = ({ PVal _l1143 = pn_str("duplicate declaration '"); PVal _r1143 = pv_name; pn_add(_l1143, _r1143); }); PVal _r1142 = pn_str("' in this scope"); pn_add(_l1142, _r1142); }), pv_line, pv_col, pn_str("choose a different variable name")));
    return pn_null();
  }
  if (pn_truthy(({ PVal _a1144 = ({ PVal _l1145 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r1145 = pn_int(1LL); pn_bool(pn_cmp(_l1145, _r1145) > 0); }); pn_truthy(_a1144) ? (({ PVal _l1146 = pf_m6_lookup_var(pv_c, pv_name); PVal _r1146 = pn_null(); pn_bool(!pn_eq(_l1146, _r1146)); })) : _a1144; }))) {
    (void)(pf_m1_report_warning(pn_get(pv_c, pn_str("ctx")), pn_str("W403"), ({ PVal _l1147 = ({ PVal _l1148 = pn_str("variable '"); PVal _r1148 = pv_name; pn_add(_l1148, _r1148); }); PVal _r1147 = pn_str("' shadows an outer binding"); pn_add(_l1147, _r1147); }), pv_line, pv_col, pn_str("rename it to avoid confusion")));
  }
  pn_set(pv_top, pv_name, ({ PVal _d1149 = pn_dict_new(); pn_dict_set(_d1149, pn_str("ty"), pv_ty); pn_dict_set(_d1149, pn_str("mutable"), pv_mutable); pn_dict_set(_d1149, pn_str("used"), pn_bool(0)); pn_dict_set(_d1149, pn_str("kind"), pv_kind); pn_dict_set(_d1149, pn_str("line"), pv_line); pn_dict_set(_d1149, pn_str("col"), pv_col); _d1149; }));
  return pn_null();
}

static PVal pf_m6_always_returns(PVal pv_stmts) {
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1150 = pv_i; PVal _r1150 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1150, _r1150) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _o1151 = ({ PVal _l1152 = pn_get(pv_s, pn_str("k")); PVal _r1152 = pn_str("Return"); pn_bool(pn_eq(_l1152, _r1152)); }); pn_truthy(_o1151) ? _o1151 : (({ PVal _l1153 = pn_get(pv_s, pn_str("k")); PVal _r1153 = pn_str("Throw"); pn_bool(pn_eq(_l1153, _r1153)); })); }))) {
      return pn_bool(1);
    }
    if (pn_truthy(({ PVal _a1154 = ({ PVal _l1155 = pn_get(pv_s, pn_str("k")); PVal _r1155 = pn_str("If"); pn_bool(pn_eq(_l1155, _r1155)); }); pn_truthy(_a1154) ? (({ PVal _l1156 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r1156 = pn_int(0LL); pn_bool(pn_cmp(_l1156, _r1156) > 0); })) : _a1154; }))) {
      if (pn_truthy(({ PVal _a1157 = pf_m6_always_returns(pn_get(pv_s, pn_str("then"))); pn_truthy(_a1157) ? (pf_m6_always_returns(pn_get(pv_s, pn_str("else")))) : _a1157; }))) {
        return pn_bool(1);
      }
    }
    if (pn_truthy(({ PVal _l1158 = pn_get(pv_s, pn_str("k")); PVal _r1158 = pn_str("Match"); pn_bool(pn_eq(_l1158, _r1158)); }))) {
      PVal pv_arms = pn_get(pv_s, pn_str("arms"));
      PVal pv_has_wild = pn_bool(0);
      PVal pv_all_ret = pn_bool(1);
      PVal pv_ai = pn_int(0LL);
      while (pn_truthy(({ PVal _l1159 = pv_ai; PVal _r1159 = pn_len(pv_arms); pn_bool(pn_cmp(_l1159, _r1159) < 0); }))) {
        if (pn_truthy(pn_get(pn_get(pv_arms, pv_ai), pn_str("wild")))) {
          pv_has_wild = pn_bool(1);
        }
        if (pn_truthy(pn_bool(!pn_truthy(pf_m6_always_returns(pn_get(pn_get(pv_arms, pv_ai), pn_str("body"))))))) {
          pv_all_ret = pn_bool(0);
        }
        pv_ai = ({ PVal _l1160 = pv_ai; PVal _r1160 = pn_int(1LL); pn_add(_l1160, _r1160); });
      }
      if (pn_truthy(({ PVal _a1161 = pv_has_wild; pn_truthy(_a1161) ? (pv_all_ret) : _a1161; }))) {
        return pn_bool(1);
      }
    }
    if (pn_truthy(({ PVal _l1162 = pn_get(pv_s, pn_str("k")); PVal _r1162 = pn_str("Try"); pn_bool(pn_eq(_l1162, _r1162)); }))) {
      if (pn_truthy(({ PVal _a1163 = pn_dict_has(pv_s, pn_str("finally")); pn_truthy(_a1163) ? (pf_m6_always_returns(pn_get(pv_s, pn_str("finally")))) : _a1163; }))) {
        return pn_bool(1);
      }
      PVal pv_hc = ({ PVal _a1164 = pn_dict_has(pv_s, pn_str("has_catch")); pn_truthy(_a1164) ? (pn_get(pv_s, pn_str("has_catch"))) : _a1164; });
      if (pn_truthy(pv_hc)) {
        if (pn_truthy(({ PVal _a1165 = pf_m6_always_returns(pn_get(pv_s, pn_str("body"))); pn_truthy(_a1165) ? (pf_m6_always_returns(pn_get(pv_s, pn_str("catch")))) : _a1165; }))) {
          return pn_bool(1);
        }
      } else {
        if (pn_truthy(pf_m6_always_returns(pn_get(pv_s, pn_str("body"))))) {
          return pn_bool(1);
        }
      }
    }
    pv_i = ({ PVal _l1166 = pv_i; PVal _r1166 = pn_int(1LL); pn_add(_l1166, _r1166); });
  }
  return pn_bool(0);
  return pn_null();
}

static PVal pf_m6_check(PVal pv_ctx, PVal pv_prog) {
  PVal pv_c = pf_m6_make_checker(pv_ctx);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1167 = pv_i; PVal _r1167 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1167, _r1167) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1168 = pn_get(pv_s, pn_str("k")); PVal _r1168 = pn_str("Fn"); pn_bool(pn_eq(_l1168, _r1168)); }))) {
      PVal pv_fname = pn_get(pv_s, pn_str("name"));
      if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("funcs")), pv_fname))) {
        (void)(pf_m1_report_error(pv_ctx, pn_str("E302"), ({ PVal _l1169 = ({ PVal _l1170 = pn_str("duplicate function '"); PVal _r1170 = pv_fname; pn_add(_l1170, _r1170); }); PVal _r1169 = pn_str("'"); pn_add(_l1169, _r1169); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("rename one of the functions")));
      } else {
        PVal pv_ptypes = pn_list_new();
        PVal pv_j = pn_int(0LL);
        while (pn_truthy(({ PVal _l1171 = pv_j; PVal _r1171 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l1171, _r1171) < 0); }))) {
          (void)(pn_list_push(pv_ptypes, pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_j), pn_str("ty"))));
          pv_j = ({ PVal _l1172 = pv_j; PVal _r1172 = pn_int(1LL); pn_add(_l1172, _r1172); });
        }
        pn_set(pn_get(pv_c, pn_str("funcs")), pv_fname, ({ PVal _d1173 = pn_dict_new(); pn_dict_set(_d1173, pn_str("params"), pv_ptypes); pn_dict_set(_d1173, pn_str("ret"), pn_get(pv_s, pn_str("ret"))); pn_dict_set(_d1173, pn_str("line"), pn_get(pv_s, pn_str("line"))); pn_dict_set(_d1173, pn_str("col"), pn_get(pv_s, pn_str("col"))); _d1173; }));
      }
    } else {
      if (pn_truthy(({ PVal _l1174 = pn_get(pv_s, pn_str("k")); PVal _r1174 = pn_str("Struct"); pn_bool(pn_eq(_l1174, _r1174)); }))) {
        PVal pv_sname = pn_get(pv_s, pn_str("name"));
        if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("structs")), pv_sname))) {
          (void)(pf_m1_report_error(pv_ctx, pn_str("E302"), ({ PVal _l1175 = ({ PVal _l1176 = pn_str("duplicate struct '"); PVal _r1176 = pv_sname; pn_add(_l1176, _r1176); }); PVal _r1175 = pn_str("'"); pn_add(_l1175, _r1175); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("rename one of the structs")));
        } else {
          PVal pv_seen_fields = pn_dict_new();
          PVal pv_fi = pn_int(0LL);
          while (pn_truthy(({ PVal _l1177 = pv_fi; PVal _r1177 = pn_len(pn_get(pv_s, pn_str("fields"))); pn_bool(pn_cmp(_l1177, _r1177) < 0); }))) {
            PVal pv_fld = pn_get(pn_get(pv_s, pn_str("fields")), pv_fi);
            PVal pv_flname = pn_get(pv_fld, pn_str("name"));
            if (pn_truthy(pn_dict_has(pv_seen_fields, pv_flname))) {
              (void)(pf_m1_report_error(pv_ctx, pn_str("E312"), ({ PVal _l1178 = ({ PVal _l1179 = ({ PVal _l1180 = ({ PVal _l1181 = pn_str("duplicate field '"); PVal _r1181 = pv_flname; pn_add(_l1181, _r1181); }); PVal _r1180 = pn_str("' in struct '"); pn_add(_l1180, _r1180); }); PVal _r1179 = pv_sname; pn_add(_l1179, _r1179); }); PVal _r1178 = pn_str("'"); pn_add(_l1178, _r1178); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("remove or rename the duplicate field")));
            } else {
              pn_set(pv_seen_fields, pv_flname, pn_bool(1));
            }
            pv_fi = ({ PVal _l1182 = pv_fi; PVal _r1182 = pn_int(1LL); pn_add(_l1182, _r1182); });
          }
          pn_set(pn_get(pv_c, pn_str("structs")), pv_sname, pn_get(pv_s, pn_str("fields")));
        }
      } else {
        if (pn_truthy(({ PVal _l1183 = pn_get(pv_s, pn_str("k")); PVal _r1183 = pn_str("Import"); pn_bool(pn_eq(_l1183, _r1183)); }))) {
          PVal pv_imported_sigs = pn_null();
          if (pn_truthy(({ PVal _a1184 = ({ PVal _a1185 = ({ PVal _a1186 = ({ PVal _a1187 = pn_dict_has(pv_ctx, pn_str("path")); pn_truthy(_a1187) ? (({ PVal _l1188 = pn_len(pn_get(pv_ctx, pn_str("path"))); PVal _r1188 = pn_int(0LL); pn_bool(pn_cmp(_l1188, _r1188) > 0); })) : _a1187; }); pn_truthy(_a1186) ? (pn_bool(!pn_truthy(pn_starts_with(pn_get(pv_ctx, pn_str("path")), pn_str("<"))))) : _a1186; }); pn_truthy(_a1185) ? (pn_dict_has(pv_s, pn_str("path"))) : _a1185; }); pn_truthy(_a1184) ? (({ PVal _l1189 = pn_len(pn_get(pv_s, pn_str("path"))); PVal _r1189 = pn_int(0LL); pn_bool(pn_cmp(_l1189, _r1189) > 0); })) : _a1184; }))) {
            PVal pv_dep = pf_m6_chk_resolve_module(pn_get(pv_ctx, pn_str("path")), pn_get(pv_s, pn_str("path")));
            PVal pv_vis = pn_dict_new();
            pv_imported_sigs = pf_m6_chk_load_exports(pv_dep, pv_vis);
          }
          PVal pv_aliases = pn_null();
          if (pn_truthy(pn_dict_has(pv_s, pn_str("aliases")))) {
            pv_aliases = pn_get(pv_s, pn_str("aliases"));
          }
          PVal pv_ni = pn_int(0LL);
          while (pn_truthy(({ PVal _l1190 = pv_ni; PVal _r1190 = pn_len(pn_get(pv_s, pn_str("names"))); pn_bool(pn_cmp(_l1190, _r1190) < 0); }))) {
            PVal pv_nm = pn_get(pn_get(pv_s, pn_str("names")), pv_ni);
            PVal pv_orig = pv_nm;
            if (pn_truthy(({ PVal _a1191 = ({ PVal _l1192 = pv_aliases; PVal _r1192 = pn_null(); pn_bool(!pn_eq(_l1192, _r1192)); }); pn_truthy(_a1191) ? (pn_dict_has(pv_aliases, pv_nm)) : _a1191; }))) {
              pv_orig = pn_get(pv_aliases, pv_nm);
            }
            if (pn_truthy(({ PVal _a1193 = ({ PVal _l1194 = pv_imported_sigs; PVal _r1194 = pn_null(); pn_bool(!pn_eq(_l1194, _r1194)); }); pn_truthy(_a1193) ? (pn_dict_has(pn_get(pv_imported_sigs, pn_str("fns")), pv_orig)) : _a1193; }))) {
              if (pn_truthy(pn_bool(!pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("funcs")), pv_nm))))) {
                pn_set(pn_get(pv_c, pn_str("funcs")), pv_nm, pn_get(pn_get(pv_imported_sigs, pn_str("fns")), pv_orig));
              }
              (void)(pf_m6_define_var(pv_c, pv_nm, pn_str("fn"), pn_bool(0), pn_str("import"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
            } else {
              if (pn_truthy(({ PVal _a1195 = ({ PVal _l1196 = pv_imported_sigs; PVal _r1196 = pn_null(); pn_bool(!pn_eq(_l1196, _r1196)); }); pn_truthy(_a1195) ? (pn_dict_has(pn_get(pv_imported_sigs, pn_str("vars")), pv_orig)) : _a1195; }))) {
                (void)(pf_m6_define_var(pv_c, pv_nm, pn_get(pn_get(pv_imported_sigs, pn_str("vars")), pv_orig), pn_bool(0), pn_str("import"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
              } else {
                (void)(pf_m6_define_var(pv_c, pv_nm, pn_str("any"), pn_bool(0), pn_str("import"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
              }
            }
            pv_ni = ({ PVal _l1197 = pv_ni; PVal _r1197 = pn_int(1LL); pn_add(_l1197, _r1197); });
          }
        }
      }
    }
    pv_i = ({ PVal _l1198 = pv_i; PVal _r1198 = pn_int(1LL); pn_add(_l1198, _r1198); });
  }
  (void)(pf_m6_check_stmts(pv_c, pv_stmts));
  return pn_null();
}

static PVal pf_m6_check_stmts(PVal pv_c, PVal pv_stmts) {
  PVal pv_terminated = pn_bool(0);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1199 = pv_i; PVal _r1199 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1199, _r1199) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(pv_terminated)) {
      (void)(pf_m1_report_warning(pn_get(pv_c, pn_str("ctx")), pn_str("W401"), pn_str("unreachable code"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("remove dead statements after return/break/continue/throw")));
      break;
    }
    (void)(pf_m6_check_stmt(pv_c, pv_s));
    if (pn_truthy(({ PVal _o1200 = ({ PVal _o1201 = ({ PVal _o1202 = ({ PVal _l1203 = pn_get(pv_s, pn_str("k")); PVal _r1203 = pn_str("Return"); pn_bool(pn_eq(_l1203, _r1203)); }); pn_truthy(_o1202) ? _o1202 : (({ PVal _l1204 = pn_get(pv_s, pn_str("k")); PVal _r1204 = pn_str("Break"); pn_bool(pn_eq(_l1204, _r1204)); })); }); pn_truthy(_o1201) ? _o1201 : (({ PVal _l1205 = pn_get(pv_s, pn_str("k")); PVal _r1205 = pn_str("Continue"); pn_bool(pn_eq(_l1205, _r1205)); })); }); pn_truthy(_o1200) ? _o1200 : (({ PVal _l1206 = pn_get(pv_s, pn_str("k")); PVal _r1206 = pn_str("Throw"); pn_bool(pn_eq(_l1206, _r1206)); })); }))) {
      pv_terminated = pn_bool(1);
    }
    pv_i = ({ PVal _l1207 = pv_i; PVal _r1207 = pn_int(1LL); pn_add(_l1207, _r1207); });
  }
  return pn_null();
}

static PVal pf_m6_check_stmt(PVal pv_c, PVal pv_s) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l1208 = pv_k; PVal _r1208 = pn_str("Let"); pn_bool(pn_eq(_l1208, _r1208)); }))) {
    PVal pv_vt = pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("val")));
    PVal pv_declared = pn_get(pv_s, pn_str("ty"));
    if (pn_truthy(({ PVal _a1209 = ({ PVal _l1210 = pv_declared; PVal _r1210 = pn_str(""); pn_bool(!pn_eq(_l1210, _r1210)); }); pn_truthy(_a1209) ? (pn_bool(!pn_truthy(pf_m6_types_compatible(pv_declared, pv_vt)))) : _a1209; }))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1211 = ({ PVal _l1212 = ({ PVal _l1213 = ({ PVal _l1214 = ({ PVal _l1215 = pn_str("type mismatch for '"); PVal _r1215 = pn_get(pv_s, pn_str("name")); pn_add(_l1215, _r1215); }); PVal _r1214 = pn_str("': expected "); pn_add(_l1214, _r1214); }); PVal _r1213 = pv_declared; pn_add(_l1213, _r1213); }); PVal _r1212 = pn_str(", got "); pn_add(_l1212, _r1212); }); PVal _r1211 = pv_vt; pn_add(_l1211, _r1211); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("change the value or type annotation")));
    }
    if (pn_truthy(({ PVal _l1216 = pv_declared; PVal _r1216 = pn_str(""); pn_bool(pn_eq(_l1216, _r1216)); }))) {
      pv_declared = pv_vt;
    }
    if (pn_truthy(({ PVal _l1217 = pv_declared; PVal _r1217 = pn_str(""); pn_bool(pn_eq(_l1217, _r1217)); }))) {
      pv_declared = pn_str("any");
    }
    (void)(pf_m6_define_var(pv_c, pn_get(pv_s, pn_str("name")), pv_declared, pn_get(pv_s, pn_str("mutable")), pn_str("var"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1218 = pv_k; PVal _r1218 = pn_str("Assign"); pn_bool(pn_eq(_l1218, _r1218)); }))) {
    PVal pv_rhs_ty = pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("val")));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    if (pn_truthy(({ PVal _l1219 = pn_get(pv_tgt, pn_str("k")); PVal _r1219 = pn_str("Ident"); pn_bool(pn_eq(_l1219, _r1219)); }))) {
      PVal pv_info = pf_m6_lookup_var(pv_c, pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l1220 = pv_info; PVal _r1220 = pn_null(); pn_bool(pn_eq(_l1220, _r1220)); }))) {
        PVal pv_hint = pf_m1_suggest_identifier(pn_get(pv_tgt, pn_str("name")), pf_m6_collect_names(pv_c));
        PVal pv_hmsg = ({ PVal _l1221 = ({ PVal _l1222 = ({ PVal _l1223 = ({ PVal _l1224 = pn_str("declare '"); PVal _r1224 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1224, _r1224); }); PVal _r1223 = pn_str("' with 'var "); pn_add(_l1223, _r1223); }); PVal _r1222 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1222, _r1222); }); PVal _r1221 = pn_str(" = ...'"); pn_add(_l1221, _r1221); });
        if (pn_truthy(({ PVal _l1225 = pv_hint; PVal _r1225 = pn_str(""); pn_bool(!pn_eq(_l1225, _r1225)); }))) {
          pv_hmsg = ({ PVal _l1226 = ({ PVal _l1227 = pn_str("did you mean '"); PVal _r1227 = pv_hint; pn_add(_l1227, _r1227); }); PVal _r1226 = pn_str("'?"); pn_add(_l1226, _r1226); });
        }
        (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E301"), ({ PVal _l1228 = ({ PVal _l1229 = pn_str("undefined variable '"); PVal _r1229 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1229, _r1229); }); PVal _r1228 = pn_str("'"); pn_add(_l1228, _r1228); }), pn_get(pv_tgt, pn_str("line")), pn_get(pv_tgt, pn_str("col")), pv_hmsg));
        return pn_null();
      }
      pn_set(pv_info, pn_str("used"), pn_bool(1));
      if (pn_truthy(pn_bool(!pn_truthy(pn_get(pv_info, pn_str("mutable")))))) {
        (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E303"), ({ PVal _l1230 = ({ PVal _l1231 = pn_str("cannot assign to immutable variable '"); PVal _r1231 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1231, _r1231); }); PVal _r1230 = pn_str("'"); pn_add(_l1230, _r1230); }), pn_get(pv_tgt, pn_str("line")), pn_get(pv_tgt, pn_str("col")), ({ PVal _l1232 = ({ PVal _l1233 = pn_str("declare it with 'var "); PVal _r1233 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1233, _r1233); }); PVal _r1232 = pn_str(" = ...' to allow mutation"); pn_add(_l1232, _r1232); })));
      }
      if (pn_truthy(pn_bool(!pn_truthy(pf_m6_types_compatible(pn_get(pv_info, pn_str("ty")), pv_rhs_ty))))) {
        (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1234 = ({ PVal _l1235 = ({ PVal _l1236 = ({ PVal _l1237 = ({ PVal _l1238 = pn_str("cannot assign "); PVal _r1238 = pv_rhs_ty; pn_add(_l1238, _r1238); }); PVal _r1237 = pn_str(" to '"); pn_add(_l1237, _r1237); }); PVal _r1236 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1236, _r1236); }); PVal _r1235 = pn_str("' of type "); pn_add(_l1235, _r1235); }); PVal _r1234 = pn_get(pv_info, pn_str("ty")); pn_add(_l1234, _r1234); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("ensure assigned value matches declared type")));
      }
      if (pn_truthy(({ PVal _a1239 = ({ PVal _l1240 = pn_get(pv_s, pn_str("op")); PVal _r1240 = pn_str("/="); pn_bool(pn_eq(_l1240, _r1240)); }); pn_truthy(_a1239) ? (({ PVal _o1241 = ({ PVal _l1242 = pn_get(pv_info, pn_str("ty")); PVal _r1242 = pn_str("float"); pn_bool(pn_eq(_l1242, _r1242)); }); pn_truthy(_o1241) ? _o1241 : (({ PVal _l1243 = pv_rhs_ty; PVal _r1243 = pn_str("float"); pn_bool(pn_eq(_l1243, _r1243)); })); })) : _a1239; }))) {
        pn_set(pv_s, pn_str("div_float"), pn_bool(1));
      }
    } else {
      if (pn_truthy(({ PVal _l1244 = pn_get(pv_tgt, pn_str("k")); PVal _r1244 = pn_str("Index"); pn_bool(pn_eq(_l1244, _r1244)); }))) {
        (void)(pf_m6_check_expr(pv_c, pn_get(pv_tgt, pn_str("obj"))));
        (void)(pf_m6_check_expr(pv_c, pn_get(pv_tgt, pn_str("idx"))));
        if (pn_truthy(({ PVal _a1245 = ({ PVal _l1246 = pn_get(pv_s, pn_str("op")); PVal _r1246 = pn_str("/="); pn_bool(pn_eq(_l1246, _r1246)); }); pn_truthy(_a1245) ? (({ PVal _l1247 = pv_rhs_ty; PVal _r1247 = pn_str("float"); pn_bool(pn_eq(_l1247, _r1247)); })) : _a1245; }))) {
          pn_set(pv_s, pn_str("div_float"), pn_bool(1));
        }
      } else {
        if (pn_truthy(({ PVal _l1248 = pn_get(pv_tgt, pn_str("k")); PVal _r1248 = pn_str("Field"); pn_bool(pn_eq(_l1248, _r1248)); }))) {
          (void)(pf_m6_check_expr(pv_c, pn_get(pv_tgt, pn_str("obj"))));
          if (pn_truthy(({ PVal _a1249 = ({ PVal _l1250 = pn_get(pv_s, pn_str("op")); PVal _r1250 = pn_str("/="); pn_bool(pn_eq(_l1250, _r1250)); }); pn_truthy(_a1249) ? (({ PVal _l1251 = pv_rhs_ty; PVal _r1251 = pn_str("float"); pn_bool(pn_eq(_l1251, _r1251)); })) : _a1249; }))) {
            pn_set(pv_s, pn_str("div_float"), pn_bool(1));
          }
        }
      }
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1252 = pv_k; PVal _r1252 = pn_str("Fn"); pn_bool(pn_eq(_l1252, _r1252)); }))) {
    (void)(pf_m6_push_scope(pv_c));
    (void)(pn_list_push(pn_get(pv_c, pn_str("ret_stack")), pn_get(pv_s, pn_str("ret"))));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1253 = pv_i; PVal _r1253 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l1253, _r1253) < 0); }))) {
      PVal pv_prm = pn_get(pn_get(pv_s, pn_str("params")), pv_i);
      (void)(pf_m6_define_var(pv_c, pn_get(pv_prm, pn_str("name")), pn_get(pv_prm, pn_str("ty")), pn_bool(1), pn_str("param"), pn_get(pv_prm, pn_str("line")), pn_get(pv_prm, pn_str("col"))));
      pv_i = ({ PVal _l1254 = pv_i; PVal _r1254 = pn_int(1LL); pn_add(_l1254, _r1254); });
    }
    (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    if (pn_truthy(({ PVal _a1255 = ({ PVal _a1256 = ({ PVal _l1257 = pn_get(pv_s, pn_str("ret")); PVal _r1257 = pn_str("any"); pn_bool(!pn_eq(_l1257, _r1257)); }); pn_truthy(_a1256) ? (({ PVal _l1258 = pn_get(pv_s, pn_str("ret")); PVal _r1258 = pn_str("null"); pn_bool(!pn_eq(_l1258, _r1258)); })) : _a1256; }); pn_truthy(_a1255) ? (pn_bool(!pn_truthy(pf_m6_always_returns(pn_get(pv_s, pn_str("body")))))) : _a1255; }))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E308"), ({ PVal _l1259 = ({ PVal _l1260 = ({ PVal _l1261 = pn_str("function '"); PVal _r1261 = pn_get(pv_s, pn_str("name")); pn_add(_l1261, _r1261); }); PVal _r1260 = pn_str("' may exit without returning "); pn_add(_l1260, _r1260); }); PVal _r1259 = pn_get(pv_s, pn_str("ret")); pn_add(_l1259, _r1259); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("add a 'return' statement on every path")));
    }
    (void)(pn_list_pop(pn_get(pv_c, pn_str("ret_stack"))));
    (void)(pf_m6_pop_scope(pv_c));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1262 = pv_k; PVal _r1262 = pn_str("Return"); pn_bool(pn_eq(_l1262, _r1262)); }))) {
    if (pn_truthy(({ PVal _l1263 = pn_len(pn_get(pv_c, pn_str("ret_stack"))); PVal _r1263 = pn_int(0LL); pn_bool(pn_eq(_l1263, _r1263)); }))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E310"), pn_str("'return' outside of function"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("only use 'return' inside an 'fn' body")));
      return pn_null();
    }
    PVal pv_expected = pn_get(pn_get(pv_c, pn_str("ret_stack")), ({ PVal _l1264 = pn_len(pn_get(pv_c, pn_str("ret_stack"))); PVal _r1264 = pn_int(1LL); pn_sub(_l1264, _r1264); }));
    PVal pv_actual = pn_str("null");
    if (pn_truthy(({ PVal _l1265 = pn_get(pv_s, pn_str("val")); PVal _r1265 = pn_null(); pn_bool(!pn_eq(_l1265, _r1265)); }))) {
      pv_actual = pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("val")));
    }
    if (pn_truthy(pn_bool(!pn_truthy(pf_m6_types_compatible(pv_expected, pv_actual))))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E307"), ({ PVal _l1266 = ({ PVal _l1267 = ({ PVal _l1268 = pn_str("return type mismatch: expected "); PVal _r1268 = pv_expected; pn_add(_l1268, _r1268); }); PVal _r1267 = pn_str(", got "); pn_add(_l1267, _r1267); }); PVal _r1266 = pv_actual; pn_add(_l1266, _r1266); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), ({ PVal _l1269 = pn_str("return a value of type "); PVal _r1269 = pv_expected; pn_add(_l1269, _r1269); })));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _o1270 = ({ PVal _l1271 = pv_k; PVal _r1271 = pn_str("Break"); pn_bool(pn_eq(_l1271, _r1271)); }); pn_truthy(_o1270) ? _o1270 : (({ PVal _l1272 = pv_k; PVal _r1272 = pn_str("Continue"); pn_bool(pn_eq(_l1272, _r1272)); })); }))) {
    if (pn_truthy(({ PVal _l1273 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1273 = pn_int(0LL); pn_bool(pn_eq(_l1273, _r1273)); }))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E310"), ({ PVal _l1274 = ({ PVal _l1275 = pn_str("'"); PVal _r1275 = pn_lower(pv_k); pn_add(_l1275, _r1275); }); PVal _r1274 = pn_str("' outside of loop"); pn_add(_l1274, _r1274); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("use inside 'while' or 'for'")));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1276 = pv_k; PVal _r1276 = pn_str("If"); pn_bool(pn_eq(_l1276, _r1276)); }))) {
    PVal pv_ct = pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("cond")));
    if (pn_truthy(({ PVal _a1277 = ({ PVal _l1278 = pv_ct; PVal _r1278 = pn_str("any"); pn_bool(!pn_eq(_l1278, _r1278)); }); pn_truthy(_a1277) ? (({ PVal _l1279 = pv_ct; PVal _r1279 = pn_str("bool"); pn_bool(!pn_eq(_l1279, _r1279)); })) : _a1277; }))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1280 = pn_str("condition must be bool, got "); PVal _r1280 = pv_ct; pn_add(_l1280, _r1280); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("use a boolean comparison")));
    }
    (void)(pf_m6_push_scope(pv_c));
    (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("then"))));
    (void)(pf_m6_pop_scope(pv_c));
    if (pn_truthy(({ PVal _l1281 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r1281 = pn_int(0LL); pn_bool(pn_cmp(_l1281, _r1281) > 0); }))) {
      (void)(pf_m6_push_scope(pv_c));
      (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("else"))));
      (void)(pf_m6_pop_scope(pv_c));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1282 = pv_k; PVal _r1282 = pn_str("While"); pn_bool(pn_eq(_l1282, _r1282)); }))) {
    PVal pv_ct = pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("cond")));
    if (pn_truthy(({ PVal _a1283 = ({ PVal _l1284 = pv_ct; PVal _r1284 = pn_str("any"); pn_bool(!pn_eq(_l1284, _r1284)); }); pn_truthy(_a1283) ? (({ PVal _l1285 = pv_ct; PVal _r1285 = pn_str("bool"); pn_bool(!pn_eq(_l1285, _r1285)); })) : _a1283; }))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1286 = pn_str("while condition must be bool, got "); PVal _r1286 = pv_ct; pn_add(_l1286, _r1286); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("use a boolean expression")));
    }
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l1287 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1287 = pn_int(1LL); pn_add(_l1287, _r1287); }));
    (void)(pf_m6_push_scope(pv_c));
    (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    (void)(pf_m6_pop_scope(pv_c));
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l1288 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1288 = pn_int(1LL); pn_sub(_l1288, _r1288); }));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1289 = pv_k; PVal _r1289 = pn_str("For"); pn_bool(pn_eq(_l1289, _r1289)); }))) {
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("iter"))));
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l1290 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1290 = pn_int(1LL); pn_add(_l1290, _r1290); }));
    (void)(pf_m6_push_scope(pv_c));
    (void)(pf_m6_define_var(pv_c, pn_get(pv_s, pn_str("var")), pn_str("any"), pn_bool(0), pn_str("loop"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
    (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    (void)(pf_m6_pop_scope(pv_c));
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l1291 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1291 = pn_int(1LL); pn_sub(_l1291, _r1291); }));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1292 = pv_k; PVal _r1292 = pn_str("Match"); pn_bool(pn_eq(_l1292, _r1292)); }))) {
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("subject"))));
    PVal pv_arms = pn_get(pv_s, pn_str("arms"));
    PVal pv_ai = pn_int(0LL);
    while (pn_truthy(({ PVal _l1293 = pv_ai; PVal _r1293 = pn_len(pv_arms); pn_bool(pn_cmp(_l1293, _r1293) < 0); }))) {
      PVal pv_arm = pn_get(pv_arms, pv_ai);
      PVal pv_pi = pn_int(0LL);
      while (pn_truthy(({ PVal _l1294 = pv_pi; PVal _r1294 = pn_len(pn_get(pv_arm, pn_str("pats"))); pn_bool(pn_cmp(_l1294, _r1294) < 0); }))) {
        (void)(pf_m6_check_expr(pv_c, pn_get(pn_get(pv_arm, pn_str("pats")), pv_pi)));
        pv_pi = ({ PVal _l1295 = pv_pi; PVal _r1295 = pn_int(1LL); pn_add(_l1295, _r1295); });
      }
      (void)(pf_m6_push_scope(pv_c));
      (void)(pf_m6_check_stmts(pv_c, pn_get(pv_arm, pn_str("body"))));
      (void)(pf_m6_pop_scope(pv_c));
      pv_ai = ({ PVal _l1296 = pv_ai; PVal _r1296 = pn_int(1LL); pn_add(_l1296, _r1296); });
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1297 = pv_k; PVal _r1297 = pn_str("Try"); pn_bool(pn_eq(_l1297, _r1297)); }))) {
    (void)(pf_m6_push_scope(pv_c));
    (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    (void)(pf_m6_pop_scope(pv_c));
    PVal pv_hc = ({ PVal _a1298 = pn_dict_has(pv_s, pn_str("has_catch")); pn_truthy(_a1298) ? (pn_get(pv_s, pn_str("has_catch"))) : _a1298; });
    if (pn_truthy(({ PVal _o1299 = pv_hc; pn_truthy(_o1299) ? _o1299 : (({ PVal _l1300 = pn_len(pn_get(pv_s, pn_str("catch"))); PVal _r1300 = pn_int(0LL); pn_bool(pn_cmp(_l1300, _r1300) > 0); })); }))) {
      (void)(pf_m6_push_scope(pv_c));
      (void)(pf_m6_define_var(pv_c, pn_get(pv_s, pn_str("err")), pn_str("any"), pn_bool(0), pn_str("param"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
      (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("catch"))));
      (void)(pf_m6_pop_scope(pv_c));
    }
    if (pn_truthy(({ PVal _a1301 = pn_dict_has(pv_s, pn_str("finally")); pn_truthy(_a1301) ? (({ PVal _l1302 = pn_len(pn_get(pv_s, pn_str("finally"))); PVal _r1302 = pn_int(0LL); pn_bool(pn_cmp(_l1302, _r1302) > 0); })) : _a1301; }))) {
      (void)(pf_m6_push_scope(pv_c));
      (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("finally"))));
      (void)(pf_m6_pop_scope(pv_c));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _o1303 = ({ PVal _l1304 = pv_k; PVal _r1304 = pn_str("Throw"); pn_bool(pn_eq(_l1304, _r1304)); }); pn_truthy(_o1303) ? _o1303 : (({ PVal _l1305 = pv_k; PVal _r1305 = pn_str("Assert"); pn_bool(pn_eq(_l1305, _r1305)); })); }))) {
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("val"))));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1306 = pv_k; PVal _r1306 = pn_str("ExprStmt"); pn_bool(pn_eq(_l1306, _r1306)); }))) {
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("expr"))));
    return pn_null();
  }
  return pn_null();
}

static PVal pf_m6_check_expr(PVal pv_c, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1307 = pv_k; PVal _r1307 = pn_str("Int"); pn_bool(pn_eq(_l1307, _r1307)); }))) {
    return pn_str("int");
  }
  if (pn_truthy(({ PVal _l1308 = pv_k; PVal _r1308 = pn_str("Float"); pn_bool(pn_eq(_l1308, _r1308)); }))) {
    return pn_str("float");
  }
  if (pn_truthy(({ PVal _l1309 = pv_k; PVal _r1309 = pn_str("Str"); pn_bool(pn_eq(_l1309, _r1309)); }))) {
    return pn_str("string");
  }
  if (pn_truthy(({ PVal _l1310 = pv_k; PVal _r1310 = pn_str("Bool"); pn_bool(pn_eq(_l1310, _r1310)); }))) {
    return pn_str("bool");
  }
  if (pn_truthy(({ PVal _l1311 = pv_k; PVal _r1311 = pn_str("Null"); pn_bool(pn_eq(_l1311, _r1311)); }))) {
    return pn_str("null");
  }
  if (pn_truthy(({ PVal _l1312 = pv_k; PVal _r1312 = pn_str("Array"); pn_bool(pn_eq(_l1312, _r1312)); }))) {
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1313 = pv_i; PVal _r1313 = pn_len(pn_get(pv_e, pn_str("items"))); pn_bool(pn_cmp(_l1313, _r1313) < 0); }))) {
      (void)(pf_m6_check_expr(pv_c, pn_get(pn_get(pv_e, pn_str("items")), pv_i)));
      pv_i = ({ PVal _l1314 = pv_i; PVal _r1314 = pn_int(1LL); pn_add(_l1314, _r1314); });
    }
    return pn_str("array");
  }
  if (pn_truthy(({ PVal _l1315 = pv_k; PVal _r1315 = pn_str("Dict"); pn_bool(pn_eq(_l1315, _r1315)); }))) {
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1316 = pv_i; PVal _r1316 = pn_len(pn_get(pv_e, pn_str("entries"))); pn_bool(pn_cmp(_l1316, _r1316) < 0); }))) {
      PVal pv_pair = pn_get(pn_get(pv_e, pn_str("entries")), pv_i);
      (void)(pf_m6_check_expr(pv_c, pn_get(pv_pair, pn_int(0LL))));
      (void)(pf_m6_check_expr(pv_c, pn_get(pv_pair, pn_int(1LL))));
      pv_i = ({ PVal _l1317 = pv_i; PVal _r1317 = pn_int(1LL); pn_add(_l1317, _r1317); });
    }
    return pn_str("dict");
  }
  if (pn_truthy(({ PVal _l1318 = pv_k; PVal _r1318 = pn_str("Ident"); pn_bool(pn_eq(_l1318, _r1318)); }))) {
    PVal pv_name = pn_get(pv_e, pn_str("name"));
    PVal pv_info = pf_m6_lookup_var(pv_c, pv_name);
    if (pn_truthy(({ PVal _l1319 = pv_info; PVal _r1319 = pn_null(); pn_bool(!pn_eq(_l1319, _r1319)); }))) {
      pn_set(pv_info, pn_str("used"), pn_bool(1));
      return pn_get(pv_info, pn_str("ty"));
    }
    if (pn_truthy(({ PVal _o1320 = pn_dict_has(pn_get(pv_c, pn_str("funcs")), pv_name); pn_truthy(_o1320) ? _o1320 : (pn_dict_has(pn_get(pv_c, pn_str("builtins")), pv_name)); }))) {
      return pn_str("fn");
    }
    PVal pv_hint = pf_m1_suggest_identifier(pv_name, pf_m6_collect_names(pv_c));
    PVal pv_hmsg = ({ PVal _l1321 = ({ PVal _l1322 = pn_str("declare '"); PVal _r1322 = pv_name; pn_add(_l1322, _r1322); }); PVal _r1321 = pn_str("' before use"); pn_add(_l1321, _r1321); });
    if (pn_truthy(({ PVal _l1323 = pv_hint; PVal _r1323 = pn_str(""); pn_bool(!pn_eq(_l1323, _r1323)); }))) {
      pv_hmsg = ({ PVal _l1324 = ({ PVal _l1325 = pn_str("did you mean '"); PVal _r1325 = pv_hint; pn_add(_l1325, _r1325); }); PVal _r1324 = pn_str("'?"); pn_add(_l1324, _r1324); });
    }
    (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E301"), ({ PVal _l1326 = ({ PVal _l1327 = pn_str("undefined variable '"); PVal _r1327 = pv_name; pn_add(_l1327, _r1327); }); PVal _r1326 = pn_str("'"); pn_add(_l1326, _r1326); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pv_hmsg));
    return pn_str("any");
  }
  if (pn_truthy(({ PVal _l1328 = pv_k; PVal _r1328 = pn_str("Un"); pn_bool(pn_eq(_l1328, _r1328)); }))) {
    PVal pv_et = pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l1329 = pn_get(pv_e, pn_str("op")); PVal _r1329 = pn_str("not"); pn_bool(pn_eq(_l1329, _r1329)); }))) {
      return pn_str("bool");
    }
    if (pn_truthy(({ PVal _l1330 = pn_get(pv_e, pn_str("op")); PVal _r1330 = pn_str("-"); pn_bool(pn_eq(_l1330, _r1330)); }))) {
      if (pn_truthy(({ PVal _a1331 = ({ PVal _a1332 = ({ PVal _l1333 = pv_et; PVal _r1333 = pn_str("any"); pn_bool(!pn_eq(_l1333, _r1333)); }); pn_truthy(_a1332) ? (({ PVal _l1334 = pv_et; PVal _r1334 = pn_str("int"); pn_bool(!pn_eq(_l1334, _r1334)); })) : _a1332; }); pn_truthy(_a1331) ? (({ PVal _l1335 = pv_et; PVal _r1335 = pn_str("float"); pn_bool(!pn_eq(_l1335, _r1335)); })) : _a1331; }))) {
        (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1336 = pn_str("cannot negate "); PVal _r1336 = pv_et; pn_add(_l1336, _r1336); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("unary '-' expects int or float")));
      }
      return pv_et;
    }
    return pn_str("any");
  }
  if (pn_truthy(({ PVal _l1337 = pv_k; PVal _r1337 = pn_str("Bin"); pn_bool(pn_eq(_l1337, _r1337)); }))) {
    PVal pv_lt = pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("l")));
    PVal pv_rt = pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("r")));
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _a1338 = ({ PVal _a1339 = ({ PVal _o1340 = ({ PVal _o1341 = ({ PVal _l1342 = pv_op; PVal _r1342 = pn_str("/"); pn_bool(pn_eq(_l1342, _r1342)); }); pn_truthy(_o1341) ? _o1341 : (({ PVal _l1343 = pv_op; PVal _r1343 = pn_str("div"); pn_bool(pn_eq(_l1343, _r1343)); })); }); pn_truthy(_o1340) ? _o1340 : (({ PVal _l1344 = pv_op; PVal _r1344 = pn_str("%"); pn_bool(pn_eq(_l1344, _r1344)); })); }); pn_truthy(_a1339) ? (({ PVal _l1345 = pn_get(pn_get(pv_e, pn_str("r")), pn_str("k")); PVal _r1345 = pn_str("Int"); pn_bool(pn_eq(_l1345, _r1345)); })) : _a1339; }); pn_truthy(_a1338) ? (({ PVal _l1346 = pn_get(pn_get(pv_e, pn_str("r")), pn_str("v")); PVal _r1346 = pn_int(0LL); pn_bool(pn_eq(_l1346, _r1346)); })) : _a1338; }))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E309"), pn_str("division by zero"), pn_get(pn_get(pv_e, pn_str("r")), pn_str("line")), pn_get(pn_get(pv_e, pn_str("r")), pn_str("col")), pn_str("divisor cannot be constant 0")));
    }
    if (pn_truthy(({ PVal _a1347 = ({ PVal _o1348 = ({ PVal _l1349 = pv_op; PVal _r1349 = pn_str("/"); pn_bool(pn_eq(_l1349, _r1349)); }); pn_truthy(_o1348) ? _o1348 : (({ PVal _l1350 = pv_op; PVal _r1350 = pn_str("div"); pn_bool(pn_eq(_l1350, _r1350)); })); }); pn_truthy(_a1347) ? (({ PVal _o1351 = ({ PVal _l1352 = pv_lt; PVal _r1352 = pn_str("float"); pn_bool(pn_eq(_l1352, _r1352)); }); pn_truthy(_o1351) ? _o1351 : (({ PVal _l1353 = pv_rt; PVal _r1353 = pn_str("float"); pn_bool(pn_eq(_l1353, _r1353)); })); })) : _a1347; }))) {
      pn_set(pv_e, pn_str("div_float"), pn_bool(1));
    }
    if (pn_truthy(({ PVal _o1354 = ({ PVal _o1355 = ({ PVal _o1356 = ({ PVal _o1357 = ({ PVal _o1358 = ({ PVal _o1359 = ({ PVal _o1360 = ({ PVal _o1361 = ({ PVal _o1362 = ({ PVal _l1363 = pv_op; PVal _r1363 = pn_str("=="); pn_bool(pn_eq(_l1363, _r1363)); }); pn_truthy(_o1362) ? _o1362 : (({ PVal _l1364 = pv_op; PVal _r1364 = pn_str("!="); pn_bool(pn_eq(_l1364, _r1364)); })); }); pn_truthy(_o1361) ? _o1361 : (({ PVal _l1365 = pv_op; PVal _r1365 = pn_str("<"); pn_bool(pn_eq(_l1365, _r1365)); })); }); pn_truthy(_o1360) ? _o1360 : (({ PVal _l1366 = pv_op; PVal _r1366 = pn_str("<="); pn_bool(pn_eq(_l1366, _r1366)); })); }); pn_truthy(_o1359) ? _o1359 : (({ PVal _l1367 = pv_op; PVal _r1367 = pn_str(">"); pn_bool(pn_eq(_l1367, _r1367)); })); }); pn_truthy(_o1358) ? _o1358 : (({ PVal _l1368 = pv_op; PVal _r1368 = pn_str(">="); pn_bool(pn_eq(_l1368, _r1368)); })); }); pn_truthy(_o1357) ? _o1357 : (({ PVal _l1369 = pv_op; PVal _r1369 = pn_str("and"); pn_bool(pn_eq(_l1369, _r1369)); })); }); pn_truthy(_o1356) ? _o1356 : (({ PVal _l1370 = pv_op; PVal _r1370 = pn_str("or"); pn_bool(pn_eq(_l1370, _r1370)); })); }); pn_truthy(_o1355) ? _o1355 : (({ PVal _l1371 = pv_op; PVal _r1371 = pn_str("in"); pn_bool(pn_eq(_l1371, _r1371)); })); }); pn_truthy(_o1354) ? _o1354 : (({ PVal _l1372 = pv_op; PVal _r1372 = pn_str("not_in"); pn_bool(pn_eq(_l1372, _r1372)); })); }))) {
      return pn_str("bool");
    }
    if (pn_truthy(({ PVal _l1373 = pv_op; PVal _r1373 = pn_str("+"); pn_bool(pn_eq(_l1373, _r1373)); }))) {
      if (pn_truthy(({ PVal _o1374 = ({ PVal _l1375 = pv_lt; PVal _r1375 = pn_str("string"); pn_bool(pn_eq(_l1375, _r1375)); }); pn_truthy(_o1374) ? _o1374 : (({ PVal _l1376 = pv_rt; PVal _r1376 = pn_str("string"); pn_bool(pn_eq(_l1376, _r1376)); })); }))) {
        return pn_str("string");
      }
      if (pn_truthy(({ PVal _a1377 = ({ PVal _l1378 = pv_lt; PVal _r1378 = pn_str("int"); pn_bool(pn_eq(_l1378, _r1378)); }); pn_truthy(_a1377) ? (({ PVal _l1379 = pv_rt; PVal _r1379 = pn_str("int"); pn_bool(pn_eq(_l1379, _r1379)); })) : _a1377; }))) {
        return pn_str("int");
      }
      if (pn_truthy(({ PVal _a1380 = ({ PVal _o1381 = ({ PVal _l1382 = pv_lt; PVal _r1382 = pn_str("int"); pn_bool(pn_eq(_l1382, _r1382)); }); pn_truthy(_o1381) ? _o1381 : (({ PVal _l1383 = pv_lt; PVal _r1383 = pn_str("float"); pn_bool(pn_eq(_l1383, _r1383)); })); }); pn_truthy(_a1380) ? (({ PVal _o1384 = ({ PVal _l1385 = pv_rt; PVal _r1385 = pn_str("int"); pn_bool(pn_eq(_l1385, _r1385)); }); pn_truthy(_o1384) ? _o1384 : (({ PVal _l1386 = pv_rt; PVal _r1386 = pn_str("float"); pn_bool(pn_eq(_l1386, _r1386)); })); })) : _a1380; }))) {
        return pn_str("float");
      }
      if (pn_truthy(({ PVal _a1387 = ({ PVal _l1388 = pv_lt; PVal _r1388 = pn_str("array"); pn_bool(pn_eq(_l1388, _r1388)); }); pn_truthy(_a1387) ? (({ PVal _l1389 = pv_rt; PVal _r1389 = pn_str("array"); pn_bool(pn_eq(_l1389, _r1389)); })) : _a1387; }))) {
        return pn_str("array");
      }
      if (pn_truthy(({ PVal _a1390 = ({ PVal _l1391 = pv_lt; PVal _r1391 = pn_str("any"); pn_bool(!pn_eq(_l1391, _r1391)); }); pn_truthy(_a1390) ? (({ PVal _l1392 = pv_rt; PVal _r1392 = pn_str("any"); pn_bool(!pn_eq(_l1392, _r1392)); })) : _a1390; }))) {
        (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1393 = ({ PVal _l1394 = ({ PVal _l1395 = pn_str("invalid operands for '+': "); PVal _r1395 = pv_lt; pn_add(_l1395, _r1395); }); PVal _r1394 = pn_str(" and "); pn_add(_l1394, _r1394); }); PVal _r1393 = pv_rt; pn_add(_l1393, _r1393); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("convert with str(...) or match types")));
      }
      return pn_str("any");
    }
    if (pn_truthy(({ PVal _o1396 = ({ PVal _o1397 = ({ PVal _o1398 = ({ PVal _o1399 = ({ PVal _l1400 = pv_op; PVal _r1400 = pn_str("-"); pn_bool(pn_eq(_l1400, _r1400)); }); pn_truthy(_o1399) ? _o1399 : (({ PVal _l1401 = pv_op; PVal _r1401 = pn_str("*"); pn_bool(pn_eq(_l1401, _r1401)); })); }); pn_truthy(_o1398) ? _o1398 : (({ PVal _l1402 = pv_op; PVal _r1402 = pn_str("/"); pn_bool(pn_eq(_l1402, _r1402)); })); }); pn_truthy(_o1397) ? _o1397 : (({ PVal _l1403 = pv_op; PVal _r1403 = pn_str("div"); pn_bool(pn_eq(_l1403, _r1403)); })); }); pn_truthy(_o1396) ? _o1396 : (({ PVal _l1404 = pv_op; PVal _r1404 = pn_str("%"); pn_bool(pn_eq(_l1404, _r1404)); })); }))) {
      if (pn_truthy(({ PVal _a1405 = ({ PVal _a1406 = ({ PVal _l1407 = pv_lt; PVal _r1407 = pn_str("any"); pn_bool(!pn_eq(_l1407, _r1407)); }); pn_truthy(_a1406) ? (({ PVal _l1408 = pv_lt; PVal _r1408 = pn_str("int"); pn_bool(!pn_eq(_l1408, _r1408)); })) : _a1406; }); pn_truthy(_a1405) ? (({ PVal _l1409 = pv_lt; PVal _r1409 = pn_str("float"); pn_bool(!pn_eq(_l1409, _r1409)); })) : _a1405; }))) {
        (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1410 = ({ PVal _l1411 = ({ PVal _l1412 = pn_str("operator '"); PVal _r1412 = pv_op; pn_add(_l1412, _r1412); }); PVal _r1411 = pn_str("' requires numeric left operand, got "); pn_add(_l1411, _r1411); }); PVal _r1410 = pv_lt; pn_add(_l1410, _r1410); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("use int or float")));
      }
      if (pn_truthy(({ PVal _a1413 = ({ PVal _a1414 = ({ PVal _l1415 = pv_rt; PVal _r1415 = pn_str("any"); pn_bool(!pn_eq(_l1415, _r1415)); }); pn_truthy(_a1414) ? (({ PVal _l1416 = pv_rt; PVal _r1416 = pn_str("int"); pn_bool(!pn_eq(_l1416, _r1416)); })) : _a1414; }); pn_truthy(_a1413) ? (({ PVal _l1417 = pv_rt; PVal _r1417 = pn_str("float"); pn_bool(!pn_eq(_l1417, _r1417)); })) : _a1413; }))) {
        (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1418 = ({ PVal _l1419 = ({ PVal _l1420 = pn_str("operator '"); PVal _r1420 = pv_op; pn_add(_l1420, _r1420); }); PVal _r1419 = pn_str("' requires numeric right operand, got "); pn_add(_l1419, _r1419); }); PVal _r1418 = pv_rt; pn_add(_l1418, _r1418); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("use int or float")));
      }
      if (pn_truthy(({ PVal _a1421 = ({ PVal _l1422 = pv_lt; PVal _r1422 = pn_str("int"); pn_bool(pn_eq(_l1422, _r1422)); }); pn_truthy(_a1421) ? (({ PVal _l1423 = pv_rt; PVal _r1423 = pn_str("int"); pn_bool(pn_eq(_l1423, _r1423)); })) : _a1421; }))) {
        return pn_str("int");
      }
      if (pn_truthy(({ PVal _a1424 = ({ PVal _o1425 = ({ PVal _l1426 = pv_lt; PVal _r1426 = pn_str("int"); pn_bool(pn_eq(_l1426, _r1426)); }); pn_truthy(_o1425) ? _o1425 : (({ PVal _l1427 = pv_lt; PVal _r1427 = pn_str("float"); pn_bool(pn_eq(_l1427, _r1427)); })); }); pn_truthy(_a1424) ? (({ PVal _o1428 = ({ PVal _l1429 = pv_rt; PVal _r1429 = pn_str("int"); pn_bool(pn_eq(_l1429, _r1429)); }); pn_truthy(_o1428) ? _o1428 : (({ PVal _l1430 = pv_rt; PVal _r1430 = pn_str("float"); pn_bool(pn_eq(_l1430, _r1430)); })); })) : _a1424; }))) {
        return pn_str("float");
      }
      return pn_str("any");
    }
    return pn_str("any");
  }
  if (pn_truthy(({ PVal _l1431 = pv_k; PVal _r1431 = pn_str("Call"); pn_bool(pn_eq(_l1431, _r1431)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_arg_types = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1432 = pv_i; PVal _r1432 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l1432, _r1432) < 0); }))) {
      (void)(pn_list_push(pv_arg_types, pf_m6_check_expr(pv_c, pn_get(pn_get(pv_e, pn_str("args")), pv_i))));
      pv_i = ({ PVal _l1433 = pv_i; PVal _r1433 = pn_int(1LL); pn_add(_l1433, _r1433); });
    }
    if (pn_truthy(({ PVal _l1434 = pn_get(pv_callee, pn_str("k")); PVal _r1434 = pn_str("Ident"); pn_bool(pn_eq(_l1434, _r1434)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("funcs")), pv_name))) {
        PVal pv_sig = pn_get(pn_get(pv_c, pn_str("funcs")), pv_name);
        PVal pv_expected_n = pn_len(pn_get(pv_sig, pn_str("params")));
        if (pn_truthy(({ PVal _l1435 = pn_len(pv_arg_types); PVal _r1435 = pv_expected_n; pn_bool(!pn_eq(_l1435, _r1435)); }))) {
          (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E305"), ({ PVal _l1436 = ({ PVal _l1437 = ({ PVal _l1438 = ({ PVal _l1439 = ({ PVal _l1440 = pn_str("function '"); PVal _r1440 = pv_name; pn_add(_l1440, _r1440); }); PVal _r1439 = pn_str("' expects "); pn_add(_l1439, _r1439); }); PVal _r1438 = pn_to_str(pv_expected_n); pn_add(_l1438, _r1438); }); PVal _r1437 = pn_str(" argument(s), got "); pn_add(_l1437, _r1437); }); PVal _r1436 = pn_to_str(pn_len(pv_arg_types)); pn_add(_l1436, _r1436); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), ({ PVal _l1441 = ({ PVal _l1442 = pn_str("pass exactly "); PVal _r1442 = pn_to_str(pv_expected_n); pn_add(_l1442, _r1442); }); PVal _r1441 = pn_str(" argument(s)"); pn_add(_l1441, _r1441); })));
        } else {
          PVal pv_j = pn_int(0LL);
          while (pn_truthy(({ PVal _l1443 = pv_j; PVal _r1443 = pv_expected_n; pn_bool(pn_cmp(_l1443, _r1443) < 0); }))) {
            if (pn_truthy(pn_bool(!pn_truthy(pf_m6_types_compatible(pn_get(pn_get(pv_sig, pn_str("params")), pv_j), pn_get(pv_arg_types, pv_j)))))) {
              (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E306"), ({ PVal _l1444 = ({ PVal _l1445 = ({ PVal _l1446 = ({ PVal _l1447 = ({ PVal _l1448 = ({ PVal _l1449 = ({ PVal _l1450 = pn_str("argument "); PVal _r1450 = pn_to_str(({ PVal _l1451 = pv_j; PVal _r1451 = pn_int(1LL); pn_add(_l1451, _r1451); })); pn_add(_l1450, _r1450); }); PVal _r1449 = pn_str(" of '"); pn_add(_l1449, _r1449); }); PVal _r1448 = pv_name; pn_add(_l1448, _r1448); }); PVal _r1447 = pn_str("': expected "); pn_add(_l1447, _r1447); }); PVal _r1446 = pn_get(pn_get(pv_sig, pn_str("params")), pv_j); pn_add(_l1446, _r1446); }); PVal _r1445 = pn_str(", got "); pn_add(_l1445, _r1445); }); PVal _r1444 = pn_get(pv_arg_types, pv_j); pn_add(_l1444, _r1444); }), pn_get(pn_get(pn_get(pv_e, pn_str("args")), pv_j), pn_str("line")), pn_get(pn_get(pn_get(pv_e, pn_str("args")), pv_j), pn_str("col")), ({ PVal _l1452 = pn_str("pass a value of type "); PVal _r1452 = pn_get(pn_get(pv_sig, pn_str("params")), pv_j); pn_add(_l1452, _r1452); })));
            }
            pv_j = ({ PVal _l1453 = pv_j; PVal _r1453 = pn_int(1LL); pn_add(_l1453, _r1453); });
          }
        }
        return pn_get(pv_sig, pn_str("ret"));
      }
      if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("builtins")), pv_name))) {
        PVal pv_b = pn_get(pn_get(pv_c, pn_str("builtins")), pv_name);
        if (pn_truthy(({ PVal _o1454 = ({ PVal _l1455 = pn_len(pv_arg_types); PVal _r1455 = pn_get(pv_b, pn_str("min")); pn_bool(pn_cmp(_l1455, _r1455) < 0); }); pn_truthy(_o1454) ? _o1454 : (({ PVal _l1456 = pn_len(pv_arg_types); PVal _r1456 = pn_get(pv_b, pn_str("max")); pn_bool(pn_cmp(_l1456, _r1456) > 0); })); }))) {
          (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E305"), ({ PVal _l1457 = ({ PVal _l1458 = ({ PVal _l1459 = ({ PVal _l1460 = ({ PVal _l1461 = ({ PVal _l1462 = ({ PVal _l1463 = pn_str("builtin '"); PVal _r1463 = pv_name; pn_add(_l1463, _r1463); }); PVal _r1462 = pn_str("' expects "); pn_add(_l1462, _r1462); }); PVal _r1461 = pn_to_str(pn_get(pv_b, pn_str("min"))); pn_add(_l1461, _r1461); }); PVal _r1460 = pn_str(".."); pn_add(_l1460, _r1460); }); PVal _r1459 = pn_to_str(pn_get(pv_b, pn_str("max"))); pn_add(_l1459, _r1459); }); PVal _r1458 = pn_str(" arg(s), got "); pn_add(_l1458, _r1458); }); PVal _r1457 = pn_to_str(pn_len(pv_arg_types)); pn_add(_l1457, _r1457); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("fix argument count")));
        }
        return pn_get(pv_b, pn_str("ret"));
      }
      PVal pv_info = pf_m6_lookup_var(pv_c, pv_name);
      if (pn_truthy(({ PVal _l1464 = pv_info; PVal _r1464 = pn_null(); pn_bool(!pn_eq(_l1464, _r1464)); }))) {
        pn_set(pv_info, pn_str("used"), pn_bool(1));
        if (pn_truthy(({ PVal _a1465 = ({ PVal _l1466 = pn_get(pv_info, pn_str("ty")); PVal _r1466 = pn_str("any"); pn_bool(!pn_eq(_l1466, _r1466)); }); pn_truthy(_a1465) ? (({ PVal _l1467 = pn_get(pv_info, pn_str("ty")); PVal _r1467 = pn_str("fn"); pn_bool(!pn_eq(_l1467, _r1467)); })) : _a1465; }))) {
          (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E311"), ({ PVal _l1468 = ({ PVal _l1469 = ({ PVal _l1470 = ({ PVal _l1471 = pn_str("'"); PVal _r1471 = pv_name; pn_add(_l1471, _r1471); }); PVal _r1470 = pn_str("' of type "); pn_add(_l1470, _r1470); }); PVal _r1469 = pn_get(pv_info, pn_str("ty")); pn_add(_l1469, _r1469); }); PVal _r1468 = pn_str(" is not callable"); pn_add(_l1468, _r1468); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("only functions can be called with '(...)'")));
        }
        return pn_str("any");
      }
      PVal pv_hint = pf_m1_suggest_identifier(pv_name, pf_m6_collect_names(pv_c));
      PVal pv_hmsg = ({ PVal _l1472 = ({ PVal _l1473 = pn_str("define 'fn "); PVal _r1473 = pv_name; pn_add(_l1473, _r1473); }); PVal _r1472 = pn_str("(...) { ... }' before calling it"); pn_add(_l1472, _r1472); });
      if (pn_truthy(({ PVal _l1474 = pv_hint; PVal _r1474 = pn_str(""); pn_bool(!pn_eq(_l1474, _r1474)); }))) {
        pv_hmsg = ({ PVal _l1475 = ({ PVal _l1476 = pn_str("did you mean '"); PVal _r1476 = pv_hint; pn_add(_l1476, _r1476); }); PVal _r1475 = pn_str("'?"); pn_add(_l1475, _r1475); });
      }
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E301"), ({ PVal _l1477 = ({ PVal _l1478 = pn_str("undefined function '"); PVal _r1478 = pv_name; pn_add(_l1478, _r1478); }); PVal _r1477 = pn_str("'"); pn_add(_l1477, _r1477); }), pn_get(pv_callee, pn_str("line")), pn_get(pv_callee, pn_str("col")), pv_hmsg));
      return pn_str("any");
    }
    (void)(pf_m6_check_expr(pv_c, pv_callee));
    return pn_str("any");
  }
  if (pn_truthy(({ PVal _l1479 = pv_k; PVal _r1479 = pn_str("Index"); pn_bool(pn_eq(_l1479, _r1479)); }))) {
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("obj"))));
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("idx"))));
    return pn_str("any");
  }
  if (pn_truthy(({ PVal _l1480 = pv_k; PVal _r1480 = pn_str("Slice"); pn_bool(pn_eq(_l1480, _r1480)); }))) {
    PVal pv_ot = pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("obj")));
    if (pn_truthy(({ PVal _l1481 = pn_get(pv_e, pn_str("start")); PVal _r1481 = pn_null(); pn_bool(!pn_eq(_l1481, _r1481)); }))) {
      (void)(pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("start"))));
    }
    if (pn_truthy(({ PVal _l1482 = pn_get(pv_e, pn_str("end")); PVal _r1482 = pn_null(); pn_bool(!pn_eq(_l1482, _r1482)); }))) {
      (void)(pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("end"))));
    }
    if (pn_truthy(({ PVal _a1483 = pn_dict_has(pv_e, pn_str("step")); pn_truthy(_a1483) ? (({ PVal _l1484 = pn_get(pv_e, pn_str("step")); PVal _r1484 = pn_null(); pn_bool(!pn_eq(_l1484, _r1484)); })) : _a1483; }))) {
      (void)(pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("step"))));
    }
    if (pn_truthy(({ PVal _l1485 = pv_ot; PVal _r1485 = pn_str("string"); pn_bool(pn_eq(_l1485, _r1485)); }))) {
      return pn_str("string");
    }
    if (pn_truthy(({ PVal _l1486 = pv_ot; PVal _r1486 = pn_str("array"); pn_bool(pn_eq(_l1486, _r1486)); }))) {
      return pn_str("array");
    }
    return pn_str("any");
  }
  if (pn_truthy(({ PVal _l1487 = pv_k; PVal _r1487 = pn_str("Method"); pn_bool(pn_eq(_l1487, _r1487)); }))) {
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("obj"))));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1488 = pv_i; PVal _r1488 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l1488, _r1488) < 0); }))) {
      (void)(pf_m6_check_expr(pv_c, pn_get(pn_get(pv_e, pn_str("args")), pv_i)));
      pv_i = ({ PVal _l1489 = pv_i; PVal _r1489 = pn_int(1LL); pn_add(_l1489, _r1489); });
    }
    return pn_str("any");
  }
  if (pn_truthy(({ PVal _l1490 = pv_k; PVal _r1490 = pn_str("Field"); pn_bool(pn_eq(_l1490, _r1490)); }))) {
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("obj"))));
    return pn_str("any");
  }
  return pn_str("any");
  return pn_null();
}

static PVal pf_m7_c_escape(PVal pv_text) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1491 = pv_i; PVal _r1491 = pn_len(pv_text); pn_bool(pn_cmp(_l1491, _r1491) < 0); }))) {
    PVal pv_ch = pn_get(pv_text, pv_i);
    if (pn_truthy(({ PVal _l1492 = pv_ch; PVal _r1492 = pn_str("\\"); pn_bool(pn_eq(_l1492, _r1492)); }))) {
      pv_out = ({ PVal _l1493 = pv_out; PVal _r1493 = pn_str("\\\\"); pn_add(_l1493, _r1493); });
    } else {
      if (pn_truthy(({ PVal _l1494 = pv_ch; PVal _r1494 = pn_str("\""); pn_bool(pn_eq(_l1494, _r1494)); }))) {
        pv_out = ({ PVal _l1495 = pv_out; PVal _r1495 = pn_str("\\\""); pn_add(_l1495, _r1495); });
      } else {
        if (pn_truthy(({ PVal _l1496 = pv_ch; PVal _r1496 = pn_str("\n"); pn_bool(pn_eq(_l1496, _r1496)); }))) {
          pv_out = ({ PVal _l1497 = pv_out; PVal _r1497 = pn_str("\\n"); pn_add(_l1497, _r1497); });
        } else {
          if (pn_truthy(({ PVal _l1498 = pv_ch; PVal _r1498 = pn_str("\r"); pn_bool(pn_eq(_l1498, _r1498)); }))) {
            pv_out = ({ PVal _l1499 = pv_out; PVal _r1499 = pn_str("\\r"); pn_add(_l1499, _r1499); });
          } else {
            if (pn_truthy(({ PVal _l1500 = pv_ch; PVal _r1500 = pn_str("\t"); pn_bool(pn_eq(_l1500, _r1500)); }))) {
              pv_out = ({ PVal _l1501 = pv_out; PVal _r1501 = pn_str("\\t"); pn_add(_l1501, _r1501); });
            } else {
              pv_out = ({ PVal _l1502 = pv_out; PVal _r1502 = pv_ch; pn_add(_l1502, _r1502); });
            }
          }
        }
      }
    }
    pv_i = ({ PVal _l1503 = pv_i; PVal _r1503 = pn_int(1LL); pn_add(_l1503, _r1503); });
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m7_c_type(PVal pv_ty) {
  if (pn_truthy(({ PVal _l1504 = pv_ty; PVal _r1504 = pn_str("int"); pn_bool(pn_eq(_l1504, _r1504)); }))) {
    return pn_str("long long");
  }
  if (pn_truthy(({ PVal _l1505 = pv_ty; PVal _r1505 = pn_str("float"); pn_bool(pn_eq(_l1505, _r1505)); }))) {
    return pn_str("double");
  }
  if (pn_truthy(({ PVal _l1506 = pv_ty; PVal _r1506 = pn_str("bool"); pn_bool(pn_eq(_l1506, _r1506)); }))) {
    return pn_str("int");
  }
  if (pn_truthy(({ PVal _l1507 = pv_ty; PVal _r1507 = pn_str("string"); pn_bool(pn_eq(_l1507, _r1507)); }))) {
    return pn_str("const char*");
  }
  if (pn_truthy(({ PVal _l1508 = pv_ty; PVal _r1508 = pn_str("array"); pn_bool(pn_eq(_l1508, _r1508)); }))) {
    return pn_str("PanoArr");
  }
  return pn_str("long long");
  return pn_null();
}

static PVal pf_m7_infer_type(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1509 = pv_k; PVal _r1509 = pn_str("Int"); pn_bool(pn_eq(_l1509, _r1509)); }))) {
    return pn_str("int");
  }
  if (pn_truthy(({ PVal _l1510 = pv_k; PVal _r1510 = pn_str("Float"); pn_bool(pn_eq(_l1510, _r1510)); }))) {
    return pn_str("float");
  }
  if (pn_truthy(({ PVal _l1511 = pv_k; PVal _r1511 = pn_str("Bool"); pn_bool(pn_eq(_l1511, _r1511)); }))) {
    return pn_str("bool");
  }
  if (pn_truthy(({ PVal _l1512 = pv_k; PVal _r1512 = pn_str("Str"); pn_bool(pn_eq(_l1512, _r1512)); }))) {
    return pn_str("string");
  }
  if (pn_truthy(({ PVal _l1513 = pv_k; PVal _r1513 = pn_str("Array"); pn_bool(pn_eq(_l1513, _r1513)); }))) {
    return pn_str("array");
  }
  if (pn_truthy(({ PVal _l1514 = pv_k; PVal _r1514 = pn_str("Ident"); pn_bool(pn_eq(_l1514, _r1514)); }))) {
    if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("vars")), pn_get(pv_e, pn_str("name"))))) {
      return pn_get(pn_get(pv_state, pn_str("vars")), pn_get(pv_e, pn_str("name")));
    }
    return pn_str("int");
  }
  if (pn_truthy(({ PVal _l1515 = pv_k; PVal _r1515 = pn_str("Un"); pn_bool(pn_eq(_l1515, _r1515)); }))) {
    if (pn_truthy(({ PVal _l1516 = pn_get(pv_e, pn_str("op")); PVal _r1516 = pn_str("not"); pn_bool(pn_eq(_l1516, _r1516)); }))) {
      return pn_str("bool");
    }
    return pf_m7_infer_type(pv_state, pn_get(pv_e, pn_str("e")));
  }
  if (pn_truthy(({ PVal _l1517 = pv_k; PVal _r1517 = pn_str("Bin"); pn_bool(pn_eq(_l1517, _r1517)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _o1518 = ({ PVal _o1519 = ({ PVal _o1520 = ({ PVal _o1521 = ({ PVal _o1522 = ({ PVal _o1523 = ({ PVal _o1524 = ({ PVal _l1525 = pv_op; PVal _r1525 = pn_str("=="); pn_bool(pn_eq(_l1525, _r1525)); }); pn_truthy(_o1524) ? _o1524 : (({ PVal _l1526 = pv_op; PVal _r1526 = pn_str("!="); pn_bool(pn_eq(_l1526, _r1526)); })); }); pn_truthy(_o1523) ? _o1523 : (({ PVal _l1527 = pv_op; PVal _r1527 = pn_str("<"); pn_bool(pn_eq(_l1527, _r1527)); })); }); pn_truthy(_o1522) ? _o1522 : (({ PVal _l1528 = pv_op; PVal _r1528 = pn_str("<="); pn_bool(pn_eq(_l1528, _r1528)); })); }); pn_truthy(_o1521) ? _o1521 : (({ PVal _l1529 = pv_op; PVal _r1529 = pn_str(">"); pn_bool(pn_eq(_l1529, _r1529)); })); }); pn_truthy(_o1520) ? _o1520 : (({ PVal _l1530 = pv_op; PVal _r1530 = pn_str(">="); pn_bool(pn_eq(_l1530, _r1530)); })); }); pn_truthy(_o1519) ? _o1519 : (({ PVal _l1531 = pv_op; PVal _r1531 = pn_str("and"); pn_bool(pn_eq(_l1531, _r1531)); })); }); pn_truthy(_o1518) ? _o1518 : (({ PVal _l1532 = pv_op; PVal _r1532 = pn_str("or"); pn_bool(pn_eq(_l1532, _r1532)); })); }))) {
      return pn_str("bool");
    }
    PVal pv_lt = pf_m7_infer_type(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rt = pf_m7_infer_type(pv_state, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _a1533 = ({ PVal _l1534 = pv_op; PVal _r1534 = pn_str("+"); pn_bool(pn_eq(_l1534, _r1534)); }); pn_truthy(_a1533) ? (({ PVal _o1535 = ({ PVal _l1536 = pv_lt; PVal _r1536 = pn_str("string"); pn_bool(pn_eq(_l1536, _r1536)); }); pn_truthy(_o1535) ? _o1535 : (({ PVal _l1537 = pv_rt; PVal _r1537 = pn_str("string"); pn_bool(pn_eq(_l1537, _r1537)); })); })) : _a1533; }))) {
      return pn_str("string");
    }
    if (pn_truthy(({ PVal _o1538 = ({ PVal _l1539 = pv_lt; PVal _r1539 = pn_str("float"); pn_bool(pn_eq(_l1539, _r1539)); }); pn_truthy(_o1538) ? _o1538 : (({ PVal _l1540 = pv_rt; PVal _r1540 = pn_str("float"); pn_bool(pn_eq(_l1540, _r1540)); })); }))) {
      return pn_str("float");
    }
    return pn_str("int");
  }
  if (pn_truthy(({ PVal _a1541 = ({ PVal _l1542 = pv_k; PVal _r1542 = pn_str("Call"); pn_bool(pn_eq(_l1542, _r1542)); }); pn_truthy(_a1541) ? (({ PVal _l1543 = pn_get(pn_get(pv_e, pn_str("callee")), pn_str("k")); PVal _r1543 = pn_str("Ident"); pn_bool(pn_eq(_l1543, _r1543)); })) : _a1541; }))) {
    PVal pv_name = pn_get(pn_get(pv_e, pn_str("callee")), pn_str("name"));
    if (pn_truthy(({ PVal _o1544 = ({ PVal _l1545 = pv_name; PVal _r1545 = pn_str("len"); pn_bool(pn_eq(_l1545, _r1545)); }); pn_truthy(_o1544) ? _o1544 : (({ PVal _l1546 = pv_name; PVal _r1546 = pn_str("int"); pn_bool(pn_eq(_l1546, _r1546)); })); }))) {
      return pn_str("int");
    }
    if (pn_truthy(({ PVal _l1547 = pv_name; PVal _r1547 = pn_str("float"); pn_bool(pn_eq(_l1547, _r1547)); }))) {
      return pn_str("float");
    }
    if (pn_truthy(({ PVal _l1548 = pv_name; PVal _r1548 = pn_str("str"); pn_bool(pn_eq(_l1548, _r1548)); }))) {
      return pn_str("string");
    }
    if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("fn_rets")), pv_name))) {
      return pn_get(pn_get(pv_state, pn_str("fn_rets")), pv_name);
    }
  }
  if (pn_truthy(({ PVal _l1549 = pv_k; PVal _r1549 = pn_str("Index"); pn_bool(pn_eq(_l1549, _r1549)); }))) {
    return pn_str("int");
  }
  return pn_str("int");
  return pn_null();
}

static PVal pf_m7_emit_print(PVal pv_state, PVal pv_args) {
  if (pn_truthy(({ PVal _l1550 = pn_len(pv_args); PVal _r1550 = pn_int(0LL); pn_bool(pn_eq(_l1550, _r1550)); }))) {
    pn_set(pv_state, pn_str("need_puts"), pn_bool(1));
    return pn_str("puts(\"\")");
  }
  if (pn_truthy(({ PVal _l1551 = pn_len(pv_args); PVal _r1551 = pn_int(1LL); pn_bool(pn_eq(_l1551, _r1551)); }))) {
    PVal pv_a = pn_get(pv_args, pn_int(0LL));
    PVal pv_ty = pf_m7_infer_type(pv_state, pv_a);
    PVal pv_code = pf_m7_emit_expr(pv_state, pv_a);
    if (pn_truthy(({ PVal _l1552 = pv_ty; PVal _r1552 = pn_str("string"); pn_bool(pn_eq(_l1552, _r1552)); }))) {
      pn_set(pv_state, pn_str("need_puts"), pn_bool(1));
      return ({ PVal _l1553 = ({ PVal _l1554 = pn_str("puts("); PVal _r1554 = pv_code; pn_add(_l1554, _r1554); }); PVal _r1553 = pn_str(")"); pn_add(_l1553, _r1553); });
    }
    pn_set(pv_state, pn_str("need_printf"), pn_bool(1));
    if (pn_truthy(({ PVal _l1555 = pv_ty; PVal _r1555 = pn_str("float"); pn_bool(pn_eq(_l1555, _r1555)); }))) {
      return ({ PVal _l1556 = ({ PVal _l1557 = pn_str("printf(\"%g\\n\", (double)("); PVal _r1557 = pv_code; pn_add(_l1557, _r1557); }); PVal _r1556 = pn_str("))"); pn_add(_l1556, _r1556); });
    }
    if (pn_truthy(({ PVal _l1558 = pv_ty; PVal _r1558 = pn_str("bool"); pn_bool(pn_eq(_l1558, _r1558)); }))) {
      return ({ PVal _l1559 = ({ PVal _l1560 = pn_str("puts(("); PVal _r1560 = pv_code; pn_add(_l1560, _r1560); }); PVal _r1559 = pn_str(") ? \"true\" : \"false\")"); pn_add(_l1559, _r1559); });
    }
    return ({ PVal _l1561 = ({ PVal _l1562 = pn_str("printf(\"%lld\\n\", (long long)("); PVal _r1562 = pv_code; pn_add(_l1562, _r1562); }); PVal _r1561 = pn_str("))"); pn_add(_l1561, _r1561); });
  }
  pn_set(pv_state, pn_str("need_printf"), pn_bool(1));
  PVal pv_fmt = pn_str("");
  PVal pv_vals = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1563 = pv_i; PVal _r1563 = pn_len(pv_args); pn_bool(pn_cmp(_l1563, _r1563) < 0); }))) {
    if (pn_truthy(({ PVal _l1564 = pv_i; PVal _r1564 = pn_int(0LL); pn_bool(pn_cmp(_l1564, _r1564) > 0); }))) {
      pv_fmt = ({ PVal _l1565 = pv_fmt; PVal _r1565 = pn_str(" "); pn_add(_l1565, _r1565); });
    }
    PVal pv_a = pn_get(pv_args, pv_i);
    PVal pv_ty = pf_m7_infer_type(pv_state, pv_a);
    PVal pv_code = pf_m7_emit_expr(pv_state, pv_a);
    if (pn_truthy(({ PVal _l1566 = pv_ty; PVal _r1566 = pn_str("string"); pn_bool(pn_eq(_l1566, _r1566)); }))) {
      pv_fmt = ({ PVal _l1567 = pv_fmt; PVal _r1567 = pn_str("%s"); pn_add(_l1567, _r1567); });
      (void)(pn_list_push(pv_vals, pv_code));
    } else {
      if (pn_truthy(({ PVal _l1568 = pv_ty; PVal _r1568 = pn_str("float"); pn_bool(pn_eq(_l1568, _r1568)); }))) {
        pv_fmt = ({ PVal _l1569 = pv_fmt; PVal _r1569 = pn_str("%g"); pn_add(_l1569, _r1569); });
        (void)(pn_list_push(pv_vals, ({ PVal _l1570 = ({ PVal _l1571 = pn_str("(double)("); PVal _r1571 = pv_code; pn_add(_l1571, _r1571); }); PVal _r1570 = pn_str(")"); pn_add(_l1570, _r1570); })));
      } else {
        if (pn_truthy(({ PVal _l1572 = pv_ty; PVal _r1572 = pn_str("bool"); pn_bool(pn_eq(_l1572, _r1572)); }))) {
          pv_fmt = ({ PVal _l1573 = pv_fmt; PVal _r1573 = pn_str("%s"); pn_add(_l1573, _r1573); });
          (void)(pn_list_push(pv_vals, ({ PVal _l1574 = ({ PVal _l1575 = pn_str("("); PVal _r1575 = pv_code; pn_add(_l1575, _r1575); }); PVal _r1574 = pn_str(") ? \"true\" : \"false\""); pn_add(_l1574, _r1574); })));
        } else {
          pv_fmt = ({ PVal _l1576 = pv_fmt; PVal _r1576 = pn_str("%lld"); pn_add(_l1576, _r1576); });
          (void)(pn_list_push(pv_vals, ({ PVal _l1577 = ({ PVal _l1578 = pn_str("(long long)("); PVal _r1578 = pv_code; pn_add(_l1578, _r1578); }); PVal _r1577 = pn_str(")"); pn_add(_l1577, _r1577); })));
        }
      }
    }
    pv_i = ({ PVal _l1579 = pv_i; PVal _r1579 = pn_int(1LL); pn_add(_l1579, _r1579); });
  }
  return ({ PVal _l1580 = ({ PVal _l1581 = ({ PVal _l1582 = ({ PVal _l1583 = pn_str("printf(\""); PVal _r1583 = pv_fmt; pn_add(_l1583, _r1583); }); PVal _r1582 = pn_str("\\n\", "); pn_add(_l1582, _r1582); }); PVal _r1581 = pn_join(pv_vals, pn_str(", ")); pn_add(_l1581, _r1581); }); PVal _r1580 = pn_str(")"); pn_add(_l1580, _r1580); });
  return pn_null();
}

static PVal pf_m7_emit_expr(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1584 = pv_k; PVal _r1584 = pn_str("Int"); pn_bool(pn_eq(_l1584, _r1584)); }))) {
    return ({ PVal _l1585 = pn_to_str(pn_get(pv_e, pn_str("v"))); PVal _r1585 = pn_str("LL"); pn_add(_l1585, _r1585); });
  }
  if (pn_truthy(({ PVal _l1586 = pv_k; PVal _r1586 = pn_str("Float"); pn_bool(pn_eq(_l1586, _r1586)); }))) {
    PVal pv_fs = pn_to_str(pn_get(pv_e, pn_str("v")));
    if (pn_truthy(({ PVal _a1587 = ({ PVal _a1588 = ({ PVal _l1589 = pn_index_of(pv_fs, pn_str(".")); PVal _r1589 = pn_int(0LL); pn_bool(pn_cmp(_l1589, _r1589) < 0); }); pn_truthy(_a1588) ? (({ PVal _l1590 = pn_index_of(pv_fs, pn_str("e")); PVal _r1590 = pn_int(0LL); pn_bool(pn_cmp(_l1590, _r1590) < 0); })) : _a1588; }); pn_truthy(_a1587) ? (({ PVal _l1591 = pn_index_of(pv_fs, pn_str("E")); PVal _r1591 = pn_int(0LL); pn_bool(pn_cmp(_l1591, _r1591) < 0); })) : _a1587; }))) {
      pv_fs = ({ PVal _l1592 = pv_fs; PVal _r1592 = pn_str(".0"); pn_add(_l1592, _r1592); });
    }
    return pv_fs;
  }
  if (pn_truthy(({ PVal _l1593 = pv_k; PVal _r1593 = pn_str("Bool"); pn_bool(pn_eq(_l1593, _r1593)); }))) {
    if (pn_truthy(pn_get(pv_e, pn_str("v")))) {
      return pn_str("1");
    }
    return pn_str("0");
  }
  if (pn_truthy(({ PVal _l1594 = pv_k; PVal _r1594 = pn_str("Null"); pn_bool(pn_eq(_l1594, _r1594)); }))) {
    return pn_str("0LL");
  }
  if (pn_truthy(({ PVal _l1595 = pv_k; PVal _r1595 = pn_str("Str"); pn_bool(pn_eq(_l1595, _r1595)); }))) {
    return ({ PVal _l1596 = ({ PVal _l1597 = pn_str("\""); PVal _r1597 = pf_m7_c_escape(pn_get(pv_e, pn_str("v"))); pn_add(_l1597, _r1597); }); PVal _r1596 = pn_str("\""); pn_add(_l1596, _r1596); });
  }
  if (pn_truthy(({ PVal _l1598 = pv_k; PVal _r1598 = pn_str("Ident"); pn_bool(pn_eq(_l1598, _r1598)); }))) {
    return pn_get(pv_e, pn_str("name"));
  }
  if (pn_truthy(({ PVal _l1599 = pv_k; PVal _r1599 = pn_str("Array"); pn_bool(pn_eq(_l1599, _r1599)); }))) {
    pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
    PVal pv_items = pn_get(pv_e, pn_str("items"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1600 = pv_i; PVal _r1600 = pn_len(pv_items); pn_bool(pn_cmp(_l1600, _r1600) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_m7_emit_expr(pv_state, pn_get(pv_items, pv_i))));
      pv_i = ({ PVal _l1601 = pv_i; PVal _r1601 = pn_int(1LL); pn_add(_l1601, _r1601); });
    }
    if (pn_truthy(({ PVal _l1602 = pn_len(pv_parts); PVal _r1602 = pn_int(0LL); pn_bool(pn_eq(_l1602, _r1602)); }))) {
      return pn_str("pano_arr_new(0)");
    }
    return ({ PVal _l1603 = ({ PVal _l1604 = ({ PVal _l1605 = ({ PVal _l1606 = pn_str("pano_arr_of("); PVal _r1606 = pn_to_str(pn_len(pv_parts)); pn_add(_l1606, _r1606); }); PVal _r1605 = pn_str(", (long long[]){"); pn_add(_l1605, _r1605); }); PVal _r1604 = pn_join(pv_parts, pn_str(", ")); pn_add(_l1604, _r1604); }); PVal _r1603 = pn_str("})"); pn_add(_l1603, _r1603); });
  }
  if (pn_truthy(({ PVal _l1607 = pv_k; PVal _r1607 = pn_str("Index"); pn_bool(pn_eq(_l1607, _r1607)); }))) {
    pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
    return ({ PVal _l1608 = ({ PVal _l1609 = ({ PVal _l1610 = ({ PVal _l1611 = pn_str("("); PVal _r1611 = pf_m7_emit_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l1611, _r1611); }); PVal _r1610 = pn_str(".data["); pn_add(_l1610, _r1610); }); PVal _r1609 = pf_m7_emit_expr(pv_state, pn_get(pv_e, pn_str("idx"))); pn_add(_l1609, _r1609); }); PVal _r1608 = pn_str("])"); pn_add(_l1608, _r1608); });
  }
  if (pn_truthy(({ PVal _l1612 = pv_k; PVal _r1612 = pn_str("Un"); pn_bool(pn_eq(_l1612, _r1612)); }))) {
    if (pn_truthy(({ PVal _l1613 = pn_get(pv_e, pn_str("op")); PVal _r1613 = pn_str("not"); pn_bool(pn_eq(_l1613, _r1613)); }))) {
      return ({ PVal _l1614 = ({ PVal _l1615 = pn_str("(!"); PVal _r1615 = pf_m7_emit_expr(pv_state, pn_get(pv_e, pn_str("e"))); pn_add(_l1615, _r1615); }); PVal _r1614 = pn_str(")"); pn_add(_l1614, _r1614); });
    }
    return ({ PVal _l1616 = ({ PVal _l1617 = pn_str("(-"); PVal _r1617 = pf_m7_emit_expr(pv_state, pn_get(pv_e, pn_str("e"))); pn_add(_l1617, _r1617); }); PVal _r1616 = pn_str(")"); pn_add(_l1616, _r1616); });
  }
  if (pn_truthy(({ PVal _l1618 = pv_k; PVal _r1618 = pn_str("Bin"); pn_bool(pn_eq(_l1618, _r1618)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    PVal pv_lt = pf_m7_infer_type(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rt = pf_m7_infer_type(pv_state, pn_get(pv_e, pn_str("r")));
    PVal pv_lc = pf_m7_emit_expr(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rc = pf_m7_emit_expr(pv_state, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _a1619 = ({ PVal _l1620 = pv_lt; PVal _r1620 = pn_str("string"); pn_bool(pn_eq(_l1620, _r1620)); }); pn_truthy(_a1619) ? (({ PVal _l1621 = pv_rt; PVal _r1621 = pn_str("string"); pn_bool(pn_eq(_l1621, _r1621)); })) : _a1619; }))) {
      if (pn_truthy(({ PVal _l1622 = pv_op; PVal _r1622 = pn_str("+"); pn_bool(pn_eq(_l1622, _r1622)); }))) {
        pn_set(pv_state, pn_str("need_strcat"), pn_bool(1));
        return ({ PVal _l1623 = ({ PVal _l1624 = ({ PVal _l1625 = ({ PVal _l1626 = pn_str("pano_str_cat("); PVal _r1626 = pv_lc; pn_add(_l1626, _r1626); }); PVal _r1625 = pn_str(", "); pn_add(_l1625, _r1625); }); PVal _r1624 = pv_rc; pn_add(_l1624, _r1624); }); PVal _r1623 = pn_str(")"); pn_add(_l1623, _r1623); });
      }
      if (pn_truthy(({ PVal _l1627 = pv_op; PVal _r1627 = pn_str("=="); pn_bool(pn_eq(_l1627, _r1627)); }))) {
        pn_set(pv_state, pn_str("need_strcmp"), pn_bool(1));
        return ({ PVal _l1628 = ({ PVal _l1629 = ({ PVal _l1630 = ({ PVal _l1631 = pn_str("(strcmp("); PVal _r1631 = pv_lc; pn_add(_l1631, _r1631); }); PVal _r1630 = pn_str(", "); pn_add(_l1630, _r1630); }); PVal _r1629 = pv_rc; pn_add(_l1629, _r1629); }); PVal _r1628 = pn_str(") == 0)"); pn_add(_l1628, _r1628); });
      }
      if (pn_truthy(({ PVal _l1632 = pv_op; PVal _r1632 = pn_str("!="); pn_bool(pn_eq(_l1632, _r1632)); }))) {
        pn_set(pv_state, pn_str("need_strcmp"), pn_bool(1));
        return ({ PVal _l1633 = ({ PVal _l1634 = ({ PVal _l1635 = ({ PVal _l1636 = pn_str("(strcmp("); PVal _r1636 = pv_lc; pn_add(_l1636, _r1636); }); PVal _r1635 = pn_str(", "); pn_add(_l1635, _r1635); }); PVal _r1634 = pv_rc; pn_add(_l1634, _r1634); }); PVal _r1633 = pn_str(") != 0)"); pn_add(_l1633, _r1633); });
      }
    }
    if (pn_truthy(({ PVal _a1637 = ({ PVal _a1638 = ({ PVal _o1639 = ({ PVal _l1640 = pv_op; PVal _r1640 = pn_str("/"); pn_bool(pn_eq(_l1640, _r1640)); }); pn_truthy(_o1639) ? _o1639 : (({ PVal _l1641 = pv_op; PVal _r1641 = pn_str("div"); pn_bool(pn_eq(_l1641, _r1641)); })); }); pn_truthy(_a1638) ? (({ PVal _l1642 = pv_lt; PVal _r1642 = pn_str("int"); pn_bool(pn_eq(_l1642, _r1642)); })) : _a1638; }); pn_truthy(_a1637) ? (({ PVal _l1643 = pv_rt; PVal _r1643 = pn_str("int"); pn_bool(pn_eq(_l1643, _r1643)); })) : _a1637; }))) {
      pn_set(pv_state, pn_str("need_idiv"), pn_bool(1));
      pn_set(pv_state, pn_str("need_exit"), pn_bool(1));
      return ({ PVal _l1644 = ({ PVal _l1645 = ({ PVal _l1646 = ({ PVal _l1647 = pn_str("pano_idiv("); PVal _r1647 = pv_lc; pn_add(_l1647, _r1647); }); PVal _r1646 = pn_str(", "); pn_add(_l1646, _r1646); }); PVal _r1645 = pv_rc; pn_add(_l1645, _r1645); }); PVal _r1644 = pn_str(")"); pn_add(_l1644, _r1644); });
    }
    if (pn_truthy(({ PVal _a1648 = ({ PVal _a1649 = ({ PVal _l1650 = pv_op; PVal _r1650 = pn_str("%"); pn_bool(pn_eq(_l1650, _r1650)); }); pn_truthy(_a1649) ? (({ PVal _l1651 = pv_lt; PVal _r1651 = pn_str("int"); pn_bool(pn_eq(_l1651, _r1651)); })) : _a1649; }); pn_truthy(_a1648) ? (({ PVal _l1652 = pv_rt; PVal _r1652 = pn_str("int"); pn_bool(pn_eq(_l1652, _r1652)); })) : _a1648; }))) {
      pn_set(pv_state, pn_str("need_imod"), pn_bool(1));
      pn_set(pv_state, pn_str("need_exit"), pn_bool(1));
      return ({ PVal _l1653 = ({ PVal _l1654 = ({ PVal _l1655 = ({ PVal _l1656 = pn_str("pano_imod("); PVal _r1656 = pv_lc; pn_add(_l1656, _r1656); }); PVal _r1655 = pn_str(", "); pn_add(_l1655, _r1655); }); PVal _r1654 = pv_rc; pn_add(_l1654, _r1654); }); PVal _r1653 = pn_str(")"); pn_add(_l1653, _r1653); });
    }
    if (pn_truthy(({ PVal _l1657 = pv_op; PVal _r1657 = pn_str("div"); pn_bool(pn_eq(_l1657, _r1657)); }))) {
      pv_op = pn_str("/");
    } else {
      if (pn_truthy(({ PVal _l1658 = pv_op; PVal _r1658 = pn_str("and"); pn_bool(pn_eq(_l1658, _r1658)); }))) {
        pv_op = pn_str("&&");
      } else {
        if (pn_truthy(({ PVal _l1659 = pv_op; PVal _r1659 = pn_str("or"); pn_bool(pn_eq(_l1659, _r1659)); }))) {
          pv_op = pn_str("||");
        }
      }
    }
    return ({ PVal _l1660 = ({ PVal _l1661 = ({ PVal _l1662 = ({ PVal _l1663 = ({ PVal _l1664 = ({ PVal _l1665 = pn_str("("); PVal _r1665 = pv_lc; pn_add(_l1665, _r1665); }); PVal _r1664 = pn_str(" "); pn_add(_l1664, _r1664); }); PVal _r1663 = pv_op; pn_add(_l1663, _r1663); }); PVal _r1662 = pn_str(" "); pn_add(_l1662, _r1662); }); PVal _r1661 = pv_rc; pn_add(_l1661, _r1661); }); PVal _r1660 = pn_str(")"); pn_add(_l1660, _r1660); });
  }
  if (pn_truthy(({ PVal _l1666 = pv_k; PVal _r1666 = pn_str("Method"); pn_bool(pn_eq(_l1666, _r1666)); }))) {
    PVal pv_obj = pf_m7_emit_expr(pv_state, pn_get(pv_e, pn_str("obj")));
    PVal pv_name = pn_get(pv_e, pn_str("name"));
    if (pn_truthy(({ PVal _l1667 = pv_name; PVal _r1667 = pn_str("push"); pn_bool(pn_eq(_l1667, _r1667)); }))) {
      pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
      return ({ PVal _l1668 = ({ PVal _l1669 = ({ PVal _l1670 = ({ PVal _l1671 = pn_str("pano_arr_push(&"); PVal _r1671 = pv_obj; pn_add(_l1671, _r1671); }); PVal _r1670 = pn_str(", "); pn_add(_l1670, _r1670); }); PVal _r1669 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1669, _r1669); }); PVal _r1668 = pn_str(")"); pn_add(_l1668, _r1668); });
    }
    if (pn_truthy(({ PVal _l1672 = pv_name; PVal _r1672 = pn_str("pop"); pn_bool(pn_eq(_l1672, _r1672)); }))) {
      pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
      return ({ PVal _l1673 = ({ PVal _l1674 = pn_str("pano_arr_pop(&"); PVal _r1674 = pv_obj; pn_add(_l1674, _r1674); }); PVal _r1673 = pn_str(")"); pn_add(_l1673, _r1673); });
    }
    if (pn_truthy(({ PVal _l1675 = pv_name; PVal _r1675 = pn_str("len"); pn_bool(pn_eq(_l1675, _r1675)); }))) {
      if (pn_truthy(({ PVal _l1676 = pf_m7_infer_type(pv_state, pn_get(pv_e, pn_str("obj"))); PVal _r1676 = pn_str("string"); pn_bool(pn_eq(_l1676, _r1676)); }))) {
        pn_set(pv_state, pn_str("need_strlen"), pn_bool(1));
        return ({ PVal _l1677 = ({ PVal _l1678 = pn_str("((long long)strlen("); PVal _r1678 = pv_obj; pn_add(_l1678, _r1678); }); PVal _r1677 = pn_str("))"); pn_add(_l1677, _r1677); });
      }
      pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
      return ({ PVal _l1679 = ({ PVal _l1680 = pn_str("("); PVal _r1680 = pv_obj; pn_add(_l1680, _r1680); }); PVal _r1679 = pn_str(".len)"); pn_add(_l1679, _r1679); });
    }
  }
  if (pn_truthy(({ PVal _l1681 = pv_k; PVal _r1681 = pn_str("Call"); pn_bool(pn_eq(_l1681, _r1681)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    if (pn_truthy(({ PVal _l1682 = pn_get(pv_callee, pn_str("k")); PVal _r1682 = pn_str("Ident"); pn_bool(pn_eq(_l1682, _r1682)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(({ PVal _l1683 = pv_name; PVal _r1683 = pn_str("print"); pn_bool(pn_eq(_l1683, _r1683)); }))) {
        return pf_m7_emit_print(pv_state, pn_get(pv_e, pn_str("args")));
      }
      if (pn_truthy(({ PVal _l1684 = pv_name; PVal _r1684 = pn_str("abs"); pn_bool(pn_eq(_l1684, _r1684)); }))) {
        PVal pv_at = pf_m7_infer_type(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)));
        if (pn_truthy(({ PVal _l1685 = pv_at; PVal _r1685 = pn_str("float"); pn_bool(pn_eq(_l1685, _r1685)); }))) {
          pn_set(pv_state, pn_str("need_math"), pn_bool(1));
          return ({ PVal _l1686 = ({ PVal _l1687 = pn_str("fabs("); PVal _r1687 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1687, _r1687); }); PVal _r1686 = pn_str(")"); pn_add(_l1686, _r1686); });
        }
        pn_set(pv_state, pn_str("need_llabs"), pn_bool(1));
        return ({ PVal _l1688 = ({ PVal _l1689 = pn_str("llabs("); PVal _r1689 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1689, _r1689); }); PVal _r1688 = pn_str(")"); pn_add(_l1688, _r1688); });
      }
      if (pn_truthy(({ PVal _o1690 = ({ PVal _o1691 = ({ PVal _o1692 = ({ PVal _o1693 = ({ PVal _o1694 = ({ PVal _o1695 = ({ PVal _o1696 = ({ PVal _o1697 = ({ PVal _l1698 = pv_name; PVal _r1698 = pn_str("sqrt"); pn_bool(pn_eq(_l1698, _r1698)); }); pn_truthy(_o1697) ? _o1697 : (({ PVal _l1699 = pv_name; PVal _r1699 = pn_str("sin"); pn_bool(pn_eq(_l1699, _r1699)); })); }); pn_truthy(_o1696) ? _o1696 : (({ PVal _l1700 = pv_name; PVal _r1700 = pn_str("cos"); pn_bool(pn_eq(_l1700, _r1700)); })); }); pn_truthy(_o1695) ? _o1695 : (({ PVal _l1701 = pv_name; PVal _r1701 = pn_str("tan"); pn_bool(pn_eq(_l1701, _r1701)); })); }); pn_truthy(_o1694) ? _o1694 : (({ PVal _l1702 = pv_name; PVal _r1702 = pn_str("asin"); pn_bool(pn_eq(_l1702, _r1702)); })); }); pn_truthy(_o1693) ? _o1693 : (({ PVal _l1703 = pv_name; PVal _r1703 = pn_str("acos"); pn_bool(pn_eq(_l1703, _r1703)); })); }); pn_truthy(_o1692) ? _o1692 : (({ PVal _l1704 = pv_name; PVal _r1704 = pn_str("atan"); pn_bool(pn_eq(_l1704, _r1704)); })); }); pn_truthy(_o1691) ? _o1691 : (({ PVal _l1705 = pv_name; PVal _r1705 = pn_str("exp"); pn_bool(pn_eq(_l1705, _r1705)); })); }); pn_truthy(_o1690) ? _o1690 : (({ PVal _l1706 = pv_name; PVal _r1706 = pn_str("log"); pn_bool(pn_eq(_l1706, _r1706)); })); }))) {
        pn_set(pv_state, pn_str("need_math"), pn_bool(1));
        return ({ PVal _l1707 = ({ PVal _l1708 = ({ PVal _l1709 = pv_name; PVal _r1709 = pn_str("((double)("); pn_add(_l1709, _r1709); }); PVal _r1708 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1708, _r1708); }); PVal _r1707 = pn_str("))"); pn_add(_l1707, _r1707); });
      }
      if (pn_truthy(({ PVal _o1710 = ({ PVal _o1711 = ({ PVal _l1712 = pv_name; PVal _r1712 = pn_str("floor"); pn_bool(pn_eq(_l1712, _r1712)); }); pn_truthy(_o1711) ? _o1711 : (({ PVal _l1713 = pv_name; PVal _r1713 = pn_str("ceil"); pn_bool(pn_eq(_l1713, _r1713)); })); }); pn_truthy(_o1710) ? _o1710 : (({ PVal _l1714 = pv_name; PVal _r1714 = pn_str("round"); pn_bool(pn_eq(_l1714, _r1714)); })); }))) {
        pn_set(pv_state, pn_str("need_math"), pn_bool(1));
        return ({ PVal _l1715 = ({ PVal _l1716 = ({ PVal _l1717 = ({ PVal _l1718 = pn_str("((long long)"); PVal _r1718 = pv_name; pn_add(_l1718, _r1718); }); PVal _r1717 = pn_str("((double)("); pn_add(_l1717, _r1717); }); PVal _r1716 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1716, _r1716); }); PVal _r1715 = pn_str(")))"); pn_add(_l1715, _r1715); });
      }
      if (pn_truthy(({ PVal _o1719 = ({ PVal _l1720 = pv_name; PVal _r1720 = pn_str("atan2"); pn_bool(pn_eq(_l1720, _r1720)); }); pn_truthy(_o1719) ? _o1719 : (({ PVal _l1721 = pv_name; PVal _r1721 = pn_str("pow"); pn_bool(pn_eq(_l1721, _r1721)); })); }))) {
        pn_set(pv_state, pn_str("need_math"), pn_bool(1));
        return ({ PVal _l1722 = ({ PVal _l1723 = ({ PVal _l1724 = ({ PVal _l1725 = ({ PVal _l1726 = pv_name; PVal _r1726 = pn_str("((double)("); pn_add(_l1726, _r1726); }); PVal _r1725 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1725, _r1725); }); PVal _r1724 = pn_str("), (double)("); pn_add(_l1724, _r1724); }); PVal _r1723 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(1LL))); pn_add(_l1723, _r1723); }); PVal _r1722 = pn_str("))"); pn_add(_l1722, _r1722); });
      }
      if (pn_truthy(({ PVal _l1727 = pv_name; PVal _r1727 = pn_str("len"); pn_bool(pn_eq(_l1727, _r1727)); }))) {
        PVal pv_ty = pf_m7_infer_type(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)));
        PVal pv_code = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)));
        if (pn_truthy(({ PVal _l1728 = pv_ty; PVal _r1728 = pn_str("string"); pn_bool(pn_eq(_l1728, _r1728)); }))) {
          pn_set(pv_state, pn_str("need_strlen"), pn_bool(1));
          return ({ PVal _l1729 = ({ PVal _l1730 = pn_str("((long long)strlen("); PVal _r1730 = pv_code; pn_add(_l1730, _r1730); }); PVal _r1729 = pn_str("))"); pn_add(_l1729, _r1729); });
        }
        pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
        return ({ PVal _l1731 = ({ PVal _l1732 = pn_str("("); PVal _r1732 = pv_code; pn_add(_l1732, _r1732); }); PVal _r1731 = pn_str(".len)"); pn_add(_l1731, _r1731); });
      }
      if (pn_truthy(({ PVal _l1733 = pv_name; PVal _r1733 = pn_str("int"); pn_bool(pn_eq(_l1733, _r1733)); }))) {
        return ({ PVal _l1734 = ({ PVal _l1735 = pn_str("((long long)("); PVal _r1735 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1735, _r1735); }); PVal _r1734 = pn_str("))"); pn_add(_l1734, _r1734); });
      }
      if (pn_truthy(({ PVal _l1736 = pv_name; PVal _r1736 = pn_str("float"); pn_bool(pn_eq(_l1736, _r1736)); }))) {
        return ({ PVal _l1737 = ({ PVal _l1738 = pn_str("((double)("); PVal _r1738 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1738, _r1738); }); PVal _r1737 = pn_str("))"); pn_add(_l1737, _r1737); });
      }
    }
    PVal pv_call_args = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1739 = pv_i; PVal _r1739 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l1739, _r1739) < 0); }))) {
      (void)(pn_list_push(pv_call_args, pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pv_i))));
      pv_i = ({ PVal _l1740 = pv_i; PVal _r1740 = pn_int(1LL); pn_add(_l1740, _r1740); });
    }
    return ({ PVal _l1741 = ({ PVal _l1742 = ({ PVal _l1743 = pf_m7_emit_expr(pv_state, pv_callee); PVal _r1743 = pn_str("("); pn_add(_l1743, _r1743); }); PVal _r1742 = pn_join(pv_call_args, pn_str(", ")); pn_add(_l1742, _r1742); }); PVal _r1741 = pn_str(")"); pn_add(_l1741, _r1741); });
  }
  return pn_str("0LL");
  return pn_null();
}

static PVal pf_m7_emit_stmt(PVal pv_state, PVal pv_s, PVal pv_indent) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l1744 = pv_k; PVal _r1744 = pn_str("Let"); pn_bool(pn_eq(_l1744, _r1744)); }))) {
    PVal pv_ty = pn_get(pv_s, pn_str("ty"));
    if (pn_truthy(({ PVal _o1745 = ({ PVal _l1746 = pv_ty; PVal _r1746 = pn_str(""); pn_bool(pn_eq(_l1746, _r1746)); }); pn_truthy(_o1745) ? _o1745 : (({ PVal _l1747 = pv_ty; PVal _r1747 = pn_str("any"); pn_bool(pn_eq(_l1747, _r1747)); })); }))) {
      pv_ty = pf_m7_infer_type(pv_state, pn_get(pv_s, pn_str("val")));
    }
    pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_s, pn_str("name")), pv_ty);
    return ({ PVal _l1748 = ({ PVal _l1749 = ({ PVal _l1750 = ({ PVal _l1751 = ({ PVal _l1752 = ({ PVal _l1753 = pv_indent; PVal _r1753 = pf_m7_c_type(pv_ty); pn_add(_l1753, _r1753); }); PVal _r1752 = pn_str(" "); pn_add(_l1752, _r1752); }); PVal _r1751 = pn_get(pv_s, pn_str("name")); pn_add(_l1751, _r1751); }); PVal _r1750 = pn_str(" = "); pn_add(_l1750, _r1750); }); PVal _r1749 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1749, _r1749); }); PVal _r1748 = pn_str(";\n"); pn_add(_l1748, _r1748); });
  }
  if (pn_truthy(({ PVal _l1754 = pv_k; PVal _r1754 = pn_str("Assign"); pn_bool(pn_eq(_l1754, _r1754)); }))) {
    if (pn_truthy(({ PVal _a1755 = ({ PVal _a1756 = ({ PVal _l1757 = pn_get(pv_s, pn_str("op")); PVal _r1757 = pn_str("/="); pn_bool(pn_eq(_l1757, _r1757)); }); pn_truthy(_a1756) ? (({ PVal _l1758 = pn_get(pn_get(pv_s, pn_str("target")), pn_str("k")); PVal _r1758 = pn_str("Ident"); pn_bool(pn_eq(_l1758, _r1758)); })) : _a1756; }); pn_truthy(_a1755) ? (({ PVal _l1759 = pf_m7_infer_type(pv_state, pn_get(pv_s, pn_str("target"))); PVal _r1759 = pn_str("int"); pn_bool(pn_eq(_l1759, _r1759)); })) : _a1755; }))) {
      pn_set(pv_state, pn_str("need_idiv"), pn_bool(1));
      pn_set(pv_state, pn_str("need_exit"), pn_bool(1));
      return ({ PVal _l1760 = ({ PVal _l1761 = ({ PVal _l1762 = ({ PVal _l1763 = ({ PVal _l1764 = ({ PVal _l1765 = pv_indent; PVal _r1765 = pn_get(pn_get(pv_s, pn_str("target")), pn_str("name")); pn_add(_l1765, _r1765); }); PVal _r1764 = pn_str(" = pano_idiv("); pn_add(_l1764, _r1764); }); PVal _r1763 = pn_get(pn_get(pv_s, pn_str("target")), pn_str("name")); pn_add(_l1763, _r1763); }); PVal _r1762 = pn_str(", "); pn_add(_l1762, _r1762); }); PVal _r1761 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1761, _r1761); }); PVal _r1760 = pn_str(");\n"); pn_add(_l1760, _r1760); });
    }
    return ({ PVal _l1766 = ({ PVal _l1767 = ({ PVal _l1768 = ({ PVal _l1769 = ({ PVal _l1770 = ({ PVal _l1771 = pv_indent; PVal _r1771 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("target"))); pn_add(_l1771, _r1771); }); PVal _r1770 = pn_str(" "); pn_add(_l1770, _r1770); }); PVal _r1769 = pn_get(pv_s, pn_str("op")); pn_add(_l1769, _r1769); }); PVal _r1768 = pn_str(" "); pn_add(_l1768, _r1768); }); PVal _r1767 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1767, _r1767); }); PVal _r1766 = pn_str(";\n"); pn_add(_l1766, _r1766); });
  }
  if (pn_truthy(({ PVal _l1772 = pv_k; PVal _r1772 = pn_str("Return"); pn_bool(pn_eq(_l1772, _r1772)); }))) {
    if (pn_truthy(({ PVal _l1773 = pn_get(pv_s, pn_str("val")); PVal _r1773 = pn_null(); pn_bool(pn_eq(_l1773, _r1773)); }))) {
      return ({ PVal _l1774 = pv_indent; PVal _r1774 = pn_str("return 0;\n"); pn_add(_l1774, _r1774); });
    }
    return ({ PVal _l1775 = ({ PVal _l1776 = ({ PVal _l1777 = pv_indent; PVal _r1777 = pn_str("return "); pn_add(_l1777, _r1777); }); PVal _r1776 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1776, _r1776); }); PVal _r1775 = pn_str(";\n"); pn_add(_l1775, _r1775); });
  }
  if (pn_truthy(({ PVal _l1778 = pv_k; PVal _r1778 = pn_str("Break"); pn_bool(pn_eq(_l1778, _r1778)); }))) {
    return ({ PVal _l1779 = pv_indent; PVal _r1779 = pn_str("break;\n"); pn_add(_l1779, _r1779); });
  }
  if (pn_truthy(({ PVal _l1780 = pv_k; PVal _r1780 = pn_str("Continue"); pn_bool(pn_eq(_l1780, _r1780)); }))) {
    return ({ PVal _l1781 = pv_indent; PVal _r1781 = pn_str("continue;\n"); pn_add(_l1781, _r1781); });
  }
  if (pn_truthy(({ PVal _l1782 = pv_k; PVal _r1782 = pn_str("Assert"); pn_bool(pn_eq(_l1782, _r1782)); }))) {
    pn_set(pv_state, pn_str("need_puts"), pn_bool(1));
    pn_set(pv_state, pn_str("need_exit"), pn_bool(1));
    return ({ PVal _l1783 = ({ PVal _l1784 = ({ PVal _l1785 = pv_indent; PVal _r1785 = pn_str("if (!("); pn_add(_l1785, _r1785); }); PVal _r1784 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1784, _r1784); }); PVal _r1783 = pn_str(")) { puts(\"assertion failed\"); exit(1); }\n"); pn_add(_l1783, _r1783); });
  }
  if (pn_truthy(({ PVal _l1786 = pv_k; PVal _r1786 = pn_str("If"); pn_bool(pn_eq(_l1786, _r1786)); }))) {
    PVal pv_out = ({ PVal _l1787 = ({ PVal _l1788 = ({ PVal _l1789 = pv_indent; PVal _r1789 = pn_str("if ("); pn_add(_l1789, _r1789); }); PVal _r1788 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l1788, _r1788); }); PVal _r1787 = pn_str(") {\n"); pn_add(_l1787, _r1787); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1790 = pv_i; PVal _r1790 = pn_len(pn_get(pv_s, pn_str("then"))); pn_bool(pn_cmp(_l1790, _r1790) < 0); }))) {
      pv_out = ({ PVal _l1791 = pv_out; PVal _r1791 = pf_m7_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("then")), pv_i), ({ PVal _l1792 = pv_indent; PVal _r1792 = pn_str("  "); pn_add(_l1792, _r1792); })); pn_add(_l1791, _r1791); });
      pv_i = ({ PVal _l1793 = pv_i; PVal _r1793 = pn_int(1LL); pn_add(_l1793, _r1793); });
    }
    pv_out = ({ PVal _l1794 = ({ PVal _l1795 = pv_out; PVal _r1795 = pv_indent; pn_add(_l1795, _r1795); }); PVal _r1794 = pn_str("}"); pn_add(_l1794, _r1794); });
    if (pn_truthy(({ PVal _l1796 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r1796 = pn_int(0LL); pn_bool(pn_cmp(_l1796, _r1796) > 0); }))) {
      pv_out = ({ PVal _l1797 = pv_out; PVal _r1797 = pn_str(" else {\n"); pn_add(_l1797, _r1797); });
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l1798 = pv_j; PVal _r1798 = pn_len(pn_get(pv_s, pn_str("else"))); pn_bool(pn_cmp(_l1798, _r1798) < 0); }))) {
        pv_out = ({ PVal _l1799 = pv_out; PVal _r1799 = pf_m7_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("else")), pv_j), ({ PVal _l1800 = pv_indent; PVal _r1800 = pn_str("  "); pn_add(_l1800, _r1800); })); pn_add(_l1799, _r1799); });
        pv_j = ({ PVal _l1801 = pv_j; PVal _r1801 = pn_int(1LL); pn_add(_l1801, _r1801); });
      }
      pv_out = ({ PVal _l1802 = ({ PVal _l1803 = pv_out; PVal _r1803 = pv_indent; pn_add(_l1803, _r1803); }); PVal _r1802 = pn_str("}"); pn_add(_l1802, _r1802); });
    }
    return ({ PVal _l1804 = pv_out; PVal _r1804 = pn_str("\n"); pn_add(_l1804, _r1804); });
  }
  if (pn_truthy(({ PVal _l1805 = pv_k; PVal _r1805 = pn_str("While"); pn_bool(pn_eq(_l1805, _r1805)); }))) {
    PVal pv_out = ({ PVal _l1806 = ({ PVal _l1807 = ({ PVal _l1808 = pv_indent; PVal _r1808 = pn_str("while ("); pn_add(_l1808, _r1808); }); PVal _r1807 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l1807, _r1807); }); PVal _r1806 = pn_str(") {\n"); pn_add(_l1806, _r1806); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1809 = pv_i; PVal _r1809 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1809, _r1809) < 0); }))) {
      pv_out = ({ PVal _l1810 = pv_out; PVal _r1810 = pf_m7_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l1811 = pv_indent; PVal _r1811 = pn_str("  "); pn_add(_l1811, _r1811); })); pn_add(_l1810, _r1810); });
      pv_i = ({ PVal _l1812 = pv_i; PVal _r1812 = pn_int(1LL); pn_add(_l1812, _r1812); });
    }
    return ({ PVal _l1813 = ({ PVal _l1814 = pv_out; PVal _r1814 = pv_indent; pn_add(_l1814, _r1814); }); PVal _r1813 = pn_str("}\n"); pn_add(_l1813, _r1813); });
  }
  if (pn_truthy(({ PVal _l1815 = pv_k; PVal _r1815 = pn_str("For"); pn_bool(pn_eq(_l1815, _r1815)); }))) {
    PVal pv_it = pn_get(pv_s, pn_str("iter"));
    if (pn_truthy(({ PVal _a1816 = ({ PVal _a1817 = ({ PVal _l1818 = pn_get(pv_it, pn_str("k")); PVal _r1818 = pn_str("Call"); pn_bool(pn_eq(_l1818, _r1818)); }); pn_truthy(_a1817) ? (({ PVal _l1819 = pn_get(pn_get(pv_it, pn_str("callee")), pn_str("k")); PVal _r1819 = pn_str("Ident"); pn_bool(pn_eq(_l1819, _r1819)); })) : _a1817; }); pn_truthy(_a1816) ? (({ PVal _l1820 = pn_get(pn_get(pv_it, pn_str("callee")), pn_str("name")); PVal _r1820 = pn_str("range"); pn_bool(pn_eq(_l1820, _r1820)); })) : _a1816; }))) {
      PVal pv_start = pn_str("0LL");
      PVal pv_stop = pn_str("0LL");
      if (pn_truthy(({ PVal _l1821 = pn_len(pn_get(pv_it, pn_str("args"))); PVal _r1821 = pn_int(1LL); pn_bool(pn_eq(_l1821, _r1821)); }))) {
        pv_stop = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_it, pn_str("args")), pn_int(0LL)));
      } else {
        if (pn_truthy(({ PVal _l1822 = pn_len(pn_get(pv_it, pn_str("args"))); PVal _r1822 = pn_int(2LL); pn_bool(pn_cmp(_l1822, _r1822) >= 0); }))) {
          pv_start = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_it, pn_str("args")), pn_int(0LL)));
          pv_stop = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_it, pn_str("args")), pn_int(1LL)));
        }
      }
      pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_s, pn_str("var")), pn_str("int"));
      PVal pv_out = ({ PVal _l1823 = ({ PVal _l1824 = ({ PVal _l1825 = ({ PVal _l1826 = ({ PVal _l1827 = ({ PVal _l1828 = ({ PVal _l1829 = ({ PVal _l1830 = ({ PVal _l1831 = ({ PVal _l1832 = ({ PVal _l1833 = pv_indent; PVal _r1833 = pn_str("for (long long "); pn_add(_l1833, _r1833); }); PVal _r1832 = pn_get(pv_s, pn_str("var")); pn_add(_l1832, _r1832); }); PVal _r1831 = pn_str(" = "); pn_add(_l1831, _r1831); }); PVal _r1830 = pv_start; pn_add(_l1830, _r1830); }); PVal _r1829 = pn_str("; "); pn_add(_l1829, _r1829); }); PVal _r1828 = pn_get(pv_s, pn_str("var")); pn_add(_l1828, _r1828); }); PVal _r1827 = pn_str(" < "); pn_add(_l1827, _r1827); }); PVal _r1826 = pv_stop; pn_add(_l1826, _r1826); }); PVal _r1825 = pn_str("; "); pn_add(_l1825, _r1825); }); PVal _r1824 = pn_get(pv_s, pn_str("var")); pn_add(_l1824, _r1824); }); PVal _r1823 = pn_str("++) {\n"); pn_add(_l1823, _r1823); });
      PVal pv_i = pn_int(0LL);
      while (pn_truthy(({ PVal _l1834 = pv_i; PVal _r1834 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1834, _r1834) < 0); }))) {
        pv_out = ({ PVal _l1835 = pv_out; PVal _r1835 = pf_m7_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l1836 = pv_indent; PVal _r1836 = pn_str("  "); pn_add(_l1836, _r1836); })); pn_add(_l1835, _r1835); });
        pv_i = ({ PVal _l1837 = pv_i; PVal _r1837 = pn_int(1LL); pn_add(_l1837, _r1837); });
      }
      return ({ PVal _l1838 = ({ PVal _l1839 = pv_out; PVal _r1839 = pv_indent; pn_add(_l1839, _r1839); }); PVal _r1838 = pn_str("}\n"); pn_add(_l1838, _r1838); });
    }
    pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
    pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_s, pn_str("var")), pn_str("int"));
    PVal pv_arr_expr = pf_m7_emit_expr(pv_state, pv_it);
    PVal pv_out = ({ PVal _l1840 = ({ PVal _l1841 = ({ PVal _l1842 = ({ PVal _l1843 = ({ PVal _l1844 = pv_indent; PVal _r1844 = pn_str("{ PanoArr _arr = "); pn_add(_l1844, _r1844); }); PVal _r1843 = pv_arr_expr; pn_add(_l1843, _r1843); }); PVal _r1842 = pn_str("; for (long long _i = 0; _i < _arr.len; _i++) { long long "); pn_add(_l1842, _r1842); }); PVal _r1841 = pn_get(pv_s, pn_str("var")); pn_add(_l1841, _r1841); }); PVal _r1840 = pn_str(" = _arr.data[_i];\n"); pn_add(_l1840, _r1840); });
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l1845 = pv_j; PVal _r1845 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1845, _r1845) < 0); }))) {
      pv_out = ({ PVal _l1846 = pv_out; PVal _r1846 = pf_m7_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_j), ({ PVal _l1847 = pv_indent; PVal _r1847 = pn_str("  "); pn_add(_l1847, _r1847); })); pn_add(_l1846, _r1846); });
      pv_j = ({ PVal _l1848 = pv_j; PVal _r1848 = pn_int(1LL); pn_add(_l1848, _r1848); });
    }
    return ({ PVal _l1849 = ({ PVal _l1850 = pv_out; PVal _r1850 = pv_indent; pn_add(_l1850, _r1850); }); PVal _r1849 = pn_str("} }\n"); pn_add(_l1849, _r1849); });
  }
  if (pn_truthy(({ PVal _l1851 = pv_k; PVal _r1851 = pn_str("ExprStmt"); pn_bool(pn_eq(_l1851, _r1851)); }))) {
    return ({ PVal _l1852 = ({ PVal _l1853 = pv_indent; PVal _r1853 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("expr"))); pn_add(_l1853, _r1853); }); PVal _r1852 = pn_str(";\n"); pn_add(_l1852, _r1852); });
  }
  return pn_str("");
  return pn_null();
}

static PVal pf_m7_emit_c(PVal pv_prog) {
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_fn_rets = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1854 = pv_i; PVal _r1854 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1854, _r1854) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1855 = pn_get(pv_s, pn_str("k")); PVal _r1855 = pn_str("Fn"); pn_bool(pn_eq(_l1855, _r1855)); }))) {
      PVal pv_ret = pn_get(pv_s, pn_str("ret"));
      if (pn_truthy(({ PVal _o1856 = ({ PVal _l1857 = pv_ret; PVal _r1857 = pn_str("any"); pn_bool(pn_eq(_l1857, _r1857)); }); pn_truthy(_o1856) ? _o1856 : (({ PVal _l1858 = pv_ret; PVal _r1858 = pn_str("null"); pn_bool(pn_eq(_l1858, _r1858)); })); }))) {
        pv_ret = pn_str("int");
      }
      pn_set(pv_fn_rets, pn_get(pv_s, pn_str("name")), pv_ret);
    }
    pv_i = ({ PVal _l1859 = pv_i; PVal _r1859 = pn_int(1LL); pn_add(_l1859, _r1859); });
  }
  PVal pv_protos = pn_str("");
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1860 = pv_i; PVal _r1860 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1860, _r1860) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1861 = pn_get(pv_s, pn_str("k")); PVal _r1861 = pn_str("Fn"); pn_bool(pn_eq(_l1861, _r1861)); }))) {
      PVal pv_ptypes = pn_list_new();
      PVal pv_pi = pn_int(0LL);
      while (pn_truthy(({ PVal _l1862 = pv_pi; PVal _r1862 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l1862, _r1862) < 0); }))) {
        (void)(pn_list_push(pv_ptypes, pf_m7_c_type(pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_pi), pn_str("ty")))));
        pv_pi = ({ PVal _l1863 = pv_pi; PVal _r1863 = pn_int(1LL); pn_add(_l1863, _r1863); });
      }
      PVal pv_pret = pn_get(pv_s, pn_str("ret"));
      if (pn_truthy(({ PVal _o1864 = ({ PVal _l1865 = pv_pret; PVal _r1865 = pn_str("any"); pn_bool(pn_eq(_l1865, _r1865)); }); pn_truthy(_o1864) ? _o1864 : (({ PVal _l1866 = pv_pret; PVal _r1866 = pn_str("null"); pn_bool(pn_eq(_l1866, _r1866)); })); }))) {
        pv_pret = pn_str("int");
      }
      pv_protos = ({ PVal _l1867 = ({ PVal _l1868 = ({ PVal _l1869 = ({ PVal _l1870 = ({ PVal _l1871 = ({ PVal _l1872 = pv_protos; PVal _r1872 = pf_m7_c_type(pv_pret); pn_add(_l1872, _r1872); }); PVal _r1871 = pn_str(" "); pn_add(_l1871, _r1871); }); PVal _r1870 = pn_get(pv_s, pn_str("name")); pn_add(_l1870, _r1870); }); PVal _r1869 = pn_str("("); pn_add(_l1869, _r1869); }); PVal _r1868 = pn_join(pv_ptypes, pn_str(", ")); pn_add(_l1868, _r1868); }); PVal _r1867 = pn_str(");\n"); pn_add(_l1867, _r1867); });
    }
    pv_i = ({ PVal _l1873 = pv_i; PVal _r1873 = pn_int(1LL); pn_add(_l1873, _r1873); });
  }
  if (pn_truthy(({ PVal _l1874 = pn_len(pv_protos); PVal _r1874 = pn_int(0LL); pn_bool(pn_cmp(_l1874, _r1874) > 0); }))) {
    pv_protos = ({ PVal _l1875 = pv_protos; PVal _r1875 = pn_str("\n"); pn_add(_l1875, _r1875); });
  }
  PVal pv_state = ({ PVal _d1876 = pn_dict_new(); pn_dict_set(_d1876, pn_str("vars"), pn_dict_new()); pn_dict_set(_d1876, pn_str("fn_rets"), pv_fn_rets); pn_dict_set(_d1876, pn_str("need_puts"), pn_bool(0)); pn_dict_set(_d1876, pn_str("need_printf"), pn_bool(0)); pn_dict_set(_d1876, pn_str("need_llabs"), pn_bool(0)); pn_dict_set(_d1876, pn_str("need_strlen"), pn_bool(0)); pn_dict_set(_d1876, pn_str("need_strcmp"), pn_bool(0)); pn_dict_set(_d1876, pn_str("need_strcat"), pn_bool(0)); pn_dict_set(_d1876, pn_str("need_arr"), pn_bool(0)); pn_dict_set(_d1876, pn_str("need_exit"), pn_bool(0)); pn_dict_set(_d1876, pn_str("need_idiv"), pn_bool(0)); pn_dict_set(_d1876, pn_str("need_imod"), pn_bool(0)); pn_dict_set(_d1876, pn_str("need_math"), pn_bool(0)); _d1876; });
  PVal pv_body = pn_str("");
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1877 = pv_i; PVal _r1877 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1877, _r1877) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1878 = pn_get(pv_s, pn_str("k")); PVal _r1878 = pn_str("Fn"); pn_bool(pn_eq(_l1878, _r1878)); }))) {
      pn_set(pv_state, pn_str("vars"), pn_dict_new());
      PVal pv_params = pn_list_new();
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l1879 = pv_j; PVal _r1879 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l1879, _r1879) < 0); }))) {
        PVal pv_prm = pn_get(pn_get(pv_s, pn_str("params")), pv_j);
        pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_prm, pn_str("name")), pn_get(pv_prm, pn_str("ty")));
        (void)(pn_list_push(pv_params, ({ PVal _l1880 = ({ PVal _l1881 = pf_m7_c_type(pn_get(pv_prm, pn_str("ty"))); PVal _r1881 = pn_str(" "); pn_add(_l1881, _r1881); }); PVal _r1880 = pn_get(pv_prm, pn_str("name")); pn_add(_l1880, _r1880); })));
        pv_j = ({ PVal _l1882 = pv_j; PVal _r1882 = pn_int(1LL); pn_add(_l1882, _r1882); });
      }
      PVal pv_ret = pn_get(pv_s, pn_str("ret"));
      if (pn_truthy(({ PVal _o1883 = ({ PVal _l1884 = pv_ret; PVal _r1884 = pn_str("any"); pn_bool(pn_eq(_l1884, _r1884)); }); pn_truthy(_o1883) ? _o1883 : (({ PVal _l1885 = pv_ret; PVal _r1885 = pn_str("null"); pn_bool(pn_eq(_l1885, _r1885)); })); }))) {
        pv_ret = pn_str("int");
      }
      pv_body = ({ PVal _l1886 = ({ PVal _l1887 = ({ PVal _l1888 = ({ PVal _l1889 = ({ PVal _l1890 = ({ PVal _l1891 = pv_body; PVal _r1891 = pf_m7_c_type(pv_ret); pn_add(_l1891, _r1891); }); PVal _r1890 = pn_str(" "); pn_add(_l1890, _r1890); }); PVal _r1889 = pn_get(pv_s, pn_str("name")); pn_add(_l1889, _r1889); }); PVal _r1888 = pn_str("("); pn_add(_l1888, _r1888); }); PVal _r1887 = pn_join(pv_params, pn_str(", ")); pn_add(_l1887, _r1887); }); PVal _r1886 = pn_str(") {\n"); pn_add(_l1886, _r1886); });
      PVal pv_b = pn_int(0LL);
      while (pn_truthy(({ PVal _l1892 = pv_b; PVal _r1892 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1892, _r1892) < 0); }))) {
        pv_body = ({ PVal _l1893 = pv_body; PVal _r1893 = pf_m7_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_b), pn_str("  ")); pn_add(_l1893, _r1893); });
        pv_b = ({ PVal _l1894 = pv_b; PVal _r1894 = pn_int(1LL); pn_add(_l1894, _r1894); });
      }
      pv_body = ({ PVal _l1895 = pv_body; PVal _r1895 = pn_str("}\n\n"); pn_add(_l1895, _r1895); });
    }
    pv_i = ({ PVal _l1896 = pv_i; PVal _r1896 = pn_int(1LL); pn_add(_l1896, _r1896); });
  }
  pn_set(pv_state, pn_str("vars"), pn_dict_new());
  pv_body = ({ PVal _l1897 = pv_body; PVal _r1897 = pn_str("int main(void) {\n"); pn_add(_l1897, _r1897); });
  PVal pv_m = pn_int(0LL);
  while (pn_truthy(({ PVal _l1898 = pv_m; PVal _r1898 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1898, _r1898) < 0); }))) {
    PVal pv_sm = pn_get(pv_stmts, pv_m);
    if (pn_truthy(({ PVal _a1899 = ({ PVal _a1900 = ({ PVal _l1901 = pn_get(pv_sm, pn_str("k")); PVal _r1901 = pn_str("Fn"); pn_bool(!pn_eq(_l1901, _r1901)); }); pn_truthy(_a1900) ? (({ PVal _l1902 = pn_get(pv_sm, pn_str("k")); PVal _r1902 = pn_str("Struct"); pn_bool(!pn_eq(_l1902, _r1902)); })) : _a1900; }); pn_truthy(_a1899) ? (({ PVal _l1903 = pn_get(pv_sm, pn_str("k")); PVal _r1903 = pn_str("Import"); pn_bool(!pn_eq(_l1903, _r1903)); })) : _a1899; }))) {
      pv_body = ({ PVal _l1904 = pv_body; PVal _r1904 = pf_m7_emit_stmt(pv_state, pv_sm, pn_str("  ")); pn_add(_l1904, _r1904); });
    }
    pv_m = ({ PVal _l1905 = pv_m; PVal _r1905 = pn_int(1LL); pn_add(_l1905, _r1905); });
  }
  pv_body = ({ PVal _l1906 = pv_body; PVal _r1906 = pn_str("  return 0;\n}\n"); pn_add(_l1906, _r1906); });
  PVal pv_head = pn_str("");
  if (pn_truthy(pn_get(pv_state, pn_str("need_puts")))) {
    pv_head = ({ PVal _l1907 = pv_head; PVal _r1907 = pn_str("extern int puts(const char*);\n"); pn_add(_l1907, _r1907); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_printf")))) {
    pv_head = ({ PVal _l1908 = pv_head; PVal _r1908 = pn_str("extern int printf(const char*, ...);\n"); pn_add(_l1908, _r1908); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_llabs")))) {
    pv_head = ({ PVal _l1909 = pv_head; PVal _r1909 = pn_str("extern long long llabs(long long);\n"); pn_add(_l1909, _r1909); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_math")))) {
    pv_head = ({ PVal _l1910 = pv_head; PVal _r1910 = pn_str("extern double fabs(double);\nextern double sqrt(double);\nextern double sin(double);\nextern double cos(double);\nextern double tan(double);\nextern double asin(double);\nextern double acos(double);\nextern double atan(double);\nextern double atan2(double, double);\nextern double pow(double, double);\nextern double exp(double);\nextern double log(double);\nextern double floor(double);\nextern double ceil(double);\nextern double round(double);\n"); pn_add(_l1910, _r1910); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_exit")))) {
    pv_head = ({ PVal _l1911 = pv_head; PVal _r1911 = pn_str("extern void exit(int);\n"); pn_add(_l1911, _r1911); });
  }
  if (pn_truthy(({ PVal _o1912 = pn_get(pv_state, pn_str("need_strlen")); pn_truthy(_o1912) ? _o1912 : (pn_get(pv_state, pn_str("need_strcat"))); }))) {
    pv_head = ({ PVal _l1913 = pv_head; PVal _r1913 = pn_str("extern unsigned long strlen(const char*);\n"); pn_add(_l1913, _r1913); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_strcmp")))) {
    pv_head = ({ PVal _l1914 = pv_head; PVal _r1914 = pn_str("extern int strcmp(const char*, const char*);\n"); pn_add(_l1914, _r1914); });
  }
  if (pn_truthy(({ PVal _o1915 = pn_get(pv_state, pn_str("need_strcat")); pn_truthy(_o1915) ? _o1915 : (pn_get(pv_state, pn_str("need_arr"))); }))) {
    pv_head = ({ PVal _l1916 = pv_head; PVal _r1916 = pn_str("extern void* malloc(unsigned long);\n"); pn_add(_l1916, _r1916); });
    pv_head = ({ PVal _l1917 = pv_head; PVal _r1917 = pn_str("extern void* memcpy(void*, const void*, unsigned long);\n"); pn_add(_l1917, _r1917); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_arr")))) {
    pv_head = ({ PVal _l1918 = pv_head; PVal _r1918 = pn_str("extern void* realloc(void*, unsigned long);\n"); pn_add(_l1918, _r1918); });
    pv_head = ({ PVal _l1919 = pv_head; PVal _r1919 = pn_str("typedef struct { long long *data; long long len; long long cap; } PanoArr;\n"); pn_add(_l1919, _r1919); });
    pv_head = ({ PVal _l1920 = pv_head; PVal _r1920 = pn_str("static PanoArr pano_arr_new(long long cap) { PanoArr a; a.len = 0; a.cap = cap > 0 ? cap : 8; a.data = (long long*)malloc((unsigned long)a.cap * 8UL); return a; }\n"); pn_add(_l1920, _r1920); });
    pv_head = ({ PVal _l1921 = pv_head; PVal _r1921 = pn_str("static PanoArr pano_arr_of(long long n, long long *vals) { PanoArr a = pano_arr_new(n); a.len = n; memcpy(a.data, vals, (unsigned long)n * 8UL); return a; }\n"); pn_add(_l1921, _r1921); });
    pv_head = ({ PVal _l1922 = pv_head; PVal _r1922 = pn_str("static void pano_arr_push(PanoArr *a, long long v) { if (a->len >= a->cap) { a->cap *= 2; a->data = (long long*)realloc(a->data, (unsigned long)a->cap * 8UL); } a->data[a->len++] = v; }\n"); pn_add(_l1922, _r1922); });
    pv_head = ({ PVal _l1923 = pv_head; PVal _r1923 = pn_str("static long long pano_arr_pop(PanoArr *a) { return a->len > 0 ? a->data[--a->len] : 0; }\n"); pn_add(_l1923, _r1923); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_strcat")))) {
    pv_head = ({ PVal _l1924 = pv_head; PVal _r1924 = pn_str("static const char* pano_str_cat(const char* a, const char* b) { unsigned long la = strlen(a), lb = strlen(b); char* out = (char*)malloc(la + lb + 1); memcpy(out, a, la); memcpy(out + la, b, lb + 1); return out; }\n"); pn_add(_l1924, _r1924); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_idiv")))) {
    pv_head = ({ PVal _l1925 = pv_head; PVal _r1925 = pn_str("static long long pano_idiv(long long a, long long b) { if (b == 0) exit(1); if (b == -1) return (long long)(0ULL - (unsigned long long)a); long long q = a / b, r = a % b; if (r != 0 && ((r < 0) != (b < 0))) q--; return q; }\n"); pn_add(_l1925, _r1925); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_imod")))) {
    pv_head = ({ PVal _l1926 = pv_head; PVal _r1926 = pn_str("static long long pano_imod(long long a, long long b) { if (b == 0) exit(1); long long r = a % b; if (r != 0 && ((r < 0) != (b < 0))) r += b; return r; }\n"); pn_add(_l1926, _r1926); });
  }
  if (pn_truthy(({ PVal _l1927 = pn_len(pv_head); PVal _r1927 = pn_int(0LL); pn_bool(pn_cmp(_l1927, _r1927) > 0); }))) {
    pv_head = ({ PVal _l1928 = pv_head; PVal _r1928 = pn_str("\n"); pn_add(_l1928, _r1928); });
  }
  return ({ PVal _l1929 = ({ PVal _l1930 = pv_head; PVal _r1930 = pv_protos; pn_add(_l1930, _r1930); }); PVal _r1929 = pv_body; pn_add(_l1929, _r1929); });
  return pn_null();
}

static PVal pf_m7_fast_scalar(PVal pv_t) {
  return ({ PVal _o1931 = ({ PVal _o1932 = ({ PVal _o1933 = ({ PVal _l1934 = pv_t; PVal _r1934 = pn_str("int"); pn_bool(pn_eq(_l1934, _r1934)); }); pn_truthy(_o1933) ? _o1933 : (({ PVal _l1935 = pv_t; PVal _r1935 = pn_str("float"); pn_bool(pn_eq(_l1935, _r1935)); })); }); pn_truthy(_o1932) ? _o1932 : (({ PVal _l1936 = pv_t; PVal _r1936 = pn_str("bool"); pn_bool(pn_eq(_l1936, _r1936)); })); }); pn_truthy(_o1931) ? _o1931 : (({ PVal _l1937 = pv_t; PVal _r1937 = pn_str("string"); pn_bool(pn_eq(_l1937, _r1937)); })); });
  return pn_null();
}

static PVal pf_m7_fast_num(PVal pv_t) {
  return ({ PVal _o1938 = ({ PVal _l1939 = pv_t; PVal _r1939 = pn_str("int"); pn_bool(pn_eq(_l1939, _r1939)); }); pn_truthy(_o1938) ? _o1938 : (({ PVal _l1940 = pv_t; PVal _r1940 = pn_str("float"); pn_bool(pn_eq(_l1940, _r1940)); })); });
  return pn_null();
}

static PVal pf_m7_fast_copy(PVal pv_d) {
  PVal pv_out = pn_dict_new();
  { PVal _it1941 = pn_iter_keys(pv_d); for (int64_t _i1941 = 0; _i1941 < _it1941.u.l->len; _i1941++) { PVal pv_k = _it1941.u.l->items[_i1941];
    pn_set(pv_out, pv_k, pn_get(pv_d, pv_k));
  } }
  return pv_out;
  return pn_null();
}

static PVal pf_m7_fast_expr(PVal pv_st, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1942 = pv_k; PVal _r1942 = pn_str("Int"); pn_bool(pn_eq(_l1942, _r1942)); }))) {
    return pn_str("int");
  }
  if (pn_truthy(({ PVal _l1943 = pv_k; PVal _r1943 = pn_str("Float"); pn_bool(pn_eq(_l1943, _r1943)); }))) {
    return pn_str("float");
  }
  if (pn_truthy(({ PVal _l1944 = pv_k; PVal _r1944 = pn_str("Bool"); pn_bool(pn_eq(_l1944, _r1944)); }))) {
    return pn_str("bool");
  }
  if (pn_truthy(({ PVal _l1945 = pv_k; PVal _r1945 = pn_str("Str"); pn_bool(pn_eq(_l1945, _r1945)); }))) {
    return pn_str("string");
  }
  if (pn_truthy(({ PVal _l1946 = pv_k; PVal _r1946 = pn_str("Ident"); pn_bool(pn_eq(_l1946, _r1946)); }))) {
    if (pn_truthy(pn_dict_has(pn_get(pv_st, pn_str("vars")), pn_get(pv_e, pn_str("name"))))) {
      return pn_get(pn_get(pv_st, pn_str("vars")), pn_get(pv_e, pn_str("name")));
    }
    return pn_str("bad");
  }
  if (pn_truthy(({ PVal _l1947 = pv_k; PVal _r1947 = pn_str("Un"); pn_bool(pn_eq(_l1947, _r1947)); }))) {
    PVal pv_t = pf_m7_fast_expr(pv_st, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _o1948 = ({ PVal _l1949 = pv_t; PVal _r1949 = pn_str("bad"); pn_bool(pn_eq(_l1949, _r1949)); }); pn_truthy(_o1948) ? _o1948 : (({ PVal _l1950 = pv_t; PVal _r1950 = pn_str("void"); pn_bool(pn_eq(_l1950, _r1950)); })); }))) {
      return pn_str("bad");
    }
    if (pn_truthy(({ PVal _l1951 = pn_get(pv_e, pn_str("op")); PVal _r1951 = pn_str("not"); pn_bool(pn_eq(_l1951, _r1951)); }))) {
      if (pn_truthy(({ PVal _o1952 = ({ PVal _l1953 = pv_t; PVal _r1953 = pn_str("int"); pn_bool(pn_eq(_l1953, _r1953)); }); pn_truthy(_o1952) ? _o1952 : (({ PVal _l1954 = pv_t; PVal _r1954 = pn_str("bool"); pn_bool(pn_eq(_l1954, _r1954)); })); }))) {
        return pn_str("bool");
      }
      return pn_str("bad");
    }
    if (pn_truthy(pf_m7_fast_num(pv_t))) {
      return pv_t;
    }
    return pn_str("bad");
  }
  if (pn_truthy(({ PVal _l1955 = pv_k; PVal _r1955 = pn_str("Bin"); pn_bool(pn_eq(_l1955, _r1955)); }))) {
    PVal pv_lt = pf_m7_fast_expr(pv_st, pn_get(pv_e, pn_str("l")));
    if (pn_truthy(({ PVal _o1956 = ({ PVal _l1957 = pv_lt; PVal _r1957 = pn_str("bad"); pn_bool(pn_eq(_l1957, _r1957)); }); pn_truthy(_o1956) ? _o1956 : (({ PVal _l1958 = pv_lt; PVal _r1958 = pn_str("void"); pn_bool(pn_eq(_l1958, _r1958)); })); }))) {
      return pn_str("bad");
    }
    PVal pv_rt = pf_m7_fast_expr(pv_st, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _o1959 = ({ PVal _l1960 = pv_rt; PVal _r1960 = pn_str("bad"); pn_bool(pn_eq(_l1960, _r1960)); }); pn_truthy(_o1959) ? _o1959 : (({ PVal _l1961 = pv_rt; PVal _r1961 = pn_str("void"); pn_bool(pn_eq(_l1961, _r1961)); })); }))) {
      return pn_str("bad");
    }
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _l1962 = pv_op; PVal _r1962 = pn_str("+"); pn_bool(pn_eq(_l1962, _r1962)); }))) {
      if (pn_truthy(({ PVal _o1963 = ({ PVal _l1964 = pv_lt; PVal _r1964 = pn_str("string"); pn_bool(pn_eq(_l1964, _r1964)); }); pn_truthy(_o1963) ? _o1963 : (({ PVal _l1965 = pv_rt; PVal _r1965 = pn_str("string"); pn_bool(pn_eq(_l1965, _r1965)); })); }))) {
        if (pn_truthy(({ PVal _a1966 = ({ PVal _l1967 = pv_lt; PVal _r1967 = pn_str("string"); pn_bool(pn_eq(_l1967, _r1967)); }); pn_truthy(_a1966) ? (({ PVal _l1968 = pv_rt; PVal _r1968 = pn_str("string"); pn_bool(pn_eq(_l1968, _r1968)); })) : _a1966; }))) {
          return pn_str("string");
        }
        return pn_str("bad");
      }
      if (pn_truthy(({ PVal _a1969 = ({ PVal _l1970 = pv_lt; PVal _r1970 = pn_str("int"); pn_bool(pn_eq(_l1970, _r1970)); }); pn_truthy(_a1969) ? (({ PVal _l1971 = pv_rt; PVal _r1971 = pn_str("int"); pn_bool(pn_eq(_l1971, _r1971)); })) : _a1969; }))) {
        return pn_str("int");
      }
      if (pn_truthy(({ PVal _a1972 = pf_m7_fast_num(pv_lt); pn_truthy(_a1972) ? (pf_m7_fast_num(pv_rt)) : _a1972; }))) {
        return pn_str("float");
      }
      return pn_str("bad");
    }
    if (pn_truthy(({ PVal _o1973 = ({ PVal _o1974 = ({ PVal _o1975 = ({ PVal _o1976 = ({ PVal _l1977 = pv_op; PVal _r1977 = pn_str("-"); pn_bool(pn_eq(_l1977, _r1977)); }); pn_truthy(_o1976) ? _o1976 : (({ PVal _l1978 = pv_op; PVal _r1978 = pn_str("*"); pn_bool(pn_eq(_l1978, _r1978)); })); }); pn_truthy(_o1975) ? _o1975 : (({ PVal _l1979 = pv_op; PVal _r1979 = pn_str("/"); pn_bool(pn_eq(_l1979, _r1979)); })); }); pn_truthy(_o1974) ? _o1974 : (({ PVal _l1980 = pv_op; PVal _r1980 = pn_str("div"); pn_bool(pn_eq(_l1980, _r1980)); })); }); pn_truthy(_o1973) ? _o1973 : (({ PVal _l1981 = pv_op; PVal _r1981 = pn_str("%"); pn_bool(pn_eq(_l1981, _r1981)); })); }))) {
      if (pn_truthy(pn_bool(!pn_truthy(({ PVal _a1982 = pf_m7_fast_num(pv_lt); pn_truthy(_a1982) ? (pf_m7_fast_num(pv_rt)) : _a1982; }))))) {
        return pn_str("bad");
      }
      if (pn_truthy(({ PVal _l1983 = pv_op; PVal _r1983 = pn_str("%"); pn_bool(pn_eq(_l1983, _r1983)); }))) {
        if (pn_truthy(({ PVal _a1984 = ({ PVal _l1985 = pv_lt; PVal _r1985 = pn_str("int"); pn_bool(pn_eq(_l1985, _r1985)); }); pn_truthy(_a1984) ? (({ PVal _l1986 = pv_rt; PVal _r1986 = pn_str("int"); pn_bool(pn_eq(_l1986, _r1986)); })) : _a1984; }))) {
          return pn_str("int");
        }
        return pn_str("bad");
      }
      if (pn_truthy(({ PVal _l1987 = pv_op; PVal _r1987 = pn_str("div"); pn_bool(pn_eq(_l1987, _r1987)); }))) {
        if (pn_truthy(({ PVal _a1988 = ({ PVal _l1989 = pv_lt; PVal _r1989 = pn_str("int"); pn_bool(pn_eq(_l1989, _r1989)); }); pn_truthy(_a1988) ? (({ PVal _l1990 = pv_rt; PVal _r1990 = pn_str("int"); pn_bool(pn_eq(_l1990, _r1990)); })) : _a1988; }))) {
          return pn_str("int");
        }
        return pn_str("bad");
      }
      if (pn_truthy(({ PVal _a1991 = ({ PVal _l1992 = pv_lt; PVal _r1992 = pn_str("int"); pn_bool(pn_eq(_l1992, _r1992)); }); pn_truthy(_a1991) ? (({ PVal _l1993 = pv_rt; PVal _r1993 = pn_str("int"); pn_bool(pn_eq(_l1993, _r1993)); })) : _a1991; }))) {
        return pn_str("int");
      }
      return pn_str("float");
    }
    if (pn_truthy(({ PVal _o1994 = ({ PVal _l1995 = pv_op; PVal _r1995 = pn_str("=="); pn_bool(pn_eq(_l1995, _r1995)); }); pn_truthy(_o1994) ? _o1994 : (({ PVal _l1996 = pv_op; PVal _r1996 = pn_str("!="); pn_bool(pn_eq(_l1996, _r1996)); })); }))) {
      if (pn_truthy(({ PVal _a1997 = ({ PVal _l1998 = pv_lt; PVal _r1998 = pn_str("string"); pn_bool(pn_eq(_l1998, _r1998)); }); pn_truthy(_a1997) ? (({ PVal _l1999 = pv_rt; PVal _r1999 = pn_str("string"); pn_bool(pn_eq(_l1999, _r1999)); })) : _a1997; }))) {
        return pn_str("bool");
      }
      if (pn_truthy(({ PVal _a2000 = pf_m7_fast_num(pv_lt); pn_truthy(_a2000) ? (pf_m7_fast_num(pv_rt)) : _a2000; }))) {
        return pn_str("bool");
      }
      if (pn_truthy(({ PVal _a2001 = ({ PVal _l2002 = pv_lt; PVal _r2002 = pn_str("bool"); pn_bool(pn_eq(_l2002, _r2002)); }); pn_truthy(_a2001) ? (({ PVal _l2003 = pv_rt; PVal _r2003 = pn_str("bool"); pn_bool(pn_eq(_l2003, _r2003)); })) : _a2001; }))) {
        return pn_str("bool");
      }
      return pn_str("bad");
    }
    if (pn_truthy(({ PVal _o2004 = ({ PVal _o2005 = ({ PVal _o2006 = ({ PVal _l2007 = pv_op; PVal _r2007 = pn_str("<"); pn_bool(pn_eq(_l2007, _r2007)); }); pn_truthy(_o2006) ? _o2006 : (({ PVal _l2008 = pv_op; PVal _r2008 = pn_str("<="); pn_bool(pn_eq(_l2008, _r2008)); })); }); pn_truthy(_o2005) ? _o2005 : (({ PVal _l2009 = pv_op; PVal _r2009 = pn_str(">"); pn_bool(pn_eq(_l2009, _r2009)); })); }); pn_truthy(_o2004) ? _o2004 : (({ PVal _l2010 = pv_op; PVal _r2010 = pn_str(">="); pn_bool(pn_eq(_l2010, _r2010)); })); }))) {
      if (pn_truthy(({ PVal _a2011 = pf_m7_fast_num(pv_lt); pn_truthy(_a2011) ? (pf_m7_fast_num(pv_rt)) : _a2011; }))) {
        return pn_str("bool");
      }
      return pn_str("bad");
    }
    if (pn_truthy(({ PVal _o2012 = ({ PVal _l2013 = pv_op; PVal _r2013 = pn_str("and"); pn_bool(pn_eq(_l2013, _r2013)); }); pn_truthy(_o2012) ? _o2012 : (({ PVal _l2014 = pv_op; PVal _r2014 = pn_str("or"); pn_bool(pn_eq(_l2014, _r2014)); })); }))) {
      if (pn_truthy(({ PVal _a2015 = ({ PVal _o2016 = ({ PVal _l2017 = pv_lt; PVal _r2017 = pn_str("bool"); pn_bool(pn_eq(_l2017, _r2017)); }); pn_truthy(_o2016) ? _o2016 : (({ PVal _l2018 = pv_lt; PVal _r2018 = pn_str("int"); pn_bool(pn_eq(_l2018, _r2018)); })); }); pn_truthy(_a2015) ? (({ PVal _o2019 = ({ PVal _l2020 = pv_rt; PVal _r2020 = pn_str("bool"); pn_bool(pn_eq(_l2020, _r2020)); }); pn_truthy(_o2019) ? _o2019 : (({ PVal _l2021 = pv_rt; PVal _r2021 = pn_str("int"); pn_bool(pn_eq(_l2021, _r2021)); })); })) : _a2015; }))) {
        return pn_str("bool");
      }
      return pn_str("bad");
    }
    return pn_str("bad");
  }
  if (pn_truthy(({ PVal _l2022 = pv_k; PVal _r2022 = pn_str("Call"); pn_bool(pn_eq(_l2022, _r2022)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    if (pn_truthy(({ PVal _l2023 = pn_get(pv_callee, pn_str("k")); PVal _r2023 = pn_str("Ident"); pn_bool(!pn_eq(_l2023, _r2023)); }))) {
      return pn_str("bad");
    }
    PVal pv_name = pn_get(pv_callee, pn_str("name"));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    PVal pv_ats = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2024 = pv_i; PVal _r2024 = pn_len(pv_args); pn_bool(pn_cmp(_l2024, _r2024) < 0); }))) {
      PVal pv_at = pf_m7_fast_expr(pv_st, pn_get(pv_args, pv_i));
      if (pn_truthy(({ PVal _o2025 = ({ PVal _l2026 = pv_at; PVal _r2026 = pn_str("bad"); pn_bool(pn_eq(_l2026, _r2026)); }); pn_truthy(_o2025) ? _o2025 : (({ PVal _l2027 = pv_at; PVal _r2027 = pn_str("void"); pn_bool(pn_eq(_l2027, _r2027)); })); }))) {
        return pn_str("bad");
      }
      (void)(pn_list_push(pv_ats, pv_at));
      pv_i = ({ PVal _l2028 = pv_i; PVal _r2028 = pn_int(1LL); pn_add(_l2028, _r2028); });
    }
    if (pn_truthy(({ PVal _l2029 = pv_name; PVal _r2029 = pn_str("print"); pn_bool(pn_eq(_l2029, _r2029)); }))) {
      return pn_str("void");
    }
    if (pn_truthy(({ PVal _l2030 = pv_name; PVal _r2030 = pn_str("len"); pn_bool(pn_eq(_l2030, _r2030)); }))) {
      if (pn_truthy(({ PVal _a2031 = ({ PVal _l2032 = pn_len(pv_ats); PVal _r2032 = pn_int(1LL); pn_bool(pn_eq(_l2032, _r2032)); }); pn_truthy(_a2031) ? (({ PVal _l2033 = pn_get(pv_ats, pn_int(0LL)); PVal _r2033 = pn_str("string"); pn_bool(pn_eq(_l2033, _r2033)); })) : _a2031; }))) {
        return pn_str("int");
      }
      return pn_str("bad");
    }
    if (pn_truthy(({ PVal _l2034 = pv_name; PVal _r2034 = pn_str("abs"); pn_bool(pn_eq(_l2034, _r2034)); }))) {
      if (pn_truthy(({ PVal _a2035 = ({ PVal _l2036 = pn_len(pv_ats); PVal _r2036 = pn_int(1LL); pn_bool(pn_eq(_l2036, _r2036)); }); pn_truthy(_a2035) ? (({ PVal _o2037 = ({ PVal _l2038 = pn_get(pv_ats, pn_int(0LL)); PVal _r2038 = pn_str("int"); pn_bool(pn_eq(_l2038, _r2038)); }); pn_truthy(_o2037) ? _o2037 : (({ PVal _l2039 = pn_get(pv_ats, pn_int(0LL)); PVal _r2039 = pn_str("float"); pn_bool(pn_eq(_l2039, _r2039)); })); })) : _a2035; }))) {
        return pn_get(pv_ats, pn_int(0LL));
      }
      return pn_str("bad");
    }
    if (pn_truthy(({ PVal _o2040 = ({ PVal _o2041 = ({ PVal _o2042 = ({ PVal _o2043 = ({ PVal _o2044 = ({ PVal _o2045 = ({ PVal _o2046 = ({ PVal _o2047 = ({ PVal _l2048 = pv_name; PVal _r2048 = pn_str("sqrt"); pn_bool(pn_eq(_l2048, _r2048)); }); pn_truthy(_o2047) ? _o2047 : (({ PVal _l2049 = pv_name; PVal _r2049 = pn_str("sin"); pn_bool(pn_eq(_l2049, _r2049)); })); }); pn_truthy(_o2046) ? _o2046 : (({ PVal _l2050 = pv_name; PVal _r2050 = pn_str("cos"); pn_bool(pn_eq(_l2050, _r2050)); })); }); pn_truthy(_o2045) ? _o2045 : (({ PVal _l2051 = pv_name; PVal _r2051 = pn_str("tan"); pn_bool(pn_eq(_l2051, _r2051)); })); }); pn_truthy(_o2044) ? _o2044 : (({ PVal _l2052 = pv_name; PVal _r2052 = pn_str("asin"); pn_bool(pn_eq(_l2052, _r2052)); })); }); pn_truthy(_o2043) ? _o2043 : (({ PVal _l2053 = pv_name; PVal _r2053 = pn_str("acos"); pn_bool(pn_eq(_l2053, _r2053)); })); }); pn_truthy(_o2042) ? _o2042 : (({ PVal _l2054 = pv_name; PVal _r2054 = pn_str("atan"); pn_bool(pn_eq(_l2054, _r2054)); })); }); pn_truthy(_o2041) ? _o2041 : (({ PVal _l2055 = pv_name; PVal _r2055 = pn_str("exp"); pn_bool(pn_eq(_l2055, _r2055)); })); }); pn_truthy(_o2040) ? _o2040 : (({ PVal _l2056 = pv_name; PVal _r2056 = pn_str("log"); pn_bool(pn_eq(_l2056, _r2056)); })); }))) {
      if (pn_truthy(({ PVal _a2057 = ({ PVal _l2058 = pn_len(pv_ats); PVal _r2058 = pn_int(1LL); pn_bool(pn_eq(_l2058, _r2058)); }); pn_truthy(_a2057) ? (pf_m7_fast_num(pn_get(pv_ats, pn_int(0LL)))) : _a2057; }))) {
        return pn_str("float");
      }
      return pn_str("bad");
    }
    if (pn_truthy(({ PVal _o2059 = ({ PVal _o2060 = ({ PVal _l2061 = pv_name; PVal _r2061 = pn_str("floor"); pn_bool(pn_eq(_l2061, _r2061)); }); pn_truthy(_o2060) ? _o2060 : (({ PVal _l2062 = pv_name; PVal _r2062 = pn_str("ceil"); pn_bool(pn_eq(_l2062, _r2062)); })); }); pn_truthy(_o2059) ? _o2059 : (({ PVal _l2063 = pv_name; PVal _r2063 = pn_str("round"); pn_bool(pn_eq(_l2063, _r2063)); })); }))) {
      if (pn_truthy(({ PVal _a2064 = ({ PVal _l2065 = pn_len(pv_ats); PVal _r2065 = pn_int(1LL); pn_bool(pn_eq(_l2065, _r2065)); }); pn_truthy(_a2064) ? (pf_m7_fast_num(pn_get(pv_ats, pn_int(0LL)))) : _a2064; }))) {
        return pn_str("int");
      }
      return pn_str("bad");
    }
    if (pn_truthy(({ PVal _o2066 = ({ PVal _l2067 = pv_name; PVal _r2067 = pn_str("atan2"); pn_bool(pn_eq(_l2067, _r2067)); }); pn_truthy(_o2066) ? _o2066 : (({ PVal _l2068 = pv_name; PVal _r2068 = pn_str("pow"); pn_bool(pn_eq(_l2068, _r2068)); })); }))) {
      if (pn_truthy(({ PVal _a2069 = ({ PVal _a2070 = ({ PVal _l2071 = pn_len(pv_ats); PVal _r2071 = pn_int(2LL); pn_bool(pn_eq(_l2071, _r2071)); }); pn_truthy(_a2070) ? (pf_m7_fast_num(pn_get(pv_ats, pn_int(0LL)))) : _a2070; }); pn_truthy(_a2069) ? (pf_m7_fast_num(pn_get(pv_ats, pn_int(1LL)))) : _a2069; }))) {
        return pn_str("float");
      }
      return pn_str("bad");
    }
    if (pn_truthy(({ PVal _l2072 = pv_name; PVal _r2072 = pn_str("int"); pn_bool(pn_eq(_l2072, _r2072)); }))) {
      if (pn_truthy(({ PVal _a2073 = ({ PVal _l2074 = pn_len(pv_ats); PVal _r2074 = pn_int(1LL); pn_bool(pn_eq(_l2074, _r2074)); }); pn_truthy(_a2073) ? (({ PVal _o2075 = ({ PVal _o2076 = ({ PVal _l2077 = pn_get(pv_ats, pn_int(0LL)); PVal _r2077 = pn_str("int"); pn_bool(pn_eq(_l2077, _r2077)); }); pn_truthy(_o2076) ? _o2076 : (({ PVal _l2078 = pn_get(pv_ats, pn_int(0LL)); PVal _r2078 = pn_str("float"); pn_bool(pn_eq(_l2078, _r2078)); })); }); pn_truthy(_o2075) ? _o2075 : (({ PVal _l2079 = pn_get(pv_ats, pn_int(0LL)); PVal _r2079 = pn_str("bool"); pn_bool(pn_eq(_l2079, _r2079)); })); })) : _a2073; }))) {
        return pn_str("int");
      }
      return pn_str("bad");
    }
    if (pn_truthy(({ PVal _l2080 = pv_name; PVal _r2080 = pn_str("float"); pn_bool(pn_eq(_l2080, _r2080)); }))) {
      if (pn_truthy(({ PVal _a2081 = ({ PVal _l2082 = pn_len(pv_ats); PVal _r2082 = pn_int(1LL); pn_bool(pn_eq(_l2082, _r2082)); }); pn_truthy(_a2081) ? (({ PVal _o2083 = ({ PVal _o2084 = ({ PVal _l2085 = pn_get(pv_ats, pn_int(0LL)); PVal _r2085 = pn_str("int"); pn_bool(pn_eq(_l2085, _r2085)); }); pn_truthy(_o2084) ? _o2084 : (({ PVal _l2086 = pn_get(pv_ats, pn_int(0LL)); PVal _r2086 = pn_str("float"); pn_bool(pn_eq(_l2086, _r2086)); })); }); pn_truthy(_o2083) ? _o2083 : (({ PVal _l2087 = pn_get(pv_ats, pn_int(0LL)); PVal _r2087 = pn_str("bool"); pn_bool(pn_eq(_l2087, _r2087)); })); })) : _a2081; }))) {
        return pn_str("float");
      }
      return pn_str("bad");
    }
    if (pn_truthy(pn_bool(!pn_truthy(pn_dict_has(pn_get(pv_st, pn_str("fns")), pv_name))))) {
      return pn_str("bad");
    }
    PVal pv_fdef = pn_get(pn_get(pv_st, pn_str("fns")), pv_name);
    PVal pv_params = pn_get(pv_fdef, pn_str("params"));
    if (pn_truthy(({ PVal _l2088 = pn_len(pv_params); PVal _r2088 = pn_len(pv_ats); pn_bool(!pn_eq(_l2088, _r2088)); }))) {
      return pn_str("bad");
    }
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l2089 = pv_j; PVal _r2089 = pn_len(pv_params); pn_bool(pn_cmp(_l2089, _r2089) < 0); }))) {
      if (pn_truthy(({ PVal _l2090 = pn_get(pn_get(pv_params, pv_j), pn_str("ty")); PVal _r2090 = pn_get(pv_ats, pv_j); pn_bool(!pn_eq(_l2090, _r2090)); }))) {
        return pn_str("bad");
      }
      pv_j = ({ PVal _l2091 = pv_j; PVal _r2091 = pn_int(1LL); pn_add(_l2091, _r2091); });
    }
    return pn_get(pv_fdef, pn_str("ret"));
  }
  return pn_str("bad");
  return pn_null();
}

static PVal pf_m7_fast_block(PVal pv_st, PVal pv_stmts) {
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2092 = pv_i; PVal _r2092 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2092, _r2092) < 0); }))) {
    if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_stmt(pv_st, pn_get(pv_stmts, pv_i)))))) {
      return pn_bool(0);
    }
    pv_i = ({ PVal _l2093 = pv_i; PVal _r2093 = pn_int(1LL); pn_add(_l2093, _r2093); });
  }
  return pn_bool(1);
  return pn_null();
}

static PVal pf_m7_fast_stmt(PVal pv_st, PVal pv_s) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l2094 = pv_k; PVal _r2094 = pn_str("Let"); pn_bool(pn_eq(_l2094, _r2094)); }))) {
    PVal pv_ty = pn_get(pv_s, pn_str("ty"));
    PVal pv_vt = pf_m7_fast_expr(pv_st, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _o2095 = ({ PVal _l2096 = pv_vt; PVal _r2096 = pn_str("bad"); pn_bool(pn_eq(_l2096, _r2096)); }); pn_truthy(_o2095) ? _o2095 : (({ PVal _l2097 = pv_vt; PVal _r2097 = pn_str("void"); pn_bool(pn_eq(_l2097, _r2097)); })); }))) {
      return pn_bool(0);
    }
    if (pn_truthy(({ PVal _l2098 = pv_ty; PVal _r2098 = pn_str(""); pn_bool(pn_eq(_l2098, _r2098)); }))) {
      pn_set(pn_get(pv_st, pn_str("vars")), pn_get(pv_s, pn_str("name")), pv_vt);
      return pn_bool(1);
    }
    if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_scalar(pv_ty))))) {
      return pn_bool(0);
    }
    if (pn_truthy(({ PVal _l2099 = pv_ty; PVal _r2099 = pv_vt; pn_bool(!pn_eq(_l2099, _r2099)); }))) {
      return pn_bool(0);
    }
    pn_set(pn_get(pv_st, pn_str("vars")), pn_get(pv_s, pn_str("name")), pv_ty);
    return pn_bool(1);
  }
  if (pn_truthy(({ PVal _l2100 = pv_k; PVal _r2100 = pn_str("Assign"); pn_bool(pn_eq(_l2100, _r2100)); }))) {
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    if (pn_truthy(({ PVal _l2101 = pn_get(pv_tgt, pn_str("k")); PVal _r2101 = pn_str("Ident"); pn_bool(!pn_eq(_l2101, _r2101)); }))) {
      return pn_bool(0);
    }
    if (pn_truthy(pn_bool(!pn_truthy(pn_dict_has(pn_get(pv_st, pn_str("vars")), pn_get(pv_tgt, pn_str("name"))))))) {
      return pn_bool(0);
    }
    PVal pv_tt = pn_get(pn_get(pv_st, pn_str("vars")), pn_get(pv_tgt, pn_str("name")));
    PVal pv_vt = pf_m7_fast_expr(pv_st, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _o2102 = ({ PVal _l2103 = pv_vt; PVal _r2103 = pn_str("bad"); pn_bool(pn_eq(_l2103, _r2103)); }); pn_truthy(_o2102) ? _o2102 : (({ PVal _l2104 = pv_vt; PVal _r2104 = pn_str("void"); pn_bool(pn_eq(_l2104, _r2104)); })); }))) {
      return pn_bool(0);
    }
    PVal pv_op = pn_get(pv_s, pn_str("op"));
    if (pn_truthy(({ PVal _l2105 = pv_op; PVal _r2105 = pn_str("="); pn_bool(pn_eq(_l2105, _r2105)); }))) {
      return ({ PVal _l2106 = pv_tt; PVal _r2106 = pv_vt; pn_bool(pn_eq(_l2106, _r2106)); });
    }
    if (pn_truthy(({ PVal _o2107 = pn_bool(!pn_truthy(pf_m7_fast_num(pv_tt))); pn_truthy(_o2107) ? _o2107 : (pn_bool(!pn_truthy(pf_m7_fast_num(pv_vt)))); }))) {
      return pn_bool(0);
    }
    return ({ PVal _o2108 = ({ PVal _o2109 = ({ PVal _o2110 = ({ PVal _l2111 = pv_op; PVal _r2111 = pn_str("+="); pn_bool(pn_eq(_l2111, _r2111)); }); pn_truthy(_o2110) ? _o2110 : (({ PVal _l2112 = pv_op; PVal _r2112 = pn_str("-="); pn_bool(pn_eq(_l2112, _r2112)); })); }); pn_truthy(_o2109) ? _o2109 : (({ PVal _l2113 = pv_op; PVal _r2113 = pn_str("*="); pn_bool(pn_eq(_l2113, _r2113)); })); }); pn_truthy(_o2108) ? _o2108 : (({ PVal _l2114 = pv_op; PVal _r2114 = pn_str("/="); pn_bool(pn_eq(_l2114, _r2114)); })); });
  }
  if (pn_truthy(({ PVal _l2115 = pv_k; PVal _r2115 = pn_str("Return"); pn_bool(pn_eq(_l2115, _r2115)); }))) {
    if (pn_truthy(({ PVal _l2116 = pn_get(pv_st, pn_str("ret")); PVal _r2116 = pn_str(""); pn_bool(pn_eq(_l2116, _r2116)); }))) {
      return pn_bool(0);
    }
    if (pn_truthy(({ PVal _l2117 = pn_get(pv_s, pn_str("val")); PVal _r2117 = pn_null(); pn_bool(pn_eq(_l2117, _r2117)); }))) {
      return pn_bool(0);
    }
    PVal pv_vt = pf_m7_fast_expr(pv_st, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _o2118 = ({ PVal _l2119 = pv_vt; PVal _r2119 = pn_str("bad"); pn_bool(pn_eq(_l2119, _r2119)); }); pn_truthy(_o2118) ? _o2118 : (({ PVal _l2120 = pv_vt; PVal _r2120 = pn_str("void"); pn_bool(pn_eq(_l2120, _r2120)); })); }))) {
      return pn_bool(0);
    }
    return ({ PVal _l2121 = pv_vt; PVal _r2121 = pn_get(pv_st, pn_str("ret")); pn_bool(pn_eq(_l2121, _r2121)); });
  }
  if (pn_truthy(({ PVal _o2122 = ({ PVal _l2123 = pv_k; PVal _r2123 = pn_str("Break"); pn_bool(pn_eq(_l2123, _r2123)); }); pn_truthy(_o2122) ? _o2122 : (({ PVal _l2124 = pv_k; PVal _r2124 = pn_str("Continue"); pn_bool(pn_eq(_l2124, _r2124)); })); }))) {
    return pn_bool(1);
  }
  if (pn_truthy(({ PVal _l2125 = pv_k; PVal _r2125 = pn_str("Assert"); pn_bool(pn_eq(_l2125, _r2125)); }))) {
    PVal pv_vt = pf_m7_fast_expr(pv_st, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _o2126 = ({ PVal _o2127 = ({ PVal _l2128 = pv_vt; PVal _r2128 = pn_str("bad"); pn_bool(pn_eq(_l2128, _r2128)); }); pn_truthy(_o2127) ? _o2127 : (({ PVal _l2129 = pv_vt; PVal _r2129 = pn_str("void"); pn_bool(pn_eq(_l2129, _r2129)); })); }); pn_truthy(_o2126) ? _o2126 : (({ PVal _l2130 = pv_vt; PVal _r2130 = pn_str("string"); pn_bool(pn_eq(_l2130, _r2130)); })); }))) {
      return pn_bool(0);
    }
    return pn_bool(1);
  }
  if (pn_truthy(({ PVal _l2131 = pv_k; PVal _r2131 = pn_str("If"); pn_bool(pn_eq(_l2131, _r2131)); }))) {
    PVal pv_ct = pf_m7_fast_expr(pv_st, pn_get(pv_s, pn_str("cond")));
    if (pn_truthy(({ PVal _o2132 = ({ PVal _o2133 = ({ PVal _l2134 = pv_ct; PVal _r2134 = pn_str("bad"); pn_bool(pn_eq(_l2134, _r2134)); }); pn_truthy(_o2133) ? _o2133 : (({ PVal _l2135 = pv_ct; PVal _r2135 = pn_str("void"); pn_bool(pn_eq(_l2135, _r2135)); })); }); pn_truthy(_o2132) ? _o2132 : (({ PVal _l2136 = pv_ct; PVal _r2136 = pn_str("string"); pn_bool(pn_eq(_l2136, _r2136)); })); }))) {
      return pn_bool(0);
    }
    PVal pv_saved = pf_m7_fast_copy(pn_get(pv_st, pn_str("vars")));
    if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_block(pv_st, pn_get(pv_s, pn_str("then"))))))) {
      return pn_bool(0);
    }
    pn_set(pv_st, pn_str("vars"), pv_saved);
    if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_block(pv_st, pn_get(pv_s, pn_str("else"))))))) {
      return pn_bool(0);
    }
    pn_set(pv_st, pn_str("vars"), pv_saved);
    return pn_bool(1);
  }
  if (pn_truthy(({ PVal _l2137 = pv_k; PVal _r2137 = pn_str("While"); pn_bool(pn_eq(_l2137, _r2137)); }))) {
    PVal pv_ct = pf_m7_fast_expr(pv_st, pn_get(pv_s, pn_str("cond")));
    if (pn_truthy(({ PVal _o2138 = ({ PVal _o2139 = ({ PVal _l2140 = pv_ct; PVal _r2140 = pn_str("bad"); pn_bool(pn_eq(_l2140, _r2140)); }); pn_truthy(_o2139) ? _o2139 : (({ PVal _l2141 = pv_ct; PVal _r2141 = pn_str("void"); pn_bool(pn_eq(_l2141, _r2141)); })); }); pn_truthy(_o2138) ? _o2138 : (({ PVal _l2142 = pv_ct; PVal _r2142 = pn_str("string"); pn_bool(pn_eq(_l2142, _r2142)); })); }))) {
      return pn_bool(0);
    }
    PVal pv_saved = pf_m7_fast_copy(pn_get(pv_st, pn_str("vars")));
    if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_block(pv_st, pn_get(pv_s, pn_str("body"))))))) {
      return pn_bool(0);
    }
    pn_set(pv_st, pn_str("vars"), pv_saved);
    return pn_bool(1);
  }
  if (pn_truthy(({ PVal _l2143 = pv_k; PVal _r2143 = pn_str("For"); pn_bool(pn_eq(_l2143, _r2143)); }))) {
    PVal pv_it = pn_get(pv_s, pn_str("iter"));
    if (pn_truthy(({ PVal _l2144 = pn_get(pv_it, pn_str("k")); PVal _r2144 = pn_str("Call"); pn_bool(!pn_eq(_l2144, _r2144)); }))) {
      return pn_bool(0);
    }
    if (pn_truthy(({ PVal _o2145 = ({ PVal _l2146 = pn_get(pn_get(pv_it, pn_str("callee")), pn_str("k")); PVal _r2146 = pn_str("Ident"); pn_bool(!pn_eq(_l2146, _r2146)); }); pn_truthy(_o2145) ? _o2145 : (({ PVal _l2147 = pn_get(pn_get(pv_it, pn_str("callee")), pn_str("name")); PVal _r2147 = pn_str("range"); pn_bool(!pn_eq(_l2147, _r2147)); })); }))) {
      return pn_bool(0);
    }
    PVal pv_ia = pn_get(pv_it, pn_str("args"));
    if (pn_truthy(({ PVal _a2148 = ({ PVal _l2149 = pn_len(pv_ia); PVal _r2149 = pn_int(1LL); pn_bool(!pn_eq(_l2149, _r2149)); }); pn_truthy(_a2148) ? (({ PVal _l2150 = pn_len(pv_ia); PVal _r2150 = pn_int(2LL); pn_bool(!pn_eq(_l2150, _r2150)); })) : _a2148; }))) {
      return pn_bool(0);
    }
    PVal pv_saved = pf_m7_fast_copy(pn_get(pv_st, pn_str("vars")));
    PVal pv_q = pn_int(0LL);
    while (pn_truthy(({ PVal _l2151 = pv_q; PVal _r2151 = pn_len(pv_ia); pn_bool(pn_cmp(_l2151, _r2151) < 0); }))) {
      if (pn_truthy(({ PVal _l2152 = pf_m7_fast_expr(pv_st, pn_get(pv_ia, pv_q)); PVal _r2152 = pn_str("int"); pn_bool(!pn_eq(_l2152, _r2152)); }))) {
        return pn_bool(0);
      }
      pv_q = ({ PVal _l2153 = pv_q; PVal _r2153 = pn_int(1LL); pn_add(_l2153, _r2153); });
    }
    pn_set(pn_get(pv_st, pn_str("vars")), pn_get(pv_s, pn_str("var")), pn_str("int"));
    if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_block(pv_st, pn_get(pv_s, pn_str("body"))))))) {
      return pn_bool(0);
    }
    pn_set(pv_st, pn_str("vars"), pv_saved);
    return pn_bool(1);
  }
  if (pn_truthy(({ PVal _l2154 = pv_k; PVal _r2154 = pn_str("ExprStmt"); pn_bool(pn_eq(_l2154, _r2154)); }))) {
    PVal pv_vt = pf_m7_fast_expr(pv_st, pn_get(pv_s, pn_str("expr")));
    return ({ PVal _l2155 = pv_vt; PVal _r2155 = pn_str("bad"); pn_bool(!pn_eq(_l2155, _r2155)); });
  }
  return pn_bool(0);
  return pn_null();
}

static PVal pf_m7_can_emit_fast(PVal pv_prog) {
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_fns = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2156 = pv_i; PVal _r2156 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2156, _r2156) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l2157 = pn_get(pv_s, pn_str("k")); PVal _r2157 = pn_str("Fn"); pn_bool(pn_eq(_l2157, _r2157)); }))) {
      if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_scalar(pn_get(pv_s, pn_str("ret"))))))) {
        return pn_bool(0);
      }
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l2158 = pv_j; PVal _r2158 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l2158, _r2158) < 0); }))) {
        if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_scalar(pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_j), pn_str("ty"))))))) {
          return pn_bool(0);
        }
        pv_j = ({ PVal _l2159 = pv_j; PVal _r2159 = pn_int(1LL); pn_add(_l2159, _r2159); });
      }
      pn_set(pv_fns, pn_get(pv_s, pn_str("name")), pv_s);
    } else {
      if (pn_truthy(({ PVal _o2160 = ({ PVal _l2161 = pn_get(pv_s, pn_str("k")); PVal _r2161 = pn_str("Struct"); pn_bool(pn_eq(_l2161, _r2161)); }); pn_truthy(_o2160) ? _o2160 : (({ PVal _l2162 = pn_get(pv_s, pn_str("k")); PVal _r2162 = pn_str("Import"); pn_bool(pn_eq(_l2162, _r2162)); })); }))) {
        return pn_bool(0);
      }
    }
    pv_i = ({ PVal _l2163 = pv_i; PVal _r2163 = pn_int(1LL); pn_add(_l2163, _r2163); });
  }
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2164 = pv_i; PVal _r2164 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2164, _r2164) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l2165 = pn_get(pv_s, pn_str("k")); PVal _r2165 = pn_str("Fn"); pn_bool(pn_eq(_l2165, _r2165)); }))) {
      PVal pv_vars = pn_dict_new();
      PVal pv_p = pn_int(0LL);
      while (pn_truthy(({ PVal _l2166 = pv_p; PVal _r2166 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l2166, _r2166) < 0); }))) {
        pn_set(pv_vars, pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_p), pn_str("name")), pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_p), pn_str("ty")));
        pv_p = ({ PVal _l2167 = pv_p; PVal _r2167 = pn_int(1LL); pn_add(_l2167, _r2167); });
      }
      PVal pv_st = ({ PVal _d2168 = pn_dict_new(); pn_dict_set(_d2168, pn_str("vars"), pv_vars); pn_dict_set(_d2168, pn_str("fns"), pv_fns); pn_dict_set(_d2168, pn_str("ret"), pn_get(pv_s, pn_str("ret"))); _d2168; });
      if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_block(pv_st, pn_get(pv_s, pn_str("body"))))))) {
        return pn_bool(0);
      }
    }
    pv_i = ({ PVal _l2169 = pv_i; PVal _r2169 = pn_int(1LL); pn_add(_l2169, _r2169); });
  }
  PVal pv_top = ({ PVal _d2170 = pn_dict_new(); pn_dict_set(_d2170, pn_str("vars"), pn_dict_new()); pn_dict_set(_d2170, pn_str("fns"), pv_fns); pn_dict_set(_d2170, pn_str("ret"), pn_str("")); _d2170; });
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2171 = pv_i; PVal _r2171 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2171, _r2171) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l2172 = pn_get(pv_s, pn_str("k")); PVal _r2172 = pn_str("Fn"); pn_bool(!pn_eq(_l2172, _r2172)); }))) {
      if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_stmt(pv_top, pv_s))))) {
        return pn_bool(0);
      }
    }
    pv_i = ({ PVal _l2173 = pv_i; PVal _r2173 = pn_int(1LL); pn_add(_l2173, _r2173); });
  }
  return pn_bool(1);
  return pn_null();
}

static PVal pf_m9_runtime_c_header(void) {
  PVal pv_c = pn_list_new();
  (void)(pn_list_push(pv_c, pn_str("#define _POSIX_C_SOURCE 200809L\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <stdio.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <stdlib.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <stdint.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <string.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <ctype.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <math.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <time.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <errno.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <setjmp.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <dirent.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <sys/stat.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <sys/socket.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <netinet/in.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <arpa/inet.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <unistd.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <sys/time.h>\n")));
  (void)(pn_list_push(pv_c, pn_str("#include <poll.h>\n\n")));
  (void)(pn_list_push(pv_c, pn_str("static int pn_argc = 0;\nstatic char **pn_argv = NULL;\n\n")));
  (void)(pn_list_push(pv_c, pn_str("typedef enum { PN_NULL=0, PN_BOOL, PN_INT, PN_FLOAT, PN_STR, PN_LIST, PN_DICT } PTag;\n")));
  (void)(pn_list_push(pv_c, pn_str("typedef struct PVal PVal;\n")));
  (void)(pn_list_push(pv_c, pn_str("typedef struct PStr { char *data; size_t len; } PStr;\n")));
  (void)(pn_list_push(pv_c, pn_str("typedef struct PList { PVal *items; int64_t len; int64_t cap; } PList;\n")));
  (void)(pn_list_push(pv_c, pn_str("typedef struct PEntry { PVal *key; PVal *val; } PEntry;\n")));
  (void)(pn_list_push(pv_c, pn_str("typedef struct PDict { PVal *keys; PVal *vals; int64_t len; int64_t cap; int64_t *buckets; int64_t nbuckets; } PDict;\n")));
  (void)(pn_list_push(pv_c, pn_str("struct PVal { PTag tag; union { int64_t i; double f; PStr *s; PList *l; PDict *d; } u; };\n\n")));
  (void)(pn_list_push(pv_c, pn_str("static jmp_buf *pn_try_stack[128];\n")));
  (void)(pn_list_push(pv_c, pn_str("static int pn_try_top = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_thrown_val;\n")));
  (void)(pn_list_push(pv_c, pn_str("static const char *pn_thrown_msg = NULL;\n")));
  (void)(pn_list_push(pv_c, pn_str("static void pn_throw_val(PVal v) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  pn_thrown_val = v; pn_thrown_msg = NULL;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (pn_try_top > 0) longjmp(*pn_try_stack[--pn_try_top], 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("  fprintf(stderr, \"uncaught error\\n\"); exit(1);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static void pn_die(const char *msg) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (pn_try_top > 0) { pn_thrown_msg = msg; longjmp(*pn_try_stack[--pn_try_top], 1); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  fprintf(stderr, \"runtime error: %s\\n\", msg); exit(1);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static inline PVal pn_null(void) { PVal v; v.tag = PN_NULL; v.u.i = 0; return v; }\n")));
  (void)(pn_list_push(pv_c, pn_str("static inline PVal pn_bool(int b) { PVal v; v.tag = PN_BOOL; v.u.i = b ? 1 : 0; return v; }\n")));
  (void)(pn_list_push(pv_c, pn_str("static inline PVal pn_int(int64_t i) { PVal v; v.tag = PN_INT; v.u.i = i; return v; }\n")));
  (void)(pn_list_push(pv_c, pn_str("static inline PVal pn_float(double f) { PVal v; v.tag = PN_FLOAT; v.u.f = f; return v; }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PStr pn_empty_str = { \"\", 0 };\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_str_n(const char *data, size_t len) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (len == 0) { PVal v; v.tag = PN_STR; v.u.s = &pn_empty_str; return v; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  PStr *ps = (PStr*)malloc(sizeof(PStr) + len + 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("  ps->data = (char*)(ps + 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("  memcpy(ps->data, data, len);\n")));
  (void)(pn_list_push(pv_c, pn_str("  ps->data[len] = '\\0'; ps->len = len;\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal v; v.tag = PN_STR; v.u.s = ps; return v;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_str(const char *c) { return pn_str_n(c ? c : \"\", c ? strlen(c) : 0); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_list_new_cap(int64_t cap) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (cap < 8) cap = 8;\n")));
  (void)(pn_list_push(pv_c, pn_str("  PList *pl = (PList*)malloc(sizeof(PList));\n")));
  (void)(pn_list_push(pv_c, pn_str("  pl->len = 0; pl->cap = cap; pl->items = (PVal*)malloc(sizeof(PVal) * (size_t)cap);\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal v; v.tag = PN_LIST; v.u.l = pl; return v;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_list_new(void) { return pn_list_new_cap(8); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_list_push(PVal lv, PVal item) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (lv.tag != PN_LIST) pn_die(\"push expects array\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  PList *pl = lv.u.l;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (pl->len >= pl->cap) { pl->cap *= 2; pl->items = (PVal*)realloc(pl->items, sizeof(PVal) * (size_t)pl->cap); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  pl->items[pl->len++] = item; return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_list_pop(PVal lv) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (lv.tag != PN_LIST) pn_die(\"pop expects array\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  PList *pl = lv.u.l; if (pl->len <= 0) pn_die(\"pop from empty array\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pl->items[--pl->len];\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_dict_new(void) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  PDict *pd = (PDict*)malloc(sizeof(PDict));\n")));
  (void)(pn_list_push(pv_c, pn_str("  pd->len = 0; pd->cap = 8; pd->buckets = NULL; pd->nbuckets = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("  pd->keys = (PVal*)malloc(sizeof(PVal) * 8);\n")));
  (void)(pn_list_push(pv_c, pn_str("  pd->vals = (PVal*)malloc(sizeof(PVal) * 8);\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal v; v.tag = PN_DICT; v.u.d = pd; return v;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static inline int pn_truthy(PVal v) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  switch (v.tag) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_NULL: return 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_BOOL: case PN_INT: return v.u.i != 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_FLOAT: return v.u.f != 0.0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_STR: return v.u.s->len != 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_LIST: return v.u.l->len != 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_DICT: return 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("  } return 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static int pn_eq(PVal a, PVal b) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_NULL && b.tag == PN_NULL) return 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_BOOL && b.tag == PN_BOOL) return a.u.i == b.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) return a.u.i == b.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_FLOAT && b.tag == PN_FLOAT) return a.u.f == b.u.f;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_INT && b.tag == PN_FLOAT) return (double)a.u.i == b.u.f;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_FLOAT && b.tag == PN_INT) return a.u.f == (double)b.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_STR && b.tag == PN_STR) return a.u.s->len == b.u.s->len && (a.u.s->len == 0 || memcmp(a.u.s->data, b.u.s->data, a.u.s->len) == 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_LIST && b.tag == PN_LIST) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (a.u.l->len != b.u.l->len) return 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    for (int64_t i = 0; i < a.u.l->len; i++) if (!pn_eq(a.u.l->items[i], b.u.l->items[i])) return 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    return 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_DICT && b.tag == PN_DICT) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (a.u.d->len != b.u.d->len) return 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    for (int64_t i = 0; i < a.u.d->len; i++) {\n")));
  (void)(pn_list_push(pv_c, pn_str("      int found = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("      for (int64_t j = 0; j < b.u.d->len; j++) if (pn_eq(a.u.d->keys[i], b.u.d->keys[j])) { if (!pn_eq(a.u.d->vals[i], b.u.d->vals[j])) return 0; found = 1; break; }\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (!found) return 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    } return 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static uint64_t pn_mix64(uint64_t x) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;\n")));
  (void)(pn_list_push(pv_c, pn_str("  x ^= x >> 27; x *= 0x94d049bb133111ebULL;\n")));
  (void)(pn_list_push(pv_c, pn_str("  return x ^ (x >> 31);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static int pn_hash_key(PVal k, uint64_t *out) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (k.tag == PN_STR) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    uint64_t h = 1469598103934665603ULL;\n")));
  (void)(pn_list_push(pv_c, pn_str("    const unsigned char *p = (const unsigned char*)k.u.s->data;\n")));
  (void)(pn_list_push(pv_c, pn_str("    for (size_t i = 0; i < k.u.s->len; i++) { h ^= p[i]; h *= 1099511628211ULL; }\n")));
  (void)(pn_list_push(pv_c, pn_str("    *out = h; return 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (k.tag == PN_INT) { *out = pn_mix64((uint64_t)k.u.i ^ 0x11111111ULL); return 1; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (k.tag == PN_FLOAT) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    double f = k.u.f;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (f == 0.0) f = 0.0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (isfinite(f) && floor(f) == f && f >= -9223372036854774784.0 && f <= 9223372036854774784.0) {\n")));
  (void)(pn_list_push(pv_c, pn_str("      *out = pn_mix64((uint64_t)(int64_t)f ^ 0x11111111ULL); return 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("    uint64_t bits = 0; memcpy(&bits, &f, sizeof(bits));\n")));
  (void)(pn_list_push(pv_c, pn_str("    *out = pn_mix64(bits ^ 0x22222222ULL); return 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (k.tag == PN_BOOL) { *out = pn_mix64((uint64_t)k.u.i ^ 0x33333333ULL); return 1; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (k.tag == PN_NULL) { *out = 0x44444444ULL; return 1; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static void pn_dict_rehash(PDict *pd, int64_t nb) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  int64_t *b = (int64_t*)calloc((size_t)nb, sizeof(int64_t));\n")));
  (void)(pn_list_push(pv_c, pn_str("  uint64_t mask = (uint64_t)(nb - 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (int64_t i = 0; i < pd->len; i++) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    uint64_t h = 0; if (!pn_hash_key(pd->keys[i], &h)) continue;\n")));
  (void)(pn_list_push(pv_c, pn_str("    uint64_t slot = h & mask;\n")));
  (void)(pn_list_push(pv_c, pn_str("    while (b[slot] != 0) slot = (slot + 1) & mask;\n")));
  (void)(pn_list_push(pv_c, pn_str("    b[slot] = i + 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  free(pd->buckets); pd->buckets = b; pd->nbuckets = nb;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static int64_t pn_dict_find(PDict *pd, PVal k) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (pd->buckets) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    uint64_t h = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (pn_hash_key(k, &h)) {\n")));
  (void)(pn_list_push(pv_c, pn_str("      uint64_t mask = (uint64_t)(pd->nbuckets - 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("      uint64_t slot = h & mask;\n")));
  (void)(pn_list_push(pv_c, pn_str("      while (pd->buckets[slot] != 0) {\n")));
  (void)(pn_list_push(pv_c, pn_str("        int64_t idx = pd->buckets[slot] - 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("        if (pn_eq(pd->keys[idx], k)) return idx;\n")));
  (void)(pn_list_push(pv_c, pn_str("        slot = (slot + 1) & mask;\n")));
  (void)(pn_list_push(pv_c, pn_str("      }\n")));
  (void)(pn_list_push(pv_c, pn_str("      return -1;\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (int64_t i = 0; i < pd->len; i++) if (pn_eq(pd->keys[i], k)) return i;\n")));
  (void)(pn_list_push(pv_c, pn_str("  return -1;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_dict_set(PVal dv, PVal k, PVal v) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (dv.tag != PN_DICT) pn_die(\"dict set expects dict\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  PDict *pd = dv.u.d;\n")));
  (void)(pn_list_push(pv_c, pn_str("  int64_t idx = pn_dict_find(pd, k);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (idx >= 0) { pd->vals[idx] = v; return v; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (pd->len >= pd->cap) { pd->cap *= 2; pd->keys = (PVal*)realloc(pd->keys, sizeof(PVal) * (size_t)pd->cap); pd->vals = (PVal*)realloc(pd->vals, sizeof(PVal) * (size_t)pd->cap); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  int64_t ni = pd->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("  pd->keys[ni] = k; pd->vals[ni] = v; pd->len++;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (!pd->buckets && pd->len >= 12) { pn_dict_rehash(pd, 32); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  else if (pd->buckets) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (pd->len * 2 >= pd->nbuckets) pn_dict_rehash(pd, pd->nbuckets * 2);\n")));
  (void)(pn_list_push(pv_c, pn_str("    else {\n")));
  (void)(pn_list_push(pv_c, pn_str("      uint64_t h = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (pn_hash_key(k, &h)) {\n")));
  (void)(pn_list_push(pv_c, pn_str("        uint64_t mask = (uint64_t)(pd->nbuckets - 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("        uint64_t slot = h & mask;\n")));
  (void)(pn_list_push(pv_c, pn_str("        while (pd->buckets[slot] != 0) slot = (slot + 1) & mask;\n")));
  (void)(pn_list_push(pv_c, pn_str("        pd->buckets[slot] = ni + 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("      }\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return v;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_dict_get(PVal dv, PVal k) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (dv.tag != PN_DICT) pn_die(\"dict get expects dict\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  PDict *pd = dv.u.d;\n")));
  (void)(pn_list_push(pv_c, pn_str("  int64_t idx = pn_dict_find(pd, k);\n")));
  (void)(pn_list_push(pv_c, pn_str("  return idx >= 0 ? pd->vals[idx] : pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_dict_has(PVal dv, PVal k) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (dv.tag == PN_DICT) return pn_bool(pn_dict_find(dv.u.d, k) >= 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (dv.tag == PN_LIST) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    for (int64_t i = 0; i < dv.u.l->len; i++) if (pn_eq(dv.u.l->items[i], k)) return pn_bool(1);\n")));
  (void)(pn_list_push(pv_c, pn_str("    return pn_bool(0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (dv.tag == PN_STR && k.tag == PN_STR) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    size_t sn = dv.u.s->len, tn = k.u.s->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (tn == 0) return pn_bool(1);\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (tn > sn) return pn_bool(0);\n")));
  (void)(pn_list_push(pv_c, pn_str("    const char *sp = dv.u.s->data, *tp = k.u.s->data;\n")));
  (void)(pn_list_push(pv_c, pn_str("    for (size_t i = 0; i <= sn - tn; i++) {\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (sp[i] == tp[0] && (tn == 1 || memcmp(sp + i, tp, tn) == 0)) return pn_bool(1);\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("    return pn_bool(0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_bool(0);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_keys(PVal dv) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal out = pn_list_new();\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (dv.tag == PN_DICT) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    for (int64_t i = 0; i < dv.u.d->len; i++) pn_list_push(out, dv.u.d->keys[i]);\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_values(PVal dv) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal out = pn_list_new();\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (dv.tag == PN_DICT) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    for (int64_t i = 0; i < dv.u.d->len; i++) pn_list_push(out, dv.u.d->vals[i]);\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_reverse(PVal lv) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (lv.tag == PN_LIST) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t i = 0, j = lv.u.l->len - 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("    while (i < j) { PVal t = lv.u.l->items[i]; lv.u.l->items[i] = lv.u.l->items[j]; lv.u.l->items[j] = t; i++; j--; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return lv;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static inline int pn_cmp(PVal a, PVal b);\n")));
  (void)(pn_list_push(pv_c, pn_str("static int pn_qsort_cmp(const void *pa, const void *pb) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_cmp(*(const PVal*)pa, *(const PVal*)pb);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_sort(PVal lv) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (lv.tag == PN_LIST && lv.u.l->len > 1) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    qsort(lv.u.l->items, (size_t)lv.u.l->len, sizeof(PVal), pn_qsort_cmp);\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return lv;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_extend(PVal lv, PVal other) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (lv.tag == PN_LIST && other.tag == PN_LIST) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    for (int64_t i = 0; i < other.u.l->len; i++) pn_list_push(lv, other.u.l->items[i]);\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_remove(PVal obj, PVal arg) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (obj.tag == PN_LIST) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    PList *pl = obj.u.l;\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t idx = arg.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (idx < 0) idx += pl->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (idx < 0 || idx >= pl->len) return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("    PVal res = pl->items[idx];\n")));
  (void)(pn_list_push(pv_c, pn_str("    for (int64_t i = idx; i + 1 < pl->len; i++) pl->items[i] = pl->items[i + 1];\n")));
  (void)(pn_list_push(pv_c, pn_str("    pl->len--;\n")));
  (void)(pn_list_push(pv_c, pn_str("    return res;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (obj.tag == PN_DICT) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    PDict *pd = obj.u.d;\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t idx = pn_dict_find(pd, arg);\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (idx < 0) return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("    PVal res = pd->vals[idx];\n")));
  (void)(pn_list_push(pv_c, pn_str("    for (int64_t i = idx; i + 1 < pd->len; i++) { pd->keys[i] = pd->keys[i + 1]; pd->vals[i] = pd->vals[i + 1]; }\n")));
  (void)(pn_list_push(pv_c, pn_str("    pd->len--;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (pd->buckets) pn_dict_rehash(pd, pd->nbuckets);\n")));
  (void)(pn_list_push(pv_c, pn_str("    return res;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("typedef struct PBuf { char *data; size_t len; size_t cap; } PBuf;\n")));
  (void)(pn_list_push(pv_c, pn_str("static void pb_add(PBuf *b, const char *s, size_t n) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (b->len + n + 1 > b->cap) { size_t nc = b->cap ? b->cap * 2 : 64; while (nc < b->len + n + 1) nc *= 2; b->data = (char*)realloc(b->data, nc); b->cap = nc; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (n > 0) memcpy(b->data + b->len, s, n); b->len += n; b->data[b->len] = '\\0';\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static void pn_fmt(PBuf *b, PVal v) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  char tmp[128];\n")));
  (void)(pn_list_push(pv_c, pn_str("  switch (v.tag) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_NULL: pb_add(b, \"null\", 4); break;\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_BOOL: if (v.u.i) pb_add(b, \"true\", 4); else pb_add(b, \"false\", 5); break;\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_INT: snprintf(tmp, sizeof(tmp), \"%lld\", (long long)v.u.i); pb_add(b, tmp, strlen(tmp)); break;\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_FLOAT: {\n")));
  (void)(pn_list_push(pv_c, pn_str("      snprintf(tmp, sizeof(tmp), \"%.15g\", v.u.f);\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (!strchr(tmp, '.') && !strchr(tmp, 'e') && !strchr(tmp, 'E') && isfinite(v.u.f)) strcat(tmp, \".0\");\n")));
  (void)(pn_list_push(pv_c, pn_str("      pb_add(b, tmp, strlen(tmp)); break;\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_STR: pb_add(b, v.u.s->data, v.u.s->len); break;\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_LIST: {\n")));
  (void)(pn_list_push(pv_c, pn_str("      pb_add(b, \"[\", 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("      for (int64_t i = 0; i < v.u.l->len; i++) { if (i > 0) pb_add(b, \", \", 2); pn_fmt(b, v.u.l->items[i]); }\n")));
  (void)(pn_list_push(pv_c, pn_str("      pb_add(b, \"]\", 1); break;\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_DICT: {\n")));
  (void)(pn_list_push(pv_c, pn_str("      pb_add(b, \"{\", 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("      for (int64_t i = 0; i < v.u.d->len; i++) { if (i > 0) pb_add(b, \", \", 2); pn_fmt(b, v.u.d->keys[i]); pb_add(b, \": \", 2); pn_fmt(b, v.u.d->vals[i]); }\n")));
  (void)(pn_list_push(pv_c, pn_str("      pb_add(b, \"}\", 1); break;\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_to_str(PVal v) { if (v.tag == PN_STR) return v; PBuf b = {NULL,0,0}; pn_fmt(&b, v); PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r; }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_print(PVal *args, int n) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (int i = 0; i < n; i++) { if (i > 0) putchar(' '); PVal s = pn_to_str(args[i]); fwrite(s.u.s->data, 1, s.u.s->len, stdout); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  putchar('\\n'); fflush(stdout); return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static double pn_num(PVal v) { if (v.tag == PN_INT) return (double)v.u.i; if (v.tag == PN_FLOAT) return v.u.f; pn_die(\"expected number\"); return 0.0; }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_add(PVal a, PVal b) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i + b.u.i);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_STR || b.tag == PN_STR) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    PVal sa = pn_to_str(a), sb = pn_to_str(b);\n")));
  (void)(pn_list_push(pv_c, pn_str("    size_t nl = sa.u.s->len + sb.u.s->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (nl == 0) { PVal r; r.tag = PN_STR; r.u.s = &pn_empty_str; return r; }\n")));
  (void)(pn_list_push(pv_c, pn_str("    PStr *ps = (PStr*)malloc(sizeof(PStr) + nl + 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("    ps->data = (char*)(ps + 1); ps->len = nl;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (sa.u.s->len > 0) memcpy(ps->data, sa.u.s->data, sa.u.s->len);\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (sb.u.s->len > 0) memcpy(ps->data + sa.u.s->len, sb.u.s->data, sb.u.s->len);\n")));
  (void)(pn_list_push(pv_c, pn_str("    ps->data[nl] = '\\0';\n")));
  (void)(pn_list_push(pv_c, pn_str("    PVal r; r.tag = PN_STR; r.u.s = ps; return r;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_LIST && b.tag == PN_LIST) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t na = a.u.l->len, nb = b.u.l->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("    PVal r = pn_list_new_cap(na + nb);\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (na > 0) memcpy(r.u.l->items, a.u.l->items, sizeof(PVal) * (size_t)na);\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (nb > 0) memcpy(r.u.l->items + na, b.u.l->items, sizeof(PVal) * (size_t)nb);\n")));
  (void)(pn_list_push(pv_c, pn_str("    r.u.l->len = na + nb;\n")));
  (void)(pn_list_push(pv_c, pn_str("    return r;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_float(pn_num(a) + pn_num(b));\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static inline PVal pn_sub(PVal a, PVal b) { if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i - b.u.i); return pn_float(pn_num(a) - pn_num(b)); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static inline PVal pn_mul(PVal a, PVal b) { if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i * b.u.i); return pn_float(pn_num(a) * pn_num(b)); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_div(PVal a, PVal b) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (b.u.i == 0) pn_die(\"division by zero\");\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t q = a.u.i / b.u.i, r = a.u.i % b.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (r != 0 && ((r < 0) != (b.u.i < 0))) q--;\n")));
  (void)(pn_list_push(pv_c, pn_str("    return pn_int(q);\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  double y = pn_num(b); if (y == 0.0) pn_die(\"division by zero\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_float(pn_num(a) / y);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_fdiv(PVal a, PVal b) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (b.u.i == 0) pn_die(\"division by zero\");\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t q = a.u.i / b.u.i, r = a.u.i % b.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (r != 0 && ((r < 0) != (b.u.i < 0))) q--;\n")));
  (void)(pn_list_push(pv_c, pn_str("    return pn_int(q);\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  double y = pn_num(b); if (y == 0.0) pn_die(\"division by zero\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_float(floor(pn_num(a) / y));\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_mod(PVal a, PVal b) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (b.u.i == 0) pn_die(\"modulo by zero\");\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t r = a.u.i % b.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (r != 0 && ((r < 0) != (b.u.i < 0))) r += b.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("    return pn_int(r);\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  double x = pn_num(a), y = pn_num(b); double r = fmod(x, y);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (r != 0.0 && ((r < 0.0) != (y < 0.0))) r += y;\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_float(r);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static inline int pn_cmp(PVal a, PVal b) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) return a.u.i < b.u.i ? -1 : (a.u.i > b.u.i ? 1 : 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (a.tag == PN_STR && b.tag == PN_STR) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    size_t m = a.u.s->len < b.u.s->len ? a.u.s->len : b.u.s->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("    int c = m ? memcmp(a.u.s->data, b.u.s->data, m) : 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    return c != 0 ? c : (a.u.s->len < b.u.s->len ? -1 : (a.u.s->len > b.u.s->len ? 1 : 0));\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  double x = pn_num(a), y = pn_num(b); return x < y ? -1 : (x > y ? 1 : 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static inline PVal pn_neg(PVal a) { if (a.tag == PN_INT) return pn_int(-a.u.i); return pn_float(-pn_num(a)); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static size_t pn_utf8_len(const char *s, size_t n) { size_t c = 0; for (size_t i = 0; i < n; i++) if (((unsigned char)s[i] & 0xC0) != 0x80) c++; return c; }\n")));
  (void)(pn_list_push(pv_c, pn_str("static size_t pn_utf8_byte_off(const char *s, size_t n, int64_t idx) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (idx <= 0) return 0; int64_t c = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (size_t i = 0; i < n; i++) { if (((unsigned char)s[i] & 0xC0) != 0x80) { if (c == idx) return i; c++; } }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return n;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_len(PVal v) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_STR) return pn_int((int64_t)pn_utf8_len(v.u.s->data, v.u.s->len));\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_LIST) return pn_int(v.u.l->len);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_DICT) return pn_int(v.u.d->len);\n")));
  (void)(pn_list_push(pv_c, pn_str("  pn_die(\"len() unsupported type\"); return pn_int(0);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_get(PVal obj, PVal idx) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (obj.tag == PN_LIST) { int64_t i = idx.u.i; if (i < 0) i += obj.u.l->len; if (i < 0 || i >= obj.u.l->len) pn_die(\"list index out of range\"); return obj.u.l->items[i]; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (obj.tag == PN_DICT) return pn_dict_get(obj, idx);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (obj.tag == PN_STR) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t i = idx.u.i; if (i < 0) i += (int64_t)pn_utf8_len(obj.u.s->data, obj.u.s->len);\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (i < 0) pn_die(\"string index out of range\");\n")));
  (void)(pn_list_push(pv_c, pn_str("    size_t b0 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, i);\n")));
  (void)(pn_list_push(pv_c, pn_str("    size_t b1 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, i + 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (b0 >= obj.u.s->len) pn_die(\"string index out of range\");\n")));
  (void)(pn_list_push(pv_c, pn_str("    return pn_str_n(obj.u.s->data + b0, b1 - b0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  pn_die(\"cannot index value\"); return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_set(PVal obj, PVal idx, PVal val) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (obj.tag == PN_LIST) { int64_t i = idx.u.i; if (i < 0) i += obj.u.l->len; if (i < 0 || i >= obj.u.l->len) pn_die(\"list index out of range\"); obj.u.l->items[i] = val; return val; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (obj.tag == PN_DICT) return pn_dict_set(obj, idx, val);\n")));
  (void)(pn_list_push(pv_c, pn_str("  pn_die(\"cannot assign index\"); return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_slice(PVal obj, PVal start, PVal end, PVal stepv) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  int64_t step = (stepv.tag == PN_NULL) ? 1 : stepv.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (step == 0) pn_die(\"slice step cannot be zero\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (obj.tag == PN_LIST) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t n = obj.u.l->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (step == 1) {\n")));
  (void)(pn_list_push(pv_c, pn_str("      int64_t st = (start.tag == PN_NULL) ? 0 : start.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("      int64_t en = (end.tag == PN_NULL) ? n : end.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (st < 0) st += n; if (en < 0) en += n;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (st < 0) st = 0; else if (st > n) st = n;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (en < 0) en = 0; else if (en > n) en = n;\n")));
  (void)(pn_list_push(pv_c, pn_str("      PVal out = pn_list_new_cap(en > st ? en - st : 8);\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (en > st) { memcpy(out.u.l->items, obj.u.l->items + st, sizeof(PVal) * (size_t)(en - st)); out.u.l->len = en - st; }\n")));
  (void)(pn_list_push(pv_c, pn_str("      return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("    PVal out = pn_list_new();\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (step > 0) {\n")));
  (void)(pn_list_push(pv_c, pn_str("      int64_t st = (start.tag == PN_NULL) ? 0 : start.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("      int64_t en = (end.tag == PN_NULL) ? n : end.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (st < 0) st += n; if (en < 0) en += n;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (st < 0) st = 0; else if (st > n) st = n;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (en < 0) en = 0; else if (en > n) en = n;\n")));
  (void)(pn_list_push(pv_c, pn_str("      for (int64_t i = st; i < en; i += step) pn_list_push(out, obj.u.l->items[i]);\n")));
  (void)(pn_list_push(pv_c, pn_str("    } else {\n")));
  (void)(pn_list_push(pv_c, pn_str("      int64_t st = (start.tag == PN_NULL) ? n - 1 : start.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("      int64_t en = (end.tag == PN_NULL) ? -1 : end.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (st < 0) st += n; if (end.tag != PN_NULL && en < 0) en += n;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (st < -1) st = -1; else if (st >= n) st = n - 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (en < -1) en = -1; else if (en >= n) en = n - 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("      for (int64_t i = st; i > en; i += step) pn_list_push(out, obj.u.l->items[i]);\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("    return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (obj.tag == PN_STR) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t n = (int64_t)pn_utf8_len(obj.u.s->data, obj.u.s->len);\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (step == 1) {\n")));
  (void)(pn_list_push(pv_c, pn_str("      int64_t st = (start.tag == PN_NULL) ? 0 : start.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("      int64_t en = (end.tag == PN_NULL) ? n : end.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (st < 0) st += n; if (en < 0) en += n;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (st < 0) st = 0; else if (st > n) st = n;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (en < 0) en = 0; else if (en > n) en = n;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (en <= st) return pn_str_n(\"\", 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("      size_t b0 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, st);\n")));
  (void)(pn_list_push(pv_c, pn_str("      size_t b1 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, en);\n")));
  (void)(pn_list_push(pv_c, pn_str("      return pn_str_n(obj.u.s->data + b0, b1 - b0);\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (n == 0) return pn_str_n(\"\", 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("    size_t *offs = (size_t*)malloc(sizeof(size_t) * (size_t)(n + 1));\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t ci = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    for (size_t bi = 0; bi < obj.u.s->len; bi++) { if (((unsigned char)obj.u.s->data[bi] & 0xC0) != 0x80) offs[ci++] = bi; }\n")));
  (void)(pn_list_push(pv_c, pn_str("    offs[n] = obj.u.s->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("    char *tmp = (char*)malloc(obj.u.s->len + 1); size_t pos = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (step > 0) {\n")));
  (void)(pn_list_push(pv_c, pn_str("      int64_t st = (start.tag == PN_NULL) ? 0 : start.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("      int64_t en = (end.tag == PN_NULL) ? n : end.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (st < 0) st += n; if (en < 0) en += n;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (st < 0) st = 0; else if (st > n) st = n;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (en < 0) en = 0; else if (en > n) en = n;\n")));
  (void)(pn_list_push(pv_c, pn_str("      for (int64_t i = st; i < en; i += step) { size_t bl = offs[i+1] - offs[i]; memcpy(tmp + pos, obj.u.s->data + offs[i], bl); pos += bl; }\n")));
  (void)(pn_list_push(pv_c, pn_str("    } else {\n")));
  (void)(pn_list_push(pv_c, pn_str("      int64_t st = (start.tag == PN_NULL) ? n - 1 : start.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("      int64_t en = (end.tag == PN_NULL) ? -1 : end.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (st < 0) st += n; if (end.tag != PN_NULL && en < 0) en += n;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (st < -1) st = -1; else if (st >= n) st = n - 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (en < -1) en = -1; else if (en >= n) en = n - 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("      for (int64_t i = st; i > en; i += step) { size_t bl = offs[i+1] - offs[i]; memcpy(tmp + pos, obj.u.s->data + offs[i], bl); pos += bl; }\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("    PVal r = pn_str_n(tmp, pos); free(tmp); free(offs); return r;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  pn_die(\"cannot slice value\"); return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_to_int(PVal v) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_INT) return v;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_FLOAT) return pn_int((int64_t)v.u.f);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_BOOL) return pn_int(v.u.i);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_STR) return pn_int(strtoll(v.u.s->data, NULL, 10));\n")));
  (void)(pn_list_push(pv_c, pn_str("  pn_die(\"int() unsupported type\"); return pn_int(0);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_to_float(PVal v) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_FLOAT) return v;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_INT || v.tag == PN_BOOL) return pn_float((double)v.u.i);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_STR) return pn_float(strtod(v.u.s->data, NULL));\n")));
  (void)(pn_list_push(pv_c, pn_str("  pn_die(\"float() unsupported type\"); return pn_float(0.0);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_abs(PVal v) { if (v.tag == PN_INT) return pn_int(v.u.i < 0 ? -v.u.i : v.u.i); return pn_float(fabs(pn_num(v))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_min(PVal *args, int n) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (n == 1 && args[0].tag == PN_LIST) { PList *l = args[0].u.l; PVal m = l->items[0]; for (int64_t i = 1; i < l->len; i++) if (pn_cmp(l->items[i], m) < 0) m = l->items[i]; return m; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal m = args[0]; for (int i = 1; i < n; i++) if (pn_cmp(args[i], m) < 0) m = args[i]; return m;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_max(PVal *args, int n) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (n == 1 && args[0].tag == PN_LIST) { PList *l = args[0].u.l; PVal m = l->items[0]; for (int64_t i = 1; i < l->len; i++) if (pn_cmp(l->items[i], m) > 0) m = l->items[i]; return m; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal m = args[0]; for (int i = 1; i < n; i++) if (pn_cmp(args[i], m) > 0) m = args[i]; return m;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_sum(PVal lv) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  int64_t si = 0; double sf = 0.0; int flt = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (int64_t i = 0; i < lv.u.l->len; i++) { PVal x = lv.u.l->items[i]; if (x.tag == PN_FLOAT) { if (!flt) { sf = (double)si; flt = 1; } sf += x.u.f; } else if (flt) sf += (double)x.u.i; else si += x.u.i; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return flt ? pn_float(sf) : pn_int(si);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_type_of(PVal v) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  switch (v.tag) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_NULL: return pn_str(\"null\"); case PN_BOOL: return pn_str(\"bool\");\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_INT: return pn_str(\"int\"); case PN_FLOAT: return pn_str(\"float\");\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_STR: return pn_str(\"string\"); case PN_LIST: return pn_str(\"array\");\n")));
  (void)(pn_list_push(pv_c, pn_str("    case PN_DICT: return pn_str(\"dict\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  } return pn_str(\"any\");\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_ord(PVal s) { return pn_int((unsigned char)s.u.s->data[0]); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_chr(PVal c) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  int64_t cp = c.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("  char buf[4];\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (cp < 0) cp = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (cp < 0x80) { buf[0] = (char)cp; return pn_str_n(buf, 1); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (cp < 0x800) { buf[0] = (char)(0xC0 | (cp >> 6)); buf[1] = (char)(0x80 | (cp & 0x3F)); return pn_str_n(buf, 2); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (cp < 0x10000) { buf[0] = (char)(0xE0 | (cp >> 12)); buf[1] = (char)(0x80 | ((cp >> 6) & 0x3F)); buf[2] = (char)(0x80 | (cp & 0x3F)); return pn_str_n(buf, 3); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (cp <= 0x10FFFF) { buf[0] = (char)(0xF0 | (cp >> 18)); buf[1] = (char)(0x80 | ((cp >> 12) & 0x3F)); buf[2] = (char)(0x80 | ((cp >> 6) & 0x3F)); buf[3] = (char)(0x80 | (cp & 0x3F)); return pn_str_n(buf, 4); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  buf[0] = '?'; return pn_str_n(buf, 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_utf8_bytes(PVal s) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal l = pn_list_new();\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (size_t i = 0; i < s.u.s->len; i++) pn_list_push(l, pn_int((unsigned char)s.u.s->data[i]));\n")));
  (void)(pn_list_push(pv_c, pn_str("  return l;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_utf8_string(PVal l) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  size_t n = (size_t)l.u.l->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (n == 0) { PVal v; v.tag = PN_STR; v.u.s = &pn_empty_str; return v; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  PStr *ps = (PStr*)malloc(sizeof(PStr) + n + 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("  ps->data = (char*)(ps + 1); ps->len = n;\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (size_t i = 0; i < n; i++) ps->data[i] = (char)(l.u.l->items[i].u.i & 0xFF);\n")));
  (void)(pn_list_push(pv_c, pn_str("  ps->data[n] = '\\0';\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal r; r.tag = PN_STR; r.u.s = ps; return r;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_substring(PVal s, PVal a, PVal b) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  size_t b0 = pn_utf8_byte_off(s.u.s->data, s.u.s->len, a.u.i);\n")));
  (void)(pn_list_push(pv_c, pn_str("  size_t b1 = pn_utf8_byte_off(s.u.s->data, s.u.s->len, b.u.i);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (b1 < b0) b1 = b0;\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_str_n(s.u.s->data + b0, b1 - b0);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_starts_with(PVal s, PVal p) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (p.u.s->len > s.u.s->len) return pn_bool(0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_bool(memcmp(s.u.s->data, p.u.s->data, p.u.s->len) == 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_ends_with(PVal s, PVal p) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (p.u.s->len > s.u.s->len) return pn_bool(0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_bool(memcmp(s.u.s->data + s.u.s->len - p.u.s->len, p.u.s->data, p.u.s->len) == 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_index_of(PVal s, PVal sub) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  size_t sn = s.u.s->len, tn = sub.u.s->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (tn == 0) return pn_int(0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (tn > sn) return pn_int(-1);\n")));
  (void)(pn_list_push(pv_c, pn_str("  const char *sp = s.u.s->data, *tp = sub.u.s->data;\n")));
  (void)(pn_list_push(pv_c, pn_str("  size_t lim = sn - tn;\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (size_t i = 0; i <= lim; i++) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (sp[i] == tp[0] && (tn == 1 || memcmp(sp + i, tp, tn) == 0)) {\n")));
  (void)(pn_list_push(pv_c, pn_str("      return pn_int((int64_t)pn_utf8_len(sp, i));\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_int(-1);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_index_of_from(PVal s, PVal sub, PVal from) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  size_t sn = s.u.s->len, tn = sub.u.s->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("  size_t start = pn_utf8_byte_off(s.u.s->data, sn, from.u.i);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (tn == 0) return pn_int(from.u.i < 0 ? 0 : from.u.i);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (start + tn > sn) return pn_int(-1);\n")));
  (void)(pn_list_push(pv_c, pn_str("  const char *sp = s.u.s->data, *tp = sub.u.s->data;\n")));
  (void)(pn_list_push(pv_c, pn_str("  size_t lim = sn - tn;\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (size_t i = start; i <= lim; i++) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (sp[i] == tp[0] && (tn == 1 || memcmp(sp + i, tp, tn) == 0)) {\n")));
  (void)(pn_list_push(pv_c, pn_str("      return pn_int((int64_t)pn_utf8_len(sp, i));\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_int(-1);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_to_int_base(PVal v, PVal base) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_STR) return pn_int(strtoll(v.u.s->data, NULL, (int)base.u.i));\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_INT) return v;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_FLOAT) return pn_int((int64_t)v.u.f);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_BOOL) return pn_int(v.u.i);\n")));
  (void)(pn_list_push(pv_c, pn_str("  pn_die(\"int() unsupported type\"); return pn_int(0);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_split_ws(PVal s) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal out = pn_list_new();\n")));
  (void)(pn_list_push(pv_c, pn_str("  const char *p = s.u.s->data; size_t n = s.u.s->len, i = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("  while (i < n) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    while (i < n && isspace((unsigned char)p[i])) i++;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (i >= n) break;\n")));
  (void)(pn_list_push(pv_c, pn_str("    size_t st = i;\n")));
  (void)(pn_list_push(pv_c, pn_str("    while (i < n && !isspace((unsigned char)p[i])) i++;\n")));
  (void)(pn_list_push(pv_c, pn_str("    pn_list_push(out, pn_str_n(p + st, i - st));\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_replace_n(PVal s, PVal oldv, PVal newv, PVal maxv) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  const char *sp = s.u.s->data, *op = oldv.u.s->data, *np = newv.u.s->data;\n")));
  (void)(pn_list_push(pv_c, pn_str("  size_t sn = s.u.s->len, on = oldv.u.s->len, nn = newv.u.s->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("  int64_t limit = maxv.u.i, done = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (on == 0 || limit == 0) return s;\n")));
  (void)(pn_list_push(pv_c, pn_str("  PBuf b = {NULL,0,0}; size_t i = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("  while (i < sn) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    if ((limit < 0 || done < limit) && i + on <= sn && sp[i] == op[0] && (on == 1 || memcmp(sp + i, op, on) == 0)) {\n")));
  (void)(pn_list_push(pv_c, pn_str("      pb_add(&b, np, nn); i += on; done++;\n")));
  (void)(pn_list_push(pv_c, pn_str("    } else { pb_add(&b, sp + i, 1); i++; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_trim(PVal s) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  size_t a = 0, b = s.u.s->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("  while (a < b && isspace((unsigned char)s.u.s->data[a])) a++;\n")));
  (void)(pn_list_push(pv_c, pn_str("  while (b > a && isspace((unsigned char)s.u.s->data[b - 1])) b--;\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_str_n(s.u.s->data + a, b - a);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_lower(PVal s) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  size_t n = s.u.s->len; char *buf = (char*)malloc(n + 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (size_t i = 0; i < n; i++) buf[i] = (char)tolower((unsigned char)s.u.s->data[i]);\n")));
  (void)(pn_list_push(pv_c, pn_str("  buf[n] = '\\0'; PVal r = pn_str_n(buf, n); free(buf); return r;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_upper(PVal s) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  size_t n = s.u.s->len; char *buf = (char*)malloc(n + 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (size_t i = 0; i < n; i++) buf[i] = (char)toupper((unsigned char)s.u.s->data[i]);\n")));
  (void)(pn_list_push(pv_c, pn_str("  buf[n] = '\\0'; PVal r = pn_str_n(buf, n); free(buf); return r;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_split(PVal s, PVal sep) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal out = pn_list_new(); const char *src = s.u.s->data; size_t sl = s.u.s->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("  const char *d = sep.u.s->data; size_t dl = sep.u.s->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (dl == 0) { pn_list_push(out, s); return out; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  size_t start = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (size_t i = 0; i + dl <= sl; ) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (memcmp(src + i, d, dl) == 0) { pn_list_push(out, pn_str_n(src + start, i - start)); i += dl; start = i; }\n")));
  (void)(pn_list_push(pv_c, pn_str("    else i++;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  pn_list_push(out, pn_str_n(src + start, sl - start)); return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_join(PVal lv, PVal sep) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  int64_t n = lv.u.l->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (n == 0) return pn_str_n(\"\", 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  size_t sepl = sep.u.s->len, total = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("  int all_str = 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (int64_t i = 0; i < n; i++) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    PVal it = lv.u.l->items[i];\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (it.tag != PN_STR) { all_str = 0; break; }\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (i > 0) total += sepl;\n")));
  (void)(pn_list_push(pv_c, pn_str("    total += it.u.s->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (all_str) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (total == 0) return pn_str_n(\"\", 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("    PStr *ps = (PStr*)malloc(sizeof(PStr) + total + 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("    ps->data = (char*)(ps + 1); ps->len = total;\n")));
  (void)(pn_list_push(pv_c, pn_str("    size_t pos = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("    for (int64_t i = 0; i < n; i++) {\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (i > 0 && sepl > 0) { memcpy(ps->data + pos, sep.u.s->data, sepl); pos += sepl; }\n")));
  (void)(pn_list_push(pv_c, pn_str("      PStr *it = lv.u.l->items[i].u.s;\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (it->len > 0) { memcpy(ps->data + pos, it->data, it->len); pos += it->len; }\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("    ps->data[total] = '\\0';\n")));
  (void)(pn_list_push(pv_c, pn_str("    PVal r; r.tag = PN_STR; r.u.s = ps; return r;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  PBuf b = {NULL,0,0};\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (int64_t i = 0; i < n; i++) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (i > 0) pb_add(&b, sep.u.s->data, sepl);\n")));
  (void)(pn_list_push(pv_c, pn_str("    PVal sv = pn_to_str(lv.u.l->items[i]); pb_add(&b, sv.u.s->data, sv.u.s->len);\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_replace(PVal s, PVal oldv, PVal newv) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (oldv.u.s->len == 0) return s;\n")));
  (void)(pn_list_push(pv_c, pn_str("  PBuf b = {NULL,0,0}; const char *src = s.u.s->data; size_t sl = s.u.s->len, ol = oldv.u.s->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (size_t i = 0; i < sl; ) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (i + ol <= sl && memcmp(src + i, oldv.u.s->data, ol) == 0) { pb_add(&b, newv.u.s->data, newv.u.s->len); i += ol; }\n")));
  (void)(pn_list_push(pv_c, pn_str("    else { pb_add(&b, src + i, 1); i++; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_range(PVal *args, int n) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  int64_t start = 0, stop = 0, step = 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (n == 1) stop = args[0].u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("  else if (n == 2) { start = args[0].u.i; stop = args[1].u.i; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  else { start = args[0].u.i; stop = args[1].u.i; step = args[2].u.i; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal out = pn_list_new();\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (step > 0) for (int64_t i = start; i < stop; i += step) pn_list_push(out, pn_int(i));\n")));
  (void)(pn_list_push(pv_c, pn_str("  else if (step < 0) for (int64_t i = start; i > stop; i += step) pn_list_push(out, pn_int(i));\n")));
  (void)(pn_list_push(pv_c, pn_str("  return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_file_exists(PVal p) { FILE *f = fopen(p.u.s->data, \"rb\"); if (f) { fclose(f); return pn_bool(1); } return pn_bool(0); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_read_file(PVal p) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  FILE *f = fopen(p.u.s->data, \"rb\"); if (!f) pn_die(\"cannot read file\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  PBuf b = {NULL,0,0}; char tmp[4096]; size_t g;\n")));
  (void)(pn_list_push(pv_c, pn_str("  while ((g = fread(tmp, 1, sizeof(tmp), f)) > 0) pb_add(&b, tmp, g);\n")));
  (void)(pn_list_push(pv_c, pn_str("  fclose(f); PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_write_file(PVal p, PVal data) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  FILE *f = fopen(p.u.s->data, \"wb\"); if (!f) pn_die(\"cannot write file\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (data.u.s->len > 0) fwrite(data.u.s->data, 1, data.u.s->len, f);\n")));
  (void)(pn_list_push(pv_c, pn_str("  fclose(f); return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_append_file(PVal p, PVal data) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  FILE *f = fopen(p.u.s->data, \"ab\"); if (!f) pn_die(\"cannot append file\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (data.u.s->len > 0) fwrite(data.u.s->data, 1, data.u.s->len, f);\n")));
  (void)(pn_list_push(pv_c, pn_str("  fclose(f); return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_read_bytes(PVal p) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  FILE *f = fopen(p.u.s->data, \"rb\"); if (!f) pn_die(\"cannot read file\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal out = pn_list_new(); unsigned char tmp[4096]; size_t g;\n")));
  (void)(pn_list_push(pv_c, pn_str("  while ((g = fread(tmp, 1, sizeof(tmp), f)) > 0) for (size_t i = 0; i < g; i++) pn_list_push(out, pn_int((int64_t)tmp[i]));\n")));
  (void)(pn_list_push(pv_c, pn_str("  fclose(f); return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_write_bytes(PVal p, PVal lv) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  FILE *f = fopen(p.u.s->data, \"wb\"); if (!f) pn_die(\"cannot write file\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (int64_t i = 0; i < lv.u.l->len; i++) { unsigned char b = (unsigned char)(lv.u.l->items[i].u.i & 0xFF); fwrite(&b, 1, 1, f); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  fclose(f); return pn_int(lv.u.l->len);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_list_dir(PVal p) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  DIR *d = opendir(p.u.s->data); if (!d) pn_die(\"cannot open directory\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal out = pn_list_new(); struct dirent *ent;\n")));
  (void)(pn_list_push(pv_c, pn_str("  while ((ent = readdir(d)) != NULL) { if (strcmp(ent->d_name, \".\") && strcmp(ent->d_name, \"..\")) pn_list_push(out, pn_str(ent->d_name)); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  closedir(d); return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_make_dir(PVal p) { mkdir(p.u.s->data, 0755); return pn_null(); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_getenv(PVal k) { const char *v = getenv(k.u.s->data); return v ? pn_str(v) : pn_null(); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_getenv_or(PVal k, PVal d) { const char *v = getenv(k.u.s->data); return v ? pn_str(v) : d; }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_bit_and(PVal a, PVal b) { return pn_int(a.u.i & b.u.i); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_bit_or(PVal a, PVal b) { return pn_int(a.u.i | b.u.i); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_bit_xor(PVal a, PVal b) { return pn_int(a.u.i ^ b.u.i); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_bit_not(PVal a) { return pn_int(~a.u.i); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_bit_shl(PVal a, PVal b) { return pn_int((int64_t)((uint64_t)a.u.i << (b.u.i & 63))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_bit_shr(PVal a, PVal b) { return pn_int((int64_t)((uint64_t)a.u.i >> (b.u.i & 63))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_sqrt(PVal a) { return pn_float(sqrt(pn_num(a))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_sin(PVal a) { return pn_float(sin(pn_num(a))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_cos(PVal a) { return pn_float(cos(pn_num(a))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_floor(PVal a) { return pn_int((int64_t)floor(pn_num(a))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_ceil(PVal a) { return pn_int((int64_t)ceil(pn_num(a))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_exp(PVal a) { return pn_float(exp(pn_num(a))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_log(PVal a) { return pn_float(log(pn_num(a))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_tan(PVal a) { return pn_float(tan(pn_num(a))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_asin(PVal a) { return pn_float(asin(pn_num(a))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_acos(PVal a) { return pn_float(acos(pn_num(a))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_atan(PVal a) { return pn_float(atan(pn_num(a))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_atan2(PVal a, PVal b) { return pn_float(atan2(pn_num(a), pn_num(b))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_pow(PVal a, PVal b) { return pn_float(pow(pn_num(a), pn_num(b))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_round(PVal a) { return pn_int((int64_t)llround(pn_num(a))); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_tcp_listen(PVal host, PVal port) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  int fd = socket(AF_INET, SOCK_STREAM, 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (fd < 0) pn_die(\"socket() failed\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  int opt = 1; setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &opt, sizeof(opt));\n")));
  (void)(pn_list_push(pv_c, pn_str("  struct sockaddr_in addr; memset(&addr, 0, sizeof(addr));\n")));
  (void)(pn_list_push(pv_c, pn_str("  addr.sin_family = AF_INET; addr.sin_port = htons((uint16_t)port.u.i);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (inet_pton(AF_INET, host.u.s->data, &addr.sin_addr) <= 0) addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (bind(fd, (struct sockaddr*)&addr, sizeof(addr)) < 0) { close(fd); pn_die(\"bind() failed\"); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (listen(fd, 16) < 0) { close(fd); pn_die(\"listen() failed\"); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_int(fd);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_tcp_accept(PVal lfd) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  int cfd = accept((int)lfd.u.i, NULL, NULL);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (cfd < 0) pn_die(\"accept() failed\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_int(cfd);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_tcp_connect(PVal host, PVal port) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  int fd = socket(AF_INET, SOCK_STREAM, 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (fd < 0) pn_die(\"socket() failed\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  struct sockaddr_in addr; memset(&addr, 0, sizeof(addr));\n")));
  (void)(pn_list_push(pv_c, pn_str("  addr.sin_family = AF_INET; addr.sin_port = htons((uint16_t)port.u.i);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (inet_pton(AF_INET, host.u.s->data, &addr.sin_addr) <= 0) { close(fd); pn_die(\"invalid IPv4 address\"); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (connect(fd, (struct sockaddr*)&addr, sizeof(addr)) < 0) { close(fd); pn_die(\"connect() failed\"); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_int(fd);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_tcp_write(PVal fd, PVal data) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  ssize_t n = send((int)fd.u.i, data.u.s->data, data.u.s->len, 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (n < 0) pn_die(\"send() failed\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_int((int64_t)n);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_tcp_read(PVal fd, PVal max_bytes) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  int64_t cap = max_bytes.u.i > 0 ? max_bytes.u.i : 4096;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (cap > 65536) cap = 65536;\n")));
  (void)(pn_list_push(pv_c, pn_str("  char *buf = (char*)malloc((size_t)cap + 1);\n")));
  (void)(pn_list_push(pv_c, pn_str("  ssize_t n = recv((int)fd.u.i, buf, (size_t)cap, 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (n < 0) { free(buf); pn_die(\"recv() failed\"); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  buf[n] = '\\0'; PVal r = pn_str_n(buf, (size_t)n); free(buf); return r;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_tcp_close(PVal fd) { close((int)fd.u.i); return pn_null(); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_tcp_set_timeout(PVal fd, PVal ms) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  struct timeval tv; tv.tv_sec = ms.u.i / 1000; tv.tv_usec = (ms.u.i % 1000) * 1000;\n")));
  (void)(pn_list_push(pv_c, pn_str("  setsockopt((int)fd.u.i, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));\n")));
  (void)(pn_list_push(pv_c, pn_str("  setsockopt((int)fd.u.i, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_tcp_ready(PVal fd, PVal timeout_ms) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  struct pollfd pfd; pfd.fd = (int)fd.u.i; pfd.events = POLLIN; pfd.revents = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("  int r = poll(&pfd, 1, (int)timeout_ms.u.i);\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_bool(r > 0 && (pfd.revents & (POLLIN | POLLHUP | POLLERR)));\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_tcp_bound_port(PVal fd) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  struct sockaddr_in sa; socklen_t sl = sizeof(sa);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (getsockname((int)fd.u.i, (struct sockaddr*)&sa, &sl) != 0) return pn_int(-1);\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_int((int64_t)ntohs(sa.sin_port));\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_fs_rename(PVal src, PVal dst) { return pn_bool(rename(src.u.s->data, dst.u.s->data) == 0); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_fs_is_dir(PVal p) { struct stat st; if (stat(p.u.s->data, &st) != 0) return pn_bool(0); return pn_bool(S_ISDIR(st.st_mode)); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_fs_copy(PVal src, PVal dst) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  FILE *in = fopen(src.u.s->data, \"rb\"); if (!in) return pn_bool(0);\n")));
  (void)(pn_list_push(pv_c, pn_str("  FILE *out = fopen(dst.u.s->data, \"wb\"); if (!out) { fclose(in); return pn_bool(0); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  char buf[8192]; size_t n; int ok = 1;\n")));
  (void)(pn_list_push(pv_c, pn_str("  while ((n = fread(buf, 1, sizeof(buf), in)) > 0) { if (fwrite(buf, 1, n, out) != n) { ok = 0; break; } }\n")));
  (void)(pn_list_push(pv_c, pn_str("  fclose(in); if (fclose(out) != 0) ok = 0;\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_bool(ok);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_tcp_poll_many(PVal fds, PVal timeout_ms) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal out = pn_list_new();\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (fds.tag != PN_LIST || fds.u.l->len == 0) return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("  nfds_t nf = (nfds_t)fds.u.l->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("  struct pollfd *pfds = (struct pollfd*)malloc(sizeof(struct pollfd) * nf);\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (nfds_t i = 0; i < nf; i++) { pfds[i].fd = (int)fds.u.l->items[i].u.i; pfds[i].events = POLLIN; pfds[i].revents = 0; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  int r = poll(pfds, nf, (int)timeout_ms.u.i);\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (r > 0) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    for (nfds_t i = 0; i < nf; i++) {\n")));
  (void)(pn_list_push(pv_c, pn_str("      if (pfds[i].revents & (POLLIN | POLLHUP | POLLERR)) pn_list_push(out, fds.u.l->items[i]);\n")));
  (void)(pn_list_push(pv_c, pn_str("    }\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  free(pfds); return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_env_set(PVal k, PVal v) { return pn_bool(setenv(k.u.s->data, v.u.s->data, 1) == 0); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_env_unset(PVal k) { return pn_bool(unsetenv(k.u.s->data) == 0); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_cwd(void) { char buf[4096]; if (!getcwd(buf, sizeof(buf))) return pn_str(\"\"); return pn_str(buf); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_chdir(PVal p) { return pn_bool(chdir(p.u.s->data) == 0); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_getpid(void) { return pn_int((int64_t)getpid()); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_mono_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return pn_int((int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_random_bytes(PVal count) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  int64_t n = count.u.i; if (n < 0) n = 0; if (n > 65536) n = 65536;\n")));
  (void)(pn_list_push(pv_c, pn_str("  FILE *f = fopen(\"/dev/urandom\", \"rb\"); if (!f) pn_die(\"cannot open /dev/urandom\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal out = pn_list_new(); unsigned char buf[256]; int64_t left = n;\n")));
  (void)(pn_list_push(pv_c, pn_str("  while (left > 0) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    size_t want = (size_t)(left > 256 ? 256 : left);\n")));
  (void)(pn_list_push(pv_c, pn_str("    size_t got = fread(buf, 1, want, f); if (got == 0) { fclose(f); pn_die(\"urandom read failed\"); }\n")));
  (void)(pn_list_push(pv_c, pn_str("    for (size_t i = 0; i < got; i++) pn_list_push(out, pn_int((int64_t)buf[i]));\n")));
  (void)(pn_list_push(pv_c, pn_str("    left -= (int64_t)got;\n")));
  (void)(pn_list_push(pv_c, pn_str("  } fclose(f); return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_random_int(PVal lo, PVal hi) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (hi.u.i <= lo.u.i) return lo;\n")));
  (void)(pn_list_push(pv_c, pn_str("  uint64_t span = (uint64_t)hi.u.i - (uint64_t)lo.u.i + 1ULL;\n")));
  (void)(pn_list_push(pv_c, pn_str("  FILE *f = fopen(\"/dev/urandom\", \"rb\"); if (!f) pn_die(\"cannot open /dev/urandom\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  uint64_t r = 0; if (fread(&r, 1, sizeof(r), f) != sizeof(r)) { fclose(f); pn_die(\"urandom read failed\"); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  fclose(f); return pn_int((int64_t)((uint64_t)lo.u.i + (span ? (r % span) : r)));\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_sleep_ms(PVal ms) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (ms.u.i <= 0) return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("  struct timespec req; req.tv_sec = ms.u.i / 1000; req.tv_nsec = (ms.u.i % 1000) * 1000000L;\n")));
  (void)(pn_list_push(pv_c, pn_str("  nanosleep(&req, NULL); return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_fs_remove(PVal p) { return pn_bool(remove(p.u.s->data) == 0); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_fs_size(PVal p) { struct stat st; if (stat(p.u.s->data, &st) != 0) return pn_int(-1); return pn_int((int64_t)st.st_size); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_stdin_line(void) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  PBuf b = {NULL,0,0}; int ch;\n")));
  (void)(pn_list_push(pv_c, pn_str("  while ((ch = fgetc(stdin)) != EOF && ch != '\\n') { char c = (char)ch; pb_add(&b, &c, 1); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (ch == EOF && b.len == 0) return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_stdin_bytes(PVal count) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  int64_t n = count.u.i; if (n <= 0) return pn_str(\"\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  char *buf = (char*)malloc((size_t)n + 1); size_t got = fread(buf, 1, (size_t)n, stdin);\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal r = pn_str_n(buf, got); free(buf); return r;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_stdout_raw(PVal s) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (s.tag == PN_STR) { fwrite(s.u.s->data, 1, s.u.s->len, stdout); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  else { PVal t = pn_to_str(s); fwrite(t.u.s->data, 1, t.u.s->len, stdout); }\n")));
  (void)(pn_list_push(pv_c, pn_str("  fflush(stdout); return pn_null();\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_process_run(PVal cmd) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  FILE *p = popen(cmd.u.s->data, \"r\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (!p) pn_die(\"popen() failed\");\n")));
  (void)(pn_list_push(pv_c, pn_str("  PBuf b = {NULL,0,0}; char tmp[1024]; size_t g;\n")));
  (void)(pn_list_push(pv_c, pn_str("  while ((g = fread(tmp, 1, sizeof(tmp), p)) > 0) pb_add(&b, tmp, g);\n")));
  (void)(pn_list_push(pv_c, pn_str("  int st = pclose(p);\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal out = pn_dict_new();\n")));
  (void)(pn_list_push(pv_c, pn_str("  pn_dict_set(out, pn_str(\"code\"), pn_int(st));\n")));
  (void)(pn_list_push(pv_c, pn_str("  pn_dict_set(out, pn_str(\"stdout\"), pn_str_n(b.data ? b.data : \"\", b.len));\n")));
  (void)(pn_list_push(pv_c, pn_str("  free(b.data); return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_args(void) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  PVal out = pn_list_new();\n")));
  (void)(pn_list_push(pv_c, pn_str("  for (int i = 1; i < pn_argc; i++) pn_list_push(out, pn_str(pn_argv[i]));\n")));
  (void)(pn_list_push(pv_c, pn_str("  return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_now(void) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  struct timespec ts; clock_gettime(CLOCK_REALTIME, &ts);\n")));
  (void)(pn_list_push(pv_c, pn_str("  return pn_float((double)ts.tv_sec + (double)ts.tv_nsec / 1e9);\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_exit(PVal code) { fflush(stdout); fflush(stderr); exit((int)code.u.i); return pn_null(); }\n")));
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_iter_keys(PVal v) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_LIST) return v;\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_DICT) { PVal l = pn_list_new(); for (int64_t i = 0; i < v.u.d->len; i++) pn_list_push(l, v.u.d->keys[i]); return l; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (v.tag == PN_STR) { PVal l = pn_list_new(); int64_t n = (int64_t)pn_utf8_len(v.u.s->data, v.u.s->len); for (int64_t i = 0; i < n; i++) pn_list_push(l, pn_get(v, pn_int(i))); return l; }\n")));
  (void)(pn_list_push(pv_c, pn_str("  pn_die(\"value is not iterable\"); return pn_list_new();\n")));
  (void)(pn_list_push(pv_c, pn_str("}\n\n")));
  return pn_join(pv_c, pn_str(""));
  return pn_null();
}

static PVal pf_m8_c_str_escape(PVal pv_text) {
  PVal pv_raw = pn_utf8_bytes(pv_text);
  PVal pv_parts = pn_list_new();
  PVal pv_i = pn_int(0LL);
  PVal pv_n = pn_len(pv_raw);
  PVal pv_run_start = pn_int(0LL);
  while (pn_truthy(({ PVal _l2174 = pv_i; PVal _r2174 = pv_n; pn_bool(pn_cmp(_l2174, _r2174) < 0); }))) {
    PVal pv_b = pn_get(pv_raw, pv_i);
    PVal pv_esc = pn_str("");
    if (pn_truthy(({ PVal _l2175 = pv_b; PVal _r2175 = pn_int(92LL); pn_bool(pn_eq(_l2175, _r2175)); }))) {
      pv_esc = pn_str("\\\\");
    } else {
      if (pn_truthy(({ PVal _l2176 = pv_b; PVal _r2176 = pn_int(34LL); pn_bool(pn_eq(_l2176, _r2176)); }))) {
        pv_esc = pn_str("\\\"");
      } else {
        if (pn_truthy(({ PVal _l2177 = pv_b; PVal _r2177 = pn_int(10LL); pn_bool(pn_eq(_l2177, _r2177)); }))) {
          pv_esc = pn_str("\\n");
        } else {
          if (pn_truthy(({ PVal _l2178 = pv_b; PVal _r2178 = pn_int(13LL); pn_bool(pn_eq(_l2178, _r2178)); }))) {
            pv_esc = pn_str("\\r");
          } else {
            if (pn_truthy(({ PVal _l2179 = pv_b; PVal _r2179 = pn_int(9LL); pn_bool(pn_eq(_l2179, _r2179)); }))) {
              pv_esc = pn_str("\\t");
            } else {
              if (pn_truthy(({ PVal _l2180 = pv_b; PVal _r2180 = pn_int(0LL); pn_bool(pn_eq(_l2180, _r2180)); }))) {
                pv_esc = pn_str("\\000");
              } else {
                if (pn_truthy(({ PVal _o2181 = ({ PVal _l2182 = pv_b; PVal _r2182 = pn_int(32LL); pn_bool(pn_cmp(_l2182, _r2182) < 0); }); pn_truthy(_o2181) ? _o2181 : (({ PVal _l2183 = pv_b; PVal _r2183 = pn_int(126LL); pn_bool(pn_cmp(_l2183, _r2183) > 0); })); }))) {
                  pv_esc = ({ PVal _l2184 = ({ PVal _l2185 = ({ PVal _l2186 = pn_str("\\"); PVal _r2186 = pn_to_str(({ PVal _l2187 = pv_b; PVal _r2187 = pn_int(64LL); pn_fdiv(_l2187, _r2187); })); pn_add(_l2186, _r2186); }); PVal _r2185 = pn_to_str(({ PVal _l2188 = ({ PVal _l2189 = pv_b; PVal _r2189 = pn_int(8LL); pn_fdiv(_l2189, _r2189); }); PVal _r2188 = pn_int(8LL); pn_mod(_l2188, _r2188); })); pn_add(_l2185, _r2185); }); PVal _r2184 = pn_to_str(({ PVal _l2190 = pv_b; PVal _r2190 = pn_int(8LL); pn_mod(_l2190, _r2190); })); pn_add(_l2184, _r2184); });
                }
              }
            }
          }
        }
      }
    }
    if (pn_truthy(({ PVal _l2191 = pn_len(pv_esc); PVal _r2191 = pn_int(0LL); pn_bool(pn_cmp(_l2191, _r2191) > 0); }))) {
      if (pn_truthy(({ PVal _l2192 = pv_i; PVal _r2192 = pv_run_start; pn_bool(pn_cmp(_l2192, _r2192) > 0); }))) {
        (void)(pn_list_push(pv_parts, pn_utf8_string(pn_slice(pv_raw, pv_run_start, pv_i, pn_null()))));
      }
      (void)(pn_list_push(pv_parts, pv_esc));
      pv_run_start = ({ PVal _l2193 = pv_i; PVal _r2193 = pn_int(1LL); pn_add(_l2193, _r2193); });
    }
    pv_i = ({ PVal _l2194 = pv_i; PVal _r2194 = pn_int(1LL); pn_add(_l2194, _r2194); });
  }
  if (pn_truthy(({ PVal _l2195 = pv_run_start; PVal _r2195 = pn_int(0LL); pn_bool(pn_eq(_l2195, _r2195)); }))) {
    return pv_text;
  }
  if (pn_truthy(({ PVal _l2196 = pv_n; PVal _r2196 = pv_run_start; pn_bool(pn_cmp(_l2196, _r2196) > 0); }))) {
    (void)(pn_list_push(pv_parts, pn_utf8_string(pn_slice(pv_raw, pv_run_start, pv_n, pn_null()))));
  }
  return pn_join(pv_parts, pn_str(""));
  return pn_null();
}

static PVal pf_m8_c_var(PVal pv_name) {
  return ({ PVal _l2197 = pn_str("pv_"); PVal _r2197 = pv_name; pn_add(_l2197, _r2197); });
  return pn_null();
}

static PVal pf_m8_c_fn(PVal pv_name) {
  return ({ PVal _l2198 = pn_str("pf_"); PVal _r2198 = pv_name; pn_add(_l2198, _r2198); });
  return pn_null();
}

static PVal pf_m8_next_tmp(PVal pv_state) {
  PVal pv_id = pn_get(pv_state, pn_str("tmp"));
  pn_set(pv_state, pn_str("tmp"), ({ PVal _l2199 = pv_id; PVal _r2199 = pn_int(1LL); pn_add(_l2199, _r2199); }));
  return pn_to_str(pv_id);
  return pn_null();
}

static PVal pf_m8_dirname_simple(PVal pv_path) {
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  if (pn_truthy(({ PVal _l2200 = pn_len(pv_parts); PVal _r2200 = pn_int(1LL); pn_bool(pn_cmp(_l2200, _r2200) <= 0); }))) {
    return pn_str(".");
  }
  (void)(pn_list_pop(pv_parts));
  PVal pv_joined = pn_join(pv_parts, pn_str("/"));
  if (pn_truthy(({ PVal _l2201 = pn_len(pv_joined); PVal _r2201 = pn_int(0LL); pn_bool(pn_eq(_l2201, _r2201)); }))) {
    return pn_str("/");
  }
  return pv_joined;
  return pn_null();
}

static PVal pf_m8_normalize_path(PVal pv_path) {
  PVal pv_absolute = pn_starts_with(pv_path, pn_str("/"));
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  PVal pv_stack = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2202 = pv_i; PVal _r2202 = pn_len(pv_parts); pn_bool(pn_cmp(_l2202, _r2202) < 0); }))) {
    PVal pv_p = pn_get(pv_parts, pv_i);
    if (pn_truthy(({ PVal _o2203 = ({ PVal _l2204 = pv_p; PVal _r2204 = pn_str(""); pn_bool(pn_eq(_l2204, _r2204)); }); pn_truthy(_o2203) ? _o2203 : (({ PVal _l2205 = pv_p; PVal _r2205 = pn_str("."); pn_bool(pn_eq(_l2205, _r2205)); })); }))) {
      pv_i = ({ PVal _l2206 = pv_i; PVal _r2206 = pn_int(1LL); pn_add(_l2206, _r2206); });
      continue;
    }
    if (pn_truthy(({ PVal _l2207 = pv_p; PVal _r2207 = pn_str(".."); pn_bool(pn_eq(_l2207, _r2207)); }))) {
      if (pn_truthy(({ PVal _a2208 = ({ PVal _l2209 = pn_len(pv_stack); PVal _r2209 = pn_int(0LL); pn_bool(pn_cmp(_l2209, _r2209) > 0); }); pn_truthy(_a2208) ? (({ PVal _l2210 = pn_get(pv_stack, ({ PVal _l2211 = pn_len(pv_stack); PVal _r2211 = pn_int(1LL); pn_sub(_l2211, _r2211); })); PVal _r2210 = pn_str(".."); pn_bool(!pn_eq(_l2210, _r2210)); })) : _a2208; }))) {
        (void)(pn_list_pop(pv_stack));
      } else {
        if (pn_truthy(pn_bool(!pn_truthy(pv_absolute)))) {
          (void)(pn_list_push(pv_stack, pn_str("..")));
        }
      }
    } else {
      (void)(pn_list_push(pv_stack, pv_p));
    }
    pv_i = ({ PVal _l2212 = pv_i; PVal _r2212 = pn_int(1LL); pn_add(_l2212, _r2212); });
  }
  PVal pv_out = pn_join(pv_stack, pn_str("/"));
  if (pn_truthy(pv_absolute)) {
    return ({ PVal _l2213 = pn_str("/"); PVal _r2213 = pv_out; pn_add(_l2213, _r2213); });
  }
  if (pn_truthy(({ PVal _l2214 = pn_len(pv_out); PVal _r2214 = pn_int(0LL); pn_bool(pn_eq(_l2214, _r2214)); }))) {
    return pn_str(".");
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m8_resolve_module(PVal pv_base_file, PVal pv_imp_path) {
  PVal pv_target = pv_imp_path;
  if (pn_truthy(pn_bool(!pn_truthy(pn_starts_with(pv_target, pn_str("/")))))) {
    pv_target = ({ PVal _l2215 = ({ PVal _l2216 = pf_m8_dirname_simple(pv_base_file); PVal _r2216 = pn_str("/"); pn_add(_l2216, _r2216); }); PVal _r2215 = pv_target; pn_add(_l2215, _r2215); });
  }
  if (pn_truthy(pn_bool(!pn_truthy(pn_ends_with(pv_target, pn_str(".pn")))))) {
    pv_target = ({ PVal _l2217 = pv_target; PVal _r2217 = pn_str(".pn"); pn_add(_l2217, _r2217); });
  }
  return pf_m8_normalize_path(pv_target);
  return pn_null();
}

static PVal pf_m8_collect_modules(PVal pv_file_path, PVal pv_visited, PVal pv_mod_exports, PVal pv_mod_counter, PVal pv_fn_nodes, PVal pv_main_stmts, PVal pv_is_entry) {
  PVal pv_norm = pf_m8_normalize_path(pv_file_path);
  if (pn_truthy(pn_dict_has(pv_visited, pv_norm))) {
    return pn_null();
  }
  pn_set(pv_visited, pv_norm, pn_bool(1));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_norm))))) {
    (void)(pn_print((PVal[]){({ PVal _l2218 = pn_str("error: imported module not found: "); PVal _r2218 = pv_norm; pn_add(_l2218, _r2218); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  PVal pv_src = pn_read_file(pv_norm);
  PVal pv_ctx = pf_m1_make_context(pv_norm, pv_src);
  PVal pv_toks = pf_m2_tokenize(pv_ctx);
  PVal pv_prog = pf_m4_parse(pv_ctx, pv_toks);
  if (pn_truthy(({ PVal _l2219 = pn_get(pv_ctx, pn_str("errors")); PVal _r2219 = pn_int(0LL); pn_bool(pn_cmp(_l2219, _r2219) > 0); }))) {
    (void)(pn_print((PVal[]){pf_m1_format_human(pv_ctx)}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  PVal pv_prefix = pn_str("");
  if (pn_truthy(pn_bool(!pn_truthy(pv_is_entry)))) {
    PVal pv_mid = pn_get(pv_mod_counter, pn_str("n"));
    pn_set(pv_mod_counter, pn_str("n"), ({ PVal _l2220 = pv_mid; PVal _r2220 = pn_int(1LL); pn_add(_l2220, _r2220); }));
    pv_prefix = ({ PVal _l2221 = ({ PVal _l2222 = pn_str("m"); PVal _r2222 = pn_to_str(pv_mid); pn_add(_l2222, _r2222); }); PVal _r2221 = pn_str("_"); pn_add(_l2221, _r2221); });
  }
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2223 = pv_i; PVal _r2223 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2223, _r2223) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _a2224 = ({ PVal _a2225 = ({ PVal _l2226 = pn_get(pv_s, pn_str("k")); PVal _r2226 = pn_str("Import"); pn_bool(pn_eq(_l2226, _r2226)); }); pn_truthy(_a2225) ? (pn_dict_has(pv_s, pn_str("path"))) : _a2225; }); pn_truthy(_a2224) ? (({ PVal _l2227 = pn_len(pn_get(pv_s, pn_str("path"))); PVal _r2227 = pn_int(0LL); pn_bool(pn_cmp(_l2227, _r2227) > 0); })) : _a2224; }))) {
      PVal pv_dep = pf_m8_resolve_module(pv_norm, pn_get(pv_s, pn_str("path")));
      (void)(pf_m8_collect_modules(pv_dep, pv_visited, pv_mod_exports, pv_mod_counter, pv_fn_nodes, pv_main_stmts, pn_bool(0)));
    }
    pv_i = ({ PVal _l2228 = pv_i; PVal _r2228 = pn_int(1LL); pn_add(_l2228, _r2228); });
  }
  PVal pv_local_fns = pn_dict_new();
  PVal pv_exports = pn_dict_new();
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2229 = pv_i; PVal _r2229 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2229, _r2229) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l2230 = pn_get(pv_s, pn_str("k")); PVal _r2230 = pn_str("Fn"); pn_bool(pn_eq(_l2230, _r2230)); }))) {
      PVal pv_mangled = ({ PVal _l2231 = pv_prefix; PVal _r2231 = pn_get(pv_s, pn_str("name")); pn_add(_l2231, _r2231); });
      pn_set(pv_local_fns, pn_get(pv_s, pn_str("name")), pv_mangled);
      pn_set(pv_exports, pn_get(pv_s, pn_str("name")), pv_mangled);
    }
    pv_i = ({ PVal _l2232 = pv_i; PVal _r2232 = pn_int(1LL); pn_add(_l2232, _r2232); });
  }
  pn_set(pv_mod_exports, pv_norm, pv_exports);
  PVal pv_mod_fn_map = pn_dict_new();
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2233 = pv_i; PVal _r2233 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2233, _r2233) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _a2234 = ({ PVal _a2235 = ({ PVal _l2236 = pn_get(pv_s, pn_str("k")); PVal _r2236 = pn_str("Import"); pn_bool(pn_eq(_l2236, _r2236)); }); pn_truthy(_a2235) ? (pn_dict_has(pv_s, pn_str("path"))) : _a2235; }); pn_truthy(_a2234) ? (({ PVal _l2237 = pn_len(pn_get(pv_s, pn_str("path"))); PVal _r2237 = pn_int(0LL); pn_bool(pn_cmp(_l2237, _r2237) > 0); })) : _a2234; }))) {
      PVal pv_dep = pf_m8_resolve_module(pv_norm, pn_get(pv_s, pn_str("path")));
      if (pn_truthy(pn_dict_has(pv_mod_exports, pv_dep))) {
        PVal pv_dep_exp = pn_get(pv_mod_exports, pv_dep);
        PVal pv_s_aliases = pn_dict_new();
        if (pn_truthy(pn_dict_has(pv_s, pn_str("aliases")))) {
          pv_s_aliases = pn_get(pv_s, pn_str("aliases"));
        }
        PVal pv_ni = pn_int(0LL);
        while (pn_truthy(({ PVal _l2238 = pv_ni; PVal _r2238 = pn_len(pn_get(pv_s, pn_str("names"))); pn_bool(pn_cmp(_l2238, _r2238) < 0); }))) {
          PVal pv_local_name = pn_get(pn_get(pv_s, pn_str("names")), pv_ni);
          PVal pv_orig_name = pv_local_name;
          if (pn_truthy(pn_dict_has(pv_s_aliases, pv_local_name))) {
            pv_orig_name = pn_get(pv_s_aliases, pv_local_name);
          }
          if (pn_truthy(pn_dict_has(pv_dep_exp, pv_orig_name))) {
            pn_set(pv_mod_fn_map, pv_local_name, pn_get(pv_dep_exp, pv_orig_name));
          }
          pv_ni = ({ PVal _l2239 = pv_ni; PVal _r2239 = pn_int(1LL); pn_add(_l2239, _r2239); });
        }
      }
    }
    pv_i = ({ PVal _l2240 = pv_i; PVal _r2240 = pn_int(1LL); pn_add(_l2240, _r2240); });
  }
  { PVal _it2241 = pn_iter_keys(pv_local_fns); for (int64_t _i2241 = 0; _i2241 < _it2241.u.l->len; _i2241++) { PVal pv_lname = _it2241.u.l->items[_i2241];
    pn_set(pv_mod_fn_map, pv_lname, pn_get(pv_local_fns, pv_lname));
  } }
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2242 = pv_i; PVal _r2242 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2242, _r2242) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l2243 = pn_get(pv_s, pn_str("k")); PVal _r2243 = pn_str("Fn"); pn_bool(pn_eq(_l2243, _r2243)); }))) {
      pn_set(pv_s, pn_str("_mangled"), pn_get(pv_local_fns, pn_get(pv_s, pn_str("name"))));
      pn_set(pv_s, pn_str("_fn_map"), pv_mod_fn_map);
      (void)(pn_list_push(pv_fn_nodes, pv_s));
    } else {
      if (pn_truthy(({ PVal _a2244 = ({ PVal _a2245 = pv_is_entry; pn_truthy(_a2245) ? (({ PVal _l2246 = pn_get(pv_s, pn_str("k")); PVal _r2246 = pn_str("Import"); pn_bool(!pn_eq(_l2246, _r2246)); })) : _a2245; }); pn_truthy(_a2244) ? (({ PVal _l2247 = pn_get(pv_s, pn_str("k")); PVal _r2247 = pn_str("Struct"); pn_bool(!pn_eq(_l2247, _r2247)); })) : _a2244; }))) {
        pn_set(pv_s, pn_str("_fn_map"), pv_mod_fn_map);
        (void)(pn_list_push(pv_main_stmts, pv_s));
      } else {
        if (pn_truthy(({ PVal _a2248 = pn_bool(!pn_truthy(pv_is_entry)); pn_truthy(_a2248) ? (({ PVal _l2249 = pn_get(pv_s, pn_str("k")); PVal _r2249 = pn_str("Let"); pn_bool(pn_eq(_l2249, _r2249)); })) : _a2248; }))) {
          pn_set(pv_s, pn_str("_fn_map"), pv_mod_fn_map);
          (void)(pn_list_push(pv_main_stmts, pv_s));
        }
      }
    }
    pv_i = ({ PVal _l2250 = pv_i; PVal _r2250 = pn_int(1LL); pn_add(_l2250, _r2250); });
  }
  return pn_null();
}

static PVal pf_m8_emit_full_expr(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l2251 = pv_k; PVal _r2251 = pn_str("Null"); pn_bool(pn_eq(_l2251, _r2251)); }))) {
    return pn_str("pn_null()");
  }
  if (pn_truthy(({ PVal _l2252 = pv_k; PVal _r2252 = pn_str("Bool"); pn_bool(pn_eq(_l2252, _r2252)); }))) {
    if (pn_truthy(pn_get(pv_e, pn_str("v")))) {
      return pn_str("pn_bool(1)");
    }
    return pn_str("pn_bool(0)");
  }
  if (pn_truthy(({ PVal _l2253 = pv_k; PVal _r2253 = pn_str("Int"); pn_bool(pn_eq(_l2253, _r2253)); }))) {
    return ({ PVal _l2254 = ({ PVal _l2255 = pn_str("pn_int("); PVal _r2255 = pn_to_str(pn_get(pv_e, pn_str("v"))); pn_add(_l2255, _r2255); }); PVal _r2254 = pn_str("LL)"); pn_add(_l2254, _r2254); });
  }
  if (pn_truthy(({ PVal _l2256 = pv_k; PVal _r2256 = pn_str("Float"); pn_bool(pn_eq(_l2256, _r2256)); }))) {
    return ({ PVal _l2257 = ({ PVal _l2258 = pn_str("pn_float("); PVal _r2258 = pn_to_str(pn_get(pv_e, pn_str("v"))); pn_add(_l2258, _r2258); }); PVal _r2257 = pn_str(")"); pn_add(_l2257, _r2257); });
  }
  if (pn_truthy(({ PVal _l2259 = pv_k; PVal _r2259 = pn_str("Str"); pn_bool(pn_eq(_l2259, _r2259)); }))) {
    PVal pv_sv = pn_get(pv_e, pn_str("v"));
    PVal pv_sbytes = pn_utf8_bytes(pv_sv);
    if (pn_truthy(({ PVal _l2260 = pn_len(pv_sbytes); PVal _r2260 = pn_int(0LL); pn_bool(pn_eq(_l2260, _r2260)); }))) {
      return pn_str("pn_str(\"\")");
    }
    PVal pv_has_nul = pn_bool(0);
    PVal pv_bi = pn_int(0LL);
    while (pn_truthy(({ PVal _l2261 = pv_bi; PVal _r2261 = pn_len(pv_sbytes); pn_bool(pn_cmp(_l2261, _r2261) < 0); }))) {
      if (pn_truthy(({ PVal _l2262 = pn_get(pv_sbytes, pv_bi); PVal _r2262 = pn_int(0LL); pn_bool(pn_eq(_l2262, _r2262)); }))) {
        pv_has_nul = pn_bool(1);
        break;
      }
      pv_bi = ({ PVal _l2263 = pv_bi; PVal _r2263 = pn_int(1LL); pn_add(_l2263, _r2263); });
    }
    if (pn_truthy(pv_has_nul)) {
      return ({ PVal _l2264 = ({ PVal _l2265 = ({ PVal _l2266 = ({ PVal _l2267 = pn_str("pn_str_n(\""); PVal _r2267 = pf_m8_c_str_escape(pv_sv); pn_add(_l2267, _r2267); }); PVal _r2266 = pn_str("\", "); pn_add(_l2266, _r2266); }); PVal _r2265 = pn_to_str(pn_len(pv_sbytes)); pn_add(_l2265, _r2265); }); PVal _r2264 = pn_str(")"); pn_add(_l2264, _r2264); });
    }
    return ({ PVal _l2268 = ({ PVal _l2269 = pn_str("pn_str(\""); PVal _r2269 = pf_m8_c_str_escape(pv_sv); pn_add(_l2269, _r2269); }); PVal _r2268 = pn_str("\")"); pn_add(_l2268, _r2268); });
  }
  if (pn_truthy(({ PVal _l2270 = pv_k; PVal _r2270 = pn_str("Ident"); pn_bool(pn_eq(_l2270, _r2270)); }))) {
    return pf_m8_c_var(pn_get(pv_e, pn_str("name")));
  }
  if (pn_truthy(({ PVal _l2271 = pv_k; PVal _r2271 = pn_str("Array"); pn_bool(pn_eq(_l2271, _r2271)); }))) {
    PVal pv_items = pn_get(pv_e, pn_str("items"));
    if (pn_truthy(({ PVal _l2272 = pn_len(pv_items); PVal _r2272 = pn_int(0LL); pn_bool(pn_eq(_l2272, _r2272)); }))) {
      return pn_str("pn_list_new()");
    }
    PVal pv_t = pf_m8_next_tmp(pv_state);
    PVal pv_s = ({ PVal _l2273 = ({ PVal _l2274 = pn_str("({ PVal _l"); PVal _r2274 = pv_t; pn_add(_l2274, _r2274); }); PVal _r2273 = pn_str(" = pn_list_new(); "); pn_add(_l2273, _r2273); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2275 = pv_i; PVal _r2275 = pn_len(pv_items); pn_bool(pn_cmp(_l2275, _r2275) < 0); }))) {
      pv_s = ({ PVal _l2276 = ({ PVal _l2277 = ({ PVal _l2278 = ({ PVal _l2279 = ({ PVal _l2280 = pv_s; PVal _r2280 = pn_str("pn_list_push(_l"); pn_add(_l2280, _r2280); }); PVal _r2279 = pv_t; pn_add(_l2279, _r2279); }); PVal _r2278 = pn_str(", "); pn_add(_l2278, _r2278); }); PVal _r2277 = pf_m8_emit_full_expr(pv_state, pn_get(pv_items, pv_i)); pn_add(_l2277, _r2277); }); PVal _r2276 = pn_str("); "); pn_add(_l2276, _r2276); });
      pv_i = ({ PVal _l2281 = pv_i; PVal _r2281 = pn_int(1LL); pn_add(_l2281, _r2281); });
    }
    return ({ PVal _l2282 = ({ PVal _l2283 = ({ PVal _l2284 = pv_s; PVal _r2284 = pn_str("_l"); pn_add(_l2284, _r2284); }); PVal _r2283 = pv_t; pn_add(_l2283, _r2283); }); PVal _r2282 = pn_str("; })"); pn_add(_l2282, _r2282); });
  }
  if (pn_truthy(({ PVal _l2285 = pv_k; PVal _r2285 = pn_str("Dict"); pn_bool(pn_eq(_l2285, _r2285)); }))) {
    PVal pv_entries = pn_get(pv_e, pn_str("entries"));
    if (pn_truthy(({ PVal _l2286 = pn_len(pv_entries); PVal _r2286 = pn_int(0LL); pn_bool(pn_eq(_l2286, _r2286)); }))) {
      return pn_str("pn_dict_new()");
    }
    PVal pv_t = pf_m8_next_tmp(pv_state);
    PVal pv_s = ({ PVal _l2287 = ({ PVal _l2288 = pn_str("({ PVal _d"); PVal _r2288 = pv_t; pn_add(_l2288, _r2288); }); PVal _r2287 = pn_str(" = pn_dict_new(); "); pn_add(_l2287, _r2287); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2289 = pv_i; PVal _r2289 = pn_len(pv_entries); pn_bool(pn_cmp(_l2289, _r2289) < 0); }))) {
      PVal pv_pair = pn_get(pv_entries, pv_i);
      pv_s = ({ PVal _l2290 = ({ PVal _l2291 = ({ PVal _l2292 = ({ PVal _l2293 = ({ PVal _l2294 = ({ PVal _l2295 = ({ PVal _l2296 = pv_s; PVal _r2296 = pn_str("pn_dict_set(_d"); pn_add(_l2296, _r2296); }); PVal _r2295 = pv_t; pn_add(_l2295, _r2295); }); PVal _r2294 = pn_str(", "); pn_add(_l2294, _r2294); }); PVal _r2293 = pf_m8_emit_full_expr(pv_state, pn_get(pv_pair, pn_int(0LL))); pn_add(_l2293, _r2293); }); PVal _r2292 = pn_str(", "); pn_add(_l2292, _r2292); }); PVal _r2291 = pf_m8_emit_full_expr(pv_state, pn_get(pv_pair, pn_int(1LL))); pn_add(_l2291, _r2291); }); PVal _r2290 = pn_str("); "); pn_add(_l2290, _r2290); });
      pv_i = ({ PVal _l2297 = pv_i; PVal _r2297 = pn_int(1LL); pn_add(_l2297, _r2297); });
    }
    return ({ PVal _l2298 = ({ PVal _l2299 = ({ PVal _l2300 = pv_s; PVal _r2300 = pn_str("_d"); pn_add(_l2300, _r2300); }); PVal _r2299 = pv_t; pn_add(_l2299, _r2299); }); PVal _r2298 = pn_str("; })"); pn_add(_l2298, _r2298); });
  }
  if (pn_truthy(({ PVal _l2301 = pv_k; PVal _r2301 = pn_str("Un"); pn_bool(pn_eq(_l2301, _r2301)); }))) {
    PVal pv_inner = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l2302 = pn_get(pv_e, pn_str("op")); PVal _r2302 = pn_str("not"); pn_bool(pn_eq(_l2302, _r2302)); }))) {
      return ({ PVal _l2303 = ({ PVal _l2304 = pn_str("pn_bool(!pn_truthy("); PVal _r2304 = pv_inner; pn_add(_l2304, _r2304); }); PVal _r2303 = pn_str("))"); pn_add(_l2303, _r2303); });
    }
    return ({ PVal _l2305 = ({ PVal _l2306 = pn_str("pn_neg("); PVal _r2306 = pv_inner; pn_add(_l2306, _r2306); }); PVal _r2305 = pn_str(")"); pn_add(_l2305, _r2305); });
  }
  if (pn_truthy(({ PVal _l2307 = pv_k; PVal _r2307 = pn_str("Bin"); pn_bool(pn_eq(_l2307, _r2307)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _l2308 = pv_op; PVal _r2308 = pn_str("and"); pn_bool(pn_eq(_l2308, _r2308)); }))) {
      PVal pv_t = pf_m8_next_tmp(pv_state);
      PVal pv_lv = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("l")));
      PVal pv_rv = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("r")));
      return ({ PVal _l2309 = ({ PVal _l2310 = ({ PVal _l2311 = ({ PVal _l2312 = ({ PVal _l2313 = ({ PVal _l2314 = ({ PVal _l2315 = ({ PVal _l2316 = ({ PVal _l2317 = ({ PVal _l2318 = pn_str("({ PVal _a"); PVal _r2318 = pv_t; pn_add(_l2318, _r2318); }); PVal _r2317 = pn_str(" = "); pn_add(_l2317, _r2317); }); PVal _r2316 = pv_lv; pn_add(_l2316, _r2316); }); PVal _r2315 = pn_str("; pn_truthy(_a"); pn_add(_l2315, _r2315); }); PVal _r2314 = pv_t; pn_add(_l2314, _r2314); }); PVal _r2313 = pn_str(") ? ("); pn_add(_l2313, _r2313); }); PVal _r2312 = pv_rv; pn_add(_l2312, _r2312); }); PVal _r2311 = pn_str(") : _a"); pn_add(_l2311, _r2311); }); PVal _r2310 = pv_t; pn_add(_l2310, _r2310); }); PVal _r2309 = pn_str("; })"); pn_add(_l2309, _r2309); });
    }
    if (pn_truthy(({ PVal _l2319 = pv_op; PVal _r2319 = pn_str("or"); pn_bool(pn_eq(_l2319, _r2319)); }))) {
      PVal pv_t = pf_m8_next_tmp(pv_state);
      PVal pv_lv = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("l")));
      PVal pv_rv = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("r")));
      return ({ PVal _l2320 = ({ PVal _l2321 = ({ PVal _l2322 = ({ PVal _l2323 = ({ PVal _l2324 = ({ PVal _l2325 = ({ PVal _l2326 = ({ PVal _l2327 = ({ PVal _l2328 = ({ PVal _l2329 = pn_str("({ PVal _o"); PVal _r2329 = pv_t; pn_add(_l2329, _r2329); }); PVal _r2328 = pn_str(" = "); pn_add(_l2328, _r2328); }); PVal _r2327 = pv_lv; pn_add(_l2327, _r2327); }); PVal _r2326 = pn_str("; pn_truthy(_o"); pn_add(_l2326, _r2326); }); PVal _r2325 = pv_t; pn_add(_l2325, _r2325); }); PVal _r2324 = pn_str(") ? _o"); pn_add(_l2324, _r2324); }); PVal _r2323 = pv_t; pn_add(_l2323, _r2323); }); PVal _r2322 = pn_str(" : ("); pn_add(_l2322, _r2322); }); PVal _r2321 = pv_rv; pn_add(_l2321, _r2321); }); PVal _r2320 = pn_str("); })"); pn_add(_l2320, _r2320); });
    }
    PVal pv_t = pf_m8_next_tmp(pv_state);
    PVal pv_lc = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rc = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("r")));
    PVal pv_wrap = ({ PVal _l2330 = ({ PVal _l2331 = ({ PVal _l2332 = ({ PVal _l2333 = ({ PVal _l2334 = ({ PVal _l2335 = ({ PVal _l2336 = ({ PVal _l2337 = pn_str("({ PVal _l"); PVal _r2337 = pv_t; pn_add(_l2337, _r2337); }); PVal _r2336 = pn_str(" = "); pn_add(_l2336, _r2336); }); PVal _r2335 = pv_lc; pn_add(_l2335, _r2335); }); PVal _r2334 = pn_str("; PVal _r"); pn_add(_l2334, _r2334); }); PVal _r2333 = pv_t; pn_add(_l2333, _r2333); }); PVal _r2332 = pn_str(" = "); pn_add(_l2332, _r2332); }); PVal _r2331 = pv_rc; pn_add(_l2331, _r2331); }); PVal _r2330 = pn_str("; "); pn_add(_l2330, _r2330); });
    PVal pv_lv = ({ PVal _l2338 = pn_str("_l"); PVal _r2338 = pv_t; pn_add(_l2338, _r2338); });
    PVal pv_rv = ({ PVal _l2339 = pn_str("_r"); PVal _r2339 = pv_t; pn_add(_l2339, _r2339); });
    if (pn_truthy(({ PVal _l2340 = pv_op; PVal _r2340 = pn_str("+"); pn_bool(pn_eq(_l2340, _r2340)); }))) {
      return ({ PVal _l2341 = ({ PVal _l2342 = ({ PVal _l2343 = ({ PVal _l2344 = ({ PVal _l2345 = pv_wrap; PVal _r2345 = pn_str("pn_add("); pn_add(_l2345, _r2345); }); PVal _r2344 = pv_lv; pn_add(_l2344, _r2344); }); PVal _r2343 = pn_str(", "); pn_add(_l2343, _r2343); }); PVal _r2342 = pv_rv; pn_add(_l2342, _r2342); }); PVal _r2341 = pn_str("); })"); pn_add(_l2341, _r2341); });
    }
    if (pn_truthy(({ PVal _l2346 = pv_op; PVal _r2346 = pn_str("-"); pn_bool(pn_eq(_l2346, _r2346)); }))) {
      return ({ PVal _l2347 = ({ PVal _l2348 = ({ PVal _l2349 = ({ PVal _l2350 = ({ PVal _l2351 = pv_wrap; PVal _r2351 = pn_str("pn_sub("); pn_add(_l2351, _r2351); }); PVal _r2350 = pv_lv; pn_add(_l2350, _r2350); }); PVal _r2349 = pn_str(", "); pn_add(_l2349, _r2349); }); PVal _r2348 = pv_rv; pn_add(_l2348, _r2348); }); PVal _r2347 = pn_str("); })"); pn_add(_l2347, _r2347); });
    }
    if (pn_truthy(({ PVal _l2352 = pv_op; PVal _r2352 = pn_str("*"); pn_bool(pn_eq(_l2352, _r2352)); }))) {
      return ({ PVal _l2353 = ({ PVal _l2354 = ({ PVal _l2355 = ({ PVal _l2356 = ({ PVal _l2357 = pv_wrap; PVal _r2357 = pn_str("pn_mul("); pn_add(_l2357, _r2357); }); PVal _r2356 = pv_lv; pn_add(_l2356, _r2356); }); PVal _r2355 = pn_str(", "); pn_add(_l2355, _r2355); }); PVal _r2354 = pv_rv; pn_add(_l2354, _r2354); }); PVal _r2353 = pn_str("); })"); pn_add(_l2353, _r2353); });
    }
    if (pn_truthy(({ PVal _l2358 = pv_op; PVal _r2358 = pn_str("/"); pn_bool(pn_eq(_l2358, _r2358)); }))) {
      return ({ PVal _l2359 = ({ PVal _l2360 = ({ PVal _l2361 = ({ PVal _l2362 = ({ PVal _l2363 = pv_wrap; PVal _r2363 = pn_str("pn_div("); pn_add(_l2363, _r2363); }); PVal _r2362 = pv_lv; pn_add(_l2362, _r2362); }); PVal _r2361 = pn_str(", "); pn_add(_l2361, _r2361); }); PVal _r2360 = pv_rv; pn_add(_l2360, _r2360); }); PVal _r2359 = pn_str("); })"); pn_add(_l2359, _r2359); });
    }
    if (pn_truthy(({ PVal _l2364 = pv_op; PVal _r2364 = pn_str("div"); pn_bool(pn_eq(_l2364, _r2364)); }))) {
      return ({ PVal _l2365 = ({ PVal _l2366 = ({ PVal _l2367 = ({ PVal _l2368 = ({ PVal _l2369 = pv_wrap; PVal _r2369 = pn_str("pn_fdiv("); pn_add(_l2369, _r2369); }); PVal _r2368 = pv_lv; pn_add(_l2368, _r2368); }); PVal _r2367 = pn_str(", "); pn_add(_l2367, _r2367); }); PVal _r2366 = pv_rv; pn_add(_l2366, _r2366); }); PVal _r2365 = pn_str("); })"); pn_add(_l2365, _r2365); });
    }
    if (pn_truthy(({ PVal _l2370 = pv_op; PVal _r2370 = pn_str("%"); pn_bool(pn_eq(_l2370, _r2370)); }))) {
      return ({ PVal _l2371 = ({ PVal _l2372 = ({ PVal _l2373 = ({ PVal _l2374 = ({ PVal _l2375 = pv_wrap; PVal _r2375 = pn_str("pn_mod("); pn_add(_l2375, _r2375); }); PVal _r2374 = pv_lv; pn_add(_l2374, _r2374); }); PVal _r2373 = pn_str(", "); pn_add(_l2373, _r2373); }); PVal _r2372 = pv_rv; pn_add(_l2372, _r2372); }); PVal _r2371 = pn_str("); })"); pn_add(_l2371, _r2371); });
    }
    if (pn_truthy(({ PVal _l2376 = pv_op; PVal _r2376 = pn_str("=="); pn_bool(pn_eq(_l2376, _r2376)); }))) {
      return ({ PVal _l2377 = ({ PVal _l2378 = ({ PVal _l2379 = ({ PVal _l2380 = ({ PVal _l2381 = pv_wrap; PVal _r2381 = pn_str("pn_bool(pn_eq("); pn_add(_l2381, _r2381); }); PVal _r2380 = pv_lv; pn_add(_l2380, _r2380); }); PVal _r2379 = pn_str(", "); pn_add(_l2379, _r2379); }); PVal _r2378 = pv_rv; pn_add(_l2378, _r2378); }); PVal _r2377 = pn_str(")); })"); pn_add(_l2377, _r2377); });
    }
    if (pn_truthy(({ PVal _l2382 = pv_op; PVal _r2382 = pn_str("!="); pn_bool(pn_eq(_l2382, _r2382)); }))) {
      return ({ PVal _l2383 = ({ PVal _l2384 = ({ PVal _l2385 = ({ PVal _l2386 = ({ PVal _l2387 = pv_wrap; PVal _r2387 = pn_str("pn_bool(!pn_eq("); pn_add(_l2387, _r2387); }); PVal _r2386 = pv_lv; pn_add(_l2386, _r2386); }); PVal _r2385 = pn_str(", "); pn_add(_l2385, _r2385); }); PVal _r2384 = pv_rv; pn_add(_l2384, _r2384); }); PVal _r2383 = pn_str(")); })"); pn_add(_l2383, _r2383); });
    }
    if (pn_truthy(({ PVal _l2388 = pv_op; PVal _r2388 = pn_str("<"); pn_bool(pn_eq(_l2388, _r2388)); }))) {
      return ({ PVal _l2389 = ({ PVal _l2390 = ({ PVal _l2391 = ({ PVal _l2392 = ({ PVal _l2393 = pv_wrap; PVal _r2393 = pn_str("pn_bool(pn_cmp("); pn_add(_l2393, _r2393); }); PVal _r2392 = pv_lv; pn_add(_l2392, _r2392); }); PVal _r2391 = pn_str(", "); pn_add(_l2391, _r2391); }); PVal _r2390 = pv_rv; pn_add(_l2390, _r2390); }); PVal _r2389 = pn_str(") < 0); })"); pn_add(_l2389, _r2389); });
    }
    if (pn_truthy(({ PVal _l2394 = pv_op; PVal _r2394 = pn_str("<="); pn_bool(pn_eq(_l2394, _r2394)); }))) {
      return ({ PVal _l2395 = ({ PVal _l2396 = ({ PVal _l2397 = ({ PVal _l2398 = ({ PVal _l2399 = pv_wrap; PVal _r2399 = pn_str("pn_bool(pn_cmp("); pn_add(_l2399, _r2399); }); PVal _r2398 = pv_lv; pn_add(_l2398, _r2398); }); PVal _r2397 = pn_str(", "); pn_add(_l2397, _r2397); }); PVal _r2396 = pv_rv; pn_add(_l2396, _r2396); }); PVal _r2395 = pn_str(") <= 0); })"); pn_add(_l2395, _r2395); });
    }
    if (pn_truthy(({ PVal _l2400 = pv_op; PVal _r2400 = pn_str(">"); pn_bool(pn_eq(_l2400, _r2400)); }))) {
      return ({ PVal _l2401 = ({ PVal _l2402 = ({ PVal _l2403 = ({ PVal _l2404 = ({ PVal _l2405 = pv_wrap; PVal _r2405 = pn_str("pn_bool(pn_cmp("); pn_add(_l2405, _r2405); }); PVal _r2404 = pv_lv; pn_add(_l2404, _r2404); }); PVal _r2403 = pn_str(", "); pn_add(_l2403, _r2403); }); PVal _r2402 = pv_rv; pn_add(_l2402, _r2402); }); PVal _r2401 = pn_str(") > 0); })"); pn_add(_l2401, _r2401); });
    }
    if (pn_truthy(({ PVal _l2406 = pv_op; PVal _r2406 = pn_str(">="); pn_bool(pn_eq(_l2406, _r2406)); }))) {
      return ({ PVal _l2407 = ({ PVal _l2408 = ({ PVal _l2409 = ({ PVal _l2410 = ({ PVal _l2411 = pv_wrap; PVal _r2411 = pn_str("pn_bool(pn_cmp("); pn_add(_l2411, _r2411); }); PVal _r2410 = pv_lv; pn_add(_l2410, _r2410); }); PVal _r2409 = pn_str(", "); pn_add(_l2409, _r2409); }); PVal _r2408 = pv_rv; pn_add(_l2408, _r2408); }); PVal _r2407 = pn_str(") >= 0); })"); pn_add(_l2407, _r2407); });
    }
    if (pn_truthy(({ PVal _l2412 = pv_op; PVal _r2412 = pn_str("in"); pn_bool(pn_eq(_l2412, _r2412)); }))) {
      return ({ PVal _l2413 = ({ PVal _l2414 = ({ PVal _l2415 = ({ PVal _l2416 = ({ PVal _l2417 = pv_wrap; PVal _r2417 = pn_str("pn_dict_has("); pn_add(_l2417, _r2417); }); PVal _r2416 = pv_rv; pn_add(_l2416, _r2416); }); PVal _r2415 = pn_str(", "); pn_add(_l2415, _r2415); }); PVal _r2414 = pv_lv; pn_add(_l2414, _r2414); }); PVal _r2413 = pn_str("); })"); pn_add(_l2413, _r2413); });
    }
    if (pn_truthy(({ PVal _l2418 = pv_op; PVal _r2418 = pn_str("not_in"); pn_bool(pn_eq(_l2418, _r2418)); }))) {
      return ({ PVal _l2419 = ({ PVal _l2420 = ({ PVal _l2421 = ({ PVal _l2422 = ({ PVal _l2423 = pv_wrap; PVal _r2423 = pn_str("pn_bool(!pn_truthy(pn_dict_has("); pn_add(_l2423, _r2423); }); PVal _r2422 = pv_rv; pn_add(_l2422, _r2422); }); PVal _r2421 = pn_str(", "); pn_add(_l2421, _r2421); }); PVal _r2420 = pv_lv; pn_add(_l2420, _r2420); }); PVal _r2419 = pn_str("))); })"); pn_add(_l2419, _r2419); });
    }
  }
  if (pn_truthy(({ PVal _l2424 = pv_k; PVal _r2424 = pn_str("Index"); pn_bool(pn_eq(_l2424, _r2424)); }))) {
    return ({ PVal _l2425 = ({ PVal _l2426 = ({ PVal _l2427 = ({ PVal _l2428 = pn_str("pn_get("); PVal _r2428 = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l2428, _r2428); }); PVal _r2427 = pn_str(", "); pn_add(_l2427, _r2427); }); PVal _r2426 = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("idx"))); pn_add(_l2426, _r2426); }); PVal _r2425 = pn_str(")"); pn_add(_l2425, _r2425); });
  }
  if (pn_truthy(({ PVal _l2429 = pv_k; PVal _r2429 = pn_str("Slice"); pn_bool(pn_eq(_l2429, _r2429)); }))) {
    PVal pv_sc = pn_str("pn_null()");
    if (pn_truthy(({ PVal _l2430 = pn_get(pv_e, pn_str("start")); PVal _r2430 = pn_null(); pn_bool(!pn_eq(_l2430, _r2430)); }))) {
      pv_sc = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("start")));
    }
    PVal pv_ec = pn_str("pn_null()");
    if (pn_truthy(({ PVal _l2431 = pn_get(pv_e, pn_str("end")); PVal _r2431 = pn_null(); pn_bool(!pn_eq(_l2431, _r2431)); }))) {
      pv_ec = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("end")));
    }
    PVal pv_stc = pn_str("pn_null()");
    if (pn_truthy(({ PVal _a2432 = pn_dict_has(pv_e, pn_str("step")); pn_truthy(_a2432) ? (({ PVal _l2433 = pn_get(pv_e, pn_str("step")); PVal _r2433 = pn_null(); pn_bool(!pn_eq(_l2433, _r2433)); })) : _a2432; }))) {
      pv_stc = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("step")));
    }
    return ({ PVal _l2434 = ({ PVal _l2435 = ({ PVal _l2436 = ({ PVal _l2437 = ({ PVal _l2438 = ({ PVal _l2439 = ({ PVal _l2440 = ({ PVal _l2441 = pn_str("pn_slice("); PVal _r2441 = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l2441, _r2441); }); PVal _r2440 = pn_str(", "); pn_add(_l2440, _r2440); }); PVal _r2439 = pv_sc; pn_add(_l2439, _r2439); }); PVal _r2438 = pn_str(", "); pn_add(_l2438, _r2438); }); PVal _r2437 = pv_ec; pn_add(_l2437, _r2437); }); PVal _r2436 = pn_str(", "); pn_add(_l2436, _r2436); }); PVal _r2435 = pv_stc; pn_add(_l2435, _r2435); }); PVal _r2434 = pn_str(")"); pn_add(_l2434, _r2434); });
  }
  if (pn_truthy(({ PVal _l2442 = pv_k; PVal _r2442 = pn_str("Field"); pn_bool(pn_eq(_l2442, _r2442)); }))) {
    return ({ PVal _l2443 = ({ PVal _l2444 = ({ PVal _l2445 = ({ PVal _l2446 = pn_str("pn_dict_get("); PVal _r2446 = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l2446, _r2446); }); PVal _r2445 = pn_str(", pn_str(\""); pn_add(_l2445, _r2445); }); PVal _r2444 = pf_m8_c_str_escape(pn_get(pv_e, pn_str("name"))); pn_add(_l2444, _r2444); }); PVal _r2443 = pn_str("\"))"); pn_add(_l2443, _r2443); });
  }
  if (pn_truthy(({ PVal _l2447 = pv_k; PVal _r2447 = pn_str("Method"); pn_bool(pn_eq(_l2447, _r2447)); }))) {
    PVal pv_obj = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("obj")));
    PVal pv_name = pn_get(pv_e, pn_str("name"));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    if (pn_truthy(({ PVal _l2448 = pv_name; PVal _r2448 = pn_str("push"); pn_bool(pn_eq(_l2448, _r2448)); }))) {
      return ({ PVal _l2449 = ({ PVal _l2450 = ({ PVal _l2451 = ({ PVal _l2452 = pn_str("pn_list_push("); PVal _r2452 = pv_obj; pn_add(_l2452, _r2452); }); PVal _r2451 = pn_str(", "); pn_add(_l2451, _r2451); }); PVal _r2450 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2450, _r2450); }); PVal _r2449 = pn_str(")"); pn_add(_l2449, _r2449); });
    }
    if (pn_truthy(({ PVal _l2453 = pv_name; PVal _r2453 = pn_str("pop"); pn_bool(pn_eq(_l2453, _r2453)); }))) {
      return ({ PVal _l2454 = ({ PVal _l2455 = pn_str("pn_list_pop("); PVal _r2455 = pv_obj; pn_add(_l2455, _r2455); }); PVal _r2454 = pn_str(")"); pn_add(_l2454, _r2454); });
    }
    if (pn_truthy(({ PVal _l2456 = pv_name; PVal _r2456 = pn_str("len"); pn_bool(pn_eq(_l2456, _r2456)); }))) {
      return ({ PVal _l2457 = ({ PVal _l2458 = pn_str("pn_len("); PVal _r2458 = pv_obj; pn_add(_l2458, _r2458); }); PVal _r2457 = pn_str(")"); pn_add(_l2457, _r2457); });
    }
    if (pn_truthy(({ PVal _l2459 = pv_name; PVal _r2459 = pn_str("has"); pn_bool(pn_eq(_l2459, _r2459)); }))) {
      return ({ PVal _l2460 = ({ PVal _l2461 = ({ PVal _l2462 = ({ PVal _l2463 = pn_str("pn_dict_has("); PVal _r2463 = pv_obj; pn_add(_l2463, _r2463); }); PVal _r2462 = pn_str(", "); pn_add(_l2462, _r2462); }); PVal _r2461 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2461, _r2461); }); PVal _r2460 = pn_str(")"); pn_add(_l2460, _r2460); });
    }
    if (pn_truthy(({ PVal _l2464 = pv_name; PVal _r2464 = pn_str("split"); pn_bool(pn_eq(_l2464, _r2464)); }))) {
      if (pn_truthy(({ PVal _l2465 = pn_len(pv_args); PVal _r2465 = pn_int(0LL); pn_bool(pn_eq(_l2465, _r2465)); }))) {
        return ({ PVal _l2466 = ({ PVal _l2467 = pn_str("pn_split("); PVal _r2467 = pv_obj; pn_add(_l2467, _r2467); }); PVal _r2466 = pn_str(", pn_str(\" \"))"); pn_add(_l2466, _r2466); });
      }
      return ({ PVal _l2468 = ({ PVal _l2469 = ({ PVal _l2470 = ({ PVal _l2471 = pn_str("pn_split("); PVal _r2471 = pv_obj; pn_add(_l2471, _r2471); }); PVal _r2470 = pn_str(", "); pn_add(_l2470, _r2470); }); PVal _r2469 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2469, _r2469); }); PVal _r2468 = pn_str(")"); pn_add(_l2468, _r2468); });
    }
    if (pn_truthy(({ PVal _l2472 = pv_name; PVal _r2472 = pn_str("join"); pn_bool(pn_eq(_l2472, _r2472)); }))) {
      if (pn_truthy(({ PVal _l2473 = pn_len(pv_args); PVal _r2473 = pn_int(0LL); pn_bool(pn_eq(_l2473, _r2473)); }))) {
        return ({ PVal _l2474 = ({ PVal _l2475 = pn_str("pn_join("); PVal _r2475 = pv_obj; pn_add(_l2475, _r2475); }); PVal _r2474 = pn_str(", pn_str(\" \"))"); pn_add(_l2474, _r2474); });
      }
      return ({ PVal _l2476 = ({ PVal _l2477 = ({ PVal _l2478 = ({ PVal _l2479 = pn_str("pn_join("); PVal _r2479 = pv_obj; pn_add(_l2479, _r2479); }); PVal _r2478 = pn_str(", "); pn_add(_l2478, _r2478); }); PVal _r2477 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2477, _r2477); }); PVal _r2476 = pn_str(")"); pn_add(_l2476, _r2476); });
    }
    if (pn_truthy(({ PVal _l2480 = pv_name; PVal _r2480 = pn_str("trim"); pn_bool(pn_eq(_l2480, _r2480)); }))) {
      return ({ PVal _l2481 = ({ PVal _l2482 = pn_str("pn_trim("); PVal _r2482 = pv_obj; pn_add(_l2482, _r2482); }); PVal _r2481 = pn_str(")"); pn_add(_l2481, _r2481); });
    }
    if (pn_truthy(({ PVal _l2483 = pv_name; PVal _r2483 = pn_str("lower"); pn_bool(pn_eq(_l2483, _r2483)); }))) {
      return ({ PVal _l2484 = ({ PVal _l2485 = pn_str("pn_lower("); PVal _r2485 = pv_obj; pn_add(_l2485, _r2485); }); PVal _r2484 = pn_str(")"); pn_add(_l2484, _r2484); });
    }
    if (pn_truthy(({ PVal _l2486 = pv_name; PVal _r2486 = pn_str("upper"); pn_bool(pn_eq(_l2486, _r2486)); }))) {
      return ({ PVal _l2487 = ({ PVal _l2488 = pn_str("pn_upper("); PVal _r2488 = pv_obj; pn_add(_l2488, _r2488); }); PVal _r2487 = pn_str(")"); pn_add(_l2487, _r2487); });
    }
    if (pn_truthy(({ PVal _l2489 = pv_name; PVal _r2489 = pn_str("replace"); pn_bool(pn_eq(_l2489, _r2489)); }))) {
      return ({ PVal _l2490 = ({ PVal _l2491 = ({ PVal _l2492 = ({ PVal _l2493 = ({ PVal _l2494 = ({ PVal _l2495 = pn_str("pn_replace("); PVal _r2495 = pv_obj; pn_add(_l2495, _r2495); }); PVal _r2494 = pn_str(", "); pn_add(_l2494, _r2494); }); PVal _r2493 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2493, _r2493); }); PVal _r2492 = pn_str(", "); pn_add(_l2492, _r2492); }); PVal _r2491 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(1LL))); pn_add(_l2491, _r2491); }); PVal _r2490 = pn_str(")"); pn_add(_l2490, _r2490); });
    }
    if (pn_truthy(({ PVal _l2496 = pv_name; PVal _r2496 = pn_str("index_of"); pn_bool(pn_eq(_l2496, _r2496)); }))) {
      return ({ PVal _l2497 = ({ PVal _l2498 = ({ PVal _l2499 = ({ PVal _l2500 = pn_str("pn_index_of("); PVal _r2500 = pv_obj; pn_add(_l2500, _r2500); }); PVal _r2499 = pn_str(", "); pn_add(_l2499, _r2499); }); PVal _r2498 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2498, _r2498); }); PVal _r2497 = pn_str(")"); pn_add(_l2497, _r2497); });
    }
    if (pn_truthy(({ PVal _l2501 = pv_name; PVal _r2501 = pn_str("starts_with"); pn_bool(pn_eq(_l2501, _r2501)); }))) {
      return ({ PVal _l2502 = ({ PVal _l2503 = ({ PVal _l2504 = ({ PVal _l2505 = pn_str("pn_starts_with("); PVal _r2505 = pv_obj; pn_add(_l2505, _r2505); }); PVal _r2504 = pn_str(", "); pn_add(_l2504, _r2504); }); PVal _r2503 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2503, _r2503); }); PVal _r2502 = pn_str(")"); pn_add(_l2502, _r2502); });
    }
    if (pn_truthy(({ PVal _l2506 = pv_name; PVal _r2506 = pn_str("ends_with"); pn_bool(pn_eq(_l2506, _r2506)); }))) {
      return ({ PVal _l2507 = ({ PVal _l2508 = ({ PVal _l2509 = ({ PVal _l2510 = pn_str("pn_ends_with("); PVal _r2510 = pv_obj; pn_add(_l2510, _r2510); }); PVal _r2509 = pn_str(", "); pn_add(_l2509, _r2509); }); PVal _r2508 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2508, _r2508); }); PVal _r2507 = pn_str(")"); pn_add(_l2507, _r2507); });
    }
    if (pn_truthy(({ PVal _l2511 = pv_name; PVal _r2511 = pn_str("keys"); pn_bool(pn_eq(_l2511, _r2511)); }))) {
      return ({ PVal _l2512 = ({ PVal _l2513 = pn_str("pn_keys("); PVal _r2513 = pv_obj; pn_add(_l2513, _r2513); }); PVal _r2512 = pn_str(")"); pn_add(_l2512, _r2512); });
    }
    if (pn_truthy(({ PVal _l2514 = pv_name; PVal _r2514 = pn_str("values"); pn_bool(pn_eq(_l2514, _r2514)); }))) {
      return ({ PVal _l2515 = ({ PVal _l2516 = pn_str("pn_values("); PVal _r2516 = pv_obj; pn_add(_l2516, _r2516); }); PVal _r2515 = pn_str(")"); pn_add(_l2515, _r2515); });
    }
    if (pn_truthy(({ PVal _l2517 = pv_name; PVal _r2517 = pn_str("reverse"); pn_bool(pn_eq(_l2517, _r2517)); }))) {
      return ({ PVal _l2518 = ({ PVal _l2519 = pn_str("pn_reverse("); PVal _r2519 = pv_obj; pn_add(_l2519, _r2519); }); PVal _r2518 = pn_str(")"); pn_add(_l2518, _r2518); });
    }
    if (pn_truthy(({ PVal _l2520 = pv_name; PVal _r2520 = pn_str("sort"); pn_bool(pn_eq(_l2520, _r2520)); }))) {
      return ({ PVal _l2521 = ({ PVal _l2522 = pn_str("pn_sort("); PVal _r2522 = pv_obj; pn_add(_l2522, _r2522); }); PVal _r2521 = pn_str(")"); pn_add(_l2521, _r2521); });
    }
    if (pn_truthy(({ PVal _l2523 = pv_name; PVal _r2523 = pn_str("extend"); pn_bool(pn_eq(_l2523, _r2523)); }))) {
      return ({ PVal _l2524 = ({ PVal _l2525 = ({ PVal _l2526 = ({ PVal _l2527 = pn_str("pn_extend("); PVal _r2527 = pv_obj; pn_add(_l2527, _r2527); }); PVal _r2526 = pn_str(", "); pn_add(_l2526, _r2526); }); PVal _r2525 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2525, _r2525); }); PVal _r2524 = pn_str(")"); pn_add(_l2524, _r2524); });
    }
    if (pn_truthy(({ PVal _l2528 = pv_name; PVal _r2528 = pn_str("remove"); pn_bool(pn_eq(_l2528, _r2528)); }))) {
      return ({ PVal _l2529 = ({ PVal _l2530 = ({ PVal _l2531 = ({ PVal _l2532 = pn_str("pn_remove("); PVal _r2532 = pv_obj; pn_add(_l2532, _r2532); }); PVal _r2531 = pn_str(", "); pn_add(_l2531, _r2531); }); PVal _r2530 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2530, _r2530); }); PVal _r2529 = pn_str(")"); pn_add(_l2529, _r2529); });
    }
    return pn_str("pn_null()");
  }
  if (pn_truthy(({ PVal _l2533 = pv_k; PVal _r2533 = pn_str("Call"); pn_bool(pn_eq(_l2533, _r2533)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    PVal pv_ac = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2534 = pv_i; PVal _r2534 = pn_len(pv_args); pn_bool(pn_cmp(_l2534, _r2534) < 0); }))) {
      (void)(pn_list_push(pv_ac, pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pv_i))));
      pv_i = ({ PVal _l2535 = pv_i; PVal _r2535 = pn_int(1LL); pn_add(_l2535, _r2535); });
    }
    if (pn_truthy(({ PVal _l2536 = pn_get(pv_callee, pn_str("k")); PVal _r2536 = pn_str("Ident"); pn_bool(pn_eq(_l2536, _r2536)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(({ PVal _a2537 = pn_dict_has(pv_state, pn_str("aliases")); pn_truthy(_a2537) ? (pn_dict_has(pn_get(pv_state, pn_str("aliases")), pv_name)) : _a2537; }))) {
        pv_name = pn_get(pn_get(pv_state, pn_str("aliases")), pv_name);
      }
      if (pn_truthy(({ PVal _l2538 = pv_name; PVal _r2538 = pn_str("print"); pn_bool(pn_eq(_l2538, _r2538)); }))) {
        if (pn_truthy(({ PVal _l2539 = pn_len(pv_ac); PVal _r2539 = pn_int(0LL); pn_bool(pn_eq(_l2539, _r2539)); }))) {
          return pn_str("pn_print(NULL, 0)");
        }
        return ({ PVal _l2540 = ({ PVal _l2541 = ({ PVal _l2542 = ({ PVal _l2543 = pn_str("pn_print((PVal[]){"); PVal _r2543 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2543, _r2543); }); PVal _r2542 = pn_str("}, "); pn_add(_l2542, _r2542); }); PVal _r2541 = pn_to_str(pn_len(pv_ac)); pn_add(_l2541, _r2541); }); PVal _r2540 = pn_str(")"); pn_add(_l2540, _r2540); });
      }
      if (pn_truthy(({ PVal _l2544 = pv_name; PVal _r2544 = pn_str("len"); pn_bool(pn_eq(_l2544, _r2544)); }))) {
        return ({ PVal _l2545 = ({ PVal _l2546 = pn_str("pn_len("); PVal _r2546 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2546, _r2546); }); PVal _r2545 = pn_str(")"); pn_add(_l2545, _r2545); });
      }
      if (pn_truthy(({ PVal _l2547 = pv_name; PVal _r2547 = pn_str("str"); pn_bool(pn_eq(_l2547, _r2547)); }))) {
        return ({ PVal _l2548 = ({ PVal _l2549 = pn_str("pn_to_str("); PVal _r2549 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2549, _r2549); }); PVal _r2548 = pn_str(")"); pn_add(_l2548, _r2548); });
      }
      if (pn_truthy(({ PVal _l2550 = pv_name; PVal _r2550 = pn_str("int"); pn_bool(pn_eq(_l2550, _r2550)); }))) {
        if (pn_truthy(({ PVal _l2551 = pn_len(pv_ac); PVal _r2551 = pn_int(2LL); pn_bool(pn_cmp(_l2551, _r2551) >= 0); }))) {
          return ({ PVal _l2552 = ({ PVal _l2553 = ({ PVal _l2554 = ({ PVal _l2555 = pn_str("pn_to_int_base("); PVal _r2555 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2555, _r2555); }); PVal _r2554 = pn_str(", "); pn_add(_l2554, _r2554); }); PVal _r2553 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2553, _r2553); }); PVal _r2552 = pn_str(")"); pn_add(_l2552, _r2552); });
        }
        return ({ PVal _l2556 = ({ PVal _l2557 = pn_str("pn_to_int("); PVal _r2557 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2557, _r2557); }); PVal _r2556 = pn_str(")"); pn_add(_l2556, _r2556); });
      }
      if (pn_truthy(({ PVal _l2558 = pv_name; PVal _r2558 = pn_str("float"); pn_bool(pn_eq(_l2558, _r2558)); }))) {
        return ({ PVal _l2559 = ({ PVal _l2560 = pn_str("pn_to_float("); PVal _r2560 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2560, _r2560); }); PVal _r2559 = pn_str(")"); pn_add(_l2559, _r2559); });
      }
      if (pn_truthy(({ PVal _l2561 = pv_name; PVal _r2561 = pn_str("bool"); pn_bool(pn_eq(_l2561, _r2561)); }))) {
        return ({ PVal _l2562 = ({ PVal _l2563 = pn_str("pn_bool(pn_truthy("); PVal _r2563 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2563, _r2563); }); PVal _r2562 = pn_str("))"); pn_add(_l2562, _r2562); });
      }
      if (pn_truthy(({ PVal _l2564 = pv_name; PVal _r2564 = pn_str("abs"); pn_bool(pn_eq(_l2564, _r2564)); }))) {
        return ({ PVal _l2565 = ({ PVal _l2566 = pn_str("pn_abs("); PVal _r2566 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2566, _r2566); }); PVal _r2565 = pn_str(")"); pn_add(_l2565, _r2565); });
      }
      if (pn_truthy(({ PVal _l2567 = pv_name; PVal _r2567 = pn_str("min"); pn_bool(pn_eq(_l2567, _r2567)); }))) {
        return ({ PVal _l2568 = ({ PVal _l2569 = ({ PVal _l2570 = ({ PVal _l2571 = pn_str("pn_min((PVal[]){"); PVal _r2571 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2571, _r2571); }); PVal _r2570 = pn_str("}, "); pn_add(_l2570, _r2570); }); PVal _r2569 = pn_to_str(pn_len(pv_ac)); pn_add(_l2569, _r2569); }); PVal _r2568 = pn_str(")"); pn_add(_l2568, _r2568); });
      }
      if (pn_truthy(({ PVal _l2572 = pv_name; PVal _r2572 = pn_str("max"); pn_bool(pn_eq(_l2572, _r2572)); }))) {
        return ({ PVal _l2573 = ({ PVal _l2574 = ({ PVal _l2575 = ({ PVal _l2576 = pn_str("pn_max((PVal[]){"); PVal _r2576 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2576, _r2576); }); PVal _r2575 = pn_str("}, "); pn_add(_l2575, _r2575); }); PVal _r2574 = pn_to_str(pn_len(pv_ac)); pn_add(_l2574, _r2574); }); PVal _r2573 = pn_str(")"); pn_add(_l2573, _r2573); });
      }
      if (pn_truthy(({ PVal _l2577 = pv_name; PVal _r2577 = pn_str("sum"); pn_bool(pn_eq(_l2577, _r2577)); }))) {
        return ({ PVal _l2578 = ({ PVal _l2579 = pn_str("pn_sum("); PVal _r2579 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2579, _r2579); }); PVal _r2578 = pn_str(")"); pn_add(_l2578, _r2578); });
      }
      if (pn_truthy(({ PVal _l2580 = pv_name; PVal _r2580 = pn_str("type_of"); pn_bool(pn_eq(_l2580, _r2580)); }))) {
        return ({ PVal _l2581 = ({ PVal _l2582 = pn_str("pn_type_of("); PVal _r2582 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2582, _r2582); }); PVal _r2581 = pn_str(")"); pn_add(_l2581, _r2581); });
      }
      if (pn_truthy(({ PVal _l2583 = pv_name; PVal _r2583 = pn_str("ord"); pn_bool(pn_eq(_l2583, _r2583)); }))) {
        return ({ PVal _l2584 = ({ PVal _l2585 = pn_str("pn_ord("); PVal _r2585 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2585, _r2585); }); PVal _r2584 = pn_str(")"); pn_add(_l2584, _r2584); });
      }
      if (pn_truthy(({ PVal _l2586 = pv_name; PVal _r2586 = pn_str("chr"); pn_bool(pn_eq(_l2586, _r2586)); }))) {
        return ({ PVal _l2587 = ({ PVal _l2588 = pn_str("pn_chr("); PVal _r2588 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2588, _r2588); }); PVal _r2587 = pn_str(")"); pn_add(_l2587, _r2587); });
      }
      if (pn_truthy(({ PVal _l2589 = pv_name; PVal _r2589 = pn_str("utf8_bytes"); pn_bool(pn_eq(_l2589, _r2589)); }))) {
        return ({ PVal _l2590 = ({ PVal _l2591 = pn_str("pn_utf8_bytes("); PVal _r2591 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2591, _r2591); }); PVal _r2590 = pn_str(")"); pn_add(_l2590, _r2590); });
      }
      if (pn_truthy(({ PVal _l2592 = pv_name; PVal _r2592 = pn_str("utf8_string"); pn_bool(pn_eq(_l2592, _r2592)); }))) {
        return ({ PVal _l2593 = ({ PVal _l2594 = pn_str("pn_utf8_string("); PVal _r2594 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2594, _r2594); }); PVal _r2593 = pn_str(")"); pn_add(_l2593, _r2593); });
      }
      if (pn_truthy(({ PVal _l2595 = pv_name; PVal _r2595 = pn_str("substring"); pn_bool(pn_eq(_l2595, _r2595)); }))) {
        return ({ PVal _l2596 = ({ PVal _l2597 = ({ PVal _l2598 = ({ PVal _l2599 = ({ PVal _l2600 = ({ PVal _l2601 = pn_str("pn_substring("); PVal _r2601 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2601, _r2601); }); PVal _r2600 = pn_str(", "); pn_add(_l2600, _r2600); }); PVal _r2599 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2599, _r2599); }); PVal _r2598 = pn_str(", "); pn_add(_l2598, _r2598); }); PVal _r2597 = pn_get(pv_ac, pn_int(2LL)); pn_add(_l2597, _r2597); }); PVal _r2596 = pn_str(")"); pn_add(_l2596, _r2596); });
      }
      if (pn_truthy(({ PVal _l2602 = pv_name; PVal _r2602 = pn_str("starts_with"); pn_bool(pn_eq(_l2602, _r2602)); }))) {
        return ({ PVal _l2603 = ({ PVal _l2604 = ({ PVal _l2605 = ({ PVal _l2606 = pn_str("pn_starts_with("); PVal _r2606 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2606, _r2606); }); PVal _r2605 = pn_str(", "); pn_add(_l2605, _r2605); }); PVal _r2604 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2604, _r2604); }); PVal _r2603 = pn_str(")"); pn_add(_l2603, _r2603); });
      }
      if (pn_truthy(({ PVal _l2607 = pv_name; PVal _r2607 = pn_str("ends_with"); pn_bool(pn_eq(_l2607, _r2607)); }))) {
        return ({ PVal _l2608 = ({ PVal _l2609 = ({ PVal _l2610 = ({ PVal _l2611 = pn_str("pn_ends_with("); PVal _r2611 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2611, _r2611); }); PVal _r2610 = pn_str(", "); pn_add(_l2610, _r2610); }); PVal _r2609 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2609, _r2609); }); PVal _r2608 = pn_str(")"); pn_add(_l2608, _r2608); });
      }
      if (pn_truthy(({ PVal _l2612 = pv_name; PVal _r2612 = pn_str("index_of"); pn_bool(pn_eq(_l2612, _r2612)); }))) {
        if (pn_truthy(({ PVal _l2613 = pn_len(pv_ac); PVal _r2613 = pn_int(3LL); pn_bool(pn_cmp(_l2613, _r2613) >= 0); }))) {
          return ({ PVal _l2614 = ({ PVal _l2615 = ({ PVal _l2616 = ({ PVal _l2617 = ({ PVal _l2618 = ({ PVal _l2619 = pn_str("pn_index_of_from("); PVal _r2619 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2619, _r2619); }); PVal _r2618 = pn_str(", "); pn_add(_l2618, _r2618); }); PVal _r2617 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2617, _r2617); }); PVal _r2616 = pn_str(", "); pn_add(_l2616, _r2616); }); PVal _r2615 = pn_get(pv_ac, pn_int(2LL)); pn_add(_l2615, _r2615); }); PVal _r2614 = pn_str(")"); pn_add(_l2614, _r2614); });
        }
        return ({ PVal _l2620 = ({ PVal _l2621 = ({ PVal _l2622 = ({ PVal _l2623 = pn_str("pn_index_of("); PVal _r2623 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2623, _r2623); }); PVal _r2622 = pn_str(", "); pn_add(_l2622, _r2622); }); PVal _r2621 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2621, _r2621); }); PVal _r2620 = pn_str(")"); pn_add(_l2620, _r2620); });
      }
      if (pn_truthy(({ PVal _l2624 = pv_name; PVal _r2624 = pn_str("trim"); pn_bool(pn_eq(_l2624, _r2624)); }))) {
        return ({ PVal _l2625 = ({ PVal _l2626 = pn_str("pn_trim("); PVal _r2626 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2626, _r2626); }); PVal _r2625 = pn_str(")"); pn_add(_l2625, _r2625); });
      }
      if (pn_truthy(({ PVal _l2627 = pv_name; PVal _r2627 = pn_str("lower"); pn_bool(pn_eq(_l2627, _r2627)); }))) {
        return ({ PVal _l2628 = ({ PVal _l2629 = pn_str("pn_lower("); PVal _r2629 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2629, _r2629); }); PVal _r2628 = pn_str(")"); pn_add(_l2628, _r2628); });
      }
      if (pn_truthy(({ PVal _l2630 = pv_name; PVal _r2630 = pn_str("upper"); pn_bool(pn_eq(_l2630, _r2630)); }))) {
        return ({ PVal _l2631 = ({ PVal _l2632 = pn_str("pn_upper("); PVal _r2632 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2632, _r2632); }); PVal _r2631 = pn_str(")"); pn_add(_l2631, _r2631); });
      }
      if (pn_truthy(({ PVal _l2633 = pv_name; PVal _r2633 = pn_str("replace"); pn_bool(pn_eq(_l2633, _r2633)); }))) {
        if (pn_truthy(({ PVal _l2634 = pn_len(pv_ac); PVal _r2634 = pn_int(4LL); pn_bool(pn_cmp(_l2634, _r2634) >= 0); }))) {
          return ({ PVal _l2635 = ({ PVal _l2636 = ({ PVal _l2637 = ({ PVal _l2638 = ({ PVal _l2639 = ({ PVal _l2640 = ({ PVal _l2641 = ({ PVal _l2642 = pn_str("pn_replace_n("); PVal _r2642 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2642, _r2642); }); PVal _r2641 = pn_str(", "); pn_add(_l2641, _r2641); }); PVal _r2640 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2640, _r2640); }); PVal _r2639 = pn_str(", "); pn_add(_l2639, _r2639); }); PVal _r2638 = pn_get(pv_ac, pn_int(2LL)); pn_add(_l2638, _r2638); }); PVal _r2637 = pn_str(", "); pn_add(_l2637, _r2637); }); PVal _r2636 = pn_get(pv_ac, pn_int(3LL)); pn_add(_l2636, _r2636); }); PVal _r2635 = pn_str(")"); pn_add(_l2635, _r2635); });
        }
        return ({ PVal _l2643 = ({ PVal _l2644 = ({ PVal _l2645 = ({ PVal _l2646 = ({ PVal _l2647 = ({ PVal _l2648 = pn_str("pn_replace("); PVal _r2648 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2648, _r2648); }); PVal _r2647 = pn_str(", "); pn_add(_l2647, _r2647); }); PVal _r2646 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2646, _r2646); }); PVal _r2645 = pn_str(", "); pn_add(_l2645, _r2645); }); PVal _r2644 = pn_get(pv_ac, pn_int(2LL)); pn_add(_l2644, _r2644); }); PVal _r2643 = pn_str(")"); pn_add(_l2643, _r2643); });
      }
      if (pn_truthy(({ PVal _l2649 = pv_name; PVal _r2649 = pn_str("split"); pn_bool(pn_eq(_l2649, _r2649)); }))) {
        if (pn_truthy(({ PVal _l2650 = pn_len(pv_ac); PVal _r2650 = pn_int(2LL); pn_bool(pn_cmp(_l2650, _r2650) < 0); }))) {
          return ({ PVal _l2651 = ({ PVal _l2652 = pn_str("pn_split_ws("); PVal _r2652 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2652, _r2652); }); PVal _r2651 = pn_str(")"); pn_add(_l2651, _r2651); });
        }
        return ({ PVal _l2653 = ({ PVal _l2654 = ({ PVal _l2655 = ({ PVal _l2656 = pn_str("pn_split("); PVal _r2656 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2656, _r2656); }); PVal _r2655 = pn_str(", "); pn_add(_l2655, _r2655); }); PVal _r2654 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2654, _r2654); }); PVal _r2653 = pn_str(")"); pn_add(_l2653, _r2653); });
      }
      if (pn_truthy(({ PVal _l2657 = pv_name; PVal _r2657 = pn_str("join"); pn_bool(pn_eq(_l2657, _r2657)); }))) {
        return ({ PVal _l2658 = ({ PVal _l2659 = ({ PVal _l2660 = ({ PVal _l2661 = pn_str("pn_join("); PVal _r2661 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2661, _r2661); }); PVal _r2660 = pn_str(", "); pn_add(_l2660, _r2660); }); PVal _r2659 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2659, _r2659); }); PVal _r2658 = pn_str(")"); pn_add(_l2658, _r2658); });
      }
      if (pn_truthy(({ PVal _l2662 = pv_name; PVal _r2662 = pn_str("range"); pn_bool(pn_eq(_l2662, _r2662)); }))) {
        return ({ PVal _l2663 = ({ PVal _l2664 = ({ PVal _l2665 = ({ PVal _l2666 = pn_str("pn_range((PVal[]){"); PVal _r2666 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2666, _r2666); }); PVal _r2665 = pn_str("}, "); pn_add(_l2665, _r2665); }); PVal _r2664 = pn_to_str(pn_len(pv_ac)); pn_add(_l2664, _r2664); }); PVal _r2663 = pn_str(")"); pn_add(_l2663, _r2663); });
      }
      if (pn_truthy(({ PVal _l2667 = pv_name; PVal _r2667 = pn_str("read_file"); pn_bool(pn_eq(_l2667, _r2667)); }))) {
        return ({ PVal _l2668 = ({ PVal _l2669 = pn_str("pn_read_file("); PVal _r2669 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2669, _r2669); }); PVal _r2668 = pn_str(")"); pn_add(_l2668, _r2668); });
      }
      if (pn_truthy(({ PVal _l2670 = pv_name; PVal _r2670 = pn_str("write_file"); pn_bool(pn_eq(_l2670, _r2670)); }))) {
        return ({ PVal _l2671 = ({ PVal _l2672 = ({ PVal _l2673 = ({ PVal _l2674 = pn_str("pn_write_file("); PVal _r2674 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2674, _r2674); }); PVal _r2673 = pn_str(", "); pn_add(_l2673, _r2673); }); PVal _r2672 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2672, _r2672); }); PVal _r2671 = pn_str(")"); pn_add(_l2671, _r2671); });
      }
      if (pn_truthy(({ PVal _l2675 = pv_name; PVal _r2675 = pn_str("append_file"); pn_bool(pn_eq(_l2675, _r2675)); }))) {
        return ({ PVal _l2676 = ({ PVal _l2677 = ({ PVal _l2678 = ({ PVal _l2679 = pn_str("pn_append_file("); PVal _r2679 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2679, _r2679); }); PVal _r2678 = pn_str(", "); pn_add(_l2678, _r2678); }); PVal _r2677 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2677, _r2677); }); PVal _r2676 = pn_str(")"); pn_add(_l2676, _r2676); });
      }
      if (pn_truthy(({ PVal _l2680 = pv_name; PVal _r2680 = pn_str("read_bytes"); pn_bool(pn_eq(_l2680, _r2680)); }))) {
        return ({ PVal _l2681 = ({ PVal _l2682 = pn_str("pn_read_bytes("); PVal _r2682 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2682, _r2682); }); PVal _r2681 = pn_str(")"); pn_add(_l2681, _r2681); });
      }
      if (pn_truthy(({ PVal _l2683 = pv_name; PVal _r2683 = pn_str("write_bytes"); pn_bool(pn_eq(_l2683, _r2683)); }))) {
        return ({ PVal _l2684 = ({ PVal _l2685 = ({ PVal _l2686 = ({ PVal _l2687 = pn_str("pn_write_bytes("); PVal _r2687 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2687, _r2687); }); PVal _r2686 = pn_str(", "); pn_add(_l2686, _r2686); }); PVal _r2685 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2685, _r2685); }); PVal _r2684 = pn_str(")"); pn_add(_l2684, _r2684); });
      }
      if (pn_truthy(({ PVal _l2688 = pv_name; PVal _r2688 = pn_str("list_dir"); pn_bool(pn_eq(_l2688, _r2688)); }))) {
        return ({ PVal _l2689 = ({ PVal _l2690 = pn_str("pn_list_dir("); PVal _r2690 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2690, _r2690); }); PVal _r2689 = pn_str(")"); pn_add(_l2689, _r2689); });
      }
      if (pn_truthy(({ PVal _l2691 = pv_name; PVal _r2691 = pn_str("make_dir"); pn_bool(pn_eq(_l2691, _r2691)); }))) {
        return ({ PVal _l2692 = ({ PVal _l2693 = pn_str("pn_make_dir("); PVal _r2693 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2693, _r2693); }); PVal _r2692 = pn_str(")"); pn_add(_l2692, _r2692); });
      }
      if (pn_truthy(({ PVal _l2694 = pv_name; PVal _r2694 = pn_str("getenv"); pn_bool(pn_eq(_l2694, _r2694)); }))) {
        return ({ PVal _l2695 = ({ PVal _l2696 = pn_str("pn_getenv("); PVal _r2696 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2696, _r2696); }); PVal _r2695 = pn_str(")"); pn_add(_l2695, _r2695); });
      }
      if (pn_truthy(({ PVal _l2697 = pv_name; PVal _r2697 = pn_str("getenv_or"); pn_bool(pn_eq(_l2697, _r2697)); }))) {
        return ({ PVal _l2698 = ({ PVal _l2699 = ({ PVal _l2700 = ({ PVal _l2701 = pn_str("pn_getenv_or("); PVal _r2701 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2701, _r2701); }); PVal _r2700 = pn_str(", "); pn_add(_l2700, _r2700); }); PVal _r2699 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2699, _r2699); }); PVal _r2698 = pn_str(")"); pn_add(_l2698, _r2698); });
      }
      if (pn_truthy(({ PVal _l2702 = pv_name; PVal _r2702 = pn_str("bit_and"); pn_bool(pn_eq(_l2702, _r2702)); }))) {
        return ({ PVal _l2703 = ({ PVal _l2704 = ({ PVal _l2705 = ({ PVal _l2706 = pn_str("pn_bit_and("); PVal _r2706 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2706, _r2706); }); PVal _r2705 = pn_str(", "); pn_add(_l2705, _r2705); }); PVal _r2704 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2704, _r2704); }); PVal _r2703 = pn_str(")"); pn_add(_l2703, _r2703); });
      }
      if (pn_truthy(({ PVal _l2707 = pv_name; PVal _r2707 = pn_str("bit_or"); pn_bool(pn_eq(_l2707, _r2707)); }))) {
        return ({ PVal _l2708 = ({ PVal _l2709 = ({ PVal _l2710 = ({ PVal _l2711 = pn_str("pn_bit_or("); PVal _r2711 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2711, _r2711); }); PVal _r2710 = pn_str(", "); pn_add(_l2710, _r2710); }); PVal _r2709 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2709, _r2709); }); PVal _r2708 = pn_str(")"); pn_add(_l2708, _r2708); });
      }
      if (pn_truthy(({ PVal _l2712 = pv_name; PVal _r2712 = pn_str("bit_xor"); pn_bool(pn_eq(_l2712, _r2712)); }))) {
        return ({ PVal _l2713 = ({ PVal _l2714 = ({ PVal _l2715 = ({ PVal _l2716 = pn_str("pn_bit_xor("); PVal _r2716 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2716, _r2716); }); PVal _r2715 = pn_str(", "); pn_add(_l2715, _r2715); }); PVal _r2714 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2714, _r2714); }); PVal _r2713 = pn_str(")"); pn_add(_l2713, _r2713); });
      }
      if (pn_truthy(({ PVal _l2717 = pv_name; PVal _r2717 = pn_str("bit_not"); pn_bool(pn_eq(_l2717, _r2717)); }))) {
        return ({ PVal _l2718 = ({ PVal _l2719 = pn_str("pn_bit_not("); PVal _r2719 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2719, _r2719); }); PVal _r2718 = pn_str(")"); pn_add(_l2718, _r2718); });
      }
      if (pn_truthy(({ PVal _l2720 = pv_name; PVal _r2720 = pn_str("bit_shl"); pn_bool(pn_eq(_l2720, _r2720)); }))) {
        return ({ PVal _l2721 = ({ PVal _l2722 = ({ PVal _l2723 = ({ PVal _l2724 = pn_str("pn_bit_shl("); PVal _r2724 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2724, _r2724); }); PVal _r2723 = pn_str(", "); pn_add(_l2723, _r2723); }); PVal _r2722 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2722, _r2722); }); PVal _r2721 = pn_str(")"); pn_add(_l2721, _r2721); });
      }
      if (pn_truthy(({ PVal _l2725 = pv_name; PVal _r2725 = pn_str("bit_shr"); pn_bool(pn_eq(_l2725, _r2725)); }))) {
        return ({ PVal _l2726 = ({ PVal _l2727 = ({ PVal _l2728 = ({ PVal _l2729 = pn_str("pn_bit_shr("); PVal _r2729 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2729, _r2729); }); PVal _r2728 = pn_str(", "); pn_add(_l2728, _r2728); }); PVal _r2727 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2727, _r2727); }); PVal _r2726 = pn_str(")"); pn_add(_l2726, _r2726); });
      }
      if (pn_truthy(({ PVal _l2730 = pv_name; PVal _r2730 = pn_str("sqrt"); pn_bool(pn_eq(_l2730, _r2730)); }))) {
        return ({ PVal _l2731 = ({ PVal _l2732 = pn_str("pn_sqrt("); PVal _r2732 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2732, _r2732); }); PVal _r2731 = pn_str(")"); pn_add(_l2731, _r2731); });
      }
      if (pn_truthy(({ PVal _l2733 = pv_name; PVal _r2733 = pn_str("sin"); pn_bool(pn_eq(_l2733, _r2733)); }))) {
        return ({ PVal _l2734 = ({ PVal _l2735 = pn_str("pn_sin("); PVal _r2735 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2735, _r2735); }); PVal _r2734 = pn_str(")"); pn_add(_l2734, _r2734); });
      }
      if (pn_truthy(({ PVal _l2736 = pv_name; PVal _r2736 = pn_str("cos"); pn_bool(pn_eq(_l2736, _r2736)); }))) {
        return ({ PVal _l2737 = ({ PVal _l2738 = pn_str("pn_cos("); PVal _r2738 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2738, _r2738); }); PVal _r2737 = pn_str(")"); pn_add(_l2737, _r2737); });
      }
      if (pn_truthy(({ PVal _l2739 = pv_name; PVal _r2739 = pn_str("floor"); pn_bool(pn_eq(_l2739, _r2739)); }))) {
        return ({ PVal _l2740 = ({ PVal _l2741 = pn_str("pn_floor("); PVal _r2741 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2741, _r2741); }); PVal _r2740 = pn_str(")"); pn_add(_l2740, _r2740); });
      }
      if (pn_truthy(({ PVal _l2742 = pv_name; PVal _r2742 = pn_str("ceil"); pn_bool(pn_eq(_l2742, _r2742)); }))) {
        return ({ PVal _l2743 = ({ PVal _l2744 = pn_str("pn_ceil("); PVal _r2744 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2744, _r2744); }); PVal _r2743 = pn_str(")"); pn_add(_l2743, _r2743); });
      }
      if (pn_truthy(({ PVal _l2745 = pv_name; PVal _r2745 = pn_str("exp"); pn_bool(pn_eq(_l2745, _r2745)); }))) {
        return ({ PVal _l2746 = ({ PVal _l2747 = pn_str("pn_exp("); PVal _r2747 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2747, _r2747); }); PVal _r2746 = pn_str(")"); pn_add(_l2746, _r2746); });
      }
      if (pn_truthy(({ PVal _l2748 = pv_name; PVal _r2748 = pn_str("log"); pn_bool(pn_eq(_l2748, _r2748)); }))) {
        return ({ PVal _l2749 = ({ PVal _l2750 = pn_str("pn_log("); PVal _r2750 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2750, _r2750); }); PVal _r2749 = pn_str(")"); pn_add(_l2749, _r2749); });
      }
      if (pn_truthy(({ PVal _l2751 = pv_name; PVal _r2751 = pn_str("tan"); pn_bool(pn_eq(_l2751, _r2751)); }))) {
        return ({ PVal _l2752 = ({ PVal _l2753 = pn_str("pn_tan("); PVal _r2753 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2753, _r2753); }); PVal _r2752 = pn_str(")"); pn_add(_l2752, _r2752); });
      }
      if (pn_truthy(({ PVal _l2754 = pv_name; PVal _r2754 = pn_str("asin"); pn_bool(pn_eq(_l2754, _r2754)); }))) {
        return ({ PVal _l2755 = ({ PVal _l2756 = pn_str("pn_asin("); PVal _r2756 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2756, _r2756); }); PVal _r2755 = pn_str(")"); pn_add(_l2755, _r2755); });
      }
      if (pn_truthy(({ PVal _l2757 = pv_name; PVal _r2757 = pn_str("acos"); pn_bool(pn_eq(_l2757, _r2757)); }))) {
        return ({ PVal _l2758 = ({ PVal _l2759 = pn_str("pn_acos("); PVal _r2759 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2759, _r2759); }); PVal _r2758 = pn_str(")"); pn_add(_l2758, _r2758); });
      }
      if (pn_truthy(({ PVal _l2760 = pv_name; PVal _r2760 = pn_str("atan"); pn_bool(pn_eq(_l2760, _r2760)); }))) {
        return ({ PVal _l2761 = ({ PVal _l2762 = pn_str("pn_atan("); PVal _r2762 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2762, _r2762); }); PVal _r2761 = pn_str(")"); pn_add(_l2761, _r2761); });
      }
      if (pn_truthy(({ PVal _l2763 = pv_name; PVal _r2763 = pn_str("atan2"); pn_bool(pn_eq(_l2763, _r2763)); }))) {
        return ({ PVal _l2764 = ({ PVal _l2765 = ({ PVal _l2766 = ({ PVal _l2767 = pn_str("pn_atan2("); PVal _r2767 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2767, _r2767); }); PVal _r2766 = pn_str(", "); pn_add(_l2766, _r2766); }); PVal _r2765 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2765, _r2765); }); PVal _r2764 = pn_str(")"); pn_add(_l2764, _r2764); });
      }
      if (pn_truthy(({ PVal _l2768 = pv_name; PVal _r2768 = pn_str("pow"); pn_bool(pn_eq(_l2768, _r2768)); }))) {
        return ({ PVal _l2769 = ({ PVal _l2770 = ({ PVal _l2771 = ({ PVal _l2772 = pn_str("pn_pow("); PVal _r2772 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2772, _r2772); }); PVal _r2771 = pn_str(", "); pn_add(_l2771, _r2771); }); PVal _r2770 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2770, _r2770); }); PVal _r2769 = pn_str(")"); pn_add(_l2769, _r2769); });
      }
      if (pn_truthy(({ PVal _l2773 = pv_name; PVal _r2773 = pn_str("round"); pn_bool(pn_eq(_l2773, _r2773)); }))) {
        return ({ PVal _l2774 = ({ PVal _l2775 = pn_str("pn_round("); PVal _r2775 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2775, _r2775); }); PVal _r2774 = pn_str(")"); pn_add(_l2774, _r2774); });
      }
      if (pn_truthy(({ PVal _l2776 = pv_name; PVal _r2776 = pn_str("tcp_listen"); pn_bool(pn_eq(_l2776, _r2776)); }))) {
        return ({ PVal _l2777 = ({ PVal _l2778 = ({ PVal _l2779 = ({ PVal _l2780 = pn_str("pn_tcp_listen("); PVal _r2780 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2780, _r2780); }); PVal _r2779 = pn_str(", "); pn_add(_l2779, _r2779); }); PVal _r2778 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2778, _r2778); }); PVal _r2777 = pn_str(")"); pn_add(_l2777, _r2777); });
      }
      if (pn_truthy(({ PVal _l2781 = pv_name; PVal _r2781 = pn_str("tcp_accept"); pn_bool(pn_eq(_l2781, _r2781)); }))) {
        return ({ PVal _l2782 = ({ PVal _l2783 = pn_str("pn_tcp_accept("); PVal _r2783 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2783, _r2783); }); PVal _r2782 = pn_str(")"); pn_add(_l2782, _r2782); });
      }
      if (pn_truthy(({ PVal _l2784 = pv_name; PVal _r2784 = pn_str("tcp_connect"); pn_bool(pn_eq(_l2784, _r2784)); }))) {
        return ({ PVal _l2785 = ({ PVal _l2786 = ({ PVal _l2787 = ({ PVal _l2788 = pn_str("pn_tcp_connect("); PVal _r2788 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2788, _r2788); }); PVal _r2787 = pn_str(", "); pn_add(_l2787, _r2787); }); PVal _r2786 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2786, _r2786); }); PVal _r2785 = pn_str(")"); pn_add(_l2785, _r2785); });
      }
      if (pn_truthy(({ PVal _l2789 = pv_name; PVal _r2789 = pn_str("tcp_write"); pn_bool(pn_eq(_l2789, _r2789)); }))) {
        return ({ PVal _l2790 = ({ PVal _l2791 = ({ PVal _l2792 = ({ PVal _l2793 = pn_str("pn_tcp_write("); PVal _r2793 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2793, _r2793); }); PVal _r2792 = pn_str(", "); pn_add(_l2792, _r2792); }); PVal _r2791 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2791, _r2791); }); PVal _r2790 = pn_str(")"); pn_add(_l2790, _r2790); });
      }
      if (pn_truthy(({ PVal _l2794 = pv_name; PVal _r2794 = pn_str("tcp_read"); pn_bool(pn_eq(_l2794, _r2794)); }))) {
        return ({ PVal _l2795 = ({ PVal _l2796 = ({ PVal _l2797 = ({ PVal _l2798 = pn_str("pn_tcp_read("); PVal _r2798 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2798, _r2798); }); PVal _r2797 = pn_str(", "); pn_add(_l2797, _r2797); }); PVal _r2796 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2796, _r2796); }); PVal _r2795 = pn_str(")"); pn_add(_l2795, _r2795); });
      }
      if (pn_truthy(({ PVal _l2799 = pv_name; PVal _r2799 = pn_str("tcp_close"); pn_bool(pn_eq(_l2799, _r2799)); }))) {
        return ({ PVal _l2800 = ({ PVal _l2801 = pn_str("pn_tcp_close("); PVal _r2801 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2801, _r2801); }); PVal _r2800 = pn_str(")"); pn_add(_l2800, _r2800); });
      }
      if (pn_truthy(({ PVal _l2802 = pv_name; PVal _r2802 = pn_str("tcp_set_timeout"); pn_bool(pn_eq(_l2802, _r2802)); }))) {
        return ({ PVal _l2803 = ({ PVal _l2804 = ({ PVal _l2805 = ({ PVal _l2806 = pn_str("pn_tcp_set_timeout("); PVal _r2806 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2806, _r2806); }); PVal _r2805 = pn_str(", "); pn_add(_l2805, _r2805); }); PVal _r2804 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2804, _r2804); }); PVal _r2803 = pn_str(")"); pn_add(_l2803, _r2803); });
      }
      if (pn_truthy(({ PVal _l2807 = pv_name; PVal _r2807 = pn_str("tcp_ready"); pn_bool(pn_eq(_l2807, _r2807)); }))) {
        return ({ PVal _l2808 = ({ PVal _l2809 = ({ PVal _l2810 = ({ PVal _l2811 = pn_str("pn_tcp_ready("); PVal _r2811 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2811, _r2811); }); PVal _r2810 = pn_str(", "); pn_add(_l2810, _r2810); }); PVal _r2809 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2809, _r2809); }); PVal _r2808 = pn_str(")"); pn_add(_l2808, _r2808); });
      }
      if (pn_truthy(({ PVal _l2812 = pv_name; PVal _r2812 = pn_str("tcp_bound_port"); pn_bool(pn_eq(_l2812, _r2812)); }))) {
        return ({ PVal _l2813 = ({ PVal _l2814 = pn_str("pn_tcp_bound_port("); PVal _r2814 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2814, _r2814); }); PVal _r2813 = pn_str(")"); pn_add(_l2813, _r2813); });
      }
      if (pn_truthy(({ PVal _l2815 = pv_name; PVal _r2815 = pn_str("fs_rename"); pn_bool(pn_eq(_l2815, _r2815)); }))) {
        return ({ PVal _l2816 = ({ PVal _l2817 = ({ PVal _l2818 = ({ PVal _l2819 = pn_str("pn_fs_rename("); PVal _r2819 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2819, _r2819); }); PVal _r2818 = pn_str(", "); pn_add(_l2818, _r2818); }); PVal _r2817 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2817, _r2817); }); PVal _r2816 = pn_str(")"); pn_add(_l2816, _r2816); });
      }
      if (pn_truthy(({ PVal _l2820 = pv_name; PVal _r2820 = pn_str("fs_is_dir"); pn_bool(pn_eq(_l2820, _r2820)); }))) {
        return ({ PVal _l2821 = ({ PVal _l2822 = pn_str("pn_fs_is_dir("); PVal _r2822 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2822, _r2822); }); PVal _r2821 = pn_str(")"); pn_add(_l2821, _r2821); });
      }
      if (pn_truthy(({ PVal _l2823 = pv_name; PVal _r2823 = pn_str("fs_copy"); pn_bool(pn_eq(_l2823, _r2823)); }))) {
        return ({ PVal _l2824 = ({ PVal _l2825 = ({ PVal _l2826 = ({ PVal _l2827 = pn_str("pn_fs_copy("); PVal _r2827 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2827, _r2827); }); PVal _r2826 = pn_str(", "); pn_add(_l2826, _r2826); }); PVal _r2825 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2825, _r2825); }); PVal _r2824 = pn_str(")"); pn_add(_l2824, _r2824); });
      }
      if (pn_truthy(({ PVal _l2828 = pv_name; PVal _r2828 = pn_str("tcp_poll_many"); pn_bool(pn_eq(_l2828, _r2828)); }))) {
        return ({ PVal _l2829 = ({ PVal _l2830 = ({ PVal _l2831 = ({ PVal _l2832 = pn_str("pn_tcp_poll_many("); PVal _r2832 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2832, _r2832); }); PVal _r2831 = pn_str(", "); pn_add(_l2831, _r2831); }); PVal _r2830 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2830, _r2830); }); PVal _r2829 = pn_str(")"); pn_add(_l2829, _r2829); });
      }
      if (pn_truthy(({ PVal _l2833 = pv_name; PVal _r2833 = pn_str("env_set"); pn_bool(pn_eq(_l2833, _r2833)); }))) {
        return ({ PVal _l2834 = ({ PVal _l2835 = ({ PVal _l2836 = ({ PVal _l2837 = pn_str("pn_env_set("); PVal _r2837 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2837, _r2837); }); PVal _r2836 = pn_str(", "); pn_add(_l2836, _r2836); }); PVal _r2835 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2835, _r2835); }); PVal _r2834 = pn_str(")"); pn_add(_l2834, _r2834); });
      }
      if (pn_truthy(({ PVal _l2838 = pv_name; PVal _r2838 = pn_str("env_unset"); pn_bool(pn_eq(_l2838, _r2838)); }))) {
        return ({ PVal _l2839 = ({ PVal _l2840 = pn_str("pn_env_unset("); PVal _r2840 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2840, _r2840); }); PVal _r2839 = pn_str(")"); pn_add(_l2839, _r2839); });
      }
      if (pn_truthy(({ PVal _l2841 = pv_name; PVal _r2841 = pn_str("cwd"); pn_bool(pn_eq(_l2841, _r2841)); }))) {
        return pn_str("pn_cwd()");
      }
      if (pn_truthy(({ PVal _l2842 = pv_name; PVal _r2842 = pn_str("chdir"); pn_bool(pn_eq(_l2842, _r2842)); }))) {
        return ({ PVal _l2843 = ({ PVal _l2844 = pn_str("pn_chdir("); PVal _r2844 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2844, _r2844); }); PVal _r2843 = pn_str(")"); pn_add(_l2843, _r2843); });
      }
      if (pn_truthy(({ PVal _l2845 = pv_name; PVal _r2845 = pn_str("getpid"); pn_bool(pn_eq(_l2845, _r2845)); }))) {
        return pn_str("pn_getpid()");
      }
      if (pn_truthy(({ PVal _l2846 = pv_name; PVal _r2846 = pn_str("mono_ns"); pn_bool(pn_eq(_l2846, _r2846)); }))) {
        return pn_str("pn_mono_ns()");
      }
      if (pn_truthy(({ PVal _l2847 = pv_name; PVal _r2847 = pn_str("random_bytes"); pn_bool(pn_eq(_l2847, _r2847)); }))) {
        return ({ PVal _l2848 = ({ PVal _l2849 = pn_str("pn_random_bytes("); PVal _r2849 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2849, _r2849); }); PVal _r2848 = pn_str(")"); pn_add(_l2848, _r2848); });
      }
      if (pn_truthy(({ PVal _l2850 = pv_name; PVal _r2850 = pn_str("random_int"); pn_bool(pn_eq(_l2850, _r2850)); }))) {
        return ({ PVal _l2851 = ({ PVal _l2852 = ({ PVal _l2853 = ({ PVal _l2854 = pn_str("pn_random_int("); PVal _r2854 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2854, _r2854); }); PVal _r2853 = pn_str(", "); pn_add(_l2853, _r2853); }); PVal _r2852 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2852, _r2852); }); PVal _r2851 = pn_str(")"); pn_add(_l2851, _r2851); });
      }
      if (pn_truthy(({ PVal _l2855 = pv_name; PVal _r2855 = pn_str("sleep_ms"); pn_bool(pn_eq(_l2855, _r2855)); }))) {
        return ({ PVal _l2856 = ({ PVal _l2857 = pn_str("pn_sleep_ms("); PVal _r2857 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2857, _r2857); }); PVal _r2856 = pn_str(")"); pn_add(_l2856, _r2856); });
      }
      if (pn_truthy(({ PVal _l2858 = pv_name; PVal _r2858 = pn_str("fs_remove"); pn_bool(pn_eq(_l2858, _r2858)); }))) {
        return ({ PVal _l2859 = ({ PVal _l2860 = pn_str("pn_fs_remove("); PVal _r2860 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2860, _r2860); }); PVal _r2859 = pn_str(")"); pn_add(_l2859, _r2859); });
      }
      if (pn_truthy(({ PVal _l2861 = pv_name; PVal _r2861 = pn_str("fs_size"); pn_bool(pn_eq(_l2861, _r2861)); }))) {
        return ({ PVal _l2862 = ({ PVal _l2863 = pn_str("pn_fs_size("); PVal _r2863 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2863, _r2863); }); PVal _r2862 = pn_str(")"); pn_add(_l2862, _r2862); });
      }
      if (pn_truthy(({ PVal _l2864 = pv_name; PVal _r2864 = pn_str("stdin_line"); pn_bool(pn_eq(_l2864, _r2864)); }))) {
        return pn_str("pn_stdin_line()");
      }
      if (pn_truthy(({ PVal _l2865 = pv_name; PVal _r2865 = pn_str("stdin_bytes"); pn_bool(pn_eq(_l2865, _r2865)); }))) {
        return ({ PVal _l2866 = ({ PVal _l2867 = pn_str("pn_stdin_bytes("); PVal _r2867 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2867, _r2867); }); PVal _r2866 = pn_str(")"); pn_add(_l2866, _r2866); });
      }
      if (pn_truthy(({ PVal _l2868 = pv_name; PVal _r2868 = pn_str("stdout_raw"); pn_bool(pn_eq(_l2868, _r2868)); }))) {
        return ({ PVal _l2869 = ({ PVal _l2870 = pn_str("pn_stdout_raw("); PVal _r2870 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2870, _r2870); }); PVal _r2869 = pn_str(")"); pn_add(_l2869, _r2869); });
      }
      if (pn_truthy(({ PVal _l2871 = pv_name; PVal _r2871 = pn_str("process_run"); pn_bool(pn_eq(_l2871, _r2871)); }))) {
        return ({ PVal _l2872 = ({ PVal _l2873 = pn_str("pn_process_run("); PVal _r2873 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2873, _r2873); }); PVal _r2872 = pn_str(")"); pn_add(_l2872, _r2872); });
      }
      if (pn_truthy(({ PVal _l2874 = pv_name; PVal _r2874 = pn_str("file_exists"); pn_bool(pn_eq(_l2874, _r2874)); }))) {
        return ({ PVal _l2875 = ({ PVal _l2876 = pn_str("pn_file_exists("); PVal _r2876 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2876, _r2876); }); PVal _r2875 = pn_str(")"); pn_add(_l2875, _r2875); });
      }
      if (pn_truthy(({ PVal _l2877 = pv_name; PVal _r2877 = pn_str("args"); pn_bool(pn_eq(_l2877, _r2877)); }))) {
        return pn_str("pn_args()");
      }
      if (pn_truthy(({ PVal _l2878 = pv_name; PVal _r2878 = pn_str("now"); pn_bool(pn_eq(_l2878, _r2878)); }))) {
        return pn_str("pn_now()");
      }
      if (pn_truthy(({ PVal _l2879 = pv_name; PVal _r2879 = pn_str("exit"); pn_bool(pn_eq(_l2879, _r2879)); }))) {
        if (pn_truthy(({ PVal _l2880 = pn_len(pv_ac); PVal _r2880 = pn_int(0LL); pn_bool(pn_eq(_l2880, _r2880)); }))) {
          return pn_str("pn_exit(pn_int(0))");
        }
        return ({ PVal _l2881 = ({ PVal _l2882 = pn_str("pn_exit("); PVal _r2882 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2882, _r2882); }); PVal _r2881 = pn_str(")"); pn_add(_l2881, _r2881); });
      }
      if (pn_truthy(({ PVal _a2883 = pn_dict_has(pv_state, pn_str("fn_map")); pn_truthy(_a2883) ? (pn_dict_has(pn_get(pv_state, pn_str("fn_map")), pv_name)) : _a2883; }))) {
        return ({ PVal _l2884 = ({ PVal _l2885 = ({ PVal _l2886 = pf_m8_c_fn(pn_get(pn_get(pv_state, pn_str("fn_map")), pv_name)); PVal _r2886 = pn_str("("); pn_add(_l2886, _r2886); }); PVal _r2885 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2885, _r2885); }); PVal _r2884 = pn_str(")"); pn_add(_l2884, _r2884); });
      }
      if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("fn_names")), pv_name))) {
        return ({ PVal _l2887 = ({ PVal _l2888 = ({ PVal _l2889 = pf_m8_c_fn(pv_name); PVal _r2889 = pn_str("("); pn_add(_l2889, _r2889); }); PVal _r2888 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2888, _r2888); }); PVal _r2887 = pn_str(")"); pn_add(_l2887, _r2887); });
      }
    }
  }
  return pn_str("pn_null()");
  return pn_null();
}

static PVal pf_m8_emit_unwind(PVal pv_state, PVal pv_indent, PVal pv_is_return) {
  PVal pv_frames = pn_get(pv_state, pn_str("try_frames"));
  if (pn_truthy(({ PVal _l2890 = pn_len(pv_frames); PVal _r2890 = pn_int(0LL); pn_bool(pn_eq(_l2890, _r2890)); }))) {
    return pn_str("");
  }
  PVal pv_out = pn_str("");
  PVal pv_ld = pn_get(pv_state, pn_str("loop_depth"));
  PVal pv_idx = ({ PVal _l2891 = pn_len(pv_frames); PVal _r2891 = pn_int(1LL); pn_sub(_l2891, _r2891); });
  while (pn_truthy(({ PVal _l2892 = pv_idx; PVal _r2892 = pn_int(0LL); pn_bool(pn_cmp(_l2892, _r2892) >= 0); }))) {
    PVal pv_fr = pn_get(pv_frames, pv_idx);
    if (pn_truthy(({ PVal _a2893 = pn_bool(!pn_truthy(pv_is_return)); pn_truthy(_a2893) ? (({ PVal _l2894 = pn_get(pv_fr, pn_str("loop_depth")); PVal _r2894 = pv_ld; pn_bool(!pn_eq(_l2894, _r2894)); })) : _a2893; }))) {
      break;
    }
    if (pn_truthy(pn_get(pv_fr, pn_str("has_jb")))) {
      pv_out = ({ PVal _l2895 = ({ PVal _l2896 = pv_out; PVal _r2896 = pv_indent; pn_add(_l2896, _r2896); }); PVal _r2895 = pn_str("pn_try_top--;\n"); pn_add(_l2895, _r2895); });
    }
    if (pn_truthy(({ PVal _l2897 = pn_len(pn_get(pv_fr, pn_str("fin"))); PVal _r2897 = pn_int(0LL); pn_bool(pn_cmp(_l2897, _r2897) > 0); }))) {
      PVal pv_saved = pn_get(pv_state, pn_str("try_frames"));
      PVal pv_saved_ld = pn_get(pv_state, pn_str("loop_depth"));
      pn_set(pv_state, pn_str("try_frames"), pn_slice(pv_saved, pn_null(), pv_idx, pn_null()));
      pn_set(pv_state, pn_str("loop_depth"), pn_get(pv_fr, pn_str("loop_depth")));
      PVal pv_fi = pn_int(0LL);
      while (pn_truthy(({ PVal _l2898 = pv_fi; PVal _r2898 = pn_len(pn_get(pv_fr, pn_str("fin"))); pn_bool(pn_cmp(_l2898, _r2898) < 0); }))) {
        pv_out = ({ PVal _l2899 = pv_out; PVal _r2899 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_fr, pn_str("fin")), pv_fi), pv_indent, pn_bool(0)); pn_add(_l2899, _r2899); });
        pv_fi = ({ PVal _l2900 = pv_fi; PVal _r2900 = pn_int(1LL); pn_add(_l2900, _r2900); });
      }
      pn_set(pv_state, pn_str("try_frames"), pv_saved);
      pn_set(pv_state, pn_str("loop_depth"), pv_saved_ld);
    }
    pv_idx = ({ PVal _l2901 = pv_idx; PVal _r2901 = pn_int(1LL); pn_sub(_l2901, _r2901); });
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m8_emit_full_stmt(PVal pv_state, PVal pv_s, PVal pv_indent, PVal pv_top_level) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l2902 = pv_k; PVal _r2902 = pn_str("Let"); pn_bool(pn_eq(_l2902, _r2902)); }))) {
    PVal pv_vexpr = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(pv_top_level)) {
      return ({ PVal _l2903 = ({ PVal _l2904 = ({ PVal _l2905 = ({ PVal _l2906 = pv_indent; PVal _r2906 = pf_m8_c_var(pn_get(pv_s, pn_str("name"))); pn_add(_l2906, _r2906); }); PVal _r2905 = pn_str(" = "); pn_add(_l2905, _r2905); }); PVal _r2904 = pv_vexpr; pn_add(_l2904, _r2904); }); PVal _r2903 = pn_str(";\n"); pn_add(_l2903, _r2903); });
    }
    return ({ PVal _l2907 = ({ PVal _l2908 = ({ PVal _l2909 = ({ PVal _l2910 = ({ PVal _l2911 = pv_indent; PVal _r2911 = pn_str("PVal "); pn_add(_l2911, _r2911); }); PVal _r2910 = pf_m8_c_var(pn_get(pv_s, pn_str("name"))); pn_add(_l2910, _r2910); }); PVal _r2909 = pn_str(" = "); pn_add(_l2909, _r2909); }); PVal _r2908 = pv_vexpr; pn_add(_l2908, _r2908); }); PVal _r2907 = pn_str(";\n"); pn_add(_l2907, _r2907); });
  }
  if (pn_truthy(({ PVal _l2912 = pv_k; PVal _r2912 = pn_str("Assign"); pn_bool(pn_eq(_l2912, _r2912)); }))) {
    PVal pv_op = pn_get(pv_s, pn_str("op"));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    PVal pv_rhs = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _l2913 = pn_get(pv_tgt, pn_str("k")); PVal _r2913 = pn_str("Ident"); pn_bool(pn_eq(_l2913, _r2913)); }))) {
      PVal pv_vn = pf_m8_c_var(pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l2914 = pv_op; PVal _r2914 = pn_str("="); pn_bool(pn_eq(_l2914, _r2914)); }))) {
        return ({ PVal _l2915 = ({ PVal _l2916 = ({ PVal _l2917 = ({ PVal _l2918 = pv_indent; PVal _r2918 = pv_vn; pn_add(_l2918, _r2918); }); PVal _r2917 = pn_str(" = "); pn_add(_l2917, _r2917); }); PVal _r2916 = pv_rhs; pn_add(_l2916, _r2916); }); PVal _r2915 = pn_str(";\n"); pn_add(_l2915, _r2915); });
      }
      if (pn_truthy(({ PVal _l2919 = pv_op; PVal _r2919 = pn_str("+="); pn_bool(pn_eq(_l2919, _r2919)); }))) {
        return ({ PVal _l2920 = ({ PVal _l2921 = ({ PVal _l2922 = ({ PVal _l2923 = ({ PVal _l2924 = ({ PVal _l2925 = pv_indent; PVal _r2925 = pv_vn; pn_add(_l2925, _r2925); }); PVal _r2924 = pn_str(" = pn_add("); pn_add(_l2924, _r2924); }); PVal _r2923 = pv_vn; pn_add(_l2923, _r2923); }); PVal _r2922 = pn_str(", "); pn_add(_l2922, _r2922); }); PVal _r2921 = pv_rhs; pn_add(_l2921, _r2921); }); PVal _r2920 = pn_str(");\n"); pn_add(_l2920, _r2920); });
      }
      if (pn_truthy(({ PVal _l2926 = pv_op; PVal _r2926 = pn_str("-="); pn_bool(pn_eq(_l2926, _r2926)); }))) {
        return ({ PVal _l2927 = ({ PVal _l2928 = ({ PVal _l2929 = ({ PVal _l2930 = ({ PVal _l2931 = ({ PVal _l2932 = pv_indent; PVal _r2932 = pv_vn; pn_add(_l2932, _r2932); }); PVal _r2931 = pn_str(" = pn_sub("); pn_add(_l2931, _r2931); }); PVal _r2930 = pv_vn; pn_add(_l2930, _r2930); }); PVal _r2929 = pn_str(", "); pn_add(_l2929, _r2929); }); PVal _r2928 = pv_rhs; pn_add(_l2928, _r2928); }); PVal _r2927 = pn_str(");\n"); pn_add(_l2927, _r2927); });
      }
      if (pn_truthy(({ PVal _l2933 = pv_op; PVal _r2933 = pn_str("*="); pn_bool(pn_eq(_l2933, _r2933)); }))) {
        return ({ PVal _l2934 = ({ PVal _l2935 = ({ PVal _l2936 = ({ PVal _l2937 = ({ PVal _l2938 = ({ PVal _l2939 = pv_indent; PVal _r2939 = pv_vn; pn_add(_l2939, _r2939); }); PVal _r2938 = pn_str(" = pn_mul("); pn_add(_l2938, _r2938); }); PVal _r2937 = pv_vn; pn_add(_l2937, _r2937); }); PVal _r2936 = pn_str(", "); pn_add(_l2936, _r2936); }); PVal _r2935 = pv_rhs; pn_add(_l2935, _r2935); }); PVal _r2934 = pn_str(");\n"); pn_add(_l2934, _r2934); });
      }
      if (pn_truthy(({ PVal _l2940 = pv_op; PVal _r2940 = pn_str("/="); pn_bool(pn_eq(_l2940, _r2940)); }))) {
        return ({ PVal _l2941 = ({ PVal _l2942 = ({ PVal _l2943 = ({ PVal _l2944 = ({ PVal _l2945 = ({ PVal _l2946 = pv_indent; PVal _r2946 = pv_vn; pn_add(_l2946, _r2946); }); PVal _r2945 = pn_str(" = pn_div("); pn_add(_l2945, _r2945); }); PVal _r2944 = pv_vn; pn_add(_l2944, _r2944); }); PVal _r2943 = pn_str(", "); pn_add(_l2943, _r2943); }); PVal _r2942 = pv_rhs; pn_add(_l2942, _r2942); }); PVal _r2941 = pn_str(");\n"); pn_add(_l2941, _r2941); });
      }
    }
    if (pn_truthy(({ PVal _l2947 = pn_get(pv_tgt, pn_str("k")); PVal _r2947 = pn_str("Index"); pn_bool(pn_eq(_l2947, _r2947)); }))) {
      PVal pv_obj = pf_m8_emit_full_expr(pv_state, pn_get(pv_tgt, pn_str("obj")));
      PVal pv_idx = pf_m8_emit_full_expr(pv_state, pn_get(pv_tgt, pn_str("idx")));
      if (pn_truthy(({ PVal _l2948 = pv_op; PVal _r2948 = pn_str("="); pn_bool(pn_eq(_l2948, _r2948)); }))) {
        return ({ PVal _l2949 = ({ PVal _l2950 = ({ PVal _l2951 = ({ PVal _l2952 = ({ PVal _l2953 = ({ PVal _l2954 = ({ PVal _l2955 = pv_indent; PVal _r2955 = pn_str("pn_set("); pn_add(_l2955, _r2955); }); PVal _r2954 = pv_obj; pn_add(_l2954, _r2954); }); PVal _r2953 = pn_str(", "); pn_add(_l2953, _r2953); }); PVal _r2952 = pv_idx; pn_add(_l2952, _r2952); }); PVal _r2951 = pn_str(", "); pn_add(_l2951, _r2951); }); PVal _r2950 = pv_rhs; pn_add(_l2950, _r2950); }); PVal _r2949 = pn_str(");\n"); pn_add(_l2949, _r2949); });
      }
      PVal pv_t = pf_m8_next_tmp(pv_state);
      PVal pv_comb = ({ PVal _l2956 = ({ PVal _l2957 = ({ PVal _l2958 = ({ PVal _l2959 = ({ PVal _l2960 = ({ PVal _l2961 = pn_str("pn_add(pn_get(_o"); PVal _r2961 = pv_t; pn_add(_l2961, _r2961); }); PVal _r2960 = pn_str(", _i"); pn_add(_l2960, _r2960); }); PVal _r2959 = pv_t; pn_add(_l2959, _r2959); }); PVal _r2958 = pn_str("), "); pn_add(_l2958, _r2958); }); PVal _r2957 = pv_rhs; pn_add(_l2957, _r2957); }); PVal _r2956 = pn_str(")"); pn_add(_l2956, _r2956); });
      if (pn_truthy(({ PVal _l2962 = pv_op; PVal _r2962 = pn_str("-="); pn_bool(pn_eq(_l2962, _r2962)); }))) {
        pv_comb = ({ PVal _l2963 = ({ PVal _l2964 = ({ PVal _l2965 = ({ PVal _l2966 = ({ PVal _l2967 = ({ PVal _l2968 = pn_str("pn_sub(pn_get(_o"); PVal _r2968 = pv_t; pn_add(_l2968, _r2968); }); PVal _r2967 = pn_str(", _i"); pn_add(_l2967, _r2967); }); PVal _r2966 = pv_t; pn_add(_l2966, _r2966); }); PVal _r2965 = pn_str("), "); pn_add(_l2965, _r2965); }); PVal _r2964 = pv_rhs; pn_add(_l2964, _r2964); }); PVal _r2963 = pn_str(")"); pn_add(_l2963, _r2963); });
      }
      if (pn_truthy(({ PVal _l2969 = pv_op; PVal _r2969 = pn_str("*="); pn_bool(pn_eq(_l2969, _r2969)); }))) {
        pv_comb = ({ PVal _l2970 = ({ PVal _l2971 = ({ PVal _l2972 = ({ PVal _l2973 = ({ PVal _l2974 = ({ PVal _l2975 = pn_str("pn_mul(pn_get(_o"); PVal _r2975 = pv_t; pn_add(_l2975, _r2975); }); PVal _r2974 = pn_str(", _i"); pn_add(_l2974, _r2974); }); PVal _r2973 = pv_t; pn_add(_l2973, _r2973); }); PVal _r2972 = pn_str("), "); pn_add(_l2972, _r2972); }); PVal _r2971 = pv_rhs; pn_add(_l2971, _r2971); }); PVal _r2970 = pn_str(")"); pn_add(_l2970, _r2970); });
      }
      if (pn_truthy(({ PVal _l2976 = pv_op; PVal _r2976 = pn_str("/="); pn_bool(pn_eq(_l2976, _r2976)); }))) {
        pv_comb = ({ PVal _l2977 = ({ PVal _l2978 = ({ PVal _l2979 = ({ PVal _l2980 = ({ PVal _l2981 = ({ PVal _l2982 = pn_str("pn_div(pn_get(_o"); PVal _r2982 = pv_t; pn_add(_l2982, _r2982); }); PVal _r2981 = pn_str(", _i"); pn_add(_l2981, _r2981); }); PVal _r2980 = pv_t; pn_add(_l2980, _r2980); }); PVal _r2979 = pn_str("), "); pn_add(_l2979, _r2979); }); PVal _r2978 = pv_rhs; pn_add(_l2978, _r2978); }); PVal _r2977 = pn_str(")"); pn_add(_l2977, _r2977); });
      }
      return ({ PVal _l2983 = ({ PVal _l2984 = ({ PVal _l2985 = ({ PVal _l2986 = ({ PVal _l2987 = ({ PVal _l2988 = ({ PVal _l2989 = ({ PVal _l2990 = ({ PVal _l2991 = ({ PVal _l2992 = ({ PVal _l2993 = ({ PVal _l2994 = ({ PVal _l2995 = ({ PVal _l2996 = ({ PVal _l2997 = pv_indent; PVal _r2997 = pn_str("{ PVal _o"); pn_add(_l2997, _r2997); }); PVal _r2996 = pv_t; pn_add(_l2996, _r2996); }); PVal _r2995 = pn_str(" = "); pn_add(_l2995, _r2995); }); PVal _r2994 = pv_obj; pn_add(_l2994, _r2994); }); PVal _r2993 = pn_str("; PVal _i"); pn_add(_l2993, _r2993); }); PVal _r2992 = pv_t; pn_add(_l2992, _r2992); }); PVal _r2991 = pn_str(" = "); pn_add(_l2991, _r2991); }); PVal _r2990 = pv_idx; pn_add(_l2990, _r2990); }); PVal _r2989 = pn_str("; pn_set(_o"); pn_add(_l2989, _r2989); }); PVal _r2988 = pv_t; pn_add(_l2988, _r2988); }); PVal _r2987 = pn_str(", _i"); pn_add(_l2987, _r2987); }); PVal _r2986 = pv_t; pn_add(_l2986, _r2986); }); PVal _r2985 = pn_str(", "); pn_add(_l2985, _r2985); }); PVal _r2984 = pv_comb; pn_add(_l2984, _r2984); }); PVal _r2983 = pn_str("); }\n"); pn_add(_l2983, _r2983); });
    }
    if (pn_truthy(({ PVal _l2998 = pn_get(pv_tgt, pn_str("k")); PVal _r2998 = pn_str("Field"); pn_bool(pn_eq(_l2998, _r2998)); }))) {
      PVal pv_obj = pf_m8_emit_full_expr(pv_state, pn_get(pv_tgt, pn_str("obj")));
      PVal pv_key = ({ PVal _l2999 = ({ PVal _l3000 = pn_str("pn_str(\""); PVal _r3000 = pf_m8_c_str_escape(pn_get(pv_tgt, pn_str("name"))); pn_add(_l3000, _r3000); }); PVal _r2999 = pn_str("\")"); pn_add(_l2999, _r2999); });
      if (pn_truthy(({ PVal _l3001 = pv_op; PVal _r3001 = pn_str("="); pn_bool(pn_eq(_l3001, _r3001)); }))) {
        return ({ PVal _l3002 = ({ PVal _l3003 = ({ PVal _l3004 = ({ PVal _l3005 = ({ PVal _l3006 = ({ PVal _l3007 = ({ PVal _l3008 = pv_indent; PVal _r3008 = pn_str("pn_dict_set("); pn_add(_l3008, _r3008); }); PVal _r3007 = pv_obj; pn_add(_l3007, _r3007); }); PVal _r3006 = pn_str(", "); pn_add(_l3006, _r3006); }); PVal _r3005 = pv_key; pn_add(_l3005, _r3005); }); PVal _r3004 = pn_str(", "); pn_add(_l3004, _r3004); }); PVal _r3003 = pv_rhs; pn_add(_l3003, _r3003); }); PVal _r3002 = pn_str(");\n"); pn_add(_l3002, _r3002); });
      }
      PVal pv_t = pf_m8_next_tmp(pv_state);
      PVal pv_comb = ({ PVal _l3009 = ({ PVal _l3010 = ({ PVal _l3011 = ({ PVal _l3012 = ({ PVal _l3013 = ({ PVal _l3014 = pn_str("pn_add(pn_get(_o"); PVal _r3014 = pv_t; pn_add(_l3014, _r3014); }); PVal _r3013 = pn_str(", "); pn_add(_l3013, _r3013); }); PVal _r3012 = pv_key; pn_add(_l3012, _r3012); }); PVal _r3011 = pn_str("), "); pn_add(_l3011, _r3011); }); PVal _r3010 = pv_rhs; pn_add(_l3010, _r3010); }); PVal _r3009 = pn_str(")"); pn_add(_l3009, _r3009); });
      if (pn_truthy(({ PVal _l3015 = pv_op; PVal _r3015 = pn_str("-="); pn_bool(pn_eq(_l3015, _r3015)); }))) {
        pv_comb = ({ PVal _l3016 = ({ PVal _l3017 = ({ PVal _l3018 = ({ PVal _l3019 = ({ PVal _l3020 = ({ PVal _l3021 = pn_str("pn_sub(pn_get(_o"); PVal _r3021 = pv_t; pn_add(_l3021, _r3021); }); PVal _r3020 = pn_str(", "); pn_add(_l3020, _r3020); }); PVal _r3019 = pv_key; pn_add(_l3019, _r3019); }); PVal _r3018 = pn_str("), "); pn_add(_l3018, _r3018); }); PVal _r3017 = pv_rhs; pn_add(_l3017, _r3017); }); PVal _r3016 = pn_str(")"); pn_add(_l3016, _r3016); });
      }
      if (pn_truthy(({ PVal _l3022 = pv_op; PVal _r3022 = pn_str("*="); pn_bool(pn_eq(_l3022, _r3022)); }))) {
        pv_comb = ({ PVal _l3023 = ({ PVal _l3024 = ({ PVal _l3025 = ({ PVal _l3026 = ({ PVal _l3027 = ({ PVal _l3028 = pn_str("pn_mul(pn_get(_o"); PVal _r3028 = pv_t; pn_add(_l3028, _r3028); }); PVal _r3027 = pn_str(", "); pn_add(_l3027, _r3027); }); PVal _r3026 = pv_key; pn_add(_l3026, _r3026); }); PVal _r3025 = pn_str("), "); pn_add(_l3025, _r3025); }); PVal _r3024 = pv_rhs; pn_add(_l3024, _r3024); }); PVal _r3023 = pn_str(")"); pn_add(_l3023, _r3023); });
      }
      if (pn_truthy(({ PVal _l3029 = pv_op; PVal _r3029 = pn_str("/="); pn_bool(pn_eq(_l3029, _r3029)); }))) {
        pv_comb = ({ PVal _l3030 = ({ PVal _l3031 = ({ PVal _l3032 = ({ PVal _l3033 = ({ PVal _l3034 = ({ PVal _l3035 = pn_str("pn_div(pn_get(_o"); PVal _r3035 = pv_t; pn_add(_l3035, _r3035); }); PVal _r3034 = pn_str(", "); pn_add(_l3034, _r3034); }); PVal _r3033 = pv_key; pn_add(_l3033, _r3033); }); PVal _r3032 = pn_str("), "); pn_add(_l3032, _r3032); }); PVal _r3031 = pv_rhs; pn_add(_l3031, _r3031); }); PVal _r3030 = pn_str(")"); pn_add(_l3030, _r3030); });
      }
      return ({ PVal _l3036 = ({ PVal _l3037 = ({ PVal _l3038 = ({ PVal _l3039 = ({ PVal _l3040 = ({ PVal _l3041 = ({ PVal _l3042 = ({ PVal _l3043 = ({ PVal _l3044 = ({ PVal _l3045 = ({ PVal _l3046 = pv_indent; PVal _r3046 = pn_str("{ PVal _o"); pn_add(_l3046, _r3046); }); PVal _r3045 = pv_t; pn_add(_l3045, _r3045); }); PVal _r3044 = pn_str(" = "); pn_add(_l3044, _r3044); }); PVal _r3043 = pv_obj; pn_add(_l3043, _r3043); }); PVal _r3042 = pn_str("; pn_dict_set(_o"); pn_add(_l3042, _r3042); }); PVal _r3041 = pv_t; pn_add(_l3041, _r3041); }); PVal _r3040 = pn_str(", "); pn_add(_l3040, _r3040); }); PVal _r3039 = pv_key; pn_add(_l3039, _r3039); }); PVal _r3038 = pn_str(", "); pn_add(_l3038, _r3038); }); PVal _r3037 = pv_comb; pn_add(_l3037, _r3037); }); PVal _r3036 = pn_str("); }\n"); pn_add(_l3036, _r3036); });
    }
    return pn_str("");
  }
  if (pn_truthy(({ PVal _l3047 = pv_k; PVal _r3047 = pn_str("Return"); pn_bool(pn_eq(_l3047, _r3047)); }))) {
    PVal pv_uw = pf_m8_emit_unwind(pv_state, ({ PVal _l3048 = pv_indent; PVal _r3048 = pn_str("  "); pn_add(_l3048, _r3048); }), pn_bool(1));
    if (pn_truthy(({ PVal _l3049 = pn_len(pv_uw); PVal _r3049 = pn_int(0LL); pn_bool(pn_eq(_l3049, _r3049)); }))) {
      if (pn_truthy(({ PVal _l3050 = pn_get(pv_s, pn_str("val")); PVal _r3050 = pn_null(); pn_bool(pn_eq(_l3050, _r3050)); }))) {
        return ({ PVal _l3051 = pv_indent; PVal _r3051 = pn_str("return pn_null();\n"); pn_add(_l3051, _r3051); });
      }
      return ({ PVal _l3052 = ({ PVal _l3053 = ({ PVal _l3054 = pv_indent; PVal _r3054 = pn_str("return "); pn_add(_l3054, _r3054); }); PVal _r3053 = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l3053, _r3053); }); PVal _r3052 = pn_str(";\n"); pn_add(_l3052, _r3052); });
    }
    if (pn_truthy(({ PVal _l3055 = pn_get(pv_s, pn_str("val")); PVal _r3055 = pn_null(); pn_bool(pn_eq(_l3055, _r3055)); }))) {
      return ({ PVal _l3056 = ({ PVal _l3057 = ({ PVal _l3058 = ({ PVal _l3059 = ({ PVal _l3060 = ({ PVal _l3061 = pv_indent; PVal _r3061 = pn_str("{\n"); pn_add(_l3061, _r3061); }); PVal _r3060 = pv_uw; pn_add(_l3060, _r3060); }); PVal _r3059 = pv_indent; pn_add(_l3059, _r3059); }); PVal _r3058 = pn_str("  return pn_null();\n"); pn_add(_l3058, _r3058); }); PVal _r3057 = pv_indent; pn_add(_l3057, _r3057); }); PVal _r3056 = pn_str("}\n"); pn_add(_l3056, _r3056); });
    }
    return ({ PVal _l3062 = ({ PVal _l3063 = ({ PVal _l3064 = ({ PVal _l3065 = ({ PVal _l3066 = ({ PVal _l3067 = ({ PVal _l3068 = ({ PVal _l3069 = ({ PVal _l3070 = ({ PVal _l3071 = pv_indent; PVal _r3071 = pn_str("{\n"); pn_add(_l3071, _r3071); }); PVal _r3070 = pv_indent; pn_add(_l3070, _r3070); }); PVal _r3069 = pn_str("  PVal _rv = "); pn_add(_l3069, _r3069); }); PVal _r3068 = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l3068, _r3068); }); PVal _r3067 = pn_str(";\n"); pn_add(_l3067, _r3067); }); PVal _r3066 = pv_uw; pn_add(_l3066, _r3066); }); PVal _r3065 = pv_indent; pn_add(_l3065, _r3065); }); PVal _r3064 = pn_str("  return _rv;\n"); pn_add(_l3064, _r3064); }); PVal _r3063 = pv_indent; pn_add(_l3063, _r3063); }); PVal _r3062 = pn_str("}\n"); pn_add(_l3062, _r3062); });
  }
  if (pn_truthy(({ PVal _l3072 = pv_k; PVal _r3072 = pn_str("Break"); pn_bool(pn_eq(_l3072, _r3072)); }))) {
    PVal pv_uw = pf_m8_emit_unwind(pv_state, pv_indent, pn_bool(0));
    return ({ PVal _l3073 = ({ PVal _l3074 = pv_uw; PVal _r3074 = pv_indent; pn_add(_l3074, _r3074); }); PVal _r3073 = pn_str("break;\n"); pn_add(_l3073, _r3073); });
  }
  if (pn_truthy(({ PVal _l3075 = pv_k; PVal _r3075 = pn_str("Continue"); pn_bool(pn_eq(_l3075, _r3075)); }))) {
    PVal pv_uw = pf_m8_emit_unwind(pv_state, pv_indent, pn_bool(0));
    return ({ PVal _l3076 = ({ PVal _l3077 = pv_uw; PVal _r3077 = pv_indent; pn_add(_l3077, _r3077); }); PVal _r3076 = pn_str("continue;\n"); pn_add(_l3076, _r3076); });
  }
  if (pn_truthy(({ PVal _l3078 = pv_k; PVal _r3078 = pn_str("Throw"); pn_bool(pn_eq(_l3078, _r3078)); }))) {
    return ({ PVal _l3079 = ({ PVal _l3080 = ({ PVal _l3081 = pv_indent; PVal _r3081 = pn_str("pn_throw_val("); pn_add(_l3081, _r3081); }); PVal _r3080 = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l3080, _r3080); }); PVal _r3079 = pn_str(");\n"); pn_add(_l3079, _r3079); });
  }
  if (pn_truthy(({ PVal _l3082 = pv_k; PVal _r3082 = pn_str("Try"); pn_bool(pn_eq(_l3082, _r3082)); }))) {
    PVal pv_t = pf_m8_next_tmp(pv_state);
    PVal pv_hc = ({ PVal _a3083 = pn_dict_has(pv_s, pn_str("has_catch")); pn_truthy(_a3083) ? (pn_get(pv_s, pn_str("has_catch"))) : _a3083; });
    PVal pv_fin = pn_list_new();
    if (pn_truthy(pn_dict_has(pv_s, pn_str("finally")))) {
      pv_fin = pn_get(pv_s, pn_str("finally"));
    }
    PVal pv_hf = ({ PVal _l3084 = pn_len(pv_fin); PVal _r3084 = pn_int(0LL); pn_bool(pn_cmp(_l3084, _r3084) > 0); });
    PVal pv_ld = pn_get(pv_state, pn_str("loop_depth"));
    PVal pv_out = pn_str("");
    if (pn_truthy(pn_bool(!pn_truthy(pv_hf)))) {
      pv_out = ({ PVal _l3085 = ({ PVal _l3086 = ({ PVal _l3087 = ({ PVal _l3088 = ({ PVal _l3089 = ({ PVal _l3090 = ({ PVal _l3091 = pv_indent; PVal _r3091 = pn_str("{ jmp_buf _jb"); pn_add(_l3091, _r3091); }); PVal _r3090 = pv_t; pn_add(_l3090, _r3090); }); PVal _r3089 = pn_str("; pn_try_stack[pn_try_top++] = &_jb"); pn_add(_l3089, _r3089); }); PVal _r3088 = pv_t; pn_add(_l3088, _r3088); }); PVal _r3087 = pn_str("; if (setjmp(_jb"); pn_add(_l3087, _r3087); }); PVal _r3086 = pv_t; pn_add(_l3086, _r3086); }); PVal _r3085 = pn_str(") == 0) {\n"); pn_add(_l3085, _r3085); });
      (void)(pn_list_push(pn_get(pv_state, pn_str("try_frames")), ({ PVal _d3092 = pn_dict_new(); pn_dict_set(_d3092, pn_str("loop_depth"), pv_ld); pn_dict_set(_d3092, pn_str("fin"), pn_list_new()); pn_dict_set(_d3092, pn_str("has_jb"), pn_bool(1)); _d3092; })));
      PVal pv_i = pn_int(0LL);
      while (pn_truthy(({ PVal _l3093 = pv_i; PVal _r3093 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l3093, _r3093) < 0); }))) {
        pv_out = ({ PVal _l3094 = pv_out; PVal _r3094 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l3095 = pv_indent; PVal _r3095 = pn_str("  "); pn_add(_l3095, _r3095); }), pn_bool(0)); pn_add(_l3094, _r3094); });
        pv_i = ({ PVal _l3096 = pv_i; PVal _r3096 = pn_int(1LL); pn_add(_l3096, _r3096); });
      }
      (void)(pn_list_pop(pn_get(pv_state, pn_str("try_frames"))));
      pv_out = ({ PVal _l3097 = ({ PVal _l3098 = pv_out; PVal _r3098 = pv_indent; pn_add(_l3098, _r3098); }); PVal _r3097 = pn_str("  pn_try_top--;\n"); pn_add(_l3097, _r3097); });
      pv_out = ({ PVal _l3099 = ({ PVal _l3100 = pv_out; PVal _r3100 = pv_indent; pn_add(_l3100, _r3100); }); PVal _r3099 = pn_str("} else {\n"); pn_add(_l3099, _r3099); });
      if (pn_truthy(({ PVal _o3101 = pv_hc; pn_truthy(_o3101) ? _o3101 : (({ PVal _l3102 = pn_len(pn_get(pv_s, pn_str("catch"))); PVal _r3102 = pn_int(0LL); pn_bool(pn_cmp(_l3102, _r3102) > 0); })); }))) {
        pv_out = ({ PVal _l3103 = ({ PVal _l3104 = ({ PVal _l3105 = ({ PVal _l3106 = pv_out; PVal _r3106 = pv_indent; pn_add(_l3106, _r3106); }); PVal _r3105 = pn_str("  PVal "); pn_add(_l3105, _r3105); }); PVal _r3104 = pf_m8_c_var(pn_get(pv_s, pn_str("err"))); pn_add(_l3104, _r3104); }); PVal _r3103 = pn_str(" = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;\n"); pn_add(_l3103, _r3103); });
        PVal pv_j = pn_int(0LL);
        while (pn_truthy(({ PVal _l3107 = pv_j; PVal _r3107 = pn_len(pn_get(pv_s, pn_str("catch"))); pn_bool(pn_cmp(_l3107, _r3107) < 0); }))) {
          pv_out = ({ PVal _l3108 = pv_out; PVal _r3108 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("catch")), pv_j), ({ PVal _l3109 = pv_indent; PVal _r3109 = pn_str("  "); pn_add(_l3109, _r3109); }), pn_bool(0)); pn_add(_l3108, _r3108); });
          pv_j = ({ PVal _l3110 = pv_j; PVal _r3110 = pn_int(1LL); pn_add(_l3110, _r3110); });
        }
      } else {
        pv_out = ({ PVal _l3111 = ({ PVal _l3112 = pv_out; PVal _r3112 = pv_indent; pn_add(_l3112, _r3112); }); PVal _r3111 = pn_str("  if (pn_thrown_msg) pn_die(pn_thrown_msg); else pn_throw_val(pn_thrown_val);\n"); pn_add(_l3111, _r3111); });
      }
      return ({ PVal _l3113 = ({ PVal _l3114 = pv_out; PVal _r3114 = pv_indent; pn_add(_l3114, _r3114); }); PVal _r3113 = pn_str("} }\n"); pn_add(_l3113, _r3113); });
    }
    pv_out = ({ PVal _l3115 = ({ PVal _l3116 = ({ PVal _l3117 = ({ PVal _l3118 = ({ PVal _l3119 = ({ PVal _l3120 = ({ PVal _l3121 = ({ PVal _l3122 = ({ PVal _l3123 = pv_indent; PVal _r3123 = pn_str("{ jmp_buf _jb"); pn_add(_l3123, _r3123); }); PVal _r3122 = pv_t; pn_add(_l3122, _r3122); }); PVal _r3121 = pn_str("; int _rt"); pn_add(_l3121, _r3121); }); PVal _r3120 = pv_t; pn_add(_l3120, _r3120); }); PVal _r3119 = pn_str(" = 0; const char *_sm"); pn_add(_l3119, _r3119); }); PVal _r3118 = pv_t; pn_add(_l3118, _r3118); }); PVal _r3117 = pn_str(" = NULL; PVal _sv"); pn_add(_l3117, _r3117); }); PVal _r3116 = pv_t; pn_add(_l3116, _r3116); }); PVal _r3115 = pn_str(" = pn_null();\n"); pn_add(_l3115, _r3115); });
    pv_out = ({ PVal _l3124 = ({ PVal _l3125 = ({ PVal _l3126 = ({ PVal _l3127 = pv_out; PVal _r3127 = pv_indent; pn_add(_l3127, _r3127); }); PVal _r3126 = pn_str("  pn_try_stack[pn_try_top++] = &_jb"); pn_add(_l3126, _r3126); }); PVal _r3125 = pv_t; pn_add(_l3125, _r3125); }); PVal _r3124 = pn_str(";\n"); pn_add(_l3124, _r3124); });
    pv_out = ({ PVal _l3128 = ({ PVal _l3129 = ({ PVal _l3130 = ({ PVal _l3131 = pv_out; PVal _r3131 = pv_indent; pn_add(_l3131, _r3131); }); PVal _r3130 = pn_str("  if (setjmp(_jb"); pn_add(_l3130, _r3130); }); PVal _r3129 = pv_t; pn_add(_l3129, _r3129); }); PVal _r3128 = pn_str(") == 0) {\n"); pn_add(_l3128, _r3128); });
    (void)(pn_list_push(pn_get(pv_state, pn_str("try_frames")), ({ PVal _d3132 = pn_dict_new(); pn_dict_set(_d3132, pn_str("loop_depth"), pv_ld); pn_dict_set(_d3132, pn_str("fin"), pv_fin); pn_dict_set(_d3132, pn_str("has_jb"), pn_bool(1)); _d3132; })));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3133 = pv_i; PVal _r3133 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l3133, _r3133) < 0); }))) {
      pv_out = ({ PVal _l3134 = pv_out; PVal _r3134 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l3135 = pv_indent; PVal _r3135 = pn_str("    "); pn_add(_l3135, _r3135); }), pn_bool(0)); pn_add(_l3134, _r3134); });
      pv_i = ({ PVal _l3136 = pv_i; PVal _r3136 = pn_int(1LL); pn_add(_l3136, _r3136); });
    }
    (void)(pn_list_pop(pn_get(pv_state, pn_str("try_frames"))));
    pv_out = ({ PVal _l3137 = ({ PVal _l3138 = pv_out; PVal _r3138 = pv_indent; pn_add(_l3138, _r3138); }); PVal _r3137 = pn_str("    pn_try_top--;\n"); pn_add(_l3137, _r3137); });
    pv_out = ({ PVal _l3139 = ({ PVal _l3140 = pv_out; PVal _r3140 = pv_indent; pn_add(_l3140, _r3140); }); PVal _r3139 = pn_str("  } else {\n"); pn_add(_l3139, _r3139); });
    if (pn_truthy(({ PVal _o3141 = pv_hc; pn_truthy(_o3141) ? _o3141 : (({ PVal _l3142 = pn_len(pn_get(pv_s, pn_str("catch"))); PVal _r3142 = pn_int(0LL); pn_bool(pn_cmp(_l3142, _r3142) > 0); })); }))) {
      pv_out = ({ PVal _l3143 = ({ PVal _l3144 = ({ PVal _l3145 = ({ PVal _l3146 = pv_out; PVal _r3146 = pv_indent; pn_add(_l3146, _r3146); }); PVal _r3145 = pn_str("    PVal "); pn_add(_l3145, _r3145); }); PVal _r3144 = pf_m8_c_var(pn_get(pv_s, pn_str("err"))); pn_add(_l3144, _r3144); }); PVal _r3143 = pn_str(" = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;\n"); pn_add(_l3143, _r3143); });
      pv_out = ({ PVal _l3147 = ({ PVal _l3148 = ({ PVal _l3149 = ({ PVal _l3150 = pv_out; PVal _r3150 = pv_indent; pn_add(_l3150, _r3150); }); PVal _r3149 = pn_str("    jmp_buf _jbc"); pn_add(_l3149, _r3149); }); PVal _r3148 = pv_t; pn_add(_l3148, _r3148); }); PVal _r3147 = pn_str(";\n"); pn_add(_l3147, _r3147); });
      pv_out = ({ PVal _l3151 = ({ PVal _l3152 = ({ PVal _l3153 = ({ PVal _l3154 = pv_out; PVal _r3154 = pv_indent; pn_add(_l3154, _r3154); }); PVal _r3153 = pn_str("    pn_try_stack[pn_try_top++] = &_jbc"); pn_add(_l3153, _r3153); }); PVal _r3152 = pv_t; pn_add(_l3152, _r3152); }); PVal _r3151 = pn_str(";\n"); pn_add(_l3151, _r3151); });
      pv_out = ({ PVal _l3155 = ({ PVal _l3156 = ({ PVal _l3157 = ({ PVal _l3158 = pv_out; PVal _r3158 = pv_indent; pn_add(_l3158, _r3158); }); PVal _r3157 = pn_str("    if (setjmp(_jbc"); pn_add(_l3157, _r3157); }); PVal _r3156 = pv_t; pn_add(_l3156, _r3156); }); PVal _r3155 = pn_str(") == 0) {\n"); pn_add(_l3155, _r3155); });
      (void)(pn_list_push(pn_get(pv_state, pn_str("try_frames")), ({ PVal _d3159 = pn_dict_new(); pn_dict_set(_d3159, pn_str("loop_depth"), pv_ld); pn_dict_set(_d3159, pn_str("fin"), pv_fin); pn_dict_set(_d3159, pn_str("has_jb"), pn_bool(1)); _d3159; })));
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l3160 = pv_j; PVal _r3160 = pn_len(pn_get(pv_s, pn_str("catch"))); pn_bool(pn_cmp(_l3160, _r3160) < 0); }))) {
        pv_out = ({ PVal _l3161 = pv_out; PVal _r3161 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("catch")), pv_j), ({ PVal _l3162 = pv_indent; PVal _r3162 = pn_str("      "); pn_add(_l3162, _r3162); }), pn_bool(0)); pn_add(_l3161, _r3161); });
        pv_j = ({ PVal _l3163 = pv_j; PVal _r3163 = pn_int(1LL); pn_add(_l3163, _r3163); });
      }
      (void)(pn_list_pop(pn_get(pv_state, pn_str("try_frames"))));
      pv_out = ({ PVal _l3164 = ({ PVal _l3165 = pv_out; PVal _r3165 = pv_indent; pn_add(_l3165, _r3165); }); PVal _r3164 = pn_str("      pn_try_top--;\n"); pn_add(_l3164, _r3164); });
      pv_out = ({ PVal _l3166 = ({ PVal _l3167 = pv_out; PVal _r3167 = pv_indent; pn_add(_l3167, _r3167); }); PVal _r3166 = pn_str("    } else {\n"); pn_add(_l3166, _r3166); });
      pv_out = ({ PVal _l3168 = ({ PVal _l3169 = ({ PVal _l3170 = ({ PVal _l3171 = ({ PVal _l3172 = ({ PVal _l3173 = ({ PVal _l3174 = ({ PVal _l3175 = pv_out; PVal _r3175 = pv_indent; pn_add(_l3175, _r3175); }); PVal _r3174 = pn_str("      _rt"); pn_add(_l3174, _r3174); }); PVal _r3173 = pv_t; pn_add(_l3173, _r3173); }); PVal _r3172 = pn_str(" = 1; _sm"); pn_add(_l3172, _r3172); }); PVal _r3171 = pv_t; pn_add(_l3171, _r3171); }); PVal _r3170 = pn_str(" = pn_thrown_msg; _sv"); pn_add(_l3170, _r3170); }); PVal _r3169 = pv_t; pn_add(_l3169, _r3169); }); PVal _r3168 = pn_str(" = pn_thrown_val;\n"); pn_add(_l3168, _r3168); });
      pv_out = ({ PVal _l3176 = ({ PVal _l3177 = pv_out; PVal _r3177 = pv_indent; pn_add(_l3177, _r3177); }); PVal _r3176 = pn_str("    }\n"); pn_add(_l3176, _r3176); });
    } else {
      pv_out = ({ PVal _l3178 = ({ PVal _l3179 = ({ PVal _l3180 = ({ PVal _l3181 = ({ PVal _l3182 = ({ PVal _l3183 = ({ PVal _l3184 = ({ PVal _l3185 = pv_out; PVal _r3185 = pv_indent; pn_add(_l3185, _r3185); }); PVal _r3184 = pn_str("    _rt"); pn_add(_l3184, _r3184); }); PVal _r3183 = pv_t; pn_add(_l3183, _r3183); }); PVal _r3182 = pn_str(" = 1; _sm"); pn_add(_l3182, _r3182); }); PVal _r3181 = pv_t; pn_add(_l3181, _r3181); }); PVal _r3180 = pn_str(" = pn_thrown_msg; _sv"); pn_add(_l3180, _r3180); }); PVal _r3179 = pv_t; pn_add(_l3179, _r3179); }); PVal _r3178 = pn_str(" = pn_thrown_val;\n"); pn_add(_l3178, _r3178); });
    }
    pv_out = ({ PVal _l3186 = ({ PVal _l3187 = pv_out; PVal _r3187 = pv_indent; pn_add(_l3187, _r3187); }); PVal _r3186 = pn_str("  }\n"); pn_add(_l3186, _r3186); });
    PVal pv_fi = pn_int(0LL);
    while (pn_truthy(({ PVal _l3188 = pv_fi; PVal _r3188 = pn_len(pv_fin); pn_bool(pn_cmp(_l3188, _r3188) < 0); }))) {
      pv_out = ({ PVal _l3189 = pv_out; PVal _r3189 = pf_m8_emit_full_stmt(pv_state, pn_get(pv_fin, pv_fi), ({ PVal _l3190 = pv_indent; PVal _r3190 = pn_str("  "); pn_add(_l3190, _r3190); }), pn_bool(0)); pn_add(_l3189, _r3189); });
      pv_fi = ({ PVal _l3191 = pv_fi; PVal _r3191 = pn_int(1LL); pn_add(_l3191, _r3191); });
    }
    pv_out = ({ PVal _l3192 = ({ PVal _l3193 = ({ PVal _l3194 = ({ PVal _l3195 = ({ PVal _l3196 = ({ PVal _l3197 = ({ PVal _l3198 = ({ PVal _l3199 = ({ PVal _l3200 = ({ PVal _l3201 = pv_out; PVal _r3201 = pv_indent; pn_add(_l3201, _r3201); }); PVal _r3200 = pn_str("  if (_rt"); pn_add(_l3200, _r3200); }); PVal _r3199 = pv_t; pn_add(_l3199, _r3199); }); PVal _r3198 = pn_str(") { if (_sm"); pn_add(_l3198, _r3198); }); PVal _r3197 = pv_t; pn_add(_l3197, _r3197); }); PVal _r3196 = pn_str(") pn_die(_sm"); pn_add(_l3196, _r3196); }); PVal _r3195 = pv_t; pn_add(_l3195, _r3195); }); PVal _r3194 = pn_str("); else pn_throw_val(_sv"); pn_add(_l3194, _r3194); }); PVal _r3193 = pv_t; pn_add(_l3193, _r3193); }); PVal _r3192 = pn_str("); }\n"); pn_add(_l3192, _r3192); });
    return ({ PVal _l3202 = ({ PVal _l3203 = pv_out; PVal _r3203 = pv_indent; pn_add(_l3203, _r3203); }); PVal _r3202 = pn_str("}\n"); pn_add(_l3202, _r3202); });
  }
  if (pn_truthy(({ PVal _l3204 = pv_k; PVal _r3204 = pn_str("Assert"); pn_bool(pn_eq(_l3204, _r3204)); }))) {
    return ({ PVal _l3205 = ({ PVal _l3206 = ({ PVal _l3207 = pv_indent; PVal _r3207 = pn_str("if (!pn_truthy("); pn_add(_l3207, _r3207); }); PVal _r3206 = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l3206, _r3206); }); PVal _r3205 = pn_str(")) pn_die(\"assertion failed\");\n"); pn_add(_l3205, _r3205); });
  }
  if (pn_truthy(({ PVal _l3208 = pv_k; PVal _r3208 = pn_str("If"); pn_bool(pn_eq(_l3208, _r3208)); }))) {
    PVal pv_out = ({ PVal _l3209 = ({ PVal _l3210 = ({ PVal _l3211 = pv_indent; PVal _r3211 = pn_str("if (pn_truthy("); pn_add(_l3211, _r3211); }); PVal _r3210 = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l3210, _r3210); }); PVal _r3209 = pn_str(")) {\n"); pn_add(_l3209, _r3209); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3212 = pv_i; PVal _r3212 = pn_len(pn_get(pv_s, pn_str("then"))); pn_bool(pn_cmp(_l3212, _r3212) < 0); }))) {
      pv_out = ({ PVal _l3213 = pv_out; PVal _r3213 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("then")), pv_i), ({ PVal _l3214 = pv_indent; PVal _r3214 = pn_str("  "); pn_add(_l3214, _r3214); }), pn_bool(0)); pn_add(_l3213, _r3213); });
      pv_i = ({ PVal _l3215 = pv_i; PVal _r3215 = pn_int(1LL); pn_add(_l3215, _r3215); });
    }
    pv_out = ({ PVal _l3216 = ({ PVal _l3217 = pv_out; PVal _r3217 = pv_indent; pn_add(_l3217, _r3217); }); PVal _r3216 = pn_str("}"); pn_add(_l3216, _r3216); });
    if (pn_truthy(({ PVal _l3218 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r3218 = pn_int(0LL); pn_bool(pn_cmp(_l3218, _r3218) > 0); }))) {
      pv_out = ({ PVal _l3219 = pv_out; PVal _r3219 = pn_str(" else {\n"); pn_add(_l3219, _r3219); });
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l3220 = pv_j; PVal _r3220 = pn_len(pn_get(pv_s, pn_str("else"))); pn_bool(pn_cmp(_l3220, _r3220) < 0); }))) {
        pv_out = ({ PVal _l3221 = pv_out; PVal _r3221 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("else")), pv_j), ({ PVal _l3222 = pv_indent; PVal _r3222 = pn_str("  "); pn_add(_l3222, _r3222); }), pn_bool(0)); pn_add(_l3221, _r3221); });
        pv_j = ({ PVal _l3223 = pv_j; PVal _r3223 = pn_int(1LL); pn_add(_l3223, _r3223); });
      }
      pv_out = ({ PVal _l3224 = ({ PVal _l3225 = pv_out; PVal _r3225 = pv_indent; pn_add(_l3225, _r3225); }); PVal _r3224 = pn_str("}"); pn_add(_l3224, _r3224); });
    }
    return ({ PVal _l3226 = pv_out; PVal _r3226 = pn_str("\n"); pn_add(_l3226, _r3226); });
  }
  if (pn_truthy(({ PVal _l3227 = pv_k; PVal _r3227 = pn_str("While"); pn_bool(pn_eq(_l3227, _r3227)); }))) {
    PVal pv_out = ({ PVal _l3228 = ({ PVal _l3229 = ({ PVal _l3230 = pv_indent; PVal _r3230 = pn_str("while (pn_truthy("); pn_add(_l3230, _r3230); }); PVal _r3229 = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l3229, _r3229); }); PVal _r3228 = pn_str(")) {\n"); pn_add(_l3228, _r3228); });
    pn_set(pv_state, pn_str("loop_depth"), ({ PVal _l3231 = pn_get(pv_state, pn_str("loop_depth")); PVal _r3231 = pn_int(1LL); pn_add(_l3231, _r3231); }));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3232 = pv_i; PVal _r3232 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l3232, _r3232) < 0); }))) {
      pv_out = ({ PVal _l3233 = pv_out; PVal _r3233 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l3234 = pv_indent; PVal _r3234 = pn_str("  "); pn_add(_l3234, _r3234); }), pn_bool(0)); pn_add(_l3233, _r3233); });
      pv_i = ({ PVal _l3235 = pv_i; PVal _r3235 = pn_int(1LL); pn_add(_l3235, _r3235); });
    }
    pn_set(pv_state, pn_str("loop_depth"), ({ PVal _l3236 = pn_get(pv_state, pn_str("loop_depth")); PVal _r3236 = pn_int(1LL); pn_sub(_l3236, _r3236); }));
    return ({ PVal _l3237 = ({ PVal _l3238 = pv_out; PVal _r3238 = pv_indent; pn_add(_l3238, _r3238); }); PVal _r3237 = pn_str("}\n"); pn_add(_l3237, _r3237); });
  }
  if (pn_truthy(({ PVal _l3239 = pv_k; PVal _r3239 = pn_str("For"); pn_bool(pn_eq(_l3239, _r3239)); }))) {
    PVal pv_t = pf_m8_next_tmp(pv_state);
    PVal pv_it_expr = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("iter")));
    PVal pv_out = ({ PVal _l3240 = ({ PVal _l3241 = ({ PVal _l3242 = ({ PVal _l3243 = ({ PVal _l3244 = ({ PVal _l3245 = ({ PVal _l3246 = ({ PVal _l3247 = ({ PVal _l3248 = ({ PVal _l3249 = ({ PVal _l3250 = ({ PVal _l3251 = ({ PVal _l3252 = ({ PVal _l3253 = ({ PVal _l3254 = ({ PVal _l3255 = ({ PVal _l3256 = ({ PVal _l3257 = ({ PVal _l3258 = pv_indent; PVal _r3258 = pn_str("{ PVal _it"); pn_add(_l3258, _r3258); }); PVal _r3257 = pv_t; pn_add(_l3257, _r3257); }); PVal _r3256 = pn_str(" = pn_iter_keys("); pn_add(_l3256, _r3256); }); PVal _r3255 = pv_it_expr; pn_add(_l3255, _r3255); }); PVal _r3254 = pn_str("); for (int64_t _i"); pn_add(_l3254, _r3254); }); PVal _r3253 = pv_t; pn_add(_l3253, _r3253); }); PVal _r3252 = pn_str(" = 0; _i"); pn_add(_l3252, _r3252); }); PVal _r3251 = pv_t; pn_add(_l3251, _r3251); }); PVal _r3250 = pn_str(" < _it"); pn_add(_l3250, _r3250); }); PVal _r3249 = pv_t; pn_add(_l3249, _r3249); }); PVal _r3248 = pn_str(".u.l->len; _i"); pn_add(_l3248, _r3248); }); PVal _r3247 = pv_t; pn_add(_l3247, _r3247); }); PVal _r3246 = pn_str("++) { PVal "); pn_add(_l3246, _r3246); }); PVal _r3245 = pf_m8_c_var(pn_get(pv_s, pn_str("var"))); pn_add(_l3245, _r3245); }); PVal _r3244 = pn_str(" = _it"); pn_add(_l3244, _r3244); }); PVal _r3243 = pv_t; pn_add(_l3243, _r3243); }); PVal _r3242 = pn_str(".u.l->items[_i"); pn_add(_l3242, _r3242); }); PVal _r3241 = pv_t; pn_add(_l3241, _r3241); }); PVal _r3240 = pn_str("];\n"); pn_add(_l3240, _r3240); });
    pn_set(pv_state, pn_str("loop_depth"), ({ PVal _l3259 = pn_get(pv_state, pn_str("loop_depth")); PVal _r3259 = pn_int(1LL); pn_add(_l3259, _r3259); }));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3260 = pv_i; PVal _r3260 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l3260, _r3260) < 0); }))) {
      pv_out = ({ PVal _l3261 = pv_out; PVal _r3261 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l3262 = pv_indent; PVal _r3262 = pn_str("  "); pn_add(_l3262, _r3262); }), pn_bool(0)); pn_add(_l3261, _r3261); });
      pv_i = ({ PVal _l3263 = pv_i; PVal _r3263 = pn_int(1LL); pn_add(_l3263, _r3263); });
    }
    pn_set(pv_state, pn_str("loop_depth"), ({ PVal _l3264 = pn_get(pv_state, pn_str("loop_depth")); PVal _r3264 = pn_int(1LL); pn_sub(_l3264, _r3264); }));
    return ({ PVal _l3265 = ({ PVal _l3266 = pv_out; PVal _r3266 = pv_indent; pn_add(_l3266, _r3266); }); PVal _r3265 = pn_str("} }\n"); pn_add(_l3265, _r3265); });
  }
  if (pn_truthy(({ PVal _l3267 = pv_k; PVal _r3267 = pn_str("Match"); pn_bool(pn_eq(_l3267, _r3267)); }))) {
    PVal pv_t = pf_m8_next_tmp(pv_state);
    PVal pv_mv = ({ PVal _l3268 = pn_str("_mv"); PVal _r3268 = pv_t; pn_add(_l3268, _r3268); });
    PVal pv_parts = pn_list_new();
    (void)(pn_list_push(pv_parts, ({ PVal _l3269 = ({ PVal _l3270 = ({ PVal _l3271 = ({ PVal _l3272 = ({ PVal _l3273 = pv_indent; PVal _r3273 = pn_str("{ PVal "); pn_add(_l3273, _r3273); }); PVal _r3272 = pv_mv; pn_add(_l3272, _r3272); }); PVal _r3271 = pn_str(" = "); pn_add(_l3271, _r3271); }); PVal _r3270 = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("subject"))); pn_add(_l3270, _r3270); }); PVal _r3269 = pn_str(";\n"); pn_add(_l3269, _r3269); })));
    PVal pv_arms = pn_get(pv_s, pn_str("arms"));
    PVal pv_ai = pn_int(0LL);
    PVal pv_first = pn_bool(1);
    while (pn_truthy(({ PVal _l3274 = pv_ai; PVal _r3274 = pn_len(pv_arms); pn_bool(pn_cmp(_l3274, _r3274) < 0); }))) {
      PVal pv_arm = pn_get(pv_arms, pv_ai);
      PVal pv_prefix = pn_str("else ");
      if (pn_truthy(pv_first)) {
        pv_prefix = pn_str("");
      }
      if (pn_truthy(pn_get(pv_arm, pn_str("wild")))) {
        (void)(pn_list_push(pv_parts, ({ PVal _l3275 = ({ PVal _l3276 = ({ PVal _l3277 = pv_indent; PVal _r3277 = pn_str("  "); pn_add(_l3277, _r3277); }); PVal _r3276 = pv_prefix; pn_add(_l3276, _r3276); }); PVal _r3275 = pn_str("{\n"); pn_add(_l3275, _r3275); })));
      } else {
        PVal pv_conds = pn_list_new();
        PVal pv_pi = pn_int(0LL);
        while (pn_truthy(({ PVal _l3278 = pv_pi; PVal _r3278 = pn_len(pn_get(pv_arm, pn_str("pats"))); pn_bool(pn_cmp(_l3278, _r3278) < 0); }))) {
          (void)(pn_list_push(pv_conds, ({ PVal _l3279 = ({ PVal _l3280 = ({ PVal _l3281 = ({ PVal _l3282 = pn_str("pn_eq("); PVal _r3282 = pv_mv; pn_add(_l3282, _r3282); }); PVal _r3281 = pn_str(", "); pn_add(_l3281, _r3281); }); PVal _r3280 = pf_m8_emit_full_expr(pv_state, pn_get(pn_get(pv_arm, pn_str("pats")), pv_pi)); pn_add(_l3280, _r3280); }); PVal _r3279 = pn_str(")"); pn_add(_l3279, _r3279); })));
          pv_pi = ({ PVal _l3283 = pv_pi; PVal _r3283 = pn_int(1LL); pn_add(_l3283, _r3283); });
        }
        (void)(pn_list_push(pv_parts, ({ PVal _l3284 = ({ PVal _l3285 = ({ PVal _l3286 = ({ PVal _l3287 = ({ PVal _l3288 = pv_indent; PVal _r3288 = pn_str("  "); pn_add(_l3288, _r3288); }); PVal _r3287 = pv_prefix; pn_add(_l3287, _r3287); }); PVal _r3286 = pn_str("if ("); pn_add(_l3286, _r3286); }); PVal _r3285 = pn_join(pv_conds, pn_str(" || ")); pn_add(_l3285, _r3285); }); PVal _r3284 = pn_str(") {\n"); pn_add(_l3284, _r3284); })));
      }
      PVal pv_bi = pn_int(0LL);
      while (pn_truthy(({ PVal _l3289 = pv_bi; PVal _r3289 = pn_len(pn_get(pv_arm, pn_str("body"))); pn_bool(pn_cmp(_l3289, _r3289) < 0); }))) {
        (void)(pn_list_push(pv_parts, pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_arm, pn_str("body")), pv_bi), ({ PVal _l3290 = pv_indent; PVal _r3290 = pn_str("    "); pn_add(_l3290, _r3290); }), pn_bool(0))));
        pv_bi = ({ PVal _l3291 = pv_bi; PVal _r3291 = pn_int(1LL); pn_add(_l3291, _r3291); });
      }
      (void)(pn_list_push(pv_parts, ({ PVal _l3292 = pv_indent; PVal _r3292 = pn_str("  }\n"); pn_add(_l3292, _r3292); })));
      pv_first = pn_bool(0);
      pv_ai = ({ PVal _l3293 = pv_ai; PVal _r3293 = pn_int(1LL); pn_add(_l3293, _r3293); });
    }
    (void)(pn_list_push(pv_parts, ({ PVal _l3294 = pv_indent; PVal _r3294 = pn_str("}\n"); pn_add(_l3294, _r3294); })));
    return pn_join(pv_parts, pn_str(""));
  }
  if (pn_truthy(({ PVal _l3295 = pv_k; PVal _r3295 = pn_str("ExprStmt"); pn_bool(pn_eq(_l3295, _r3295)); }))) {
    return ({ PVal _l3296 = ({ PVal _l3297 = ({ PVal _l3298 = pv_indent; PVal _r3298 = pn_str("(void)("); pn_add(_l3298, _r3298); }); PVal _r3297 = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("expr"))); pn_add(_l3297, _r3297); }); PVal _r3296 = pn_str(");\n"); pn_add(_l3296, _r3296); });
  }
  return pn_str("");
  return pn_null();
}

static PVal pf_m8_emit_full_bundle(PVal pv_entry_path) {
  PVal pv_visited = pn_dict_new();
  PVal pv_mod_exports = pn_dict_new();
  PVal pv_mod_counter = ({ PVal _d3299 = pn_dict_new(); pn_dict_set(_d3299, pn_str("n"), pn_int(1LL)); _d3299; });
  PVal pv_fn_nodes = pn_list_new();
  PVal pv_main_stmts = pn_list_new();
  (void)(pf_m8_collect_modules(pv_entry_path, pv_visited, pv_mod_exports, pv_mod_counter, pv_fn_nodes, pv_main_stmts, pn_bool(1)));
  PVal pv_fn_names = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3300 = pv_i; PVal _r3300 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l3300, _r3300) < 0); }))) {
    pn_set(pv_fn_names, pn_get(pn_get(pv_fn_nodes, pv_i), pn_str("name")), pn_bool(1));
    pv_i = ({ PVal _l3301 = pv_i; PVal _r3301 = pn_int(1LL); pn_add(_l3301, _r3301); });
  }
  PVal pv_state = ({ PVal _d3302 = pn_dict_new(); pn_dict_set(_d3302, pn_str("fn_names"), pv_fn_names); pn_dict_set(_d3302, pn_str("fn_map"), pn_dict_new()); pn_dict_set(_d3302, pn_str("tmp"), pn_int(0LL)); pn_dict_set(_d3302, pn_str("try_frames"), pn_list_new()); pn_dict_set(_d3302, pn_str("loop_depth"), pn_int(0LL)); pn_dict_set(_d3302, pn_str("aliases"), pn_dict_new()); _d3302; });
  PVal pv_parts = pn_list_new();
  (void)(pn_list_push(pv_parts, pf_m9_runtime_c_header()));
  PVal pv_seen_globals = pn_dict_new();
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3303 = pv_i; PVal _r3303 = pn_len(pv_main_stmts); pn_bool(pn_cmp(_l3303, _r3303) < 0); }))) {
    PVal pv_ms = pn_get(pv_main_stmts, pv_i);
    if (pn_truthy(({ PVal _a3304 = ({ PVal _l3305 = pn_get(pv_ms, pn_str("k")); PVal _r3305 = pn_str("Let"); pn_bool(pn_eq(_l3305, _r3305)); }); pn_truthy(_a3304) ? (pn_bool(!pn_truthy(pn_dict_has(pv_seen_globals, pn_get(pv_ms, pn_str("name")))))) : _a3304; }))) {
      pn_set(pv_seen_globals, pn_get(pv_ms, pn_str("name")), pn_bool(1));
      (void)(pn_list_push(pv_parts, ({ PVal _l3306 = ({ PVal _l3307 = pn_str("static PVal "); PVal _r3307 = pf_m8_c_var(pn_get(pv_ms, pn_str("name"))); pn_add(_l3307, _r3307); }); PVal _r3306 = pn_str(";\n"); pn_add(_l3306, _r3306); })));
    }
    pv_i = ({ PVal _l3308 = pv_i; PVal _r3308 = pn_int(1LL); pn_add(_l3308, _r3308); });
  }
  (void)(pn_list_push(pv_parts, pn_str("\n")));
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3309 = pv_i; PVal _r3309 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l3309, _r3309) < 0); }))) {
    PVal pv_f = pn_get(pv_fn_nodes, pv_i);
    PVal pv_ps = pn_list_new();
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l3310 = pv_j; PVal _r3310 = pn_len(pn_get(pv_f, pn_str("params"))); pn_bool(pn_cmp(_l3310, _r3310) < 0); }))) {
      (void)(pn_list_push(pv_ps, ({ PVal _l3311 = pn_str("PVal "); PVal _r3311 = pf_m8_c_var(pn_get(pn_get(pn_get(pv_f, pn_str("params")), pv_j), pn_str("name"))); pn_add(_l3311, _r3311); })));
      pv_j = ({ PVal _l3312 = pv_j; PVal _r3312 = pn_int(1LL); pn_add(_l3312, _r3312); });
    }
    PVal pv_sig = pn_str("void");
    if (pn_truthy(({ PVal _l3313 = pn_len(pv_ps); PVal _r3313 = pn_int(0LL); pn_bool(pn_cmp(_l3313, _r3313) > 0); }))) {
      pv_sig = pn_join(pv_ps, pn_str(", "));
    }
    PVal pv_fn_sym = pn_get(pv_f, pn_str("name"));
    if (pn_truthy(pn_dict_has(pv_f, pn_str("_mangled")))) {
      pv_fn_sym = pn_get(pv_f, pn_str("_mangled"));
    }
    (void)(pn_list_push(pv_parts, ({ PVal _l3314 = ({ PVal _l3315 = ({ PVal _l3316 = ({ PVal _l3317 = pn_str("static PVal "); PVal _r3317 = pf_m8_c_fn(pv_fn_sym); pn_add(_l3317, _r3317); }); PVal _r3316 = pn_str("("); pn_add(_l3316, _r3316); }); PVal _r3315 = pv_sig; pn_add(_l3315, _r3315); }); PVal _r3314 = pn_str(");\n"); pn_add(_l3314, _r3314); })));
    pv_i = ({ PVal _l3318 = pv_i; PVal _r3318 = pn_int(1LL); pn_add(_l3318, _r3318); });
  }
  (void)(pn_list_push(pv_parts, pn_str("\n")));
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3319 = pv_i; PVal _r3319 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l3319, _r3319) < 0); }))) {
    PVal pv_f = pn_get(pv_fn_nodes, pv_i);
    PVal pv_ps = pn_list_new();
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l3320 = pv_j; PVal _r3320 = pn_len(pn_get(pv_f, pn_str("params"))); pn_bool(pn_cmp(_l3320, _r3320) < 0); }))) {
      (void)(pn_list_push(pv_ps, ({ PVal _l3321 = pn_str("PVal "); PVal _r3321 = pf_m8_c_var(pn_get(pn_get(pn_get(pv_f, pn_str("params")), pv_j), pn_str("name"))); pn_add(_l3321, _r3321); })));
      pv_j = ({ PVal _l3322 = pv_j; PVal _r3322 = pn_int(1LL); pn_add(_l3322, _r3322); });
    }
    PVal pv_sig = pn_str("void");
    if (pn_truthy(({ PVal _l3323 = pn_len(pv_ps); PVal _r3323 = pn_int(0LL); pn_bool(pn_cmp(_l3323, _r3323) > 0); }))) {
      pv_sig = pn_join(pv_ps, pn_str(", "));
    }
    PVal pv_fn_sym = pn_get(pv_f, pn_str("name"));
    if (pn_truthy(pn_dict_has(pv_f, pn_str("_mangled")))) {
      pv_fn_sym = pn_get(pv_f, pn_str("_mangled"));
    }
    (void)(pn_list_push(pv_parts, ({ PVal _l3324 = ({ PVal _l3325 = ({ PVal _l3326 = ({ PVal _l3327 = pn_str("static PVal "); PVal _r3327 = pf_m8_c_fn(pv_fn_sym); pn_add(_l3327, _r3327); }); PVal _r3326 = pn_str("("); pn_add(_l3326, _r3326); }); PVal _r3325 = pv_sig; pn_add(_l3325, _r3325); }); PVal _r3324 = pn_str(") {\n"); pn_add(_l3324, _r3324); })));
    if (pn_truthy(pn_dict_has(pv_f, pn_str("_fn_map")))) {
      pn_set(pv_state, pn_str("fn_map"), pn_get(pv_f, pn_str("_fn_map")));
    } else {
      pn_set(pv_state, pn_str("fn_map"), pn_dict_new());
    }
    if (pn_truthy(pn_dict_has(pv_f, pn_str("_aliases")))) {
      pn_set(pv_state, pn_str("aliases"), pn_get(pv_f, pn_str("_aliases")));
    } else {
      pn_set(pv_state, pn_str("aliases"), pn_dict_new());
    }
    PVal pv_b = pn_int(0LL);
    while (pn_truthy(({ PVal _l3328 = pv_b; PVal _r3328 = pn_len(pn_get(pv_f, pn_str("body"))); pn_bool(pn_cmp(_l3328, _r3328) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_f, pn_str("body")), pv_b), pn_str("  "), pn_bool(0))));
      pv_b = ({ PVal _l3329 = pv_b; PVal _r3329 = pn_int(1LL); pn_add(_l3329, _r3329); });
    }
    (void)(pn_list_push(pv_parts, pn_str("  return pn_null();\n}\n\n")));
    pv_i = ({ PVal _l3330 = pv_i; PVal _r3330 = pn_int(1LL); pn_add(_l3330, _r3330); });
  }
  (void)(pn_list_push(pv_parts, pn_str("int main(int argc, char **argv) {\n")));
  (void)(pn_list_push(pv_parts, pn_str("  pn_argc = argc;\n  pn_argv = argv;\n")));
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3331 = pv_i; PVal _r3331 = pn_len(pv_main_stmts); pn_bool(pn_cmp(_l3331, _r3331) < 0); }))) {
    if (pn_truthy(pn_dict_has(pn_get(pv_main_stmts, pv_i), pn_str("_fn_map")))) {
      pn_set(pv_state, pn_str("fn_map"), pn_get(pn_get(pv_main_stmts, pv_i), pn_str("_fn_map")));
    } else {
      pn_set(pv_state, pn_str("fn_map"), pn_dict_new());
    }
    if (pn_truthy(pn_dict_has(pn_get(pv_main_stmts, pv_i), pn_str("_aliases")))) {
      pn_set(pv_state, pn_str("aliases"), pn_get(pn_get(pv_main_stmts, pv_i), pn_str("_aliases")));
    } else {
      pn_set(pv_state, pn_str("aliases"), pn_dict_new());
    }
    (void)(pn_list_push(pv_parts, pf_m8_emit_full_stmt(pv_state, pn_get(pv_main_stmts, pv_i), pn_str("  "), pn_bool(1))));
    pv_i = ({ PVal _l3332 = pv_i; PVal _r3332 = pn_int(1LL); pn_add(_l3332, _r3332); });
  }
  (void)(pn_list_push(pv_parts, pn_str("  return 0;\n}\n")));
  return pn_join(pv_parts, pn_str(""));
  return pn_null();
}

static PVal pf_m10_make_runtime(PVal pv_prog) {
  PVal pv_funcs = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3333 = pv_i; PVal _r3333 = pn_len(pn_get(pv_prog, pn_str("stmts"))); pn_bool(pn_cmp(_l3333, _r3333) < 0); }))) {
    PVal pv_s = pn_get(pn_get(pv_prog, pn_str("stmts")), pv_i);
    if (pn_truthy(({ PVal _l3334 = pn_get(pv_s, pn_str("k")); PVal _r3334 = pn_str("Fn"); pn_bool(pn_eq(_l3334, _r3334)); }))) {
      pn_set(pv_funcs, pn_get(pv_s, pn_str("name")), pv_s);
    }
    pv_i = ({ PVal _l3335 = pv_i; PVal _r3335 = pn_int(1LL); pn_add(_l3335, _r3335); });
  }
  return ({ PVal _d3336 = pn_dict_new(); pn_dict_set(_d3336, pn_str("envs"), ({ PVal _l3337 = pn_list_new(); pn_list_push(_l3337, pn_dict_new()); _l3337; })); pn_dict_set(_d3336, pn_str("funcs"), pv_funcs); pn_dict_set(_d3336, pn_str("ret"), pn_bool(0)); pn_dict_set(_d3336, pn_str("ret_val"), pn_null()); pn_dict_set(_d3336, pn_str("brk"), pn_bool(0)); pn_dict_set(_d3336, pn_str("cont"), pn_bool(0)); pn_dict_set(_d3336, pn_str("throwing"), pn_bool(0)); pn_dict_set(_d3336, pn_str("err_val"), pn_null()); _d3336; });
  return pn_null();
}

static PVal pf_m10_vm_env_get(PVal pv_rt, PVal pv_name) {
  PVal pv_i = ({ PVal _l3338 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3338 = pn_int(1LL); pn_sub(_l3338, _r3338); });
  while (pn_truthy(({ PVal _l3339 = pv_i; PVal _r3339 = pn_int(0LL); pn_bool(pn_cmp(_l3339, _r3339) >= 0); }))) {
    PVal pv_frame = pn_get(pn_get(pv_rt, pn_str("envs")), pv_i);
    if (pn_truthy(pn_dict_has(pv_frame, pv_name))) {
      return pn_get(pv_frame, pv_name);
    }
    pv_i = ({ PVal _l3340 = pv_i; PVal _r3340 = pn_int(1LL); pn_sub(_l3340, _r3340); });
  }
  return pn_null();
  return pn_null();
}

static PVal pf_m10_vm_env_set(PVal pv_rt, PVal pv_name, PVal pv_value) {
  PVal pv_i = ({ PVal _l3341 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3341 = pn_int(1LL); pn_sub(_l3341, _r3341); });
  while (pn_truthy(({ PVal _l3342 = pv_i; PVal _r3342 = pn_int(0LL); pn_bool(pn_cmp(_l3342, _r3342) >= 0); }))) {
    PVal pv_frame = pn_get(pn_get(pv_rt, pn_str("envs")), pv_i);
    if (pn_truthy(pn_dict_has(pv_frame, pv_name))) {
      pn_set(pv_frame, pv_name, pv_value);
      return pn_null();
    }
    pv_i = ({ PVal _l3343 = pv_i; PVal _r3343 = pn_int(1LL); pn_sub(_l3343, _r3343); });
  }
  pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l3344 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3344 = pn_int(1LL); pn_sub(_l3344, _r3344); })), pv_name, pv_value);
  return pn_null();
}

static PVal pf_m10_run_block(PVal pv_rt, PVal pv_stmts) {
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3345 = pv_i; PVal _r3345 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3345, _r3345) < 0); }))) {
    (void)(pf_m10_run_stmt(pv_rt, pn_get(pv_stmts, pv_i)));
    if (pn_truthy(({ PVal _o3346 = ({ PVal _o3347 = ({ PVal _o3348 = pn_get(pv_rt, pn_str("ret")); pn_truthy(_o3348) ? _o3348 : (pn_get(pv_rt, pn_str("brk"))); }); pn_truthy(_o3347) ? _o3347 : (pn_get(pv_rt, pn_str("cont"))); }); pn_truthy(_o3346) ? _o3346 : (pn_get(pv_rt, pn_str("throwing"))); }))) {
      return pn_null();
    }
    pv_i = ({ PVal _l3349 = pv_i; PVal _r3349 = pn_int(1LL); pn_add(_l3349, _r3349); });
  }
  return pn_null();
}

static PVal pf_m10_run_stmt(PVal pv_rt, PVal pv_s) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l3350 = pv_k; PVal _r3350 = pn_str("Let"); pn_bool(pn_eq(_l3350, _r3350)); }))) {
    pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l3351 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3351 = pn_int(1LL); pn_sub(_l3351, _r3351); })), pn_get(pv_s, pn_str("name")), pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3352 = pv_k; PVal _r3352 = pn_str("Assign"); pn_bool(pn_eq(_l3352, _r3352)); }))) {
    PVal pv_val = pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("val")));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    PVal pv_op = pn_get(pv_s, pn_str("op"));
    if (pn_truthy(({ PVal _l3353 = pn_get(pv_tgt, pn_str("k")); PVal _r3353 = pn_str("Ident"); pn_bool(pn_eq(_l3353, _r3353)); }))) {
      PVal pv_cur = pf_m10_vm_env_get(pv_rt, pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l3354 = pv_op; PVal _r3354 = pn_str("="); pn_bool(pn_eq(_l3354, _r3354)); }))) {
        (void)(pf_m10_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), pv_val));
      } else {
        if (pn_truthy(({ PVal _l3355 = pv_op; PVal _r3355 = pn_str("+="); pn_bool(pn_eq(_l3355, _r3355)); }))) {
          (void)(pf_m10_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l3356 = pv_cur; PVal _r3356 = pv_val; pn_add(_l3356, _r3356); })));
        } else {
          if (pn_truthy(({ PVal _l3357 = pv_op; PVal _r3357 = pn_str("-="); pn_bool(pn_eq(_l3357, _r3357)); }))) {
            (void)(pf_m10_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l3358 = pv_cur; PVal _r3358 = pv_val; pn_sub(_l3358, _r3358); })));
          } else {
            if (pn_truthy(({ PVal _l3359 = pv_op; PVal _r3359 = pn_str("*="); pn_bool(pn_eq(_l3359, _r3359)); }))) {
              (void)(pf_m10_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l3360 = pv_cur; PVal _r3360 = pv_val; pn_mul(_l3360, _r3360); })));
            } else {
              if (pn_truthy(({ PVal _l3361 = pv_op; PVal _r3361 = pn_str("/="); pn_bool(pn_eq(_l3361, _r3361)); }))) {
                (void)(pf_m10_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l3362 = pv_cur; PVal _r3362 = pv_val; pn_div(_l3362, _r3362); })));
              }
            }
          }
        }
      }
    } else {
      if (pn_truthy(({ PVal _l3363 = pn_get(pv_tgt, pn_str("k")); PVal _r3363 = pn_str("Index"); pn_bool(pn_eq(_l3363, _r3363)); }))) {
        PVal pv_obj = pf_m10_eval_expr(pv_rt, pn_get(pv_tgt, pn_str("obj")));
        PVal pv_idx = pf_m10_eval_expr(pv_rt, pn_get(pv_tgt, pn_str("idx")));
        if (pn_truthy(({ PVal _l3364 = pv_op; PVal _r3364 = pn_str("="); pn_bool(pn_eq(_l3364, _r3364)); }))) {
          pn_set(pv_obj, pv_idx, pv_val);
        } else {
          if (pn_truthy(({ PVal _l3365 = pv_op; PVal _r3365 = pn_str("+="); pn_bool(pn_eq(_l3365, _r3365)); }))) {
            pn_set(pv_obj, pv_idx, ({ PVal _l3366 = pn_get(pv_obj, pv_idx); PVal _r3366 = pv_val; pn_add(_l3366, _r3366); }));
          } else {
            if (pn_truthy(({ PVal _l3367 = pv_op; PVal _r3367 = pn_str("-="); pn_bool(pn_eq(_l3367, _r3367)); }))) {
              pn_set(pv_obj, pv_idx, ({ PVal _l3368 = pn_get(pv_obj, pv_idx); PVal _r3368 = pv_val; pn_sub(_l3368, _r3368); }));
            } else {
              if (pn_truthy(({ PVal _l3369 = pv_op; PVal _r3369 = pn_str("*="); pn_bool(pn_eq(_l3369, _r3369)); }))) {
                pn_set(pv_obj, pv_idx, ({ PVal _l3370 = pn_get(pv_obj, pv_idx); PVal _r3370 = pv_val; pn_mul(_l3370, _r3370); }));
              } else {
                if (pn_truthy(({ PVal _l3371 = pv_op; PVal _r3371 = pn_str("/="); pn_bool(pn_eq(_l3371, _r3371)); }))) {
                  pn_set(pv_obj, pv_idx, ({ PVal _l3372 = pn_get(pv_obj, pv_idx); PVal _r3372 = pv_val; pn_div(_l3372, _r3372); }));
                }
              }
            }
          }
        }
      } else {
        if (pn_truthy(({ PVal _l3373 = pn_get(pv_tgt, pn_str("k")); PVal _r3373 = pn_str("Field"); pn_bool(pn_eq(_l3373, _r3373)); }))) {
          PVal pv_obj = pf_m10_eval_expr(pv_rt, pn_get(pv_tgt, pn_str("obj")));
          PVal pv_key = pn_get(pv_tgt, pn_str("name"));
          if (pn_truthy(({ PVal _l3374 = pv_op; PVal _r3374 = pn_str("="); pn_bool(pn_eq(_l3374, _r3374)); }))) {
            pn_set(pv_obj, pv_key, pv_val);
          } else {
            if (pn_truthy(({ PVal _l3375 = pv_op; PVal _r3375 = pn_str("+="); pn_bool(pn_eq(_l3375, _r3375)); }))) {
              pn_set(pv_obj, pv_key, ({ PVal _l3376 = pn_get(pv_obj, pv_key); PVal _r3376 = pv_val; pn_add(_l3376, _r3376); }));
            } else {
              if (pn_truthy(({ PVal _l3377 = pv_op; PVal _r3377 = pn_str("-="); pn_bool(pn_eq(_l3377, _r3377)); }))) {
                pn_set(pv_obj, pv_key, ({ PVal _l3378 = pn_get(pv_obj, pv_key); PVal _r3378 = pv_val; pn_sub(_l3378, _r3378); }));
              } else {
                if (pn_truthy(({ PVal _l3379 = pv_op; PVal _r3379 = pn_str("*="); pn_bool(pn_eq(_l3379, _r3379)); }))) {
                  pn_set(pv_obj, pv_key, ({ PVal _l3380 = pn_get(pv_obj, pv_key); PVal _r3380 = pv_val; pn_mul(_l3380, _r3380); }));
                } else {
                  if (pn_truthy(({ PVal _l3381 = pv_op; PVal _r3381 = pn_str("/="); pn_bool(pn_eq(_l3381, _r3381)); }))) {
                    pn_set(pv_obj, pv_key, ({ PVal _l3382 = pn_get(pv_obj, pv_key); PVal _r3382 = pv_val; pn_div(_l3382, _r3382); }));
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
  if (pn_truthy(({ PVal _l3383 = pv_k; PVal _r3383 = pn_str("Return"); pn_bool(pn_eq(_l3383, _r3383)); }))) {
    if (pn_truthy(({ PVal _l3384 = pn_get(pv_s, pn_str("val")); PVal _r3384 = pn_null(); pn_bool(!pn_eq(_l3384, _r3384)); }))) {
      pn_set(pv_rt, pn_str("ret_val"), pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))));
    } else {
      pn_set(pv_rt, pn_str("ret_val"), pn_null());
    }
    pn_set(pv_rt, pn_str("ret"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3385 = pv_k; PVal _r3385 = pn_str("Break"); pn_bool(pn_eq(_l3385, _r3385)); }))) {
    pn_set(pv_rt, pn_str("brk"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3386 = pv_k; PVal _r3386 = pn_str("Continue"); pn_bool(pn_eq(_l3386, _r3386)); }))) {
    pn_set(pv_rt, pn_str("cont"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3387 = pv_k; PVal _r3387 = pn_str("If"); pn_bool(pn_eq(_l3387, _r3387)); }))) {
    if (pn_truthy(pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("cond"))))) {
      (void)(pf_m10_run_block(pv_rt, pn_get(pv_s, pn_str("then"))));
    } else {
      if (pn_truthy(({ PVal _l3388 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r3388 = pn_int(0LL); pn_bool(pn_cmp(_l3388, _r3388) > 0); }))) {
        (void)(pf_m10_run_block(pv_rt, pn_get(pv_s, pn_str("else"))));
      }
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3389 = pv_k; PVal _r3389 = pn_str("While"); pn_bool(pn_eq(_l3389, _r3389)); }))) {
    while (pn_truthy(pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("cond"))))) {
      (void)(pf_m10_run_block(pv_rt, pn_get(pv_s, pn_str("body"))));
      if (pn_truthy(({ PVal _o3390 = pn_get(pv_rt, pn_str("ret")); pn_truthy(_o3390) ? _o3390 : (pn_get(pv_rt, pn_str("throwing"))); }))) {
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
  if (pn_truthy(({ PVal _l3391 = pv_k; PVal _r3391 = pn_str("For"); pn_bool(pn_eq(_l3391, _r3391)); }))) {
    PVal pv_iter = pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("iter")));
    if (pn_truthy(({ PVal _l3392 = pn_type_of(pv_iter); PVal _r3392 = pn_str("dict"); pn_bool(pn_eq(_l3392, _r3392)); }))) {
      pv_iter = pn_keys(pv_iter);
    }
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3393 = pv_i; PVal _r3393 = pn_len(pv_iter); pn_bool(pn_cmp(_l3393, _r3393) < 0); }))) {
      pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l3394 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3394 = pn_int(1LL); pn_sub(_l3394, _r3394); })), pn_get(pv_s, pn_str("var")), pn_get(pv_iter, pv_i));
      (void)(pf_m10_run_block(pv_rt, pn_get(pv_s, pn_str("body"))));
      if (pn_truthy(({ PVal _o3395 = pn_get(pv_rt, pn_str("ret")); pn_truthy(_o3395) ? _o3395 : (pn_get(pv_rt, pn_str("throwing"))); }))) {
        return pn_null();
      }
      if (pn_truthy(pn_get(pv_rt, pn_str("brk")))) {
        pn_set(pv_rt, pn_str("brk"), pn_bool(0));
        break;
      }
      if (pn_truthy(pn_get(pv_rt, pn_str("cont")))) {
        pn_set(pv_rt, pn_str("cont"), pn_bool(0));
      }
      pv_i = ({ PVal _l3396 = pv_i; PVal _r3396 = pn_int(1LL); pn_add(_l3396, _r3396); });
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3397 = pv_k; PVal _r3397 = pn_str("Throw"); pn_bool(pn_eq(_l3397, _r3397)); }))) {
    pn_set(pv_rt, pn_str("err_val"), pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))));
    pn_set(pv_rt, pn_str("throwing"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3398 = pv_k; PVal _r3398 = pn_str("Try"); pn_bool(pn_eq(_l3398, _r3398)); }))) {
    (void)(pf_m10_run_block(pv_rt, pn_get(pv_s, pn_str("body"))));
    PVal pv_hc = ({ PVal _a3399 = pn_dict_has(pv_s, pn_str("has_catch")); pn_truthy(_a3399) ? (pn_get(pv_s, pn_str("has_catch"))) : _a3399; });
    if (pn_truthy(({ PVal _a3400 = pn_get(pv_rt, pn_str("throwing")); pn_truthy(_a3400) ? (({ PVal _o3401 = pv_hc; pn_truthy(_o3401) ? _o3401 : (({ PVal _l3402 = pn_len(pn_get(pv_s, pn_str("catch"))); PVal _r3402 = pn_int(0LL); pn_bool(pn_cmp(_l3402, _r3402) > 0); })); })) : _a3400; }))) {
      PVal pv_err = pn_get(pv_rt, pn_str("err_val"));
      pn_set(pv_rt, pn_str("throwing"), pn_bool(0));
      pn_set(pv_rt, pn_str("err_val"), pn_null());
      pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l3403 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3403 = pn_int(1LL); pn_sub(_l3403, _r3403); })), pn_get(pv_s, pn_str("err")), pv_err);
      (void)(pf_m10_run_block(pv_rt, pn_get(pv_s, pn_str("catch"))));
    }
    if (pn_truthy(({ PVal _a3404 = pn_dict_has(pv_s, pn_str("finally")); pn_truthy(_a3404) ? (({ PVal _l3405 = pn_len(pn_get(pv_s, pn_str("finally"))); PVal _r3405 = pn_int(0LL); pn_bool(pn_cmp(_l3405, _r3405) > 0); })) : _a3404; }))) {
      PVal pv_s_ret = pn_get(pv_rt, pn_str("ret"));
      PVal pv_s_rv = pn_get(pv_rt, pn_str("ret_val"));
      PVal pv_s_brk = pn_get(pv_rt, pn_str("brk"));
      PVal pv_s_cont = pn_get(pv_rt, pn_str("cont"));
      PVal pv_s_thr = pn_get(pv_rt, pn_str("throwing"));
      PVal pv_s_ev = pn_get(pv_rt, pn_str("err_val"));
      pn_set(pv_rt, pn_str("ret"), pn_bool(0));
      pn_set(pv_rt, pn_str("brk"), pn_bool(0));
      pn_set(pv_rt, pn_str("cont"), pn_bool(0));
      pn_set(pv_rt, pn_str("throwing"), pn_bool(0));
      (void)(pf_m10_run_block(pv_rt, pn_get(pv_s, pn_str("finally"))));
      if (pn_truthy(({ PVal _a3406 = ({ PVal _a3407 = ({ PVal _a3408 = pn_bool(!pn_truthy(pn_get(pv_rt, pn_str("ret")))); pn_truthy(_a3408) ? (pn_bool(!pn_truthy(pn_get(pv_rt, pn_str("brk"))))) : _a3408; }); pn_truthy(_a3407) ? (pn_bool(!pn_truthy(pn_get(pv_rt, pn_str("cont"))))) : _a3407; }); pn_truthy(_a3406) ? (pn_bool(!pn_truthy(pn_get(pv_rt, pn_str("throwing"))))) : _a3406; }))) {
        pn_set(pv_rt, pn_str("ret"), pv_s_ret);
        pn_set(pv_rt, pn_str("ret_val"), pv_s_rv);
        pn_set(pv_rt, pn_str("brk"), pv_s_brk);
        pn_set(pv_rt, pn_str("cont"), pv_s_cont);
        pn_set(pv_rt, pn_str("throwing"), pv_s_thr);
        pn_set(pv_rt, pn_str("err_val"), pv_s_ev);
      }
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3409 = pv_k; PVal _r3409 = pn_str("Assert"); pn_bool(pn_eq(_l3409, _r3409)); }))) {
    if (pn_truthy(pn_bool(!pn_truthy(pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))))))) {
      (void)(pn_print((PVal[]){({ PVal _l3410 = pn_str("assertion failed at line "); PVal _r3410 = pn_to_str(pn_get(pv_s, pn_str("line"))); pn_add(_l3410, _r3410); })}, 1));
      (void)(pn_exit(pn_int(1LL)));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3411 = pv_k; PVal _r3411 = pn_str("Match"); pn_bool(pn_eq(_l3411, _r3411)); }))) {
    PVal pv_subj = pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("subject")));
    PVal pv_arms = pn_get(pv_s, pn_str("arms"));
    PVal pv_ai = pn_int(0LL);
    while (pn_truthy(({ PVal _l3412 = pv_ai; PVal _r3412 = pn_len(pv_arms); pn_bool(pn_cmp(_l3412, _r3412) < 0); }))) {
      PVal pv_arm = pn_get(pv_arms, pv_ai);
      if (pn_truthy(pn_get(pv_arm, pn_str("wild")))) {
        (void)(pf_m10_run_block(pv_rt, pn_get(pv_arm, pn_str("body"))));
        return pn_null();
      }
      PVal pv_pi = pn_int(0LL);
      while (pn_truthy(({ PVal _l3413 = pv_pi; PVal _r3413 = pn_len(pn_get(pv_arm, pn_str("pats"))); pn_bool(pn_cmp(_l3413, _r3413) < 0); }))) {
        if (pn_truthy(({ PVal _l3414 = pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_arm, pn_str("pats")), pv_pi)); PVal _r3414 = pv_subj; pn_bool(pn_eq(_l3414, _r3414)); }))) {
          (void)(pf_m10_run_block(pv_rt, pn_get(pv_arm, pn_str("body"))));
          return pn_null();
        }
        pv_pi = ({ PVal _l3415 = pv_pi; PVal _r3415 = pn_int(1LL); pn_add(_l3415, _r3415); });
      }
      pv_ai = ({ PVal _l3416 = pv_ai; PVal _r3416 = pn_int(1LL); pn_add(_l3416, _r3416); });
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3417 = pv_k; PVal _r3417 = pn_str("ExprStmt"); pn_bool(pn_eq(_l3417, _r3417)); }))) {
    (void)(pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("expr"))));
    return pn_null();
  }
  return pn_null();
}

static PVal pf_m10_eval_expr(PVal pv_rt, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _o3418 = ({ PVal _o3419 = ({ PVal _o3420 = ({ PVal _l3421 = pv_k; PVal _r3421 = pn_str("Int"); pn_bool(pn_eq(_l3421, _r3421)); }); pn_truthy(_o3420) ? _o3420 : (({ PVal _l3422 = pv_k; PVal _r3422 = pn_str("Float"); pn_bool(pn_eq(_l3422, _r3422)); })); }); pn_truthy(_o3419) ? _o3419 : (({ PVal _l3423 = pv_k; PVal _r3423 = pn_str("Str"); pn_bool(pn_eq(_l3423, _r3423)); })); }); pn_truthy(_o3418) ? _o3418 : (({ PVal _l3424 = pv_k; PVal _r3424 = pn_str("Bool"); pn_bool(pn_eq(_l3424, _r3424)); })); }))) {
    return pn_get(pv_e, pn_str("v"));
  }
  if (pn_truthy(({ PVal _l3425 = pv_k; PVal _r3425 = pn_str("Null"); pn_bool(pn_eq(_l3425, _r3425)); }))) {
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3426 = pv_k; PVal _r3426 = pn_str("Ident"); pn_bool(pn_eq(_l3426, _r3426)); }))) {
    return pf_m10_vm_env_get(pv_rt, pn_get(pv_e, pn_str("name")));
  }
  if (pn_truthy(({ PVal _l3427 = pv_k; PVal _r3427 = pn_str("Array"); pn_bool(pn_eq(_l3427, _r3427)); }))) {
    PVal pv_out = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3428 = pv_i; PVal _r3428 = pn_len(pn_get(pv_e, pn_str("items"))); pn_bool(pn_cmp(_l3428, _r3428) < 0); }))) {
      (void)(pn_list_push(pv_out, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("items")), pv_i))));
      pv_i = ({ PVal _l3429 = pv_i; PVal _r3429 = pn_int(1LL); pn_add(_l3429, _r3429); });
    }
    return pv_out;
  }
  if (pn_truthy(({ PVal _l3430 = pv_k; PVal _r3430 = pn_str("Dict"); pn_bool(pn_eq(_l3430, _r3430)); }))) {
    PVal pv_out = pn_dict_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3431 = pv_i; PVal _r3431 = pn_len(pn_get(pv_e, pn_str("entries"))); pn_bool(pn_cmp(_l3431, _r3431) < 0); }))) {
      PVal pv_pair = pn_get(pn_get(pv_e, pn_str("entries")), pv_i);
      pn_set(pv_out, pf_m10_eval_expr(pv_rt, pn_get(pv_pair, pn_int(0LL))), pf_m10_eval_expr(pv_rt, pn_get(pv_pair, pn_int(1LL))));
      pv_i = ({ PVal _l3432 = pv_i; PVal _r3432 = pn_int(1LL); pn_add(_l3432, _r3432); });
    }
    return pv_out;
  }
  if (pn_truthy(({ PVal _l3433 = pv_k; PVal _r3433 = pn_str("Un"); pn_bool(pn_eq(_l3433, _r3433)); }))) {
    PVal pv_val = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l3434 = pn_get(pv_e, pn_str("op")); PVal _r3434 = pn_str("not"); pn_bool(pn_eq(_l3434, _r3434)); }))) {
      return pn_bool(!pn_truthy(pv_val));
    }
    return pn_neg(pv_val);
  }
  if (pn_truthy(({ PVal _l3435 = pv_k; PVal _r3435 = pn_str("Bin"); pn_bool(pn_eq(_l3435, _r3435)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _l3436 = pv_op; PVal _r3436 = pn_str("and"); pn_bool(pn_eq(_l3436, _r3436)); }))) {
      PVal pv_lv = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("l")));
      if (pn_truthy(pn_bool(!pn_truthy(pv_lv)))) {
        return pn_bool(0);
      }
      return pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("r")));
    }
    if (pn_truthy(({ PVal _l3437 = pv_op; PVal _r3437 = pn_str("or"); pn_bool(pn_eq(_l3437, _r3437)); }))) {
      PVal pv_lv = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("l")));
      if (pn_truthy(pv_lv)) {
        return pn_bool(1);
      }
      return pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("r")));
    }
    PVal pv_l = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("l")));
    PVal pv_r = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _l3438 = pv_op; PVal _r3438 = pn_str("+"); pn_bool(pn_eq(_l3438, _r3438)); }))) {
      return ({ PVal _l3439 = pv_l; PVal _r3439 = pv_r; pn_add(_l3439, _r3439); });
    }
    if (pn_truthy(({ PVal _l3440 = pv_op; PVal _r3440 = pn_str("-"); pn_bool(pn_eq(_l3440, _r3440)); }))) {
      return ({ PVal _l3441 = pv_l; PVal _r3441 = pv_r; pn_sub(_l3441, _r3441); });
    }
    if (pn_truthy(({ PVal _l3442 = pv_op; PVal _r3442 = pn_str("*"); pn_bool(pn_eq(_l3442, _r3442)); }))) {
      return ({ PVal _l3443 = pv_l; PVal _r3443 = pv_r; pn_mul(_l3443, _r3443); });
    }
    if (pn_truthy(({ PVal _l3444 = pv_op; PVal _r3444 = pn_str("/"); pn_bool(pn_eq(_l3444, _r3444)); }))) {
      if (pn_truthy(({ PVal _o3445 = ({ PVal _l3446 = pn_type_of(pv_l); PVal _r3446 = pn_str("float"); pn_bool(pn_eq(_l3446, _r3446)); }); pn_truthy(_o3445) ? _o3445 : (({ PVal _l3447 = pn_type_of(pv_r); PVal _r3447 = pn_str("float"); pn_bool(pn_eq(_l3447, _r3447)); })); }))) {
        return ({ PVal _l3448 = pn_to_float(pv_l); PVal _r3448 = pn_to_float(pv_r); pn_div(_l3448, _r3448); });
      }
      return ({ PVal _l3449 = pv_l; PVal _r3449 = pv_r; pn_fdiv(_l3449, _r3449); });
    }
    if (pn_truthy(({ PVal _l3450 = pv_op; PVal _r3450 = pn_str("div"); pn_bool(pn_eq(_l3450, _r3450)); }))) {
      return ({ PVal _l3451 = pv_l; PVal _r3451 = pv_r; pn_fdiv(_l3451, _r3451); });
    }
    if (pn_truthy(({ PVal _l3452 = pv_op; PVal _r3452 = pn_str("%"); pn_bool(pn_eq(_l3452, _r3452)); }))) {
      return ({ PVal _l3453 = pv_l; PVal _r3453 = pv_r; pn_mod(_l3453, _r3453); });
    }
    if (pn_truthy(({ PVal _l3454 = pv_op; PVal _r3454 = pn_str("=="); pn_bool(pn_eq(_l3454, _r3454)); }))) {
      return ({ PVal _l3455 = pv_l; PVal _r3455 = pv_r; pn_bool(pn_eq(_l3455, _r3455)); });
    }
    if (pn_truthy(({ PVal _l3456 = pv_op; PVal _r3456 = pn_str("!="); pn_bool(pn_eq(_l3456, _r3456)); }))) {
      return ({ PVal _l3457 = pv_l; PVal _r3457 = pv_r; pn_bool(!pn_eq(_l3457, _r3457)); });
    }
    if (pn_truthy(({ PVal _l3458 = pv_op; PVal _r3458 = pn_str("<"); pn_bool(pn_eq(_l3458, _r3458)); }))) {
      return ({ PVal _l3459 = pv_l; PVal _r3459 = pv_r; pn_bool(pn_cmp(_l3459, _r3459) < 0); });
    }
    if (pn_truthy(({ PVal _l3460 = pv_op; PVal _r3460 = pn_str("<="); pn_bool(pn_eq(_l3460, _r3460)); }))) {
      return ({ PVal _l3461 = pv_l; PVal _r3461 = pv_r; pn_bool(pn_cmp(_l3461, _r3461) <= 0); });
    }
    if (pn_truthy(({ PVal _l3462 = pv_op; PVal _r3462 = pn_str(">"); pn_bool(pn_eq(_l3462, _r3462)); }))) {
      return ({ PVal _l3463 = pv_l; PVal _r3463 = pv_r; pn_bool(pn_cmp(_l3463, _r3463) > 0); });
    }
    if (pn_truthy(({ PVal _l3464 = pv_op; PVal _r3464 = pn_str(">="); pn_bool(pn_eq(_l3464, _r3464)); }))) {
      return ({ PVal _l3465 = pv_l; PVal _r3465 = pv_r; pn_bool(pn_cmp(_l3465, _r3465) >= 0); });
    }
    if (pn_truthy(({ PVal _l3466 = pv_op; PVal _r3466 = pn_str("in"); pn_bool(pn_eq(_l3466, _r3466)); }))) {
      return pn_dict_has(pv_r, pv_l);
    }
    if (pn_truthy(({ PVal _l3467 = pv_op; PVal _r3467 = pn_str("not_in"); pn_bool(pn_eq(_l3467, _r3467)); }))) {
      return pn_bool(!pn_truthy(pn_dict_has(pv_r, pv_l)));
    }
  }
  if (pn_truthy(({ PVal _l3468 = pv_k; PVal _r3468 = pn_str("Index"); pn_bool(pn_eq(_l3468, _r3468)); }))) {
    return pn_get(pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("obj"))), pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("idx"))));
  }
  if (pn_truthy(({ PVal _l3469 = pv_k; PVal _r3469 = pn_str("Slice"); pn_bool(pn_eq(_l3469, _r3469)); }))) {
    PVal pv_obj = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("obj")));
    PVal pv_n = pn_len(pv_obj);
    PVal pv_step = pn_int(1LL);
    if (pn_truthy(({ PVal _a3470 = pn_dict_has(pv_e, pn_str("step")); pn_truthy(_a3470) ? (({ PVal _l3471 = pn_get(pv_e, pn_str("step")); PVal _r3471 = pn_null(); pn_bool(!pn_eq(_l3471, _r3471)); })) : _a3470; }))) {
      pv_step = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("step")));
    }
    if (pn_truthy(({ PVal _l3472 = pv_step; PVal _r3472 = pn_int(0LL); pn_bool(pn_eq(_l3472, _r3472)); }))) {
      pn_set(pv_rt, pn_str("err_val"), pn_str("slice step cannot be zero"));
      pn_set(pv_rt, pn_str("throwing"), pn_bool(1));
      return pn_null();
    }
    PVal pv_is_str = ({ PVal _l3473 = pn_type_of(pv_obj); PVal _r3473 = pn_str("string"); pn_bool(pn_eq(_l3473, _r3473)); });
    if (pn_truthy(({ PVal _l3474 = pv_step; PVal _r3474 = pn_int(1LL); pn_bool(pn_eq(_l3474, _r3474)); }))) {
      PVal pv_st = pn_int(0LL);
      if (pn_truthy(({ PVal _l3475 = pn_get(pv_e, pn_str("start")); PVal _r3475 = pn_null(); pn_bool(!pn_eq(_l3475, _r3475)); }))) {
        pv_st = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("start")));
      }
      PVal pv_en = pv_n;
      if (pn_truthy(({ PVal _l3476 = pn_get(pv_e, pn_str("end")); PVal _r3476 = pn_null(); pn_bool(!pn_eq(_l3476, _r3476)); }))) {
        pv_en = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("end")));
      }
      if (pn_truthy(({ PVal _l3477 = pv_st; PVal _r3477 = pn_int(0LL); pn_bool(pn_cmp(_l3477, _r3477) < 0); }))) {
        pv_st = ({ PVal _l3478 = pv_st; PVal _r3478 = pv_n; pn_add(_l3478, _r3478); });
      }
      if (pn_truthy(({ PVal _l3479 = pv_en; PVal _r3479 = pn_int(0LL); pn_bool(pn_cmp(_l3479, _r3479) < 0); }))) {
        pv_en = ({ PVal _l3480 = pv_en; PVal _r3480 = pv_n; pn_add(_l3480, _r3480); });
      }
      if (pn_truthy(({ PVal _l3481 = pv_st; PVal _r3481 = pn_int(0LL); pn_bool(pn_cmp(_l3481, _r3481) < 0); }))) {
        pv_st = pn_int(0LL);
      }
      if (pn_truthy(({ PVal _l3482 = pv_st; PVal _r3482 = pv_n; pn_bool(pn_cmp(_l3482, _r3482) > 0); }))) {
        pv_st = pv_n;
      }
      if (pn_truthy(({ PVal _l3483 = pv_en; PVal _r3483 = pn_int(0LL); pn_bool(pn_cmp(_l3483, _r3483) < 0); }))) {
        pv_en = pn_int(0LL);
      }
      if (pn_truthy(({ PVal _l3484 = pv_en; PVal _r3484 = pv_n; pn_bool(pn_cmp(_l3484, _r3484) > 0); }))) {
        pv_en = pv_n;
      }
      if (pn_truthy(pv_is_str)) {
        if (pn_truthy(({ PVal _l3485 = pv_en; PVal _r3485 = pv_st; pn_bool(pn_cmp(_l3485, _r3485) <= 0); }))) {
          return pn_str("");
        }
        return pn_substring(pv_obj, pv_st, pv_en);
      }
      return pn_slice(pv_obj, pv_st, pv_en, pn_null());
    }
    PVal pv_out = pn_list_new();
    if (pn_truthy(({ PVal _l3486 = pv_step; PVal _r3486 = pn_int(0LL); pn_bool(pn_cmp(_l3486, _r3486) > 0); }))) {
      PVal pv_st = pn_int(0LL);
      if (pn_truthy(({ PVal _l3487 = pn_get(pv_e, pn_str("start")); PVal _r3487 = pn_null(); pn_bool(!pn_eq(_l3487, _r3487)); }))) {
        pv_st = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("start")));
      }
      PVal pv_en = pv_n;
      if (pn_truthy(({ PVal _l3488 = pn_get(pv_e, pn_str("end")); PVal _r3488 = pn_null(); pn_bool(!pn_eq(_l3488, _r3488)); }))) {
        pv_en = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("end")));
      }
      if (pn_truthy(({ PVal _l3489 = pv_st; PVal _r3489 = pn_int(0LL); pn_bool(pn_cmp(_l3489, _r3489) < 0); }))) {
        pv_st = ({ PVal _l3490 = pv_st; PVal _r3490 = pv_n; pn_add(_l3490, _r3490); });
      }
      if (pn_truthy(({ PVal _l3491 = pv_en; PVal _r3491 = pn_int(0LL); pn_bool(pn_cmp(_l3491, _r3491) < 0); }))) {
        pv_en = ({ PVal _l3492 = pv_en; PVal _r3492 = pv_n; pn_add(_l3492, _r3492); });
      }
      if (pn_truthy(({ PVal _l3493 = pv_st; PVal _r3493 = pn_int(0LL); pn_bool(pn_cmp(_l3493, _r3493) < 0); }))) {
        pv_st = pn_int(0LL);
      }
      if (pn_truthy(({ PVal _l3494 = pv_st; PVal _r3494 = pv_n; pn_bool(pn_cmp(_l3494, _r3494) > 0); }))) {
        pv_st = pv_n;
      }
      if (pn_truthy(({ PVal _l3495 = pv_en; PVal _r3495 = pn_int(0LL); pn_bool(pn_cmp(_l3495, _r3495) < 0); }))) {
        pv_en = pn_int(0LL);
      }
      if (pn_truthy(({ PVal _l3496 = pv_en; PVal _r3496 = pv_n; pn_bool(pn_cmp(_l3496, _r3496) > 0); }))) {
        pv_en = pv_n;
      }
      PVal pv_si = pv_st;
      while (pn_truthy(({ PVal _l3497 = pv_si; PVal _r3497 = pv_en; pn_bool(pn_cmp(_l3497, _r3497) < 0); }))) {
        (void)(pn_list_push(pv_out, pn_get(pv_obj, pv_si)));
        pv_si = ({ PVal _l3498 = pv_si; PVal _r3498 = pv_step; pn_add(_l3498, _r3498); });
      }
    } else {
      PVal pv_st = ({ PVal _l3499 = pv_n; PVal _r3499 = pn_int(1LL); pn_sub(_l3499, _r3499); });
      if (pn_truthy(({ PVal _l3500 = pn_get(pv_e, pn_str("start")); PVal _r3500 = pn_null(); pn_bool(!pn_eq(_l3500, _r3500)); }))) {
        pv_st = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("start")));
      }
      PVal pv_en = pn_neg(pn_int(1LL));
      if (pn_truthy(({ PVal _l3501 = pn_get(pv_e, pn_str("end")); PVal _r3501 = pn_null(); pn_bool(!pn_eq(_l3501, _r3501)); }))) {
        pv_en = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("end")));
        if (pn_truthy(({ PVal _l3502 = pv_en; PVal _r3502 = pn_int(0LL); pn_bool(pn_cmp(_l3502, _r3502) < 0); }))) {
          pv_en = ({ PVal _l3503 = pv_en; PVal _r3503 = pv_n; pn_add(_l3503, _r3503); });
        }
      }
      if (pn_truthy(({ PVal _l3504 = pv_st; PVal _r3504 = pn_int(0LL); pn_bool(pn_cmp(_l3504, _r3504) < 0); }))) {
        pv_st = ({ PVal _l3505 = pv_st; PVal _r3505 = pv_n; pn_add(_l3505, _r3505); });
      }
      if (pn_truthy(({ PVal _l3506 = pv_st; PVal _r3506 = pn_neg(pn_int(1LL)); pn_bool(pn_cmp(_l3506, _r3506) < 0); }))) {
        pv_st = pn_neg(pn_int(1LL));
      }
      if (pn_truthy(({ PVal _l3507 = pv_st; PVal _r3507 = pv_n; pn_bool(pn_cmp(_l3507, _r3507) >= 0); }))) {
        pv_st = ({ PVal _l3508 = pv_n; PVal _r3508 = pn_int(1LL); pn_sub(_l3508, _r3508); });
      }
      if (pn_truthy(({ PVal _l3509 = pv_en; PVal _r3509 = pn_neg(pn_int(1LL)); pn_bool(pn_cmp(_l3509, _r3509) < 0); }))) {
        pv_en = pn_neg(pn_int(1LL));
      }
      if (pn_truthy(({ PVal _l3510 = pv_en; PVal _r3510 = pv_n; pn_bool(pn_cmp(_l3510, _r3510) >= 0); }))) {
        pv_en = ({ PVal _l3511 = pv_n; PVal _r3511 = pn_int(1LL); pn_sub(_l3511, _r3511); });
      }
      PVal pv_si = pv_st;
      while (pn_truthy(({ PVal _l3512 = pv_si; PVal _r3512 = pv_en; pn_bool(pn_cmp(_l3512, _r3512) > 0); }))) {
        (void)(pn_list_push(pv_out, pn_get(pv_obj, pv_si)));
        pv_si = ({ PVal _l3513 = pv_si; PVal _r3513 = pv_step; pn_add(_l3513, _r3513); });
      }
    }
    if (pn_truthy(pv_is_str)) {
      return pn_join(pv_out, pn_str(""));
    }
    return pv_out;
  }
  if (pn_truthy(({ PVal _l3514 = pv_k; PVal _r3514 = pn_str("Field"); pn_bool(pn_eq(_l3514, _r3514)); }))) {
    return pn_get(pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("obj"))), pn_get(pv_e, pn_str("name")));
  }
  if (pn_truthy(({ PVal _l3515 = pv_k; PVal _r3515 = pn_str("Call"); pn_bool(pn_eq(_l3515, _r3515)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_vals = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3516 = pv_i; PVal _r3516 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l3516, _r3516) < 0); }))) {
      (void)(pn_list_push(pv_vals, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pv_i))));
      pv_i = ({ PVal _l3517 = pv_i; PVal _r3517 = pn_int(1LL); pn_add(_l3517, _r3517); });
    }
    if (pn_truthy(({ PVal _l3518 = pn_get(pv_callee, pn_str("k")); PVal _r3518 = pn_str("Ident"); pn_bool(pn_eq(_l3518, _r3518)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(({ PVal _l3519 = pv_name; PVal _r3519 = pn_str("print"); pn_bool(pn_eq(_l3519, _r3519)); }))) {
        PVal pv_parts = pn_list_new();
        PVal pv_j = pn_int(0LL);
        while (pn_truthy(({ PVal _l3520 = pv_j; PVal _r3520 = pn_len(pv_vals); pn_bool(pn_cmp(_l3520, _r3520) < 0); }))) {
          (void)(pn_list_push(pv_parts, pn_to_str(pn_get(pv_vals, pv_j))));
          pv_j = ({ PVal _l3521 = pv_j; PVal _r3521 = pn_int(1LL); pn_add(_l3521, _r3521); });
        }
        (void)(pn_print((PVal[]){pn_join(pv_parts, pn_str(" "))}, 1));
        return pn_null();
      }
      if (pn_truthy(({ PVal _l3522 = pv_name; PVal _r3522 = pn_str("len"); pn_bool(pn_eq(_l3522, _r3522)); }))) {
        return pn_len(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3523 = pv_name; PVal _r3523 = pn_str("str"); pn_bool(pn_eq(_l3523, _r3523)); }))) {
        return pn_to_str(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3524 = pv_name; PVal _r3524 = pn_str("int"); pn_bool(pn_eq(_l3524, _r3524)); }))) {
        if (pn_truthy(({ PVal _l3525 = pn_len(pv_vals); PVal _r3525 = pn_int(2LL); pn_bool(pn_cmp(_l3525, _r3525) >= 0); }))) {
          return pn_to_int_base(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)));
        }
        return pn_to_int(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3526 = pv_name; PVal _r3526 = pn_str("float"); pn_bool(pn_eq(_l3526, _r3526)); }))) {
        return pn_to_float(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3527 = pv_name; PVal _r3527 = pn_str("bool"); pn_bool(pn_eq(_l3527, _r3527)); }))) {
        return pn_bool(pn_truthy(pn_get(pv_vals, pn_int(0LL))));
      }
      if (pn_truthy(({ PVal _l3528 = pv_name; PVal _r3528 = pn_str("abs"); pn_bool(pn_eq(_l3528, _r3528)); }))) {
        return pn_abs(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3529 = pv_name; PVal _r3529 = pn_str("min"); pn_bool(pn_eq(_l3529, _r3529)); }))) {
        PVal pv_m = pn_get(pv_vals, pn_int(0LL));
        PVal pv_mi = pn_int(1LL);
        while (pn_truthy(({ PVal _l3530 = pv_mi; PVal _r3530 = pn_len(pv_vals); pn_bool(pn_cmp(_l3530, _r3530) < 0); }))) {
          if (pn_truthy(({ PVal _l3531 = pn_get(pv_vals, pv_mi); PVal _r3531 = pv_m; pn_bool(pn_cmp(_l3531, _r3531) < 0); }))) {
            pv_m = pn_get(pv_vals, pv_mi);
          }
          pv_mi = ({ PVal _l3532 = pv_mi; PVal _r3532 = pn_int(1LL); pn_add(_l3532, _r3532); });
        }
        return pv_m;
      }
      if (pn_truthy(({ PVal _l3533 = pv_name; PVal _r3533 = pn_str("max"); pn_bool(pn_eq(_l3533, _r3533)); }))) {
        PVal pv_mx = pn_get(pv_vals, pn_int(0LL));
        PVal pv_xi = pn_int(1LL);
        while (pn_truthy(({ PVal _l3534 = pv_xi; PVal _r3534 = pn_len(pv_vals); pn_bool(pn_cmp(_l3534, _r3534) < 0); }))) {
          if (pn_truthy(({ PVal _l3535 = pn_get(pv_vals, pv_xi); PVal _r3535 = pv_mx; pn_bool(pn_cmp(_l3535, _r3535) > 0); }))) {
            pv_mx = pn_get(pv_vals, pv_xi);
          }
          pv_xi = ({ PVal _l3536 = pv_xi; PVal _r3536 = pn_int(1LL); pn_add(_l3536, _r3536); });
        }
        return pv_mx;
      }
      if (pn_truthy(({ PVal _l3537 = pv_name; PVal _r3537 = pn_str("sum"); pn_bool(pn_eq(_l3537, _r3537)); }))) {
        PVal pv_total = pn_int(0LL);
        PVal pv_si = pn_int(0LL);
        while (pn_truthy(({ PVal _l3538 = pv_si; PVal _r3538 = pn_len(pn_get(pv_vals, pn_int(0LL))); pn_bool(pn_cmp(_l3538, _r3538) < 0); }))) {
          pv_total = ({ PVal _l3539 = pv_total; PVal _r3539 = pn_get(pn_get(pv_vals, pn_int(0LL)), pv_si); pn_add(_l3539, _r3539); });
          pv_si = ({ PVal _l3540 = pv_si; PVal _r3540 = pn_int(1LL); pn_add(_l3540, _r3540); });
        }
        return pv_total;
      }
      if (pn_truthy(({ PVal _l3541 = pv_name; PVal _r3541 = pn_str("ord"); pn_bool(pn_eq(_l3541, _r3541)); }))) {
        return pn_ord(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3542 = pv_name; PVal _r3542 = pn_str("chr"); pn_bool(pn_eq(_l3542, _r3542)); }))) {
        return pn_chr(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3543 = pv_name; PVal _r3543 = pn_str("substring"); pn_bool(pn_eq(_l3543, _r3543)); }))) {
        return pn_substring(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)), pn_get(pv_vals, pn_int(2LL)));
      }
      if (pn_truthy(({ PVal _l3544 = pv_name; PVal _r3544 = pn_str("index_of"); pn_bool(pn_eq(_l3544, _r3544)); }))) {
        if (pn_truthy(({ PVal _l3545 = pn_len(pv_vals); PVal _r3545 = pn_int(3LL); pn_bool(pn_cmp(_l3545, _r3545) >= 0); }))) {
          return pn_index_of_from(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)), pn_get(pv_vals, pn_int(2LL)));
        }
        return pn_index_of(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)));
      }
      if (pn_truthy(({ PVal _l3546 = pv_name; PVal _r3546 = pn_str("starts_with"); pn_bool(pn_eq(_l3546, _r3546)); }))) {
        return pn_starts_with(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)));
      }
      if (pn_truthy(({ PVal _l3547 = pv_name; PVal _r3547 = pn_str("ends_with"); pn_bool(pn_eq(_l3547, _r3547)); }))) {
        return pn_ends_with(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)));
      }
      if (pn_truthy(({ PVal _l3548 = pv_name; PVal _r3548 = pn_str("trim"); pn_bool(pn_eq(_l3548, _r3548)); }))) {
        return pn_trim(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3549 = pv_name; PVal _r3549 = pn_str("lower"); pn_bool(pn_eq(_l3549, _r3549)); }))) {
        return pn_lower(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3550 = pv_name; PVal _r3550 = pn_str("upper"); pn_bool(pn_eq(_l3550, _r3550)); }))) {
        return pn_upper(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3551 = pv_name; PVal _r3551 = pn_str("replace"); pn_bool(pn_eq(_l3551, _r3551)); }))) {
        if (pn_truthy(({ PVal _l3552 = pn_len(pv_vals); PVal _r3552 = pn_int(4LL); pn_bool(pn_cmp(_l3552, _r3552) >= 0); }))) {
          return pn_replace_n(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)), pn_get(pv_vals, pn_int(2LL)), pn_get(pv_vals, pn_int(3LL)));
        }
        return pn_replace(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)), pn_get(pv_vals, pn_int(2LL)));
      }
      if (pn_truthy(({ PVal _l3553 = pv_name; PVal _r3553 = pn_str("split"); pn_bool(pn_eq(_l3553, _r3553)); }))) {
        if (pn_truthy(({ PVal _l3554 = pn_len(pv_vals); PVal _r3554 = pn_int(2LL); pn_bool(pn_cmp(_l3554, _r3554) < 0); }))) {
          PVal pv_s = pn_get(pv_vals, pn_int(0LL));
          PVal pv_parts = pn_list_new();
          PVal pv_cur = pn_str("");
          PVal pv_wi = pn_int(0LL);
          while (pn_truthy(({ PVal _l3555 = pv_wi; PVal _r3555 = pn_len(pv_s); pn_bool(pn_cmp(_l3555, _r3555) < 0); }))) {
            PVal pv_ch = pn_get(pv_s, pv_wi);
            if (pn_truthy(({ PVal _o3556 = ({ PVal _o3557 = ({ PVal _o3558 = ({ PVal _l3559 = pv_ch; PVal _r3559 = pn_str(" "); pn_bool(pn_eq(_l3559, _r3559)); }); pn_truthy(_o3558) ? _o3558 : (({ PVal _l3560 = pv_ch; PVal _r3560 = pn_str("\t"); pn_bool(pn_eq(_l3560, _r3560)); })); }); pn_truthy(_o3557) ? _o3557 : (({ PVal _l3561 = pv_ch; PVal _r3561 = pn_str("\n"); pn_bool(pn_eq(_l3561, _r3561)); })); }); pn_truthy(_o3556) ? _o3556 : (({ PVal _l3562 = pv_ch; PVal _r3562 = pn_str("\r"); pn_bool(pn_eq(_l3562, _r3562)); })); }))) {
              if (pn_truthy(({ PVal _l3563 = pn_len(pv_cur); PVal _r3563 = pn_int(0LL); pn_bool(pn_cmp(_l3563, _r3563) > 0); }))) {
                (void)(pn_list_push(pv_parts, pv_cur));
                pv_cur = pn_str("");
              }
            } else {
              pv_cur = ({ PVal _l3564 = pv_cur; PVal _r3564 = pv_ch; pn_add(_l3564, _r3564); });
            }
            pv_wi = ({ PVal _l3565 = pv_wi; PVal _r3565 = pn_int(1LL); pn_add(_l3565, _r3565); });
          }
          if (pn_truthy(({ PVal _l3566 = pn_len(pv_cur); PVal _r3566 = pn_int(0LL); pn_bool(pn_cmp(_l3566, _r3566) > 0); }))) {
            (void)(pn_list_push(pv_parts, pv_cur));
          }
          return pv_parts;
        }
        return pn_split(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)));
      }
      if (pn_truthy(({ PVal _l3567 = pv_name; PVal _r3567 = pn_str("join"); pn_bool(pn_eq(_l3567, _r3567)); }))) {
        if (pn_truthy(({ PVal _l3568 = pn_len(pv_vals); PVal _r3568 = pn_int(2LL); pn_bool(pn_cmp(_l3568, _r3568) < 0); }))) {
          return pn_join(pn_get(pv_vals, pn_int(0LL)), pn_str(" "));
        }
        return pn_join(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)));
      }
      if (pn_truthy(({ PVal _l3569 = pv_name; PVal _r3569 = pn_str("type_of"); pn_bool(pn_eq(_l3569, _r3569)); }))) {
        return pn_type_of(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3570 = pv_name; PVal _r3570 = pn_str("sqrt"); pn_bool(pn_eq(_l3570, _r3570)); }))) {
        return pn_sqrt(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3571 = pv_name; PVal _r3571 = pn_str("sin"); pn_bool(pn_eq(_l3571, _r3571)); }))) {
        return pn_sin(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3572 = pv_name; PVal _r3572 = pn_str("cos"); pn_bool(pn_eq(_l3572, _r3572)); }))) {
        return pn_cos(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3573 = pv_name; PVal _r3573 = pn_str("tan"); pn_bool(pn_eq(_l3573, _r3573)); }))) {
        return pn_tan(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3574 = pv_name; PVal _r3574 = pn_str("asin"); pn_bool(pn_eq(_l3574, _r3574)); }))) {
        return pn_asin(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3575 = pv_name; PVal _r3575 = pn_str("acos"); pn_bool(pn_eq(_l3575, _r3575)); }))) {
        return pn_acos(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3576 = pv_name; PVal _r3576 = pn_str("atan"); pn_bool(pn_eq(_l3576, _r3576)); }))) {
        return pn_atan(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3577 = pv_name; PVal _r3577 = pn_str("atan2"); pn_bool(pn_eq(_l3577, _r3577)); }))) {
        return pn_atan2(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)));
      }
      if (pn_truthy(({ PVal _l3578 = pv_name; PVal _r3578 = pn_str("pow"); pn_bool(pn_eq(_l3578, _r3578)); }))) {
        return pn_pow(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)));
      }
      if (pn_truthy(({ PVal _l3579 = pv_name; PVal _r3579 = pn_str("floor"); pn_bool(pn_eq(_l3579, _r3579)); }))) {
        return pn_floor(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3580 = pv_name; PVal _r3580 = pn_str("ceil"); pn_bool(pn_eq(_l3580, _r3580)); }))) {
        return pn_ceil(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3581 = pv_name; PVal _r3581 = pn_str("round"); pn_bool(pn_eq(_l3581, _r3581)); }))) {
        return pn_round(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3582 = pv_name; PVal _r3582 = pn_str("exp"); pn_bool(pn_eq(_l3582, _r3582)); }))) {
        return pn_exp(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3583 = pv_name; PVal _r3583 = pn_str("log"); pn_bool(pn_eq(_l3583, _r3583)); }))) {
        return pn_log(pn_get(pv_vals, pn_int(0LL)));
      }
      if (pn_truthy(({ PVal _l3584 = pv_name; PVal _r3584 = pn_str("range"); pn_bool(pn_eq(_l3584, _r3584)); }))) {
        if (pn_truthy(({ PVal _l3585 = pn_len(pv_vals); PVal _r3585 = pn_int(1LL); pn_bool(pn_eq(_l3585, _r3585)); }))) {
          return pn_range((PVal[]){pn_get(pv_vals, pn_int(0LL))}, 1);
        }
        if (pn_truthy(({ PVal _l3586 = pn_len(pv_vals); PVal _r3586 = pn_int(2LL); pn_bool(pn_eq(_l3586, _r3586)); }))) {
          return pn_range((PVal[]){pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))}, 2);
        }
        return pn_range((PVal[]){pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)), pn_get(pv_vals, pn_int(2LL))}, 3);
      }
      if (pn_truthy(pn_dict_has(pn_get(pv_rt, pn_str("funcs")), pv_name))) {
        PVal pv_fn_node = pn_get(pn_get(pv_rt, pn_str("funcs")), pv_name);
        PVal pv_frame = pn_dict_new();
        PVal pv_p = pn_int(0LL);
        while (pn_truthy(({ PVal _l3587 = pv_p; PVal _r3587 = pn_len(pn_get(pv_fn_node, pn_str("params"))); pn_bool(pn_cmp(_l3587, _r3587) < 0); }))) {
          pn_set(pv_frame, pn_get(pn_get(pn_get(pv_fn_node, pn_str("params")), pv_p), pn_str("name")), pn_get(pv_vals, pv_p));
          pv_p = ({ PVal _l3588 = pv_p; PVal _r3588 = pn_int(1LL); pn_add(_l3588, _r3588); });
        }
        (void)(pn_list_push(pn_get(pv_rt, pn_str("envs")), pv_frame));
        (void)(pf_m10_run_block(pv_rt, pn_get(pv_fn_node, pn_str("body"))));
        PVal pv_result = pn_get(pv_rt, pn_str("ret_val"));
        pn_set(pv_rt, pn_str("ret"), pn_bool(0));
        pn_set(pv_rt, pn_str("ret_val"), pn_null());
        (void)(pn_list_pop(pn_get(pv_rt, pn_str("envs"))));
        if (pn_truthy(pn_get(pv_rt, pn_str("throwing")))) {
          return pn_null();
        }
        return pv_result;
      }
    }
  }
  if (pn_truthy(({ PVal _l3589 = pv_k; PVal _r3589 = pn_str("Method"); pn_bool(pn_eq(_l3589, _r3589)); }))) {
    PVal pv_obj = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("obj")));
    PVal pv_mname = pn_get(pv_e, pn_str("name"));
    if (pn_truthy(({ PVal _l3590 = pv_mname; PVal _r3590 = pn_str("push"); pn_bool(pn_eq(_l3590, _r3590)); }))) {
      (void)(pn_list_push(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))));
      return pn_null();
    }
    if (pn_truthy(({ PVal _l3591 = pv_mname; PVal _r3591 = pn_str("pop"); pn_bool(pn_eq(_l3591, _r3591)); }))) {
      return pn_list_pop(pv_obj);
    }
    if (pn_truthy(({ PVal _l3592 = pv_mname; PVal _r3592 = pn_str("len"); pn_bool(pn_eq(_l3592, _r3592)); }))) {
      return pn_len(pv_obj);
    }
    if (pn_truthy(({ PVal _l3593 = pv_mname; PVal _r3593 = pn_str("has"); pn_bool(pn_eq(_l3593, _r3593)); }))) {
      return pn_dict_has(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))));
    }
    if (pn_truthy(({ PVal _l3594 = pv_mname; PVal _r3594 = pn_str("upper"); pn_bool(pn_eq(_l3594, _r3594)); }))) {
      return pn_upper(pv_obj);
    }
    if (pn_truthy(({ PVal _l3595 = pv_mname; PVal _r3595 = pn_str("lower"); pn_bool(pn_eq(_l3595, _r3595)); }))) {
      return pn_lower(pv_obj);
    }
    if (pn_truthy(({ PVal _l3596 = pv_mname; PVal _r3596 = pn_str("trim"); pn_bool(pn_eq(_l3596, _r3596)); }))) {
      return pn_trim(pv_obj);
    }
    if (pn_truthy(({ PVal _l3597 = pv_mname; PVal _r3597 = pn_str("split"); pn_bool(pn_eq(_l3597, _r3597)); }))) {
      if (pn_truthy(({ PVal _l3598 = pn_len(pn_get(pv_e, pn_str("args"))); PVal _r3598 = pn_int(0LL); pn_bool(pn_eq(_l3598, _r3598)); }))) {
        return pn_split(pv_obj, pn_str(" "));
      }
      return pn_split(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))));
    }
    if (pn_truthy(({ PVal _l3599 = pv_mname; PVal _r3599 = pn_str("join"); pn_bool(pn_eq(_l3599, _r3599)); }))) {
      if (pn_truthy(({ PVal _l3600 = pn_len(pn_get(pv_e, pn_str("args"))); PVal _r3600 = pn_int(0LL); pn_bool(pn_eq(_l3600, _r3600)); }))) {
        return pn_join(pv_obj, pn_str(" "));
      }
      return pn_join(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))));
    }
    if (pn_truthy(({ PVal _l3601 = pv_mname; PVal _r3601 = pn_str("replace"); pn_bool(pn_eq(_l3601, _r3601)); }))) {
      return pn_replace(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))), pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(1LL))));
    }
    if (pn_truthy(({ PVal _l3602 = pv_mname; PVal _r3602 = pn_str("index_of"); pn_bool(pn_eq(_l3602, _r3602)); }))) {
      return pn_index_of(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))));
    }
    if (pn_truthy(({ PVal _l3603 = pv_mname; PVal _r3603 = pn_str("starts_with"); pn_bool(pn_eq(_l3603, _r3603)); }))) {
      return pn_starts_with(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))));
    }
    if (pn_truthy(({ PVal _l3604 = pv_mname; PVal _r3604 = pn_str("ends_with"); pn_bool(pn_eq(_l3604, _r3604)); }))) {
      return pn_ends_with(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))));
    }
    if (pn_truthy(({ PVal _l3605 = pv_mname; PVal _r3605 = pn_str("keys"); pn_bool(pn_eq(_l3605, _r3605)); }))) {
      return pn_keys(pv_obj);
    }
    if (pn_truthy(({ PVal _l3606 = pv_mname; PVal _r3606 = pn_str("values"); pn_bool(pn_eq(_l3606, _r3606)); }))) {
      return pn_values(pv_obj);
    }
    if (pn_truthy(({ PVal _l3607 = pv_mname; PVal _r3607 = pn_str("reverse"); pn_bool(pn_eq(_l3607, _r3607)); }))) {
      return pn_reverse(pv_obj);
    }
    if (pn_truthy(({ PVal _l3608 = pv_mname; PVal _r3608 = pn_str("sort"); pn_bool(pn_eq(_l3608, _r3608)); }))) {
      return pn_sort(pv_obj);
    }
    if (pn_truthy(({ PVal _l3609 = pv_mname; PVal _r3609 = pn_str("extend"); pn_bool(pn_eq(_l3609, _r3609)); }))) {
      return pn_extend(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))));
    }
    if (pn_truthy(({ PVal _l3610 = pv_mname; PVal _r3610 = pn_str("remove"); pn_bool(pn_eq(_l3610, _r3610)); }))) {
      return pn_remove(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))));
    }
  }
  return pn_null();
  return pn_null();
}

static PVal pf_m10_execute(PVal pv_prog) {
  PVal pv_rt = pf_m10_make_runtime(pv_prog);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3611 = pv_i; PVal _r3611 = pn_len(pn_get(pv_prog, pn_str("stmts"))); pn_bool(pn_cmp(_l3611, _r3611) < 0); }))) {
    PVal pv_s = pn_get(pn_get(pv_prog, pn_str("stmts")), pv_i);
    if (pn_truthy(({ PVal _a3612 = ({ PVal _a3613 = ({ PVal _l3614 = pn_get(pv_s, pn_str("k")); PVal _r3614 = pn_str("Fn"); pn_bool(!pn_eq(_l3614, _r3614)); }); pn_truthy(_a3613) ? (({ PVal _l3615 = pn_get(pv_s, pn_str("k")); PVal _r3615 = pn_str("Struct"); pn_bool(!pn_eq(_l3615, _r3615)); })) : _a3613; }); pn_truthy(_a3612) ? (({ PVal _l3616 = pn_get(pv_s, pn_str("k")); PVal _r3616 = pn_str("Import"); pn_bool(!pn_eq(_l3616, _r3616)); })) : _a3612; }))) {
      (void)(pf_m10_run_stmt(pv_rt, pv_s));
      if (pn_truthy(({ PVal _o3617 = pn_get(pv_rt, pn_str("ret")); pn_truthy(_o3617) ? _o3617 : (pn_get(pv_rt, pn_str("throwing"))); }))) {
        break;
      }
    }
    pv_i = ({ PVal _l3618 = pv_i; PVal _r3618 = pn_int(1LL); pn_add(_l3618, _r3618); });
  }
  if (pn_truthy(pn_get(pv_rt, pn_str("throwing")))) {
    (void)(pn_print((PVal[]){({ PVal _l3619 = pn_str("uncaught error: "); PVal _r3619 = pn_to_str(pn_get(pv_rt, pn_str("err_val"))); pn_add(_l3619, _r3619); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  return pn_null();
}

static PVal pf_m10_vm_new_session(void) {
  return ({ PVal _d3620 = pn_dict_new(); pn_dict_set(_d3620, pn_str("envs"), ({ PVal _l3621 = pn_list_new(); pn_list_push(_l3621, pn_dict_new()); _l3621; })); pn_dict_set(_d3620, pn_str("funcs"), pn_dict_new()); pn_dict_set(_d3620, pn_str("ret"), pn_bool(0)); pn_dict_set(_d3620, pn_str("ret_val"), pn_null()); pn_dict_set(_d3620, pn_str("brk"), pn_bool(0)); pn_dict_set(_d3620, pn_str("cont"), pn_bool(0)); pn_dict_set(_d3620, pn_str("throwing"), pn_bool(0)); pn_dict_set(_d3620, pn_str("err_val"), pn_null()); _d3620; });
  return pn_null();
}

static PVal pf_m10_vm_eval_program(PVal pv_rt, PVal pv_prog) {
  PVal pv_last = pn_null();
  PVal pv_i = pn_int(0LL);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  while (pn_truthy(({ PVal _l3622 = pv_i; PVal _r3622 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3622, _r3622) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l3623 = pn_get(pv_s, pn_str("k")); PVal _r3623 = pn_str("Fn"); pn_bool(pn_eq(_l3623, _r3623)); }))) {
      pn_set(pn_get(pv_rt, pn_str("funcs")), pn_get(pv_s, pn_str("name")), pv_s);
      pv_last = pn_null();
    } else {
      if (pn_truthy(({ PVal _l3624 = pn_get(pv_s, pn_str("k")); PVal _r3624 = pn_str("ExprStmt"); pn_bool(pn_eq(_l3624, _r3624)); }))) {
        pv_last = pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("expr")));
      } else {
        (void)(pf_m10_run_stmt(pv_rt, pv_s));
        pv_last = pn_null();
      }
    }
    if (pn_truthy(pn_get(pv_rt, pn_str("throwing")))) {
      PVal pv_err = pn_get(pv_rt, pn_str("err_val"));
      pn_set(pv_rt, pn_str("throwing"), pn_bool(0));
      pn_set(pv_rt, pn_str("err_val"), pn_null());
      return ({ PVal _d3625 = pn_dict_new(); pn_dict_set(_d3625, pn_str("ok"), pn_bool(0)); pn_dict_set(_d3625, pn_str("err"), pv_err); _d3625; });
    }
    pv_i = ({ PVal _l3626 = pv_i; PVal _r3626 = pn_int(1LL); pn_add(_l3626, _r3626); });
  }
  return ({ PVal _d3627 = pn_dict_new(); pn_dict_set(_d3627, pn_str("ok"), pn_bool(1)); pn_dict_set(_d3627, pn_str("value"), pv_last); _d3627; });
  return pn_null();
}

static PVal pf_m12_web_runtime_js(void) {
  PVal pv_s = pn_str("");
  pv_s = ({ PVal _l3628 = pv_s; PVal _r3628 = pn_str("// Pano WebGL2 + browser runtime (Pano 3D).\n// Generated by Pano toolchain: pano web / pano emit-js.\n(function () {\n  \"use strict\";\n\n  function fmt(v) {\n    if (v === null || v === undefined) return \"null\";\n    if (typeof v === \"boolean\") return v ? \"true\" : \"false\";\n    if (typeof v === \"number\") {\n      if (Number.isInteger(v)) return String(v);\n      return String(Number(v.toPrecision(15)));\n    }\n    if (typeof v === \"string\") return v;\n    if (Array.isArray(v)) {\n      var parts = [];\n      for (var i = 0; i < v.length; i++) parts.push(fmt(v[i]));\n      return \"[\" + parts.join(\", \") + \"]\";\n    }\n    if (typeof v === \"object\") {\n      var keys = Object.keys(v);\n      var out = [];\n      for (var k = 0; k < keys.length; k++) out.push(keys[k] + \": \" + fmt(v[keys[k]]));\n      return \"{\" + out.join(\", \") + \"}\";\n    }\n    return String(v);\n  }\n  function truthy(v) {\n    if (v === null || v === undefined || v === false) return false;\n    if (typeof v === \"number\") return v !== 0 && !Number.isNaN(v);\n    if (typeof v === \"string\") return v.length > 0;\n    return true;\n  }\n  function deepEq(a, b) {\n    if (a === b) return true;\n    if (a === null || b === null || a === undefined || b === undefined) return false;\n    if (Array.isArray(a) && Array.isArray(b)) {\n      if (a.length !== b.length) return false;\n      for (var i = 0; i < a.length; i++) if (!deepEq(a[i], b[i])) return false;\n      return true;\n    }\n    if (typeof a === \"object\" && typeof b === \"object\" && !Array.isArray(a) && !Array.isArray(b)) {\n      var ka = Object.keys(a), kb = Object.keys(b);\n      if (ka.length !== kb.length) return false;\n      for (var j = 0; j < ka.length; j++) {\n        if (!Object.prototype.hasOwnProperty.call(b, ka[j])) return false;\n        if (!deepEq(a[ka[j]], b[ka[j]])) return false;\n      }\n      return true;\n    }\n    return false;\n  }\n  function num(v) {\n    if (typeof v === \"number\") return v;\n    if (typeof v === \"boolean\") return v ? 1 : 0;\n    if (typeof v === \"string\") return Number(v);\n    return 0;\n  }\n  function add(a, b) {\n    if (typeof a === \"string\" || typeof b === \"string\") return fmt(a) + fmt(b);\n    return num(a) + num(b);\n  }\n  function sub(a, b) { return num(a) - num(b); }\n  function mul(a, b) { return num(a) * num(b); }\n  function div(a, b) {\n    var x = num(a), y = num(b);\n    if (y === 0) throw new Error(\"division by zero\");\n    if (Number.isInteger(x) && Number.isInteger(y)) return Math.floor(x / y);\n    return x / y;\n  }\n  function fdiv(a, b) {\n    var x = num(a), y = num(b);\n    if (y === 0) throw new Error(\"division by zero\");\n    return x / y;\n  }\n  function idiv(a, b) {\n    var x = num(a), y = num(b);\n    if (y === 0) throw new Error(\"division by zero\");\n    return Math.floor(x / y);\n  }\n  function mod(a, b) {\n    var x = num(a), y = num(b);\n    if (y === 0) throw new Error(\"modulo by zero\");\n    if (Number.isInteger(x) && Number.isInteger(y)) {\n      var r = ((x % y) + y) % y;\n      return r;\n    }\n    return x % y;\n  }\n  function cmp(a, b) {\n    if (typeof a === \"string\" && typeof b === \"string\") return a < b ? -1 : (a > b ? 1 : 0);\n    var x = num(a), y = num(b);\n    return x < y ? -1 : (x > y ? 1 : 0);\n  }\n  function get(obj, idx) {\n    if (obj === null || obj === undefined) return null;\n    if (typeof obj === \"string\") {\n      var i = num(idx);\n      if (i < 0) i = obj.length + i;\n      var c = obj.charAt(i);\n      return c === \"\" ? null : c;\n    }\n"); pn_add(_l3628, _r3628); });
  pv_s = ({ PVal _l3629 = pv_s; PVal _r3629 = pn_str("    if (Array.isArray(obj)) {\n      var j = num(idx);\n      if (j < 0) j = obj.length + j;\n      return j >= 0 && j < obj.length ? obj[j] : null;\n    }\n    if (typeof obj === \"object\") {\n      var key = String(idx);\n      return Object.prototype.hasOwnProperty.call(obj, key) ? obj[key] : null;\n    }\n    return null;\n  }\n  function slice(obj, start, end, stepArg) {\n    if (obj === null || obj === undefined) return null;\n    var step = (stepArg === null || stepArg === undefined) ? 1 : Math.trunc(num(stepArg));\n    if (step === 0) throw new Error(\"slice step cannot be zero\");\n    var isStr = typeof obj === \"string\";\n    if (!isStr && !Array.isArray(obj)) throw new Error(\"cannot slice value\");\n    var seq = isStr ? Array.from(obj) : obj;\n    var n = seq.length;\n    var out = [];\n    if (step === 1) {\n      var s1 = (start === null || start === undefined) ? 0 : Math.trunc(num(start));\n      var e1 = (end === null || end === undefined) ? n : Math.trunc(num(end));\n      if (s1 < 0) s1 += n;\n      if (e1 < 0) e1 += n;\n      if (s1 < 0) s1 = 0; else if (s1 > n) s1 = n;\n      if (e1 < 0) e1 = 0; else if (e1 > n) e1 = n;\n      out = s1 >= e1 ? [] : seq.slice(s1, e1);\n    } else if (step > 0) {\n      var s2 = (start === null || start === undefined) ? 0 : Math.trunc(num(start));\n      var e2 = (end === null || end === undefined) ? n : Math.trunc(num(end));\n      if (s2 < 0) s2 += n;\n      if (e2 < 0) e2 += n;\n      if (s2 < 0) s2 = 0; else if (s2 > n) s2 = n;\n      if (e2 < 0) e2 = 0; else if (e2 > n) e2 = n;\n      for (var i = s2; i < e2; i += step) out.push(seq[i]);\n    } else {\n      var s3 = (start === null || start === undefined) ? n - 1 : Math.trunc(num(start));\n      var e3 = (end === null || end === undefined) ? -1 : Math.trunc(num(end));\n      if (s3 < 0) s3 += n;\n      if (end !== null && end !== undefined && e3 < 0) e3 += n;\n      if (s3 < -1) s3 = -1; else if (s3 >= n) s3 = n - 1;\n      if (e3 < -1) e3 = -1; else if (e3 >= n) e3 = n - 1;\n      for (var j = s3; j > e3; j += step) out.push(seq[j]);\n    }\n    return isStr ? out.join(\"\") : out;\n  }\n  function set(obj, idx, val) {\n    if (Array.isArray(obj)) {\n      var j = num(idx);\n      if (j < 0) j = obj.length + j;\n      obj[j] = val;\n      return val;\n    }\n    if (typeof obj === \"object\" && obj !== null) {\n      obj[String(idx)] = val;\n      return val;\n    }\n    return val;\n  }\n  function field(obj, name) {\n    if (obj === null || obj === undefined) return null;\n    if (typeof obj === \"object\") {\n      if (Object.prototype.hasOwnProperty.call(obj, name)) return obj[name];\n      return null;\n    }\n    return null;\n  }\n  function makeDict(entries) {\n    var d = {};\n    for (var i = 0; i < entries.length; i++) d[String(entries[i][0])] = entries[i][1];\n    return d;\n  }\n  function iterable(v) {\n    if (v === null || v === undefined) return [];\n    if (Array.isArray(v)) return v;\n    if (typeof v === \"string\") return v.split(\"\");\n    if (typeof v === \"object\") return Object.keys(v);\n    return [];\n  }\n  function range(args) {\n    var a = 0, b = 0, step = 1;\n    if (args.length === 1) { b = num(args[0]); }\n    else if (args.length === 2) { a = num(args[0]); b = num(args[1]); }\n    else if (args.length >= 3) { a = num(args[0]); b = num(args[1]); step = num(args[2]); }\n    var out = [];\n    if (step === 0) return out;\n    if (step > 0) { for (var i = a; i < b; i += step) out.push(i); }\n    else { for (var j = a; j > b; j += step) out.push(j); }\n    return out;\n  }\n"); pn_add(_l3629, _r3629); });
  pv_s = ({ PVal _l3630 = pv_s; PVal _r3630 = pn_str("  function method(obj, name, args) {\n    if (name === \"len\") return len(obj);\n    if (name === \"push\") { obj.push(args[0]); return null; }\n    if (name === \"pop\") return obj.length > 0 ? obj.pop() : null;\n    if (name === \"has\") {\n      if (Array.isArray(obj)) return obj.some(function (x) { return deepEq(x, args[0]); });\n      if (typeof obj === \"object\" && obj !== null) return Object.prototype.hasOwnProperty.call(obj, String(args[0]));\n      if (typeof obj === \"string\") return obj.indexOf(String(args[0])) >= 0;\n      return false;\n    }\n    if (name === \"split\") {\n      var sep = args.length > 0 ? String(args[0]) : \" \";\n      return String(obj).split(sep);\n    }\n    if (name === \"join\") return obj.map(fmt).join(args.length > 0 ? String(args[0]) : \" \");\n    if (name === \"trim\") return String(obj).trim();\n    if (name === \"lower\") return String(obj).toLowerCase();\n    if (name === \"upper\") return String(obj).toUpperCase();\n    if (name === \"replace\") {\n      if (args.length >= 3 && fmt(args[2]) === \"1\") return String(obj).replace(String(args[0]), String(args[1]));\n      return String(obj).split(String(args[0])).join(String(args[1]));\n    }\n    if (name === \"index_of\") return String(obj).indexOf(String(args[0]));\n    if (name === \"starts_with\") return String(obj).startsWith(String(args[0]));\n    if (name === \"ends_with\") return String(obj).endsWith(String(args[0]));\n    if (name === \"keys\") return Object.keys(obj);\n    if (name === \"values\") return Object.keys(obj).map(function (k) { return obj[k]; });\n    if (name === \"remove\") {\n      if (Array.isArray(obj)) {\n        var idx = num(args[0]);\n        if (idx < 0) idx = obj.length + idx;\n        if (idx >= 0 && idx < obj.length) return obj.splice(idx, 1)[0];\n        return null;\n      }\n      if (typeof obj === \"object\" && obj !== null) {\n        var key = String(args[0]);\n        var val = obj[key];\n        delete obj[key];\n        return val === undefined ? null : val;\n      }\n      return null;\n    }\n    if (name === \"reverse\") { if (Array.isArray(obj)) obj.reverse(); return obj; }\n    if (name === \"sort\") {\n      if (Array.isArray(obj)) {\n        if (args.length > 0 && typeof args[0] === \"function\") obj.sort(args[0]);\n        else obj.sort(function (a, b) { return cmp(a, b); });\n      }\n      return obj;\n    }\n    if (name === \"extend\") {\n      if (Array.isArray(obj)) { for (var i = 0; i < args[0].length; i++) obj.push(args[0][i]); }\n      return null;\n    }\n    if (name === \"map\") return obj.map(function (x, i) { return args[0](x, i); });\n    if (name === \"filter\") return obj.filter(function (x, i) { return truthy(args[0](x, i)); });\n    throw new Error(\"unsupported Pano method in JS backend: \" + name);\n  }\n  function len(v) {\n    if (v === null || v === undefined) return 0;\n    if (typeof v === \"string\") {\n      var c = 0;\n      for (var i = 0; i < v.length; i++) {\n        var code = v.charCodeAt(i);\n        if (code >= 0xd800 && code <= 0xdbff && i + 1 < v.length) {\n          var next = v.charCodeAt(i + 1);\n          if (next >= 0xdc00 && next <= 0xdfff) i++;\n        }\n        c++;\n      }\n      return c;\n    }\n    if (Array.isArray(v)) return v.length;\n    if (typeof v === \"object\") return Object.keys(v).length;\n    return 0;\n  }\n  function utf8Bytes(s) {\n    var out = [];\n    var str = String(s);\n    for (var i = 0; i < str.length; i++) {\n      var code = str.codePointAt(i);\n      if (code > 0xffff) i++;\n"); pn_add(_l3630, _r3630); });
  pv_s = ({ PVal _l3631 = pv_s; PVal _r3631 = pn_str("      if (code < 0x80) out.push(code);\n      else if (code < 0x800) { out.push(0xc0 | (code >> 6)); out.push(0x80 | (code & 63)); }\n      else if (code < 0x10000) { out.push(0xe0 | (code >> 12)); out.push(0x80 | ((code >> 6) & 63)); out.push(0x80 | (code & 63)); }\n      else { out.push(0xf0 | (code >> 18)); out.push(0x80 | ((code >> 12) & 63)); out.push(0x80 | ((code >> 6) & 63)); out.push(0x80 | (code & 63)); }\n    }\n    return out;\n  }\n  function utf8String(arr) {\n    var bytes = arr.map(function (x) { return num(x) & 255; });\n    if (typeof TextDecoder !== \"undefined\") return new TextDecoder(\"utf-8\").decode(new Uint8Array(bytes));\n    var s = \"\";\n    for (var i = 0; i < bytes.length; i++) s += String.fromCharCode(bytes[i]);\n    return s;\n  }\n  function print(args) {\n    var str = args.map(fmt).join(\" \");\n    if (typeof console !== \"undefined\") console.log(str);\n    if (typeof document !== \"undefined\") {\n      var el = document.getElementById(\"pano-log\");\n      if (el) {\n        el.textContent += (el.textContent ? \"\\n\" : \"\") + str;\n        el.scrollTop = el.scrollHeight;\n      }\n    }\n  }\n\n  // ----- WebGL2 runtime -----\n  var G = {\n    gl: null, canvas: null, width: 0, height: 0, title: \"Pano 3D\",\n    shaders: [], programs: [], uniforms: [], attribs: [], buffers: [],\n    textures: [], framebuffers: [], renderbuffers: [],\n    currentProgram: null, enabledAttribs: [], errorHooks: false, autoResize: false, resizeHooked: false,\n    frames: 0, startMs: 0, lastMs: 0, fps: 0, animating: false,\n    keys: {}, mouseX: 0, mouseY: 0, mouseDX: 0, mouseDY: 0, mouseDown: false, wheelDelta: 0,\n    dragX: 0, dragY: 0, logLine: \"\"\n  };\n\n  function showFatal(msg) {\n    if (typeof console !== \"undefined\") console.error(msg);\n    if (typeof document !== \"undefined\") {\n      var el = document.getElementById(\"pano-error\");\n      if (el) { el.style.display = \"block\"; el.textContent = msg; }\n    }\n  }\n  function hudText(msg) {\n    G.logLine = msg;\n    if (typeof document !== \"undefined\") {\n      var el = document.getElementById(\"pano-status\");\n      if (el) el.textContent = msg;\n    }\n  }\n  function updateDataset() {\n    if (typeof document === \"undefined\" || !document.body) return;\n    document.body.dataset.panoFrames = String(G.frames);\n    document.body.dataset.panoTime = ((typeof performance !== \"undefined\" ? performance.now() : Date.now()) / 1000).toFixed(3);\n    document.body.dataset.panoGl = G.gl ? \"ok\" : \"none\";\n    if (G.logLine) document.body.dataset.panoStatus = G.logLine;\n  }\n\n  function installErrorHooks() {\n    if (G.errorHooks || typeof window === \"undefined\") return;\n    G.errorHooks = true;\n    window.addEventListener(\"error\", function (ev) {\n      var detail = ev && ev.error && ev.error.stack ? ev.error.stack : (ev && ev.message ? ev.message : \"unknown runtime error\");\n      showFatal(\"Uncaught error:\\n\" + detail);\n    });\n    window.addEventListener(\"unhandledrejection\", function (ev) {\n      var reason = ev && ev.reason;\n      var detail = reason && reason.stack ? reason.stack : String(reason || \"unhandled promise rejection\");\n      showFatal(\"Unhandled rejection:\\n\" + detail);\n    });\n  }\n  function glInit(title, w, h) {\n    if (typeof document === \"undefined\") return false;\n    installErrorHooks();\n    G.title = String(title);\n    G.width = Math.max(1, Math.floor(num(w)));\n    G.height = Math.max(1, Math.floor(num(h)));\n    document.title = G.title;\n"); pn_add(_l3631, _r3631); });
  pv_s = ({ PVal _l3632 = pv_s; PVal _r3632 = pn_str("    if (document.body) document.body.style.cssText = \"margin:0;overflow:hidden;background:#0b0e14;color:#dbe4f0;font-family:ui-monospace,Menlo,Consolas,monospace;\";\n    var old = document.getElementById(\"pano-canvas\");\n    if (old) old.remove();\n    var canvas = document.createElement(\"canvas\");\n    canvas.id = \"pano-canvas\";\n    canvas.width = G.width;\n    canvas.height = G.height;\n    canvas.style.cssText = \"display:block;width:100vw;height:100vh;object-fit:contain;background:#0b0e14;touch-action:none;\";\n    document.body.appendChild(canvas);\n    G.canvas = canvas;\n    var hud = document.getElementById(\"pano-hud\");\n    if (!hud) {\n      hud = document.createElement(\"div\");\n      hud.id = \"pano-hud\";\n      hud.style.cssText = \"position:fixed;left:12px;bottom:10px;font-size:12px;line-height:1.45;color:#dbe4f0;background:rgba(11,14,20,0.62);padding:8px 11px;border:1px solid rgba(219,228,240,0.18);border-radius:7px;pointer-events:none;white-space:pre;\";\n      hud.innerHTML = \"<b id=\\\"pano-title\\\"></b>\\n<span id=\\\"pano-status\\\"></span>\";\n      document.body.appendChild(hud);\n    }\n    var titleEl = document.getElementById(\"pano-title\");\n    if (titleEl) titleEl.textContent = G.title;\n    var err = document.getElementById(\"pano-error\");\n    if (!err) {\n      err = document.createElement(\"pre\");\n      err.id = \"pano-error\";\n      err.style.cssText = \"display:none;position:fixed;top:8px;left:8px;right:8px;max-height:40vh;overflow:auto;background:#3b0d0d;color:#ffd7d7;padding:10px;font-size:12px;z-index:10;white-space:pre-wrap;\";\n      document.body.appendChild(err);\n    }\n    var log = document.getElementById(\"pano-log\");\n    if (!log) {\n      log = document.createElement(\"pre\");\n      log.id = \"pano-log\";\n      log.style.cssText = \"display:none;\";\n      document.body.appendChild(log);\n    }\n    var gl = canvas.getContext(\"webgl2\", { antialias: true, alpha: false, powerPreference: \"high-performance\" });\n    if (!gl) {\n      showFatal(\"WebGL2 is not available in this browser/environment.\");\n      updateDataset();\n      return false;\n    }\n    G.gl = gl;\n    G.shaders = []; G.programs = []; G.uniforms = []; G.attribs = []; G.buffers = [];\n    G.textures = []; G.framebuffers = []; G.renderbuffers = [];\n    G.currentProgram = null;\n    G.enabledAttribs = [];\n    gl.viewport(0, 0, G.width, G.height);\n    window.addEventListener(\"keydown\", function (ev) {\n      G.keys[String(ev.key).toLowerCase()] = true;\n      if ([\"ArrowUp\", \"ArrowDown\", \"ArrowLeft\", \"ArrowRight\", \" \"].indexOf(ev.key) >= 0) ev.preventDefault();\n    });\n    window.addEventListener(\"keyup\", function (ev) { G.keys[String(ev.key).toLowerCase()] = false; });\n    window.addEventListener(\"blur\", function () { G.keys = {}; G.mouseDown = false; });\n    canvas.addEventListener(\"pointerdown\", function (ev) {\n      G.mouseDown = true; G.mouseX = ev.clientX; G.mouseY = ev.clientY; G.dragX = ev.clientX; G.dragY = ev.clientY;\n      if (canvas.setPointerCapture) { try { canvas.setPointerCapture(ev.pointerId); } catch (e) {} }\n    });\n    window.addEventListener(\"pointerup\", function () { G.mouseDown = false; });\n    window.addEventListener(\"pointermove\", function (ev) {\n      var rect = canvas.getBoundingClientRect();\n      G.mouseX = ev.clientX - rect.left;\n      G.mouseY = ev.clientY - rect.top;\n      if (G.mouseDown) { G.mouseDX += ev.clientX - G.dragX; G.mouseDY += ev.clientY - G.dragY; }\n      G.dragX = ev.clientX; G.dragY = ev.clientY;\n    });\n"); pn_add(_l3632, _r3632); });
  pv_s = ({ PVal _l3633 = pv_s; PVal _r3633 = pn_str("    canvas.addEventListener(\"wheel\", function (ev) { G.wheelDelta += ev.deltaY; ev.preventDefault(); }, { passive: false });\n    G.startMs = (typeof performance !== \"undefined\" ? performance.now() : Date.now());\n    G.lastMs = G.startMs;\n    updateDataset();\n    return true;\n  }\n  function glShader(type, src) {\n    var gl = G.gl; if (!gl) return -1;\n    var sh = gl.createShader(num(type));\n    gl.shaderSource(sh, String(src));\n    gl.compileShader(sh);\n    if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) {\n      var info = gl.getShaderInfoLog(sh) || \"unknown shader compile error\";\n      gl.deleteShader(sh);\n      showFatal(\"Shader compile error:\\n\" + info);\n      throw new Error(\"shader compile error: \" + info);\n    }\n    G.shaders.push(sh);\n    return G.shaders.length - 1;\n  }\n  function glProgram(vsId, fsId) {\n    var gl = G.gl; if (!gl) return -1;\n    var vs = G.shaders[num(vsId)];\n    var fs = G.shaders[num(fsId)];\n    if (!vs || !fs) {\n      showFatal(\"Program link error:\\ninvalid shader handle (\" + vsId + \", \" + fsId + \")\");\n      throw new Error(\"program link error: invalid shader handle\");\n    }\n    var p = gl.createProgram();\n    gl.attachShader(p, vs);\n    gl.attachShader(p, fs);\n    gl.linkProgram(p);\n    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) {\n      var info = gl.getProgramInfoLog(p) || \"unknown program link error\";\n      gl.deleteProgram(p);\n      showFatal(\"Program link error:\\n\" + info);\n      throw new Error(\"program link error: \" + info);\n    }\n    G.programs.push(p);\n    return G.programs.length - 1;\n  }\n  function glUseProgram(progId) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(progId);\n    var p = idx >= 0 && idx < G.programs.length ? G.programs[idx] : null;\n    if (!p) return null;\n    if (G.currentProgram !== null && G.currentProgram !== p) {\n      for (var i = 0; i < G.enabledAttribs.length; i++) {\n        gl.disableVertexAttribArray(G.enabledAttribs[i]);\n      }\n      G.enabledAttribs = [];\n    }\n    gl.useProgram(p);\n    G.currentProgram = p;\n    return null;\n  }\n  function glUniformLoc(progId, name) {\n    var gl = G.gl; if (!gl) return -1;\n    var p = G.programs[num(progId)];\n    if (!p) return -1;\n    G.uniforms.push(gl.getUniformLocation(p, String(name)));\n    return G.uniforms.length - 1;\n  }\n  function glAttribLoc(progId, name) {\n    var gl = G.gl; if (!gl) return -1;\n    var p = G.programs[num(progId)];\n    if (!p) return -1;\n    G.attribs.push(gl.getAttribLocation(p, String(name)));\n    return G.attribs.length - 1;\n  }\n  function glBufferWithUsage(data, usage) {\n    var gl = G.gl; if (!gl) return -1;\n    var buf = gl.createBuffer();\n    var arr = new Float32Array(data.map(num));\n    gl.bindBuffer(gl.ARRAY_BUFFER, buf);\n    gl.bufferData(gl.ARRAY_BUFFER, arr, usage);\n    G.buffers.push({ buf: buf, kind: \"array\", usage: usage, byteLen: arr.byteLength });\n    return G.buffers.length - 1;\n  }\n  function glBuffer(data) {\n    var gl = G.gl; if (!gl) return -1;\n    return glBufferWithUsage(data, gl.STATIC_DRAW);\n  }\n  function glBufferDynamic(data) {\n    var gl = G.gl; if (!gl) return -1;\n    return glBufferWithUsage(data, gl.DYNAMIC_DRAW);\n  }\n  function glBufferUpdate(id, data) {\n    var gl = G.gl; if (!gl) return null;\n    var b = G.buffers[num(id)];\n    if (!b || b.kind !== \"array\") return null;\n    var arr = new Float32Array(data.map(num));\n    gl.bindBuffer(gl.ARRAY_BUFFER, b.buf);\n    if (arr.byteLength === b.byteLen) {\n"); pn_add(_l3633, _r3633); });
  pv_s = ({ PVal _l3634 = pv_s; PVal _r3634 = pn_str("      gl.bufferSubData(gl.ARRAY_BUFFER, 0, arr);\n    } else {\n      gl.bufferData(gl.ARRAY_BUFFER, arr, b.usage || gl.DYNAMIC_DRAW);\n      b.byteLen = arr.byteLength;\n    }\n    return null;\n  }\n  function glIndexBuffer(data) {\n    var gl = G.gl; if (!gl) return -1;\n    var buf = gl.createBuffer();\n    var arr = new Uint32Array(data.map(function (x) { return num(x) >>> 0; }));\n    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, buf);\n    gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, arr, gl.STATIC_DRAW);\n    G.buffers.push({ buf: buf, kind: \"element\", usage: gl.STATIC_DRAW, byteLen: arr.byteLength });\n    return G.buffers.length - 1;\n  }\n  function glBindIndex(id) {\n    var gl = G.gl; if (!gl) return null;\n    var b = G.buffers[num(id)];\n    if (b && b.kind === \"element\") gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, b.buf);\n    return null;\n  }\n  function glBindAttrib(locId, bufId, size) {\n    var gl = G.gl; if (!gl) return null;\n    var loc = G.attribs[num(locId)];\n    if (typeof loc !== \"number\" || loc < 0) return null;\n    var b = G.buffers[num(bufId)];\n    if (!b || b.kind !== \"array\") return null;\n    gl.bindBuffer(gl.ARRAY_BUFFER, b.buf);\n    gl.enableVertexAttribArray(loc);\n    if (G.enabledAttribs.indexOf(loc) < 0) G.enabledAttribs.push(loc);\n    gl.vertexAttribPointer(loc, Math.max(1, num(size)), gl.FLOAT, false, 0, 0);\n    return null;\n  }\n  function installAutoResize() {\n    if (G.resizeHooked || typeof window === \"undefined\") return;\n    G.resizeHooked = true;\n    window.addEventListener(\"resize\", function () {\n      if (!G.autoResize || !G.gl) return;\n      var dpr = Math.min((typeof devicePixelRatio !== \"undefined\" ? devicePixelRatio : 1), 2);\n      var cw = Math.max(1, Math.floor(window.innerWidth * dpr));\n      var ch = Math.max(1, Math.floor(window.innerHeight * dpr));\n      G.width = cw; G.height = ch;\n      if (G.canvas) { G.canvas.width = cw; G.canvas.height = ch; G.canvas.style.objectFit = \"fill\"; }\n      G.gl.viewport(0, 0, cw, ch);\n    });\n  }\n  function glDisableAttrib(locId) {\n    var gl = G.gl; if (!gl) return null;\n    var loc = G.attribs[num(locId)];\n    if (typeof loc !== \"number\" || loc < 0) return null;\n    gl.disableVertexAttribArray(loc);\n    var pos = G.enabledAttribs.indexOf(loc);\n    if (pos >= 0) G.enabledAttribs.splice(pos, 1);\n    return null;\n  }\n  function glDeleteBuffer(id) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(id);\n    var b = idx >= 0 && idx < G.buffers.length ? G.buffers[idx] : null;\n    if (b && b.buf) { gl.deleteBuffer(b.buf); G.buffers[idx] = null; }\n    return null;\n  }\n  function glDeleteShader(id) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(id);\n    var s = idx >= 0 && idx < G.shaders.length ? G.shaders[idx] : null;\n    if (s) { gl.deleteShader(s); G.shaders[idx] = null; }\n    return null;\n  }\n  function glDeleteProgram(id) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(id);\n    var p = idx >= 0 && idx < G.programs.length ? G.programs[idx] : null;\n    if (p) {\n      if (G.currentProgram === p) G.currentProgram = null;\n      gl.deleteProgram(p);\n      G.programs[idx] = null;\n    }\n    return null;\n  }\n  function glAttribDivisor(locId, div) {\n    var gl = G.gl; if (!gl) return null;\n    var loc = G.attribs[num(locId)];\n    if (typeof loc !== \"number\" || loc < 0) return null;\n    gl.vertexAttribDivisor(loc, Math.max(0, Math.floor(num(div))));\n    return null;\n  }\n  function glTextureRgba(w, h, pixels) {\n    var gl = G.gl; if (!gl) return -1;\n"); pn_add(_l3634, _r3634); });
  pv_s = ({ PVal _l3635 = pv_s; PVal _r3635 = pn_str("    var tw = Math.max(1, Math.floor(num(w)));\n    var th = Math.max(1, Math.floor(num(h)));\n    var tex = gl.createTexture();\n    gl.bindTexture(gl.TEXTURE_2D, tex);\n    var data = new Uint8Array(tw * th * 4);\n    if (Array.isArray(pixels)) {\n      var lim = Math.min(data.length, pixels.length);\n      for (var i = 0; i < lim; i++) {\n        var v = num(pixels[i]);\n        data[i] = v < 0 ? 0 : (v > 255 ? 255 : Math.floor(v));\n      }\n    }\n    gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1);\n    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, tw, th, 0, gl.RGBA, gl.UNSIGNED_BYTE, data);\n    gl.generateMipmap(gl.TEXTURE_2D);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.REPEAT);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.REPEAT);\n    G.textures.push({ tex: tex, width: tw, height: th });\n    return G.textures.length - 1;\n  }\n  function glTextureEmpty(w, h) {\n    var gl = G.gl; if (!gl) return -1;\n    var tw = Math.max(1, Math.floor(num(w)));\n    var th = Math.max(1, Math.floor(num(h)));\n    var tex = gl.createTexture();\n    gl.bindTexture(gl.TEXTURE_2D, tex);\n    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, tw, th, 0, gl.RGBA, gl.UNSIGNED_BYTE, null);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);\n    G.textures.push({ tex: tex, width: tw, height: th });\n    return G.textures.length - 1;\n  }\n  function glTextureParams(texId, minF, magF, wrapS, wrapT) {\n    var gl = G.gl; if (!gl) return null;\n    var t = G.textures[num(texId)];\n    if (!t || !t.tex) return null;\n    gl.bindTexture(gl.TEXTURE_2D, t.tex);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, num(minF));\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, num(magF));\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, num(wrapS));\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, num(wrapT));\n    return null;\n  }\n  function glBindTexture(texId, unit) {\n    var gl = G.gl; if (!gl) return null;\n    var u = Math.max(0, Math.floor(num(unit)));\n    gl.activeTexture(gl.TEXTURE0 + u);\n    var idx = num(texId);\n    var t = idx >= 0 && idx < G.textures.length ? G.textures[idx] : null;\n    gl.bindTexture(gl.TEXTURE_2D, t && t.tex ? t.tex : null);\n    return null;\n  }\n  function glDeleteTexture(texId) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(texId);\n    var t = idx >= 0 && idx < G.textures.length ? G.textures[idx] : null;\n    if (t && t.tex) { gl.deleteTexture(t.tex); G.textures[idx] = null; }\n    return null;\n  }\n  function glFramebuffer(texId) {\n    var gl = G.gl; if (!gl) return -1;\n    var t = G.textures[num(texId)];\n    if (!t || !t.tex) return -1;\n    var fb = gl.createFramebuffer();\n    gl.bindFramebuffer(gl.FRAMEBUFFER, fb);\n    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, t.tex, 0);\n    var rb = gl.createRenderbuffer();\n    gl.bindRenderbuffer(gl.RENDERBUFFER, rb);\n    gl.renderbufferStorage(gl.RENDERBUFFER, gl.DEPTH_COMPONENT24, t.width, t.height);\n    gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.RENDERBUFFER, rb);\n    var status = gl.checkFramebufferStatus(gl.FRAMEBUFFER);\n"); pn_add(_l3635, _r3635); });
  pv_s = ({ PVal _l3636 = pv_s; PVal _r3636 = pn_str("    gl.bindFramebuffer(gl.FRAMEBUFFER, null);\n    if (status !== gl.FRAMEBUFFER_COMPLETE) {\n      gl.deleteFramebuffer(fb);\n      gl.deleteRenderbuffer(rb);\n      return -1;\n    }\n    G.renderbuffers.push(rb);\n    G.framebuffers.push({ fb: fb, rb: rb, width: t.width, height: t.height });\n    return G.framebuffers.length - 1;\n  }\n  function glBindFramebuffer(fbId) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(fbId);\n    if (idx < 0) {\n      gl.bindFramebuffer(gl.FRAMEBUFFER, null);\n      gl.viewport(0, 0, G.width, G.height);\n      return null;\n    }\n    var f = idx < G.framebuffers.length ? G.framebuffers[idx] : null;\n    if (!f || !f.fb) return null;\n    gl.bindFramebuffer(gl.FRAMEBUFFER, f.fb);\n    gl.viewport(0, 0, f.width, f.height);\n    return null;\n  }\n  function glReadPixel(x, y) {\n    var gl = G.gl; if (!gl) return [0, 0, 0, 0];\n    var out = new Uint8Array(4);\n    gl.readPixels(Math.floor(num(x)), Math.floor(num(y)), 1, 1, gl.RGBA, gl.UNSIGNED_BYTE, out);\n    return [out[0], out[1], out[2], out[3]];\n  }\n  function loc(id) { return G.uniforms[num(id)]; }\n  function glAnimate(name) {\n    if (G.animating) return null;\n    var fnName = \"pf_\" + String(name);\n    var fn = typeof globalThis !== \"undefined\" ? globalThis[fnName] : undefined;\n    if (typeof fn !== \"function\") {\n      showFatal(\"webgl_animate: function not found: \" + String(name));\n      throw new Error(\"webgl_animate: function not found: \" + String(name));\n    }\n    G.animating = true;\n    G.startMs = (typeof performance !== \"undefined\" ? performance.now() : Date.now());\n    G.lastMs = G.startMs;\n    function tick(ms) {\n      if (!G.animating) return;\n      var t = (ms - G.startMs) / 1000.0;\n      var dt = (ms - G.lastMs) / 1000.0;\n      if (dt > 0.1) dt = 0.1;\n      if (dt > 0) {\n        var instFps = 1.0 / dt;\n        G.fps = G.fps <= 0 ? instFps : (G.fps * 0.9 + instFps * 0.1);\n      }\n      G.lastMs = ms;\n      G.frames++;\n      try {\n        fn(t, dt);\n      } catch (err) {\n        G.animating = false;\n        showFatal(\"Runtime error in frame \" + G.frames + \":\\n\" + (err && err.stack ? err.stack : String(err)));\n        return;\n      }\n      G.mouseDX = 0; G.mouseDY = 0; G.wheelDelta = 0;\n      updateDataset();\n      if (typeof requestAnimationFrame === \"function\") requestAnimationFrame(tick);\n    }\n    if (typeof requestAnimationFrame === \"function\") requestAnimationFrame(tick);\n    return null;\n  }\n  function glCall(name, args) {\n    var gl = G.gl;\n    if (name === \"webgl_init\") return glInit(args[0], args[1], args[2]);\n    if (name === \"webgl_canvas_width\") return G.width;\n    if (name === \"webgl_canvas_height\") return G.height;\n    if (name === \"webgl_set_title\") { G.title = String(args[0]); if (typeof document !== \"undefined\") document.title = G.title; var el = document.getElementById(\"pano-title\"); if (el) el.textContent = G.title; updateDataset(); return null; }\n    if (name === \"webgl_log\") { hudText(String(args[0])); return null; }\n    if (name === \"webgl_elapsed\") { return ((typeof performance !== \"undefined\" ? performance.now() : Date.now()) - G.startMs) / 1000.0; }\n    if (name === \"webgl_fps\") return G.fps;\n    if (name === \"webgl_animate\") return glAnimate(args[0]);\n    if (name === \"webgl_key_down\") return !!G.keys[String(args[0]).toLowerCase()];\n    if (name === \"webgl_mouse_down\") return G.mouseDown;\n    if (name === \"webgl_mouse_x\") return G.mouseX;\n    if (name === \"webgl_mouse_y\") return G.mouseY;\n"); pn_add(_l3636, _r3636); });
  pv_s = ({ PVal _l3637 = pv_s; PVal _r3637 = pn_str("    if (name === \"webgl_mouse_dx\") return G.mouseDX;\n    if (name === \"webgl_mouse_dy\") return G.mouseDY;\n    if (name === \"webgl_wheel\") return G.wheelDelta;\n    if (!gl) {\n      if (name === \"webgl_shader\" || name === \"webgl_program\" || name === \"webgl_uniform\" || name === \"webgl_attrib\" || name === \"webgl_buffer\" || name === \"webgl_buffer_dynamic\" || name === \"webgl_index_buffer\" || name === \"webgl_texture_rgba\" || name === \"webgl_texture_empty\" || name === \"webgl_framebuffer\") return -1;\n      if (name === \"webgl_read_pixel\") return [0, 0, 0, 0];\n      if (name === \"webgl_gl_error\") return -1;\n      return null;\n    }\n    if (name === \"webgl_viewport\") { G.width = Math.floor(num(args[0])); G.height = Math.floor(num(args[1])); if (G.canvas) { G.canvas.width = G.width; G.canvas.height = G.height; } gl.viewport(0, 0, G.width, G.height); return null; }\n    if (name === \"webgl_viewport_auto\") {\n      var dpr = Math.min((typeof devicePixelRatio !== \"undefined\" ? devicePixelRatio : 1), 2);\n      var cw = Math.max(1, Math.floor(window.innerWidth * dpr));\n      var ch = Math.max(1, Math.floor(window.innerHeight * dpr));\n      G.width = cw; G.height = ch;\n      if (G.canvas) { G.canvas.width = cw; G.canvas.height = ch; G.canvas.style.objectFit = \"fill\"; }\n      gl.viewport(0, 0, cw, ch);\n      return null;\n    }\n    if (name === \"webgl_fullscreen\") {\n      if (document.documentElement.requestFullscreen) document.documentElement.requestFullscreen().catch(function () {});\n      return null;\n    }\n    if (name === \"webgl_clear_color\") { gl.clearColor(num(args[0]), num(args[1]), num(args[2]), num(args[3])); return null; }\n    if (name === \"webgl_clear_depth\") { gl.clearDepth(num(args[0])); return null; }\n    if (name === \"webgl_clear_stencil\") { gl.clearStencil(Math.floor(num(args[0]))); return null; }\n    if (name === \"webgl_auto_resize\") { G.autoResize = truthy(args[0]); installAutoResize(); return null; }\n    if (name === \"webgl_clear\") { gl.clear(num(args[0])); return null; }\n    if (name === \"webgl_enable\") { gl.enable(num(args[0])); return null; }\n    if (name === \"webgl_disable\") { gl.disable(num(args[0])); return null; }\n    if (name === \"webgl_blend_func\") { gl.blendFunc(num(args[0]), num(args[1])); return null; }\n    if (name === \"webgl_blend_func_separate\") { gl.blendFuncSeparate(num(args[0]), num(args[1]), num(args[2]), num(args[3])); return null; }\n    if (name === \"webgl_depth_mask\") { gl.depthMask(truthy(args[0])); return null; }\n    if (name === \"webgl_color_mask\") { gl.colorMask(truthy(args[0]), truthy(args[1]), truthy(args[2]), truthy(args[3])); return null; }\n    if (name === \"webgl_depth_func\") { gl.depthFunc(num(args[0])); return null; }\n    if (name === \"webgl_cull_face\") { gl.cullFace(num(args[0])); return null; }\n    if (name === \"webgl_front_face\") { gl.frontFace(num(args[0])); return null; }\n    if (name === \"webgl_line_width\") { gl.lineWidth(num(args[0])); return null; }\n    if (name === \"webgl_gl_error\") return gl.getError();\n    if (name === \"webgl_shader\") return glShader(args[0], args[1]);\n    if (name === \"webgl_program\") return glProgram(args[0], args[1]);\n    if (name === \"webgl_use_program\") return glUseProgram(args[0]);\n    if (name === \"webgl_uniform\") return glUniformLoc(args[0], args[1]);\n    if (name === \"webgl_attrib\") return glAttribLoc(args[0], args[1]);\n    if (name === \"webgl_uniform1i\") { gl.uniform1i(loc(args[0]), num(args[1]) | 0); return null; }\n"); pn_add(_l3637, _r3637); });
  pv_s = ({ PVal _l3638 = pv_s; PVal _r3638 = pn_str("    if (name === \"webgl_uniform1f\") { gl.uniform1f(loc(args[0]), num(args[1])); return null; }\n    if (name === \"webgl_uniform2f\") { gl.uniform2f(loc(args[0]), num(args[1]), num(args[2])); return null; }\n    if (name === \"webgl_uniform3f\") { gl.uniform3f(loc(args[0]), num(args[1]), num(args[2]), num(args[3])); return null; }\n    if (name === \"webgl_uniform4f\") { gl.uniform4f(loc(args[0]), num(args[1]), num(args[2]), num(args[3]), num(args[4])); return null; }\n    if (name === \"webgl_uniform_matrix4\") { gl.uniformMatrix4fv(loc(args[0]), false, new Float32Array(args[1].map(num))); return null; }\n    if (name === \"webgl_buffer\") return glBuffer(args[0]);\n    if (name === \"webgl_buffer_dynamic\") return glBufferDynamic(args[0]);\n    if (name === \"webgl_buffer_update\") return glBufferUpdate(args[0], args[1]);\n    if (name === \"webgl_index_buffer\") return glIndexBuffer(args[0]);\n    if (name === \"webgl_bind_index_buffer\") return glBindIndex(args[0]);\n    if (name === \"webgl_bind_attrib\") return glBindAttrib(args[0], args[1], args[2]);\n    if (name === \"webgl_attrib_divisor\") return glAttribDivisor(args[0], args[1]);\n    if (name === \"webgl_disable_attrib\") return glDisableAttrib(args[0]);\n    if (name === \"webgl_delete_buffer\") return glDeleteBuffer(args[0]);\n    if (name === \"webgl_delete_shader\") return glDeleteShader(args[0]);\n    if (name === \"webgl_delete_program\") return glDeleteProgram(args[0]);\n    if (name === \"webgl_texture_rgba\") return glTextureRgba(args[0], args[1], args[2]);\n    if (name === \"webgl_texture_empty\") return glTextureEmpty(args[0], args[1]);\n    if (name === \"webgl_texture_params\") return glTextureParams(args[0], args[1], args[2], args[3], args[4]);\n    if (name === \"webgl_bind_texture\") return glBindTexture(args[0], args[1]);\n    if (name === \"webgl_delete_texture\") return glDeleteTexture(args[0]);\n    if (name === \"webgl_framebuffer\") return glFramebuffer(args[0]);\n    if (name === \"webgl_bind_framebuffer\") return glBindFramebuffer(args[0]);\n    if (name === \"webgl_read_pixel\") return glReadPixel(args[0], args[1]);\n    if (name === \"webgl_scissor\") { gl.scissor(Math.floor(num(args[0])), Math.floor(num(args[1])), Math.max(0, Math.floor(num(args[2]))), Math.max(0, Math.floor(num(args[3])))); return null; }\n    if (name === \"webgl_draw_arrays\") { gl.drawArrays(num(args[0]), num(args[1]), num(args[2])); return null; }\n    if (name === \"webgl_draw_arrays_instanced\") { gl.drawArraysInstanced(num(args[0]), num(args[1]), num(args[2]), Math.max(0, Math.floor(num(args[3])))); return null; }\n    if (name === \"webgl_draw_elements\") { gl.drawElements(num(args[0]), num(args[1]), gl.UNSIGNED_INT, 0); return null; }\n    if (name === \"webgl_draw_elements_instanced\") { gl.drawElementsInstanced(num(args[0]), num(args[1]), gl.UNSIGNED_INT, 0, Math.max(0, Math.floor(num(args[2])))); return null; }\n    throw new Error(\"unknown webgl builtin: \" + name);\n  }\n\n  // ----- Generic builtins -----\n  function call(name, args) {\n    if (name.indexOf(\"webgl_\") === 0) return glCall(name, args);\n    switch (name) {\n      case \"print\": print(args); return null;\n      case \"len\": return len(args[0]);\n      case \"str\": return fmt(args[0]);\n      case \"int\": if (args.length > 1) return parseInt(String(args[0]), num(args[1])) | 0; return Math.trunc(num(args[0]));\n      case \"float\": return num(args[0]);\n      case \"bool\": return truthy(args[0]);\n      case \"abs\": return Math.abs(num(args[0]));\n"); pn_add(_l3638, _r3638); });
  pv_s = ({ PVal _l3639 = pv_s; PVal _r3639 = pn_str("      case \"min\": { var m = args[0]; for (var i = 1; i < args.length; i++) if (cmp(args[i], m) < 0) m = args[i]; return m; }\n      case \"max\": { var mx = args[0]; for (var j = 1; j < args.length; j++) if (cmp(args[j], mx) > 0) mx = args[j]; return mx; }\n      case \"sum\": { var s = 0; for (var k = 0; k < args[0].length; k++) s = add(s, args[0][k]); return s; }\n      case \"range\": return range(args);\n      case \"type_of\":\n        if (args[0] === null || args[0] === undefined) return \"null\";\n        if (typeof args[0] === \"boolean\") return \"bool\";\n        if (typeof args[0] === \"number\") return Number.isInteger(args[0]) ? \"int\" : \"float\";\n        if (typeof args[0] === \"string\") return \"string\";\n        if (Array.isArray(args[0])) return \"array\";\n        if (typeof args[0] === \"object\") return \"dict\";\n        return \"null\";\n      case \"ord\": { var st = String(args[0]); return st.length > 0 ? st.codePointAt(0) : 0; }\n      case \"chr\": return String.fromCodePoint(num(args[0]));\n      case \"utf8_bytes\": return utf8Bytes(args[0]);\n      case \"utf8_string\": return utf8String(args[0]);\n      case \"substring\": {\n        var ss = String(args[0]); var a = Math.max(0, num(args[1])); var b = Math.min(ss.length, num(args[2]));\n        return b > a ? ss.slice(a, b) : \"\";\n      }\n      case \"starts_with\": return String(args[0]).startsWith(String(args[1]));\n      case \"ends_with\": return String(args[0]).endsWith(String(args[1]));\n      case \"index_of\": {\n        var hay = String(args[0]); var needle = String(args[1]);\n        var from = args.length > 2 ? num(args[2]) : 0;\n        var pos = hay.indexOf(needle, from);\n        return pos;\n      }\n      case \"trim\": return String(args[0]).trim();\n      case \"lower\": return String(args[0]).toLowerCase();\n      case \"upper\": return String(args[0]).toUpperCase();\n      case \"replace\":\n        if (args.length >= 4 && num(args[3]) === 1) return String(args[0]).replace(String(args[1]), String(args[2]));\n        return String(args[0]).split(String(args[1])).join(String(args[2]));\n      case \"split\": {\n        if (args.length < 2) {\n          var ss2 = String(args[0]).trim(); return ss2 === \"\" ? [] : ss2.split(/\\s+/);\n        }\n        return String(args[0]).split(String(args[1]));\n      }\n      case \"join\": return args[0].map(fmt).join(String(args[1]));\n      case \"sqrt\": return Math.sqrt(num(args[0]));\n      case \"sin\": return Math.sin(num(args[0]));\n      case \"cos\": return Math.cos(num(args[0]));\n      case \"tan\": return Math.tan(num(args[0]));\n      case \"asin\": return Math.asin(num(args[0]));\n      case \"acos\": return Math.acos(num(args[0]));\n      case \"atan\": return Math.atan(num(args[0]));\n      case \"atan2\": return Math.atan2(num(args[0]), num(args[1]));\n      case \"pow\": return Math.pow(num(args[0]), num(args[1]));\n      case \"floor\": return Math.floor(num(args[0]));\n      case \"ceil\": return Math.ceil(num(args[0]));\n      case \"round\": return Math.round(num(args[0]));\n      case \"exp\": return Math.exp(num(args[0]));\n      case \"log\": return Math.log(num(args[0]));\n      case \"now\": return (typeof performance !== \"undefined\" ? performance.now() : Date.now()) / 1000.0;\n      case \"getpid\": return 1;\n      case \"exit\": if (typeof console !== \"undefined\") console.warn(\"Pano program exited with code \" + num(args[0] || 0)); return null;\n      case \"bit_and\": return num(args[0]) & num(args[1]);\n"); pn_add(_l3639, _r3639); });
  pv_s = ({ PVal _l3640 = pv_s; PVal _r3640 = pn_str("      case \"bit_or\": return num(args[0]) | num(args[1]);\n      case \"bit_xor\": return num(args[0]) ^ num(args[1]);\n      case \"bit_not\": return ~num(args[0]);\n      case \"bit_shl\": return num(args[0]) << num(args[1]);\n      case \"bit_shr\": return num(args[0]) >> num(args[1]);\n      default: throw new Error(\"unsupported Pano builtin in JS backend: \" + name);\n    }\n  }\n\n  var api = {\n    debug: function () { return {frames:G.frames, fps:G.fps, animating:G.animating, cw:G.width, ch:G.height, programs:G.programs.length, textures:G.textures.length, buffers:G.buffers.length, glErr:G.gl ? G.gl.getError() : -1}; },\n    fmt: fmt, truthy: truthy, deepEq: deepEq, num: num,\n    add: add, sub: sub, mul: mul, div: div, fdiv: fdiv, idiv: idiv, mod: mod, cmp: cmp,\n    get: get, set: set, slice: slice, field: field, makeDict: makeDict,\n    iterable: iterable, range: range, method: method, len: len,\n    utf8Bytes: utf8Bytes, utf8String: utf8String, print: print,\n    call: call, gl: G\n  };\n  if (typeof globalThis !== \"undefined\") globalThis.__pano = api;\n  if (typeof module !== \"undefined\" && module.exports) module.exports = api;\n})();\n"); pn_add(_l3640, _r3640); });
  return pv_s;
  return pn_null();
}

static PVal pf_m11_js_hex4(PVal pv_n) {
  PVal pv_hex = pn_str("0123456789abcdef");
  return ({ PVal _l3641 = ({ PVal _l3642 = ({ PVal _l3643 = ({ PVal _l3644 = pn_str(""); PVal _r3644 = pn_get(pv_hex, ({ PVal _l3645 = pv_n; PVal _r3645 = pn_int(4096LL); pn_fdiv(_l3645, _r3645); })); pn_add(_l3644, _r3644); }); PVal _r3643 = pn_get(pv_hex, ({ PVal _l3646 = ({ PVal _l3647 = pv_n; PVal _r3647 = pn_int(256LL); pn_fdiv(_l3647, _r3647); }); PVal _r3646 = pn_int(16LL); pn_mod(_l3646, _r3646); })); pn_add(_l3643, _r3643); }); PVal _r3642 = pn_get(pv_hex, ({ PVal _l3648 = ({ PVal _l3649 = pv_n; PVal _r3649 = pn_int(16LL); pn_fdiv(_l3649, _r3649); }); PVal _r3648 = pn_int(16LL); pn_mod(_l3648, _r3648); })); pn_add(_l3642, _r3642); }); PVal _r3641 = pn_get(pv_hex, ({ PVal _l3650 = pv_n; PVal _r3650 = pn_int(16LL); pn_mod(_l3650, _r3650); })); pn_add(_l3641, _r3641); });
  return pn_null();
}

static PVal pf_m11_js_u_escape(PVal pv_cp) {
  if (pn_truthy(({ PVal _l3651 = pv_cp; PVal _r3651 = pn_int(65536LL); pn_bool(pn_cmp(_l3651, _r3651) < 0); }))) {
    return ({ PVal _l3652 = pn_str("\\u"); PVal _r3652 = pf_m11_js_hex4(pv_cp); pn_add(_l3652, _r3652); });
  }
  PVal pv_v = ({ PVal _l3653 = pv_cp; PVal _r3653 = pn_int(65536LL); pn_sub(_l3653, _r3653); });
  return ({ PVal _l3654 = ({ PVal _l3655 = ({ PVal _l3656 = pn_str("\\u"); PVal _r3656 = pf_m11_js_hex4(({ PVal _l3657 = pn_int(55296LL); PVal _r3657 = ({ PVal _l3658 = pv_v; PVal _r3658 = pn_int(1024LL); pn_fdiv(_l3658, _r3658); }); pn_add(_l3657, _r3657); })); pn_add(_l3656, _r3656); }); PVal _r3655 = pn_str("\\u"); pn_add(_l3655, _r3655); }); PVal _r3654 = pf_m11_js_hex4(({ PVal _l3659 = pn_int(56320LL); PVal _r3659 = ({ PVal _l3660 = pv_v; PVal _r3660 = pn_int(1024LL); pn_mod(_l3660, _r3660); }); pn_add(_l3659, _r3659); })); pn_add(_l3654, _r3654); });
  return pn_null();
}

static PVal pf_m11_js_str_escape(PVal pv_text) {
  PVal pv_raw = pn_utf8_bytes(pv_text);
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  PVal pv_n = pn_len(pv_raw);
  while (pn_truthy(({ PVal _l3661 = pv_i; PVal _r3661 = pv_n; pn_bool(pn_cmp(_l3661, _r3661) < 0); }))) {
    PVal pv_b = pn_get(pv_raw, pv_i);
    if (pn_truthy(({ PVal _l3662 = pv_b; PVal _r3662 = pn_int(92LL); pn_bool(pn_eq(_l3662, _r3662)); }))) {
      pv_out = ({ PVal _l3663 = pv_out; PVal _r3663 = pn_str("\\\\"); pn_add(_l3663, _r3663); });
    } else {
      if (pn_truthy(({ PVal _l3664 = pv_b; PVal _r3664 = pn_int(34LL); pn_bool(pn_eq(_l3664, _r3664)); }))) {
        pv_out = ({ PVal _l3665 = pv_out; PVal _r3665 = pn_str("\\\""); pn_add(_l3665, _r3665); });
      } else {
        if (pn_truthy(({ PVal _l3666 = pv_b; PVal _r3666 = pn_int(10LL); pn_bool(pn_eq(_l3666, _r3666)); }))) {
          pv_out = ({ PVal _l3667 = pv_out; PVal _r3667 = pn_str("\\n"); pn_add(_l3667, _r3667); });
        } else {
          if (pn_truthy(({ PVal _l3668 = pv_b; PVal _r3668 = pn_int(13LL); pn_bool(pn_eq(_l3668, _r3668)); }))) {
            pv_out = ({ PVal _l3669 = pv_out; PVal _r3669 = pn_str("\\r"); pn_add(_l3669, _r3669); });
          } else {
            if (pn_truthy(({ PVal _l3670 = pv_b; PVal _r3670 = pn_int(9LL); pn_bool(pn_eq(_l3670, _r3670)); }))) {
              pv_out = ({ PVal _l3671 = pv_out; PVal _r3671 = pn_str("\\t"); pn_add(_l3671, _r3671); });
            } else {
              if (pn_truthy(({ PVal _l3672 = pv_b; PVal _r3672 = pn_int(0LL); pn_bool(pn_eq(_l3672, _r3672)); }))) {
                pv_out = ({ PVal _l3673 = pv_out; PVal _r3673 = pn_str("\\0"); pn_add(_l3673, _r3673); });
              } else {
                if (pn_truthy(({ PVal _a3674 = ({ PVal _a3675 = ({ PVal _l3676 = pv_b; PVal _r3676 = pn_int(60LL); pn_bool(pn_eq(_l3676, _r3676)); }); pn_truthy(_a3675) ? (({ PVal _l3677 = ({ PVal _l3678 = pv_i; PVal _r3678 = pn_int(1LL); pn_add(_l3678, _r3678); }); PVal _r3677 = pv_n; pn_bool(pn_cmp(_l3677, _r3677) < 0); })) : _a3675; }); pn_truthy(_a3674) ? (({ PVal _o3679 = ({ PVal _l3680 = pn_get(pv_raw, ({ PVal _l3681 = pv_i; PVal _r3681 = pn_int(1LL); pn_add(_l3681, _r3681); })); PVal _r3680 = pn_int(47LL); pn_bool(pn_eq(_l3680, _r3680)); }); pn_truthy(_o3679) ? _o3679 : (({ PVal _l3682 = pn_get(pv_raw, ({ PVal _l3683 = pv_i; PVal _r3683 = pn_int(1LL); pn_add(_l3683, _r3683); })); PVal _r3682 = pn_int(33LL); pn_bool(pn_eq(_l3682, _r3682)); })); })) : _a3674; }))) {
                  pv_out = ({ PVal _l3684 = pv_out; PVal _r3684 = pn_str("\\u003c"); pn_add(_l3684, _r3684); });
                } else {
                  if (pn_truthy(({ PVal _a3685 = ({ PVal _l3686 = pv_b; PVal _r3686 = pn_int(32LL); pn_bool(pn_cmp(_l3686, _r3686) >= 0); }); pn_truthy(_a3685) ? (({ PVal _l3687 = pv_b; PVal _r3687 = pn_int(126LL); pn_bool(pn_cmp(_l3687, _r3687) <= 0); })) : _a3685; }))) {
                    pv_out = ({ PVal _l3688 = pv_out; PVal _r3688 = pn_chr(pv_b); pn_add(_l3688, _r3688); });
                  } else {
                    if (pn_truthy(({ PVal _a3689 = ({ PVal _a3690 = ({ PVal _l3691 = pv_b; PVal _r3691 = pn_int(194LL); pn_bool(pn_cmp(_l3691, _r3691) >= 0); }); pn_truthy(_a3690) ? (({ PVal _l3692 = pv_b; PVal _r3692 = pn_int(223LL); pn_bool(pn_cmp(_l3692, _r3692) <= 0); })) : _a3690; }); pn_truthy(_a3689) ? (({ PVal _l3693 = ({ PVal _l3694 = pv_i; PVal _r3694 = pn_int(1LL); pn_add(_l3694, _r3694); }); PVal _r3693 = pv_n; pn_bool(pn_cmp(_l3693, _r3693) < 0); })) : _a3689; }))) {
                      PVal pv_cp = ({ PVal _l3695 = ({ PVal _l3696 = ({ PVal _l3697 = pv_b; PVal _r3697 = pn_int(192LL); pn_sub(_l3697, _r3697); }); PVal _r3696 = pn_int(64LL); pn_mul(_l3696, _r3696); }); PVal _r3695 = ({ PVal _l3698 = pn_get(pv_raw, ({ PVal _l3699 = pv_i; PVal _r3699 = pn_int(1LL); pn_add(_l3699, _r3699); })); PVal _r3698 = pn_int(128LL); pn_sub(_l3698, _r3698); }); pn_add(_l3695, _r3695); });
                      pv_out = ({ PVal _l3700 = pv_out; PVal _r3700 = pf_m11_js_u_escape(pv_cp); pn_add(_l3700, _r3700); });
                      pv_i = ({ PVal _l3701 = pv_i; PVal _r3701 = pn_int(1LL); pn_add(_l3701, _r3701); });
                    } else {
                      if (pn_truthy(({ PVal _a3702 = ({ PVal _a3703 = ({ PVal _l3704 = pv_b; PVal _r3704 = pn_int(224LL); pn_bool(pn_cmp(_l3704, _r3704) >= 0); }); pn_truthy(_a3703) ? (({ PVal _l3705 = pv_b; PVal _r3705 = pn_int(239LL); pn_bool(pn_cmp(_l3705, _r3705) <= 0); })) : _a3703; }); pn_truthy(_a3702) ? (({ PVal _l3706 = ({ PVal _l3707 = pv_i; PVal _r3707 = pn_int(2LL); pn_add(_l3707, _r3707); }); PVal _r3706 = pv_n; pn_bool(pn_cmp(_l3706, _r3706) < 0); })) : _a3702; }))) {
                        PVal pv_cp = ({ PVal _l3708 = ({ PVal _l3709 = ({ PVal _l3710 = ({ PVal _l3711 = pv_b; PVal _r3711 = pn_int(224LL); pn_sub(_l3711, _r3711); }); PVal _r3710 = pn_int(4096LL); pn_mul(_l3710, _r3710); }); PVal _r3709 = ({ PVal _l3712 = ({ PVal _l3713 = pn_get(pv_raw, ({ PVal _l3714 = pv_i; PVal _r3714 = pn_int(1LL); pn_add(_l3714, _r3714); })); PVal _r3713 = pn_int(128LL); pn_sub(_l3713, _r3713); }); PVal _r3712 = pn_int(64LL); pn_mul(_l3712, _r3712); }); pn_add(_l3709, _r3709); }); PVal _r3708 = ({ PVal _l3715 = pn_get(pv_raw, ({ PVal _l3716 = pv_i; PVal _r3716 = pn_int(2LL); pn_add(_l3716, _r3716); })); PVal _r3715 = pn_int(128LL); pn_sub(_l3715, _r3715); }); pn_add(_l3708, _r3708); });
                        pv_out = ({ PVal _l3717 = pv_out; PVal _r3717 = pf_m11_js_u_escape(pv_cp); pn_add(_l3717, _r3717); });
                        pv_i = ({ PVal _l3718 = pv_i; PVal _r3718 = pn_int(2LL); pn_add(_l3718, _r3718); });
                      } else {
                        if (pn_truthy(({ PVal _a3719 = ({ PVal _a3720 = ({ PVal _l3721 = pv_b; PVal _r3721 = pn_int(240LL); pn_bool(pn_cmp(_l3721, _r3721) >= 0); }); pn_truthy(_a3720) ? (({ PVal _l3722 = pv_b; PVal _r3722 = pn_int(244LL); pn_bool(pn_cmp(_l3722, _r3722) <= 0); })) : _a3720; }); pn_truthy(_a3719) ? (({ PVal _l3723 = ({ PVal _l3724 = pv_i; PVal _r3724 = pn_int(3LL); pn_add(_l3724, _r3724); }); PVal _r3723 = pv_n; pn_bool(pn_cmp(_l3723, _r3723) < 0); })) : _a3719; }))) {
                          PVal pv_cp = ({ PVal _l3725 = ({ PVal _l3726 = ({ PVal _l3727 = ({ PVal _l3728 = ({ PVal _l3729 = pv_b; PVal _r3729 = pn_int(240LL); pn_sub(_l3729, _r3729); }); PVal _r3728 = pn_int(262144LL); pn_mul(_l3728, _r3728); }); PVal _r3727 = ({ PVal _l3730 = ({ PVal _l3731 = pn_get(pv_raw, ({ PVal _l3732 = pv_i; PVal _r3732 = pn_int(1LL); pn_add(_l3732, _r3732); })); PVal _r3731 = pn_int(128LL); pn_sub(_l3731, _r3731); }); PVal _r3730 = pn_int(4096LL); pn_mul(_l3730, _r3730); }); pn_add(_l3727, _r3727); }); PVal _r3726 = ({ PVal _l3733 = ({ PVal _l3734 = pn_get(pv_raw, ({ PVal _l3735 = pv_i; PVal _r3735 = pn_int(2LL); pn_add(_l3735, _r3735); })); PVal _r3734 = pn_int(128LL); pn_sub(_l3734, _r3734); }); PVal _r3733 = pn_int(64LL); pn_mul(_l3733, _r3733); }); pn_add(_l3726, _r3726); }); PVal _r3725 = ({ PVal _l3736 = pn_get(pv_raw, ({ PVal _l3737 = pv_i; PVal _r3737 = pn_int(3LL); pn_add(_l3737, _r3737); })); PVal _r3736 = pn_int(128LL); pn_sub(_l3736, _r3736); }); pn_add(_l3725, _r3725); });
                          pv_out = ({ PVal _l3738 = pv_out; PVal _r3738 = pf_m11_js_u_escape(pv_cp); pn_add(_l3738, _r3738); });
                          pv_i = ({ PVal _l3739 = pv_i; PVal _r3739 = pn_int(3LL); pn_add(_l3739, _r3739); });
                        } else {
                          pv_out = ({ PVal _l3740 = pv_out; PVal _r3740 = pf_m11_js_u_escape(pn_int(65533LL)); pn_add(_l3740, _r3740); });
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
    pv_i = ({ PVal _l3741 = pv_i; PVal _r3741 = pn_int(1LL); pn_add(_l3741, _r3741); });
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m11_js_var(PVal pv_name) {
  return ({ PVal _l3742 = pn_str("pv_"); PVal _r3742 = pv_name; pn_add(_l3742, _r3742); });
  return pn_null();
}

static PVal pf_m11_js_fn(PVal pv_name) {
  return ({ PVal _l3743 = pn_str("pf_"); PVal _r3743 = pv_name; pn_add(_l3743, _r3743); });
  return pn_null();
}

static PVal pf_m11_js_num_lit(PVal pv_v) {
  PVal pv_s = pn_to_str(pv_v);
  PVal pv_has_dot = pn_bool(0);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3744 = pv_i; PVal _r3744 = pn_len(pv_s); pn_bool(pn_cmp(_l3744, _r3744) < 0); }))) {
    PVal pv_c = pn_substring(pv_s, pv_i, ({ PVal _l3745 = pv_i; PVal _r3745 = pn_int(1LL); pn_add(_l3745, _r3745); }));
    if (pn_truthy(({ PVal _o3746 = ({ PVal _o3747 = ({ PVal _l3748 = pv_c; PVal _r3748 = pn_str("."); pn_bool(pn_eq(_l3748, _r3748)); }); pn_truthy(_o3747) ? _o3747 : (({ PVal _l3749 = pv_c; PVal _r3749 = pn_str("e"); pn_bool(pn_eq(_l3749, _r3749)); })); }); pn_truthy(_o3746) ? _o3746 : (({ PVal _l3750 = pv_c; PVal _r3750 = pn_str("E"); pn_bool(pn_eq(_l3750, _r3750)); })); }))) {
      pv_has_dot = pn_bool(1);
    }
    pv_i = ({ PVal _l3751 = pv_i; PVal _r3751 = pn_int(1LL); pn_add(_l3751, _r3751); });
  }
  if (pn_truthy(pn_bool(!pn_truthy(pv_has_dot)))) {
    pv_s = ({ PVal _l3752 = pv_s; PVal _r3752 = pn_str(".0"); pn_add(_l3752, _r3752); });
  }
  return pv_s;
  return pn_null();
}

static PVal pf_m11_js_dirname(PVal pv_path) {
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  if (pn_truthy(({ PVal _l3753 = pn_len(pv_parts); PVal _r3753 = pn_int(1LL); pn_bool(pn_cmp(_l3753, _r3753) <= 0); }))) {
    return pn_str(".");
  }
  (void)(pn_list_pop(pv_parts));
  PVal pv_joined = pn_join(pv_parts, pn_str("/"));
  if (pn_truthy(({ PVal _l3754 = pn_len(pv_joined); PVal _r3754 = pn_int(0LL); pn_bool(pn_eq(_l3754, _r3754)); }))) {
    return pn_str("/");
  }
  return pv_joined;
  return pn_null();
}

static PVal pf_m11_js_normalize(PVal pv_path) {
  PVal pv_absolute = pn_starts_with(pv_path, pn_str("/"));
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  PVal pv_stack = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3755 = pv_i; PVal _r3755 = pn_len(pv_parts); pn_bool(pn_cmp(_l3755, _r3755) < 0); }))) {
    PVal pv_p = pn_get(pv_parts, pv_i);
    if (pn_truthy(({ PVal _o3756 = ({ PVal _l3757 = pv_p; PVal _r3757 = pn_str(""); pn_bool(pn_eq(_l3757, _r3757)); }); pn_truthy(_o3756) ? _o3756 : (({ PVal _l3758 = pv_p; PVal _r3758 = pn_str("."); pn_bool(pn_eq(_l3758, _r3758)); })); }))) {
      pv_i = ({ PVal _l3759 = pv_i; PVal _r3759 = pn_int(1LL); pn_add(_l3759, _r3759); });
      continue;
    }
    if (pn_truthy(({ PVal _l3760 = pv_p; PVal _r3760 = pn_str(".."); pn_bool(pn_eq(_l3760, _r3760)); }))) {
      if (pn_truthy(({ PVal _a3761 = ({ PVal _l3762 = pn_len(pv_stack); PVal _r3762 = pn_int(0LL); pn_bool(pn_cmp(_l3762, _r3762) > 0); }); pn_truthy(_a3761) ? (({ PVal _l3763 = pn_get(pv_stack, ({ PVal _l3764 = pn_len(pv_stack); PVal _r3764 = pn_int(1LL); pn_sub(_l3764, _r3764); })); PVal _r3763 = pn_str(".."); pn_bool(!pn_eq(_l3763, _r3763)); })) : _a3761; }))) {
        (void)(pn_list_pop(pv_stack));
      } else {
        if (pn_truthy(pn_bool(!pn_truthy(pv_absolute)))) {
          (void)(pn_list_push(pv_stack, pn_str("..")));
        }
      }
    } else {
      (void)(pn_list_push(pv_stack, pv_p));
    }
    pv_i = ({ PVal _l3765 = pv_i; PVal _r3765 = pn_int(1LL); pn_add(_l3765, _r3765); });
  }
  PVal pv_out = pn_join(pv_stack, pn_str("/"));
  if (pn_truthy(pv_absolute)) {
    return ({ PVal _l3766 = pn_str("/"); PVal _r3766 = pv_out; pn_add(_l3766, _r3766); });
  }
  if (pn_truthy(({ PVal _l3767 = pn_len(pv_out); PVal _r3767 = pn_int(0LL); pn_bool(pn_eq(_l3767, _r3767)); }))) {
    return pn_str(".");
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m11_js_resolve_module(PVal pv_base_file, PVal pv_imp_path) {
  PVal pv_target = pv_imp_path;
  if (pn_truthy(pn_bool(!pn_truthy(pn_starts_with(pv_target, pn_str("/")))))) {
    pv_target = ({ PVal _l3768 = ({ PVal _l3769 = pf_m11_js_dirname(pv_base_file); PVal _r3769 = pn_str("/"); pn_add(_l3769, _r3769); }); PVal _r3768 = pv_target; pn_add(_l3768, _r3768); });
  }
  if (pn_truthy(pn_bool(!pn_truthy(pn_ends_with(pv_target, pn_str(".pn")))))) {
    pv_target = ({ PVal _l3770 = pv_target; PVal _r3770 = pn_str(".pn"); pn_add(_l3770, _r3770); });
  }
  return pf_m11_js_normalize(pv_target);
  return pn_null();
}

static PVal pf_m11_js_collect(PVal pv_file_path, PVal pv_visited, PVal pv_mod_exports, PVal pv_mod_counter, PVal pv_fn_nodes, PVal pv_main_stmts, PVal pv_is_entry) {
  PVal pv_norm = pf_m11_js_normalize(pv_file_path);
  if (pn_truthy(pn_dict_has(pv_visited, pv_norm))) {
    return pn_null();
  }
  pn_set(pv_visited, pv_norm, pn_bool(1));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_norm))))) {
    (void)(pn_print((PVal[]){({ PVal _l3771 = pn_str("error: imported module not found: "); PVal _r3771 = pv_norm; pn_add(_l3771, _r3771); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  PVal pv_src = pn_read_file(pv_norm);
  PVal pv_ctx = pf_m1_make_context(pv_norm, pv_src);
  PVal pv_prog = pf_m4_parse(pv_ctx, pf_m2_tokenize(pv_ctx));
  if (pn_truthy(({ PVal _l3772 = pn_get(pv_ctx, pn_str("errors")); PVal _r3772 = pn_int(0LL); pn_bool(pn_eq(_l3772, _r3772)); }))) {
    (void)(pf_m6_check(pv_ctx, pv_prog));
  }
  if (pn_truthy(({ PVal _l3773 = pn_get(pv_ctx, pn_str("errors")); PVal _r3773 = pn_int(0LL); pn_bool(pn_cmp(_l3773, _r3773) > 0); }))) {
    (void)(pn_print((PVal[]){pf_m1_format_human(pv_ctx)}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  PVal pv_prefix = pn_str("");
  if (pn_truthy(pn_bool(!pn_truthy(pv_is_entry)))) {
    PVal pv_mid = pn_get(pv_mod_counter, pn_str("n"));
    pn_set(pv_mod_counter, pn_str("n"), ({ PVal _l3774 = pv_mid; PVal _r3774 = pn_int(1LL); pn_add(_l3774, _r3774); }));
    pv_prefix = ({ PVal _l3775 = ({ PVal _l3776 = pn_str("m"); PVal _r3776 = pn_to_str(pv_mid); pn_add(_l3776, _r3776); }); PVal _r3775 = pn_str("_"); pn_add(_l3775, _r3775); });
  }
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3777 = pv_i; PVal _r3777 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3777, _r3777) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _a3778 = ({ PVal _a3779 = ({ PVal _l3780 = pn_get(pv_s, pn_str("k")); PVal _r3780 = pn_str("Import"); pn_bool(pn_eq(_l3780, _r3780)); }); pn_truthy(_a3779) ? (pn_dict_has(pv_s, pn_str("path"))) : _a3779; }); pn_truthy(_a3778) ? (({ PVal _l3781 = pn_len(pn_get(pv_s, pn_str("path"))); PVal _r3781 = pn_int(0LL); pn_bool(pn_cmp(_l3781, _r3781) > 0); })) : _a3778; }))) {
      PVal pv_dep = pf_m11_js_resolve_module(pv_norm, pn_get(pv_s, pn_str("path")));
      (void)(pf_m11_js_collect(pv_dep, pv_visited, pv_mod_exports, pv_mod_counter, pv_fn_nodes, pv_main_stmts, pn_bool(0)));
    }
    pv_i = ({ PVal _l3782 = pv_i; PVal _r3782 = pn_int(1LL); pn_add(_l3782, _r3782); });
  }
  PVal pv_local_fns = pn_dict_new();
  PVal pv_exports = pn_dict_new();
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3783 = pv_i; PVal _r3783 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3783, _r3783) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l3784 = pn_get(pv_s, pn_str("k")); PVal _r3784 = pn_str("Fn"); pn_bool(pn_eq(_l3784, _r3784)); }))) {
      PVal pv_mangled = ({ PVal _l3785 = pv_prefix; PVal _r3785 = pn_get(pv_s, pn_str("name")); pn_add(_l3785, _r3785); });
      pn_set(pv_local_fns, pn_get(pv_s, pn_str("name")), pv_mangled);
      pn_set(pv_exports, pn_get(pv_s, pn_str("name")), pv_mangled);
    }
    pv_i = ({ PVal _l3786 = pv_i; PVal _r3786 = pn_int(1LL); pn_add(_l3786, _r3786); });
  }
  pn_set(pv_mod_exports, pv_norm, pv_exports);
  PVal pv_mod_fn_map = pn_dict_new();
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3787 = pv_i; PVal _r3787 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3787, _r3787) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _a3788 = ({ PVal _a3789 = ({ PVal _l3790 = pn_get(pv_s, pn_str("k")); PVal _r3790 = pn_str("Import"); pn_bool(pn_eq(_l3790, _r3790)); }); pn_truthy(_a3789) ? (pn_dict_has(pv_s, pn_str("path"))) : _a3789; }); pn_truthy(_a3788) ? (({ PVal _l3791 = pn_len(pn_get(pv_s, pn_str("path"))); PVal _r3791 = pn_int(0LL); pn_bool(pn_cmp(_l3791, _r3791) > 0); })) : _a3788; }))) {
      PVal pv_dep = pf_m11_js_resolve_module(pv_norm, pn_get(pv_s, pn_str("path")));
      if (pn_truthy(pn_dict_has(pv_mod_exports, pv_dep))) {
        PVal pv_dep_exp = pn_get(pv_mod_exports, pv_dep);
        PVal pv_s_aliases = pn_dict_new();
        if (pn_truthy(pn_dict_has(pv_s, pn_str("aliases")))) {
          pv_s_aliases = pn_get(pv_s, pn_str("aliases"));
        }
        PVal pv_ni = pn_int(0LL);
        while (pn_truthy(({ PVal _l3792 = pv_ni; PVal _r3792 = pn_len(pn_get(pv_s, pn_str("names"))); pn_bool(pn_cmp(_l3792, _r3792) < 0); }))) {
          PVal pv_local_name = pn_get(pn_get(pv_s, pn_str("names")), pv_ni);
          PVal pv_orig_name = pv_local_name;
          if (pn_truthy(pn_dict_has(pv_s_aliases, pv_local_name))) {
            pv_orig_name = pn_get(pv_s_aliases, pv_local_name);
          }
          if (pn_truthy(pn_dict_has(pv_dep_exp, pv_orig_name))) {
            pn_set(pv_mod_fn_map, pv_local_name, pn_get(pv_dep_exp, pv_orig_name));
          }
          pv_ni = ({ PVal _l3793 = pv_ni; PVal _r3793 = pn_int(1LL); pn_add(_l3793, _r3793); });
        }
      }
    }
    pv_i = ({ PVal _l3794 = pv_i; PVal _r3794 = pn_int(1LL); pn_add(_l3794, _r3794); });
  }
  { PVal _it3795 = pn_iter_keys(pv_local_fns); for (int64_t _i3795 = 0; _i3795 < _it3795.u.l->len; _i3795++) { PVal pv_lname = _it3795.u.l->items[_i3795];
    pn_set(pv_mod_fn_map, pv_lname, pn_get(pv_local_fns, pv_lname));
  } }
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3796 = pv_i; PVal _r3796 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3796, _r3796) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l3797 = pn_get(pv_s, pn_str("k")); PVal _r3797 = pn_str("Fn"); pn_bool(pn_eq(_l3797, _r3797)); }))) {
      pn_set(pv_s, pn_str("_mangled"), pn_get(pv_local_fns, pn_get(pv_s, pn_str("name"))));
      pn_set(pv_s, pn_str("_fn_map"), pv_mod_fn_map);
      (void)(pn_list_push(pv_fn_nodes, pv_s));
    } else {
      if (pn_truthy(({ PVal _a3798 = ({ PVal _a3799 = pv_is_entry; pn_truthy(_a3799) ? (({ PVal _l3800 = pn_get(pv_s, pn_str("k")); PVal _r3800 = pn_str("Import"); pn_bool(!pn_eq(_l3800, _r3800)); })) : _a3799; }); pn_truthy(_a3798) ? (({ PVal _l3801 = pn_get(pv_s, pn_str("k")); PVal _r3801 = pn_str("Struct"); pn_bool(!pn_eq(_l3801, _r3801)); })) : _a3798; }))) {
        pn_set(pv_s, pn_str("_fn_map"), pv_mod_fn_map);
        (void)(pn_list_push(pv_main_stmts, pv_s));
      } else {
        if (pn_truthy(({ PVal _a3802 = pn_bool(!pn_truthy(pv_is_entry)); pn_truthy(_a3802) ? (({ PVal _l3803 = pn_get(pv_s, pn_str("k")); PVal _r3803 = pn_str("Let"); pn_bool(pn_eq(_l3803, _r3803)); })) : _a3802; }))) {
          pn_set(pv_s, pn_str("_fn_map"), pv_mod_fn_map);
          (void)(pn_list_push(pv_main_stmts, pv_s));
        }
      }
    }
    pv_i = ({ PVal _l3804 = pv_i; PVal _r3804 = pn_int(1LL); pn_add(_l3804, _r3804); });
  }
  return pn_null();
}

static PVal pf_m11_js_emit_expr(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l3805 = pv_k; PVal _r3805 = pn_str("Null"); pn_bool(pn_eq(_l3805, _r3805)); }))) {
    return pn_str("null");
  }
  if (pn_truthy(({ PVal _l3806 = pv_k; PVal _r3806 = pn_str("Bool"); pn_bool(pn_eq(_l3806, _r3806)); }))) {
    if (pn_truthy(pn_get(pv_e, pn_str("v")))) {
      return pn_str("true");
    }
    return pn_str("false");
  }
  if (pn_truthy(({ PVal _l3807 = pv_k; PVal _r3807 = pn_str("Int"); pn_bool(pn_eq(_l3807, _r3807)); }))) {
    return pn_to_str(pn_get(pv_e, pn_str("v")));
  }
  if (pn_truthy(({ PVal _l3808 = pv_k; PVal _r3808 = pn_str("Float"); pn_bool(pn_eq(_l3808, _r3808)); }))) {
    return pf_m11_js_num_lit(pn_get(pv_e, pn_str("v")));
  }
  if (pn_truthy(({ PVal _l3809 = pv_k; PVal _r3809 = pn_str("Str"); pn_bool(pn_eq(_l3809, _r3809)); }))) {
    return ({ PVal _l3810 = ({ PVal _l3811 = pn_str("\""); PVal _r3811 = pf_m11_js_str_escape(pn_get(pv_e, pn_str("v"))); pn_add(_l3811, _r3811); }); PVal _r3810 = pn_str("\""); pn_add(_l3810, _r3810); });
  }
  if (pn_truthy(({ PVal _l3812 = pv_k; PVal _r3812 = pn_str("Ident"); pn_bool(pn_eq(_l3812, _r3812)); }))) {
    return pf_m11_js_var(pn_get(pv_e, pn_str("name")));
  }
  if (pn_truthy(({ PVal _l3813 = pv_k; PVal _r3813 = pn_str("Array"); pn_bool(pn_eq(_l3813, _r3813)); }))) {
    PVal pv_items = pn_get(pv_e, pn_str("items"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3814 = pv_i; PVal _r3814 = pn_len(pv_items); pn_bool(pn_cmp(_l3814, _r3814) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_m11_js_emit_expr(pv_state, pn_get(pv_items, pv_i))));
      pv_i = ({ PVal _l3815 = pv_i; PVal _r3815 = pn_int(1LL); pn_add(_l3815, _r3815); });
    }
    return ({ PVal _l3816 = ({ PVal _l3817 = pn_str("["); PVal _r3817 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3817, _r3817); }); PVal _r3816 = pn_str("]"); pn_add(_l3816, _r3816); });
  }
  if (pn_truthy(({ PVal _l3818 = pv_k; PVal _r3818 = pn_str("Dict"); pn_bool(pn_eq(_l3818, _r3818)); }))) {
    PVal pv_entries = pn_get(pv_e, pn_str("entries"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3819 = pv_i; PVal _r3819 = pn_len(pv_entries); pn_bool(pn_cmp(_l3819, _r3819) < 0); }))) {
      PVal pv_pair = pn_get(pv_entries, pv_i);
      (void)(pn_list_push(pv_parts, ({ PVal _l3820 = ({ PVal _l3821 = ({ PVal _l3822 = ({ PVal _l3823 = pn_str("["); PVal _r3823 = pf_m11_js_emit_expr(pv_state, pn_get(pv_pair, pn_int(0LL))); pn_add(_l3823, _r3823); }); PVal _r3822 = pn_str(", "); pn_add(_l3822, _r3822); }); PVal _r3821 = pf_m11_js_emit_expr(pv_state, pn_get(pv_pair, pn_int(1LL))); pn_add(_l3821, _r3821); }); PVal _r3820 = pn_str("]"); pn_add(_l3820, _r3820); })));
      pv_i = ({ PVal _l3824 = pv_i; PVal _r3824 = pn_int(1LL); pn_add(_l3824, _r3824); });
    }
    return ({ PVal _l3825 = ({ PVal _l3826 = pn_str("__pano.makeDict(["); PVal _r3826 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3826, _r3826); }); PVal _r3825 = pn_str("])"); pn_add(_l3825, _r3825); });
  }
  if (pn_truthy(({ PVal _l3827 = pv_k; PVal _r3827 = pn_str("Un"); pn_bool(pn_eq(_l3827, _r3827)); }))) {
    PVal pv_inner = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l3828 = pn_get(pv_e, pn_str("op")); PVal _r3828 = pn_str("not"); pn_bool(pn_eq(_l3828, _r3828)); }))) {
      return ({ PVal _l3829 = ({ PVal _l3830 = pn_str("(!__pano.truthy("); PVal _r3830 = pv_inner; pn_add(_l3830, _r3830); }); PVal _r3829 = pn_str("))"); pn_add(_l3829, _r3829); });
    }
    return ({ PVal _l3831 = ({ PVal _l3832 = pn_str("(-__pano.num("); PVal _r3832 = pv_inner; pn_add(_l3832, _r3832); }); PVal _r3831 = pn_str("))"); pn_add(_l3831, _r3831); });
  }
  if (pn_truthy(({ PVal _l3833 = pv_k; PVal _r3833 = pn_str("Bin"); pn_bool(pn_eq(_l3833, _r3833)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    PVal pv_l = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_r = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _l3834 = pv_op; PVal _r3834 = pn_str("and"); pn_bool(pn_eq(_l3834, _r3834)); }))) {
      return ({ PVal _l3835 = ({ PVal _l3836 = ({ PVal _l3837 = ({ PVal _l3838 = pn_str("(function(_v){ return __pano.truthy(_v) ? ("); PVal _r3838 = pv_r; pn_add(_l3838, _r3838); }); PVal _r3837 = pn_str(") : _v; })("); pn_add(_l3837, _r3837); }); PVal _r3836 = pv_l; pn_add(_l3836, _r3836); }); PVal _r3835 = pn_str(")"); pn_add(_l3835, _r3835); });
    }
    if (pn_truthy(({ PVal _l3839 = pv_op; PVal _r3839 = pn_str("or"); pn_bool(pn_eq(_l3839, _r3839)); }))) {
      return ({ PVal _l3840 = ({ PVal _l3841 = ({ PVal _l3842 = ({ PVal _l3843 = pn_str("(function(_v){ return __pano.truthy(_v) ? _v : ("); PVal _r3843 = pv_r; pn_add(_l3843, _r3843); }); PVal _r3842 = pn_str("); })("); pn_add(_l3842, _r3842); }); PVal _r3841 = pv_l; pn_add(_l3841, _r3841); }); PVal _r3840 = pn_str(")"); pn_add(_l3840, _r3840); });
    }
    if (pn_truthy(({ PVal _l3844 = pv_op; PVal _r3844 = pn_str("+"); pn_bool(pn_eq(_l3844, _r3844)); }))) {
      return ({ PVal _l3845 = ({ PVal _l3846 = ({ PVal _l3847 = ({ PVal _l3848 = pn_str("__pano.add("); PVal _r3848 = pv_l; pn_add(_l3848, _r3848); }); PVal _r3847 = pn_str(", "); pn_add(_l3847, _r3847); }); PVal _r3846 = pv_r; pn_add(_l3846, _r3846); }); PVal _r3845 = pn_str(")"); pn_add(_l3845, _r3845); });
    }
    if (pn_truthy(({ PVal _l3849 = pv_op; PVal _r3849 = pn_str("-"); pn_bool(pn_eq(_l3849, _r3849)); }))) {
      return ({ PVal _l3850 = ({ PVal _l3851 = ({ PVal _l3852 = ({ PVal _l3853 = pn_str("__pano.sub("); PVal _r3853 = pv_l; pn_add(_l3853, _r3853); }); PVal _r3852 = pn_str(", "); pn_add(_l3852, _r3852); }); PVal _r3851 = pv_r; pn_add(_l3851, _r3851); }); PVal _r3850 = pn_str(")"); pn_add(_l3850, _r3850); });
    }
    if (pn_truthy(({ PVal _l3854 = pv_op; PVal _r3854 = pn_str("*"); pn_bool(pn_eq(_l3854, _r3854)); }))) {
      return ({ PVal _l3855 = ({ PVal _l3856 = ({ PVal _l3857 = ({ PVal _l3858 = pn_str("__pano.mul("); PVal _r3858 = pv_l; pn_add(_l3858, _r3858); }); PVal _r3857 = pn_str(", "); pn_add(_l3857, _r3857); }); PVal _r3856 = pv_r; pn_add(_l3856, _r3856); }); PVal _r3855 = pn_str(")"); pn_add(_l3855, _r3855); });
    }
    if (pn_truthy(({ PVal _l3859 = pv_op; PVal _r3859 = pn_str("/"); pn_bool(pn_eq(_l3859, _r3859)); }))) {
      if (pn_truthy(({ PVal _a3860 = pn_dict_has(pv_e, pn_str("div_float")); pn_truthy(_a3860) ? (pn_get(pv_e, pn_str("div_float"))) : _a3860; }))) {
        return ({ PVal _l3861 = ({ PVal _l3862 = ({ PVal _l3863 = ({ PVal _l3864 = pn_str("__pano.fdiv("); PVal _r3864 = pv_l; pn_add(_l3864, _r3864); }); PVal _r3863 = pn_str(", "); pn_add(_l3863, _r3863); }); PVal _r3862 = pv_r; pn_add(_l3862, _r3862); }); PVal _r3861 = pn_str(")"); pn_add(_l3861, _r3861); });
      }
      return ({ PVal _l3865 = ({ PVal _l3866 = ({ PVal _l3867 = ({ PVal _l3868 = pn_str("__pano.div("); PVal _r3868 = pv_l; pn_add(_l3868, _r3868); }); PVal _r3867 = pn_str(", "); pn_add(_l3867, _r3867); }); PVal _r3866 = pv_r; pn_add(_l3866, _r3866); }); PVal _r3865 = pn_str(")"); pn_add(_l3865, _r3865); });
    }
    if (pn_truthy(({ PVal _l3869 = pv_op; PVal _r3869 = pn_str("div"); pn_bool(pn_eq(_l3869, _r3869)); }))) {
      return ({ PVal _l3870 = ({ PVal _l3871 = ({ PVal _l3872 = ({ PVal _l3873 = pn_str("__pano.idiv("); PVal _r3873 = pv_l; pn_add(_l3873, _r3873); }); PVal _r3872 = pn_str(", "); pn_add(_l3872, _r3872); }); PVal _r3871 = pv_r; pn_add(_l3871, _r3871); }); PVal _r3870 = pn_str(")"); pn_add(_l3870, _r3870); });
    }
    if (pn_truthy(({ PVal _l3874 = pv_op; PVal _r3874 = pn_str("%"); pn_bool(pn_eq(_l3874, _r3874)); }))) {
      return ({ PVal _l3875 = ({ PVal _l3876 = ({ PVal _l3877 = ({ PVal _l3878 = pn_str("__pano.mod("); PVal _r3878 = pv_l; pn_add(_l3878, _r3878); }); PVal _r3877 = pn_str(", "); pn_add(_l3877, _r3877); }); PVal _r3876 = pv_r; pn_add(_l3876, _r3876); }); PVal _r3875 = pn_str(")"); pn_add(_l3875, _r3875); });
    }
    if (pn_truthy(({ PVal _l3879 = pv_op; PVal _r3879 = pn_str("=="); pn_bool(pn_eq(_l3879, _r3879)); }))) {
      return ({ PVal _l3880 = ({ PVal _l3881 = ({ PVal _l3882 = ({ PVal _l3883 = pn_str("__pano.deepEq("); PVal _r3883 = pv_l; pn_add(_l3883, _r3883); }); PVal _r3882 = pn_str(", "); pn_add(_l3882, _r3882); }); PVal _r3881 = pv_r; pn_add(_l3881, _r3881); }); PVal _r3880 = pn_str(")"); pn_add(_l3880, _r3880); });
    }
    if (pn_truthy(({ PVal _l3884 = pv_op; PVal _r3884 = pn_str("!="); pn_bool(pn_eq(_l3884, _r3884)); }))) {
      return ({ PVal _l3885 = ({ PVal _l3886 = ({ PVal _l3887 = ({ PVal _l3888 = pn_str("(!__pano.deepEq("); PVal _r3888 = pv_l; pn_add(_l3888, _r3888); }); PVal _r3887 = pn_str(", "); pn_add(_l3887, _r3887); }); PVal _r3886 = pv_r; pn_add(_l3886, _r3886); }); PVal _r3885 = pn_str("))"); pn_add(_l3885, _r3885); });
    }
    if (pn_truthy(({ PVal _l3889 = pv_op; PVal _r3889 = pn_str("<"); pn_bool(pn_eq(_l3889, _r3889)); }))) {
      return ({ PVal _l3890 = ({ PVal _l3891 = ({ PVal _l3892 = ({ PVal _l3893 = pn_str("(__pano.cmp("); PVal _r3893 = pv_l; pn_add(_l3893, _r3893); }); PVal _r3892 = pn_str(", "); pn_add(_l3892, _r3892); }); PVal _r3891 = pv_r; pn_add(_l3891, _r3891); }); PVal _r3890 = pn_str(") < 0)"); pn_add(_l3890, _r3890); });
    }
    if (pn_truthy(({ PVal _l3894 = pv_op; PVal _r3894 = pn_str("<="); pn_bool(pn_eq(_l3894, _r3894)); }))) {
      return ({ PVal _l3895 = ({ PVal _l3896 = ({ PVal _l3897 = ({ PVal _l3898 = pn_str("(__pano.cmp("); PVal _r3898 = pv_l; pn_add(_l3898, _r3898); }); PVal _r3897 = pn_str(", "); pn_add(_l3897, _r3897); }); PVal _r3896 = pv_r; pn_add(_l3896, _r3896); }); PVal _r3895 = pn_str(") <= 0)"); pn_add(_l3895, _r3895); });
    }
    if (pn_truthy(({ PVal _l3899 = pv_op; PVal _r3899 = pn_str(">"); pn_bool(pn_eq(_l3899, _r3899)); }))) {
      return ({ PVal _l3900 = ({ PVal _l3901 = ({ PVal _l3902 = ({ PVal _l3903 = pn_str("(__pano.cmp("); PVal _r3903 = pv_l; pn_add(_l3903, _r3903); }); PVal _r3902 = pn_str(", "); pn_add(_l3902, _r3902); }); PVal _r3901 = pv_r; pn_add(_l3901, _r3901); }); PVal _r3900 = pn_str(") > 0)"); pn_add(_l3900, _r3900); });
    }
    if (pn_truthy(({ PVal _l3904 = pv_op; PVal _r3904 = pn_str(">="); pn_bool(pn_eq(_l3904, _r3904)); }))) {
      return ({ PVal _l3905 = ({ PVal _l3906 = ({ PVal _l3907 = ({ PVal _l3908 = pn_str("(__pano.cmp("); PVal _r3908 = pv_l; pn_add(_l3908, _r3908); }); PVal _r3907 = pn_str(", "); pn_add(_l3907, _r3907); }); PVal _r3906 = pv_r; pn_add(_l3906, _r3906); }); PVal _r3905 = pn_str(") >= 0)"); pn_add(_l3905, _r3905); });
    }
    if (pn_truthy(({ PVal _l3909 = pv_op; PVal _r3909 = pn_str("in"); pn_bool(pn_eq(_l3909, _r3909)); }))) {
      return ({ PVal _l3910 = ({ PVal _l3911 = ({ PVal _l3912 = ({ PVal _l3913 = pn_str("__pano.method("); PVal _r3913 = pv_r; pn_add(_l3913, _r3913); }); PVal _r3912 = pn_str(", \"has\", ["); pn_add(_l3912, _r3912); }); PVal _r3911 = pv_l; pn_add(_l3911, _r3911); }); PVal _r3910 = pn_str("])"); pn_add(_l3910, _r3910); });
    }
    if (pn_truthy(({ PVal _l3914 = pv_op; PVal _r3914 = pn_str("not_in"); pn_bool(pn_eq(_l3914, _r3914)); }))) {
      return ({ PVal _l3915 = ({ PVal _l3916 = ({ PVal _l3917 = ({ PVal _l3918 = pn_str("(!__pano.method("); PVal _r3918 = pv_r; pn_add(_l3918, _r3918); }); PVal _r3917 = pn_str(", \"has\", ["); pn_add(_l3917, _r3917); }); PVal _r3916 = pv_l; pn_add(_l3916, _r3916); }); PVal _r3915 = pn_str("]))"); pn_add(_l3915, _r3915); });
    }
    return pn_str("null");
  }
  if (pn_truthy(({ PVal _l3919 = pv_k; PVal _r3919 = pn_str("Index"); pn_bool(pn_eq(_l3919, _r3919)); }))) {
    return ({ PVal _l3920 = ({ PVal _l3921 = ({ PVal _l3922 = ({ PVal _l3923 = pn_str("__pano.get("); PVal _r3923 = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l3923, _r3923); }); PVal _r3922 = pn_str(", "); pn_add(_l3922, _r3922); }); PVal _r3921 = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("idx"))); pn_add(_l3921, _r3921); }); PVal _r3920 = pn_str(")"); pn_add(_l3920, _r3920); });
  }
  if (pn_truthy(({ PVal _l3924 = pv_k; PVal _r3924 = pn_str("Slice"); pn_bool(pn_eq(_l3924, _r3924)); }))) {
    PVal pv_sc = pn_str("null");
    if (pn_truthy(({ PVal _l3925 = pn_get(pv_e, pn_str("start")); PVal _r3925 = pn_null(); pn_bool(!pn_eq(_l3925, _r3925)); }))) {
      pv_sc = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("start")));
    }
    PVal pv_ec = pn_str("null");
    if (pn_truthy(({ PVal _l3926 = pn_get(pv_e, pn_str("end")); PVal _r3926 = pn_null(); pn_bool(!pn_eq(_l3926, _r3926)); }))) {
      pv_ec = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("end")));
    }
    PVal pv_stc = pn_str("null");
    if (pn_truthy(({ PVal _a3927 = pn_dict_has(pv_e, pn_str("step")); pn_truthy(_a3927) ? (({ PVal _l3928 = pn_get(pv_e, pn_str("step")); PVal _r3928 = pn_null(); pn_bool(!pn_eq(_l3928, _r3928)); })) : _a3927; }))) {
      pv_stc = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("step")));
    }
    return ({ PVal _l3929 = ({ PVal _l3930 = ({ PVal _l3931 = ({ PVal _l3932 = ({ PVal _l3933 = ({ PVal _l3934 = ({ PVal _l3935 = ({ PVal _l3936 = pn_str("__pano.slice("); PVal _r3936 = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l3936, _r3936); }); PVal _r3935 = pn_str(", "); pn_add(_l3935, _r3935); }); PVal _r3934 = pv_sc; pn_add(_l3934, _r3934); }); PVal _r3933 = pn_str(", "); pn_add(_l3933, _r3933); }); PVal _r3932 = pv_ec; pn_add(_l3932, _r3932); }); PVal _r3931 = pn_str(", "); pn_add(_l3931, _r3931); }); PVal _r3930 = pv_stc; pn_add(_l3930, _r3930); }); PVal _r3929 = pn_str(")"); pn_add(_l3929, _r3929); });
  }
  if (pn_truthy(({ PVal _l3937 = pv_k; PVal _r3937 = pn_str("Field"); pn_bool(pn_eq(_l3937, _r3937)); }))) {
    return ({ PVal _l3938 = ({ PVal _l3939 = ({ PVal _l3940 = ({ PVal _l3941 = pn_str("__pano.field("); PVal _r3941 = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l3941, _r3941); }); PVal _r3940 = pn_str(", \""); pn_add(_l3940, _r3940); }); PVal _r3939 = pf_m11_js_str_escape(pn_get(pv_e, pn_str("name"))); pn_add(_l3939, _r3939); }); PVal _r3938 = pn_str("\")"); pn_add(_l3938, _r3938); });
  }
  if (pn_truthy(({ PVal _l3942 = pv_k; PVal _r3942 = pn_str("Method"); pn_bool(pn_eq(_l3942, _r3942)); }))) {
    PVal pv_obj = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("obj")));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3943 = pv_i; PVal _r3943 = pn_len(pv_args); pn_bool(pn_cmp(_l3943, _r3943) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_m11_js_emit_expr(pv_state, pn_get(pv_args, pv_i))));
      pv_i = ({ PVal _l3944 = pv_i; PVal _r3944 = pn_int(1LL); pn_add(_l3944, _r3944); });
    }
    return ({ PVal _l3945 = ({ PVal _l3946 = ({ PVal _l3947 = ({ PVal _l3948 = ({ PVal _l3949 = ({ PVal _l3950 = pn_str("__pano.method("); PVal _r3950 = pv_obj; pn_add(_l3950, _r3950); }); PVal _r3949 = pn_str(", \""); pn_add(_l3949, _r3949); }); PVal _r3948 = pf_m11_js_str_escape(pn_get(pv_e, pn_str("name"))); pn_add(_l3948, _r3948); }); PVal _r3947 = pn_str("\", ["); pn_add(_l3947, _r3947); }); PVal _r3946 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3946, _r3946); }); PVal _r3945 = pn_str("])"); pn_add(_l3945, _r3945); });
  }
  if (pn_truthy(({ PVal _l3951 = pv_k; PVal _r3951 = pn_str("Call"); pn_bool(pn_eq(_l3951, _r3951)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3952 = pv_i; PVal _r3952 = pn_len(pv_args); pn_bool(pn_cmp(_l3952, _r3952) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_m11_js_emit_expr(pv_state, pn_get(pv_args, pv_i))));
      pv_i = ({ PVal _l3953 = pv_i; PVal _r3953 = pn_int(1LL); pn_add(_l3953, _r3953); });
    }
    if (pn_truthy(({ PVal _l3954 = pn_get(pv_callee, pn_str("k")); PVal _r3954 = pn_str("Ident"); pn_bool(pn_eq(_l3954, _r3954)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(({ PVal _a3955 = pn_dict_has(pv_state, pn_str("aliases")); pn_truthy(_a3955) ? (pn_dict_has(pn_get(pv_state, pn_str("aliases")), pv_name)) : _a3955; }))) {
        pv_name = pn_get(pn_get(pv_state, pn_str("aliases")), pv_name);
      }
      if (pn_truthy(({ PVal _a3956 = pn_dict_has(pv_state, pn_str("fn_map")); pn_truthy(_a3956) ? (pn_dict_has(pn_get(pv_state, pn_str("fn_map")), pv_name)) : _a3956; }))) {
        return ({ PVal _l3957 = ({ PVal _l3958 = ({ PVal _l3959 = pf_m11_js_fn(pn_get(pn_get(pv_state, pn_str("fn_map")), pv_name)); PVal _r3959 = pn_str("("); pn_add(_l3959, _r3959); }); PVal _r3958 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3958, _r3958); }); PVal _r3957 = pn_str(")"); pn_add(_l3957, _r3957); });
      }
      if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("fn_names")), pv_name))) {
        return ({ PVal _l3960 = ({ PVal _l3961 = ({ PVal _l3962 = pf_m11_js_fn(pv_name); PVal _r3962 = pn_str("("); pn_add(_l3962, _r3962); }); PVal _r3961 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3961, _r3961); }); PVal _r3960 = pn_str(")"); pn_add(_l3960, _r3960); });
      }
      return ({ PVal _l3963 = ({ PVal _l3964 = ({ PVal _l3965 = ({ PVal _l3966 = pn_str("__pano.call(\""); PVal _r3966 = pf_m11_js_str_escape(pv_name); pn_add(_l3966, _r3966); }); PVal _r3965 = pn_str("\", ["); pn_add(_l3965, _r3965); }); PVal _r3964 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3964, _r3964); }); PVal _r3963 = pn_str("])"); pn_add(_l3963, _r3963); });
    }
  }
  return pn_str("null");
  return pn_null();
}

static PVal pf_m11_js_emit_stmt(PVal pv_state, PVal pv_s, PVal pv_indent, PVal pv_top_level) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l3967 = pv_k; PVal _r3967 = pn_str("Let"); pn_bool(pn_eq(_l3967, _r3967)); }))) {
    PVal pv_vexpr = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(pv_top_level)) {
      return ({ PVal _l3968 = ({ PVal _l3969 = ({ PVal _l3970 = ({ PVal _l3971 = ({ PVal _l3972 = pv_indent; PVal _r3972 = pn_str("var "); pn_add(_l3972, _r3972); }); PVal _r3971 = pf_m11_js_var(pn_get(pv_s, pn_str("name"))); pn_add(_l3971, _r3971); }); PVal _r3970 = pn_str(" = "); pn_add(_l3970, _r3970); }); PVal _r3969 = pv_vexpr; pn_add(_l3969, _r3969); }); PVal _r3968 = pn_str(";\n"); pn_add(_l3968, _r3968); });
    }
    return ({ PVal _l3973 = ({ PVal _l3974 = ({ PVal _l3975 = ({ PVal _l3976 = ({ PVal _l3977 = pv_indent; PVal _r3977 = pn_str("let "); pn_add(_l3977, _r3977); }); PVal _r3976 = pf_m11_js_var(pn_get(pv_s, pn_str("name"))); pn_add(_l3976, _r3976); }); PVal _r3975 = pn_str(" = "); pn_add(_l3975, _r3975); }); PVal _r3974 = pv_vexpr; pn_add(_l3974, _r3974); }); PVal _r3973 = pn_str(";\n"); pn_add(_l3973, _r3973); });
  }
  if (pn_truthy(({ PVal _l3978 = pv_k; PVal _r3978 = pn_str("Assign"); pn_bool(pn_eq(_l3978, _r3978)); }))) {
    PVal pv_op = pn_get(pv_s, pn_str("op"));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    PVal pv_rhs = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val")));
    PVal pv_use_fdiv = ({ PVal _a3979 = pn_dict_has(pv_s, pn_str("div_float")); pn_truthy(_a3979) ? (pn_get(pv_s, pn_str("div_float"))) : _a3979; });
    PVal pv_div_fn = pn_str("__pano.div");
    if (pn_truthy(pv_use_fdiv)) {
      pv_div_fn = pn_str("__pano.fdiv");
    }
    if (pn_truthy(({ PVal _l3980 = pn_get(pv_tgt, pn_str("k")); PVal _r3980 = pn_str("Ident"); pn_bool(pn_eq(_l3980, _r3980)); }))) {
      PVal pv_vn = pf_m11_js_var(pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l3981 = pv_op; PVal _r3981 = pn_str("="); pn_bool(pn_eq(_l3981, _r3981)); }))) {
        return ({ PVal _l3982 = ({ PVal _l3983 = ({ PVal _l3984 = ({ PVal _l3985 = pv_indent; PVal _r3985 = pv_vn; pn_add(_l3985, _r3985); }); PVal _r3984 = pn_str(" = "); pn_add(_l3984, _r3984); }); PVal _r3983 = pv_rhs; pn_add(_l3983, _r3983); }); PVal _r3982 = pn_str(";\n"); pn_add(_l3982, _r3982); });
      }
      if (pn_truthy(({ PVal _l3986 = pv_op; PVal _r3986 = pn_str("+="); pn_bool(pn_eq(_l3986, _r3986)); }))) {
        return ({ PVal _l3987 = ({ PVal _l3988 = ({ PVal _l3989 = ({ PVal _l3990 = ({ PVal _l3991 = ({ PVal _l3992 = pv_indent; PVal _r3992 = pv_vn; pn_add(_l3992, _r3992); }); PVal _r3991 = pn_str(" = __pano.add("); pn_add(_l3991, _r3991); }); PVal _r3990 = pv_vn; pn_add(_l3990, _r3990); }); PVal _r3989 = pn_str(", "); pn_add(_l3989, _r3989); }); PVal _r3988 = pv_rhs; pn_add(_l3988, _r3988); }); PVal _r3987 = pn_str(");\n"); pn_add(_l3987, _r3987); });
      }
      if (pn_truthy(({ PVal _l3993 = pv_op; PVal _r3993 = pn_str("-="); pn_bool(pn_eq(_l3993, _r3993)); }))) {
        return ({ PVal _l3994 = ({ PVal _l3995 = ({ PVal _l3996 = ({ PVal _l3997 = ({ PVal _l3998 = ({ PVal _l3999 = pv_indent; PVal _r3999 = pv_vn; pn_add(_l3999, _r3999); }); PVal _r3998 = pn_str(" = __pano.sub("); pn_add(_l3998, _r3998); }); PVal _r3997 = pv_vn; pn_add(_l3997, _r3997); }); PVal _r3996 = pn_str(", "); pn_add(_l3996, _r3996); }); PVal _r3995 = pv_rhs; pn_add(_l3995, _r3995); }); PVal _r3994 = pn_str(");\n"); pn_add(_l3994, _r3994); });
      }
      if (pn_truthy(({ PVal _l4000 = pv_op; PVal _r4000 = pn_str("*="); pn_bool(pn_eq(_l4000, _r4000)); }))) {
        return ({ PVal _l4001 = ({ PVal _l4002 = ({ PVal _l4003 = ({ PVal _l4004 = ({ PVal _l4005 = ({ PVal _l4006 = pv_indent; PVal _r4006 = pv_vn; pn_add(_l4006, _r4006); }); PVal _r4005 = pn_str(" = __pano.mul("); pn_add(_l4005, _r4005); }); PVal _r4004 = pv_vn; pn_add(_l4004, _r4004); }); PVal _r4003 = pn_str(", "); pn_add(_l4003, _r4003); }); PVal _r4002 = pv_rhs; pn_add(_l4002, _r4002); }); PVal _r4001 = pn_str(");\n"); pn_add(_l4001, _r4001); });
      }
      if (pn_truthy(({ PVal _l4007 = pv_op; PVal _r4007 = pn_str("/="); pn_bool(pn_eq(_l4007, _r4007)); }))) {
        return ({ PVal _l4008 = ({ PVal _l4009 = ({ PVal _l4010 = ({ PVal _l4011 = ({ PVal _l4012 = ({ PVal _l4013 = ({ PVal _l4014 = ({ PVal _l4015 = pv_indent; PVal _r4015 = pv_vn; pn_add(_l4015, _r4015); }); PVal _r4014 = pn_str(" = "); pn_add(_l4014, _r4014); }); PVal _r4013 = pv_div_fn; pn_add(_l4013, _r4013); }); PVal _r4012 = pn_str("("); pn_add(_l4012, _r4012); }); PVal _r4011 = pv_vn; pn_add(_l4011, _r4011); }); PVal _r4010 = pn_str(", "); pn_add(_l4010, _r4010); }); PVal _r4009 = pv_rhs; pn_add(_l4009, _r4009); }); PVal _r4008 = pn_str(");\n"); pn_add(_l4008, _r4008); });
      }
      if (pn_truthy(({ PVal _l4016 = pv_op; PVal _r4016 = pn_str("%="); pn_bool(pn_eq(_l4016, _r4016)); }))) {
        return ({ PVal _l4017 = ({ PVal _l4018 = ({ PVal _l4019 = ({ PVal _l4020 = ({ PVal _l4021 = ({ PVal _l4022 = pv_indent; PVal _r4022 = pv_vn; pn_add(_l4022, _r4022); }); PVal _r4021 = pn_str(" = __pano.mod("); pn_add(_l4021, _r4021); }); PVal _r4020 = pv_vn; pn_add(_l4020, _r4020); }); PVal _r4019 = pn_str(", "); pn_add(_l4019, _r4019); }); PVal _r4018 = pv_rhs; pn_add(_l4018, _r4018); }); PVal _r4017 = pn_str(");\n"); pn_add(_l4017, _r4017); });
      }
    }
    if (pn_truthy(({ PVal _l4023 = pn_get(pv_tgt, pn_str("k")); PVal _r4023 = pn_str("Index"); pn_bool(pn_eq(_l4023, _r4023)); }))) {
      PVal pv_obj = pf_m11_js_emit_expr(pv_state, pn_get(pv_tgt, pn_str("obj")));
      PVal pv_idx = pf_m11_js_emit_expr(pv_state, pn_get(pv_tgt, pn_str("idx")));
      if (pn_truthy(({ PVal _l4024 = pv_op; PVal _r4024 = pn_str("="); pn_bool(pn_eq(_l4024, _r4024)); }))) {
        return ({ PVal _l4025 = ({ PVal _l4026 = ({ PVal _l4027 = ({ PVal _l4028 = ({ PVal _l4029 = ({ PVal _l4030 = ({ PVal _l4031 = pv_indent; PVal _r4031 = pn_str("__pano.set("); pn_add(_l4031, _r4031); }); PVal _r4030 = pv_obj; pn_add(_l4030, _r4030); }); PVal _r4029 = pn_str(", "); pn_add(_l4029, _r4029); }); PVal _r4028 = pv_idx; pn_add(_l4028, _r4028); }); PVal _r4027 = pn_str(", "); pn_add(_l4027, _r4027); }); PVal _r4026 = pv_rhs; pn_add(_l4026, _r4026); }); PVal _r4025 = pn_str(");\n"); pn_add(_l4025, _r4025); });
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
      return ({ PVal _l4061 = ({ PVal _l4062 = ({ PVal _l4063 = ({ PVal _l4064 = ({ PVal _l4065 = ({ PVal _l4066 = ({ PVal _l4067 = pv_indent; PVal _r4067 = pn_str("__pano.set("); pn_add(_l4067, _r4067); }); PVal _r4066 = pv_obj; pn_add(_l4066, _r4066); }); PVal _r4065 = pn_str(", "); pn_add(_l4065, _r4065); }); PVal _r4064 = pv_idx; pn_add(_l4064, _r4064); }); PVal _r4063 = pn_str(", "); pn_add(_l4063, _r4063); }); PVal _r4062 = pv_comb; pn_add(_l4062, _r4062); }); PVal _r4061 = pn_str(");\n"); pn_add(_l4061, _r4061); });
    }
    if (pn_truthy(({ PVal _l4068 = pn_get(pv_tgt, pn_str("k")); PVal _r4068 = pn_str("Field"); pn_bool(pn_eq(_l4068, _r4068)); }))) {
      PVal pv_obj = pf_m11_js_emit_expr(pv_state, pn_get(pv_tgt, pn_str("obj")));
      PVal pv_key = ({ PVal _l4069 = ({ PVal _l4070 = pn_str("\""); PVal _r4070 = pf_m11_js_str_escape(pn_get(pv_tgt, pn_str("name"))); pn_add(_l4070, _r4070); }); PVal _r4069 = pn_str("\""); pn_add(_l4069, _r4069); });
      if (pn_truthy(({ PVal _l4071 = pv_op; PVal _r4071 = pn_str("="); pn_bool(pn_eq(_l4071, _r4071)); }))) {
        return ({ PVal _l4072 = ({ PVal _l4073 = ({ PVal _l4074 = ({ PVal _l4075 = ({ PVal _l4076 = ({ PVal _l4077 = ({ PVal _l4078 = pv_indent; PVal _r4078 = pn_str("__pano.set("); pn_add(_l4078, _r4078); }); PVal _r4077 = pv_obj; pn_add(_l4077, _r4077); }); PVal _r4076 = pn_str(", "); pn_add(_l4076, _r4076); }); PVal _r4075 = pv_key; pn_add(_l4075, _r4075); }); PVal _r4074 = pn_str(", "); pn_add(_l4074, _r4074); }); PVal _r4073 = pv_rhs; pn_add(_l4073, _r4073); }); PVal _r4072 = pn_str(");\n"); pn_add(_l4072, _r4072); });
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
      return ({ PVal _l4108 = ({ PVal _l4109 = ({ PVal _l4110 = ({ PVal _l4111 = ({ PVal _l4112 = ({ PVal _l4113 = ({ PVal _l4114 = pv_indent; PVal _r4114 = pn_str("__pano.set("); pn_add(_l4114, _r4114); }); PVal _r4113 = pv_obj; pn_add(_l4113, _r4113); }); PVal _r4112 = pn_str(", "); pn_add(_l4112, _r4112); }); PVal _r4111 = pv_key; pn_add(_l4111, _r4111); }); PVal _r4110 = pn_str(", "); pn_add(_l4110, _r4110); }); PVal _r4109 = pv_comb; pn_add(_l4109, _r4109); }); PVal _r4108 = pn_str(");\n"); pn_add(_l4108, _r4108); });
    }
    return pn_str("");
  }
  if (pn_truthy(({ PVal _l4115 = pv_k; PVal _r4115 = pn_str("Return"); pn_bool(pn_eq(_l4115, _r4115)); }))) {
    if (pn_truthy(({ PVal _l4116 = pn_get(pv_s, pn_str("val")); PVal _r4116 = pn_null(); pn_bool(pn_eq(_l4116, _r4116)); }))) {
      return ({ PVal _l4117 = pv_indent; PVal _r4117 = pn_str("return null;\n"); pn_add(_l4117, _r4117); });
    }
    return ({ PVal _l4118 = ({ PVal _l4119 = ({ PVal _l4120 = pv_indent; PVal _r4120 = pn_str("return "); pn_add(_l4120, _r4120); }); PVal _r4119 = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l4119, _r4119); }); PVal _r4118 = pn_str(";\n"); pn_add(_l4118, _r4118); });
  }
  if (pn_truthy(({ PVal _l4121 = pv_k; PVal _r4121 = pn_str("Break"); pn_bool(pn_eq(_l4121, _r4121)); }))) {
    return ({ PVal _l4122 = pv_indent; PVal _r4122 = pn_str("break;\n"); pn_add(_l4122, _r4122); });
  }
  if (pn_truthy(({ PVal _l4123 = pv_k; PVal _r4123 = pn_str("Continue"); pn_bool(pn_eq(_l4123, _r4123)); }))) {
    return ({ PVal _l4124 = pv_indent; PVal _r4124 = pn_str("continue;\n"); pn_add(_l4124, _r4124); });
  }
  if (pn_truthy(({ PVal _l4125 = pv_k; PVal _r4125 = pn_str("Throw"); pn_bool(pn_eq(_l4125, _r4125)); }))) {
    return ({ PVal _l4126 = ({ PVal _l4127 = ({ PVal _l4128 = pv_indent; PVal _r4128 = pn_str("throw "); pn_add(_l4128, _r4128); }); PVal _r4127 = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l4127, _r4127); }); PVal _r4126 = pn_str(";\n"); pn_add(_l4126, _r4126); });
  }
  if (pn_truthy(({ PVal _l4129 = pv_k; PVal _r4129 = pn_str("Try"); pn_bool(pn_eq(_l4129, _r4129)); }))) {
    PVal pv_hc = ({ PVal _a4130 = pn_dict_has(pv_s, pn_str("has_catch")); pn_truthy(_a4130) ? (pn_get(pv_s, pn_str("has_catch"))) : _a4130; });
    PVal pv_hf = ({ PVal _a4131 = pn_dict_has(pv_s, pn_str("finally")); pn_truthy(_a4131) ? (({ PVal _l4132 = pn_len(pn_get(pv_s, pn_str("finally"))); PVal _r4132 = pn_int(0LL); pn_bool(pn_cmp(_l4132, _r4132) > 0); })) : _a4131; });
    PVal pv_out = ({ PVal _l4133 = pv_indent; PVal _r4133 = pn_str("try {\n"); pn_add(_l4133, _r4133); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l4134 = pv_i; PVal _r4134 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l4134, _r4134) < 0); }))) {
      pv_out = ({ PVal _l4135 = pv_out; PVal _r4135 = pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l4136 = pv_indent; PVal _r4136 = pn_str("  "); pn_add(_l4136, _r4136); }), pn_bool(0)); pn_add(_l4135, _r4135); });
      pv_i = ({ PVal _l4137 = pv_i; PVal _r4137 = pn_int(1LL); pn_add(_l4137, _r4137); });
    }
    if (pn_truthy(({ PVal _o4138 = pv_hc; pn_truthy(_o4138) ? _o4138 : (({ PVal _l4139 = pn_len(pn_get(pv_s, pn_str("catch"))); PVal _r4139 = pn_int(0LL); pn_bool(pn_cmp(_l4139, _r4139) > 0); })); }))) {
      pv_out = ({ PVal _l4140 = ({ PVal _l4141 = pv_out; PVal _r4141 = pv_indent; pn_add(_l4141, _r4141); }); PVal _r4140 = pn_str("} catch (_e) {\n"); pn_add(_l4140, _r4140); });
      pv_out = ({ PVal _l4142 = ({ PVal _l4143 = ({ PVal _l4144 = ({ PVal _l4145 = pv_out; PVal _r4145 = pv_indent; pn_add(_l4145, _r4145); }); PVal _r4144 = pn_str("  let "); pn_add(_l4144, _r4144); }); PVal _r4143 = pf_m11_js_var(pn_get(pv_s, pn_str("err"))); pn_add(_l4143, _r4143); }); PVal _r4142 = pn_str(" = (_e && typeof _e === \"object\" && \"__panoVal\" in _e) ? _e.__panoVal : _e;\n"); pn_add(_l4142, _r4142); });
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l4146 = pv_j; PVal _r4146 = pn_len(pn_get(pv_s, pn_str("catch"))); pn_bool(pn_cmp(_l4146, _r4146) < 0); }))) {
        pv_out = ({ PVal _l4147 = pv_out; PVal _r4147 = pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("catch")), pv_j), ({ PVal _l4148 = pv_indent; PVal _r4148 = pn_str("  "); pn_add(_l4148, _r4148); }), pn_bool(0)); pn_add(_l4147, _r4147); });
        pv_j = ({ PVal _l4149 = pv_j; PVal _r4149 = pn_int(1LL); pn_add(_l4149, _r4149); });
      }
    }
    if (pn_truthy(pv_hf)) {
      pv_out = ({ PVal _l4150 = ({ PVal _l4151 = pv_out; PVal _r4151 = pv_indent; pn_add(_l4151, _r4151); }); PVal _r4150 = pn_str("} finally {\n"); pn_add(_l4150, _r4150); });
      PVal pv_fi = pn_int(0LL);
      while (pn_truthy(({ PVal _l4152 = pv_fi; PVal _r4152 = pn_len(pn_get(pv_s, pn_str("finally"))); pn_bool(pn_cmp(_l4152, _r4152) < 0); }))) {
        pv_out = ({ PVal _l4153 = pv_out; PVal _r4153 = pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("finally")), pv_fi), ({ PVal _l4154 = pv_indent; PVal _r4154 = pn_str("  "); pn_add(_l4154, _r4154); }), pn_bool(0)); pn_add(_l4153, _r4153); });
        pv_fi = ({ PVal _l4155 = pv_fi; PVal _r4155 = pn_int(1LL); pn_add(_l4155, _r4155); });
      }
    }
    return ({ PVal _l4156 = ({ PVal _l4157 = pv_out; PVal _r4157 = pv_indent; pn_add(_l4157, _r4157); }); PVal _r4156 = pn_str("}\n"); pn_add(_l4156, _r4156); });
  }
  if (pn_truthy(({ PVal _l4158 = pv_k; PVal _r4158 = pn_str("Assert"); pn_bool(pn_eq(_l4158, _r4158)); }))) {
    return ({ PVal _l4159 = ({ PVal _l4160 = ({ PVal _l4161 = pv_indent; PVal _r4161 = pn_str("if (!__pano.truthy("); pn_add(_l4161, _r4161); }); PVal _r4160 = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l4160, _r4160); }); PVal _r4159 = pn_str(")) throw new Error(\"assertion failed\");\n"); pn_add(_l4159, _r4159); });
  }
  if (pn_truthy(({ PVal _l4162 = pv_k; PVal _r4162 = pn_str("If"); pn_bool(pn_eq(_l4162, _r4162)); }))) {
    PVal pv_out = ({ PVal _l4163 = ({ PVal _l4164 = ({ PVal _l4165 = pv_indent; PVal _r4165 = pn_str("if (__pano.truthy("); pn_add(_l4165, _r4165); }); PVal _r4164 = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l4164, _r4164); }); PVal _r4163 = pn_str(")) {\n"); pn_add(_l4163, _r4163); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l4166 = pv_i; PVal _r4166 = pn_len(pn_get(pv_s, pn_str("then"))); pn_bool(pn_cmp(_l4166, _r4166) < 0); }))) {
      pv_out = ({ PVal _l4167 = pv_out; PVal _r4167 = pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("then")), pv_i), ({ PVal _l4168 = pv_indent; PVal _r4168 = pn_str("  "); pn_add(_l4168, _r4168); }), pn_bool(0)); pn_add(_l4167, _r4167); });
      pv_i = ({ PVal _l4169 = pv_i; PVal _r4169 = pn_int(1LL); pn_add(_l4169, _r4169); });
    }
    pv_out = ({ PVal _l4170 = ({ PVal _l4171 = pv_out; PVal _r4171 = pv_indent; pn_add(_l4171, _r4171); }); PVal _r4170 = pn_str("}"); pn_add(_l4170, _r4170); });
    if (pn_truthy(({ PVal _l4172 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r4172 = pn_int(0LL); pn_bool(pn_cmp(_l4172, _r4172) > 0); }))) {
      pv_out = ({ PVal _l4173 = pv_out; PVal _r4173 = pn_str(" else {\n"); pn_add(_l4173, _r4173); });
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l4174 = pv_j; PVal _r4174 = pn_len(pn_get(pv_s, pn_str("else"))); pn_bool(pn_cmp(_l4174, _r4174) < 0); }))) {
        pv_out = ({ PVal _l4175 = pv_out; PVal _r4175 = pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("else")), pv_j), ({ PVal _l4176 = pv_indent; PVal _r4176 = pn_str("  "); pn_add(_l4176, _r4176); }), pn_bool(0)); pn_add(_l4175, _r4175); });
        pv_j = ({ PVal _l4177 = pv_j; PVal _r4177 = pn_int(1LL); pn_add(_l4177, _r4177); });
      }
      pv_out = ({ PVal _l4178 = ({ PVal _l4179 = pv_out; PVal _r4179 = pv_indent; pn_add(_l4179, _r4179); }); PVal _r4178 = pn_str("}"); pn_add(_l4178, _r4178); });
    }
    return ({ PVal _l4180 = pv_out; PVal _r4180 = pn_str("\n"); pn_add(_l4180, _r4180); });
  }
  if (pn_truthy(({ PVal _l4181 = pv_k; PVal _r4181 = pn_str("While"); pn_bool(pn_eq(_l4181, _r4181)); }))) {
    PVal pv_out = ({ PVal _l4182 = ({ PVal _l4183 = ({ PVal _l4184 = pv_indent; PVal _r4184 = pn_str("while (__pano.truthy("); pn_add(_l4184, _r4184); }); PVal _r4183 = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l4183, _r4183); }); PVal _r4182 = pn_str(")) {\n"); pn_add(_l4182, _r4182); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l4185 = pv_i; PVal _r4185 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l4185, _r4185) < 0); }))) {
      pv_out = ({ PVal _l4186 = pv_out; PVal _r4186 = pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l4187 = pv_indent; PVal _r4187 = pn_str("  "); pn_add(_l4187, _r4187); }), pn_bool(0)); pn_add(_l4186, _r4186); });
      pv_i = ({ PVal _l4188 = pv_i; PVal _r4188 = pn_int(1LL); pn_add(_l4188, _r4188); });
    }
    return ({ PVal _l4189 = ({ PVal _l4190 = pv_out; PVal _r4190 = pv_indent; pn_add(_l4190, _r4190); }); PVal _r4189 = pn_str("}\n"); pn_add(_l4189, _r4189); });
  }
  if (pn_truthy(({ PVal _l4191 = pv_k; PVal _r4191 = pn_str("For"); pn_bool(pn_eq(_l4191, _r4191)); }))) {
    PVal pv_it_expr = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("iter")));
    PVal pv_out = ({ PVal _l4192 = ({ PVal _l4193 = ({ PVal _l4194 = ({ PVal _l4195 = ({ PVal _l4196 = pv_indent; PVal _r4196 = pn_str("for (let "); pn_add(_l4196, _r4196); }); PVal _r4195 = pf_m11_js_var(pn_get(pv_s, pn_str("var"))); pn_add(_l4195, _r4195); }); PVal _r4194 = pn_str(" of __pano.iterable("); pn_add(_l4194, _r4194); }); PVal _r4193 = pv_it_expr; pn_add(_l4193, _r4193); }); PVal _r4192 = pn_str(")) {\n"); pn_add(_l4192, _r4192); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l4197 = pv_i; PVal _r4197 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l4197, _r4197) < 0); }))) {
      pv_out = ({ PVal _l4198 = pv_out; PVal _r4198 = pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l4199 = pv_indent; PVal _r4199 = pn_str("  "); pn_add(_l4199, _r4199); }), pn_bool(0)); pn_add(_l4198, _r4198); });
      pv_i = ({ PVal _l4200 = pv_i; PVal _r4200 = pn_int(1LL); pn_add(_l4200, _r4200); });
    }
    return ({ PVal _l4201 = ({ PVal _l4202 = pv_out; PVal _r4202 = pv_indent; pn_add(_l4202, _r4202); }); PVal _r4201 = pn_str("}\n"); pn_add(_l4201, _r4201); });
  }
  if (pn_truthy(({ PVal _l4203 = pv_k; PVal _r4203 = pn_str("Match"); pn_bool(pn_eq(_l4203, _r4203)); }))) {
    PVal pv_tid = pn_get(pv_state, pn_str("tmp"));
    pn_set(pv_state, pn_str("tmp"), ({ PVal _l4204 = pv_tid; PVal _r4204 = pn_int(1LL); pn_add(_l4204, _r4204); }));
    PVal pv_mv = ({ PVal _l4205 = pn_str("_mv"); PVal _r4205 = pn_to_str(pv_tid); pn_add(_l4205, _r4205); });
    PVal pv_parts = pn_list_new();
    (void)(pn_list_push(pv_parts, ({ PVal _l4206 = ({ PVal _l4207 = ({ PVal _l4208 = ({ PVal _l4209 = ({ PVal _l4210 = ({ PVal _l4211 = ({ PVal _l4212 = pv_indent; PVal _r4212 = pn_str("{\n"); pn_add(_l4212, _r4212); }); PVal _r4211 = pv_indent; pn_add(_l4211, _r4211); }); PVal _r4210 = pn_str("  const "); pn_add(_l4210, _r4210); }); PVal _r4209 = pv_mv; pn_add(_l4209, _r4209); }); PVal _r4208 = pn_str(" = "); pn_add(_l4208, _r4208); }); PVal _r4207 = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("subject"))); pn_add(_l4207, _r4207); }); PVal _r4206 = pn_str(";\n"); pn_add(_l4206, _r4206); })));
    PVal pv_arms = pn_get(pv_s, pn_str("arms"));
    PVal pv_ai = pn_int(0LL);
    PVal pv_first = pn_bool(1);
    while (pn_truthy(({ PVal _l4213 = pv_ai; PVal _r4213 = pn_len(pv_arms); pn_bool(pn_cmp(_l4213, _r4213) < 0); }))) {
      PVal pv_arm = pn_get(pv_arms, pv_ai);
      PVal pv_prefix = pn_str("else ");
      if (pn_truthy(pv_first)) {
        pv_prefix = pn_str("");
      }
      if (pn_truthy(pn_get(pv_arm, pn_str("wild")))) {
        (void)(pn_list_push(pv_parts, ({ PVal _l4214 = ({ PVal _l4215 = ({ PVal _l4216 = pv_indent; PVal _r4216 = pn_str("  "); pn_add(_l4216, _r4216); }); PVal _r4215 = pv_prefix; pn_add(_l4215, _r4215); }); PVal _r4214 = pn_str("{\n"); pn_add(_l4214, _r4214); })));
      } else {
        PVal pv_conds = pn_list_new();
        PVal pv_pi = pn_int(0LL);
        while (pn_truthy(({ PVal _l4217 = pv_pi; PVal _r4217 = pn_len(pn_get(pv_arm, pn_str("pats"))); pn_bool(pn_cmp(_l4217, _r4217) < 0); }))) {
          (void)(pn_list_push(pv_conds, ({ PVal _l4218 = ({ PVal _l4219 = ({ PVal _l4220 = ({ PVal _l4221 = pn_str("__pano.deepEq("); PVal _r4221 = pv_mv; pn_add(_l4221, _r4221); }); PVal _r4220 = pn_str(", "); pn_add(_l4220, _r4220); }); PVal _r4219 = pf_m11_js_emit_expr(pv_state, pn_get(pn_get(pv_arm, pn_str("pats")), pv_pi)); pn_add(_l4219, _r4219); }); PVal _r4218 = pn_str(")"); pn_add(_l4218, _r4218); })));
          pv_pi = ({ PVal _l4222 = pv_pi; PVal _r4222 = pn_int(1LL); pn_add(_l4222, _r4222); });
        }
        (void)(pn_list_push(pv_parts, ({ PVal _l4223 = ({ PVal _l4224 = ({ PVal _l4225 = ({ PVal _l4226 = ({ PVal _l4227 = pv_indent; PVal _r4227 = pn_str("  "); pn_add(_l4227, _r4227); }); PVal _r4226 = pv_prefix; pn_add(_l4226, _r4226); }); PVal _r4225 = pn_str("if ("); pn_add(_l4225, _r4225); }); PVal _r4224 = pn_join(pv_conds, pn_str(" || ")); pn_add(_l4224, _r4224); }); PVal _r4223 = pn_str(") {\n"); pn_add(_l4223, _r4223); })));
      }
      PVal pv_bi = pn_int(0LL);
      while (pn_truthy(({ PVal _l4228 = pv_bi; PVal _r4228 = pn_len(pn_get(pv_arm, pn_str("body"))); pn_bool(pn_cmp(_l4228, _r4228) < 0); }))) {
        (void)(pn_list_push(pv_parts, pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_arm, pn_str("body")), pv_bi), ({ PVal _l4229 = pv_indent; PVal _r4229 = pn_str("    "); pn_add(_l4229, _r4229); }), pn_bool(0))));
        pv_bi = ({ PVal _l4230 = pv_bi; PVal _r4230 = pn_int(1LL); pn_add(_l4230, _r4230); });
      }
      (void)(pn_list_push(pv_parts, ({ PVal _l4231 = pv_indent; PVal _r4231 = pn_str("  }\n"); pn_add(_l4231, _r4231); })));
      pv_first = pn_bool(0);
      pv_ai = ({ PVal _l4232 = pv_ai; PVal _r4232 = pn_int(1LL); pn_add(_l4232, _r4232); });
    }
    (void)(pn_list_push(pv_parts, ({ PVal _l4233 = pv_indent; PVal _r4233 = pn_str("}\n"); pn_add(_l4233, _r4233); })));
    return pn_join(pv_parts, pn_str(""));
  }
  if (pn_truthy(({ PVal _l4234 = pv_k; PVal _r4234 = pn_str("ExprStmt"); pn_bool(pn_eq(_l4234, _r4234)); }))) {
    return ({ PVal _l4235 = ({ PVal _l4236 = pv_indent; PVal _r4236 = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("expr"))); pn_add(_l4236, _r4236); }); PVal _r4235 = pn_str(";\n"); pn_add(_l4235, _r4235); });
  }
  return pn_str("");
  return pn_null();
}

static PVal pf_m11_emit_js_program(PVal pv_entry_path) {
  PVal pv_visited = pn_dict_new();
  PVal pv_mod_exports = pn_dict_new();
  PVal pv_mod_counter = ({ PVal _d4237 = pn_dict_new(); pn_dict_set(_d4237, pn_str("n"), pn_int(1LL)); _d4237; });
  PVal pv_fn_nodes = pn_list_new();
  PVal pv_main_stmts = pn_list_new();
  (void)(pf_m11_js_collect(pv_entry_path, pv_visited, pv_mod_exports, pv_mod_counter, pv_fn_nodes, pv_main_stmts, pn_bool(1)));
  PVal pv_fn_names = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4238 = pv_i; PVal _r4238 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l4238, _r4238) < 0); }))) {
    pn_set(pv_fn_names, pn_get(pn_get(pv_fn_nodes, pv_i), pn_str("name")), pn_bool(1));
    pv_i = ({ PVal _l4239 = pv_i; PVal _r4239 = pn_int(1LL); pn_add(_l4239, _r4239); });
  }
  PVal pv_state = ({ PVal _d4240 = pn_dict_new(); pn_dict_set(_d4240, pn_str("fn_names"), pv_fn_names); pn_dict_set(_d4240, pn_str("fn_map"), pn_dict_new()); pn_dict_set(_d4240, pn_str("aliases"), pn_dict_new()); pn_dict_set(_d4240, pn_str("tmp"), pn_int(0LL)); _d4240; });
  PVal pv_parts = pn_list_new();
  (void)(pn_list_push(pv_parts, pn_str("// Generated by Pano JS backend (pano emit-js / pano web)\n")));
  (void)(pn_list_push(pv_parts, pn_str("\"use strict\";\n")));
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4241 = pv_i; PVal _r4241 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l4241, _r4241) < 0); }))) {
    PVal pv_f = pn_get(pv_fn_nodes, pv_i);
    PVal pv_ps = pn_list_new();
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l4242 = pv_j; PVal _r4242 = pn_len(pn_get(pv_f, pn_str("params"))); pn_bool(pn_cmp(_l4242, _r4242) < 0); }))) {
      (void)(pn_list_push(pv_ps, pf_m11_js_var(pn_get(pn_get(pn_get(pv_f, pn_str("params")), pv_j), pn_str("name")))));
      pv_j = ({ PVal _l4243 = pv_j; PVal _r4243 = pn_int(1LL); pn_add(_l4243, _r4243); });
    }
    PVal pv_fn_sym = pn_get(pv_f, pn_str("name"));
    if (pn_truthy(pn_dict_has(pv_f, pn_str("_mangled")))) {
      pv_fn_sym = pn_get(pv_f, pn_str("_mangled"));
    }
    (void)(pn_list_push(pv_parts, ({ PVal _l4244 = ({ PVal _l4245 = ({ PVal _l4246 = ({ PVal _l4247 = pn_str("function "); PVal _r4247 = pf_m11_js_fn(pv_fn_sym); pn_add(_l4247, _r4247); }); PVal _r4246 = pn_str("("); pn_add(_l4246, _r4246); }); PVal _r4245 = pn_join(pv_ps, pn_str(", ")); pn_add(_l4245, _r4245); }); PVal _r4244 = pn_str(") {\n"); pn_add(_l4244, _r4244); })));
    if (pn_truthy(pn_dict_has(pv_f, pn_str("_fn_map")))) {
      pn_set(pv_state, pn_str("fn_map"), pn_get(pv_f, pn_str("_fn_map")));
    } else {
      pn_set(pv_state, pn_str("fn_map"), pn_dict_new());
    }
    if (pn_truthy(pn_dict_has(pv_f, pn_str("_aliases")))) {
      pn_set(pv_state, pn_str("aliases"), pn_get(pv_f, pn_str("_aliases")));
    } else {
      pn_set(pv_state, pn_str("aliases"), pn_dict_new());
    }
    PVal pv_b = pn_int(0LL);
    while (pn_truthy(({ PVal _l4248 = pv_b; PVal _r4248 = pn_len(pn_get(pv_f, pn_str("body"))); pn_bool(pn_cmp(_l4248, _r4248) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_f, pn_str("body")), pv_b), pn_str("  "), pn_bool(0))));
      pv_b = ({ PVal _l4249 = pv_b; PVal _r4249 = pn_int(1LL); pn_add(_l4249, _r4249); });
    }
    (void)(pn_list_push(pv_parts, pn_str("}\n")));
    pv_i = ({ PVal _l4250 = pv_i; PVal _r4250 = pn_int(1LL); pn_add(_l4250, _r4250); });
  }
  (void)(pn_list_push(pv_parts, pn_str("\n// --- entry program ---\n")));
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4251 = pv_i; PVal _r4251 = pn_len(pv_main_stmts); pn_bool(pn_cmp(_l4251, _r4251) < 0); }))) {
    if (pn_truthy(pn_dict_has(pn_get(pv_main_stmts, pv_i), pn_str("_fn_map")))) {
      pn_set(pv_state, pn_str("fn_map"), pn_get(pn_get(pv_main_stmts, pv_i), pn_str("_fn_map")));
    } else {
      pn_set(pv_state, pn_str("fn_map"), pn_dict_new());
    }
    if (pn_truthy(pn_dict_has(pn_get(pv_main_stmts, pv_i), pn_str("_aliases")))) {
      pn_set(pv_state, pn_str("aliases"), pn_get(pn_get(pv_main_stmts, pv_i), pn_str("_aliases")));
    } else {
      pn_set(pv_state, pn_str("aliases"), pn_dict_new());
    }
    (void)(pn_list_push(pv_parts, pf_m11_js_emit_stmt(pv_state, pn_get(pv_main_stmts, pv_i), pn_str(""), pn_bool(1))));
    pv_i = ({ PVal _l4252 = pv_i; PVal _r4252 = pn_int(1LL); pn_add(_l4252, _r4252); });
  }
  return pn_join(pv_parts, pn_str(""));
  return pn_null();
}

static PVal pf_m11_emit_js_bundle(PVal pv_entry_path) {
  return ({ PVal _l4253 = ({ PVal _l4254 = pf_m12_web_runtime_js(); PVal _r4254 = pn_str("\n"); pn_add(_l4254, _r4254); }); PVal _r4253 = pf_m11_emit_js_program(pv_entry_path); pn_add(_l4253, _r4253); });
  return pn_null();
}

static PVal pf_m11_js_html_escape(PVal pv_text) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4255 = pv_i; PVal _r4255 = pn_len(pv_text); pn_bool(pn_cmp(_l4255, _r4255) < 0); }))) {
    PVal pv_c = pn_substring(pv_text, pv_i, ({ PVal _l4256 = pv_i; PVal _r4256 = pn_int(1LL); pn_add(_l4256, _r4256); }));
    if (pn_truthy(({ PVal _l4257 = pv_c; PVal _r4257 = pn_str("&"); pn_bool(pn_eq(_l4257, _r4257)); }))) {
      pv_out = ({ PVal _l4258 = pv_out; PVal _r4258 = pn_str("&amp;"); pn_add(_l4258, _r4258); });
    } else {
      if (pn_truthy(({ PVal _l4259 = pv_c; PVal _r4259 = pn_str("<"); pn_bool(pn_eq(_l4259, _r4259)); }))) {
        pv_out = ({ PVal _l4260 = pv_out; PVal _r4260 = pn_str("&lt;"); pn_add(_l4260, _r4260); });
      } else {
        if (pn_truthy(({ PVal _l4261 = pv_c; PVal _r4261 = pn_str(">"); pn_bool(pn_eq(_l4261, _r4261)); }))) {
          pv_out = ({ PVal _l4262 = pv_out; PVal _r4262 = pn_str("&gt;"); pn_add(_l4262, _r4262); });
        } else {
          if (pn_truthy(({ PVal _l4263 = pv_c; PVal _r4263 = pn_str("\""); pn_bool(pn_eq(_l4263, _r4263)); }))) {
            pv_out = ({ PVal _l4264 = pv_out; PVal _r4264 = pn_str("&quot;"); pn_add(_l4264, _r4264); });
          } else {
            pv_out = ({ PVal _l4265 = pv_out; PVal _r4265 = pv_c; pn_add(_l4265, _r4265); });
          }
        }
      }
    }
    pv_i = ({ PVal _l4266 = pv_i; PVal _r4266 = pn_int(1LL); pn_add(_l4266, _r4266); });
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m11_emit_web_bundle(PVal pv_entry_path, PVal pv_title, PVal pv_width, PVal pv_height) {
  PVal pv_program = pf_m11_emit_js_program(pv_entry_path);
  PVal pv_out = pn_str("<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n");
  pv_out = ({ PVal _l4267 = pv_out; PVal _r4267 = pn_str("<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n"); pn_add(_l4267, _r4267); });
  pv_out = ({ PVal _l4268 = ({ PVal _l4269 = ({ PVal _l4270 = pv_out; PVal _r4270 = pn_str("<title>"); pn_add(_l4270, _r4270); }); PVal _r4269 = pf_m11_js_html_escape(pv_title); pn_add(_l4269, _r4269); }); PVal _r4268 = pn_str("</title>\n"); pn_add(_l4268, _r4268); });
  pv_out = ({ PVal _l4271 = pv_out; PVal _r4271 = pn_str("<style>html,body{margin:0;height:100%;background:#0b0e14;overflow:hidden}#pano-error{font-family:ui-monospace,Menlo,Consolas,monospace}</style>\n"); pn_add(_l4271, _r4271); });
  pv_out = ({ PVal _l4272 = ({ PVal _l4273 = ({ PVal _l4274 = ({ PVal _l4275 = ({ PVal _l4276 = pv_out; PVal _r4276 = pn_str("</head>\n<body data-pano-width=\""); pn_add(_l4276, _r4276); }); PVal _r4275 = pn_to_str(pv_width); pn_add(_l4275, _r4275); }); PVal _r4274 = pn_str("\" data-pano-height=\""); pn_add(_l4274, _r4274); }); PVal _r4273 = pn_to_str(pv_height); pn_add(_l4273, _r4273); }); PVal _r4272 = pn_str("\">\n"); pn_add(_l4272, _r4272); });
  pv_out = ({ PVal _l4277 = ({ PVal _l4278 = ({ PVal _l4279 = ({ PVal _l4280 = ({ PVal _l4281 = pv_out; PVal _r4281 = pn_str("<script>\n"); pn_add(_l4281, _r4281); }); PVal _r4280 = pf_m12_web_runtime_js(); pn_add(_l4280, _r4280); }); PVal _r4279 = pn_str("\n"); pn_add(_l4279, _r4279); }); PVal _r4278 = pv_program; pn_add(_l4278, _r4278); }); PVal _r4277 = pn_str("\n</script>\n</body>\n</html>\n"); pn_add(_l4277, _r4277); });
  return pv_out;
  return pn_null();
}

static PVal pf_m13_fmt_repeat_spaces(PVal pv_count) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4282 = pv_i; PVal _r4282 = pv_count; pn_bool(pn_cmp(_l4282, _r4282) < 0); }))) {
    pv_out = ({ PVal _l4283 = pv_out; PVal _r4283 = pn_str(" "); pn_add(_l4283, _r4283); });
    pv_i = ({ PVal _l4284 = pv_i; PVal _r4284 = pn_int(1LL); pn_add(_l4284, _r4284); });
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m13_fmt_rtrim(PVal pv_line) {
  PVal pv_end = pn_len(pv_line);
  while (pn_truthy(({ PVal _l4285 = pv_end; PVal _r4285 = pn_int(0LL); pn_bool(pn_cmp(_l4285, _r4285) > 0); }))) {
    PVal pv_ch = pn_get(pv_line, ({ PVal _l4286 = pv_end; PVal _r4286 = pn_int(1LL); pn_sub(_l4286, _r4286); }));
    if (pn_truthy(({ PVal _o4287 = ({ PVal _o4288 = ({ PVal _l4289 = pv_ch; PVal _r4289 = pn_str(" "); pn_bool(pn_eq(_l4289, _r4289)); }); pn_truthy(_o4288) ? _o4288 : (({ PVal _l4290 = pv_ch; PVal _r4290 = pn_str("\t"); pn_bool(pn_eq(_l4290, _r4290)); })); }); pn_truthy(_o4287) ? _o4287 : (({ PVal _l4291 = pv_ch; PVal _r4291 = pn_str("\r"); pn_bool(pn_eq(_l4291, _r4291)); })); }))) {
      pv_end = ({ PVal _l4292 = pv_end; PVal _r4292 = pn_int(1LL); pn_sub(_l4292, _r4292); });
    } else {
      break;
    }
  }
  return pn_substring(pv_line, pn_int(0LL), pv_end);
  return pn_null();
}

static PVal pf_m13_fmt_ltrim(PVal pv_line) {
  PVal pv_start = pn_int(0LL);
  PVal pv_n = pn_len(pv_line);
  while (pn_truthy(({ PVal _l4293 = pv_start; PVal _r4293 = pv_n; pn_bool(pn_cmp(_l4293, _r4293) < 0); }))) {
    PVal pv_ch = pn_get(pv_line, pv_start);
    if (pn_truthy(({ PVal _o4294 = ({ PVal _l4295 = pv_ch; PVal _r4295 = pn_str(" "); pn_bool(pn_eq(_l4295, _r4295)); }); pn_truthy(_o4294) ? _o4294 : (({ PVal _l4296 = pv_ch; PVal _r4296 = pn_str("\t"); pn_bool(pn_eq(_l4296, _r4296)); })); }))) {
      pv_start = ({ PVal _l4297 = pv_start; PVal _r4297 = pn_int(1LL); pn_add(_l4297, _r4297); });
    } else {
      break;
    }
  }
  return pn_substring(pv_line, pv_start, pv_n);
  return pn_null();
}

static PVal pf_m13_fmt_scan_line(PVal pv_line, PVal pv_in_block) {
  PVal pv_opens = pn_int(0LL);
  PVal pv_closes = pn_int(0LL);
  PVal pv_lead_closes = pn_int(0LL);
  PVal pv_saw_other = pn_bool(0);
  PVal pv_in_str = pn_bool(0);
  PVal pv_blk = pv_in_block;
  PVal pv_i = pn_int(0LL);
  PVal pv_n = pn_len(pv_line);
  while (pn_truthy(({ PVal _l4298 = pv_i; PVal _r4298 = pv_n; pn_bool(pn_cmp(_l4298, _r4298) < 0); }))) {
    PVal pv_ch = pn_get(pv_line, pv_i);
    if (pn_truthy(pv_blk)) {
      if (pn_truthy(({ PVal _a4299 = ({ PVal _a4300 = ({ PVal _l4301 = pv_ch; PVal _r4301 = pn_str("*"); pn_bool(pn_eq(_l4301, _r4301)); }); pn_truthy(_a4300) ? (({ PVal _l4302 = ({ PVal _l4303 = pv_i; PVal _r4303 = pn_int(1LL); pn_add(_l4303, _r4303); }); PVal _r4302 = pv_n; pn_bool(pn_cmp(_l4302, _r4302) < 0); })) : _a4300; }); pn_truthy(_a4299) ? (({ PVal _l4304 = pn_get(pv_line, ({ PVal _l4305 = pv_i; PVal _r4305 = pn_int(1LL); pn_add(_l4305, _r4305); })); PVal _r4304 = pn_str("/"); pn_bool(pn_eq(_l4304, _r4304)); })) : _a4299; }))) {
        pv_blk = pn_bool(0);
        pv_i = ({ PVal _l4306 = pv_i; PVal _r4306 = pn_int(2LL); pn_add(_l4306, _r4306); });
        continue;
      }
      pv_i = ({ PVal _l4307 = pv_i; PVal _r4307 = pn_int(1LL); pn_add(_l4307, _r4307); });
      continue;
    }
    if (pn_truthy(pv_in_str)) {
      if (pn_truthy(({ PVal _a4308 = ({ PVal _l4309 = pv_ch; PVal _r4309 = pn_str("\\"); pn_bool(pn_eq(_l4309, _r4309)); }); pn_truthy(_a4308) ? (({ PVal _l4310 = ({ PVal _l4311 = pv_i; PVal _r4311 = pn_int(1LL); pn_add(_l4311, _r4311); }); PVal _r4310 = pv_n; pn_bool(pn_cmp(_l4310, _r4310) < 0); })) : _a4308; }))) {
        pv_i = ({ PVal _l4312 = pv_i; PVal _r4312 = pn_int(2LL); pn_add(_l4312, _r4312); });
        continue;
      }
      if (pn_truthy(({ PVal _l4313 = pv_ch; PVal _r4313 = pn_str("\""); pn_bool(pn_eq(_l4313, _r4313)); }))) {
        pv_in_str = pn_bool(0);
      }
      pv_i = ({ PVal _l4314 = pv_i; PVal _r4314 = pn_int(1LL); pn_add(_l4314, _r4314); });
      continue;
    }
    if (pn_truthy(({ PVal _a4315 = ({ PVal _a4316 = ({ PVal _l4317 = pv_ch; PVal _r4317 = pn_str("/"); pn_bool(pn_eq(_l4317, _r4317)); }); pn_truthy(_a4316) ? (({ PVal _l4318 = ({ PVal _l4319 = pv_i; PVal _r4319 = pn_int(1LL); pn_add(_l4319, _r4319); }); PVal _r4318 = pv_n; pn_bool(pn_cmp(_l4318, _r4318) < 0); })) : _a4316; }); pn_truthy(_a4315) ? (({ PVal _l4320 = pn_get(pv_line, ({ PVal _l4321 = pv_i; PVal _r4321 = pn_int(1LL); pn_add(_l4321, _r4321); })); PVal _r4320 = pn_str("/"); pn_bool(pn_eq(_l4320, _r4320)); })) : _a4315; }))) {
      break;
    }
    if (pn_truthy(({ PVal _a4322 = ({ PVal _a4323 = ({ PVal _l4324 = pv_ch; PVal _r4324 = pn_str("/"); pn_bool(pn_eq(_l4324, _r4324)); }); pn_truthy(_a4323) ? (({ PVal _l4325 = ({ PVal _l4326 = pv_i; PVal _r4326 = pn_int(1LL); pn_add(_l4326, _r4326); }); PVal _r4325 = pv_n; pn_bool(pn_cmp(_l4325, _r4325) < 0); })) : _a4323; }); pn_truthy(_a4322) ? (({ PVal _l4327 = pn_get(pv_line, ({ PVal _l4328 = pv_i; PVal _r4328 = pn_int(1LL); pn_add(_l4328, _r4328); })); PVal _r4327 = pn_str("*"); pn_bool(pn_eq(_l4327, _r4327)); })) : _a4322; }))) {
      pv_blk = pn_bool(1);
      pv_i = ({ PVal _l4329 = pv_i; PVal _r4329 = pn_int(2LL); pn_add(_l4329, _r4329); });
      continue;
    }
    if (pn_truthy(({ PVal _l4330 = pv_ch; PVal _r4330 = pn_str("#"); pn_bool(pn_eq(_l4330, _r4330)); }))) {
      break;
    }
    if (pn_truthy(({ PVal _l4331 = pv_ch; PVal _r4331 = pn_str("\""); pn_bool(pn_eq(_l4331, _r4331)); }))) {
      pv_in_str = pn_bool(1);
      pv_saw_other = pn_bool(1);
      pv_i = ({ PVal _l4332 = pv_i; PVal _r4332 = pn_int(1LL); pn_add(_l4332, _r4332); });
      continue;
    }
    if (pn_truthy(({ PVal _o4333 = ({ PVal _l4334 = pv_ch; PVal _r4334 = pn_str("{"); pn_bool(pn_eq(_l4334, _r4334)); }); pn_truthy(_o4333) ? _o4333 : (({ PVal _l4335 = pv_ch; PVal _r4335 = pn_str("["); pn_bool(pn_eq(_l4335, _r4335)); })); }))) {
      pv_saw_other = pn_bool(1);
      pv_opens = ({ PVal _l4336 = pv_opens; PVal _r4336 = pn_int(1LL); pn_add(_l4336, _r4336); });
    } else {
      if (pn_truthy(({ PVal _o4337 = ({ PVal _l4338 = pv_ch; PVal _r4338 = pn_str("}"); pn_bool(pn_eq(_l4338, _r4338)); }); pn_truthy(_o4337) ? _o4337 : (({ PVal _l4339 = pv_ch; PVal _r4339 = pn_str("]"); pn_bool(pn_eq(_l4339, _r4339)); })); }))) {
        if (pn_truthy(pn_bool(!pn_truthy(pv_saw_other)))) {
          pv_lead_closes = ({ PVal _l4340 = pv_lead_closes; PVal _r4340 = pn_int(1LL); pn_add(_l4340, _r4340); });
        } else {
          if (pn_truthy(({ PVal _l4341 = pv_opens; PVal _r4341 = pn_int(0LL); pn_bool(pn_cmp(_l4341, _r4341) > 0); }))) {
            pv_opens = ({ PVal _l4342 = pv_opens; PVal _r4342 = pn_int(1LL); pn_sub(_l4342, _r4342); });
          } else {
            pv_closes = ({ PVal _l4343 = pv_closes; PVal _r4343 = pn_int(1LL); pn_add(_l4343, _r4343); });
          }
        }
      } else {
        if (pn_truthy(({ PVal _a4344 = ({ PVal _l4345 = pv_ch; PVal _r4345 = pn_str(" "); pn_bool(!pn_eq(_l4345, _r4345)); }); pn_truthy(_a4344) ? (({ PVal _l4346 = pv_ch; PVal _r4346 = pn_str("\t"); pn_bool(!pn_eq(_l4346, _r4346)); })) : _a4344; }))) {
          pv_saw_other = pn_bool(1);
        }
      }
    }
    pv_i = ({ PVal _l4347 = pv_i; PVal _r4347 = pn_int(1LL); pn_add(_l4347, _r4347); });
  }
  return ({ PVal _d4348 = pn_dict_new(); pn_dict_set(_d4348, pn_str("opens"), pv_opens); pn_dict_set(_d4348, pn_str("closes"), pv_closes); pn_dict_set(_d4348, pn_str("lead_closes"), pv_lead_closes); pn_dict_set(_d4348, pn_str("in_block"), pv_blk); _d4348; });
  return pn_null();
}

static PVal pf_m13_format_source(PVal pv_source) {
  PVal pv_lines = pn_split(pv_source, pn_str("\n"));
  PVal pv_out = pn_list_new();
  PVal pv_blank_run = pn_int(0LL);
  PVal pv_depth = pn_int(0LL);
  PVal pv_in_block = pn_bool(0);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4349 = pv_i; PVal _r4349 = pn_len(pv_lines); pn_bool(pn_cmp(_l4349, _r4349) < 0); }))) {
    PVal pv_raw = pf_m13_fmt_rtrim(pn_get(pv_lines, pv_i));
    PVal pv_trimmed = pf_m13_fmt_ltrim(pv_raw);
    if (pn_truthy(({ PVal _l4350 = pn_len(pv_trimmed); PVal _r4350 = pn_int(0LL); pn_bool(pn_eq(_l4350, _r4350)); }))) {
      pv_blank_run = ({ PVal _l4351 = pv_blank_run; PVal _r4351 = pn_int(1LL); pn_add(_l4351, _r4351); });
      if (pn_truthy(({ PVal _a4352 = ({ PVal _l4353 = pv_blank_run; PVal _r4353 = pn_int(1LL); pn_bool(pn_cmp(_l4353, _r4353) <= 0); }); pn_truthy(_a4352) ? (({ PVal _l4354 = pn_len(pv_out); PVal _r4354 = pn_int(0LL); pn_bool(pn_cmp(_l4354, _r4354) > 0); })) : _a4352; }))) {
        (void)(pn_list_push(pv_out, pn_str("")));
      }
      pv_i = ({ PVal _l4355 = pv_i; PVal _r4355 = pn_int(1LL); pn_add(_l4355, _r4355); });
      continue;
    }
    pv_blank_run = pn_int(0LL);
    if (pn_truthy(pv_in_block)) {
      PVal pv_st = pf_m13_fmt_scan_line(pv_raw, pn_bool(1));
      pv_in_block = pn_get(pv_st, pn_str("in_block"));
      (void)(pn_list_push(pv_out, pv_raw));
      pv_i = ({ PVal _l4356 = pv_i; PVal _r4356 = pn_int(1LL); pn_add(_l4356, _r4356); });
      continue;
    }
    PVal pv_st = pf_m13_fmt_scan_line(pv_trimmed, pn_bool(0));
    PVal pv_line_depth = ({ PVal _l4357 = pv_depth; PVal _r4357 = pn_get(pv_st, pn_str("lead_closes")); pn_sub(_l4357, _r4357); });
    if (pn_truthy(({ PVal _l4358 = pv_line_depth; PVal _r4358 = pn_int(0LL); pn_bool(pn_cmp(_l4358, _r4358) < 0); }))) {
      pv_line_depth = pn_int(0LL);
    }
    (void)(pn_list_push(pv_out, ({ PVal _l4359 = pf_m13_fmt_repeat_spaces(({ PVal _l4360 = pv_line_depth; PVal _r4360 = pn_int(4LL); pn_mul(_l4360, _r4360); })); PVal _r4359 = pv_trimmed; pn_add(_l4359, _r4359); })));
    pv_depth = ({ PVal _l4361 = ({ PVal _l4362 = pv_line_depth; PVal _r4362 = pn_get(pv_st, pn_str("opens")); pn_add(_l4362, _r4362); }); PVal _r4361 = pn_get(pv_st, pn_str("closes")); pn_sub(_l4361, _r4361); });
    if (pn_truthy(({ PVal _l4363 = pv_depth; PVal _r4363 = pn_int(0LL); pn_bool(pn_cmp(_l4363, _r4363) < 0); }))) {
      pv_depth = pn_int(0LL);
    }
    pv_in_block = pn_get(pv_st, pn_str("in_block"));
    pv_i = ({ PVal _l4364 = pv_i; PVal _r4364 = pn_int(1LL); pn_add(_l4364, _r4364); });
  }
  while (pn_truthy(({ PVal _a4365 = ({ PVal _l4366 = pn_len(pv_out); PVal _r4366 = pn_int(0LL); pn_bool(pn_cmp(_l4366, _r4366) > 0); }); pn_truthy(_a4365) ? (({ PVal _l4367 = pn_get(pv_out, ({ PVal _l4368 = pn_len(pv_out); PVal _r4368 = pn_int(1LL); pn_sub(_l4368, _r4368); })); PVal _r4367 = pn_str(""); pn_bool(pn_eq(_l4367, _r4367)); })) : _a4365; }))) {
    (void)(pn_list_pop(pv_out));
  }
  return ({ PVal _l4369 = pn_join(pv_out, pn_str("\n")); PVal _r4369 = pn_str("\n"); pn_add(_l4369, _r4369); });
  return pn_null();
}

static PVal pf_m14_mj_hex_val(PVal pv_ch) {
  PVal pv_c = pn_ord(pv_ch);
  if (pn_truthy(({ PVal _a4370 = ({ PVal _l4371 = pv_c; PVal _r4371 = pn_int(48LL); pn_bool(pn_cmp(_l4371, _r4371) >= 0); }); pn_truthy(_a4370) ? (({ PVal _l4372 = pv_c; PVal _r4372 = pn_int(57LL); pn_bool(pn_cmp(_l4372, _r4372) <= 0); })) : _a4370; }))) {
    return ({ PVal _l4373 = pv_c; PVal _r4373 = pn_int(48LL); pn_sub(_l4373, _r4373); });
  }
  if (pn_truthy(({ PVal _a4374 = ({ PVal _l4375 = pv_c; PVal _r4375 = pn_int(65LL); pn_bool(pn_cmp(_l4375, _r4375) >= 0); }); pn_truthy(_a4374) ? (({ PVal _l4376 = pv_c; PVal _r4376 = pn_int(70LL); pn_bool(pn_cmp(_l4376, _r4376) <= 0); })) : _a4374; }))) {
    return ({ PVal _l4377 = pv_c; PVal _r4377 = pn_int(55LL); pn_sub(_l4377, _r4377); });
  }
  if (pn_truthy(({ PVal _a4378 = ({ PVal _l4379 = pv_c; PVal _r4379 = pn_int(97LL); pn_bool(pn_cmp(_l4379, _r4379) >= 0); }); pn_truthy(_a4378) ? (({ PVal _l4380 = pv_c; PVal _r4380 = pn_int(102LL); pn_bool(pn_cmp(_l4380, _r4380) <= 0); })) : _a4378; }))) {
    return ({ PVal _l4381 = pv_c; PVal _r4381 = pn_int(87LL); pn_sub(_l4381, _r4381); });
  }
  return pn_neg(pn_int(1LL));
  return pn_null();
}

static PVal pf_m14_mj_hex2(PVal pv_n) {
  PVal pv_h = pn_str("0123456789abcdef");
  return ({ PVal _l4382 = pn_get(pv_h, ({ PVal _l4383 = ({ PVal _l4384 = pv_n; PVal _r4384 = pn_int(16LL); pn_fdiv(_l4384, _r4384); }); PVal _r4383 = pn_int(16LL); pn_mod(_l4383, _r4383); })); PVal _r4382 = pn_get(pv_h, ({ PVal _l4385 = pv_n; PVal _r4385 = pn_int(16LL); pn_mod(_l4385, _r4385); })); pn_add(_l4382, _r4382); });
  return pn_null();
}

static PVal pf_m14_mj_esc(PVal pv_text) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4386 = pv_i; PVal _r4386 = pn_len(pv_text); pn_bool(pn_cmp(_l4386, _r4386) < 0); }))) {
    PVal pv_ch = pn_get(pv_text, pv_i);
    PVal pv_code = pn_ord(pv_ch);
    if (pn_truthy(({ PVal _l4387 = pv_ch; PVal _r4387 = pn_str("\\"); pn_bool(pn_eq(_l4387, _r4387)); }))) {
      pv_out = ({ PVal _l4388 = pv_out; PVal _r4388 = pn_str("\\\\"); pn_add(_l4388, _r4388); });
    } else {
      if (pn_truthy(({ PVal _l4389 = pv_ch; PVal _r4389 = pn_str("\""); pn_bool(pn_eq(_l4389, _r4389)); }))) {
        pv_out = ({ PVal _l4390 = pv_out; PVal _r4390 = pn_str("\\\""); pn_add(_l4390, _r4390); });
      } else {
        if (pn_truthy(({ PVal _l4391 = pv_ch; PVal _r4391 = pn_str("\n"); pn_bool(pn_eq(_l4391, _r4391)); }))) {
          pv_out = ({ PVal _l4392 = pv_out; PVal _r4392 = pn_str("\\n"); pn_add(_l4392, _r4392); });
        } else {
          if (pn_truthy(({ PVal _l4393 = pv_ch; PVal _r4393 = pn_str("\r"); pn_bool(pn_eq(_l4393, _r4393)); }))) {
            pv_out = ({ PVal _l4394 = pv_out; PVal _r4394 = pn_str("\\r"); pn_add(_l4394, _r4394); });
          } else {
            if (pn_truthy(({ PVal _l4395 = pv_ch; PVal _r4395 = pn_str("\t"); pn_bool(pn_eq(_l4395, _r4395)); }))) {
              pv_out = ({ PVal _l4396 = pv_out; PVal _r4396 = pn_str("\\t"); pn_add(_l4396, _r4396); });
            } else {
              if (pn_truthy(({ PVal _l4397 = pv_code; PVal _r4397 = pn_int(8LL); pn_bool(pn_eq(_l4397, _r4397)); }))) {
                pv_out = ({ PVal _l4398 = pv_out; PVal _r4398 = pn_str("\\b"); pn_add(_l4398, _r4398); });
              } else {
                if (pn_truthy(({ PVal _l4399 = pv_code; PVal _r4399 = pn_int(12LL); pn_bool(pn_eq(_l4399, _r4399)); }))) {
                  pv_out = ({ PVal _l4400 = pv_out; PVal _r4400 = pn_str("\\f"); pn_add(_l4400, _r4400); });
                } else {
                  if (pn_truthy(({ PVal _a4401 = ({ PVal _l4402 = pv_code; PVal _r4402 = pn_int(0LL); pn_bool(pn_cmp(_l4402, _r4402) >= 0); }); pn_truthy(_a4401) ? (({ PVal _l4403 = pv_code; PVal _r4403 = pn_int(32LL); pn_bool(pn_cmp(_l4403, _r4403) < 0); })) : _a4401; }))) {
                    pv_out = ({ PVal _l4404 = ({ PVal _l4405 = pv_out; PVal _r4405 = pn_str("\\u00"); pn_add(_l4405, _r4405); }); PVal _r4404 = pf_m14_mj_hex2(pv_code); pn_add(_l4404, _r4404); });
                  } else {
                    pv_out = ({ PVal _l4406 = pv_out; PVal _r4406 = pv_ch; pn_add(_l4406, _r4406); });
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
  return pv_out;
  return pn_null();
}

static PVal pf_m14_mj_dump(PVal pv_v) {
  PVal pv_t = pn_type_of(pv_v);
  if (pn_truthy(({ PVal _l4407 = pv_t; PVal _r4407 = pn_str("null"); pn_bool(pn_eq(_l4407, _r4407)); }))) {
    return pn_str("null");
  }
  if (pn_truthy(({ PVal _l4408 = pv_t; PVal _r4408 = pn_str("bool"); pn_bool(pn_eq(_l4408, _r4408)); }))) {
    if (pn_truthy(pv_v)) {
      return pn_str("true");
    }
    return pn_str("false");
  }
  if (pn_truthy(({ PVal _o4409 = ({ PVal _l4410 = pv_t; PVal _r4410 = pn_str("int"); pn_bool(pn_eq(_l4410, _r4410)); }); pn_truthy(_o4409) ? _o4409 : (({ PVal _l4411 = pv_t; PVal _r4411 = pn_str("float"); pn_bool(pn_eq(_l4411, _r4411)); })); }))) {
    return pn_to_str(pv_v);
  }
  if (pn_truthy(({ PVal _l4412 = pv_t; PVal _r4412 = pn_str("string"); pn_bool(pn_eq(_l4412, _r4412)); }))) {
    return ({ PVal _l4413 = ({ PVal _l4414 = pn_str("\""); PVal _r4414 = pf_m14_mj_esc(pv_v); pn_add(_l4414, _r4414); }); PVal _r4413 = pn_str("\""); pn_add(_l4413, _r4413); });
  }
  if (pn_truthy(({ PVal _l4415 = pv_t; PVal _r4415 = pn_str("array"); pn_bool(pn_eq(_l4415, _r4415)); }))) {
    PVal pv_ps = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l4416 = pv_i; PVal _r4416 = pn_len(pv_v); pn_bool(pn_cmp(_l4416, _r4416) < 0); }))) {
      (void)(pn_list_push(pv_ps, pf_m14_mj_dump(pn_get(pv_v, pv_i))));
      pv_i = pn_add(pv_i, pn_int(1LL));
    }
    return ({ PVal _l4417 = ({ PVal _l4418 = pn_str("["); PVal _r4418 = pn_join(pv_ps, pn_str(",")); pn_add(_l4418, _r4418); }); PVal _r4417 = pn_str("]"); pn_add(_l4417, _r4417); });
  }
  if (pn_truthy(({ PVal _l4419 = pv_t; PVal _r4419 = pn_str("dict"); pn_bool(pn_eq(_l4419, _r4419)); }))) {
    PVal pv_ps = pn_list_new();
    { PVal _it4420 = pn_iter_keys(pv_v); for (int64_t _i4420 = 0; _i4420 < _it4420.u.l->len; _i4420++) { PVal pv_k = _it4420.u.l->items[_i4420];
      (void)(pn_list_push(pv_ps, ({ PVal _l4421 = ({ PVal _l4422 = ({ PVal _l4423 = pn_str("\""); PVal _r4423 = pf_m14_mj_esc(pn_to_str(pv_k)); pn_add(_l4423, _r4423); }); PVal _r4422 = pn_str("\":"); pn_add(_l4422, _r4422); }); PVal _r4421 = pf_m14_mj_dump(pn_get(pv_v, pv_k)); pn_add(_l4421, _r4421); })));
    } }
    return ({ PVal _l4424 = ({ PVal _l4425 = pn_str("{"); PVal _r4425 = pn_join(pv_ps, pn_str(",")); pn_add(_l4425, _r4425); }); PVal _r4424 = pn_str("}"); pn_add(_l4424, _r4424); });
  }
  return pn_str("null");
  return pn_null();
}

static PVal pf_m14_mj_skip(PVal pv_p) {
  PVal pv_s = pn_get(pv_p, pn_str("s"));
  PVal pv_n = pn_get(pv_p, pn_str("n"));
  while (pn_truthy(({ PVal _l4426 = pn_get(pv_p, pn_str("i")); PVal _r4426 = pv_n; pn_bool(pn_cmp(_l4426, _r4426) < 0); }))) {
    PVal pv_ch = pn_get(pv_s, pn_get(pv_p, pn_str("i")));
    if (pn_truthy(({ PVal _o4427 = ({ PVal _o4428 = ({ PVal _o4429 = ({ PVal _l4430 = pv_ch; PVal _r4430 = pn_str(" "); pn_bool(pn_eq(_l4430, _r4430)); }); pn_truthy(_o4429) ? _o4429 : (({ PVal _l4431 = pv_ch; PVal _r4431 = pn_str("\t"); pn_bool(pn_eq(_l4431, _r4431)); })); }); pn_truthy(_o4428) ? _o4428 : (({ PVal _l4432 = pv_ch; PVal _r4432 = pn_str("\r"); pn_bool(pn_eq(_l4432, _r4432)); })); }); pn_truthy(_o4427) ? _o4427 : (({ PVal _l4433 = pv_ch; PVal _r4433 = pn_str("\n"); pn_bool(pn_eq(_l4433, _r4433)); })); }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4434 = pn_get(pv_p, pn_str("i")); PVal _r4434 = pn_int(1LL); pn_add(_l4434, _r4434); }));
    } else {
      break;
    }
  }
  return pn_null();
}

static PVal pf_m14_mj_str(PVal pv_p) {
  PVal pv_s = pn_get(pv_p, pn_str("s"));
  PVal pv_n = pn_get(pv_p, pn_str("n"));
  pn_set(pv_p, pn_str("i"), ({ PVal _l4435 = pn_get(pv_p, pn_str("i")); PVal _r4435 = pn_int(1LL); pn_add(_l4435, _r4435); }));
  PVal pv_out = pn_str("");
  while (pn_truthy(({ PVal _l4436 = pn_get(pv_p, pn_str("i")); PVal _r4436 = pv_n; pn_bool(pn_cmp(_l4436, _r4436) < 0); }))) {
    PVal pv_ch = pn_get(pv_s, pn_get(pv_p, pn_str("i")));
    if (pn_truthy(({ PVal _a4437 = ({ PVal _l4438 = pv_ch; PVal _r4438 = pn_str("\\"); pn_bool(pn_eq(_l4438, _r4438)); }); pn_truthy(_a4437) ? (({ PVal _l4439 = ({ PVal _l4440 = pn_get(pv_p, pn_str("i")); PVal _r4440 = pn_int(1LL); pn_add(_l4440, _r4440); }); PVal _r4439 = pv_n; pn_bool(pn_cmp(_l4439, _r4439) < 0); })) : _a4437; }))) {
      PVal pv_nx = pn_get(pv_s, ({ PVal _l4441 = pn_get(pv_p, pn_str("i")); PVal _r4441 = pn_int(1LL); pn_add(_l4441, _r4441); }));
      if (pn_truthy(({ PVal _l4442 = pv_nx; PVal _r4442 = pn_str("n"); pn_bool(pn_eq(_l4442, _r4442)); }))) {
        pv_out = ({ PVal _l4443 = pv_out; PVal _r4443 = pn_str("\n"); pn_add(_l4443, _r4443); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4444 = pn_get(pv_p, pn_str("i")); PVal _r4444 = pn_int(2LL); pn_add(_l4444, _r4444); }));
        continue;
      }
      if (pn_truthy(({ PVal _l4445 = pv_nx; PVal _r4445 = pn_str("t"); pn_bool(pn_eq(_l4445, _r4445)); }))) {
        pv_out = ({ PVal _l4446 = pv_out; PVal _r4446 = pn_str("\t"); pn_add(_l4446, _r4446); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4447 = pn_get(pv_p, pn_str("i")); PVal _r4447 = pn_int(2LL); pn_add(_l4447, _r4447); }));
        continue;
      }
      if (pn_truthy(({ PVal _l4448 = pv_nx; PVal _r4448 = pn_str("r"); pn_bool(pn_eq(_l4448, _r4448)); }))) {
        pv_out = ({ PVal _l4449 = pv_out; PVal _r4449 = pn_str("\r"); pn_add(_l4449, _r4449); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4450 = pn_get(pv_p, pn_str("i")); PVal _r4450 = pn_int(2LL); pn_add(_l4450, _r4450); }));
        continue;
      }
      if (pn_truthy(({ PVal _l4451 = pv_nx; PVal _r4451 = pn_str("b"); pn_bool(pn_eq(_l4451, _r4451)); }))) {
        pv_out = ({ PVal _l4452 = pv_out; PVal _r4452 = pn_chr(pn_int(8LL)); pn_add(_l4452, _r4452); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4453 = pn_get(pv_p, pn_str("i")); PVal _r4453 = pn_int(2LL); pn_add(_l4453, _r4453); }));
        continue;
      }
      if (pn_truthy(({ PVal _l4454 = pv_nx; PVal _r4454 = pn_str("f"); pn_bool(pn_eq(_l4454, _r4454)); }))) {
        pv_out = ({ PVal _l4455 = pv_out; PVal _r4455 = pn_chr(pn_int(12LL)); pn_add(_l4455, _r4455); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4456 = pn_get(pv_p, pn_str("i")); PVal _r4456 = pn_int(2LL); pn_add(_l4456, _r4456); }));
        continue;
      }
      if (pn_truthy(({ PVal _a4457 = ({ PVal _l4458 = pv_nx; PVal _r4458 = pn_str("u"); pn_bool(pn_eq(_l4458, _r4458)); }); pn_truthy(_a4457) ? (({ PVal _l4459 = ({ PVal _l4460 = pn_get(pv_p, pn_str("i")); PVal _r4460 = pn_int(5LL); pn_add(_l4460, _r4460); }); PVal _r4459 = pv_n; pn_bool(pn_cmp(_l4459, _r4459) < 0); })) : _a4457; }))) {
        PVal pv_d0 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4461 = pn_get(pv_p, pn_str("i")); PVal _r4461 = pn_int(2LL); pn_add(_l4461, _r4461); })));
        PVal pv_d1 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4462 = pn_get(pv_p, pn_str("i")); PVal _r4462 = pn_int(3LL); pn_add(_l4462, _r4462); })));
        PVal pv_d2 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4463 = pn_get(pv_p, pn_str("i")); PVal _r4463 = pn_int(4LL); pn_add(_l4463, _r4463); })));
        PVal pv_d3 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4464 = pn_get(pv_p, pn_str("i")); PVal _r4464 = pn_int(5LL); pn_add(_l4464, _r4464); })));
        if (pn_truthy(({ PVal _a4465 = ({ PVal _a4466 = ({ PVal _a4467 = ({ PVal _l4468 = pv_d0; PVal _r4468 = pn_int(0LL); pn_bool(pn_cmp(_l4468, _r4468) >= 0); }); pn_truthy(_a4467) ? (({ PVal _l4469 = pv_d1; PVal _r4469 = pn_int(0LL); pn_bool(pn_cmp(_l4469, _r4469) >= 0); })) : _a4467; }); pn_truthy(_a4466) ? (({ PVal _l4470 = pv_d2; PVal _r4470 = pn_int(0LL); pn_bool(pn_cmp(_l4470, _r4470) >= 0); })) : _a4466; }); pn_truthy(_a4465) ? (({ PVal _l4471 = pv_d3; PVal _r4471 = pn_int(0LL); pn_bool(pn_cmp(_l4471, _r4471) >= 0); })) : _a4465; }))) {
          PVal pv_cp = ({ PVal _l4472 = ({ PVal _l4473 = ({ PVal _l4474 = ({ PVal _l4475 = pv_d0; PVal _r4475 = pn_int(4096LL); pn_mul(_l4475, _r4475); }); PVal _r4474 = ({ PVal _l4476 = pv_d1; PVal _r4476 = pn_int(256LL); pn_mul(_l4476, _r4476); }); pn_add(_l4474, _r4474); }); PVal _r4473 = ({ PVal _l4477 = pv_d2; PVal _r4477 = pn_int(16LL); pn_mul(_l4477, _r4477); }); pn_add(_l4473, _r4473); }); PVal _r4472 = pv_d3; pn_add(_l4472, _r4472); });
          pn_set(pv_p, pn_str("i"), ({ PVal _l4478 = pn_get(pv_p, pn_str("i")); PVal _r4478 = pn_int(6LL); pn_add(_l4478, _r4478); }));
          if (pn_truthy(({ PVal _a4479 = ({ PVal _a4480 = ({ PVal _a4481 = ({ PVal _a4482 = ({ PVal _l4483 = pv_cp; PVal _r4483 = pn_int(55296LL); pn_bool(pn_cmp(_l4483, _r4483) >= 0); }); pn_truthy(_a4482) ? (({ PVal _l4484 = pv_cp; PVal _r4484 = pn_int(56319LL); pn_bool(pn_cmp(_l4484, _r4484) <= 0); })) : _a4482; }); pn_truthy(_a4481) ? (({ PVal _l4485 = ({ PVal _l4486 = pn_get(pv_p, pn_str("i")); PVal _r4486 = pn_int(5LL); pn_add(_l4486, _r4486); }); PVal _r4485 = pv_n; pn_bool(pn_cmp(_l4485, _r4485) < 0); })) : _a4481; }); pn_truthy(_a4480) ? (({ PVal _l4487 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4487 = pn_str("\\"); pn_bool(pn_eq(_l4487, _r4487)); })) : _a4480; }); pn_truthy(_a4479) ? (({ PVal _l4488 = pn_get(pv_s, ({ PVal _l4489 = pn_get(pv_p, pn_str("i")); PVal _r4489 = pn_int(1LL); pn_add(_l4489, _r4489); })); PVal _r4488 = pn_str("u"); pn_bool(pn_eq(_l4488, _r4488)); })) : _a4479; }))) {
            PVal pv_e0 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4490 = pn_get(pv_p, pn_str("i")); PVal _r4490 = pn_int(2LL); pn_add(_l4490, _r4490); })));
            PVal pv_e1 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4491 = pn_get(pv_p, pn_str("i")); PVal _r4491 = pn_int(3LL); pn_add(_l4491, _r4491); })));
            PVal pv_e2 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4492 = pn_get(pv_p, pn_str("i")); PVal _r4492 = pn_int(4LL); pn_add(_l4492, _r4492); })));
            PVal pv_e3 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4493 = pn_get(pv_p, pn_str("i")); PVal _r4493 = pn_int(5LL); pn_add(_l4493, _r4493); })));
            if (pn_truthy(({ PVal _a4494 = ({ PVal _a4495 = ({ PVal _a4496 = ({ PVal _l4497 = pv_e0; PVal _r4497 = pn_int(0LL); pn_bool(pn_cmp(_l4497, _r4497) >= 0); }); pn_truthy(_a4496) ? (({ PVal _l4498 = pv_e1; PVal _r4498 = pn_int(0LL); pn_bool(pn_cmp(_l4498, _r4498) >= 0); })) : _a4496; }); pn_truthy(_a4495) ? (({ PVal _l4499 = pv_e2; PVal _r4499 = pn_int(0LL); pn_bool(pn_cmp(_l4499, _r4499) >= 0); })) : _a4495; }); pn_truthy(_a4494) ? (({ PVal _l4500 = pv_e3; PVal _r4500 = pn_int(0LL); pn_bool(pn_cmp(_l4500, _r4500) >= 0); })) : _a4494; }))) {
              PVal pv_low = ({ PVal _l4501 = ({ PVal _l4502 = ({ PVal _l4503 = ({ PVal _l4504 = pv_e0; PVal _r4504 = pn_int(4096LL); pn_mul(_l4504, _r4504); }); PVal _r4503 = ({ PVal _l4505 = pv_e1; PVal _r4505 = pn_int(256LL); pn_mul(_l4505, _r4505); }); pn_add(_l4503, _r4503); }); PVal _r4502 = ({ PVal _l4506 = pv_e2; PVal _r4506 = pn_int(16LL); pn_mul(_l4506, _r4506); }); pn_add(_l4502, _r4502); }); PVal _r4501 = pv_e3; pn_add(_l4501, _r4501); });
              if (pn_truthy(({ PVal _a4507 = ({ PVal _l4508 = pv_low; PVal _r4508 = pn_int(56320LL); pn_bool(pn_cmp(_l4508, _r4508) >= 0); }); pn_truthy(_a4507) ? (({ PVal _l4509 = pv_low; PVal _r4509 = pn_int(57343LL); pn_bool(pn_cmp(_l4509, _r4509) <= 0); })) : _a4507; }))) {
                pv_cp = ({ PVal _l4510 = ({ PVal _l4511 = pn_int(65536LL); PVal _r4511 = ({ PVal _l4512 = ({ PVal _l4513 = pv_cp; PVal _r4513 = pn_int(55296LL); pn_sub(_l4513, _r4513); }); PVal _r4512 = pn_int(1024LL); pn_mul(_l4512, _r4512); }); pn_add(_l4511, _r4511); }); PVal _r4510 = ({ PVal _l4514 = pv_low; PVal _r4514 = pn_int(56320LL); pn_sub(_l4514, _r4514); }); pn_add(_l4510, _r4510); });
                pn_set(pv_p, pn_str("i"), ({ PVal _l4515 = pn_get(pv_p, pn_str("i")); PVal _r4515 = pn_int(6LL); pn_add(_l4515, _r4515); }));
              }
            }
          }
          pv_out = ({ PVal _l4516 = pv_out; PVal _r4516 = pn_chr(pv_cp); pn_add(_l4516, _r4516); });
          continue;
        }
      }
      pv_out = ({ PVal _l4517 = pv_out; PVal _r4517 = pv_nx; pn_add(_l4517, _r4517); });
      pn_set(pv_p, pn_str("i"), ({ PVal _l4518 = pn_get(pv_p, pn_str("i")); PVal _r4518 = pn_int(2LL); pn_add(_l4518, _r4518); }));
      continue;
    }
    if (pn_truthy(({ PVal _l4519 = pv_ch; PVal _r4519 = pn_str("\""); pn_bool(pn_eq(_l4519, _r4519)); }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4520 = pn_get(pv_p, pn_str("i")); PVal _r4520 = pn_int(1LL); pn_add(_l4520, _r4520); }));
      return pv_out;
    }
    pv_out = ({ PVal _l4521 = pv_out; PVal _r4521 = pv_ch; pn_add(_l4521, _r4521); });
    pn_set(pv_p, pn_str("i"), ({ PVal _l4522 = pn_get(pv_p, pn_str("i")); PVal _r4522 = pn_int(1LL); pn_add(_l4522, _r4522); }));
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m14_mj_val(PVal pv_p) {
  (void)(pf_m14_mj_skip(pv_p));
  PVal pv_s = pn_get(pv_p, pn_str("s"));
  PVal pv_n = pn_get(pv_p, pn_str("n"));
  if (pn_truthy(({ PVal _l4523 = pn_get(pv_p, pn_str("i")); PVal _r4523 = pv_n; pn_bool(pn_cmp(_l4523, _r4523) >= 0); }))) {
    return pn_null();
  }
  PVal pv_ch = pn_get(pv_s, pn_get(pv_p, pn_str("i")));
  if (pn_truthy(({ PVal _l4524 = pv_ch; PVal _r4524 = pn_str("\""); pn_bool(pn_eq(_l4524, _r4524)); }))) {
    return pf_m14_mj_str(pv_p);
  }
  if (pn_truthy(({ PVal _l4525 = pv_ch; PVal _r4525 = pn_str("["); pn_bool(pn_eq(_l4525, _r4525)); }))) {
    pn_set(pv_p, pn_str("i"), ({ PVal _l4526 = pn_get(pv_p, pn_str("i")); PVal _r4526 = pn_int(1LL); pn_add(_l4526, _r4526); }));
    PVal pv_arr = pn_list_new();
    (void)(pf_m14_mj_skip(pv_p));
    if (pn_truthy(({ PVal _a4527 = ({ PVal _l4528 = pn_get(pv_p, pn_str("i")); PVal _r4528 = pv_n; pn_bool(pn_cmp(_l4528, _r4528) < 0); }); pn_truthy(_a4527) ? (({ PVal _l4529 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4529 = pn_str("]"); pn_bool(pn_eq(_l4529, _r4529)); })) : _a4527; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4530 = pn_get(pv_p, pn_str("i")); PVal _r4530 = pn_int(1LL); pn_add(_l4530, _r4530); }));
      return pv_arr;
    }
    while (pn_truthy(({ PVal _l4531 = pn_get(pv_p, pn_str("i")); PVal _r4531 = pv_n; pn_bool(pn_cmp(_l4531, _r4531) < 0); }))) {
      (void)(pn_list_push(pv_arr, pf_m14_mj_val(pv_p)));
      (void)(pf_m14_mj_skip(pv_p));
      if (pn_truthy(({ PVal _a4532 = ({ PVal _l4533 = pn_get(pv_p, pn_str("i")); PVal _r4533 = pv_n; pn_bool(pn_cmp(_l4533, _r4533) < 0); }); pn_truthy(_a4532) ? (({ PVal _l4534 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4534 = pn_str(","); pn_bool(pn_eq(_l4534, _r4534)); })) : _a4532; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4535 = pn_get(pv_p, pn_str("i")); PVal _r4535 = pn_int(1LL); pn_add(_l4535, _r4535); }));
        continue;
      }
      if (pn_truthy(({ PVal _a4536 = ({ PVal _l4537 = pn_get(pv_p, pn_str("i")); PVal _r4537 = pv_n; pn_bool(pn_cmp(_l4537, _r4537) < 0); }); pn_truthy(_a4536) ? (({ PVal _l4538 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4538 = pn_str("]"); pn_bool(pn_eq(_l4538, _r4538)); })) : _a4536; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4539 = pn_get(pv_p, pn_str("i")); PVal _r4539 = pn_int(1LL); pn_add(_l4539, _r4539); }));
        break;
      }
      break;
    }
    return pv_arr;
  }
  if (pn_truthy(({ PVal _l4540 = pv_ch; PVal _r4540 = pn_str("{"); pn_bool(pn_eq(_l4540, _r4540)); }))) {
    pn_set(pv_p, pn_str("i"), ({ PVal _l4541 = pn_get(pv_p, pn_str("i")); PVal _r4541 = pn_int(1LL); pn_add(_l4541, _r4541); }));
    PVal pv_obj = pn_dict_new();
    (void)(pf_m14_mj_skip(pv_p));
    if (pn_truthy(({ PVal _a4542 = ({ PVal _l4543 = pn_get(pv_p, pn_str("i")); PVal _r4543 = pv_n; pn_bool(pn_cmp(_l4543, _r4543) < 0); }); pn_truthy(_a4542) ? (({ PVal _l4544 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4544 = pn_str("}"); pn_bool(pn_eq(_l4544, _r4544)); })) : _a4542; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4545 = pn_get(pv_p, pn_str("i")); PVal _r4545 = pn_int(1LL); pn_add(_l4545, _r4545); }));
      return pv_obj;
    }
    while (pn_truthy(({ PVal _l4546 = pn_get(pv_p, pn_str("i")); PVal _r4546 = pv_n; pn_bool(pn_cmp(_l4546, _r4546) < 0); }))) {
      (void)(pf_m14_mj_skip(pv_p));
      PVal pv_k = pf_m14_mj_str(pv_p);
      (void)(pf_m14_mj_skip(pv_p));
      if (pn_truthy(({ PVal _a4547 = ({ PVal _l4548 = pn_get(pv_p, pn_str("i")); PVal _r4548 = pv_n; pn_bool(pn_cmp(_l4548, _r4548) < 0); }); pn_truthy(_a4547) ? (({ PVal _l4549 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4549 = pn_str(":"); pn_bool(pn_eq(_l4549, _r4549)); })) : _a4547; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4550 = pn_get(pv_p, pn_str("i")); PVal _r4550 = pn_int(1LL); pn_add(_l4550, _r4550); }));
      }
      pn_set(pv_obj, pv_k, pf_m14_mj_val(pv_p));
      (void)(pf_m14_mj_skip(pv_p));
      if (pn_truthy(({ PVal _a4551 = ({ PVal _l4552 = pn_get(pv_p, pn_str("i")); PVal _r4552 = pv_n; pn_bool(pn_cmp(_l4552, _r4552) < 0); }); pn_truthy(_a4551) ? (({ PVal _l4553 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4553 = pn_str(","); pn_bool(pn_eq(_l4553, _r4553)); })) : _a4551; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4554 = pn_get(pv_p, pn_str("i")); PVal _r4554 = pn_int(1LL); pn_add(_l4554, _r4554); }));
        continue;
      }
      if (pn_truthy(({ PVal _a4555 = ({ PVal _l4556 = pn_get(pv_p, pn_str("i")); PVal _r4556 = pv_n; pn_bool(pn_cmp(_l4556, _r4556) < 0); }); pn_truthy(_a4555) ? (({ PVal _l4557 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4557 = pn_str("}"); pn_bool(pn_eq(_l4557, _r4557)); })) : _a4555; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4558 = pn_get(pv_p, pn_str("i")); PVal _r4558 = pn_int(1LL); pn_add(_l4558, _r4558); }));
        break;
      }
      break;
    }
    return pv_obj;
  }
  if (pn_truthy(({ PVal _l4559 = pv_ch; PVal _r4559 = pn_str("t"); pn_bool(pn_eq(_l4559, _r4559)); }))) {
    if (pn_truthy(({ PVal _a4560 = ({ PVal _l4561 = ({ PVal _l4562 = pn_get(pv_p, pn_str("i")); PVal _r4562 = pn_int(4LL); pn_add(_l4562, _r4562); }); PVal _r4561 = pv_n; pn_bool(pn_cmp(_l4561, _r4561) <= 0); }); pn_truthy(_a4560) ? (({ PVal _l4563 = pn_substring(pv_s, pn_get(pv_p, pn_str("i")), ({ PVal _l4564 = pn_get(pv_p, pn_str("i")); PVal _r4564 = pn_int(4LL); pn_add(_l4564, _r4564); })); PVal _r4563 = pn_str("true"); pn_bool(pn_eq(_l4563, _r4563)); })) : _a4560; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4565 = pn_get(pv_p, pn_str("i")); PVal _r4565 = pn_int(4LL); pn_add(_l4565, _r4565); }));
      return pn_bool(1);
    }
    pn_throw_val(pn_str("invalid JSON literal"));
  }
  if (pn_truthy(({ PVal _l4566 = pv_ch; PVal _r4566 = pn_str("f"); pn_bool(pn_eq(_l4566, _r4566)); }))) {
    if (pn_truthy(({ PVal _a4567 = ({ PVal _l4568 = ({ PVal _l4569 = pn_get(pv_p, pn_str("i")); PVal _r4569 = pn_int(5LL); pn_add(_l4569, _r4569); }); PVal _r4568 = pv_n; pn_bool(pn_cmp(_l4568, _r4568) <= 0); }); pn_truthy(_a4567) ? (({ PVal _l4570 = pn_substring(pv_s, pn_get(pv_p, pn_str("i")), ({ PVal _l4571 = pn_get(pv_p, pn_str("i")); PVal _r4571 = pn_int(5LL); pn_add(_l4571, _r4571); })); PVal _r4570 = pn_str("false"); pn_bool(pn_eq(_l4570, _r4570)); })) : _a4567; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4572 = pn_get(pv_p, pn_str("i")); PVal _r4572 = pn_int(5LL); pn_add(_l4572, _r4572); }));
      return pn_bool(0);
    }
    pn_throw_val(pn_str("invalid JSON literal"));
  }
  if (pn_truthy(({ PVal _l4573 = pv_ch; PVal _r4573 = pn_str("n"); pn_bool(pn_eq(_l4573, _r4573)); }))) {
    if (pn_truthy(({ PVal _a4574 = ({ PVal _l4575 = ({ PVal _l4576 = pn_get(pv_p, pn_str("i")); PVal _r4576 = pn_int(4LL); pn_add(_l4576, _r4576); }); PVal _r4575 = pv_n; pn_bool(pn_cmp(_l4575, _r4575) <= 0); }); pn_truthy(_a4574) ? (({ PVal _l4577 = pn_substring(pv_s, pn_get(pv_p, pn_str("i")), ({ PVal _l4578 = pn_get(pv_p, pn_str("i")); PVal _r4578 = pn_int(4LL); pn_add(_l4578, _r4578); })); PVal _r4577 = pn_str("null"); pn_bool(pn_eq(_l4577, _r4577)); })) : _a4574; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4579 = pn_get(pv_p, pn_str("i")); PVal _r4579 = pn_int(4LL); pn_add(_l4579, _r4579); }));
      return pn_null();
    }
    pn_throw_val(pn_str("invalid JSON literal"));
  }
  PVal pv_start = pn_get(pv_p, pn_str("i"));
  if (pn_truthy(({ PVal _l4580 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4580 = pn_str("-"); pn_bool(pn_eq(_l4580, _r4580)); }))) {
    pn_set(pv_p, pn_str("i"), ({ PVal _l4581 = pn_get(pv_p, pn_str("i")); PVal _r4581 = pn_int(1LL); pn_add(_l4581, _r4581); }));
  }
  PVal pv_is_float = pn_bool(0);
  while (pn_truthy(({ PVal _l4582 = pn_get(pv_p, pn_str("i")); PVal _r4582 = pv_n; pn_bool(pn_cmp(_l4582, _r4582) < 0); }))) {
    PVal pv_c = pn_ord(pn_get(pv_s, pn_get(pv_p, pn_str("i"))));
    if (pn_truthy(({ PVal _a4583 = ({ PVal _l4584 = pv_c; PVal _r4584 = pn_int(48LL); pn_bool(pn_cmp(_l4584, _r4584) >= 0); }); pn_truthy(_a4583) ? (({ PVal _l4585 = pv_c; PVal _r4585 = pn_int(57LL); pn_bool(pn_cmp(_l4585, _r4585) <= 0); })) : _a4583; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4586 = pn_get(pv_p, pn_str("i")); PVal _r4586 = pn_int(1LL); pn_add(_l4586, _r4586); }));
    } else {
      break;
    }
  }
  if (pn_truthy(({ PVal _a4587 = ({ PVal _l4588 = pn_get(pv_p, pn_str("i")); PVal _r4588 = pv_n; pn_bool(pn_cmp(_l4588, _r4588) < 0); }); pn_truthy(_a4587) ? (({ PVal _l4589 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4589 = pn_str("."); pn_bool(pn_eq(_l4589, _r4589)); })) : _a4587; }))) {
    pv_is_float = pn_bool(1);
    pn_set(pv_p, pn_str("i"), ({ PVal _l4590 = pn_get(pv_p, pn_str("i")); PVal _r4590 = pn_int(1LL); pn_add(_l4590, _r4590); }));
    while (pn_truthy(({ PVal _l4591 = pn_get(pv_p, pn_str("i")); PVal _r4591 = pv_n; pn_bool(pn_cmp(_l4591, _r4591) < 0); }))) {
      PVal pv_c = pn_ord(pn_get(pv_s, pn_get(pv_p, pn_str("i"))));
      if (pn_truthy(({ PVal _a4592 = ({ PVal _l4593 = pv_c; PVal _r4593 = pn_int(48LL); pn_bool(pn_cmp(_l4593, _r4593) >= 0); }); pn_truthy(_a4592) ? (({ PVal _l4594 = pv_c; PVal _r4594 = pn_int(57LL); pn_bool(pn_cmp(_l4594, _r4594) <= 0); })) : _a4592; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4595 = pn_get(pv_p, pn_str("i")); PVal _r4595 = pn_int(1LL); pn_add(_l4595, _r4595); }));
      } else {
        break;
      }
    }
  }
  if (pn_truthy(({ PVal _a4596 = ({ PVal _l4597 = pn_get(pv_p, pn_str("i")); PVal _r4597 = pv_n; pn_bool(pn_cmp(_l4597, _r4597) < 0); }); pn_truthy(_a4596) ? (({ PVal _o4598 = ({ PVal _l4599 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4599 = pn_str("e"); pn_bool(pn_eq(_l4599, _r4599)); }); pn_truthy(_o4598) ? _o4598 : (({ PVal _l4600 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4600 = pn_str("E"); pn_bool(pn_eq(_l4600, _r4600)); })); })) : _a4596; }))) {
    pv_is_float = pn_bool(1);
    pn_set(pv_p, pn_str("i"), ({ PVal _l4601 = pn_get(pv_p, pn_str("i")); PVal _r4601 = pn_int(1LL); pn_add(_l4601, _r4601); }));
    if (pn_truthy(({ PVal _a4602 = ({ PVal _l4603 = pn_get(pv_p, pn_str("i")); PVal _r4603 = pv_n; pn_bool(pn_cmp(_l4603, _r4603) < 0); }); pn_truthy(_a4602) ? (({ PVal _o4604 = ({ PVal _l4605 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4605 = pn_str("+"); pn_bool(pn_eq(_l4605, _r4605)); }); pn_truthy(_o4604) ? _o4604 : (({ PVal _l4606 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4606 = pn_str("-"); pn_bool(pn_eq(_l4606, _r4606)); })); })) : _a4602; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4607 = pn_get(pv_p, pn_str("i")); PVal _r4607 = pn_int(1LL); pn_add(_l4607, _r4607); }));
    }
    while (pn_truthy(({ PVal _l4608 = pn_get(pv_p, pn_str("i")); PVal _r4608 = pv_n; pn_bool(pn_cmp(_l4608, _r4608) < 0); }))) {
      PVal pv_c = pn_ord(pn_get(pv_s, pn_get(pv_p, pn_str("i"))));
      if (pn_truthy(({ PVal _a4609 = ({ PVal _l4610 = pv_c; PVal _r4610 = pn_int(48LL); pn_bool(pn_cmp(_l4610, _r4610) >= 0); }); pn_truthy(_a4609) ? (({ PVal _l4611 = pv_c; PVal _r4611 = pn_int(57LL); pn_bool(pn_cmp(_l4611, _r4611) <= 0); })) : _a4609; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4612 = pn_get(pv_p, pn_str("i")); PVal _r4612 = pn_int(1LL); pn_add(_l4612, _r4612); }));
      } else {
        break;
      }
    }
  }
  PVal pv_raw_num = pn_substring(pv_s, pv_start, pn_get(pv_p, pn_str("i")));
  if (pn_truthy(({ PVal _o4613 = ({ PVal _l4614 = pn_len(pv_raw_num); PVal _r4614 = pn_int(0LL); pn_bool(pn_eq(_l4614, _r4614)); }); pn_truthy(_o4613) ? _o4613 : (({ PVal _l4615 = pv_raw_num; PVal _r4615 = pn_str("-"); pn_bool(pn_eq(_l4615, _r4615)); })); }))) {
    pn_throw_val(pn_str("invalid JSON number"));
  }
  if (pn_truthy(pv_is_float)) {
    return pn_to_float(pv_raw_num);
  }
  return pn_to_int(pv_raw_num);
  return pn_null();
}

static PVal pf_m14_mj_parse(PVal pv_text) {
  return pf_m14_mj_val(({ PVal _d4616 = pn_dict_new(); pn_dict_set(_d4616, pn_str("s"), pv_text); pn_dict_set(_d4616, pn_str("n"), pn_len(pv_text)); pn_dict_set(_d4616, pn_str("i"), pn_int(0LL)); _d4616; }));
  return pn_null();
}

static PVal pf_m14_mcp_ok(PVal pv_id, PVal pv_result) {
  return pf_m14_mj_dump(({ PVal _d4617 = pn_dict_new(); pn_dict_set(_d4617, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4617, pn_str("id"), pv_id); pn_dict_set(_d4617, pn_str("result"), pv_result); _d4617; }));
  return pn_null();
}

static PVal pf_m14_mcp_err(PVal pv_id, PVal pv_code, PVal pv_message) {
  return pf_m14_mj_dump(({ PVal _d4618 = pn_dict_new(); pn_dict_set(_d4618, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4618, pn_str("id"), pv_id); pn_dict_set(_d4618, pn_str("error"), ({ PVal _d4619 = pn_dict_new(); pn_dict_set(_d4619, pn_str("code"), pv_code); pn_dict_set(_d4619, pn_str("message"), pv_message); _d4619; })); _d4618; }));
  return pn_null();
}

static PVal pf_m14_mcp_text_result(PVal pv_id, PVal pv_text, PVal pv_is_err) {
  return pf_m14_mcp_ok(pv_id, ({ PVal _d4620 = pn_dict_new(); pn_dict_set(_d4620, pn_str("content"), ({ PVal _l4621 = pn_list_new(); pn_list_push(_l4621, ({ PVal _d4622 = pn_dict_new(); pn_dict_set(_d4622, pn_str("type"), pn_str("text")); pn_dict_set(_d4622, pn_str("text"), pv_text); _d4622; })); _l4621; })); pn_dict_set(_d4620, pn_str("isError"), pv_is_err); _d4620; }));
  return pn_null();
}

static PVal pf_m14_mcp_tools_list(void) {
  return ({ PVal _l4623 = pn_list_new(); pn_list_push(_l4623, ({ PVal _d4624 = pn_dict_new(); pn_dict_set(_d4624, pn_str("name"), pn_str("pano_check")); pn_dict_set(_d4624, pn_str("description"), pn_str("Fast pre-compile static check of Pano source code")); pn_dict_set(_d4624, pn_str("inputSchema"), ({ PVal _d4625 = pn_dict_new(); pn_dict_set(_d4625, pn_str("type"), pn_str("object")); pn_dict_set(_d4625, pn_str("properties"), ({ PVal _d4626 = pn_dict_new(); pn_dict_set(_d4626, pn_str("source"), ({ PVal _d4627 = pn_dict_new(); pn_dict_set(_d4627, pn_str("type"), pn_str("string")); _d4627; })); _d4626; })); pn_dict_set(_d4625, pn_str("required"), ({ PVal _l4628 = pn_list_new(); pn_list_push(_l4628, pn_str("source")); _l4628; })); _d4625; })); _d4624; })); pn_list_push(_l4623, ({ PVal _d4629 = pn_dict_new(); pn_dict_set(_d4629, pn_str("name"), pn_str("pano_ast")); pn_dict_set(_d4629, pn_str("description"), pn_str("Summarize the AST of Pano source code")); pn_dict_set(_d4629, pn_str("inputSchema"), ({ PVal _d4630 = pn_dict_new(); pn_dict_set(_d4630, pn_str("type"), pn_str("object")); pn_dict_set(_d4630, pn_str("properties"), ({ PVal _d4631 = pn_dict_new(); pn_dict_set(_d4631, pn_str("source"), ({ PVal _d4632 = pn_dict_new(); pn_dict_set(_d4632, pn_str("type"), pn_str("string")); _d4632; })); _d4631; })); pn_dict_set(_d4630, pn_str("required"), ({ PVal _l4633 = pn_list_new(); pn_list_push(_l4633, pn_str("source")); _l4633; })); _d4630; })); _d4629; })); pn_list_push(_l4623, ({ PVal _d4634 = pn_dict_new(); pn_dict_set(_d4634, pn_str("name"), pn_str("pano_fmt")); pn_dict_set(_d4634, pn_str("description"), pn_str("Format Pano source code idempotently")); pn_dict_set(_d4634, pn_str("inputSchema"), ({ PVal _d4635 = pn_dict_new(); pn_dict_set(_d4635, pn_str("type"), pn_str("object")); pn_dict_set(_d4635, pn_str("properties"), ({ PVal _d4636 = pn_dict_new(); pn_dict_set(_d4636, pn_str("source"), ({ PVal _d4637 = pn_dict_new(); pn_dict_set(_d4637, pn_str("type"), pn_str("string")); _d4637; })); _d4636; })); pn_dict_set(_d4635, pn_str("required"), ({ PVal _l4638 = pn_list_new(); pn_list_push(_l4638, pn_str("source")); _l4638; })); _d4635; })); _d4634; })); pn_list_push(_l4623, ({ PVal _d4639 = pn_dict_new(); pn_dict_set(_d4639, pn_str("name"), pn_str("pano_doc")); pn_dict_set(_d4639, pn_str("description"), pn_str("List exported functions and constants from Pano source code")); pn_dict_set(_d4639, pn_str("inputSchema"), ({ PVal _d4640 = pn_dict_new(); pn_dict_set(_d4640, pn_str("type"), pn_str("object")); pn_dict_set(_d4640, pn_str("properties"), ({ PVal _d4641 = pn_dict_new(); pn_dict_set(_d4641, pn_str("source"), ({ PVal _d4642 = pn_dict_new(); pn_dict_set(_d4642, pn_str("type"), pn_str("string")); _d4642; })); _d4641; })); pn_dict_set(_d4640, pn_str("required"), ({ PVal _l4643 = pn_list_new(); pn_list_push(_l4643, pn_str("source")); _l4643; })); _d4640; })); _d4639; })); pn_list_push(_l4623, ({ PVal _d4644 = pn_dict_new(); pn_dict_set(_d4644, pn_str("name"), pn_str("pano_version")); pn_dict_set(_d4644, pn_str("description"), pn_str("Return Pano compiler version")); pn_dict_set(_d4644, pn_str("inputSchema"), ({ PVal _d4645 = pn_dict_new(); pn_dict_set(_d4645, pn_str("type"), pn_str("object")); pn_dict_set(_d4645, pn_str("properties"), pn_dict_new()); _d4645; })); _d4644; })); _l4623; });
  return pn_null();
}

static PVal pf_m14_mcp_handle_tool(PVal pv_id, PVal pv_name, PVal pv_tool_args, PVal pv_version) {
  if (pn_truthy(({ PVal _l4646 = pv_name; PVal _r4646 = pn_str("pano_version"); pn_bool(pn_eq(_l4646, _r4646)); }))) {
    return pf_m14_mcp_text_result(pv_id, ({ PVal _l4647 = ({ PVal _l4648 = pn_str("pano "); PVal _r4648 = pv_version; pn_add(_l4648, _r4648); }); PVal _r4647 = pn_str(" (Stage-2 self-hosted)"); pn_add(_l4647, _r4647); }), pn_bool(0));
  }
  if (pn_truthy(({ PVal _o4649 = ({ PVal _l4650 = pn_type_of(pv_tool_args); PVal _r4650 = pn_str("dict"); pn_bool(!pn_eq(_l4650, _r4650)); }); pn_truthy(_o4649) ? _o4649 : (pn_bool(!pn_truthy(pn_dict_has(pv_tool_args, pn_str("source"))))); }))) {
    return pf_m14_mcp_err(pv_id, pn_neg(pn_int(32602LL)), pn_str("missing required 'source' argument"));
  }
  PVal pv_src = pn_to_str(pn_get(pv_tool_args, pn_str("source")));
  if (pn_truthy(({ PVal _l4651 = pv_name; PVal _r4651 = pn_str("pano_fmt"); pn_bool(pn_eq(_l4651, _r4651)); }))) {
    return pf_m14_mcp_text_result(pv_id, pf_m13_format_source(pv_src), pn_bool(0));
  }
  if (pn_truthy(({ PVal _l4652 = pv_name; PVal _r4652 = pn_str("pano_doc"); pn_bool(pn_eq(_l4652, _r4652)); }))) {
    PVal pv_lines = pn_split(pv_src, pn_str("\n"));
    PVal pv_out = pn_list_new();
    PVal pv_li = pn_int(0LL);
    while (pn_truthy(({ PVal _l4653 = pv_li; PVal _r4653 = pn_len(pv_lines); pn_bool(pn_cmp(_l4653, _r4653) < 0); }))) {
      PVal pv_tr = pn_trim(pn_get(pv_lines, pv_li));
      if (pn_truthy(({ PVal _o4654 = pn_starts_with(pv_tr, pn_str("export fn ")); pn_truthy(_o4654) ? _o4654 : (pn_starts_with(pv_tr, pn_str("export let "))); }))) {
        PVal pv_sig = pv_tr;
        PVal pv_brace = pn_index_of(pv_sig, pn_str("{"));
        if (pn_truthy(({ PVal _l4655 = pv_brace; PVal _r4655 = pn_int(0LL); pn_bool(pn_cmp(_l4655, _r4655) > 0); }))) {
          pv_sig = pn_trim(pn_substring(pv_sig, pn_int(0LL), pv_brace));
        }
        (void)(pn_list_push(pv_out, pv_sig));
      }
      pv_li = ({ PVal _l4656 = pv_li; PVal _r4656 = pn_int(1LL); pn_add(_l4656, _r4656); });
    }
    return pf_m14_mcp_text_result(pv_id, pn_join(pv_out, pn_str("\n")), pn_bool(0));
  }
  PVal pv_t0 = pn_now();
  PVal pv_ctx = pf_m1_make_context(pn_str("<mcp>"), pv_src);
  PVal pv_toks = pf_m2_tokenize(pv_ctx);
  PVal pv_prog = pf_m4_parse(pv_ctx, pv_toks);
  if (pn_truthy(({ PVal _l4657 = pv_name; PVal _r4657 = pn_str("pano_ast"); pn_bool(pn_eq(_l4657, _r4657)); }))) {
    return pf_m14_mcp_text_result(pv_id, pf_m5_summarize_program(pv_prog), ({ PVal _l4658 = pn_get(pv_ctx, pn_str("errors")); PVal _r4658 = pn_int(0LL); pn_bool(pn_cmp(_l4658, _r4658) > 0); }));
  }
  if (pn_truthy(({ PVal _l4659 = pv_name; PVal _r4659 = pn_str("pano_check"); pn_bool(pn_eq(_l4659, _r4659)); }))) {
    (void)(pf_m6_check(pv_ctx, pv_prog));
    PVal pv_ms = ({ PVal _l4660 = ({ PVal _l4661 = pn_now(); PVal _r4661 = pv_t0; pn_sub(_l4661, _r4661); }); PVal _r4660 = pn_float(1000.0); pn_mul(_l4660, _r4660); });
    return pf_m14_mcp_text_result(pv_id, pf_m1_format_json(pv_ctx, pv_ms), ({ PVal _l4662 = pn_get(pv_ctx, pn_str("errors")); PVal _r4662 = pn_int(0LL); pn_bool(pn_cmp(_l4662, _r4662) > 0); }));
  }
  return pf_m14_mcp_err(pv_id, pn_neg(pn_int(32601LL)), ({ PVal _l4663 = pn_str("unknown tool: "); PVal _r4663 = pv_name; pn_add(_l4663, _r4663); }));
  return pn_null();
}

static PVal pf_m14_run_mcp_server(PVal pv_version) {
  while (pn_truthy(pn_bool(1))) {
    PVal pv_line = pn_stdin_line();
    if (pn_truthy(({ PVal _l4664 = pv_line; PVal _r4664 = pn_null(); pn_bool(pn_eq(_l4664, _r4664)); }))) {
      break;
    }
    PVal pv_trimmed = pn_trim(pv_line);
    if (pn_truthy(({ PVal _l4665 = pn_len(pv_trimmed); PVal _r4665 = pn_int(0LL); pn_bool(pn_eq(_l4665, _r4665)); }))) {
      continue;
    }
    PVal pv_req = pn_null();
    { jmp_buf _jb4666; pn_try_stack[pn_try_top++] = &_jb4666; if (setjmp(_jb4666) == 0) {
      pv_req = pf_m14_mj_parse(pv_trimmed);
      pn_try_top--;
    } else {
      PVal pv_e = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;
      (void)(pn_print((PVal[]){pf_m14_mcp_err(pn_null(), pn_neg(pn_int(32700LL)), pn_str("parse error"))}, 1));
      continue;
    } }
    if (pn_truthy(({ PVal _o4667 = ({ PVal _l4668 = pn_type_of(pv_req); PVal _r4668 = pn_str("dict"); pn_bool(!pn_eq(_l4668, _r4668)); }); pn_truthy(_o4667) ? _o4667 : (pn_bool(!pn_truthy(pn_dict_has(pv_req, pn_str("method"))))); }))) {
      (void)(pn_print((PVal[]){pf_m14_mcp_err(pn_null(), pn_neg(pn_int(32600LL)), pn_str("invalid request"))}, 1));
      continue;
    }
    PVal pv_method = pn_get(pv_req, pn_str("method"));
    PVal pv_id = pn_null();
    if (pn_truthy(pn_dict_has(pv_req, pn_str("id")))) {
      pv_id = pn_get(pv_req, pn_str("id"));
    }
    if (pn_truthy(({ PVal _l4669 = pv_method; PVal _r4669 = pn_str("notifications/initialized"); pn_bool(pn_eq(_l4669, _r4669)); }))) {
      continue;
    }
    if (pn_truthy(({ PVal _l4670 = pv_method; PVal _r4670 = pn_str("initialize"); pn_bool(pn_eq(_l4670, _r4670)); }))) {
      (void)(pn_print((PVal[]){pf_m14_mcp_ok(pv_id, ({ PVal _d4671 = pn_dict_new(); pn_dict_set(_d4671, pn_str("protocolVersion"), pn_str("2024-11-05")); pn_dict_set(_d4671, pn_str("capabilities"), ({ PVal _d4672 = pn_dict_new(); pn_dict_set(_d4672, pn_str("tools"), pn_dict_new()); _d4672; })); pn_dict_set(_d4671, pn_str("serverInfo"), ({ PVal _d4673 = pn_dict_new(); pn_dict_set(_d4673, pn_str("name"), pn_str("pano-mcp")); pn_dict_set(_d4673, pn_str("version"), pv_version); _d4673; })); _d4671; }))}, 1));
      continue;
    }
    if (pn_truthy(({ PVal _l4674 = pv_method; PVal _r4674 = pn_str("tools/list"); pn_bool(pn_eq(_l4674, _r4674)); }))) {
      (void)(pn_print((PVal[]){pf_m14_mcp_ok(pv_id, ({ PVal _d4675 = pn_dict_new(); pn_dict_set(_d4675, pn_str("tools"), pf_m14_mcp_tools_list()); _d4675; }))}, 1));
      continue;
    }
    if (pn_truthy(({ PVal _l4676 = pv_method; PVal _r4676 = pn_str("tools/call"); pn_bool(pn_eq(_l4676, _r4676)); }))) {
      PVal pv_params = pn_get(pv_req, pn_str("params"));
      PVal pv_tname = pn_get(pv_params, pn_str("name"));
      PVal pv_targs = pn_dict_new();
      if (pn_truthy(pn_dict_has(pv_params, pn_str("arguments")))) {
        pv_targs = pn_get(pv_params, pn_str("arguments"));
      }
      (void)(pn_print((PVal[]){pf_m14_mcp_handle_tool(pv_id, pv_tname, pv_targs, pv_version)}, 1));
      continue;
    }
    (void)(pn_print((PVal[]){pf_m14_mcp_err(pv_id, pn_neg(pn_int(32601LL)), ({ PVal _l4677 = pn_str("method not found: "); PVal _r4677 = pn_to_str(pv_method); pn_add(_l4677, _r4677); }))}, 1));
  }
  return pn_null();
}

static PVal pf_m15_lsp_send(PVal pv_msg, PVal pv_framed) {
  PVal pv_body = pf_m14_mj_dump(pv_msg);
  if (pn_truthy(pv_framed)) {
    (void)(pn_stdout_raw(({ PVal _l4678 = ({ PVal _l4679 = ({ PVal _l4680 = pn_str("Content-Length: "); PVal _r4680 = pn_to_str(pn_len(pn_utf8_bytes(pv_body))); pn_add(_l4680, _r4680); }); PVal _r4679 = pn_str("\r\n\r\n"); pn_add(_l4679, _r4679); }); PVal _r4678 = pv_body; pn_add(_l4678, _r4678); })));
  } else {
    (void)(pn_print((PVal[]){pv_body}, 1));
  }
  return pn_null();
}

static PVal pf_m15_lsp_reply(PVal pv_id, PVal pv_result, PVal pv_framed) {
  (void)(pf_m15_lsp_send(({ PVal _d4681 = pn_dict_new(); pn_dict_set(_d4681, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4681, pn_str("id"), pv_id); pn_dict_set(_d4681, pn_str("result"), pv_result); _d4681; }), pv_framed));
  return pn_null();
}

static PVal pf_m15_lsp_error(PVal pv_id, PVal pv_code, PVal pv_message, PVal pv_framed) {
  (void)(pf_m15_lsp_send(({ PVal _d4682 = pn_dict_new(); pn_dict_set(_d4682, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4682, pn_str("id"), pv_id); pn_dict_set(_d4682, pn_str("error"), ({ PVal _d4683 = pn_dict_new(); pn_dict_set(_d4683, pn_str("code"), pv_code); pn_dict_set(_d4683, pn_str("message"), pv_message); _d4683; })); _d4682; }), pv_framed));
  return pn_null();
}

static PVal pf_m15_lsp_uri_to_path(PVal pv_uri) {
  if (pn_truthy(pn_starts_with(pv_uri, pn_str("file://")))) {
    return pn_substring(pv_uri, pn_int(7LL), pn_len(pv_uri));
  }
  return pv_uri;
  return pn_null();
}

static PVal pf_m15_lsp_publish_diagnostics(PVal pv_uri, PVal pv_source, PVal pv_framed) {
  PVal pv_ctx = pf_m1_make_context(pv_uri, pv_source);
  PVal pv_toks = pf_m2_tokenize(pv_ctx);
  PVal pv_prog = pf_m4_parse(pv_ctx, pv_toks);
  (void)(pf_m6_check(pv_ctx, pv_prog));
  PVal pv_diags = pn_list_new();
  PVal pv_items = pn_get(pv_ctx, pn_str("items"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4684 = pv_i; PVal _r4684 = pn_len(pv_items); pn_bool(pn_cmp(_l4684, _r4684) < 0); }))) {
    PVal pv_d = pn_get(pv_items, pv_i);
    PVal pv_line0 = ({ PVal _l4685 = pn_get(pv_d, pn_str("line")); PVal _r4685 = pn_int(1LL); pn_sub(_l4685, _r4685); });
    PVal pv_col0 = ({ PVal _l4686 = pn_get(pv_d, pn_str("col")); PVal _r4686 = pn_int(1LL); pn_sub(_l4686, _r4686); });
    if (pn_truthy(({ PVal _l4687 = pv_line0; PVal _r4687 = pn_int(0LL); pn_bool(pn_cmp(_l4687, _r4687) < 0); }))) {
      pv_line0 = pn_int(0LL);
    }
    if (pn_truthy(({ PVal _l4688 = pv_col0; PVal _r4688 = pn_int(0LL); pn_bool(pn_cmp(_l4688, _r4688) < 0); }))) {
      pv_col0 = pn_int(0LL);
    }
    PVal pv_sev = pn_int(1LL);
    if (pn_truthy(({ PVal _l4689 = pn_get(pv_d, pn_str("severity")); PVal _r4689 = pn_str("warning"); pn_bool(pn_eq(_l4689, _r4689)); }))) {
      pv_sev = pn_int(2LL);
    }
    PVal pv_message = pn_get(pv_d, pn_str("message"));
    if (pn_truthy(({ PVal _l4690 = pn_len(pn_get(pv_d, pn_str("help"))); PVal _r4690 = pn_int(0LL); pn_bool(pn_cmp(_l4690, _r4690) > 0); }))) {
      pv_message = ({ PVal _l4691 = ({ PVal _l4692 = ({ PVal _l4693 = pv_message; PVal _r4693 = pn_str(" (help: "); pn_add(_l4693, _r4693); }); PVal _r4692 = pn_get(pv_d, pn_str("help")); pn_add(_l4692, _r4692); }); PVal _r4691 = pn_str(")"); pn_add(_l4691, _r4691); });
    }
    (void)(pn_list_push(pv_diags, ({ PVal _d4694 = pn_dict_new(); pn_dict_set(_d4694, pn_str("range"), ({ PVal _d4695 = pn_dict_new(); pn_dict_set(_d4695, pn_str("start"), ({ PVal _d4696 = pn_dict_new(); pn_dict_set(_d4696, pn_str("line"), pv_line0); pn_dict_set(_d4696, pn_str("character"), pv_col0); _d4696; })); pn_dict_set(_d4695, pn_str("end"), ({ PVal _d4697 = pn_dict_new(); pn_dict_set(_d4697, pn_str("line"), pv_line0); pn_dict_set(_d4697, pn_str("character"), ({ PVal _l4698 = pv_col0; PVal _r4698 = pn_int(1LL); pn_add(_l4698, _r4698); })); _d4697; })); _d4695; })); pn_dict_set(_d4694, pn_str("severity"), pv_sev); pn_dict_set(_d4694, pn_str("code"), pn_get(pv_d, pn_str("code"))); pn_dict_set(_d4694, pn_str("source"), pn_str("pano")); pn_dict_set(_d4694, pn_str("message"), pv_message); _d4694; })));
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  (void)(pf_m15_lsp_send(({ PVal _d4699 = pn_dict_new(); pn_dict_set(_d4699, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4699, pn_str("method"), pn_str("textDocument/publishDiagnostics")); pn_dict_set(_d4699, pn_str("params"), ({ PVal _d4700 = pn_dict_new(); pn_dict_set(_d4700, pn_str("uri"), pv_uri); pn_dict_set(_d4700, pn_str("diagnostics"), pv_diags); _d4700; })); _d4699; }), pv_framed));
  return pn_null();
}

static PVal pf_m15_lsp_word_at(PVal pv_source, PVal pv_line0, PVal pv_col0) {
  PVal pv_lines = pn_split(pv_source, pn_str("\n"));
  if (pn_truthy(({ PVal _o4701 = ({ PVal _l4702 = pv_line0; PVal _r4702 = pn_int(0LL); pn_bool(pn_cmp(_l4702, _r4702) < 0); }); pn_truthy(_o4701) ? _o4701 : (({ PVal _l4703 = pv_line0; PVal _r4703 = pn_len(pv_lines); pn_bool(pn_cmp(_l4703, _r4703) >= 0); })); }))) {
    return pn_str("");
  }
  PVal pv_line = pn_get(pv_lines, pv_line0);
  PVal pv_n = pn_len(pv_line);
  if (pn_truthy(({ PVal _l4704 = pv_n; PVal _r4704 = pn_int(0LL); pn_bool(pn_eq(_l4704, _r4704)); }))) {
    return pn_str("");
  }
  PVal pv_pos = pv_col0;
  if (pn_truthy(({ PVal _l4705 = pv_pos; PVal _r4705 = pv_n; pn_bool(pn_cmp(_l4705, _r4705) >= 0); }))) {
    pv_pos = ({ PVal _l4706 = pv_n; PVal _r4706 = pn_int(1LL); pn_sub(_l4706, _r4706); });
  }
  if (pn_truthy(({ PVal _l4707 = pv_pos; PVal _r4707 = pn_int(0LL); pn_bool(pn_cmp(_l4707, _r4707) < 0); }))) {
    return pn_str("");
  }
  PVal pv_s = pv_pos;
  while (pn_truthy(({ PVal _l4708 = pv_s; PVal _r4708 = pn_int(0LL); pn_bool(pn_cmp(_l4708, _r4708) > 0); }))) {
    PVal pv_c = pn_ord(pn_get(pv_line, ({ PVal _l4709 = pv_s; PVal _r4709 = pn_int(1LL); pn_sub(_l4709, _r4709); })));
    if (pn_truthy(({ PVal _o4710 = ({ PVal _o4711 = ({ PVal _o4712 = ({ PVal _a4713 = ({ PVal _l4714 = pv_c; PVal _r4714 = pn_int(65LL); pn_bool(pn_cmp(_l4714, _r4714) >= 0); }); pn_truthy(_a4713) ? (({ PVal _l4715 = pv_c; PVal _r4715 = pn_int(90LL); pn_bool(pn_cmp(_l4715, _r4715) <= 0); })) : _a4713; }); pn_truthy(_o4712) ? _o4712 : (({ PVal _a4716 = ({ PVal _l4717 = pv_c; PVal _r4717 = pn_int(97LL); pn_bool(pn_cmp(_l4717, _r4717) >= 0); }); pn_truthy(_a4716) ? (({ PVal _l4718 = pv_c; PVal _r4718 = pn_int(122LL); pn_bool(pn_cmp(_l4718, _r4718) <= 0); })) : _a4716; })); }); pn_truthy(_o4711) ? _o4711 : (({ PVal _a4719 = ({ PVal _l4720 = pv_c; PVal _r4720 = pn_int(48LL); pn_bool(pn_cmp(_l4720, _r4720) >= 0); }); pn_truthy(_a4719) ? (({ PVal _l4721 = pv_c; PVal _r4721 = pn_int(57LL); pn_bool(pn_cmp(_l4721, _r4721) <= 0); })) : _a4719; })); }); pn_truthy(_o4710) ? _o4710 : (({ PVal _l4722 = pv_c; PVal _r4722 = pn_int(95LL); pn_bool(pn_eq(_l4722, _r4722)); })); }))) {
      pv_s = pn_sub(pv_s, pn_int(1LL));
    } else {
      break;
    }
  }
  PVal pv_e = pv_pos;
  while (pn_truthy(({ PVal _l4723 = pv_e; PVal _r4723 = pv_n; pn_bool(pn_cmp(_l4723, _r4723) < 0); }))) {
    PVal pv_c = pn_ord(pn_get(pv_line, pv_e));
    if (pn_truthy(({ PVal _o4724 = ({ PVal _o4725 = ({ PVal _o4726 = ({ PVal _a4727 = ({ PVal _l4728 = pv_c; PVal _r4728 = pn_int(65LL); pn_bool(pn_cmp(_l4728, _r4728) >= 0); }); pn_truthy(_a4727) ? (({ PVal _l4729 = pv_c; PVal _r4729 = pn_int(90LL); pn_bool(pn_cmp(_l4729, _r4729) <= 0); })) : _a4727; }); pn_truthy(_o4726) ? _o4726 : (({ PVal _a4730 = ({ PVal _l4731 = pv_c; PVal _r4731 = pn_int(97LL); pn_bool(pn_cmp(_l4731, _r4731) >= 0); }); pn_truthy(_a4730) ? (({ PVal _l4732 = pv_c; PVal _r4732 = pn_int(122LL); pn_bool(pn_cmp(_l4732, _r4732) <= 0); })) : _a4730; })); }); pn_truthy(_o4725) ? _o4725 : (({ PVal _a4733 = ({ PVal _l4734 = pv_c; PVal _r4734 = pn_int(48LL); pn_bool(pn_cmp(_l4734, _r4734) >= 0); }); pn_truthy(_a4733) ? (({ PVal _l4735 = pv_c; PVal _r4735 = pn_int(57LL); pn_bool(pn_cmp(_l4735, _r4735) <= 0); })) : _a4733; })); }); pn_truthy(_o4724) ? _o4724 : (({ PVal _l4736 = pv_c; PVal _r4736 = pn_int(95LL); pn_bool(pn_eq(_l4736, _r4736)); })); }))) {
      pv_e = pn_add(pv_e, pn_int(1LL));
    } else {
      break;
    }
  }
  if (pn_truthy(({ PVal _l4737 = pv_e; PVal _r4737 = pv_s; pn_bool(pn_cmp(_l4737, _r4737) <= 0); }))) {
    return pn_str("");
  }
  return pn_substring(pv_line, pv_s, pv_e);
  return pn_null();
}

static PVal pf_m15_lsp_builtin_docs(void) {
  return ({ PVal _d4738 = pn_dict_new(); pn_dict_set(_d4738, pn_str("print"), pn_str("fn print(values...) -> null \342\200\224 Write values to stdout and flush.")); pn_dict_set(_d4738, pn_str("len"), pn_str("fn len(x) -> int \342\200\224 Return length of string, array, or dict.")); pn_dict_set(_d4738, pn_str("str"), pn_str("fn str(x) -> string \342\200\224 Convert any value to its string representation.")); pn_dict_set(_d4738, pn_str("int"), pn_str("fn int(x) -> int \342\200\224 Convert string/float/bool to 64-bit integer.")); pn_dict_set(_d4738, pn_str("float"), pn_str("fn float(x) -> float \342\200\224 Convert string/int to IEEE 754 float.")); pn_dict_set(_d4738, pn_str("type_of"), pn_str("fn type_of(x) -> string \342\200\224 Return runtime type tag.")); pn_dict_set(_d4738, pn_str("substring"), pn_str("fn substring(s: string, start: int, end: int) -> string")); pn_dict_set(_d4738, pn_str("index_of"), pn_str("fn index_of(s: string, needle: string) -> int")); pn_dict_set(_d4738, pn_str("starts_with"), pn_str("fn starts_with(s: string, prefix: string) -> bool")); pn_dict_set(_d4738, pn_str("ends_with"), pn_str("fn ends_with(s: string, suffix: string) -> bool")); pn_dict_set(_d4738, pn_str("trim"), pn_str("fn trim(s: string) -> string")); pn_dict_set(_d4738, pn_str("read_file"), pn_str("fn read_file(path: string) -> string")); pn_dict_set(_d4738, pn_str("write_file"), pn_str("fn write_file(path: string, content: string) -> null")); pn_dict_set(_d4738, pn_str("append_file"), pn_str("fn append_file(path: string, content: string) -> null")); pn_dict_set(_d4738, pn_str("file_exists"), pn_str("fn file_exists(path: string) -> bool")); pn_dict_set(_d4738, pn_str("list_dir"), pn_str("fn list_dir(path: string) -> array")); pn_dict_set(_d4738, pn_str("make_dir"), pn_str("fn make_dir(path: string) -> bool")); pn_dict_set(_d4738, pn_str("fs_remove"), pn_str("fn fs_remove(path: string) -> bool")); pn_dict_set(_d4738, pn_str("fs_size"), pn_str("fn fs_size(path: string) -> int")); pn_dict_set(_d4738, pn_str("tcp_listen"), pn_str("fn tcp_listen(host: string, port: int) -> int")); pn_dict_set(_d4738, pn_str("tcp_accept"), pn_str("fn tcp_accept(listen_fd: int) -> int")); pn_dict_set(_d4738, pn_str("tcp_connect"), pn_str("fn tcp_connect(host: string, port: int) -> int")); pn_dict_set(_d4738, pn_str("tcp_write"), pn_str("fn tcp_write(fd: int, data: string) -> int")); pn_dict_set(_d4738, pn_str("tcp_read"), pn_str("fn tcp_read(fd: int, max_bytes: int) -> string")); pn_dict_set(_d4738, pn_str("tcp_ready"), pn_str("fn tcp_ready(fd: int, timeout_ms: int) -> bool \342\200\224 Poll socket readability.")); pn_dict_set(_d4738, pn_str("tcp_bound_port"), pn_str("fn tcp_bound_port(fd: int) -> int \342\200\224 Return bound port via getsockname().")); pn_dict_set(_d4738, pn_str("fs_rename"), pn_str("fn fs_rename(src: string, dst: string) -> bool \342\200\224 Atomic POSIX rename().")); pn_dict_set(_d4738, pn_str("fs_is_dir"), pn_str("fn fs_is_dir(path: string) -> bool \342\200\224 Return true if path is a directory.")); pn_dict_set(_d4738, pn_str("fs_copy"), pn_str("fn fs_copy(src: string, dst: string) -> bool \342\200\224 Buffered binary file copy.")); pn_dict_set(_d4738, pn_str("tcp_poll_many"), pn_str("fn tcp_poll_many(fds: array, timeout_ms: int) -> array \342\200\224 Multiplex poll() across sockets.")); pn_dict_set(_d4738, pn_str("env_set"), pn_str("fn env_set(key: string, val: string) -> bool \342\200\224 Set environment variable.")); pn_dict_set(_d4738, pn_str("env_unset"), pn_str("fn env_unset(key: string) -> bool \342\200\224 Unset environment variable.")); pn_dict_set(_d4738, pn_str("cwd"), pn_str("fn cwd() -> string \342\200\224 Return current working directory.")); pn_dict_set(_d4738, pn_str("chdir"), pn_str("fn chdir(path: string) -> bool \342\200\224 Change working directory.")); pn_dict_set(_d4738, pn_str("getpid"), pn_str("fn getpid() -> int \342\200\224 Return current process ID.")); pn_dict_set(_d4738, pn_str("mono_ns"), pn_str("fn mono_ns() -> int \342\200\224 Return CLOCK_MONOTONIC nanoseconds.")); pn_dict_set(_d4738, pn_str("tcp_set_timeout"), pn_str("fn tcp_set_timeout(fd: int, timeout_ms: int) -> null")); pn_dict_set(_d4738, pn_str("tcp_close"), pn_str("fn tcp_close(fd: int) -> null")); pn_dict_set(_d4738, pn_str("random_bytes"), pn_str("fn random_bytes(count: int) -> array \342\200\224 CSPRNG bytes from /dev/urandom.")); pn_dict_set(_d4738, pn_str("random_int"), pn_str("fn random_int(lo: int, hi: int) -> int \342\200\224 CSPRNG integer in [lo, hi].")); pn_dict_set(_d4738, pn_str("sleep_ms"), pn_str("fn sleep_ms(ms: int) -> null")); pn_dict_set(_d4738, pn_str("process_run"), pn_str("fn process_run(cmd: string) -> dict \342\200\224 Execute command via popen.")); pn_dict_set(_d4738, pn_str("stdin_line"), pn_str("fn stdin_line() -> string|null")); pn_dict_set(_d4738, pn_str("stdin_bytes"), pn_str("fn stdin_bytes(count: int) -> string")); pn_dict_set(_d4738, pn_str("stdout_raw"), pn_str("fn stdout_raw(data: string) -> null")); pn_dict_set(_d4738, pn_str("now"), pn_str("fn now() -> float \342\200\224 Monotonic/epoch seconds.")); pn_dict_set(_d4738, pn_str("args"), pn_str("fn args() -> array \342\200\224 CLI arguments.")); pn_dict_set(_d4738, pn_str("exit"), pn_str("fn exit(code?: int) -> null")); pn_dict_set(_d4738, pn_str("sqrt"), pn_str("fn sqrt(x: float) -> float")); pn_dict_set(_d4738, pn_str("sin"), pn_str("fn sin(x: float) -> float")); pn_dict_set(_d4738, pn_str("cos"), pn_str("fn cos(x: float) -> float")); pn_dict_set(_d4738, pn_str("tan"), pn_str("fn tan(x: float) -> float")); pn_dict_set(_d4738, pn_str("asin"), pn_str("fn asin(x: float) -> float")); pn_dict_set(_d4738, pn_str("acos"), pn_str("fn acos(x: float) -> float")); pn_dict_set(_d4738, pn_str("atan"), pn_str("fn atan(x: float) -> float")); pn_dict_set(_d4738, pn_str("atan2"), pn_str("fn atan2(y: float, x: float) -> float")); pn_dict_set(_d4738, pn_str("pow"), pn_str("fn pow(x: float, y: float) -> float")); pn_dict_set(_d4738, pn_str("floor"), pn_str("fn floor(x: float) -> int")); pn_dict_set(_d4738, pn_str("ceil"), pn_str("fn ceil(x: float) -> int")); pn_dict_set(_d4738, pn_str("round"), pn_str("fn round(x: float) -> int")); pn_dict_set(_d4738, pn_str("exp"), pn_str("fn exp(x: float) -> float")); pn_dict_set(_d4738, pn_str("log"), pn_str("fn log(x: float) -> float")); pn_dict_set(_d4738, pn_str("webgl_init"), pn_str("fn webgl_init(title: string, width: int, height: int) -> bool \342\200\224 Initialize WebGL2 canvas & HUD.")); pn_dict_set(_d4738, pn_str("webgl_shader"), pn_str("fn webgl_shader(type: int, src: string) -> int \342\200\224 Compile GLSL ES 3.00 shader.")); pn_dict_set(_d4738, pn_str("webgl_program"), pn_str("fn webgl_program(vs: int, fs: int) -> int \342\200\224 Link WebGL2 shader program.")); pn_dict_set(_d4738, pn_str("webgl_use_program"), pn_str("fn webgl_use_program(prog: int) -> null \342\200\224 Activate program and disable stale attribs.")); pn_dict_set(_d4738, pn_str("webgl_blend_func"), pn_str("fn webgl_blend_func(src: int, dst: int) -> null \342\200\224 Configure blend factors.")); pn_dict_set(_d4738, pn_str("webgl_depth_mask"), pn_str("fn webgl_depth_mask(enabled: bool) -> null \342\200\224 Toggle depth buffer writes.")); pn_dict_set(_d4738, pn_str("webgl_buffer_dynamic"), pn_str("fn webgl_buffer_dynamic(data: array) -> int \342\200\224 Create DYNAMIC_DRAW float buffer.")); pn_dict_set(_d4738, pn_str("webgl_buffer_update"), pn_str("fn webgl_buffer_update(buf: int, data: array) -> null \342\200\224 Upload updated float data.")); pn_dict_set(_d4738, pn_str("webgl_texture_rgba"), pn_str("fn webgl_texture_rgba(w: int, h: int, pixels: array) -> int \342\200\224 Upload RGBA8 texture with mipmaps.")); pn_dict_set(_d4738, pn_str("webgl_framebuffer"), pn_str("fn webgl_framebuffer(tex_id: int) -> int \342\200\224 Create offscreen FBO with depth attachment.")); pn_dict_set(_d4738, pn_str("webgl_bind_framebuffer"), pn_str("fn webgl_bind_framebuffer(fb_id: int) -> null \342\200\224 Bind FBO (-1 for screen).")); pn_dict_set(_d4738, pn_str("webgl_read_pixel"), pn_str("fn webgl_read_pixel(x: int, y: int) -> array \342\200\224 Read RGBA pixel bytes.")); pn_dict_set(_d4738, pn_str("webgl_gl_error"), pn_str("fn webgl_gl_error() -> int \342\200\224 Return current WebGL error code (0 = OK).")); _d4738; });
  return pn_null();
}

static PVal pf_m15_lsp_fmt_fn_sig(PVal pv_s) {
  PVal pv_ps = pn_list_new();
  PVal pv_j = pn_int(0LL);
  while (pn_truthy(({ PVal _l4739 = pv_j; PVal _r4739 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l4739, _r4739) < 0); }))) {
    PVal pv_p = pn_get(pn_get(pv_s, pn_str("params")), pv_j);
    PVal pv_item = pn_get(pv_p, pn_str("name"));
    if (pn_truthy(({ PVal _l4740 = pn_len(pn_get(pv_p, pn_str("ty"))); PVal _r4740 = pn_int(0LL); pn_bool(pn_cmp(_l4740, _r4740) > 0); }))) {
      pv_item = ({ PVal _l4741 = ({ PVal _l4742 = pv_item; PVal _r4742 = pn_str(": "); pn_add(_l4742, _r4742); }); PVal _r4741 = pn_get(pv_p, pn_str("ty")); pn_add(_l4741, _r4741); });
    }
    (void)(pn_list_push(pv_ps, pv_item));
    pv_j = ({ PVal _l4743 = pv_j; PVal _r4743 = pn_int(1LL); pn_add(_l4743, _r4743); });
  }
  return ({ PVal _l4744 = ({ PVal _l4745 = ({ PVal _l4746 = ({ PVal _l4747 = ({ PVal _l4748 = pn_str("fn "); PVal _r4748 = pn_get(pv_s, pn_str("name")); pn_add(_l4748, _r4748); }); PVal _r4747 = pn_str("("); pn_add(_l4747, _r4747); }); PVal _r4746 = pn_join(pv_ps, pn_str(", ")); pn_add(_l4746, _r4746); }); PVal _r4745 = pn_str(") -> "); pn_add(_l4745, _r4745); }); PVal _r4744 = pn_get(pv_s, pn_str("ret")); pn_add(_l4744, _r4744); });
  return pn_null();
}

static PVal pf_m15_lsp_definition(PVal pv_uri, PVal pv_source, PVal pv_line0, PVal pv_col0) {
  PVal pv_word = pf_m15_lsp_word_at(pv_source, pv_line0, pv_col0);
  if (pn_truthy(({ PVal _l4749 = pn_len(pv_word); PVal _r4749 = pn_int(0LL); pn_bool(pn_eq(_l4749, _r4749)); }))) {
    return pn_null();
  }
  PVal pv_ctx = pf_m1_make_context(pn_str("<def>"), pv_source);
  PVal pv_prog = pf_m4_parse(pv_ctx, pf_m2_tokenize(pv_ctx));
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4750 = pv_i; PVal _r4750 = pn_len(pv_stmts); pn_bool(pn_cmp(_l4750, _r4750) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    PVal pv_k = pn_get(pv_s, pn_str("k"));
    if (pn_truthy(({ PVal _a4751 = ({ PVal _o4752 = ({ PVal _o4753 = ({ PVal _l4754 = pv_k; PVal _r4754 = pn_str("Fn"); pn_bool(pn_eq(_l4754, _r4754)); }); pn_truthy(_o4753) ? _o4753 : (({ PVal _l4755 = pv_k; PVal _r4755 = pn_str("Struct"); pn_bool(pn_eq(_l4755, _r4755)); })); }); pn_truthy(_o4752) ? _o4752 : (({ PVal _l4756 = pv_k; PVal _r4756 = pn_str("Let"); pn_bool(pn_eq(_l4756, _r4756)); })); }); pn_truthy(_a4751) ? (({ PVal _l4757 = pn_get(pv_s, pn_str("name")); PVal _r4757 = pv_word; pn_bool(pn_eq(_l4757, _r4757)); })) : _a4751; }))) {
      PVal pv_dl = pn_int(0LL);
      if (pn_truthy(({ PVal _a4758 = pn_dict_has(pv_s, pn_str("line")); pn_truthy(_a4758) ? (({ PVal _l4759 = pn_get(pv_s, pn_str("line")); PVal _r4759 = pn_int(0LL); pn_bool(pn_cmp(_l4759, _r4759) > 0); })) : _a4758; }))) {
        pv_dl = ({ PVal _l4760 = pn_get(pv_s, pn_str("line")); PVal _r4760 = pn_int(1LL); pn_sub(_l4760, _r4760); });
      }
      return ({ PVal _d4761 = pn_dict_new(); pn_dict_set(_d4761, pn_str("uri"), pv_uri); pn_dict_set(_d4761, pn_str("range"), ({ PVal _d4762 = pn_dict_new(); pn_dict_set(_d4762, pn_str("start"), ({ PVal _d4763 = pn_dict_new(); pn_dict_set(_d4763, pn_str("line"), pv_dl); pn_dict_set(_d4763, pn_str("character"), pn_int(0LL)); _d4763; })); pn_dict_set(_d4762, pn_str("end"), ({ PVal _d4764 = pn_dict_new(); pn_dict_set(_d4764, pn_str("line"), pv_dl); pn_dict_set(_d4764, pn_str("character"), pn_len(pv_word)); _d4764; })); _d4762; })); _d4761; });
    }
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  return pn_null();
  return pn_null();
}

static PVal pf_m15_lsp_hover(PVal pv_source, PVal pv_line0, PVal pv_col0) {
  PVal pv_word = pf_m15_lsp_word_at(pv_source, pv_line0, pv_col0);
  if (pn_truthy(({ PVal _l4765 = pn_len(pv_word); PVal _r4765 = pn_int(0LL); pn_bool(pn_eq(_l4765, _r4765)); }))) {
    return pn_null();
  }
  PVal pv_docs = pf_m15_lsp_builtin_docs();
  if (pn_truthy(pn_dict_has(pv_docs, pv_word))) {
    return ({ PVal _d4766 = pn_dict_new(); pn_dict_set(_d4766, pn_str("contents"), ({ PVal _d4767 = pn_dict_new(); pn_dict_set(_d4767, pn_str("kind"), pn_str("markdown")); pn_dict_set(_d4767, pn_str("value"), ({ PVal _l4768 = ({ PVal _l4769 = pn_str("```pano\n"); PVal _r4769 = pn_get(pv_docs, pv_word); pn_add(_l4769, _r4769); }); PVal _r4768 = pn_str("\n```"); pn_add(_l4768, _r4768); })); _d4767; })); _d4766; });
  }
  PVal pv_ctx = pf_m1_make_context(pn_str("<hover>"), pv_source);
  PVal pv_toks = pf_m2_tokenize(pv_ctx);
  PVal pv_prog = pf_m4_parse(pv_ctx, pv_toks);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4770 = pv_i; PVal _r4770 = pn_len(pv_stmts); pn_bool(pn_cmp(_l4770, _r4770) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _a4771 = ({ PVal _l4772 = pn_get(pv_s, pn_str("k")); PVal _r4772 = pn_str("Fn"); pn_bool(pn_eq(_l4772, _r4772)); }); pn_truthy(_a4771) ? (({ PVal _l4773 = pn_get(pv_s, pn_str("name")); PVal _r4773 = pv_word; pn_bool(pn_eq(_l4773, _r4773)); })) : _a4771; }))) {
      PVal pv_sig = pf_m15_lsp_fmt_fn_sig(pv_s);
      return ({ PVal _d4774 = pn_dict_new(); pn_dict_set(_d4774, pn_str("contents"), ({ PVal _d4775 = pn_dict_new(); pn_dict_set(_d4775, pn_str("kind"), pn_str("markdown")); pn_dict_set(_d4775, pn_str("value"), ({ PVal _l4776 = ({ PVal _l4777 = pn_str("```pano\n"); PVal _r4777 = pv_sig; pn_add(_l4777, _r4777); }); PVal _r4776 = pn_str("\n```"); pn_add(_l4776, _r4776); })); _d4775; })); _d4774; });
    }
    if (pn_truthy(({ PVal _a4778 = ({ PVal _l4779 = pn_get(pv_s, pn_str("k")); PVal _r4779 = pn_str("Struct"); pn_bool(pn_eq(_l4779, _r4779)); }); pn_truthy(_a4778) ? (({ PVal _l4780 = pn_get(pv_s, pn_str("name")); PVal _r4780 = pv_word; pn_bool(pn_eq(_l4780, _r4780)); })) : _a4778; }))) {
      PVal pv_sig = ({ PVal _l4781 = ({ PVal _l4782 = ({ PVal _l4783 = ({ PVal _l4784 = pn_str("struct "); PVal _r4784 = pn_get(pv_s, pn_str("name")); pn_add(_l4784, _r4784); }); PVal _r4783 = pn_str(" ("); pn_add(_l4783, _r4783); }); PVal _r4782 = pn_to_str(pn_len(pn_get(pv_s, pn_str("fields")))); pn_add(_l4782, _r4782); }); PVal _r4781 = pn_str(" fields)"); pn_add(_l4781, _r4781); });
      return ({ PVal _d4785 = pn_dict_new(); pn_dict_set(_d4785, pn_str("contents"), ({ PVal _d4786 = pn_dict_new(); pn_dict_set(_d4786, pn_str("kind"), pn_str("markdown")); pn_dict_set(_d4786, pn_str("value"), ({ PVal _l4787 = ({ PVal _l4788 = pn_str("```pano\n"); PVal _r4788 = pv_sig; pn_add(_l4788, _r4788); }); PVal _r4787 = pn_str("\n```"); pn_add(_l4787, _r4787); })); _d4786; })); _d4785; });
    }
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  return pn_null();
  return pn_null();
}

static PVal pf_m15_lsp_completions(PVal pv_source) {
  PVal pv_items = pn_list_new();
  PVal pv_kws = ({ PVal _l4789 = pn_list_new(); pn_list_push(_l4789, pn_str("fn")); pn_list_push(_l4789, pn_str("let")); pn_list_push(_l4789, pn_str("var")); pn_list_push(_l4789, pn_str("const")); pn_list_push(_l4789, pn_str("return")); pn_list_push(_l4789, pn_str("if")); pn_list_push(_l4789, pn_str("else")); pn_list_push(_l4789, pn_str("while")); pn_list_push(_l4789, pn_str("for")); pn_list_push(_l4789, pn_str("in")); pn_list_push(_l4789, pn_str("break")); pn_list_push(_l4789, pn_str("continue")); pn_list_push(_l4789, pn_str("import")); pn_list_push(_l4789, pn_str("export")); pn_list_push(_l4789, pn_str("from")); pn_list_push(_l4789, pn_str("struct")); pn_list_push(_l4789, pn_str("try")); pn_list_push(_l4789, pn_str("catch")); pn_list_push(_l4789, pn_str("throw")); pn_list_push(_l4789, pn_str("and")); pn_list_push(_l4789, pn_str("or")); pn_list_push(_l4789, pn_str("not")); pn_list_push(_l4789, pn_str("div")); pn_list_push(_l4789, pn_str("true")); pn_list_push(_l4789, pn_str("false")); pn_list_push(_l4789, pn_str("null")); _l4789; });
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4790 = pv_i; PVal _r4790 = pn_len(pv_kws); pn_bool(pn_cmp(_l4790, _r4790) < 0); }))) {
    (void)(pn_list_push(pv_items, ({ PVal _d4791 = pn_dict_new(); pn_dict_set(_d4791, pn_str("label"), pn_get(pv_kws, pv_i)); pn_dict_set(_d4791, pn_str("kind"), pn_int(14LL)); _d4791; })));
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  PVal pv_docs = pf_m15_lsp_builtin_docs();
  { PVal _it4792 = pn_iter_keys(pv_docs); for (int64_t _i4792 = 0; _i4792 < _it4792.u.l->len; _i4792++) { PVal pv_b = _it4792.u.l->items[_i4792];
    (void)(pn_list_push(pv_items, ({ PVal _d4793 = pn_dict_new(); pn_dict_set(_d4793, pn_str("label"), pv_b); pn_dict_set(_d4793, pn_str("kind"), pn_int(3LL)); pn_dict_set(_d4793, pn_str("detail"), pn_get(pv_docs, pv_b)); _d4793; })));
  } }
  PVal pv_ctx = pf_m1_make_context(pn_str("<complete>"), pv_source);
  PVal pv_toks = pf_m2_tokenize(pv_ctx);
  PVal pv_prog = pf_m4_parse(pv_ctx, pv_toks);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_j = pn_int(0LL);
  while (pn_truthy(({ PVal _l4794 = pv_j; PVal _r4794 = pn_len(pv_stmts); pn_bool(pn_cmp(_l4794, _r4794) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_j);
    if (pn_truthy(({ PVal _l4795 = pn_get(pv_s, pn_str("k")); PVal _r4795 = pn_str("Fn"); pn_bool(pn_eq(_l4795, _r4795)); }))) {
      (void)(pn_list_push(pv_items, ({ PVal _d4796 = pn_dict_new(); pn_dict_set(_d4796, pn_str("label"), pn_get(pv_s, pn_str("name"))); pn_dict_set(_d4796, pn_str("kind"), pn_int(3LL)); pn_dict_set(_d4796, pn_str("detail"), ({ PVal _l4797 = pn_str("-> "); PVal _r4797 = pn_get(pv_s, pn_str("ret")); pn_add(_l4797, _r4797); })); _d4796; })));
    } else {
      if (pn_truthy(({ PVal _l4798 = pn_get(pv_s, pn_str("k")); PVal _r4798 = pn_str("Struct"); pn_bool(pn_eq(_l4798, _r4798)); }))) {
        (void)(pn_list_push(pv_items, ({ PVal _d4799 = pn_dict_new(); pn_dict_set(_d4799, pn_str("label"), pn_get(pv_s, pn_str("name"))); pn_dict_set(_d4799, pn_str("kind"), pn_int(22LL)); _d4799; })));
      } else {
        if (pn_truthy(({ PVal _l4800 = pn_get(pv_s, pn_str("k")); PVal _r4800 = pn_str("Let"); pn_bool(pn_eq(_l4800, _r4800)); }))) {
          (void)(pn_list_push(pv_items, ({ PVal _d4801 = pn_dict_new(); pn_dict_set(_d4801, pn_str("label"), pn_get(pv_s, pn_str("name"))); pn_dict_set(_d4801, pn_str("kind"), pn_int(6LL)); _d4801; })));
        }
      }
    }
    pv_j = pn_add(pv_j, pn_int(1LL));
  }
  return pv_items;
  return pn_null();
}

static PVal pf_m15_lsp_symbols(PVal pv_source) {
  PVal pv_syms = pn_list_new();
  PVal pv_ctx = pf_m1_make_context(pn_str("<symbols>"), pv_source);
  PVal pv_toks = pf_m2_tokenize(pv_ctx);
  PVal pv_prog = pf_m4_parse(pv_ctx, pv_toks);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4802 = pv_i; PVal _r4802 = pn_len(pv_stmts); pn_bool(pn_cmp(_l4802, _r4802) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    PVal pv_k = pn_get(pv_s, pn_str("k"));
    if (pn_truthy(({ PVal _o4803 = ({ PVal _o4804 = ({ PVal _l4805 = pv_k; PVal _r4805 = pn_str("Fn"); pn_bool(pn_eq(_l4805, _r4805)); }); pn_truthy(_o4804) ? _o4804 : (({ PVal _l4806 = pv_k; PVal _r4806 = pn_str("Struct"); pn_bool(pn_eq(_l4806, _r4806)); })); }); pn_truthy(_o4803) ? _o4803 : (({ PVal _l4807 = pv_k; PVal _r4807 = pn_str("Let"); pn_bool(pn_eq(_l4807, _r4807)); })); }))) {
      PVal pv_line0 = pn_int(0LL);
      if (pn_truthy(({ PVal _a4808 = pn_dict_has(pv_s, pn_str("line")); pn_truthy(_a4808) ? (({ PVal _l4809 = pn_get(pv_s, pn_str("line")); PVal _r4809 = pn_int(0LL); pn_bool(pn_cmp(_l4809, _r4809) > 0); })) : _a4808; }))) {
        pv_line0 = ({ PVal _l4810 = pn_get(pv_s, pn_str("line")); PVal _r4810 = pn_int(1LL); pn_sub(_l4810, _r4810); });
      }
      PVal pv_skind = pn_int(12LL);
      if (pn_truthy(({ PVal _l4811 = pv_k; PVal _r4811 = pn_str("Struct"); pn_bool(pn_eq(_l4811, _r4811)); }))) {
        pv_skind = pn_int(23LL);
      } else {
        if (pn_truthy(({ PVal _l4812 = pv_k; PVal _r4812 = pn_str("Let"); pn_bool(pn_eq(_l4812, _r4812)); }))) {
          pv_skind = pn_int(13LL);
        }
      }
      (void)(pn_list_push(pv_syms, ({ PVal _d4813 = pn_dict_new(); pn_dict_set(_d4813, pn_str("name"), pn_get(pv_s, pn_str("name"))); pn_dict_set(_d4813, pn_str("kind"), pv_skind); pn_dict_set(_d4813, pn_str("range"), ({ PVal _d4814 = pn_dict_new(); pn_dict_set(_d4814, pn_str("start"), ({ PVal _d4815 = pn_dict_new(); pn_dict_set(_d4815, pn_str("line"), pv_line0); pn_dict_set(_d4815, pn_str("character"), pn_int(0LL)); _d4815; })); pn_dict_set(_d4814, pn_str("end"), ({ PVal _d4816 = pn_dict_new(); pn_dict_set(_d4816, pn_str("line"), pv_line0); pn_dict_set(_d4816, pn_str("character"), pn_int(1LL)); _d4816; })); _d4814; })); pn_dict_set(_d4813, pn_str("selectionRange"), ({ PVal _d4817 = pn_dict_new(); pn_dict_set(_d4817, pn_str("start"), ({ PVal _d4818 = pn_dict_new(); pn_dict_set(_d4818, pn_str("line"), pv_line0); pn_dict_set(_d4818, pn_str("character"), pn_int(0LL)); _d4818; })); pn_dict_set(_d4817, pn_str("end"), ({ PVal _d4819 = pn_dict_new(); pn_dict_set(_d4819, pn_str("line"), pv_line0); pn_dict_set(_d4819, pn_str("character"), pn_int(1LL)); _d4819; })); _d4817; })); _d4813; })));
    }
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  return pv_syms;
  return pn_null();
}

static PVal pf_m15_lsp_read_message(void) {
  while (pn_truthy(pn_bool(1))) {
    PVal pv_line = pn_stdin_line();
    if (pn_truthy(({ PVal _l4820 = pv_line; PVal _r4820 = pn_null(); pn_bool(pn_eq(_l4820, _r4820)); }))) {
      return pn_null();
    }
    PVal pv_tr = pn_trim(pv_line);
    if (pn_truthy(({ PVal _l4821 = pn_len(pv_tr); PVal _r4821 = pn_int(0LL); pn_bool(pn_eq(_l4821, _r4821)); }))) {
      continue;
    }
    if (pn_truthy(pn_starts_with(pv_tr, pn_str("Content-Length:")))) {
      PVal pv_cl_str = pn_trim(pn_substring(pv_tr, pn_int(15LL), pn_len(pv_tr)));
      PVal pv_cl = pn_to_int(pv_cl_str);
      while (pn_truthy(pn_bool(1))) {
        PVal pv_hdr = pn_stdin_line();
        if (pn_truthy(({ PVal _l4822 = pv_hdr; PVal _r4822 = pn_null(); pn_bool(pn_eq(_l4822, _r4822)); }))) {
          return pn_null();
        }
        if (pn_truthy(({ PVal _l4823 = pn_len(pn_trim(pv_hdr)); PVal _r4823 = pn_int(0LL); pn_bool(pn_eq(_l4823, _r4823)); }))) {
          break;
        }
      }
      PVal pv_body = pn_stdin_bytes(pv_cl);
      return ({ PVal _d4824 = pn_dict_new(); pn_dict_set(_d4824, pn_str("body"), pv_body); pn_dict_set(_d4824, pn_str("framed"), pn_bool(1)); _d4824; });
    }
    return ({ PVal _d4825 = pn_dict_new(); pn_dict_set(_d4825, pn_str("body"), pv_tr); pn_dict_set(_d4825, pn_str("framed"), pn_bool(0)); _d4825; });
  }
  return pn_null();
  return pn_null();
}

static PVal pf_m15_run_lsp_server(PVal pv_version) {
  PVal pv_docs = pn_dict_new();
  PVal pv_shutdown_seen = pn_bool(0);
  while (pn_truthy(pn_bool(1))) {
    PVal pv_msg = pf_m15_lsp_read_message();
    if (pn_truthy(({ PVal _l4826 = pv_msg; PVal _r4826 = pn_null(); pn_bool(pn_eq(_l4826, _r4826)); }))) {
      break;
    }
    PVal pv_framed = pn_get(pv_msg, pn_str("framed"));
    PVal pv_req = pn_null();
    { jmp_buf _jb4827; pn_try_stack[pn_try_top++] = &_jb4827; if (setjmp(_jb4827) == 0) {
      pv_req = pf_m14_mj_parse(pn_get(pv_msg, pn_str("body")));
      pn_try_top--;
    } else {
      PVal pv_e = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;
      (void)(pf_m15_lsp_error(pn_null(), pn_neg(pn_int(32700LL)), pn_str("parse error"), pv_framed));
      continue;
    } }
    if (pn_truthy(({ PVal _o4828 = ({ PVal _l4829 = pn_type_of(pv_req); PVal _r4829 = pn_str("dict"); pn_bool(!pn_eq(_l4829, _r4829)); }); pn_truthy(_o4828) ? _o4828 : (pn_bool(!pn_truthy(pn_dict_has(pv_req, pn_str("method"))))); }))) {
      (void)(pf_m15_lsp_error(pn_null(), pn_neg(pn_int(32600LL)), pn_str("invalid request"), pv_framed));
      continue;
    }
    PVal pv_method = pn_get(pv_req, pn_str("method"));
    PVal pv_id = pn_null();
    PVal pv_has_id = pn_dict_has(pv_req, pn_str("id"));
    if (pn_truthy(pv_has_id)) {
      pv_id = pn_get(pv_req, pn_str("id"));
    }
    if (pn_truthy(({ PVal _l4830 = pv_method; PVal _r4830 = pn_str("initialize"); pn_bool(pn_eq(_l4830, _r4830)); }))) {
      (void)(pf_m15_lsp_reply(pv_id, ({ PVal _d4831 = pn_dict_new(); pn_dict_set(_d4831, pn_str("capabilities"), ({ PVal _d4832 = pn_dict_new(); pn_dict_set(_d4832, pn_str("textDocumentSync"), pn_int(1LL)); pn_dict_set(_d4832, pn_str("hoverProvider"), pn_bool(1)); pn_dict_set(_d4832, pn_str("definitionProvider"), pn_bool(1)); pn_dict_set(_d4832, pn_str("completionProvider"), ({ PVal _d4833 = pn_dict_new(); pn_dict_set(_d4833, pn_str("triggerCharacters"), ({ PVal _l4834 = pn_list_new(); pn_list_push(_l4834, pn_str(".")); pn_list_push(_l4834, pn_str(":")); _l4834; })); _d4833; })); pn_dict_set(_d4832, pn_str("documentFormattingProvider"), pn_bool(1)); pn_dict_set(_d4832, pn_str("documentSymbolProvider"), pn_bool(1)); _d4832; })); pn_dict_set(_d4831, pn_str("serverInfo"), ({ PVal _d4835 = pn_dict_new(); pn_dict_set(_d4835, pn_str("name"), pn_str("pano-lsp")); pn_dict_set(_d4835, pn_str("version"), pv_version); _d4835; })); _d4831; }), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4836 = pv_method; PVal _r4836 = pn_str("initialized"); pn_bool(pn_eq(_l4836, _r4836)); }))) {
      continue;
    }
    if (pn_truthy(({ PVal _l4837 = pv_method; PVal _r4837 = pn_str("shutdown"); pn_bool(pn_eq(_l4837, _r4837)); }))) {
      pv_shutdown_seen = pn_bool(1);
      (void)(pf_m15_lsp_reply(pv_id, pn_null(), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4838 = pv_method; PVal _r4838 = pn_str("exit"); pn_bool(pn_eq(_l4838, _r4838)); }))) {
      if (pn_truthy(pv_shutdown_seen)) {
        (void)(pn_exit(pn_int(0LL)));
      }
      (void)(pn_exit(pn_int(1LL)));
    }
    if (pn_truthy(({ PVal _o4839 = pn_bool(!pn_truthy(pn_dict_has(pv_req, pn_str("params")))); pn_truthy(_o4839) ? _o4839 : (({ PVal _l4840 = pn_type_of(pn_get(pv_req, pn_str("params"))); PVal _r4840 = pn_str("dict"); pn_bool(!pn_eq(_l4840, _r4840)); })); }))) {
      if (pn_truthy(pv_has_id)) {
        (void)(pf_m15_lsp_error(pv_id, pn_neg(pn_int(32602LL)), pn_str("missing params"), pv_framed));
      }
      continue;
    }
    PVal pv_params = pn_get(pv_req, pn_str("params"));
    if (pn_truthy(({ PVal _l4841 = pv_method; PVal _r4841 = pn_str("textDocument/didOpen"); pn_bool(pn_eq(_l4841, _r4841)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_text = pn_get(pv_td, pn_str("text"));
      pn_set(pv_docs, pv_uri, pv_text);
      (void)(pf_m6_chk_invalidate_cache(pf_m15_lsp_uri_to_path(pv_uri)));
      (void)(pf_m15_lsp_publish_diagnostics(pv_uri, pv_text, pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4842 = pv_method; PVal _r4842 = pn_str("textDocument/didChange"); pn_bool(pn_eq(_l4842, _r4842)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_changes = pn_get(pv_params, pn_str("contentChanges"));
      if (pn_truthy(({ PVal _l4843 = pn_len(pv_changes); PVal _r4843 = pn_int(0LL); pn_bool(pn_cmp(_l4843, _r4843) > 0); }))) {
        PVal pv_text = pn_get(pn_get(pv_changes, pn_int(0LL)), pn_str("text"));
        pn_set(pv_docs, pv_uri, pv_text);
        (void)(pf_m6_chk_invalidate_cache(pf_m15_lsp_uri_to_path(pv_uri)));
        (void)(pf_m15_lsp_publish_diagnostics(pv_uri, pv_text, pv_framed));
      }
      continue;
    }
    if (pn_truthy(({ PVal _l4844 = pv_method; PVal _r4844 = pn_str("textDocument/didClose"); pn_bool(pn_eq(_l4844, _r4844)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      pn_set(pv_docs, pv_uri, pn_str(""));
      (void)(pf_m6_chk_invalidate_cache(pf_m15_lsp_uri_to_path(pv_uri)));
      (void)(pf_m15_lsp_send(({ PVal _d4845 = pn_dict_new(); pn_dict_set(_d4845, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4845, pn_str("method"), pn_str("textDocument/publishDiagnostics")); pn_dict_set(_d4845, pn_str("params"), ({ PVal _d4846 = pn_dict_new(); pn_dict_set(_d4846, pn_str("uri"), pv_uri); pn_dict_set(_d4846, pn_str("diagnostics"), pn_list_new()); _d4846; })); _d4845; }), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4847 = pv_method; PVal _r4847 = pn_str("textDocument/hover"); pn_bool(pn_eq(_l4847, _r4847)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_pos = pn_get(pv_params, pn_str("position"));
      PVal pv_src = pn_str("");
      if (pn_truthy(pn_dict_has(pv_docs, pv_uri))) {
        pv_src = pn_get(pv_docs, pv_uri);
      }
      (void)(pf_m15_lsp_reply(pv_id, pf_m15_lsp_hover(pv_src, pn_get(pv_pos, pn_str("line")), pn_get(pv_pos, pn_str("character"))), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4848 = pv_method; PVal _r4848 = pn_str("textDocument/definition"); pn_bool(pn_eq(_l4848, _r4848)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_pos = pn_get(pv_params, pn_str("position"));
      PVal pv_src = pn_str("");
      if (pn_truthy(pn_dict_has(pv_docs, pv_uri))) {
        pv_src = pn_get(pv_docs, pv_uri);
      }
      (void)(pf_m15_lsp_reply(pv_id, pf_m15_lsp_definition(pv_uri, pv_src, pn_get(pv_pos, pn_str("line")), pn_get(pv_pos, pn_str("character"))), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4849 = pv_method; PVal _r4849 = pn_str("textDocument/completion"); pn_bool(pn_eq(_l4849, _r4849)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_src = pn_str("");
      if (pn_truthy(pn_dict_has(pv_docs, pv_uri))) {
        pv_src = pn_get(pv_docs, pv_uri);
      }
      (void)(pf_m15_lsp_reply(pv_id, pf_m15_lsp_completions(pv_src), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4850 = pv_method; PVal _r4850 = pn_str("textDocument/formatting"); pn_bool(pn_eq(_l4850, _r4850)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_src = pn_str("");
      if (pn_truthy(pn_dict_has(pv_docs, pv_uri))) {
        pv_src = pn_get(pv_docs, pv_uri);
      }
      PVal pv_formatted = pf_m13_format_source(pv_src);
      PVal pv_lines = pn_split(pv_src, pn_str("\n"));
      PVal pv_last_line = pn_len(pv_lines);
      if (pn_truthy(({ PVal _l4851 = pv_last_line; PVal _r4851 = pn_int(0LL); pn_bool(pn_cmp(_l4851, _r4851) > 0); }))) {
        pv_last_line = ({ PVal _l4852 = pv_last_line; PVal _r4852 = pn_int(1LL); pn_sub(_l4852, _r4852); });
      }
      (void)(pf_m15_lsp_reply(pv_id, ({ PVal _l4853 = pn_list_new(); pn_list_push(_l4853, ({ PVal _d4854 = pn_dict_new(); pn_dict_set(_d4854, pn_str("range"), ({ PVal _d4855 = pn_dict_new(); pn_dict_set(_d4855, pn_str("start"), ({ PVal _d4856 = pn_dict_new(); pn_dict_set(_d4856, pn_str("line"), pn_int(0LL)); pn_dict_set(_d4856, pn_str("character"), pn_int(0LL)); _d4856; })); pn_dict_set(_d4855, pn_str("end"), ({ PVal _d4857 = pn_dict_new(); pn_dict_set(_d4857, pn_str("line"), ({ PVal _l4858 = pv_last_line; PVal _r4858 = pn_int(1LL); pn_add(_l4858, _r4858); })); pn_dict_set(_d4857, pn_str("character"), pn_int(0LL)); _d4857; })); _d4855; })); pn_dict_set(_d4854, pn_str("newText"), pv_formatted); _d4854; })); _l4853; }), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4859 = pv_method; PVal _r4859 = pn_str("textDocument/documentSymbol"); pn_bool(pn_eq(_l4859, _r4859)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_src = pn_str("");
      if (pn_truthy(pn_dict_has(pv_docs, pv_uri))) {
        pv_src = pn_get(pv_docs, pv_uri);
      }
      (void)(pf_m15_lsp_reply(pv_id, pf_m15_lsp_symbols(pv_src), pv_framed));
      continue;
    }
    if (pn_truthy(pv_has_id)) {
      (void)(pf_m15_lsp_error(pv_id, pn_neg(pn_int(32601LL)), ({ PVal _l4860 = pn_str("method not found: "); PVal _r4860 = pn_to_str(pv_method); pn_add(_l4860, _r4860); }), pv_framed));
    }
  }
  return pn_null();
}

static PVal pf_m17_u32(PVal pv_x) {
  return pn_bit_and(pv_x, pv_SHA_MASK);
  return pn_null();
}

static PVal pf_m17_rotr32(PVal pv_x, PVal pv_n) {
  PVal pv_v = pf_m17_u32(pv_x);
  return pf_m17_u32(pn_bit_or(pn_bit_shr(pv_v, pv_n), pn_bit_shl(pv_v, ({ PVal _l4861 = pn_int(32LL); PVal _r4861 = pv_n; pn_sub(_l4861, _r4861); }))));
  return pn_null();
}

static PVal pf_m17_sha256_bytes(PVal pv_input_bytes) {
  PVal pv_data = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4862 = pv_i; PVal _r4862 = pn_len(pv_input_bytes); pn_bool(pn_cmp(_l4862, _r4862) < 0); }))) {
    (void)(pn_list_push(pv_data, pn_bit_and(pn_get(pv_input_bytes, pv_i), pn_int(255LL))));
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  PVal pv_bit_len = ({ PVal _l4863 = pn_len(pv_data); PVal _r4863 = pn_int(8LL); pn_mul(_l4863, _r4863); });
  (void)(pn_list_push(pv_data, pn_int(128LL)));
  while (pn_truthy(({ PVal _l4864 = ({ PVal _l4865 = pn_len(pv_data); PVal _r4865 = pn_int(64LL); pn_mod(_l4865, _r4865); }); PVal _r4864 = pn_int(56LL); pn_bool(!pn_eq(_l4864, _r4864)); }))) {
    (void)(pn_list_push(pv_data, pn_int(0LL)));
  }
  PVal pv_bi = pn_int(7LL);
  while (pn_truthy(({ PVal _l4866 = pv_bi; PVal _r4866 = pn_int(0LL); pn_bool(pn_cmp(_l4866, _r4866) >= 0); }))) {
    (void)(pn_list_push(pv_data, pn_bit_and(pn_bit_shr(pv_bit_len, ({ PVal _l4867 = pv_bi; PVal _r4867 = pn_int(8LL); pn_mul(_l4867, _r4867); })), pn_int(255LL))));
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
  while (pn_truthy(({ PVal _l4868 = pv_off; PVal _r4868 = pn_len(pv_data); pn_bool(pn_cmp(_l4868, _r4868) < 0); }))) {
    PVal pv_w = pn_list_new();
    PVal pv_wi = pn_int(0LL);
    while (pn_truthy(({ PVal _l4869 = pv_wi; PVal _r4869 = pn_int(16LL); pn_bool(pn_cmp(_l4869, _r4869) < 0); }))) {
      PVal pv_p = ({ PVal _l4870 = pv_off; PVal _r4870 = ({ PVal _l4871 = pv_wi; PVal _r4871 = pn_int(4LL); pn_mul(_l4871, _r4871); }); pn_add(_l4870, _r4870); });
      PVal pv_word = pn_bit_or(pn_bit_or(pn_bit_shl(pn_get(pv_data, pv_p), pn_int(24LL)), pn_bit_shl(pn_get(pv_data, ({ PVal _l4872 = pv_p; PVal _r4872 = pn_int(1LL); pn_add(_l4872, _r4872); })), pn_int(16LL))), pn_bit_or(pn_bit_shl(pn_get(pv_data, ({ PVal _l4873 = pv_p; PVal _r4873 = pn_int(2LL); pn_add(_l4873, _r4873); })), pn_int(8LL)), pn_get(pv_data, ({ PVal _l4874 = pv_p; PVal _r4874 = pn_int(3LL); pn_add(_l4874, _r4874); }))));
      (void)(pn_list_push(pv_w, pf_m17_u32(pv_word)));
      pv_wi = pn_add(pv_wi, pn_int(1LL));
    }
    while (pn_truthy(({ PVal _l4875 = pv_wi; PVal _r4875 = pn_int(64LL); pn_bool(pn_cmp(_l4875, _r4875) < 0); }))) {
      PVal pv_s0 = pn_bit_xor(pn_bit_xor(pf_m17_rotr32(pn_get(pv_w, ({ PVal _l4876 = pv_wi; PVal _r4876 = pn_int(15LL); pn_sub(_l4876, _r4876); })), pn_int(7LL)), pf_m17_rotr32(pn_get(pv_w, ({ PVal _l4877 = pv_wi; PVal _r4877 = pn_int(15LL); pn_sub(_l4877, _r4877); })), pn_int(18LL))), pn_bit_shr(pn_get(pv_w, ({ PVal _l4878 = pv_wi; PVal _r4878 = pn_int(15LL); pn_sub(_l4878, _r4878); })), pn_int(3LL)));
      PVal pv_s1 = pn_bit_xor(pn_bit_xor(pf_m17_rotr32(pn_get(pv_w, ({ PVal _l4879 = pv_wi; PVal _r4879 = pn_int(2LL); pn_sub(_l4879, _r4879); })), pn_int(17LL)), pf_m17_rotr32(pn_get(pv_w, ({ PVal _l4880 = pv_wi; PVal _r4880 = pn_int(2LL); pn_sub(_l4880, _r4880); })), pn_int(19LL))), pn_bit_shr(pn_get(pv_w, ({ PVal _l4881 = pv_wi; PVal _r4881 = pn_int(2LL); pn_sub(_l4881, _r4881); })), pn_int(10LL)));
      (void)(pn_list_push(pv_w, pf_m17_u32(({ PVal _l4882 = ({ PVal _l4883 = ({ PVal _l4884 = pn_get(pv_w, ({ PVal _l4885 = pv_wi; PVal _r4885 = pn_int(16LL); pn_sub(_l4885, _r4885); })); PVal _r4884 = pv_s0; pn_add(_l4884, _r4884); }); PVal _r4883 = pn_get(pv_w, ({ PVal _l4886 = pv_wi; PVal _r4886 = pn_int(7LL); pn_sub(_l4886, _r4886); })); pn_add(_l4883, _r4883); }); PVal _r4882 = pv_s1; pn_add(_l4882, _r4882); }))));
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
    while (pn_truthy(({ PVal _l4887 = pv_r; PVal _r4887 = pn_int(64LL); pn_bool(pn_cmp(_l4887, _r4887) < 0); }))) {
      PVal pv_S1 = pn_bit_xor(pn_bit_xor(pf_m17_rotr32(pv_e, pn_int(6LL)), pf_m17_rotr32(pv_e, pn_int(11LL))), pf_m17_rotr32(pv_e, pn_int(25LL)));
      PVal pv_ch = pn_bit_xor(pn_bit_and(pv_e, pv_f), pn_bit_and(pf_m17_u32(pn_bit_not(pv_e)), pv_g));
      PVal pv_t1 = pf_m17_u32(({ PVal _l4888 = ({ PVal _l4889 = ({ PVal _l4890 = ({ PVal _l4891 = pv_h; PVal _r4891 = pv_S1; pn_add(_l4891, _r4891); }); PVal _r4890 = pv_ch; pn_add(_l4890, _r4890); }); PVal _r4889 = pn_get(pv_SHA_K, pv_r); pn_add(_l4889, _r4889); }); PVal _r4888 = pn_get(pv_w, pv_r); pn_add(_l4888, _r4888); }));
      PVal pv_S0 = pn_bit_xor(pn_bit_xor(pf_m17_rotr32(pv_a, pn_int(2LL)), pf_m17_rotr32(pv_a, pn_int(13LL))), pf_m17_rotr32(pv_a, pn_int(22LL)));
      PVal pv_maj = pn_bit_xor(pn_bit_xor(pn_bit_and(pv_a, pv_b), pn_bit_and(pv_a, pv_c)), pn_bit_and(pv_b, pv_c));
      PVal pv_t2 = pf_m17_u32(({ PVal _l4892 = pv_S0; PVal _r4892 = pv_maj; pn_add(_l4892, _r4892); }));
      pv_h = pv_g;
      pv_g = pv_f;
      pv_f = pv_e;
      pv_e = pf_m17_u32(({ PVal _l4893 = pv_d; PVal _r4893 = pv_t1; pn_add(_l4893, _r4893); }));
      pv_d = pv_c;
      pv_c = pv_b;
      pv_b = pv_a;
      pv_a = pf_m17_u32(({ PVal _l4894 = pv_t1; PVal _r4894 = pv_t2; pn_add(_l4894, _r4894); }));
      pv_r = pn_add(pv_r, pn_int(1LL));
    }
    pv_h0 = pf_m17_u32(({ PVal _l4895 = pv_h0; PVal _r4895 = pv_a; pn_add(_l4895, _r4895); }));
    pv_h1 = pf_m17_u32(({ PVal _l4896 = pv_h1; PVal _r4896 = pv_b; pn_add(_l4896, _r4896); }));
    pv_h2 = pf_m17_u32(({ PVal _l4897 = pv_h2; PVal _r4897 = pv_c; pn_add(_l4897, _r4897); }));
    pv_h3 = pf_m17_u32(({ PVal _l4898 = pv_h3; PVal _r4898 = pv_d; pn_add(_l4898, _r4898); }));
    pv_h4 = pf_m17_u32(({ PVal _l4899 = pv_h4; PVal _r4899 = pv_e; pn_add(_l4899, _r4899); }));
    pv_h5 = pf_m17_u32(({ PVal _l4900 = pv_h5; PVal _r4900 = pv_f; pn_add(_l4900, _r4900); }));
    pv_h6 = pf_m17_u32(({ PVal _l4901 = pv_h6; PVal _r4901 = pv_g; pn_add(_l4901, _r4901); }));
    pv_h7 = pf_m17_u32(({ PVal _l4902 = pv_h7; PVal _r4902 = pv_h; pn_add(_l4902, _r4902); }));
    pv_off = pn_add(pv_off, pn_int(64LL));
  }
  PVal pv_words = ({ PVal _l4903 = pn_list_new(); pn_list_push(_l4903, pv_h0); pn_list_push(_l4903, pv_h1); pn_list_push(_l4903, pv_h2); pn_list_push(_l4903, pv_h3); pn_list_push(_l4903, pv_h4); pn_list_push(_l4903, pv_h5); pn_list_push(_l4903, pv_h6); pn_list_push(_l4903, pv_h7); _l4903; });
  PVal pv_out = pn_list_new();
  PVal pv_j = pn_int(0LL);
  while (pn_truthy(({ PVal _l4904 = pv_j; PVal _r4904 = pn_int(8LL); pn_bool(pn_cmp(_l4904, _r4904) < 0); }))) {
    PVal pv_val = pn_get(pv_words, pv_j);
    (void)(pn_list_push(pv_out, pn_bit_and(pn_bit_shr(pv_val, pn_int(24LL)), pn_int(255LL))));
    (void)(pn_list_push(pv_out, pn_bit_and(pn_bit_shr(pv_val, pn_int(16LL)), pn_int(255LL))));
    (void)(pn_list_push(pv_out, pn_bit_and(pn_bit_shr(pv_val, pn_int(8LL)), pn_int(255LL))));
    (void)(pn_list_push(pv_out, pn_bit_and(pv_val, pn_int(255LL))));
    pv_j = pn_add(pv_j, pn_int(1LL));
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m17_bytes_to_hex(PVal pv_bytes) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4905 = pv_i; PVal _r4905 = pn_len(pv_bytes); pn_bool(pn_cmp(_l4905, _r4905) < 0); }))) {
    PVal pv_b = pn_bit_and(pn_get(pv_bytes, pv_i), pn_int(255LL));
    pv_out = ({ PVal _l4906 = ({ PVal _l4907 = pv_out; PVal _r4907 = pn_get(pv_SHA_HEX, pn_bit_shr(pv_b, pn_int(4LL))); pn_add(_l4907, _r4907); }); PVal _r4906 = pn_get(pv_SHA_HEX, pn_bit_and(pv_b, pn_int(15LL))); pn_add(_l4906, _r4906); });
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m17_sha256_hex(PVal pv_text) {
  return pf_m17_bytes_to_hex(pf_m17_sha256_bytes(pn_utf8_bytes(pv_text)));
  return pn_null();
}

static PVal pf_m17_hmac_sha256_bytes(PVal pv_key_bytes, PVal pv_msg_bytes) {
  PVal pv_k = pn_list_new();
  if (pn_truthy(({ PVal _l4908 = pn_len(pv_key_bytes); PVal _r4908 = pn_int(64LL); pn_bool(pn_cmp(_l4908, _r4908) > 0); }))) {
    pv_k = pf_m17_sha256_bytes(pv_key_bytes);
  } else {
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l4909 = pv_i; PVal _r4909 = pn_len(pv_key_bytes); pn_bool(pn_cmp(_l4909, _r4909) < 0); }))) {
      (void)(pn_list_push(pv_k, pn_get(pv_key_bytes, pv_i)));
      pv_i = pn_add(pv_i, pn_int(1LL));
    }
  }
  while (pn_truthy(({ PVal _l4910 = pn_len(pv_k); PVal _r4910 = pn_int(64LL); pn_bool(pn_cmp(_l4910, _r4910) < 0); }))) {
    (void)(pn_list_push(pv_k, pn_int(0LL)));
  }
  PVal pv_inner = pn_list_new();
  PVal pv_outer = pn_list_new();
  PVal pv_j = pn_int(0LL);
  while (pn_truthy(({ PVal _l4911 = pv_j; PVal _r4911 = pn_int(64LL); pn_bool(pn_cmp(_l4911, _r4911) < 0); }))) {
    (void)(pn_list_push(pv_inner, pn_bit_xor(pn_get(pv_k, pv_j), pn_int(54LL))));
    (void)(pn_list_push(pv_outer, pn_bit_xor(pn_get(pv_k, pv_j), pn_int(92LL))));
    pv_j = pn_add(pv_j, pn_int(1LL));
  }
  PVal pv_m = pn_int(0LL);
  while (pn_truthy(({ PVal _l4912 = pv_m; PVal _r4912 = pn_len(pv_msg_bytes); pn_bool(pn_cmp(_l4912, _r4912) < 0); }))) {
    (void)(pn_list_push(pv_inner, pn_get(pv_msg_bytes, pv_m)));
    pv_m = pn_add(pv_m, pn_int(1LL));
  }
  PVal pv_ih = pf_m17_sha256_bytes(pv_inner);
  PVal pv_q = pn_int(0LL);
  while (pn_truthy(({ PVal _l4913 = pv_q; PVal _r4913 = pn_len(pv_ih); pn_bool(pn_cmp(_l4913, _r4913) < 0); }))) {
    (void)(pn_list_push(pv_outer, pn_get(pv_ih, pv_q)));
    pv_q = pn_add(pv_q, pn_int(1LL));
  }
  return pf_m17_sha256_bytes(pv_outer);
  return pn_null();
}

static PVal pf_m17_hmac_sha256_hex(PVal pv_key, PVal pv_message) {
  return pf_m17_bytes_to_hex(pf_m17_hmac_sha256_bytes(pn_utf8_bytes(pv_key), pn_utf8_bytes(pv_message)));
  return pn_null();
}

static PVal pf_m16_pkc_join(PVal pv_dir, PVal pv_name) {
  if (pn_truthy(({ PVal _o4914 = ({ PVal _l4915 = pv_dir; PVal _r4915 = pn_str("."); pn_bool(pn_eq(_l4915, _r4915)); }); pn_truthy(_o4914) ? _o4914 : (({ PVal _l4916 = pn_len(pv_dir); PVal _r4916 = pn_int(0LL); pn_bool(pn_eq(_l4916, _r4916)); })); }))) {
    return pv_name;
  }
  if (pn_truthy(pn_ends_with(pv_dir, pn_str("/")))) {
    return ({ PVal _l4917 = pv_dir; PVal _r4917 = pv_name; pn_add(_l4917, _r4917); });
  }
  return ({ PVal _l4918 = ({ PVal _l4919 = pv_dir; PVal _r4919 = pn_str("/"); pn_add(_l4919, _r4919); }); PVal _r4918 = pv_name; pn_add(_l4918, _r4918); });
  return pn_null();
}

static PVal pf_m16_pkc_sort_strings(PVal pv_items) {
  PVal pv_out = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4920 = pv_i; PVal _r4920 = pn_len(pv_items); pn_bool(pn_cmp(_l4920, _r4920) < 0); }))) {
    (void)(pn_list_push(pv_out, pn_get(pv_items, pv_i)));
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  PVal pv_a = pn_int(0LL);
  while (pn_truthy(({ PVal _l4921 = pv_a; PVal _r4921 = pn_len(pv_out); pn_bool(pn_cmp(_l4921, _r4921) < 0); }))) {
    PVal pv_b = ({ PVal _l4922 = pv_a; PVal _r4922 = pn_int(1LL); pn_add(_l4922, _r4922); });
    while (pn_truthy(({ PVal _l4923 = pv_b; PVal _r4923 = pn_len(pv_out); pn_bool(pn_cmp(_l4923, _r4923) < 0); }))) {
      if (pn_truthy(({ PVal _l4924 = pn_get(pv_out, pv_b); PVal _r4924 = pn_get(pv_out, pv_a); pn_bool(pn_cmp(_l4924, _r4924) < 0); }))) {
        PVal pv_tmp = pn_get(pv_out, pv_a);
        pn_set(pv_out, pv_a, pn_get(pv_out, pv_b));
        pn_set(pv_out, pv_b, pv_tmp);
      }
      pv_b = pn_add(pv_b, pn_int(1LL));
    }
    pv_a = pn_add(pv_a, pn_int(1LL));
  }
  return pv_out;
  return pn_null();
}

static PVal pf_m16_pkc_init(PVal pv_argv) {
  PVal pv_name = pn_str("pano-app");
  if (pn_truthy(({ PVal _l4925 = pn_len(pv_argv); PVal _r4925 = pn_int(3LL); pn_bool(pn_cmp(_l4925, _r4925) >= 0); }))) {
    pv_name = pn_get(pv_argv, pn_int(2LL));
  }
  PVal pv_manifest_path = pn_str("pano.toml");
  if (pn_truthy(pn_file_exists(pv_manifest_path))) {
    (void)(pn_print((PVal[]){({ PVal _l4926 = ({ PVal _l4927 = pn_str("error: "); PVal _r4927 = pv_manifest_path; pn_add(_l4927, _r4927); }); PVal _r4926 = pn_str(" already exists"); pn_add(_l4926, _r4926); })}, 1));
    return pn_int(1LL);
  }
  PVal pv_content = ({ PVal _l4928 = ({ PVal _l4929 = pn_str("[package]\nname = \""); PVal _r4929 = pv_name; pn_add(_l4929, _r4929); }); PVal _r4928 = pn_str("\"\nversion = \"0.1.0\"\nentry = \"main.pn\"\n\n[dependencies]\n"); pn_add(_l4928, _r4928); });
  (void)(pn_write_file(pv_manifest_path, pv_content));
  (void)(pn_print((PVal[]){({ PVal _l4930 = ({ PVal _l4931 = ({ PVal _l4932 = ({ PVal _l4933 = pn_str("created "); PVal _r4933 = pv_manifest_path; pn_add(_l4933, _r4933); }); PVal _r4932 = pn_str(" for package '"); pn_add(_l4932, _r4932); }); PVal _r4931 = pv_name; pn_add(_l4931, _r4931); }); PVal _r4930 = pn_str("'"); pn_add(_l4930, _r4930); })}, 1));
  return pn_int(0LL);
  return pn_null();
}

static PVal pf_m16_pkc_hash(PVal pv_argv) {
  if (pn_truthy(({ PVal _l4934 = pn_len(pv_argv); PVal _r4934 = pn_int(3LL); pn_bool(pn_cmp(_l4934, _r4934) < 0); }))) {
    (void)(pn_print((PVal[]){pn_str("usage: pano pkg hash <file>")}, 1));
    return pn_int(2LL);
  }
  PVal pv_fpath = pn_get(pv_argv, pn_int(2LL));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_fpath))))) {
    (void)(pn_print((PVal[]){({ PVal _l4935 = pn_str("error: file not found: "); PVal _r4935 = pv_fpath; pn_add(_l4935, _r4935); })}, 1));
    return pn_int(1LL);
  }
  PVal pv_data = pn_read_file(pv_fpath);
  (void)(pn_print((PVal[]){({ PVal _l4936 = ({ PVal _l4937 = pf_m17_sha256_hex(pv_data); PVal _r4937 = pn_str("  "); pn_add(_l4937, _r4937); }); PVal _r4936 = pv_fpath; pn_add(_l4936, _r4936); })}, 1));
  return pn_int(0LL);
  return pn_null();
}

static PVal pf_m16_pkc_lock(PVal pv_argv) {
  PVal pv_target_dir = pn_str(".");
  PVal pv_lock_path = pn_str("pano.lock.json");
  if (pn_truthy(({ PVal _l4938 = pn_len(pv_argv); PVal _r4938 = pn_int(3LL); pn_bool(pn_cmp(_l4938, _r4938) >= 0); }))) {
    pv_target_dir = pn_get(pv_argv, pn_int(2LL));
  }
  if (pn_truthy(({ PVal _l4939 = pn_len(pv_argv); PVal _r4939 = pn_int(4LL); pn_bool(pn_cmp(_l4939, _r4939) >= 0); }))) {
    pv_lock_path = pn_get(pv_argv, pn_int(3LL));
  }
  PVal pv_entries = pf_m16_pkc_sort_strings(pn_list_dir(pv_target_dir));
  PVal pv_files = pn_dict_new();
  PVal pv_count = pn_int(0LL);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4940 = pv_i; PVal _r4940 = pn_len(pv_entries); pn_bool(pn_cmp(_l4940, _r4940) < 0); }))) {
    PVal pv_entry = pn_get(pv_entries, pv_i);
    if (pn_truthy(pn_ends_with(pv_entry, pn_str(".pn")))) {
      PVal pv_full = pf_m16_pkc_join(pv_target_dir, pv_entry);
      PVal pv_data = pn_read_file(pv_full);
      pn_set(pv_files, pv_full, ({ PVal _d4941 = pn_dict_new(); pn_dict_set(_d4941, pn_str("sha256"), pf_m17_sha256_hex(pv_data)); pn_dict_set(_d4941, pn_str("bytes"), pn_fs_size(pv_full)); _d4941; }));
      pv_count = pn_add(pv_count, pn_int(1LL));
    }
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  PVal pv_lock_obj = ({ PVal _d4942 = pn_dict_new(); pn_dict_set(_d4942, pn_str("version"), pn_int(1LL)); pn_dict_set(_d4942, pn_str("directory"), pv_target_dir); pn_dict_set(_d4942, pn_str("files"), pv_files); _d4942; });
  (void)(pn_write_file(pv_lock_path, ({ PVal _l4943 = pf_m14_mj_dump(pv_lock_obj); PVal _r4943 = pn_str("\n"); pn_add(_l4943, _r4943); })));
  (void)(pn_print((PVal[]){({ PVal _l4944 = ({ PVal _l4945 = ({ PVal _l4946 = ({ PVal _l4947 = pn_str("wrote "); PVal _r4947 = pv_lock_path; pn_add(_l4947, _r4947); }); PVal _r4946 = pn_str(" ("); pn_add(_l4946, _r4946); }); PVal _r4945 = pn_to_str(pv_count); pn_add(_l4945, _r4945); }); PVal _r4944 = pn_str(" file(s) locked)"); pn_add(_l4944, _r4944); })}, 1));
  return pn_int(0LL);
  return pn_null();
}

static PVal pf_m16_pkc_verify(PVal pv_argv) {
  PVal pv_lock_path = pn_str("pano.lock.json");
  if (pn_truthy(({ PVal _l4948 = pn_len(pv_argv); PVal _r4948 = pn_int(3LL); pn_bool(pn_cmp(_l4948, _r4948) >= 0); }))) {
    pv_lock_path = pn_get(pv_argv, pn_int(2LL));
  }
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_lock_path))))) {
    (void)(pn_print((PVal[]){({ PVal _l4949 = pn_str("error: lockfile not found: "); PVal _r4949 = pv_lock_path; pn_add(_l4949, _r4949); })}, 1));
    return pn_int(1LL);
  }
  PVal pv_raw = pn_read_file(pv_lock_path);
  PVal pv_lock_obj = pn_null();
  { jmp_buf _jb4950; pn_try_stack[pn_try_top++] = &_jb4950; if (setjmp(_jb4950) == 0) {
    pv_lock_obj = pf_m14_mj_parse(pv_raw);
    pn_try_top--;
  } else {
    PVal pv_e = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;
    (void)(pn_print((PVal[]){({ PVal _l4951 = pn_str("error: invalid JSON in "); PVal _r4951 = pv_lock_path; pn_add(_l4951, _r4951); })}, 1));
    return pn_int(1LL);
  } }
  if (pn_truthy(({ PVal _o4952 = ({ PVal _l4953 = pn_type_of(pv_lock_obj); PVal _r4953 = pn_str("dict"); pn_bool(!pn_eq(_l4953, _r4953)); }); pn_truthy(_o4952) ? _o4952 : (pn_bool(!pn_truthy(pn_dict_has(pv_lock_obj, pn_str("files"))))); }))) {
    (void)(pn_print((PVal[]){({ PVal _l4954 = pn_str("error: malformed lockfile: "); PVal _r4954 = pv_lock_path; pn_add(_l4954, _r4954); })}, 1));
    return pn_int(1LL);
  }
  PVal pv_files = pn_get(pv_lock_obj, pn_str("files"));
  PVal pv_ok_count = pn_int(0LL);
  PVal pv_bad_count = pn_int(0LL);
  { PVal _it4955 = pn_iter_keys(pv_files); for (int64_t _i4955 = 0; _i4955 < _it4955.u.l->len; _i4955++) { PVal pv_fpath = _it4955.u.l->items[_i4955];
    PVal pv_meta = pn_get(pv_files, pv_fpath);
    if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_fpath))))) {
      (void)(pn_print((PVal[]){({ PVal _l4956 = pn_str("MISSING "); PVal _r4956 = pv_fpath; pn_add(_l4956, _r4956); })}, 1));
      pv_bad_count = pn_add(pv_bad_count, pn_int(1LL));
      continue;
    }
    PVal pv_actual = pf_m17_sha256_hex(pn_read_file(pv_fpath));
    if (pn_truthy(({ PVal _l4957 = pv_actual; PVal _r4957 = pn_get(pv_meta, pn_str("sha256")); pn_bool(pn_eq(_l4957, _r4957)); }))) {
      pv_ok_count = pn_add(pv_ok_count, pn_int(1LL));
    } else {
      (void)(pn_print((PVal[]){({ PVal _l4958 = ({ PVal _l4959 = ({ PVal _l4960 = ({ PVal _l4961 = ({ PVal _l4962 = ({ PVal _l4963 = pn_str("MISMATCH "); PVal _r4963 = pv_fpath; pn_add(_l4963, _r4963); }); PVal _r4962 = pn_str(" (expected "); pn_add(_l4962, _r4962); }); PVal _r4961 = pn_get(pv_meta, pn_str("sha256")); pn_add(_l4961, _r4961); }); PVal _r4960 = pn_str(", got "); pn_add(_l4960, _r4960); }); PVal _r4959 = pv_actual; pn_add(_l4959, _r4959); }); PVal _r4958 = pn_str(")"); pn_add(_l4958, _r4958); })}, 1));
      pv_bad_count = pn_add(pv_bad_count, pn_int(1LL));
    }
  } }
  (void)(pn_print((PVal[]){({ PVal _l4964 = ({ PVal _l4965 = ({ PVal _l4966 = ({ PVal _l4967 = ({ PVal _l4968 = ({ PVal _l4969 = pn_str("verified "); PVal _r4969 = pv_lock_path; pn_add(_l4969, _r4969); }); PVal _r4968 = pn_str(": "); pn_add(_l4968, _r4968); }); PVal _r4967 = pn_to_str(pv_ok_count); pn_add(_l4967, _r4967); }); PVal _r4966 = pn_str(" ok, "); pn_add(_l4966, _r4966); }); PVal _r4965 = pn_to_str(pv_bad_count); pn_add(_l4965, _r4965); }); PVal _r4964 = pn_str(" failed"); pn_add(_l4964, _r4964); })}, 1));
  if (pn_truthy(({ PVal _l4970 = pv_bad_count; PVal _r4970 = pn_int(0LL); pn_bool(pn_cmp(_l4970, _r4970) > 0); }))) {
    return pn_int(1LL);
  }
  return pn_int(0LL);
  return pn_null();
}

static PVal pf_m16_run_pkg_cli(PVal pv_argv) {
  if (pn_truthy(({ PVal _l4971 = pn_len(pv_argv); PVal _r4971 = pn_int(2LL); pn_bool(pn_cmp(_l4971, _r4971) < 0); }))) {
    (void)(pn_print((PVal[]){pn_str("usage: pano pkg <init [name] | hash <file> | lock [dir] [lockfile] | verify [lockfile]>")}, 1));
    return pn_int(2LL);
  }
  PVal pv_sub = pn_get(pv_argv, pn_int(1LL));
  if (pn_truthy(({ PVal _l4972 = pv_sub; PVal _r4972 = pn_str("init"); pn_bool(pn_eq(_l4972, _r4972)); }))) {
    return pf_m16_pkc_init(pv_argv);
  }
  if (pn_truthy(({ PVal _l4973 = pv_sub; PVal _r4973 = pn_str("hash"); pn_bool(pn_eq(_l4973, _r4973)); }))) {
    return pf_m16_pkc_hash(pv_argv);
  }
  if (pn_truthy(({ PVal _l4974 = pv_sub; PVal _r4974 = pn_str("lock"); pn_bool(pn_eq(_l4974, _r4974)); }))) {
    return pf_m16_pkc_lock(pv_argv);
  }
  if (pn_truthy(({ PVal _l4975 = pv_sub; PVal _r4975 = pn_str("verify"); pn_bool(pn_eq(_l4975, _r4975)); }))) {
    return pf_m16_pkc_verify(pv_argv);
  }
  (void)(pn_print((PVal[]){({ PVal _l4976 = ({ PVal _l4977 = pn_str("error: unknown pkg subcommand '"); PVal _r4977 = pv_sub; pn_add(_l4977, _r4977); }); PVal _r4976 = pn_str("'"); pn_add(_l4976, _r4976); })}, 1));
  (void)(pn_print((PVal[]){pn_str("usage: pano pkg <init [name] | hash <file> | lock [dir] [lockfile] | verify [lockfile]>")}, 1));
  return pn_int(2LL);
  return pn_null();
}

static PVal pf_print_usage(void) {
  (void)(pn_print((PVal[]){({ PVal _l4978 = ({ PVal _l4979 = pn_str("pano "); PVal _r4979 = pv_VERSION; pn_add(_l4979, _r4979); }); PVal _r4978 = pn_str(" \342\200\224 self-hosted Pano compiler"); pn_add(_l4978, _r4978); })}, 1));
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
  while (pn_truthy(({ PVal _l4980 = pv_i; PVal _r4980 = pv_n; pn_bool(pn_cmp(_l4980, _r4980) < 0); }))) {
    PVal pv_c = pn_get(pv_line, pv_i);
    if (pn_truthy(pv_in_str)) {
      if (pn_truthy(({ PVal _a4981 = ({ PVal _l4982 = pv_c; PVal _r4982 = pn_str("\\"); pn_bool(pn_eq(_l4982, _r4982)); }); pn_truthy(_a4981) ? (({ PVal _l4983 = ({ PVal _l4984 = pv_i; PVal _r4984 = pn_int(1LL); pn_add(_l4984, _r4984); }); PVal _r4983 = pv_n; pn_bool(pn_cmp(_l4983, _r4983) < 0); })) : _a4981; }))) {
        pv_i = ({ PVal _l4985 = pv_i; PVal _r4985 = pn_int(2LL); pn_add(_l4985, _r4985); });
        continue;
      }
      if (pn_truthy(({ PVal _l4986 = pv_c; PVal _r4986 = pn_str("\""); pn_bool(pn_eq(_l4986, _r4986)); }))) {
        pv_in_str = pn_bool(0);
      }
    } else {
      if (pn_truthy(({ PVal _l4987 = pv_c; PVal _r4987 = pn_str("\""); pn_bool(pn_eq(_l4987, _r4987)); }))) {
        pv_in_str = pn_bool(1);
      } else {
        if (pn_truthy(({ PVal _a4988 = ({ PVal _a4989 = ({ PVal _l4990 = pv_c; PVal _r4990 = pn_str("/"); pn_bool(pn_eq(_l4990, _r4990)); }); pn_truthy(_a4989) ? (({ PVal _l4991 = ({ PVal _l4992 = pv_i; PVal _r4992 = pn_int(1LL); pn_add(_l4992, _r4992); }); PVal _r4991 = pv_n; pn_bool(pn_cmp(_l4991, _r4991) < 0); })) : _a4989; }); pn_truthy(_a4988) ? (({ PVal _l4993 = pn_get(pv_line, ({ PVal _l4994 = pv_i; PVal _r4994 = pn_int(1LL); pn_add(_l4994, _r4994); })); PVal _r4993 = pn_str("/"); pn_bool(pn_eq(_l4993, _r4993)); })) : _a4988; }))) {
          break;
        } else {
          if (pn_truthy(({ PVal _l4995 = pv_c; PVal _r4995 = pn_str("{"); pn_bool(pn_eq(_l4995, _r4995)); }))) {
            pv_d = ({ PVal _l4996 = pv_d; PVal _r4996 = pn_int(1LL); pn_add(_l4996, _r4996); });
          } else {
            if (pn_truthy(({ PVal _l4997 = pv_c; PVal _r4997 = pn_str("}"); pn_bool(pn_eq(_l4997, _r4997)); }))) {
              pv_d = ({ PVal _l4998 = pv_d; PVal _r4998 = pn_int(1LL); pn_sub(_l4998, _r4998); });
            }
          }
        }
      }
    }
    pv_i = ({ PVal _l4999 = pv_i; PVal _r4999 = pn_int(1LL); pn_add(_l4999, _r4999); });
  }
  return pv_d;
  return pn_null();
}

static PVal pf_sort_strings(PVal pv_arr) {
  PVal pv_i = pn_int(1LL);
  while (pn_truthy(({ PVal _l5000 = pv_i; PVal _r5000 = pn_len(pv_arr); pn_bool(pn_cmp(_l5000, _r5000) < 0); }))) {
    PVal pv_key = pn_get(pv_arr, pv_i);
    PVal pv_j = ({ PVal _l5001 = pv_i; PVal _r5001 = pn_int(1LL); pn_sub(_l5001, _r5001); });
    while (pn_truthy(({ PVal _a5002 = ({ PVal _l5003 = pv_j; PVal _r5003 = pn_int(0LL); pn_bool(pn_cmp(_l5003, _r5003) >= 0); }); pn_truthy(_a5002) ? (({ PVal _l5004 = pn_get(pv_arr, pv_j); PVal _r5004 = pv_key; pn_bool(pn_cmp(_l5004, _r5004) > 0); })) : _a5002; }))) {
      pn_set(pv_arr, ({ PVal _l5005 = pv_j; PVal _r5005 = pn_int(1LL); pn_add(_l5005, _r5005); }), pn_get(pv_arr, pv_j));
      pv_j = ({ PVal _l5006 = pv_j; PVal _r5006 = pn_int(1LL); pn_sub(_l5006, _r5006); });
    }
    pn_set(pv_arr, ({ PVal _l5007 = pv_j; PVal _r5007 = pn_int(1LL); pn_add(_l5007, _r5007); }), pv_key);
    pv_i = ({ PVal _l5008 = pv_i; PVal _r5008 = pn_int(1LL); pn_add(_l5008, _r5008); });
  }
  return pn_null();
}

int main(int argc, char **argv) {
  pn_argc = argc;
  pn_argv = argv;
  pv_chk_export_cache = pn_dict_new();
  pv_SHA_MASK = pn_int(4294967295LL);
  pv_SHA_K = ({ PVal _l5009 = pn_list_new(); pn_list_push(_l5009, pn_int(1116352408LL)); pn_list_push(_l5009, pn_int(1899447441LL)); pn_list_push(_l5009, pn_int(3049323471LL)); pn_list_push(_l5009, pn_int(3921009573LL)); pn_list_push(_l5009, pn_int(961987163LL)); pn_list_push(_l5009, pn_int(1508970993LL)); pn_list_push(_l5009, pn_int(2453635748LL)); pn_list_push(_l5009, pn_int(2870763221LL)); pn_list_push(_l5009, pn_int(3624381080LL)); pn_list_push(_l5009, pn_int(310598401LL)); pn_list_push(_l5009, pn_int(607225278LL)); pn_list_push(_l5009, pn_int(1426881987LL)); pn_list_push(_l5009, pn_int(1925078388LL)); pn_list_push(_l5009, pn_int(2162078206LL)); pn_list_push(_l5009, pn_int(2614888103LL)); pn_list_push(_l5009, pn_int(3248222580LL)); pn_list_push(_l5009, pn_int(3835390401LL)); pn_list_push(_l5009, pn_int(4022224774LL)); pn_list_push(_l5009, pn_int(264347078LL)); pn_list_push(_l5009, pn_int(604807628LL)); pn_list_push(_l5009, pn_int(770255983LL)); pn_list_push(_l5009, pn_int(1249150122LL)); pn_list_push(_l5009, pn_int(1555081692LL)); pn_list_push(_l5009, pn_int(1996064986LL)); pn_list_push(_l5009, pn_int(2554220882LL)); pn_list_push(_l5009, pn_int(2821834349LL)); pn_list_push(_l5009, pn_int(2952996808LL)); pn_list_push(_l5009, pn_int(3210313671LL)); pn_list_push(_l5009, pn_int(3336571891LL)); pn_list_push(_l5009, pn_int(3584528711LL)); pn_list_push(_l5009, pn_int(113926993LL)); pn_list_push(_l5009, pn_int(338241895LL)); pn_list_push(_l5009, pn_int(666307205LL)); pn_list_push(_l5009, pn_int(773529912LL)); pn_list_push(_l5009, pn_int(1294757372LL)); pn_list_push(_l5009, pn_int(1396182291LL)); pn_list_push(_l5009, pn_int(1695183700LL)); pn_list_push(_l5009, pn_int(1986661051LL)); pn_list_push(_l5009, pn_int(2177026350LL)); pn_list_push(_l5009, pn_int(2456956037LL)); pn_list_push(_l5009, pn_int(2730485921LL)); pn_list_push(_l5009, pn_int(2820302411LL)); pn_list_push(_l5009, pn_int(3259730800LL)); pn_list_push(_l5009, pn_int(3345764771LL)); pn_list_push(_l5009, pn_int(3516065817LL)); pn_list_push(_l5009, pn_int(3600352804LL)); pn_list_push(_l5009, pn_int(4094571909LL)); pn_list_push(_l5009, pn_int(275423344LL)); pn_list_push(_l5009, pn_int(430227734LL)); pn_list_push(_l5009, pn_int(506948616LL)); pn_list_push(_l5009, pn_int(659060556LL)); pn_list_push(_l5009, pn_int(883997877LL)); pn_list_push(_l5009, pn_int(958139571LL)); pn_list_push(_l5009, pn_int(1322822218LL)); pn_list_push(_l5009, pn_int(1537002063LL)); pn_list_push(_l5009, pn_int(1747873779LL)); pn_list_push(_l5009, pn_int(1955562222LL)); pn_list_push(_l5009, pn_int(2024104815LL)); pn_list_push(_l5009, pn_int(2227730452LL)); pn_list_push(_l5009, pn_int(2361852424LL)); pn_list_push(_l5009, pn_int(2428436474LL)); pn_list_push(_l5009, pn_int(2756734187LL)); pn_list_push(_l5009, pn_int(3204031479LL)); pn_list_push(_l5009, pn_int(3329325298LL)); _l5009; });
  pv_SHA_HEX = pn_str("0123456789abcdef");
  pv_VERSION = pn_str("5.3.0");
  pv_argv = pn_args();
  if (pn_truthy(({ PVal _o5010 = ({ PVal _o5011 = ({ PVal _l5012 = pn_len(pv_argv); PVal _r5012 = pn_int(0LL); pn_bool(pn_eq(_l5012, _r5012)); }); pn_truthy(_o5011) ? _o5011 : (({ PVal _l5013 = pn_get(pv_argv, pn_int(0LL)); PVal _r5013 = pn_str("--help"); pn_bool(pn_eq(_l5013, _r5013)); })); }); pn_truthy(_o5010) ? _o5010 : (({ PVal _l5014 = pn_get(pv_argv, pn_int(0LL)); PVal _r5014 = pn_str("-h"); pn_bool(pn_eq(_l5014, _r5014)); })); }))) {
    (void)(pf_print_usage());
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_cmd = pn_get(pv_argv, pn_int(0LL));
  if (pn_truthy(({ PVal _l5015 = pv_cmd; PVal _r5015 = pn_str("version"); pn_bool(pn_eq(_l5015, _r5015)); }))) {
    (void)(pn_print((PVal[]){({ PVal _l5016 = pn_str("pano "); PVal _r5016 = pv_VERSION; pn_add(_l5016, _r5016); })}, 1));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5017 = pv_cmd; PVal _r5017 = pn_str("mcp"); pn_bool(pn_eq(_l5017, _r5017)); }))) {
    (void)(pf_m14_run_mcp_server(pv_VERSION));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5018 = pv_cmd; PVal _r5018 = pn_str("lsp"); pn_bool(pn_eq(_l5018, _r5018)); }))) {
    (void)(pf_m15_run_lsp_server(pv_VERSION));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5019 = pv_cmd; PVal _r5019 = pn_str("pkg"); pn_bool(pn_eq(_l5019, _r5019)); }))) {
    (void)(pn_exit(pf_m16_run_pkg_cli(pv_argv)));
  }
  if (pn_truthy(({ PVal _l5020 = pv_cmd; PVal _r5020 = pn_str("repl"); pn_bool(pn_eq(_l5020, _r5020)); }))) {
    (void)(pn_print((PVal[]){({ PVal _l5021 = ({ PVal _l5022 = pn_str("pano "); PVal _r5022 = pv_VERSION; pn_add(_l5022, _r5022); }); PVal _r5021 = pn_str(" REPL \342\200\224 type :help for commands, :quit to exit"); pn_add(_l5021, _r5021); })}, 1));
    PVal pv_rt = pf_m10_vm_new_session();
    PVal pv_buf = pn_str("");
    PVal pv_depth = pn_int(0LL);
    while (pn_truthy(pn_bool(1))) {
      if (pn_truthy(({ PVal _l5023 = pv_depth; PVal _r5023 = pn_int(0LL); pn_bool(pn_cmp(_l5023, _r5023) > 0); }))) {
        (void)(pn_stdout_raw(pn_str("... ")));
      } else {
        (void)(pn_stdout_raw(pn_str("pano> ")));
      }
      PVal pv_line = pn_stdin_line();
      if (pn_truthy(({ PVal _l5024 = pv_line; PVal _r5024 = pn_null(); pn_bool(pn_eq(_l5024, _r5024)); }))) {
        (void)(pn_print((PVal[]){pn_str("")}, 1));
        break;
      }
      PVal pv_tr = pn_trim(pv_line);
      if (pn_truthy(({ PVal _l5025 = pv_depth; PVal _r5025 = pn_int(0LL); pn_bool(pn_eq(_l5025, _r5025)); }))) {
        if (pn_truthy(({ PVal _l5026 = pn_len(pv_tr); PVal _r5026 = pn_int(0LL); pn_bool(pn_eq(_l5026, _r5026)); }))) {
          continue;
        }
        if (pn_truthy(({ PVal _o5027 = ({ PVal _o5028 = ({ PVal _l5029 = pv_tr; PVal _r5029 = pn_str(":quit"); pn_bool(pn_eq(_l5029, _r5029)); }); pn_truthy(_o5028) ? _o5028 : (({ PVal _l5030 = pv_tr; PVal _r5030 = pn_str(":exit"); pn_bool(pn_eq(_l5030, _r5030)); })); }); pn_truthy(_o5027) ? _o5027 : (({ PVal _l5031 = pv_tr; PVal _r5031 = pn_str(":q"); pn_bool(pn_eq(_l5031, _r5031)); })); }))) {
          break;
        }
        if (pn_truthy(({ PVal _l5032 = pv_tr; PVal _r5032 = pn_str(":help"); pn_bool(pn_eq(_l5032, _r5032)); }))) {
          (void)(pn_print((PVal[]){pn_str("REPL commands: :help  :vars  :reset  :quit")}, 1));
          continue;
        }
        if (pn_truthy(({ PVal _l5033 = pv_tr; PVal _r5033 = pn_str(":reset"); pn_bool(pn_eq(_l5033, _r5033)); }))) {
          pv_rt = pf_m10_vm_new_session();
          (void)(pn_print((PVal[]){pn_str("session reset")}, 1));
          continue;
        }
        if (pn_truthy(({ PVal _l5034 = pv_tr; PVal _r5034 = pn_str(":vars"); pn_bool(pn_eq(_l5034, _r5034)); }))) {
          PVal pv_top = pn_get(pn_get(pv_rt, pn_str("envs")), pn_int(0LL));
          PVal pv_names = pn_list_new();
          { PVal _it5035 = pn_iter_keys(pv_top); for (int64_t _i5035 = 0; _i5035 < _it5035.u.l->len; _i5035++) { PVal pv_vn = _it5035.u.l->items[_i5035];
            (void)(pn_list_push(pv_names, pv_vn));
          } }
          PVal pv_fns = pn_list_new();
          { PVal _it5036 = pn_iter_keys(pn_get(pv_rt, pn_str("funcs"))); for (int64_t _i5036 = 0; _i5036 < _it5036.u.l->len; _i5036++) { PVal pv_fnm = _it5036.u.l->items[_i5036];
            (void)(pn_list_push(pv_fns, pv_fnm));
          } }
          (void)(pn_print((PVal[]){({ PVal _l5037 = pn_str("vars: "); PVal _r5037 = pn_join(pv_names, pn_str(", ")); pn_add(_l5037, _r5037); })}, 1));
          (void)(pn_print((PVal[]){({ PVal _l5038 = pn_str("funcs: "); PVal _r5038 = pn_join(pv_fns, pn_str(", ")); pn_add(_l5038, _r5038); })}, 1));
          continue;
        }
      }
      pv_buf = ({ PVal _l5039 = ({ PVal _l5040 = pv_buf; PVal _r5040 = pv_line; pn_add(_l5040, _r5040); }); PVal _r5039 = pn_str("\n"); pn_add(_l5039, _r5039); });
      pv_depth = ({ PVal _l5041 = pv_depth; PVal _r5041 = pf_repl_brace_delta(pv_line); pn_add(_l5041, _r5041); });
      if (pn_truthy(({ PVal _l5042 = pv_depth; PVal _r5042 = pn_int(0LL); pn_bool(pn_cmp(_l5042, _r5042) < 0); }))) {
        pv_depth = pn_int(0LL);
      }
      if (pn_truthy(({ PVal _l5043 = pv_depth; PVal _r5043 = pn_int(0LL); pn_bool(pn_cmp(_l5043, _r5043) > 0); }))) {
        continue;
      }
      PVal pv_rctx = pf_m1_make_context(pn_str("<repl>"), pv_buf);
      PVal pv_rprog = pf_m4_parse(pv_rctx, pf_m2_tokenize(pv_rctx));
      pv_buf = pn_str("");
      if (pn_truthy(({ PVal _l5044 = pn_get(pv_rctx, pn_str("errors")); PVal _r5044 = pn_int(0LL); pn_bool(pn_cmp(_l5044, _r5044) > 0); }))) {
        (void)(pn_print((PVal[]){pf_m1_format_human(pv_rctx)}, 1));
        continue;
      }
      PVal pv_res = pf_m10_vm_eval_program(pv_rt, pv_rprog);
      if (pn_truthy(pn_bool(!pn_truthy(pn_get(pv_res, pn_str("ok")))))) {
        (void)(pn_print((PVal[]){({ PVal _l5045 = pn_str("error: "); PVal _r5045 = pn_to_str(pn_get(pv_res, pn_str("err"))); pn_add(_l5045, _r5045); })}, 1));
      } else {
        if (pn_truthy(({ PVal _l5046 = pn_get(pv_res, pn_str("value")); PVal _r5046 = pn_null(); pn_bool(!pn_eq(_l5046, _r5046)); }))) {
          (void)(pn_print((PVal[]){pn_to_str(pn_get(pv_res, pn_str("value")))}, 1));
        }
      }
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5047 = pv_cmd; PVal _r5047 = pn_str("test"); pn_bool(pn_eq(_l5047, _r5047)); }))) {
    if (pn_truthy(({ PVal _l5048 = pn_len(pv_argv); PVal _r5048 = pn_int(2LL); pn_bool(pn_cmp(_l5048, _r5048) < 0); }))) {
      (void)(pn_print((PVal[]){pn_str("usage: pano test <file|dir ...>")}, 1));
      (void)(pn_exit(pn_int(2LL)));
    }
    PVal pv_targets = pn_list_new();
    PVal pv_ai = pn_int(1LL);
    while (pn_truthy(({ PVal _l5049 = pv_ai; PVal _r5049 = pn_len(pv_argv); pn_bool(pn_cmp(_l5049, _r5049) < 0); }))) {
      PVal pv_argp = pn_get(pv_argv, pv_ai);
      if (pn_truthy(pn_fs_is_dir(pv_argp))) {
        PVal pv_entries = pn_list_dir(pv_argp);
        (void)(pf_sort_strings(pv_entries));
        PVal pv_ei = pn_int(0LL);
        while (pn_truthy(({ PVal _l5050 = pv_ei; PVal _r5050 = pn_len(pv_entries); pn_bool(pn_cmp(_l5050, _r5050) < 0); }))) {
          PVal pv_nm = pn_get(pv_entries, pv_ei);
          if (pn_truthy(({ PVal _a5051 = pn_starts_with(pv_nm, pn_str("test_")); pn_truthy(_a5051) ? (pn_ends_with(pv_nm, pn_str(".pn"))) : _a5051; }))) {
            if (pn_truthy(pn_ends_with(pv_argp, pn_str("/")))) {
              (void)(pn_list_push(pv_targets, ({ PVal _l5052 = pv_argp; PVal _r5052 = pv_nm; pn_add(_l5052, _r5052); })));
            } else {
              (void)(pn_list_push(pv_targets, ({ PVal _l5053 = ({ PVal _l5054 = pv_argp; PVal _r5054 = pn_str("/"); pn_add(_l5054, _r5054); }); PVal _r5053 = pv_nm; pn_add(_l5053, _r5053); })));
            }
          }
          pv_ei = ({ PVal _l5055 = pv_ei; PVal _r5055 = pn_int(1LL); pn_add(_l5055, _r5055); });
        }
      } else {
        (void)(pn_list_push(pv_targets, pv_argp));
      }
      pv_ai = ({ PVal _l5056 = pv_ai; PVal _r5056 = pn_int(1LL); pn_add(_l5056, _r5056); });
    }
    PVal pv_passed = pn_int(0LL);
    PVal pv_failed = pn_int(0LL);
    PVal pv_ti = pn_int(0LL);
    while (pn_truthy(({ PVal _l5057 = pv_ti; PVal _r5057 = pn_len(pv_targets); pn_bool(pn_cmp(_l5057, _r5057) < 0); }))) {
      PVal pv_tpath = pn_get(pv_targets, pv_ti);
      if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_tpath))))) {
        (void)(pn_print((PVal[]){({ PVal _l5058 = ({ PVal _l5059 = pn_str("FAIL  "); PVal _r5059 = pv_tpath; pn_add(_l5059, _r5059); }); PVal _r5058 = pn_str(": file not found"); pn_add(_l5058, _r5058); })}, 1));
        pv_failed = ({ PVal _l5060 = pv_failed; PVal _r5060 = pn_int(1LL); pn_add(_l5060, _r5060); });
        pv_ti = ({ PVal _l5061 = pv_ti; PVal _r5061 = pn_int(1LL); pn_add(_l5061, _r5061); });
        continue;
      }
      PVal pv_tctx = pf_m1_make_context(pv_tpath, pn_read_file(pv_tpath));
      PVal pv_tprog = pf_m4_parse(pv_tctx, pf_m2_tokenize(pv_tctx));
      (void)(pf_m6_check(pv_tctx, pv_tprog));
      if (pn_truthy(({ PVal _l5062 = pn_get(pv_tctx, pn_str("errors")); PVal _r5062 = pn_int(0LL); pn_bool(pn_cmp(_l5062, _r5062) > 0); }))) {
        (void)(pn_print((PVal[]){({ PVal _l5063 = ({ PVal _l5064 = ({ PVal _l5065 = pn_str("FAIL  "); PVal _r5065 = pv_tpath; pn_add(_l5065, _r5065); }); PVal _r5064 = pn_str(":\n"); pn_add(_l5064, _r5064); }); PVal _r5063 = pf_m1_format_human(pv_tctx); pn_add(_l5063, _r5063); })}, 1));
        pv_failed = ({ PVal _l5066 = pv_failed; PVal _r5066 = pn_int(1LL); pn_add(_l5066, _r5066); });
        pv_ti = ({ PVal _l5067 = pv_ti; PVal _r5067 = pn_int(1LL); pn_add(_l5067, _r5067); });
        continue;
      }
      PVal pv_tc = ({ PVal _l5068 = ({ PVal _l5069 = pn_str("/tmp/pano_cli_test_"); PVal _r5069 = pn_to_str(pn_getpid()); pn_add(_l5069, _r5069); }); PVal _r5068 = pn_str(".c"); pn_add(_l5068, _r5068); });
      PVal pv_tb = ({ PVal _l5070 = pn_str("/tmp/pano_cli_test_"); PVal _r5070 = pn_to_str(pn_getpid()); pn_add(_l5070, _r5070); });
      PVal pv_c_bundle = pn_str("");
      if (pn_truthy(pf_m7_can_emit_fast(pv_tprog))) {
        pv_c_bundle = pf_m7_emit_c(pv_tprog);
      } else {
        pv_c_bundle = pf_m8_emit_full_bundle(pv_tpath);
      }
      (void)(pn_write_file(pv_tc, pv_c_bundle));
      PVal pv_cr = pn_process_run(({ PVal _l5071 = ({ PVal _l5072 = ({ PVal _l5073 = ({ PVal _l5074 = pn_str("gcc -O0 -pipe "); PVal _r5074 = pv_tc; pn_add(_l5074, _r5074); }); PVal _r5073 = pn_str(" -lm -o "); pn_add(_l5073, _r5073); }); PVal _r5072 = pv_tb; pn_add(_l5072, _r5072); }); PVal _r5071 = pn_str(" 2>&1"); pn_add(_l5071, _r5071); }));
      if (pn_truthy(({ PVal _l5075 = pn_get(pv_cr, pn_str("code")); PVal _r5075 = pn_int(0LL); pn_bool(!pn_eq(_l5075, _r5075)); }))) {
        (void)(pn_print((PVal[]){({ PVal _l5076 = ({ PVal _l5077 = ({ PVal _l5078 = pn_str("FAIL  "); PVal _r5078 = pv_tpath; pn_add(_l5078, _r5078); }); PVal _r5077 = pn_str(": compile failed\n"); pn_add(_l5077, _r5077); }); PVal _r5076 = pn_get(pv_cr, pn_str("stdout")); pn_add(_l5076, _r5076); })}, 1));
        (void)(pn_fs_remove(pv_tc));
        pv_failed = ({ PVal _l5079 = pv_failed; PVal _r5079 = pn_int(1LL); pn_add(_l5079, _r5079); });
        pv_ti = ({ PVal _l5080 = pv_ti; PVal _r5080 = pn_int(1LL); pn_add(_l5080, _r5080); });
        continue;
      }
      PVal pv_rr = pn_process_run(({ PVal _l5081 = pv_tb; PVal _r5081 = pn_str(" 2>&1"); pn_add(_l5081, _r5081); }));
      (void)(pn_fs_remove(pv_tc));
      (void)(pn_fs_remove(pv_tb));
      if (pn_truthy(({ PVal _l5082 = pn_get(pv_rr, pn_str("code")); PVal _r5082 = pn_int(0LL); pn_bool(pn_eq(_l5082, _r5082)); }))) {
        (void)(pn_print((PVal[]){({ PVal _l5083 = pn_str("PASS  "); PVal _r5083 = pv_tpath; pn_add(_l5083, _r5083); })}, 1));
        pv_passed = ({ PVal _l5084 = pv_passed; PVal _r5084 = pn_int(1LL); pn_add(_l5084, _r5084); });
      } else {
        (void)(pn_print((PVal[]){({ PVal _l5085 = ({ PVal _l5086 = ({ PVal _l5087 = pn_str("FAIL  "); PVal _r5087 = pv_tpath; pn_add(_l5087, _r5087); }); PVal _r5086 = pn_str(":\n"); pn_add(_l5086, _r5086); }); PVal _r5085 = pn_get(pv_rr, pn_str("stdout")); pn_add(_l5085, _r5085); })}, 1));
        pv_failed = ({ PVal _l5088 = pv_failed; PVal _r5088 = pn_int(1LL); pn_add(_l5088, _r5088); });
      }
      pv_ti = ({ PVal _l5089 = pv_ti; PVal _r5089 = pn_int(1LL); pn_add(_l5089, _r5089); });
    }
    (void)(pn_print((PVal[]){({ PVal _l5090 = ({ PVal _l5091 = ({ PVal _l5092 = ({ PVal _l5093 = pn_str("test summary: "); PVal _r5093 = pn_to_str(pv_passed); pn_add(_l5093, _r5093); }); PVal _r5092 = pn_str(" passed, "); pn_add(_l5092, _r5092); }); PVal _r5091 = pn_to_str(pv_failed); pn_add(_l5091, _r5091); }); PVal _r5090 = pn_str(" failed"); pn_add(_l5090, _r5090); })}, 1));
    if (pn_truthy(({ PVal _l5094 = pv_failed; PVal _r5094 = pn_int(0LL); pn_bool(pn_cmp(_l5094, _r5094) > 0); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5095 = pv_cmd; PVal _r5095 = pn_str("syntax"); pn_bool(pn_eq(_l5095, _r5095)); }))) {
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
  if (pn_truthy(({ PVal _l5096 = pv_cmd; PVal _r5096 = pn_str("doctor"); pn_bool(pn_eq(_l5096, _r5096)); }))) {
    (void)(pn_print((PVal[]){({ PVal _l5097 = ({ PVal _l5098 = pn_str("pano "); PVal _r5098 = pv_VERSION; pn_add(_l5098, _r5098); }); PVal _r5097 = pn_str(" (Stage-2 self-hosted native binary)"); pn_add(_l5097, _r5097); })}, 1));
    (void)(pn_print((PVal[]){pn_str("  compiler: pure Pano (.pn) \342\200\224 zero Python runtime")}, 1));
    PVal pv_std_count = pn_int(0LL);
    if (pn_truthy(pn_fs_is_dir(pn_str("std")))) {
      PVal pv_entries = pn_list_dir(pn_str("std"));
      pv_std_count = pn_len(pv_entries);
    }
    (void)(pn_print((PVal[]){({ PVal _l5099 = pn_str("  std modules detected: "); PVal _r5099 = pn_to_str(pv_std_count); pn_add(_l5099, _r5099); })}, 1));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5100 = pn_len(pv_argv); PVal _r5100 = pn_int(2LL); pn_bool(pn_cmp(_l5100, _r5100) < 0); }))) {
    (void)(pn_print((PVal[]){pn_str("error: missing input file path")}, 1));
    (void)(pf_print_usage());
    (void)(pn_exit(pn_int(2LL)));
  }
  if (pn_truthy(({ PVal _a5101 = ({ PVal _l5102 = pv_cmd; PVal _r5102 = pn_str("check"); pn_bool(pn_eq(_l5102, _r5102)); }); pn_truthy(_a5101) ? (({ PVal _l5103 = pn_get(pv_argv, pn_int(1LL)); PVal _r5103 = pn_str("--batch"); pn_bool(pn_eq(_l5103, _r5103)); })) : _a5101; }))) {
    PVal pv_t_all = pn_now();
    PVal pv_total_errors = pn_int(0LL);
    PVal pv_total_warnings = pn_int(0LL);
    PVal pv_checked = pn_int(0LL);
    PVal pv_fi = pn_int(2LL);
    while (pn_truthy(({ PVal _l5104 = pv_fi; PVal _r5104 = pn_len(pv_argv); pn_bool(pn_cmp(_l5104, _r5104) < 0); }))) {
      PVal pv_fpath = pn_get(pv_argv, pv_fi);
      if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_fpath))))) {
        (void)(pn_print((PVal[]){({ PVal _l5105 = pn_str("error: file not found: "); PVal _r5105 = pv_fpath; pn_add(_l5105, _r5105); })}, 1));
        pv_total_errors = ({ PVal _l5106 = pv_total_errors; PVal _r5106 = pn_int(1LL); pn_add(_l5106, _r5106); });
        pv_fi = ({ PVal _l5107 = pv_fi; PVal _r5107 = pn_int(1LL); pn_add(_l5107, _r5107); });
        continue;
      }
      PVal pv_src = pn_read_file(pv_fpath);
      PVal pv_fctx = pf_m1_make_context(pv_fpath, pv_src);
      PVal pv_ftoks = pf_m2_tokenize(pv_fctx);
      PVal pv_fprog = pf_m4_parse(pv_fctx, pv_ftoks);
      (void)(pf_m6_check(pv_fctx, pv_fprog));
      if (pn_truthy(({ PVal _o5108 = ({ PVal _l5109 = pn_get(pv_fctx, pn_str("errors")); PVal _r5109 = pn_int(0LL); pn_bool(pn_cmp(_l5109, _r5109) > 0); }); pn_truthy(_o5108) ? _o5108 : (({ PVal _l5110 = pn_get(pv_fctx, pn_str("warnings")); PVal _r5110 = pn_int(0LL); pn_bool(pn_cmp(_l5110, _r5110) > 0); })); }))) {
        PVal pv_rep = pf_m1_format_human(pv_fctx);
        if (pn_truthy(({ PVal _l5111 = pn_len(pv_rep); PVal _r5111 = pn_int(0LL); pn_bool(pn_cmp(_l5111, _r5111) > 0); }))) {
          (void)(pn_print((PVal[]){pv_rep}, 1));
        }
      }
      pv_total_errors = ({ PVal _l5112 = pv_total_errors; PVal _r5112 = pn_get(pv_fctx, pn_str("errors")); pn_add(_l5112, _r5112); });
      pv_total_warnings = ({ PVal _l5113 = pv_total_warnings; PVal _r5113 = pn_get(pv_fctx, pn_str("warnings")); pn_add(_l5113, _r5113); });
      pv_checked = ({ PVal _l5114 = pv_checked; PVal _r5114 = pn_int(1LL); pn_add(_l5114, _r5114); });
      pv_fi = ({ PVal _l5115 = pv_fi; PVal _r5115 = pn_int(1LL); pn_add(_l5115, _r5115); });
    }
    PVal pv_dt_all = ({ PVal _l5116 = ({ PVal _l5117 = pn_now(); PVal _r5117 = pv_t_all; pn_sub(_l5117, _r5117); }); PVal _r5116 = pn_float(1000.0); pn_mul(_l5116, _r5116); });
    (void)(pn_print((PVal[]){({ PVal _l5118 = ({ PVal _l5119 = ({ PVal _l5120 = ({ PVal _l5121 = ({ PVal _l5122 = ({ PVal _l5123 = ({ PVal _l5124 = ({ PVal _l5125 = pn_str("checked "); PVal _r5125 = pn_to_str(pv_checked); pn_add(_l5125, _r5125); }); PVal _r5124 = pn_str(" file(s) in "); pn_add(_l5124, _r5124); }); PVal _r5123 = pn_to_str(pv_dt_all); pn_add(_l5123, _r5123); }); PVal _r5122 = pn_str(" ms \342\200\224 "); pn_add(_l5122, _r5122); }); PVal _r5121 = pn_to_str(pv_total_errors); pn_add(_l5121, _r5121); }); PVal _r5120 = pn_str(" error(s), "); pn_add(_l5120, _r5120); }); PVal _r5119 = pn_to_str(pv_total_warnings); pn_add(_l5119, _r5119); }); PVal _r5118 = pn_str(" warning(s)"); pn_add(_l5118, _r5118); })}, 1));
    if (pn_truthy(({ PVal _l5126 = pv_total_errors; PVal _r5126 = pn_int(0LL); pn_bool(pn_cmp(_l5126, _r5126) > 0); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_path = pn_get(pv_argv, pn_int(1LL));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_path))))) {
    (void)(pn_print((PVal[]){({ PVal _l5127 = pn_str("error: file not found: "); PVal _r5127 = pv_path; pn_add(_l5127, _r5127); })}, 1));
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
  while (pn_truthy(({ PVal _l5128 = pv_i; PVal _r5128 = pn_len(pv_argv); pn_bool(pn_cmp(_l5128, _r5128) < 0); }))) {
    if (pn_truthy(({ PVal _l5129 = pn_get(pv_argv, pv_i); PVal _r5129 = pn_str("--json"); pn_bool(pn_eq(_l5129, _r5129)); }))) {
      pv_as_json = pn_bool(1);
    } else {
      if (pn_truthy(({ PVal _l5130 = pn_get(pv_argv, pv_i); PVal _r5130 = pn_str("--strict"); pn_bool(pn_eq(_l5130, _r5130)); }))) {
        pv_strict = pn_bool(1);
      } else {
        if (pn_truthy(({ PVal _o5131 = ({ PVal _l5132 = pn_get(pv_argv, pv_i); PVal _r5132 = pn_str("--quiet"); pn_bool(pn_eq(_l5132, _r5132)); }); pn_truthy(_o5131) ? _o5131 : (({ PVal _l5133 = pn_get(pv_argv, pv_i); PVal _r5133 = pn_str("-q"); pn_bool(pn_eq(_l5133, _r5133)); })); }))) {
          pv_quiet = pn_bool(1);
        } else {
          if (pn_truthy(({ PVal _l5134 = pn_get(pv_argv, pv_i); PVal _r5134 = pn_str("--write"); pn_bool(pn_eq(_l5134, _r5134)); }))) {
            pv_write_fmt = pn_bool(1);
          } else {
            if (pn_truthy(({ PVal _o5135 = ({ PVal _l5136 = pn_get(pv_argv, pv_i); PVal _r5136 = pn_str("--release"); pn_bool(pn_eq(_l5136, _r5136)); }); pn_truthy(_o5135) ? _o5135 : (({ PVal _l5137 = pn_get(pv_argv, pv_i); PVal _r5137 = pn_str("-O"); pn_bool(pn_eq(_l5137, _r5137)); })); }))) {
              pv_release = pn_bool(1);
            } else {
              if (pn_truthy(({ PVal _a5138 = ({ PVal _l5139 = pn_get(pv_argv, pv_i); PVal _r5139 = pn_str("-o"); pn_bool(pn_eq(_l5139, _r5139)); }); pn_truthy(_a5138) ? (({ PVal _l5140 = ({ PVal _l5141 = pv_i; PVal _r5141 = pn_int(1LL); pn_add(_l5141, _r5141); }); PVal _r5140 = pn_len(pv_argv); pn_bool(pn_cmp(_l5140, _r5140) < 0); })) : _a5138; }))) {
                pv_out_path = pn_get(pv_argv, ({ PVal _l5142 = pv_i; PVal _r5142 = pn_int(1LL); pn_add(_l5142, _r5142); }));
                pv_i = ({ PVal _l5143 = pv_i; PVal _r5143 = pn_int(1LL); pn_add(_l5143, _r5143); });
              } else {
                if (pn_truthy(({ PVal _l5144 = pn_get(pv_argv, pv_i); PVal _r5144 = pn_str("--web"); pn_bool(pn_eq(_l5144, _r5144)); }))) {
                  pv_web_mode = pn_bool(1);
                } else {
                  if (pn_truthy(({ PVal _a5145 = ({ PVal _l5146 = pn_get(pv_argv, pv_i); PVal _r5146 = pn_str("--title"); pn_bool(pn_eq(_l5146, _r5146)); }); pn_truthy(_a5145) ? (({ PVal _l5147 = ({ PVal _l5148 = pv_i; PVal _r5148 = pn_int(1LL); pn_add(_l5148, _r5148); }); PVal _r5147 = pn_len(pv_argv); pn_bool(pn_cmp(_l5147, _r5147) < 0); })) : _a5145; }))) {
                    pv_web_title = pn_get(pv_argv, ({ PVal _l5149 = pv_i; PVal _r5149 = pn_int(1LL); pn_add(_l5149, _r5149); }));
                    pv_i = ({ PVal _l5150 = pv_i; PVal _r5150 = pn_int(1LL); pn_add(_l5150, _r5150); });
                  } else {
                    if (pn_truthy(({ PVal _a5151 = ({ PVal _l5152 = pn_get(pv_argv, pv_i); PVal _r5152 = pn_str("--width"); pn_bool(pn_eq(_l5152, _r5152)); }); pn_truthy(_a5151) ? (({ PVal _l5153 = ({ PVal _l5154 = pv_i; PVal _r5154 = pn_int(1LL); pn_add(_l5154, _r5154); }); PVal _r5153 = pn_len(pv_argv); pn_bool(pn_cmp(_l5153, _r5153) < 0); })) : _a5151; }))) {
                      pv_web_width = pn_to_int(pn_get(pv_argv, ({ PVal _l5155 = pv_i; PVal _r5155 = pn_int(1LL); pn_add(_l5155, _r5155); })));
                      pv_i = ({ PVal _l5156 = pv_i; PVal _r5156 = pn_int(1LL); pn_add(_l5156, _r5156); });
                    } else {
                      if (pn_truthy(({ PVal _a5157 = ({ PVal _l5158 = pn_get(pv_argv, pv_i); PVal _r5158 = pn_str("--height"); pn_bool(pn_eq(_l5158, _r5158)); }); pn_truthy(_a5157) ? (({ PVal _l5159 = ({ PVal _l5160 = pv_i; PVal _r5160 = pn_int(1LL); pn_add(_l5160, _r5160); }); PVal _r5159 = pn_len(pv_argv); pn_bool(pn_cmp(_l5159, _r5159) < 0); })) : _a5157; }))) {
                        pv_web_height = pn_to_int(pn_get(pv_argv, ({ PVal _l5161 = pv_i; PVal _r5161 = pn_int(1LL); pn_add(_l5161, _r5161); })));
                        pv_i = ({ PVal _l5162 = pv_i; PVal _r5162 = pn_int(1LL); pn_add(_l5162, _r5162); });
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
    pv_i = ({ PVal _l5163 = pv_i; PVal _r5163 = pn_int(1LL); pn_add(_l5163, _r5163); });
  }
  pv_source = pn_read_file(pv_path);
  if (pn_truthy(({ PVal _l5164 = pv_cmd; PVal _r5164 = pn_str("doc"); pn_bool(pn_eq(_l5164, _r5164)); }))) {
    PVal pv_lines = pn_split(pv_source, pn_str("\n"));
    (void)(pn_print((PVal[]){({ PVal _l5165 = pn_str("# "); PVal _r5165 = pv_path; pn_add(_l5165, _r5165); })}, 1));
    PVal pv_li = pn_int(0LL);
    while (pn_truthy(({ PVal _l5166 = pv_li; PVal _r5166 = pn_len(pv_lines); pn_bool(pn_cmp(_l5166, _r5166) < 0); }))) {
      PVal pv_tr = pn_trim(pn_get(pv_lines, pv_li));
      if (pn_truthy(({ PVal _o5167 = pn_starts_with(pv_tr, pn_str("export fn ")); pn_truthy(_o5167) ? _o5167 : (pn_starts_with(pv_tr, pn_str("export let "))); }))) {
        PVal pv_sig = pv_tr;
        PVal pv_brace = pn_index_of(pv_sig, pn_str("{"));
        if (pn_truthy(({ PVal _l5168 = pv_brace; PVal _r5168 = pn_int(0LL); pn_bool(pn_cmp(_l5168, _r5168) > 0); }))) {
          pv_sig = pn_trim(pn_substring(pv_sig, pn_int(0LL), pv_brace));
        }
        (void)(pn_print((PVal[]){({ PVal _l5169 = pn_str("  "); PVal _r5169 = pv_sig; pn_add(_l5169, _r5169); })}, 1));
      }
      pv_li = ({ PVal _l5170 = pv_li; PVal _r5170 = pn_int(1LL); pn_add(_l5170, _r5170); });
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5171 = pv_cmd; PVal _r5171 = pn_str("fmt"); pn_bool(pn_eq(_l5171, _r5171)); }))) {
    PVal pv_formatted = pf_m13_format_source(pv_source);
    if (pn_truthy(pv_write_fmt)) {
      (void)(pn_write_file(pv_path, pv_formatted));
    } else {
      (void)(pn_stdout_raw(pv_formatted));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_t0 = pn_now();
  pv_ctx = pf_m1_make_context(pv_path, pv_source);
  pv_tokens = pf_m2_tokenize(pv_ctx);
  if (pn_truthy(({ PVal _l5172 = pv_cmd; PVal _r5172 = pn_str("lex"); pn_bool(pn_eq(_l5172, _r5172)); }))) {
    PVal pv_k = pn_int(0LL);
    while (pn_truthy(({ PVal _l5173 = pv_k; PVal _r5173 = pn_len(pv_tokens); pn_bool(pn_cmp(_l5173, _r5173) < 0); }))) {
      PVal pv_tk = pn_get(pv_tokens, pv_k);
      (void)(pn_print((PVal[]){({ PVal _l5174 = ({ PVal _l5175 = ({ PVal _l5176 = ({ PVal _l5177 = ({ PVal _l5178 = ({ PVal _l5179 = pn_to_str(pn_get(pv_tk, pn_str("line"))); PVal _r5179 = pn_str(":"); pn_add(_l5179, _r5179); }); PVal _r5178 = pn_to_str(pn_get(pv_tk, pn_str("col"))); pn_add(_l5178, _r5178); }); PVal _r5177 = pn_str(" "); pn_add(_l5177, _r5177); }); PVal _r5176 = pn_get(pv_tk, pn_str("kind")); pn_add(_l5176, _r5176); }); PVal _r5175 = pn_str(" "); pn_add(_l5175, _r5175); }); PVal _r5174 = pn_get(pv_tk, pn_str("value")); pn_add(_l5174, _r5174); })}, 1));
      pv_k = ({ PVal _l5180 = pv_k; PVal _r5180 = pn_int(1LL); pn_add(_l5180, _r5180); });
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_prog = pf_m4_parse(pv_ctx, pv_tokens);
  if (pn_truthy(({ PVal _l5181 = pv_cmd; PVal _r5181 = pn_str("ast"); pn_bool(pn_eq(_l5181, _r5181)); }))) {
    (void)(pn_print((PVal[]){pf_m5_summarize_program(pv_prog)}, 1));
    (void)(pn_exit(pn_int(0LL)));
  }
  (void)(pf_m6_check(pv_ctx, pv_prog));
  pv_elapsed_ms = ({ PVal _l5182 = ({ PVal _l5183 = pn_now(); PVal _r5183 = pv_t0; pn_sub(_l5183, _r5183); }); PVal _r5182 = pn_float(1000.0); pn_mul(_l5182, _r5182); });
  if (pn_truthy(({ PVal _o5184 = ({ PVal _o5185 = ({ PVal _l5186 = pv_cmd; PVal _r5186 = pn_str("check"); pn_bool(pn_eq(_l5186, _r5186)); }); pn_truthy(_o5185) ? _o5185 : (({ PVal _l5187 = pv_cmd; PVal _r5187 = pn_str("lint"); pn_bool(pn_eq(_l5187, _r5187)); })); }); pn_truthy(_o5184) ? _o5184 : (({ PVal _l5188 = pv_cmd; PVal _r5188 = pn_str("verify"); pn_bool(pn_eq(_l5188, _r5188)); })); }))) {
    if (pn_truthy(pv_as_json)) {
      (void)(pn_print((PVal[]){pf_m1_format_json(pv_ctx, pv_elapsed_ms)}, 1));
    } else {
      PVal pv_report = pf_m1_format_human(pv_ctx);
      if (pn_truthy(({ PVal _l5189 = pn_len(pv_report); PVal _r5189 = pn_int(0LL); pn_bool(pn_cmp(_l5189, _r5189) > 0); }))) {
        (void)(pn_print((PVal[]){pv_report}, 1));
      }
      if (pn_truthy(pn_bool(!pn_truthy(pv_quiet)))) {
        (void)(pn_print((PVal[]){({ PVal _l5190 = ({ PVal _l5191 = ({ PVal _l5192 = ({ PVal _l5193 = ({ PVal _l5194 = ({ PVal _l5195 = ({ PVal _l5196 = ({ PVal _l5197 = ({ PVal _l5198 = pv_cmd; PVal _r5198 = pn_str(" "); pn_add(_l5198, _r5198); }); PVal _r5197 = pv_path; pn_add(_l5197, _r5197); }); PVal _r5196 = pn_str(" in "); pn_add(_l5196, _r5196); }); PVal _r5195 = pn_to_str(pv_elapsed_ms); pn_add(_l5195, _r5195); }); PVal _r5194 = pn_str(" ms \342\200\224 "); pn_add(_l5194, _r5194); }); PVal _r5193 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l5193, _r5193); }); PVal _r5192 = pn_str(" error(s), "); pn_add(_l5192, _r5192); }); PVal _r5191 = pn_to_str(pn_get(pv_ctx, pn_str("warnings"))); pn_add(_l5191, _r5191); }); PVal _r5190 = pn_str(" warning(s)"); pn_add(_l5190, _r5190); })}, 1));
      }
    }
    PVal pv_fail_warn = ({ PVal _a5199 = ({ PVal _o5200 = pv_strict; pn_truthy(_o5200) ? _o5200 : (({ PVal _l5201 = pv_cmd; PVal _r5201 = pn_str("verify"); pn_bool(pn_eq(_l5201, _r5201)); })); }); pn_truthy(_a5199) ? (({ PVal _l5202 = pn_get(pv_ctx, pn_str("warnings")); PVal _r5202 = pn_int(0LL); pn_bool(pn_cmp(_l5202, _r5202) > 0); })) : _a5199; });
    if (pn_truthy(({ PVal _o5203 = ({ PVal _l5204 = pn_get(pv_ctx, pn_str("errors")); PVal _r5204 = pn_int(0LL); pn_bool(pn_cmp(_l5204, _r5204) > 0); }); pn_truthy(_o5203) ? _o5203 : (pv_fail_warn); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5205 = pv_cmd; PVal _r5205 = pn_str("explain"); pn_bool(pn_eq(_l5205, _r5205)); }))) {
    if (pn_truthy(pv_as_json)) {
      (void)(pn_print((PVal[]){pf_m1_format_json(pv_ctx, pv_elapsed_ms)}, 1));
    } else {
      (void)(pn_print((PVal[]){({ PVal _l5206 = pn_str("# Explain: "); PVal _r5206 = pv_path; pn_add(_l5206, _r5206); })}, 1));
      (void)(pn_print((PVal[]){pf_m5_summarize_program(pv_prog)}, 1));
      (void)(pn_print((PVal[]){({ PVal _l5207 = ({ PVal _l5208 = ({ PVal _l5209 = ({ PVal _l5210 = ({ PVal _l5211 = ({ PVal _l5212 = pn_str("diagnostics: "); PVal _r5212 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l5212, _r5212); }); PVal _r5211 = pn_str(" error(s), "); pn_add(_l5211, _r5211); }); PVal _r5210 = pn_to_str(pn_get(pv_ctx, pn_str("warnings"))); pn_add(_l5210, _r5210); }); PVal _r5209 = pn_str(" warning(s) ("); pn_add(_l5209, _r5209); }); PVal _r5208 = pn_to_str(pv_elapsed_ms); pn_add(_l5208, _r5208); }); PVal _r5207 = pn_str(" ms)"); pn_add(_l5207, _r5207); })}, 1));
      PVal pv_report = pf_m1_format_human(pv_ctx);
      if (pn_truthy(({ PVal _l5213 = pn_len(pv_report); PVal _r5213 = pn_int(0LL); pn_bool(pn_cmp(_l5213, _r5213) > 0); }))) {
        (void)(pn_print((PVal[]){pv_report}, 1));
      }
    }
    if (pn_truthy(({ PVal _l5214 = pn_get(pv_ctx, pn_str("errors")); PVal _r5214 = pn_int(0LL); pn_bool(pn_cmp(_l5214, _r5214) > 0); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5215 = pn_get(pv_ctx, pn_str("errors")); PVal _r5215 = pn_int(0LL); pn_bool(pn_cmp(_l5215, _r5215) > 0); }))) {
    PVal pv_report = pf_m1_format_human(pv_ctx);
    if (pn_truthy(({ PVal _l5216 = pn_len(pv_report); PVal _r5216 = pn_int(0LL); pn_bool(pn_cmp(_l5216, _r5216) > 0); }))) {
      (void)(pn_print((PVal[]){pv_report}, 1));
    }
    (void)(pn_print((PVal[]){({ PVal _l5217 = ({ PVal _l5218 = ({ PVal _l5219 = ({ PVal _l5220 = pn_str("aborted before compile \342\200\224 "); PVal _r5220 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l5220, _r5220); }); PVal _r5219 = pn_str(" error(s) caught in "); pn_add(_l5219, _r5219); }); PVal _r5218 = pn_to_str(pv_elapsed_ms); pn_add(_l5218, _r5218); }); PVal _r5217 = pn_str(" ms"); pn_add(_l5217, _r5217); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  if (pn_truthy(({ PVal _l5221 = pv_cmd; PVal _r5221 = pn_str("emit-js"); pn_bool(pn_eq(_l5221, _r5221)); }))) {
    PVal pv_js_src = pf_m11_emit_js_bundle(pv_path);
    if (pn_truthy(({ PVal _l5222 = pv_out_path; PVal _r5222 = pn_str(""); pn_bool(!pn_eq(_l5222, _r5222)); }))) {
      (void)(pn_write_file(pv_out_path, pv_js_src));
    } else {
      (void)(pn_print((PVal[]){pv_js_src}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _o5223 = ({ PVal _l5224 = pv_cmd; PVal _r5224 = pn_str("web"); pn_bool(pn_eq(_l5224, _r5224)); }); pn_truthy(_o5223) ? _o5223 : (({ PVal _a5225 = ({ PVal _l5226 = pv_cmd; PVal _r5226 = pn_str("build"); pn_bool(pn_eq(_l5226, _r5226)); }); pn_truthy(_a5225) ? (pv_web_mode) : _a5225; })); }))) {
    PVal pv_target_html = pv_out_path;
    if (pn_truthy(({ PVal _l5227 = pv_target_html; PVal _r5227 = pn_str(""); pn_bool(pn_eq(_l5227, _r5227)); }))) {
      if (pn_truthy(pn_ends_with(pv_path, pn_str(".pn")))) {
        pv_target_html = ({ PVal _l5228 = pn_substring(pv_path, pn_int(0LL), ({ PVal _l5229 = pn_len(pv_path); PVal _r5229 = pn_int(3LL); pn_sub(_l5229, _r5229); })); PVal _r5228 = pn_str(".html"); pn_add(_l5228, _r5228); });
      } else {
        pv_target_html = ({ PVal _l5230 = pv_path; PVal _r5230 = pn_str(".html"); pn_add(_l5230, _r5230); });
      }
    }
    PVal pv_html = pf_m11_emit_web_bundle(pv_path, pv_web_title, pv_web_width, pv_web_height);
    (void)(pn_write_file(pv_target_html, pv_html));
    if (pn_truthy(pn_bool(!pn_truthy(pv_quiet)))) {
      (void)(pn_print((PVal[]){({ PVal _l5231 = ({ PVal _l5232 = ({ PVal _l5233 = ({ PVal _l5234 = pn_str("built "); PVal _r5234 = pv_target_html; pn_add(_l5234, _r5234); }); PVal _r5233 = pn_str(" ("); pn_add(_l5233, _r5233); }); PVal _r5232 = pn_to_str(pn_fs_size(pv_target_html)); pn_add(_l5232, _r5232); }); PVal _r5231 = pn_str(" bytes, WebGL2)"); pn_add(_l5231, _r5231); })}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5235 = pv_cmd; PVal _r5235 = pn_str("emit-c"); pn_bool(pn_eq(_l5235, _r5235)); }))) {
    PVal pv_c_src = pf_m7_emit_c(pv_prog);
    if (pn_truthy(({ PVal _l5236 = pv_out_path; PVal _r5236 = pn_str(""); pn_bool(!pn_eq(_l5236, _r5236)); }))) {
      (void)(pn_write_file(pv_out_path, pv_c_src));
    } else {
      (void)(pn_print((PVal[]){pv_c_src}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5237 = pv_cmd; PVal _r5237 = pn_str("emit-full"); pn_bool(pn_eq(_l5237, _r5237)); }))) {
    PVal pv_full_c = pf_m8_emit_full_bundle(pv_path);
    if (pn_truthy(({ PVal _l5238 = pv_out_path; PVal _r5238 = pn_str(""); pn_bool(!pn_eq(_l5238, _r5238)); }))) {
      (void)(pn_write_file(pv_out_path, pv_full_c));
    } else {
      (void)(pn_print((PVal[]){pv_full_c}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5239 = pv_cmd; PVal _r5239 = pn_str("build"); pn_bool(pn_eq(_l5239, _r5239)); }))) {
    PVal pv_target_bin = pv_out_path;
    if (pn_truthy(({ PVal _l5240 = pv_target_bin; PVal _r5240 = pn_str(""); pn_bool(pn_eq(_l5240, _r5240)); }))) {
      if (pn_truthy(pn_ends_with(pv_path, pn_str(".pn")))) {
        pv_target_bin = pn_substring(pv_path, pn_int(0LL), ({ PVal _l5241 = pn_len(pv_path); PVal _r5241 = pn_int(3LL); pn_sub(_l5241, _r5241); }));
      } else {
        pv_target_bin = ({ PVal _l5242 = pv_path; PVal _r5242 = pn_str(".out"); pn_add(_l5242, _r5242); });
      }
    }
    PVal pv_tmp_c = ({ PVal _l5243 = ({ PVal _l5244 = pn_str("/tmp/pano_cli_build_"); PVal _r5244 = pn_to_str(pn_getpid()); pn_add(_l5244, _r5244); }); PVal _r5243 = pn_str(".c"); pn_add(_l5243, _r5243); });
    PVal pv_full_c = pn_str("");
    if (pn_truthy(pf_m7_can_emit_fast(pv_prog))) {
      pv_full_c = pf_m7_emit_c(pv_prog);
    } else {
      pv_full_c = pf_m8_emit_full_bundle(pv_path);
    }
    (void)(pn_write_file(pv_tmp_c, pv_full_c));
    PVal pv_flags = pn_str("-O0 -pipe");
    if (pn_truthy(pv_release)) {
      pv_flags = pn_str("-O3 -march=native -pipe");
    }
    PVal pv_bres = pn_process_run(({ PVal _l5245 = ({ PVal _l5246 = ({ PVal _l5247 = ({ PVal _l5248 = ({ PVal _l5249 = ({ PVal _l5250 = pn_str("gcc "); PVal _r5250 = pv_flags; pn_add(_l5250, _r5250); }); PVal _r5249 = pn_str(" "); pn_add(_l5249, _r5249); }); PVal _r5248 = pv_tmp_c; pn_add(_l5248, _r5248); }); PVal _r5247 = pn_str(" -lm -o "); pn_add(_l5247, _r5247); }); PVal _r5246 = pv_target_bin; pn_add(_l5246, _r5246); }); PVal _r5245 = pn_str(" 2>&1"); pn_add(_l5245, _r5245); }));
    (void)(pn_fs_remove(pv_tmp_c));
    if (pn_truthy(({ PVal _l5251 = pn_get(pv_bres, pn_str("code")); PVal _r5251 = pn_int(0LL); pn_bool(!pn_eq(_l5251, _r5251)); }))) {
      (void)(pn_print((PVal[]){({ PVal _l5252 = pn_str("error: C compile failed:\n"); PVal _r5252 = pn_get(pv_bres, pn_str("stdout")); pn_add(_l5252, _r5252); })}, 1));
      (void)(pn_exit(pn_int(1LL)));
    }
    if (pn_truthy(pn_bool(!pn_truthy(pv_quiet)))) {
      (void)(pn_print((PVal[]){({ PVal _l5253 = ({ PVal _l5254 = ({ PVal _l5255 = ({ PVal _l5256 = pn_str("built "); PVal _r5256 = pv_target_bin; pn_add(_l5256, _r5256); }); PVal _r5255 = pn_str(" ("); pn_add(_l5255, _r5255); }); PVal _r5254 = pn_to_str(pn_fs_size(pv_target_bin)); pn_add(_l5254, _r5254); }); PVal _r5253 = pn_str(" bytes)"); pn_add(_l5253, _r5253); })}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l5257 = pv_cmd; PVal _r5257 = pn_str("run"); pn_bool(pn_eq(_l5257, _r5257)); }))) {
    if (pn_truthy(pf_m7_can_emit_fast(pv_prog))) {
      PVal pv_rtc = ({ PVal _l5258 = ({ PVal _l5259 = pn_str("/tmp/pano_cli_run_"); PVal _r5259 = pn_to_str(pn_getpid()); pn_add(_l5259, _r5259); }); PVal _r5258 = pn_str(".c"); pn_add(_l5258, _r5258); });
      PVal pv_rtb = ({ PVal _l5260 = pn_str("/tmp/pano_cli_run_"); PVal _r5260 = pn_to_str(pn_getpid()); pn_add(_l5260, _r5260); });
      (void)(pn_write_file(pv_rtc, pf_m7_emit_c(pv_prog)));
      PVal pv_rcr = pn_process_run(({ PVal _l5261 = ({ PVal _l5262 = ({ PVal _l5263 = ({ PVal _l5264 = pn_str("gcc -O0 -pipe "); PVal _r5264 = pv_rtc; pn_add(_l5264, _r5264); }); PVal _r5263 = pn_str(" -lm -o "); pn_add(_l5263, _r5263); }); PVal _r5262 = pv_rtb; pn_add(_l5262, _r5262); }); PVal _r5261 = pn_str(" 2>&1"); pn_add(_l5261, _r5261); }));
      (void)(pn_fs_remove(pv_rtc));
      if (pn_truthy(({ PVal _l5265 = pn_get(pv_rcr, pn_str("code")); PVal _r5265 = pn_int(0LL); pn_bool(pn_eq(_l5265, _r5265)); }))) {
        PVal pv_rrr = pn_process_run(({ PVal _l5266 = pv_rtb; PVal _r5266 = pn_str(" 2>&1"); pn_add(_l5266, _r5266); }));
        (void)(pn_fs_remove(pv_rtb));
        (void)(pn_stdout_raw(pn_get(pv_rrr, pn_str("stdout"))));
        if (pn_truthy(({ PVal _l5267 = pn_get(pv_rrr, pn_str("code")); PVal _r5267 = pn_int(0LL); pn_bool(!pn_eq(_l5267, _r5267)); }))) {
          (void)(pn_exit(pn_int(1LL)));
        }
        (void)(pn_exit(pn_int(0LL)));
      }
      (void)(pn_fs_remove(pv_rtb));
    }
    (void)(pf_m10_execute(pv_prog));
    (void)(pn_exit(pn_int(0LL)));
  }
  (void)(pn_print((PVal[]){({ PVal _l5268 = ({ PVal _l5269 = pn_str("error: unknown command '"); PVal _r5269 = pv_cmd; pn_add(_l5269, _r5269); }); PVal _r5268 = pn_str("'"); pn_add(_l5268, _r5268); })}, 1));
  (void)(pf_print_usage());
  (void)(pn_exit(pn_int(2LL)));
  return 0;
}
