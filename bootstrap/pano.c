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
static PVal pn_slice(PVal obj, PVal start, PVal end) {
  if (obj.tag == PN_LIST) {
    int64_t n = obj.u.l->len;
    int64_t st = (start.tag == PN_NULL) ? 0 : start.u.i;
    int64_t en = (end.tag == PN_NULL) ? n : end.u.i;
    if (st < 0) st += n; if (en < 0) en += n;
    if (st < 0) st = 0; else if (st > n) st = n;
    if (en < 0) en = 0; else if (en > n) en = n;
    PVal out = pn_list_new_cap(en > st ? en - st : 8);
    if (en > st) { memcpy(out.u.l->items, obj.u.l->items + st, sizeof(PVal) * (size_t)(en - st)); out.u.l->len = en - st; }
    return out;
  }
  if (obj.tag == PN_STR) {
    int64_t n = (int64_t)pn_utf8_len(obj.u.s->data, obj.u.s->len);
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
  { PVal _rv = ({ PVal _d0 = pn_dict_new(); pn_dict_set(_d0, pn_str("path"), pv_path); pn_dict_set(_d0, pn_str("source"), pv_source); pn_dict_set(_d0, pn_str("lines"), pn_null()); pn_dict_set(_d0, pn_str("items"), pn_list_new()); pn_dict_set(_d0, pn_str("errors"), pn_int(0LL)); pn_dict_set(_d0, pn_str("warnings"), pn_int(0LL)); _d0; }); return _rv; }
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
  { PVal _rv = pv_out; return _rv; }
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
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_m1_edit_distance(PVal pv_a, PVal pv_b) {
  PVal pv_la = pn_len(pv_a);
  PVal pv_lb = pn_len(pv_b);
  if (pn_truthy(({ PVal _l34 = pn_abs(({ PVal _l35 = pv_la; PVal _r35 = pv_lb; pn_sub(_l35, _r35); })); PVal _r34 = pn_int(2LL); pn_bool(pn_cmp(_l34, _r34) > 0); }))) {
    { PVal _rv = pn_int(99LL); return _rv; }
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
  { PVal _rv = pn_get(pv_prev, pv_lb); return _rv; }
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
  { PVal _rv = pv_best; return _rv; }
  return pn_null();
}

static PVal pf_m1_format_human(PVal pv_ctx) {
  PVal pv_items = pn_get(pv_ctx, pn_str("items"));
  if (pn_truthy(({ PVal _l56 = pn_len(pv_items); PVal _r56 = pn_int(0LL); pn_bool(pn_eq(_l56, _r56)); }))) {
    { PVal _rv = pn_str(""); return _rv; }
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
  { PVal _rv = pv_out; return _rv; }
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
  { PVal _rv = ({ PVal _l110 = ({ PVal _l111 = ({ PVal _l112 = ({ PVal _l113 = ({ PVal _l114 = ({ PVal _l115 = ({ PVal _l116 = ({ PVal _l117 = ({ PVal _l118 = ({ PVal _l119 = ({ PVal _l120 = ({ PVal _l121 = pn_str("{\"ok\":"); PVal _r121 = pv_ok; pn_add(_l121, _r121); }); PVal _r120 = pn_str(",\"file\":\""); pn_add(_l120, _r120); }); PVal _r119 = pf_m1_json_escape(pn_get(pv_ctx, pn_str("path"))); pn_add(_l119, _r119); }); PVal _r118 = pn_str("\",\"errors\":"); pn_add(_l118, _r118); }); PVal _r117 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l117, _r117); }); PVal _r116 = pn_str(",\"warnings\":"); pn_add(_l116, _r116); }); PVal _r115 = pn_to_str(pn_get(pv_ctx, pn_str("warnings"))); pn_add(_l115, _r115); }); PVal _r114 = pn_str(",\"elapsed_ms\":"); pn_add(_l114, _r114); }); PVal _r113 = pn_to_str(pv_elapsed_ms); pn_add(_l113, _r113); }); PVal _r112 = pn_str(",\"diagnostics\":["); pn_add(_l112, _r112); }); PVal _r111 = pn_join(pv_entries, pn_str(",")); pn_add(_l111, _r111); }); PVal _r110 = pn_str("]}"); pn_add(_l110, _r110); }); return _rv; }
  return pn_null();
}

static PVal pf_m3_make_token(PVal pv_kind, PVal pv_value, PVal pv_line, PVal pv_col) {
  { PVal _rv = ({ PVal _d122 = pn_dict_new(); pn_dict_set(_d122, pn_str("kind"), pv_kind); pn_dict_set(_d122, pn_str("value"), pv_value); pn_dict_set(_d122, pn_str("line"), pv_line); pn_dict_set(_d122, pn_str("col"), pv_col); _d122; }); return _rv; }
  return pn_null();
}

static PVal pf_m3_is_keyword(PVal pv_word) {
  PVal pv_n = pn_len(pv_word);
  if (pn_truthy(({ PVal _o123 = ({ PVal _l124 = pv_n; PVal _r124 = pn_int(2LL); pn_bool(pn_cmp(_l124, _r124) < 0); }); pn_truthy(_o123) ? _o123 : (({ PVal _l125 = pv_n; PVal _r125 = pn_int(9LL); pn_bool(pn_cmp(_l125, _r125) > 0); })); }))) {
    { PVal _rv = pn_bool(0); return _rv; }
  }
  if (pn_truthy(({ PVal _l126 = pv_n; PVal _r126 = pn_int(2LL); pn_bool(pn_eq(_l126, _r126)); }))) {
    { PVal _rv = ({ PVal _o127 = ({ PVal _o128 = ({ PVal _o129 = ({ PVal _o130 = ({ PVal _l131 = pv_word; PVal _r131 = pn_str("fn"); pn_bool(pn_eq(_l131, _r131)); }); pn_truthy(_o130) ? _o130 : (({ PVal _l132 = pv_word; PVal _r132 = pn_str("if"); pn_bool(pn_eq(_l132, _r132)); })); }); pn_truthy(_o129) ? _o129 : (({ PVal _l133 = pv_word; PVal _r133 = pn_str("in"); pn_bool(pn_eq(_l133, _r133)); })); }); pn_truthy(_o128) ? _o128 : (({ PVal _l134 = pv_word; PVal _r134 = pn_str("or"); pn_bool(pn_eq(_l134, _r134)); })); }); pn_truthy(_o127) ? _o127 : (({ PVal _l135 = pv_word; PVal _r135 = pn_str("as"); pn_bool(pn_eq(_l135, _r135)); })); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l136 = pv_n; PVal _r136 = pn_int(3LL); pn_bool(pn_eq(_l136, _r136)); }))) {
    { PVal _rv = ({ PVal _o137 = ({ PVal _o138 = ({ PVal _o139 = ({ PVal _o140 = ({ PVal _o141 = ({ PVal _o142 = ({ PVal _l143 = pv_word; PVal _r143 = pn_str("let"); pn_bool(pn_eq(_l143, _r143)); }); pn_truthy(_o142) ? _o142 : (({ PVal _l144 = pv_word; PVal _r144 = pn_str("var"); pn_bool(pn_eq(_l144, _r144)); })); }); pn_truthy(_o141) ? _o141 : (({ PVal _l145 = pv_word; PVal _r145 = pn_str("for"); pn_bool(pn_eq(_l145, _r145)); })); }); pn_truthy(_o140) ? _o140 : (({ PVal _l146 = pv_word; PVal _r146 = pn_str("and"); pn_bool(pn_eq(_l146, _r146)); })); }); pn_truthy(_o139) ? _o139 : (({ PVal _l147 = pv_word; PVal _r147 = pn_str("not"); pn_bool(pn_eq(_l147, _r147)); })); }); pn_truthy(_o138) ? _o138 : (({ PVal _l148 = pv_word; PVal _r148 = pn_str("div"); pn_bool(pn_eq(_l148, _r148)); })); }); pn_truthy(_o137) ? _o137 : (({ PVal _l149 = pv_word; PVal _r149 = pn_str("try"); pn_bool(pn_eq(_l149, _r149)); })); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l150 = pv_n; PVal _r150 = pn_int(4LL); pn_bool(pn_eq(_l150, _r150)); }))) {
    { PVal _rv = ({ PVal _o151 = ({ PVal _o152 = ({ PVal _o153 = ({ PVal _o154 = ({ PVal _o155 = ({ PVal _l156 = pv_word; PVal _r156 = pn_str("else"); pn_bool(pn_eq(_l156, _r156)); }); pn_truthy(_o155) ? _o155 : (({ PVal _l157 = pv_word; PVal _r157 = pn_str("true"); pn_bool(pn_eq(_l157, _r157)); })); }); pn_truthy(_o154) ? _o154 : (({ PVal _l158 = pv_word; PVal _r158 = pn_str("null"); pn_bool(pn_eq(_l158, _r158)); })); }); pn_truthy(_o153) ? _o153 : (({ PVal _l159 = pv_word; PVal _r159 = pn_str("enum"); pn_bool(pn_eq(_l159, _r159)); })); }); pn_truthy(_o152) ? _o152 : (({ PVal _l160 = pv_word; PVal _r160 = pn_str("impl"); pn_bool(pn_eq(_l160, _r160)); })); }); pn_truthy(_o151) ? _o151 : (({ PVal _l161 = pv_word; PVal _r161 = pn_str("from"); pn_bool(pn_eq(_l161, _r161)); })); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l162 = pv_n; PVal _r162 = pn_int(5LL); pn_bool(pn_eq(_l162, _r162)); }))) {
    { PVal _rv = ({ PVal _o163 = ({ PVal _o164 = ({ PVal _o165 = ({ PVal _o166 = ({ PVal _o167 = ({ PVal _o168 = ({ PVal _l169 = pv_word; PVal _r169 = pn_str("const"); pn_bool(pn_eq(_l169, _r169)); }); pn_truthy(_o168) ? _o168 : (({ PVal _l170 = pv_word; PVal _r170 = pn_str("while"); pn_bool(pn_eq(_l170, _r170)); })); }); pn_truthy(_o167) ? _o167 : (({ PVal _l171 = pv_word; PVal _r171 = pn_str("break"); pn_bool(pn_eq(_l171, _r171)); })); }); pn_truthy(_o166) ? _o166 : (({ PVal _l172 = pv_word; PVal _r172 = pn_str("false"); pn_bool(pn_eq(_l172, _r172)); })); }); pn_truthy(_o165) ? _o165 : (({ PVal _l173 = pv_word; PVal _r173 = pn_str("match"); pn_bool(pn_eq(_l173, _r173)); })); }); pn_truthy(_o164) ? _o164 : (({ PVal _l174 = pv_word; PVal _r174 = pn_str("catch"); pn_bool(pn_eq(_l174, _r174)); })); }); pn_truthy(_o163) ? _o163 : (({ PVal _l175 = pv_word; PVal _r175 = pn_str("throw"); pn_bool(pn_eq(_l175, _r175)); })); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l176 = pv_n; PVal _r176 = pn_int(6LL); pn_bool(pn_eq(_l176, _r176)); }))) {
    { PVal _rv = ({ PVal _o177 = ({ PVal _o178 = ({ PVal _o179 = ({ PVal _o180 = ({ PVal _l181 = pv_word; PVal _r181 = pn_str("return"); pn_bool(pn_eq(_l181, _r181)); }); pn_truthy(_o180) ? _o180 : (({ PVal _l182 = pv_word; PVal _r182 = pn_str("struct"); pn_bool(pn_eq(_l182, _r182)); })); }); pn_truthy(_o179) ? _o179 : (({ PVal _l183 = pv_word; PVal _r183 = pn_str("import"); pn_bool(pn_eq(_l183, _r183)); })); }); pn_truthy(_o178) ? _o178 : (({ PVal _l184 = pv_word; PVal _r184 = pn_str("export"); pn_bool(pn_eq(_l184, _r184)); })); }); pn_truthy(_o177) ? _o177 : (({ PVal _l185 = pv_word; PVal _r185 = pn_str("assert"); pn_bool(pn_eq(_l185, _r185)); })); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l186 = pv_n; PVal _r186 = pn_int(7LL); pn_bool(pn_eq(_l186, _r186)); }))) {
    { PVal _rv = ({ PVal _l187 = pv_word; PVal _r187 = pn_str("finally"); pn_bool(pn_eq(_l187, _r187)); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l188 = pv_n; PVal _r188 = pn_int(8LL); pn_bool(pn_eq(_l188, _r188)); }))) {
    { PVal _rv = ({ PVal _l189 = pv_word; PVal _r189 = pn_str("continue"); pn_bool(pn_eq(_l189, _r189)); }); return _rv; }
  }
  { PVal _rv = ({ PVal _l190 = pv_word; PVal _r190 = pn_str("interface"); pn_bool(pn_eq(_l190, _r190)); }); return _rv; }
  return pn_null();
}

static PVal pf_m2_lex_hex_val(PVal pv_b) {
  if (pn_truthy(({ PVal _a191 = ({ PVal _l192 = pv_b; PVal _r192 = pn_int(48LL); pn_bool(pn_cmp(_l192, _r192) >= 0); }); pn_truthy(_a191) ? (({ PVal _l193 = pv_b; PVal _r193 = pn_int(57LL); pn_bool(pn_cmp(_l193, _r193) <= 0); })) : _a191; }))) {
    { PVal _rv = ({ PVal _l194 = pv_b; PVal _r194 = pn_int(48LL); pn_sub(_l194, _r194); }); return _rv; }
  }
  if (pn_truthy(({ PVal _a195 = ({ PVal _l196 = pv_b; PVal _r196 = pn_int(65LL); pn_bool(pn_cmp(_l196, _r196) >= 0); }); pn_truthy(_a195) ? (({ PVal _l197 = pv_b; PVal _r197 = pn_int(70LL); pn_bool(pn_cmp(_l197, _r197) <= 0); })) : _a195; }))) {
    { PVal _rv = ({ PVal _l198 = pv_b; PVal _r198 = pn_int(55LL); pn_sub(_l198, _r198); }); return _rv; }
  }
  if (pn_truthy(({ PVal _a199 = ({ PVal _l200 = pv_b; PVal _r200 = pn_int(97LL); pn_bool(pn_cmp(_l200, _r200) >= 0); }); pn_truthy(_a199) ? (({ PVal _l201 = pv_b; PVal _r201 = pn_int(102LL); pn_bool(pn_cmp(_l201, _r201) <= 0); })) : _a199; }))) {
    { PVal _rv = ({ PVal _l202 = pv_b; PVal _r202 = pn_int(87LL); pn_sub(_l202, _r202); }); return _rv; }
  }
  { PVal _rv = pn_neg(pn_int(1LL)); return _rv; }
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
  { PVal _rv = pn_utf8_string(pn_slice(pv_raw, pv_start, pv_end)); return _rv; }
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
  { PVal _rv = pv_tokens; return _rv; }
  return pn_null();
}

static PVal pf_m4_make_parser(PVal pv_ctx, PVal pv_tokens) {
  { PVal _rv = ({ PVal _d561 = pn_dict_new(); pn_dict_set(_d561, pn_str("ctx"), pv_ctx); pn_dict_set(_d561, pn_str("tokens"), pv_tokens); pn_dict_set(_d561, pn_str("pos"), pn_int(0LL)); _d561; }); return _rv; }
  return pn_null();
}

static PVal pf_m4_peek(PVal pv_p) {
  PVal pv_tokens = pn_get(pv_p, pn_str("tokens"));
  PVal pv_pos = pn_get(pv_p, pn_str("pos"));
  if (pn_truthy(({ PVal _l562 = pv_pos; PVal _r562 = pn_len(pv_tokens); pn_bool(pn_cmp(_l562, _r562) >= 0); }))) {
    { PVal _rv = pn_get(pv_tokens, ({ PVal _l563 = pn_len(pv_tokens); PVal _r563 = pn_int(1LL); pn_sub(_l563, _r563); })); return _rv; }
  }
  { PVal _rv = pn_get(pv_tokens, pv_pos); return _rv; }
  return pn_null();
}

static PVal pf_m4_peek_nonl(PVal pv_p) {
  PVal pv_tokens = pn_get(pv_p, pn_str("tokens"));
  PVal pv_pos = pn_get(pv_p, pn_str("pos"));
  while (pn_truthy(({ PVal _a564 = ({ PVal _l565 = pv_pos; PVal _r565 = pn_len(pv_tokens); pn_bool(pn_cmp(_l565, _r565) < 0); }); pn_truthy(_a564) ? (({ PVal _l566 = pn_get(pn_get(pv_tokens, pv_pos), pn_str("kind")); PVal _r566 = pn_str("NEWLINE"); pn_bool(pn_eq(_l566, _r566)); })) : _a564; }))) {
    pv_pos = ({ PVal _l567 = pv_pos; PVal _r567 = pn_int(1LL); pn_add(_l567, _r567); });
  }
  if (pn_truthy(({ PVal _l568 = pv_pos; PVal _r568 = pn_len(pv_tokens); pn_bool(pn_cmp(_l568, _r568) >= 0); }))) {
    { PVal _rv = pn_get(pv_tokens, ({ PVal _l569 = pn_len(pv_tokens); PVal _r569 = pn_int(1LL); pn_sub(_l569, _r569); })); return _rv; }
  }
  { PVal _rv = pn_get(pv_tokens, pv_pos); return _rv; }
  return pn_null();
}

static PVal pf_m4_advance(PVal pv_p) {
  PVal pv_t = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _l570 = pn_get(pv_p, pn_str("pos")); PVal _r570 = ({ PVal _l571 = pn_len(pn_get(pv_p, pn_str("tokens"))); PVal _r571 = pn_int(1LL); pn_sub(_l571, _r571); }); pn_bool(pn_cmp(_l570, _r570) < 0); }))) {
    pn_set(pv_p, pn_str("pos"), ({ PVal _l572 = pn_get(pv_p, pn_str("pos")); PVal _r572 = pn_int(1LL); pn_add(_l572, _r572); }));
  }
  { PVal _rv = pv_t; return _rv; }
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
    { PVal _rv = pn_bool(1); return _rv; }
  }
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_m4_match_kw(PVal pv_p, PVal pv_kw) {
  PVal pv_t = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _a581 = ({ PVal _l582 = pn_get(pv_t, pn_str("kind")); PVal _r582 = pn_str("KW"); pn_bool(pn_eq(_l582, _r582)); }); pn_truthy(_a581) ? (({ PVal _l583 = pn_get(pv_t, pn_str("value")); PVal _r583 = pv_kw; pn_bool(pn_eq(_l583, _r583)); })) : _a581; }))) {
    (void)(pf_m4_advance(pv_p));
    { PVal _rv = pn_bool(1); return _rv; }
  }
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_m4_expect_op(PVal pv_p, PVal pv_op, PVal pv_code, PVal pv_help) {
  PVal pv_t = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _a584 = ({ PVal _l585 = pn_get(pv_t, pn_str("kind")); PVal _r585 = pn_str("OP"); pn_bool(pn_eq(_l585, _r585)); }); pn_truthy(_a584) ? (({ PVal _l586 = pn_get(pv_t, pn_str("value")); PVal _r586 = pv_op; pn_bool(pn_eq(_l586, _r586)); })) : _a584; }))) {
    (void)(pf_m4_advance(pv_p));
    { PVal _rv = pn_bool(1); return _rv; }
  }
  (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pv_code, ({ PVal _l587 = ({ PVal _l588 = ({ PVal _l589 = ({ PVal _l590 = pn_str("expected '"); PVal _r590 = pv_op; pn_add(_l590, _r590); }); PVal _r589 = pn_str("', found '"); pn_add(_l589, _r589); }); PVal _r588 = pn_get(pv_t, pn_str("value")); pn_add(_l588, _r588); }); PVal _r587 = pn_str("'"); pn_add(_l587, _r587); }), pn_get(pv_t, pn_str("line")), pn_get(pv_t, pn_str("col")), pv_help));
  { PVal _rv = pn_bool(0); return _rv; }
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
    { PVal _rv = pv_name; return _rv; }
  }
  (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l605 = ({ PVal _l606 = pn_str("expected type name, found '"); PVal _r606 = pn_get(pv_t, pn_str("value")); pn_add(_l606, _r606); }); PVal _r605 = pn_str("'"); pn_add(_l605, _r605); }), pn_get(pv_t, pn_str("line")), pn_get(pv_t, pn_str("col")), pn_str("use int, float, string, bool, array, dict, or any")));
  { PVal _rv = pn_str("any"); return _rv; }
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
  { PVal _rv = ({ PVal _d610 = pn_dict_new(); pn_dict_set(_d610, pn_str("k"), pn_str("Program")); pn_dict_set(_d610, pn_str("stmts"), pv_stmts); _d610; }); return _rv; }
  return pn_null();
}

static PVal pf_m4_parse_block(PVal pv_p) {
  if (pn_truthy(pn_bool(!pn_truthy(pf_m4_expect_op(pv_p, pn_str("{"), pn_str("E202"), pn_str("blocks start with '{'")))))) {
    { PVal _rv = pn_list_new(); return _rv; }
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
  { PVal _rv = pv_stmts; return _rv; }
  return pn_null();
}

static PVal pf_m4_parse_stmt(PVal pv_p) {
  (void)(pf_m4_skip_newlines(pv_p));
  PVal pv_t = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _l618 = pn_get(pv_t, pn_str("kind")); PVal _r618 = pn_str("KW"); pn_bool(pn_eq(_l618, _r618)); }))) {
    if (pn_truthy(({ PVal _l619 = pn_get(pv_t, pn_str("value")); PVal _r619 = pn_str("export"); pn_bool(pn_eq(_l619, _r619)); }))) {
      (void)(pf_m4_advance(pv_p));
      { PVal _rv = pf_m4_parse_stmt(pv_p); return _rv; }
    }
    if (pn_truthy(({ PVal _o620 = ({ PVal _o621 = ({ PVal _l622 = pn_get(pv_t, pn_str("value")); PVal _r622 = pn_str("let"); pn_bool(pn_eq(_l622, _r622)); }); pn_truthy(_o621) ? _o621 : (({ PVal _l623 = pn_get(pv_t, pn_str("value")); PVal _r623 = pn_str("var"); pn_bool(pn_eq(_l623, _r623)); })); }); pn_truthy(_o620) ? _o620 : (({ PVal _l624 = pn_get(pv_t, pn_str("value")); PVal _r624 = pn_str("const"); pn_bool(pn_eq(_l624, _r624)); })); }))) {
      PVal pv_kw = pn_get(pf_m4_advance(pv_p), pn_str("value"));
      PVal pv_nt = pf_m4_peek(pv_p);
      if (pn_truthy(({ PVal _l625 = pn_get(pv_nt, pn_str("kind")); PVal _r625 = pn_str("IDENT"); pn_bool(!pn_eq(_l625, _r625)); }))) {
        (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l626 = ({ PVal _l627 = pn_str("expected variable name after '"); PVal _r627 = pv_kw; pn_add(_l627, _r627); }); PVal _r626 = pn_str("'"); pn_add(_l626, _r626); }), pn_get(pv_nt, pn_str("line")), pn_get(pv_nt, pn_str("col")), pn_str("provide an identifier")));
        { PVal _rv = pn_null(); return _rv; }
      }
      PVal pv_name = pn_get(pf_m4_advance(pv_p), pn_str("value"));
      PVal pv_ty = pn_str("");
      if (pn_truthy(pf_m4_match_op(pv_p, pn_str(":")))) {
        pv_ty = pf_m4_parse_type(pv_p);
      }
      (void)(pf_m4_expect_op(pv_p, pn_str("="), pn_str("E201"), pn_str("initialize variable with '= <expr>'")));
      PVal pv_val = pf_m4_parse_expr(pv_p);
      { PVal _rv = ({ PVal _d628 = pn_dict_new(); pn_dict_set(_d628, pn_str("k"), pn_str("Let")); pn_dict_set(_d628, pn_str("mutable"), ({ PVal _l629 = pv_kw; PVal _r629 = pn_str("var"); pn_bool(pn_eq(_l629, _r629)); })); pn_dict_set(_d628, pn_str("name"), pv_name); pn_dict_set(_d628, pn_str("ty"), pv_ty); pn_dict_set(_d628, pn_str("val"), pv_val); pn_dict_set(_d628, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d628, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d628; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l630 = pn_get(pv_t, pn_str("value")); PVal _r630 = pn_str("fn"); pn_bool(pn_eq(_l630, _r630)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_nt = pf_m4_peek(pv_p);
      if (pn_truthy(({ PVal _l631 = pn_get(pv_nt, pn_str("kind")); PVal _r631 = pn_str("IDENT"); pn_bool(!pn_eq(_l631, _r631)); }))) {
        (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected function name after 'fn'"), pn_get(pv_nt, pn_str("line")), pn_get(pv_nt, pn_str("col")), pn_str("give the function a name")));
        { PVal _rv = pn_null(); return _rv; }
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
      { PVal _rv = ({ PVal _d641 = pn_dict_new(); pn_dict_set(_d641, pn_str("k"), pn_str("Fn")); pn_dict_set(_d641, pn_str("name"), pv_name); pn_dict_set(_d641, pn_str("params"), pv_params); pn_dict_set(_d641, pn_str("ret"), pv_ret); pn_dict_set(_d641, pn_str("body"), pv_body); pn_dict_set(_d641, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d641, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d641; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l642 = pn_get(pv_t, pn_str("value")); PVal _r642 = pn_str("struct"); pn_bool(pn_eq(_l642, _r642)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_nt = pf_m4_peek(pv_p);
      if (pn_truthy(({ PVal _l643 = pn_get(pv_nt, pn_str("kind")); PVal _r643 = pn_str("IDENT"); pn_bool(!pn_eq(_l643, _r643)); }))) {
        (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected struct name"), pn_get(pv_nt, pn_str("line")), pn_get(pv_nt, pn_str("col")), pn_str("give the struct a name")));
        { PVal _rv = pn_null(); return _rv; }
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
      { PVal _rv = ({ PVal _d651 = pn_dict_new(); pn_dict_set(_d651, pn_str("k"), pn_str("Struct")); pn_dict_set(_d651, pn_str("name"), pv_sname); pn_dict_set(_d651, pn_str("fields"), pv_fields); pn_dict_set(_d651, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d651, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d651; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l652 = pn_get(pv_t, pn_str("value")); PVal _r652 = pn_str("return"); pn_bool(pn_eq(_l652, _r652)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_nxt = pf_m4_peek(pv_p);
      PVal pv_val = pn_null();
      if (pn_truthy(({ PVal _a653 = ({ PVal _a654 = ({ PVal _l655 = pn_get(pv_nxt, pn_str("kind")); PVal _r655 = pn_str("NEWLINE"); pn_bool(!pn_eq(_l655, _r655)); }); pn_truthy(_a654) ? (({ PVal _l656 = pn_get(pv_nxt, pn_str("kind")); PVal _r656 = pn_str("EOF"); pn_bool(!pn_eq(_l656, _r656)); })) : _a654; }); pn_truthy(_a653) ? (pn_bool(!pn_truthy(({ PVal _a657 = ({ PVal _l658 = pn_get(pv_nxt, pn_str("kind")); PVal _r658 = pn_str("OP"); pn_bool(pn_eq(_l658, _r658)); }); pn_truthy(_a657) ? (({ PVal _o659 = ({ PVal _l660 = pn_get(pv_nxt, pn_str("value")); PVal _r660 = pn_str("}"); pn_bool(pn_eq(_l660, _r660)); }); pn_truthy(_o659) ? _o659 : (({ PVal _l661 = pn_get(pv_nxt, pn_str("value")); PVal _r661 = pn_str(";"); pn_bool(pn_eq(_l661, _r661)); })); })) : _a657; })))) : _a653; }))) {
        pv_val = pf_m4_parse_expr(pv_p);
      }
      { PVal _rv = ({ PVal _d662 = pn_dict_new(); pn_dict_set(_d662, pn_str("k"), pn_str("Return")); pn_dict_set(_d662, pn_str("val"), pv_val); pn_dict_set(_d662, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d662, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d662; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l663 = pn_get(pv_t, pn_str("value")); PVal _r663 = pn_str("break"); pn_bool(pn_eq(_l663, _r663)); }))) {
      (void)(pf_m4_advance(pv_p));
      { PVal _rv = ({ PVal _d664 = pn_dict_new(); pn_dict_set(_d664, pn_str("k"), pn_str("Break")); pn_dict_set(_d664, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d664, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d664; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l665 = pn_get(pv_t, pn_str("value")); PVal _r665 = pn_str("continue"); pn_bool(pn_eq(_l665, _r665)); }))) {
      (void)(pf_m4_advance(pv_p));
      { PVal _rv = ({ PVal _d666 = pn_dict_new(); pn_dict_set(_d666, pn_str("k"), pn_str("Continue")); pn_dict_set(_d666, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d666, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d666; }); return _rv; }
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
      { PVal _rv = ({ PVal _d672 = pn_dict_new(); pn_dict_set(_d672, pn_str("k"), pn_str("If")); pn_dict_set(_d672, pn_str("cond"), pv_cond); pn_dict_set(_d672, pn_str("then"), pv_then_body); pn_dict_set(_d672, pn_str("else"), pv_else_body); pn_dict_set(_d672, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d672, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d672; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l673 = pn_get(pv_t, pn_str("value")); PVal _r673 = pn_str("while"); pn_bool(pn_eq(_l673, _r673)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_cond = pf_m4_parse_expr(pv_p);
      PVal pv_body = pf_m4_parse_block(pv_p);
      { PVal _rv = ({ PVal _d674 = pn_dict_new(); pn_dict_set(_d674, pn_str("k"), pn_str("While")); pn_dict_set(_d674, pn_str("cond"), pv_cond); pn_dict_set(_d674, pn_str("body"), pv_body); pn_dict_set(_d674, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d674, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d674; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l675 = pn_get(pv_t, pn_str("value")); PVal _r675 = pn_str("for"); pn_bool(pn_eq(_l675, _r675)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_vt = pf_m4_peek(pv_p);
      if (pn_truthy(({ PVal _l676 = pn_get(pv_vt, pn_str("kind")); PVal _r676 = pn_str("IDENT"); pn_bool(!pn_eq(_l676, _r676)); }))) {
        (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected loop variable name"), pn_get(pv_vt, pn_str("line")), pn_get(pv_vt, pn_str("col")), pn_str("use 'for item in items { ... }'")));
        { PVal _rv = pn_null(); return _rv; }
      }
      PVal pv_vname = pn_get(pf_m4_advance(pv_p), pn_str("value"));
      if (pn_truthy(pn_bool(!pn_truthy(pf_m4_match_kw(pv_p, pn_str("in")))))) {
        PVal pv_it = pf_m4_peek(pv_p);
        (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected 'in' after loop variable"), pn_get(pv_it, pn_str("line")), pn_get(pv_it, pn_str("col")), ({ PVal _l677 = ({ PVal _l678 = pn_str("use 'for "); PVal _r678 = pv_vname; pn_add(_l678, _r678); }); PVal _r677 = pn_str(" in <iter> { ... }'"); pn_add(_l677, _r677); })));
      }
      PVal pv_iter_expr = pf_m4_parse_expr(pv_p);
      PVal pv_body = pf_m4_parse_block(pv_p);
      { PVal _rv = ({ PVal _d679 = pn_dict_new(); pn_dict_set(_d679, pn_str("k"), pn_str("For")); pn_dict_set(_d679, pn_str("var"), pv_vname); pn_dict_set(_d679, pn_str("iter"), pv_iter_expr); pn_dict_set(_d679, pn_str("body"), pv_body); pn_dict_set(_d679, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d679, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d679; }); return _rv; }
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
      { PVal _rv = ({ PVal _d704 = pn_dict_new(); pn_dict_set(_d704, pn_str("k"), pn_str("Import")); pn_dict_set(_d704, pn_str("names"), pv_names); pn_dict_set(_d704, pn_str("aliases"), pv_aliases); pn_dict_set(_d704, pn_str("path"), pv_imp_path); pn_dict_set(_d704, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d704, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d704; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l705 = pn_get(pv_t, pn_str("value")); PVal _r705 = pn_str("try"); pn_bool(pn_eq(_l705, _r705)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_try_body = pf_m4_parse_block(pv_p);
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_err_name = pn_str("err");
      PVal pv_catch_body = pn_list_new();
      if (pn_truthy(pf_m4_match_kw(pv_p, pn_str("catch")))) {
        if (pn_truthy(({ PVal _l706 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r706 = pn_str("IDENT"); pn_bool(pn_eq(_l706, _r706)); }))) {
          pv_err_name = pn_get(pf_m4_advance(pv_p), pn_str("value"));
        }
        pv_catch_body = pf_m4_parse_block(pv_p);
      }
      { PVal _rv = ({ PVal _d707 = pn_dict_new(); pn_dict_set(_d707, pn_str("k"), pn_str("Try")); pn_dict_set(_d707, pn_str("body"), pv_try_body); pn_dict_set(_d707, pn_str("err"), pv_err_name); pn_dict_set(_d707, pn_str("catch"), pv_catch_body); pn_dict_set(_d707, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d707, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d707; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l708 = pn_get(pv_t, pn_str("value")); PVal _r708 = pn_str("throw"); pn_bool(pn_eq(_l708, _r708)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_val = pf_m4_parse_expr(pv_p);
      { PVal _rv = ({ PVal _d709 = pn_dict_new(); pn_dict_set(_d709, pn_str("k"), pn_str("Throw")); pn_dict_set(_d709, pn_str("val"), pv_val); pn_dict_set(_d709, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d709, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d709; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l710 = pn_get(pv_t, pn_str("value")); PVal _r710 = pn_str("assert"); pn_bool(pn_eq(_l710, _r710)); }))) {
      (void)(pf_m4_advance(pv_p));
      PVal pv_val = pf_m4_parse_expr(pv_p);
      { PVal _rv = ({ PVal _d711 = pn_dict_new(); pn_dict_set(_d711, pn_str("k"), pn_str("Assert")); pn_dict_set(_d711, pn_str("val"), pv_val); pn_dict_set(_d711, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d711, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d711; }); return _rv; }
    }
  }
  PVal pv_expr = pf_m4_parse_expr(pv_p);
  PVal pv_nt = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _a712 = ({ PVal _l713 = pn_get(pv_nt, pn_str("kind")); PVal _r713 = pn_str("OP"); pn_bool(pn_eq(_l713, _r713)); }); pn_truthy(_a712) ? (({ PVal _o714 = ({ PVal _l715 = pn_get(pv_nt, pn_str("value")); PVal _r715 = pn_str("++"); pn_bool(pn_eq(_l715, _r715)); }); pn_truthy(_o714) ? _o714 : (({ PVal _l716 = pn_get(pv_nt, pn_str("value")); PVal _r716 = pn_str("--"); pn_bool(pn_eq(_l716, _r716)); })); })) : _a712; }))) {
    PVal pv_inc_op = pn_get(pf_m4_advance(pv_p), pn_str("value"));
    if (pn_truthy(({ PVal _a717 = ({ PVal _a718 = ({ PVal _l719 = pn_get(pv_expr, pn_str("k")); PVal _r719 = pn_str("Ident"); pn_bool(!pn_eq(_l719, _r719)); }); pn_truthy(_a718) ? (({ PVal _l720 = pn_get(pv_expr, pn_str("k")); PVal _r720 = pn_str("Index"); pn_bool(!pn_eq(_l720, _r720)); })) : _a718; }); pn_truthy(_a717) ? (({ PVal _l721 = pn_get(pv_expr, pn_str("k")); PVal _r721 = pn_str("Field"); pn_bool(!pn_eq(_l721, _r721)); })) : _a717; }))) {
      (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E203"), ({ PVal _l722 = ({ PVal _l723 = pn_str("invalid target for '"); PVal _r723 = pv_inc_op; pn_add(_l723, _r723); }); PVal _r722 = pn_str("'"); pn_add(_l722, _r722); }), pn_get(pv_expr, pn_str("line")), pn_get(pv_expr, pn_str("col")), pn_str("use on a variable, index, or field")));
      { PVal _rv = pn_null(); return _rv; }
    }
    PVal pv_aop = pn_str("+=");
    if (pn_truthy(({ PVal _l724 = pv_inc_op; PVal _r724 = pn_str("--"); pn_bool(pn_eq(_l724, _r724)); }))) {
      pv_aop = pn_str("-=");
    }
    { PVal _rv = ({ PVal _d725 = pn_dict_new(); pn_dict_set(_d725, pn_str("k"), pn_str("Assign")); pn_dict_set(_d725, pn_str("op"), pv_aop); pn_dict_set(_d725, pn_str("target"), pv_expr); pn_dict_set(_d725, pn_str("val"), ({ PVal _d726 = pn_dict_new(); pn_dict_set(_d726, pn_str("k"), pn_str("Int")); pn_dict_set(_d726, pn_str("v"), pn_int(1LL)); pn_dict_set(_d726, pn_str("line"), pn_get(pv_nt, pn_str("line"))); pn_dict_set(_d726, pn_str("col"), pn_get(pv_nt, pn_str("col"))); _d726; })); pn_dict_set(_d725, pn_str("line"), pn_get(pv_nt, pn_str("line"))); pn_dict_set(_d725, pn_str("col"), pn_get(pv_nt, pn_str("col"))); _d725; }); return _rv; }
  }
  if (pn_truthy(({ PVal _a727 = ({ PVal _l728 = pn_get(pv_nt, pn_str("kind")); PVal _r728 = pn_str("OP"); pn_bool(pn_eq(_l728, _r728)); }); pn_truthy(_a727) ? (({ PVal _o729 = ({ PVal _o730 = ({ PVal _o731 = ({ PVal _o732 = ({ PVal _l733 = pn_get(pv_nt, pn_str("value")); PVal _r733 = pn_str("="); pn_bool(pn_eq(_l733, _r733)); }); pn_truthy(_o732) ? _o732 : (({ PVal _l734 = pn_get(pv_nt, pn_str("value")); PVal _r734 = pn_str("+="); pn_bool(pn_eq(_l734, _r734)); })); }); pn_truthy(_o731) ? _o731 : (({ PVal _l735 = pn_get(pv_nt, pn_str("value")); PVal _r735 = pn_str("-="); pn_bool(pn_eq(_l735, _r735)); })); }); pn_truthy(_o730) ? _o730 : (({ PVal _l736 = pn_get(pv_nt, pn_str("value")); PVal _r736 = pn_str("*="); pn_bool(pn_eq(_l736, _r736)); })); }); pn_truthy(_o729) ? _o729 : (({ PVal _l737 = pn_get(pv_nt, pn_str("value")); PVal _r737 = pn_str("/="); pn_bool(pn_eq(_l737, _r737)); })); })) : _a727; }))) {
    PVal pv_op = pn_get(pf_m4_advance(pv_p), pn_str("value"));
    PVal pv_rhs = pf_m4_parse_expr(pv_p);
    if (pn_truthy(({ PVal _a738 = ({ PVal _a739 = ({ PVal _l740 = pn_get(pv_expr, pn_str("k")); PVal _r740 = pn_str("Ident"); pn_bool(!pn_eq(_l740, _r740)); }); pn_truthy(_a739) ? (({ PVal _l741 = pn_get(pv_expr, pn_str("k")); PVal _r741 = pn_str("Index"); pn_bool(!pn_eq(_l741, _r741)); })) : _a739; }); pn_truthy(_a738) ? (({ PVal _l742 = pn_get(pv_expr, pn_str("k")); PVal _r742 = pn_str("Field"); pn_bool(!pn_eq(_l742, _r742)); })) : _a738; }))) {
      (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E203"), pn_str("invalid assignment target"), pn_get(pv_expr, pn_str("line")), pn_get(pv_expr, pn_str("col")), pn_str("assign to a variable, index, or field")));
      { PVal _rv = pn_null(); return _rv; }
    }
    { PVal _rv = ({ PVal _d743 = pn_dict_new(); pn_dict_set(_d743, pn_str("k"), pn_str("Assign")); pn_dict_set(_d743, pn_str("op"), pv_op); pn_dict_set(_d743, pn_str("target"), pv_expr); pn_dict_set(_d743, pn_str("val"), pv_rhs); pn_dict_set(_d743, pn_str("line"), pn_get(pv_nt, pn_str("line"))); pn_dict_set(_d743, pn_str("col"), pn_get(pv_nt, pn_str("col"))); _d743; }); return _rv; }
  }
  { PVal _rv = ({ PVal _d744 = pn_dict_new(); pn_dict_set(_d744, pn_str("k"), pn_str("ExprStmt")); pn_dict_set(_d744, pn_str("expr"), pv_expr); pn_dict_set(_d744, pn_str("line"), pn_get(pv_expr, pn_str("line"))); pn_dict_set(_d744, pn_str("col"), pn_get(pv_expr, pn_str("col"))); _d744; }); return _rv; }
  return pn_null();
}

static PVal pf_m4_parse_expr(PVal pv_p) {
  { PVal _rv = pf_m4_parse_or(pv_p); return _rv; }
  return pn_null();
}

static PVal pf_m4_parse_or(PVal pv_p) {
  PVal pv_left = pf_m4_parse_and(pv_p);
  while (pn_truthy(pn_bool(1))) {
    PVal pv_nxt = pf_m4_peek_nonl(pv_p);
    if (pn_truthy(({ PVal _o745 = ({ PVal _a746 = ({ PVal _l747 = pn_get(pv_nxt, pn_str("kind")); PVal _r747 = pn_str("KW"); pn_bool(pn_eq(_l747, _r747)); }); pn_truthy(_a746) ? (({ PVal _l748 = pn_get(pv_nxt, pn_str("value")); PVal _r748 = pn_str("or"); pn_bool(pn_eq(_l748, _r748)); })) : _a746; }); pn_truthy(_o745) ? _o745 : (({ PVal _a749 = ({ PVal _l750 = pn_get(pv_nxt, pn_str("kind")); PVal _r750 = pn_str("OP"); pn_bool(pn_eq(_l750, _r750)); }); pn_truthy(_a749) ? (({ PVal _l751 = pn_get(pv_nxt, pn_str("value")); PVal _r751 = pn_str("||"); pn_bool(pn_eq(_l751, _r751)); })) : _a749; })); }))) {
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_op = pf_m4_advance(pv_p);
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_right = pf_m4_parse_and(pv_p);
      pv_left = ({ PVal _d752 = pn_dict_new(); pn_dict_set(_d752, pn_str("k"), pn_str("Bin")); pn_dict_set(_d752, pn_str("op"), pn_str("or")); pn_dict_set(_d752, pn_str("l"), pv_left); pn_dict_set(_d752, pn_str("r"), pv_right); pn_dict_set(_d752, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d752, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d752; });
    } else {
      break;
    }
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_m4_parse_and(PVal pv_p) {
  PVal pv_left = pf_m4_parse_eq(pv_p);
  while (pn_truthy(pn_bool(1))) {
    PVal pv_nxt = pf_m4_peek_nonl(pv_p);
    if (pn_truthy(({ PVal _o753 = ({ PVal _a754 = ({ PVal _l755 = pn_get(pv_nxt, pn_str("kind")); PVal _r755 = pn_str("KW"); pn_bool(pn_eq(_l755, _r755)); }); pn_truthy(_a754) ? (({ PVal _l756 = pn_get(pv_nxt, pn_str("value")); PVal _r756 = pn_str("and"); pn_bool(pn_eq(_l756, _r756)); })) : _a754; }); pn_truthy(_o753) ? _o753 : (({ PVal _a757 = ({ PVal _l758 = pn_get(pv_nxt, pn_str("kind")); PVal _r758 = pn_str("OP"); pn_bool(pn_eq(_l758, _r758)); }); pn_truthy(_a757) ? (({ PVal _l759 = pn_get(pv_nxt, pn_str("value")); PVal _r759 = pn_str("&&"); pn_bool(pn_eq(_l759, _r759)); })) : _a757; })); }))) {
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_op = pf_m4_advance(pv_p);
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_right = pf_m4_parse_eq(pv_p);
      pv_left = ({ PVal _d760 = pn_dict_new(); pn_dict_set(_d760, pn_str("k"), pn_str("Bin")); pn_dict_set(_d760, pn_str("op"), pn_str("and")); pn_dict_set(_d760, pn_str("l"), pv_left); pn_dict_set(_d760, pn_str("r"), pv_right); pn_dict_set(_d760, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d760, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d760; });
    } else {
      break;
    }
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_m4_parse_eq(PVal pv_p) {
  PVal pv_left = pf_m4_parse_cmp(pv_p);
  while (pn_truthy(({ PVal _a761 = ({ PVal _l762 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r762 = pn_str("OP"); pn_bool(pn_eq(_l762, _r762)); }); pn_truthy(_a761) ? (({ PVal _o763 = ({ PVal _l764 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r764 = pn_str("=="); pn_bool(pn_eq(_l764, _r764)); }); pn_truthy(_o763) ? _o763 : (({ PVal _l765 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r765 = pn_str("!="); pn_bool(pn_eq(_l765, _r765)); })); })) : _a761; }))) {
    PVal pv_op = pf_m4_advance(pv_p);
    PVal pv_right = pf_m4_parse_cmp(pv_p);
    pv_left = ({ PVal _d766 = pn_dict_new(); pn_dict_set(_d766, pn_str("k"), pn_str("Bin")); pn_dict_set(_d766, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d766, pn_str("l"), pv_left); pn_dict_set(_d766, pn_str("r"), pv_right); pn_dict_set(_d766, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d766, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d766; });
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_m4_parse_cmp(PVal pv_p) {
  PVal pv_left = pf_m4_parse_add(pv_p);
  while (pn_truthy(({ PVal _a767 = ({ PVal _l768 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r768 = pn_str("OP"); pn_bool(pn_eq(_l768, _r768)); }); pn_truthy(_a767) ? (({ PVal _o769 = ({ PVal _o770 = ({ PVal _o771 = ({ PVal _l772 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r772 = pn_str("<"); pn_bool(pn_eq(_l772, _r772)); }); pn_truthy(_o771) ? _o771 : (({ PVal _l773 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r773 = pn_str("<="); pn_bool(pn_eq(_l773, _r773)); })); }); pn_truthy(_o770) ? _o770 : (({ PVal _l774 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r774 = pn_str(">"); pn_bool(pn_eq(_l774, _r774)); })); }); pn_truthy(_o769) ? _o769 : (({ PVal _l775 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r775 = pn_str(">="); pn_bool(pn_eq(_l775, _r775)); })); })) : _a767; }))) {
    PVal pv_op = pf_m4_advance(pv_p);
    PVal pv_right = pf_m4_parse_add(pv_p);
    pv_left = ({ PVal _d776 = pn_dict_new(); pn_dict_set(_d776, pn_str("k"), pn_str("Bin")); pn_dict_set(_d776, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d776, pn_str("l"), pv_left); pn_dict_set(_d776, pn_str("r"), pv_right); pn_dict_set(_d776, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d776, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d776; });
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_m4_parse_add(PVal pv_p) {
  PVal pv_left = pf_m4_parse_mul(pv_p);
  while (pn_truthy(pn_bool(1))) {
    PVal pv_nxt = pf_m4_peek_nonl(pv_p);
    if (pn_truthy(({ PVal _a777 = ({ PVal _l778 = pn_get(pv_nxt, pn_str("kind")); PVal _r778 = pn_str("OP"); pn_bool(pn_eq(_l778, _r778)); }); pn_truthy(_a777) ? (({ PVal _o779 = ({ PVal _l780 = pn_get(pv_nxt, pn_str("value")); PVal _r780 = pn_str("+"); pn_bool(pn_eq(_l780, _r780)); }); pn_truthy(_o779) ? _o779 : (({ PVal _l781 = pn_get(pv_nxt, pn_str("value")); PVal _r781 = pn_str("-"); pn_bool(pn_eq(_l781, _r781)); })); })) : _a777; }))) {
      if (pn_truthy(({ PVal _a782 = ({ PVal _l783 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r783 = pn_str("NEWLINE"); pn_bool(pn_eq(_l783, _r783)); }); pn_truthy(_a782) ? (({ PVal _l784 = pn_get(pv_nxt, pn_str("value")); PVal _r784 = pn_str("-"); pn_bool(pn_eq(_l784, _r784)); })) : _a782; }))) {
        break;
      }
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_op = pf_m4_advance(pv_p);
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_right = pf_m4_parse_mul(pv_p);
      pv_left = ({ PVal _d785 = pn_dict_new(); pn_dict_set(_d785, pn_str("k"), pn_str("Bin")); pn_dict_set(_d785, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d785, pn_str("l"), pv_left); pn_dict_set(_d785, pn_str("r"), pv_right); pn_dict_set(_d785, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d785, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d785; });
    } else {
      break;
    }
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_m4_parse_mul(PVal pv_p) {
  PVal pv_left = pf_m4_parse_unary(pv_p);
  while (pn_truthy(({ PVal _o786 = ({ PVal _a787 = ({ PVal _l788 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r788 = pn_str("OP"); pn_bool(pn_eq(_l788, _r788)); }); pn_truthy(_a787) ? (({ PVal _o789 = ({ PVal _o790 = ({ PVal _l791 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r791 = pn_str("*"); pn_bool(pn_eq(_l791, _r791)); }); pn_truthy(_o790) ? _o790 : (({ PVal _l792 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r792 = pn_str("/"); pn_bool(pn_eq(_l792, _r792)); })); }); pn_truthy(_o789) ? _o789 : (({ PVal _l793 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r793 = pn_str("%"); pn_bool(pn_eq(_l793, _r793)); })); })) : _a787; }); pn_truthy(_o786) ? _o786 : (({ PVal _a794 = ({ PVal _l795 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r795 = pn_str("KW"); pn_bool(pn_eq(_l795, _r795)); }); pn_truthy(_a794) ? (({ PVal _l796 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r796 = pn_str("div"); pn_bool(pn_eq(_l796, _r796)); })) : _a794; })); }))) {
    PVal pv_op = pf_m4_advance(pv_p);
    PVal pv_right = pf_m4_parse_unary(pv_p);
    pv_left = ({ PVal _d797 = pn_dict_new(); pn_dict_set(_d797, pn_str("k"), pn_str("Bin")); pn_dict_set(_d797, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d797, pn_str("l"), pv_left); pn_dict_set(_d797, pn_str("r"), pv_right); pn_dict_set(_d797, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d797, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d797; });
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_m4_parse_unary(PVal pv_p) {
  PVal pv_t = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _o798 = ({ PVal _a799 = ({ PVal _l800 = pn_get(pv_t, pn_str("kind")); PVal _r800 = pn_str("OP"); pn_bool(pn_eq(_l800, _r800)); }); pn_truthy(_a799) ? (({ PVal _o801 = ({ PVal _l802 = pn_get(pv_t, pn_str("value")); PVal _r802 = pn_str("-"); pn_bool(pn_eq(_l802, _r802)); }); pn_truthy(_o801) ? _o801 : (({ PVal _l803 = pn_get(pv_t, pn_str("value")); PVal _r803 = pn_str("!"); pn_bool(pn_eq(_l803, _r803)); })); })) : _a799; }); pn_truthy(_o798) ? _o798 : (({ PVal _a804 = ({ PVal _l805 = pn_get(pv_t, pn_str("kind")); PVal _r805 = pn_str("KW"); pn_bool(pn_eq(_l805, _r805)); }); pn_truthy(_a804) ? (({ PVal _l806 = pn_get(pv_t, pn_str("value")); PVal _r806 = pn_str("not"); pn_bool(pn_eq(_l806, _r806)); })) : _a804; })); }))) {
    (void)(pf_m4_advance(pv_p));
    PVal pv_inner = pf_m4_parse_unary(pv_p);
    PVal pv_op = pn_get(pv_t, pn_str("value"));
    if (pn_truthy(({ PVal _l807 = pv_op; PVal _r807 = pn_str("!"); pn_bool(pn_eq(_l807, _r807)); }))) {
      pv_op = pn_str("not");
    }
    { PVal _rv = ({ PVal _d808 = pn_dict_new(); pn_dict_set(_d808, pn_str("k"), pn_str("Un")); pn_dict_set(_d808, pn_str("op"), pv_op); pn_dict_set(_d808, pn_str("e"), pv_inner); pn_dict_set(_d808, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d808, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d808; }); return _rv; }
  }
  { PVal _rv = pf_m4_parse_postfix(pv_p); return _rv; }
  return pn_null();
}

static PVal pf_m4_parse_postfix(PVal pv_p) {
  PVal pv_expr = pf_m4_parse_primary(pv_p);
  while (pn_truthy(pn_bool(1))) {
    if (pn_truthy(pf_m4_match_op(pv_p, pn_str("(")))) {
      PVal pv_call_args = pn_list_new();
      while (pn_truthy(({ PVal _a809 = ({ PVal _l810 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r810 = pn_str("EOF"); pn_bool(!pn_eq(_l810, _r810)); }); pn_truthy(_a809) ? (pn_bool(!pn_truthy(({ PVal _a811 = ({ PVal _l812 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r812 = pn_str("OP"); pn_bool(pn_eq(_l812, _r812)); }); pn_truthy(_a811) ? (({ PVal _l813 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r813 = pn_str(")"); pn_bool(pn_eq(_l813, _r813)); })) : _a811; })))) : _a809; }))) {
        (void)(pn_list_push(pv_call_args, pf_m4_parse_expr(pv_p)));
        if (pn_truthy(pn_bool(!pn_truthy(pf_m4_match_op(pv_p, pn_str(",")))))) {
          break;
        }
      }
      (void)(pf_m4_expect_op(pv_p, pn_str(")"), pn_str("E202"), pn_str("close argument list with ')'")));
      pv_expr = ({ PVal _d814 = pn_dict_new(); pn_dict_set(_d814, pn_str("k"), pn_str("Call")); pn_dict_set(_d814, pn_str("callee"), pv_expr); pn_dict_set(_d814, pn_str("args"), pv_call_args); pn_dict_set(_d814, pn_str("line"), pn_get(pv_expr, pn_str("line"))); pn_dict_set(_d814, pn_str("col"), pn_get(pv_expr, pn_str("col"))); _d814; });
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
          if (pn_truthy(pn_bool(!pn_truthy(({ PVal _a815 = ({ PVal _l816 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r816 = pn_str("OP"); pn_bool(pn_eq(_l816, _r816)); }); pn_truthy(_a815) ? (({ PVal _l817 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r817 = pn_str("]"); pn_bool(pn_eq(_l817, _r817)); })) : _a815; }))))) {
            pv_send = pf_m4_parse_expr(pv_p);
          }
          (void)(pf_m4_expect_op(pv_p, pn_str("]"), pn_str("E202"), pn_str("close slice with ']'")));
          pv_expr = ({ PVal _d818 = pn_dict_new(); pn_dict_set(_d818, pn_str("k"), pn_str("Slice")); pn_dict_set(_d818, pn_str("obj"), pv_expr); pn_dict_set(_d818, pn_str("start"), pv_sstart); pn_dict_set(_d818, pn_str("end"), pv_send); pn_dict_set(_d818, pn_str("line"), pn_get(pv_expr, pn_str("line"))); pn_dict_set(_d818, pn_str("col"), pn_get(pv_expr, pn_str("col"))); _d818; });
        } else {
          (void)(pf_m4_expect_op(pv_p, pn_str("]"), pn_str("E202"), pn_str("close index with ']'")));
          pv_expr = ({ PVal _d819 = pn_dict_new(); pn_dict_set(_d819, pn_str("k"), pn_str("Index")); pn_dict_set(_d819, pn_str("obj"), pv_expr); pn_dict_set(_d819, pn_str("idx"), pv_sstart); pn_dict_set(_d819, pn_str("line"), pn_get(pv_expr, pn_str("line"))); pn_dict_set(_d819, pn_str("col"), pn_get(pv_expr, pn_str("col"))); _d819; });
        }
      } else {
        if (pn_truthy(pf_m4_match_op(pv_p, pn_str(".")))) {
          PVal pv_mt = pf_m4_peek(pv_p);
          if (pn_truthy(({ PVal _a820 = ({ PVal _l821 = pn_get(pv_mt, pn_str("kind")); PVal _r821 = pn_str("IDENT"); pn_bool(!pn_eq(_l821, _r821)); }); pn_truthy(_a820) ? (({ PVal _l822 = pn_get(pv_mt, pn_str("kind")); PVal _r822 = pn_str("KW"); pn_bool(!pn_eq(_l822, _r822)); })) : _a820; }))) {
            (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected member name after '.'"), pn_get(pv_mt, pn_str("line")), pn_get(pv_mt, pn_str("col")), pn_str("provide a field or method name")));
            break;
          }
          PVal pv_mname = pn_get(pf_m4_advance(pv_p), pn_str("value"));
          if (pn_truthy(pf_m4_match_op(pv_p, pn_str("(")))) {
            PVal pv_margs = pn_list_new();
            while (pn_truthy(({ PVal _a823 = ({ PVal _l824 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r824 = pn_str("EOF"); pn_bool(!pn_eq(_l824, _r824)); }); pn_truthy(_a823) ? (pn_bool(!pn_truthy(({ PVal _a825 = ({ PVal _l826 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r826 = pn_str("OP"); pn_bool(pn_eq(_l826, _r826)); }); pn_truthy(_a825) ? (({ PVal _l827 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r827 = pn_str(")"); pn_bool(pn_eq(_l827, _r827)); })) : _a825; })))) : _a823; }))) {
              (void)(pn_list_push(pv_margs, pf_m4_parse_expr(pv_p)));
              if (pn_truthy(pn_bool(!pn_truthy(pf_m4_match_op(pv_p, pn_str(",")))))) {
                break;
              }
            }
            (void)(pf_m4_expect_op(pv_p, pn_str(")"), pn_str("E202"), pn_str("close method arguments with ')'")));
            pv_expr = ({ PVal _d828 = pn_dict_new(); pn_dict_set(_d828, pn_str("k"), pn_str("Method")); pn_dict_set(_d828, pn_str("obj"), pv_expr); pn_dict_set(_d828, pn_str("name"), pv_mname); pn_dict_set(_d828, pn_str("args"), pv_margs); pn_dict_set(_d828, pn_str("line"), pn_get(pv_mt, pn_str("line"))); pn_dict_set(_d828, pn_str("col"), pn_get(pv_mt, pn_str("col"))); _d828; });
          } else {
            pv_expr = ({ PVal _d829 = pn_dict_new(); pn_dict_set(_d829, pn_str("k"), pn_str("Field")); pn_dict_set(_d829, pn_str("obj"), pv_expr); pn_dict_set(_d829, pn_str("name"), pv_mname); pn_dict_set(_d829, pn_str("line"), pn_get(pv_mt, pn_str("line"))); pn_dict_set(_d829, pn_str("col"), pn_get(pv_mt, pn_str("col"))); _d829; });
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

static PVal pf_m4_parse_primary(PVal pv_p) {
  PVal pv_t = pf_m4_peek(pv_p);
  if (pn_truthy(({ PVal _l830 = pn_get(pv_t, pn_str("kind")); PVal _r830 = pn_str("INT"); pn_bool(pn_eq(_l830, _r830)); }))) {
    (void)(pf_m4_advance(pv_p));
    { PVal _rv = ({ PVal _d831 = pn_dict_new(); pn_dict_set(_d831, pn_str("k"), pn_str("Int")); pn_dict_set(_d831, pn_str("v"), pn_to_int(pn_get(pv_t, pn_str("value")))); pn_dict_set(_d831, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d831, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d831; }); return _rv; }
  }
  if (pn_truthy(({ PVal _l832 = pn_get(pv_t, pn_str("kind")); PVal _r832 = pn_str("FLOAT"); pn_bool(pn_eq(_l832, _r832)); }))) {
    (void)(pf_m4_advance(pv_p));
    { PVal _rv = ({ PVal _d833 = pn_dict_new(); pn_dict_set(_d833, pn_str("k"), pn_str("Float")); pn_dict_set(_d833, pn_str("v"), pn_to_float(pn_get(pv_t, pn_str("value")))); pn_dict_set(_d833, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d833, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d833; }); return _rv; }
  }
  if (pn_truthy(({ PVal _l834 = pn_get(pv_t, pn_str("kind")); PVal _r834 = pn_str("STR"); pn_bool(pn_eq(_l834, _r834)); }))) {
    (void)(pf_m4_advance(pv_p));
    { PVal _rv = ({ PVal _d835 = pn_dict_new(); pn_dict_set(_d835, pn_str("k"), pn_str("Str")); pn_dict_set(_d835, pn_str("v"), pn_get(pv_t, pn_str("value"))); pn_dict_set(_d835, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d835, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d835; }); return _rv; }
  }
  if (pn_truthy(({ PVal _a836 = ({ PVal _l837 = pn_get(pv_t, pn_str("kind")); PVal _r837 = pn_str("KW"); pn_bool(pn_eq(_l837, _r837)); }); pn_truthy(_a836) ? (({ PVal _l838 = pn_get(pv_t, pn_str("value")); PVal _r838 = pn_str("true"); pn_bool(pn_eq(_l838, _r838)); })) : _a836; }))) {
    (void)(pf_m4_advance(pv_p));
    { PVal _rv = ({ PVal _d839 = pn_dict_new(); pn_dict_set(_d839, pn_str("k"), pn_str("Bool")); pn_dict_set(_d839, pn_str("v"), pn_bool(1)); pn_dict_set(_d839, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d839, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d839; }); return _rv; }
  }
  if (pn_truthy(({ PVal _a840 = ({ PVal _l841 = pn_get(pv_t, pn_str("kind")); PVal _r841 = pn_str("KW"); pn_bool(pn_eq(_l841, _r841)); }); pn_truthy(_a840) ? (({ PVal _l842 = pn_get(pv_t, pn_str("value")); PVal _r842 = pn_str("false"); pn_bool(pn_eq(_l842, _r842)); })) : _a840; }))) {
    (void)(pf_m4_advance(pv_p));
    { PVal _rv = ({ PVal _d843 = pn_dict_new(); pn_dict_set(_d843, pn_str("k"), pn_str("Bool")); pn_dict_set(_d843, pn_str("v"), pn_bool(0)); pn_dict_set(_d843, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d843, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d843; }); return _rv; }
  }
  if (pn_truthy(({ PVal _a844 = ({ PVal _l845 = pn_get(pv_t, pn_str("kind")); PVal _r845 = pn_str("KW"); pn_bool(pn_eq(_l845, _r845)); }); pn_truthy(_a844) ? (({ PVal _l846 = pn_get(pv_t, pn_str("value")); PVal _r846 = pn_str("null"); pn_bool(pn_eq(_l846, _r846)); })) : _a844; }))) {
    (void)(pf_m4_advance(pv_p));
    { PVal _rv = ({ PVal _d847 = pn_dict_new(); pn_dict_set(_d847, pn_str("k"), pn_str("Null")); pn_dict_set(_d847, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d847, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d847; }); return _rv; }
  }
  if (pn_truthy(({ PVal _l848 = pn_get(pv_t, pn_str("kind")); PVal _r848 = pn_str("IDENT"); pn_bool(pn_eq(_l848, _r848)); }))) {
    (void)(pf_m4_advance(pv_p));
    { PVal _rv = ({ PVal _d849 = pn_dict_new(); pn_dict_set(_d849, pn_str("k"), pn_str("Ident")); pn_dict_set(_d849, pn_str("name"), pn_get(pv_t, pn_str("value"))); pn_dict_set(_d849, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d849, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d849; }); return _rv; }
  }
  if (pn_truthy(pf_m4_match_op(pv_p, pn_str("(")))) {
    PVal pv_e = pf_m4_parse_expr(pv_p);
    (void)(pf_m4_expect_op(pv_p, pn_str(")"), pn_str("E202"), pn_str("add matching ')'")));
    { PVal _rv = pv_e; return _rv; }
  }
  if (pn_truthy(pf_m4_match_op(pv_p, pn_str("[")))) {
    PVal pv_items = pn_list_new();
    (void)(pf_m4_skip_newlines(pv_p));
    while (pn_truthy(({ PVal _a850 = ({ PVal _l851 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r851 = pn_str("EOF"); pn_bool(!pn_eq(_l851, _r851)); }); pn_truthy(_a850) ? (pn_bool(!pn_truthy(({ PVal _a852 = ({ PVal _l853 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r853 = pn_str("OP"); pn_bool(pn_eq(_l853, _r853)); }); pn_truthy(_a852) ? (({ PVal _l854 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r854 = pn_str("]"); pn_bool(pn_eq(_l854, _r854)); })) : _a852; })))) : _a850; }))) {
      (void)(pn_list_push(pv_items, pf_m4_parse_expr(pv_p)));
      (void)(pf_m4_skip_newlines(pv_p));
      if (pn_truthy(pn_bool(!pn_truthy(pf_m4_match_op(pv_p, pn_str(",")))))) {
        break;
      }
      (void)(pf_m4_skip_newlines(pv_p));
    }
    (void)(pf_m4_expect_op(pv_p, pn_str("]"), pn_str("E202"), pn_str("add matching ']'")));
    { PVal _rv = ({ PVal _d855 = pn_dict_new(); pn_dict_set(_d855, pn_str("k"), pn_str("Array")); pn_dict_set(_d855, pn_str("items"), pv_items); pn_dict_set(_d855, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d855, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d855; }); return _rv; }
  }
  if (pn_truthy(pf_m4_match_op(pv_p, pn_str("{")))) {
    PVal pv_entries = pn_list_new();
    (void)(pf_m4_skip_newlines(pv_p));
    while (pn_truthy(({ PVal _a856 = ({ PVal _l857 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r857 = pn_str("EOF"); pn_bool(!pn_eq(_l857, _r857)); }); pn_truthy(_a856) ? (pn_bool(!pn_truthy(({ PVal _a858 = ({ PVal _l859 = pn_get(pf_m4_peek(pv_p), pn_str("kind")); PVal _r859 = pn_str("OP"); pn_bool(pn_eq(_l859, _r859)); }); pn_truthy(_a858) ? (({ PVal _l860 = pn_get(pf_m4_peek(pv_p), pn_str("value")); PVal _r860 = pn_str("}"); pn_bool(pn_eq(_l860, _r860)); })) : _a858; })))) : _a856; }))) {
      PVal pv_dk = pf_m4_parse_expr(pv_p);
      (void)(pf_m4_skip_newlines(pv_p));
      (void)(pf_m4_expect_op(pv_p, pn_str(":"), pn_str("E201"), pn_str("separate dict key and value with ':'")));
      (void)(pf_m4_skip_newlines(pv_p));
      PVal pv_dv = pf_m4_parse_expr(pv_p);
      (void)(pn_list_push(pv_entries, ({ PVal _l861 = pn_list_new(); pn_list_push(_l861, pv_dk); pn_list_push(_l861, pv_dv); _l861; })));
      (void)(pf_m4_skip_newlines(pv_p));
      if (pn_truthy(pn_bool(!pn_truthy(pf_m4_match_op(pv_p, pn_str(",")))))) {
        break;
      }
      (void)(pf_m4_skip_newlines(pv_p));
    }
    (void)(pf_m4_expect_op(pv_p, pn_str("}"), pn_str("E202"), pn_str("add matching '}'")));
    { PVal _rv = ({ PVal _d862 = pn_dict_new(); pn_dict_set(_d862, pn_str("k"), pn_str("Dict")); pn_dict_set(_d862, pn_str("entries"), pv_entries); pn_dict_set(_d862, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d862, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d862; }); return _rv; }
  }
  (void)(pf_m1_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l863 = ({ PVal _l864 = pn_str("unexpected token '"); PVal _r864 = pn_get(pv_t, pn_str("value")); pn_add(_l864, _r864); }); PVal _r863 = pn_str("'"); pn_add(_l863, _r863); }), pn_get(pv_t, pn_str("line")), pn_get(pv_t, pn_str("col")), pn_str("expected an expression")));
  (void)(pf_m4_advance(pv_p));
  { PVal _rv = ({ PVal _d865 = pn_dict_new(); pn_dict_set(_d865, pn_str("k"), pn_str("Null")); pn_dict_set(_d865, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d865, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d865; }); return _rv; }
  return pn_null();
}

static PVal pf_m5_summarize_program(PVal pv_prog) {
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_lines = ({ PVal _l866 = pn_list_new(); pn_list_push(_l866, ({ PVal _l867 = ({ PVal _l868 = pn_str("Program("); PVal _r868 = pn_to_str(pn_len(pv_stmts)); pn_add(_l868, _r868); }); PVal _r867 = pn_str(" statements)"); pn_add(_l867, _r867); })); _l866; });
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l869 = pv_i; PVal _r869 = pn_len(pv_stmts); pn_bool(pn_cmp(_l869, _r869) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    PVal pv_kind = pn_get(pv_s, pn_str("k"));
    if (pn_truthy(({ PVal _l870 = pv_kind; PVal _r870 = pn_str("Fn"); pn_bool(pn_eq(_l870, _r870)); }))) {
      (void)(pn_list_push(pv_lines, ({ PVal _l871 = ({ PVal _l872 = ({ PVal _l873 = ({ PVal _l874 = ({ PVal _l875 = pn_str("  Fn "); PVal _r875 = pn_get(pv_s, pn_str("name")); pn_add(_l875, _r875); }); PVal _r874 = pn_str("("); pn_add(_l874, _r874); }); PVal _r873 = pn_to_str(pn_len(pn_get(pv_s, pn_str("params")))); pn_add(_l873, _r873); }); PVal _r872 = pn_str(" params) -> "); pn_add(_l872, _r872); }); PVal _r871 = pn_get(pv_s, pn_str("ret")); pn_add(_l871, _r871); })));
    } else {
      if (pn_truthy(({ PVal _l876 = pv_kind; PVal _r876 = pn_str("Let"); pn_bool(pn_eq(_l876, _r876)); }))) {
        PVal pv_kw = pn_str("let");
        if (pn_truthy(pn_get(pv_s, pn_str("mutable")))) {
          pv_kw = pn_str("var");
        }
        (void)(pn_list_push(pv_lines, ({ PVal _l877 = ({ PVal _l878 = ({ PVal _l879 = pn_str("  "); PVal _r879 = pv_kw; pn_add(_l879, _r879); }); PVal _r878 = pn_str(" "); pn_add(_l878, _r878); }); PVal _r877 = pn_get(pv_s, pn_str("name")); pn_add(_l877, _r877); })));
      } else {
        if (pn_truthy(({ PVal _l880 = pv_kind; PVal _r880 = pn_str("Struct"); pn_bool(pn_eq(_l880, _r880)); }))) {
          (void)(pn_list_push(pv_lines, ({ PVal _l881 = ({ PVal _l882 = ({ PVal _l883 = ({ PVal _l884 = pn_str("  Struct "); PVal _r884 = pn_get(pv_s, pn_str("name")); pn_add(_l884, _r884); }); PVal _r883 = pn_str("("); pn_add(_l883, _r883); }); PVal _r882 = pn_to_str(pn_len(pn_get(pv_s, pn_str("fields")))); pn_add(_l882, _r882); }); PVal _r881 = pn_str(" fields)"); pn_add(_l881, _r881); })));
        } else {
          (void)(pn_list_push(pv_lines, ({ PVal _l885 = pn_str("  "); PVal _r885 = pv_kind; pn_add(_l885, _r885); })));
        }
      }
    }
    pv_i = ({ PVal _l886 = pv_i; PVal _r886 = pn_int(1LL); pn_add(_l886, _r886); });
  }
  { PVal _rv = pn_join(pv_lines, pn_str("\n")); return _rv; }
  return pn_null();
}

static PVal pf_m6_chk_dirname(PVal pv_path) {
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  if (pn_truthy(({ PVal _l887 = pn_len(pv_parts); PVal _r887 = pn_int(1LL); pn_bool(pn_cmp(_l887, _r887) <= 0); }))) {
    { PVal _rv = pn_str("."); return _rv; }
  }
  (void)(pn_list_pop(pv_parts));
  PVal pv_joined = pn_join(pv_parts, pn_str("/"));
  if (pn_truthy(({ PVal _l888 = pn_len(pv_joined); PVal _r888 = pn_int(0LL); pn_bool(pn_eq(_l888, _r888)); }))) {
    { PVal _rv = pn_str("/"); return _rv; }
  }
  { PVal _rv = pv_joined; return _rv; }
  return pn_null();
}

static PVal pf_m6_chk_normalize(PVal pv_path) {
  PVal pv_absolute = pn_starts_with(pv_path, pn_str("/"));
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  PVal pv_stack = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l889 = pv_i; PVal _r889 = pn_len(pv_parts); pn_bool(pn_cmp(_l889, _r889) < 0); }))) {
    PVal pv_p = pn_get(pv_parts, pv_i);
    if (pn_truthy(({ PVal _o890 = ({ PVal _l891 = pv_p; PVal _r891 = pn_str(""); pn_bool(pn_eq(_l891, _r891)); }); pn_truthy(_o890) ? _o890 : (({ PVal _l892 = pv_p; PVal _r892 = pn_str("."); pn_bool(pn_eq(_l892, _r892)); })); }))) {
      pv_i = ({ PVal _l893 = pv_i; PVal _r893 = pn_int(1LL); pn_add(_l893, _r893); });
      continue;
    }
    if (pn_truthy(({ PVal _l894 = pv_p; PVal _r894 = pn_str(".."); pn_bool(pn_eq(_l894, _r894)); }))) {
      if (pn_truthy(({ PVal _a895 = ({ PVal _l896 = pn_len(pv_stack); PVal _r896 = pn_int(0LL); pn_bool(pn_cmp(_l896, _r896) > 0); }); pn_truthy(_a895) ? (({ PVal _l897 = pn_get(pv_stack, ({ PVal _l898 = pn_len(pv_stack); PVal _r898 = pn_int(1LL); pn_sub(_l898, _r898); })); PVal _r897 = pn_str(".."); pn_bool(!pn_eq(_l897, _r897)); })) : _a895; }))) {
        (void)(pn_list_pop(pv_stack));
      } else {
        if (pn_truthy(pn_bool(!pn_truthy(pv_absolute)))) {
          (void)(pn_list_push(pv_stack, pn_str("..")));
        }
      }
    } else {
      (void)(pn_list_push(pv_stack, pv_p));
    }
    pv_i = ({ PVal _l899 = pv_i; PVal _r899 = pn_int(1LL); pn_add(_l899, _r899); });
  }
  PVal pv_out = pn_join(pv_stack, pn_str("/"));
  if (pn_truthy(pv_absolute)) {
    { PVal _rv = ({ PVal _l900 = pn_str("/"); PVal _r900 = pv_out; pn_add(_l900, _r900); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l901 = pn_len(pv_out); PVal _r901 = pn_int(0LL); pn_bool(pn_eq(_l901, _r901)); }))) {
    { PVal _rv = pn_str("."); return _rv; }
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_m6_chk_resolve_module(PVal pv_base_file, PVal pv_imp_path) {
  PVal pv_target = pv_imp_path;
  if (pn_truthy(pn_bool(!pn_truthy(pn_starts_with(pv_target, pn_str("/")))))) {
    pv_target = ({ PVal _l902 = ({ PVal _l903 = pf_m6_chk_dirname(pv_base_file); PVal _r903 = pn_str("/"); pn_add(_l903, _r903); }); PVal _r902 = pv_target; pn_add(_l902, _r902); });
  }
  if (pn_truthy(pn_bool(!pn_truthy(pn_ends_with(pv_target, pn_str(".pn")))))) {
    pv_target = ({ PVal _l904 = pv_target; PVal _r904 = pn_str(".pn"); pn_add(_l904, _r904); });
  }
  { PVal _rv = pf_m6_chk_normalize(pv_target); return _rv; }
  return pn_null();
}

static PVal pf_m6_chk_literal_ty(PVal pv_val) {
  if (pn_truthy(({ PVal _l905 = pv_val; PVal _r905 = pn_null(); pn_bool(pn_eq(_l905, _r905)); }))) {
    { PVal _rv = pn_str("any"); return _rv; }
  }
  PVal pv_k = pn_get(pv_val, pn_str("k"));
  if (pn_truthy(({ PVal _l906 = pv_k; PVal _r906 = pn_str("Int"); pn_bool(pn_eq(_l906, _r906)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l907 = pv_k; PVal _r907 = pn_str("Float"); pn_bool(pn_eq(_l907, _r907)); }))) {
    { PVal _rv = pn_str("float"); return _rv; }
  }
  if (pn_truthy(({ PVal _l908 = pv_k; PVal _r908 = pn_str("Str"); pn_bool(pn_eq(_l908, _r908)); }))) {
    { PVal _rv = pn_str("string"); return _rv; }
  }
  if (pn_truthy(({ PVal _l909 = pv_k; PVal _r909 = pn_str("Bool"); pn_bool(pn_eq(_l909, _r909)); }))) {
    { PVal _rv = pn_str("bool"); return _rv; }
  }
  if (pn_truthy(({ PVal _l910 = pv_k; PVal _r910 = pn_str("Array"); pn_bool(pn_eq(_l910, _r910)); }))) {
    { PVal _rv = pn_str("array"); return _rv; }
  }
  if (pn_truthy(({ PVal _l911 = pv_k; PVal _r911 = pn_str("Dict"); pn_bool(pn_eq(_l911, _r911)); }))) {
    { PVal _rv = pn_str("dict"); return _rv; }
  }
  { PVal _rv = pn_str("any"); return _rv; }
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
    { PVal _rv = pn_get(pv_chk_export_cache, pv_norm); return _rv; }
  }
  if (pn_truthy(pn_dict_has(pv_visited, pv_norm))) {
    { PVal _rv = pn_null(); return _rv; }
  }
  pn_set(pv_visited, pv_norm, pn_bool(1));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_norm))))) {
    { PVal _rv = pn_null(); return _rv; }
  }
  PVal pv_src = pn_read_file(pv_norm);
  PVal pv_mctx = pf_m1_make_context(pv_norm, pv_src);
  PVal pv_mprog = pf_m4_parse(pv_mctx, pf_m2_tokenize(pv_mctx));
  if (pn_truthy(({ PVal _l912 = pn_get(pv_mctx, pn_str("errors")); PVal _r912 = pn_int(0LL); pn_bool(pn_cmp(_l912, _r912) > 0); }))) {
    { PVal _rv = pn_null(); return _rv; }
  }
  PVal pv_fns = pn_dict_new();
  PVal pv_vars = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  PVal pv_stmts = pn_get(pv_mprog, pn_str("stmts"));
  while (pn_truthy(({ PVal _l913 = pv_i; PVal _r913 = pn_len(pv_stmts); pn_bool(pn_cmp(_l913, _r913) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l914 = pn_get(pv_s, pn_str("k")); PVal _r914 = pn_str("Fn"); pn_bool(pn_eq(_l914, _r914)); }))) {
      PVal pv_ptypes = pn_list_new();
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l915 = pv_j; PVal _r915 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l915, _r915) < 0); }))) {
        (void)(pn_list_push(pv_ptypes, pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_j), pn_str("ty"))));
        pv_j = ({ PVal _l916 = pv_j; PVal _r916 = pn_int(1LL); pn_add(_l916, _r916); });
      }
      pn_set(pv_fns, pn_get(pv_s, pn_str("name")), ({ PVal _d917 = pn_dict_new(); pn_dict_set(_d917, pn_str("params"), pv_ptypes); pn_dict_set(_d917, pn_str("ret"), pn_get(pv_s, pn_str("ret"))); pn_dict_set(_d917, pn_str("line"), pn_get(pv_s, pn_str("line"))); pn_dict_set(_d917, pn_str("col"), pn_get(pv_s, pn_str("col"))); _d917; }));
    } else {
      if (pn_truthy(({ PVal _l918 = pn_get(pv_s, pn_str("k")); PVal _r918 = pn_str("Let"); pn_bool(pn_eq(_l918, _r918)); }))) {
        PVal pv_lty = pn_get(pv_s, pn_str("ty"));
        if (pn_truthy(({ PVal _l919 = pv_lty; PVal _r919 = pn_str(""); pn_bool(pn_eq(_l919, _r919)); }))) {
          pv_lty = pf_m6_chk_literal_ty(pn_get(pv_s, pn_str("val")));
        }
        pn_set(pv_vars, pn_get(pv_s, pn_str("name")), pv_lty);
      }
    }
    pv_i = ({ PVal _l920 = pv_i; PVal _r920 = pn_int(1LL); pn_add(_l920, _r920); });
  }
  PVal pv_res = ({ PVal _d921 = pn_dict_new(); pn_dict_set(_d921, pn_str("fns"), pv_fns); pn_dict_set(_d921, pn_str("vars"), pv_vars); _d921; });
  pn_set(pv_chk_export_cache, pv_norm, pv_res);
  { PVal _rv = pv_res; return _rv; }
  return pn_null();
}

static PVal pf_m6_builtin_signatures(void) {
  { PVal _rv = ({ PVal _d922 = pn_dict_new(); pn_dict_set(_d922, pn_str("print"), ({ PVal _d923 = pn_dict_new(); pn_dict_set(_d923, pn_str("min"), pn_int(0LL)); pn_dict_set(_d923, pn_str("max"), pn_int(99LL)); pn_dict_set(_d923, pn_str("ret"), pn_str("null")); _d923; })); pn_dict_set(_d922, pn_str("len"), ({ PVal _d924 = pn_dict_new(); pn_dict_set(_d924, pn_str("min"), pn_int(1LL)); pn_dict_set(_d924, pn_str("max"), pn_int(1LL)); pn_dict_set(_d924, pn_str("ret"), pn_str("int")); _d924; })); pn_dict_set(_d922, pn_str("str"), ({ PVal _d925 = pn_dict_new(); pn_dict_set(_d925, pn_str("min"), pn_int(1LL)); pn_dict_set(_d925, pn_str("max"), pn_int(1LL)); pn_dict_set(_d925, pn_str("ret"), pn_str("string")); _d925; })); pn_dict_set(_d922, pn_str("int"), ({ PVal _d926 = pn_dict_new(); pn_dict_set(_d926, pn_str("min"), pn_int(1LL)); pn_dict_set(_d926, pn_str("max"), pn_int(2LL)); pn_dict_set(_d926, pn_str("ret"), pn_str("int")); _d926; })); pn_dict_set(_d922, pn_str("float"), ({ PVal _d927 = pn_dict_new(); pn_dict_set(_d927, pn_str("min"), pn_int(1LL)); pn_dict_set(_d927, pn_str("max"), pn_int(1LL)); pn_dict_set(_d927, pn_str("ret"), pn_str("float")); _d927; })); pn_dict_set(_d922, pn_str("bool"), ({ PVal _d928 = pn_dict_new(); pn_dict_set(_d928, pn_str("min"), pn_int(1LL)); pn_dict_set(_d928, pn_str("max"), pn_int(1LL)); pn_dict_set(_d928, pn_str("ret"), pn_str("bool")); _d928; })); pn_dict_set(_d922, pn_str("abs"), ({ PVal _d929 = pn_dict_new(); pn_dict_set(_d929, pn_str("min"), pn_int(1LL)); pn_dict_set(_d929, pn_str("max"), pn_int(1LL)); pn_dict_set(_d929, pn_str("ret"), pn_str("any")); _d929; })); pn_dict_set(_d922, pn_str("min"), ({ PVal _d930 = pn_dict_new(); pn_dict_set(_d930, pn_str("min"), pn_int(1LL)); pn_dict_set(_d930, pn_str("max"), pn_int(99LL)); pn_dict_set(_d930, pn_str("ret"), pn_str("any")); _d930; })); pn_dict_set(_d922, pn_str("max"), ({ PVal _d931 = pn_dict_new(); pn_dict_set(_d931, pn_str("min"), pn_int(1LL)); pn_dict_set(_d931, pn_str("max"), pn_int(99LL)); pn_dict_set(_d931, pn_str("ret"), pn_str("any")); _d931; })); pn_dict_set(_d922, pn_str("sum"), ({ PVal _d932 = pn_dict_new(); pn_dict_set(_d932, pn_str("min"), pn_int(1LL)); pn_dict_set(_d932, pn_str("max"), pn_int(1LL)); pn_dict_set(_d932, pn_str("ret"), pn_str("any")); _d932; })); pn_dict_set(_d922, pn_str("range"), ({ PVal _d933 = pn_dict_new(); pn_dict_set(_d933, pn_str("min"), pn_int(1LL)); pn_dict_set(_d933, pn_str("max"), pn_int(3LL)); pn_dict_set(_d933, pn_str("ret"), pn_str("array")); _d933; })); pn_dict_set(_d922, pn_str("type_of"), ({ PVal _d934 = pn_dict_new(); pn_dict_set(_d934, pn_str("min"), pn_int(1LL)); pn_dict_set(_d934, pn_str("max"), pn_int(1LL)); pn_dict_set(_d934, pn_str("ret"), pn_str("string")); _d934; })); pn_dict_set(_d922, pn_str("ord"), ({ PVal _d935 = pn_dict_new(); pn_dict_set(_d935, pn_str("min"), pn_int(1LL)); pn_dict_set(_d935, pn_str("max"), pn_int(1LL)); pn_dict_set(_d935, pn_str("ret"), pn_str("int")); _d935; })); pn_dict_set(_d922, pn_str("chr"), ({ PVal _d936 = pn_dict_new(); pn_dict_set(_d936, pn_str("min"), pn_int(1LL)); pn_dict_set(_d936, pn_str("max"), pn_int(1LL)); pn_dict_set(_d936, pn_str("ret"), pn_str("string")); _d936; })); pn_dict_set(_d922, pn_str("utf8_bytes"), ({ PVal _d937 = pn_dict_new(); pn_dict_set(_d937, pn_str("min"), pn_int(1LL)); pn_dict_set(_d937, pn_str("max"), pn_int(1LL)); pn_dict_set(_d937, pn_str("ret"), pn_str("array")); _d937; })); pn_dict_set(_d922, pn_str("utf8_string"), ({ PVal _d938 = pn_dict_new(); pn_dict_set(_d938, pn_str("min"), pn_int(1LL)); pn_dict_set(_d938, pn_str("max"), pn_int(1LL)); pn_dict_set(_d938, pn_str("ret"), pn_str("string")); _d938; })); pn_dict_set(_d922, pn_str("substring"), ({ PVal _d939 = pn_dict_new(); pn_dict_set(_d939, pn_str("min"), pn_int(3LL)); pn_dict_set(_d939, pn_str("max"), pn_int(3LL)); pn_dict_set(_d939, pn_str("ret"), pn_str("string")); _d939; })); pn_dict_set(_d922, pn_str("index_of"), ({ PVal _d940 = pn_dict_new(); pn_dict_set(_d940, pn_str("min"), pn_int(2LL)); pn_dict_set(_d940, pn_str("max"), pn_int(3LL)); pn_dict_set(_d940, pn_str("ret"), pn_str("int")); _d940; })); pn_dict_set(_d922, pn_str("starts_with"), ({ PVal _d941 = pn_dict_new(); pn_dict_set(_d941, pn_str("min"), pn_int(2LL)); pn_dict_set(_d941, pn_str("max"), pn_int(2LL)); pn_dict_set(_d941, pn_str("ret"), pn_str("bool")); _d941; })); pn_dict_set(_d922, pn_str("ends_with"), ({ PVal _d942 = pn_dict_new(); pn_dict_set(_d942, pn_str("min"), pn_int(2LL)); pn_dict_set(_d942, pn_str("max"), pn_int(2LL)); pn_dict_set(_d942, pn_str("ret"), pn_str("bool")); _d942; })); pn_dict_set(_d922, pn_str("trim"), ({ PVal _d943 = pn_dict_new(); pn_dict_set(_d943, pn_str("min"), pn_int(1LL)); pn_dict_set(_d943, pn_str("max"), pn_int(1LL)); pn_dict_set(_d943, pn_str("ret"), pn_str("string")); _d943; })); pn_dict_set(_d922, pn_str("lower"), ({ PVal _d944 = pn_dict_new(); pn_dict_set(_d944, pn_str("min"), pn_int(1LL)); pn_dict_set(_d944, pn_str("max"), pn_int(1LL)); pn_dict_set(_d944, pn_str("ret"), pn_str("string")); _d944; })); pn_dict_set(_d922, pn_str("upper"), ({ PVal _d945 = pn_dict_new(); pn_dict_set(_d945, pn_str("min"), pn_int(1LL)); pn_dict_set(_d945, pn_str("max"), pn_int(1LL)); pn_dict_set(_d945, pn_str("ret"), pn_str("string")); _d945; })); pn_dict_set(_d922, pn_str("replace"), ({ PVal _d946 = pn_dict_new(); pn_dict_set(_d946, pn_str("min"), pn_int(3LL)); pn_dict_set(_d946, pn_str("max"), pn_int(4LL)); pn_dict_set(_d946, pn_str("ret"), pn_str("string")); _d946; })); pn_dict_set(_d922, pn_str("split"), ({ PVal _d947 = pn_dict_new(); pn_dict_set(_d947, pn_str("min"), pn_int(1LL)); pn_dict_set(_d947, pn_str("max"), pn_int(2LL)); pn_dict_set(_d947, pn_str("ret"), pn_str("array")); _d947; })); pn_dict_set(_d922, pn_str("join"), ({ PVal _d948 = pn_dict_new(); pn_dict_set(_d948, pn_str("min"), pn_int(2LL)); pn_dict_set(_d948, pn_str("max"), pn_int(2LL)); pn_dict_set(_d948, pn_str("ret"), pn_str("string")); _d948; })); pn_dict_set(_d922, pn_str("read_file"), ({ PVal _d949 = pn_dict_new(); pn_dict_set(_d949, pn_str("min"), pn_int(1LL)); pn_dict_set(_d949, pn_str("max"), pn_int(1LL)); pn_dict_set(_d949, pn_str("ret"), pn_str("string")); _d949; })); pn_dict_set(_d922, pn_str("write_file"), ({ PVal _d950 = pn_dict_new(); pn_dict_set(_d950, pn_str("min"), pn_int(2LL)); pn_dict_set(_d950, pn_str("max"), pn_int(2LL)); pn_dict_set(_d950, pn_str("ret"), pn_str("null")); _d950; })); pn_dict_set(_d922, pn_str("append_file"), ({ PVal _d951 = pn_dict_new(); pn_dict_set(_d951, pn_str("min"), pn_int(2LL)); pn_dict_set(_d951, pn_str("max"), pn_int(2LL)); pn_dict_set(_d951, pn_str("ret"), pn_str("null")); _d951; })); pn_dict_set(_d922, pn_str("file_exists"), ({ PVal _d952 = pn_dict_new(); pn_dict_set(_d952, pn_str("min"), pn_int(1LL)); pn_dict_set(_d952, pn_str("max"), pn_int(1LL)); pn_dict_set(_d952, pn_str("ret"), pn_str("bool")); _d952; })); pn_dict_set(_d922, pn_str("read_bytes"), ({ PVal _d953 = pn_dict_new(); pn_dict_set(_d953, pn_str("min"), pn_int(1LL)); pn_dict_set(_d953, pn_str("max"), pn_int(1LL)); pn_dict_set(_d953, pn_str("ret"), pn_str("array")); _d953; })); pn_dict_set(_d922, pn_str("write_bytes"), ({ PVal _d954 = pn_dict_new(); pn_dict_set(_d954, pn_str("min"), pn_int(2LL)); pn_dict_set(_d954, pn_str("max"), pn_int(2LL)); pn_dict_set(_d954, pn_str("ret"), pn_str("int")); _d954; })); pn_dict_set(_d922, pn_str("list_dir"), ({ PVal _d955 = pn_dict_new(); pn_dict_set(_d955, pn_str("min"), pn_int(1LL)); pn_dict_set(_d955, pn_str("max"), pn_int(1LL)); pn_dict_set(_d955, pn_str("ret"), pn_str("array")); _d955; })); pn_dict_set(_d922, pn_str("make_dir"), ({ PVal _d956 = pn_dict_new(); pn_dict_set(_d956, pn_str("min"), pn_int(1LL)); pn_dict_set(_d956, pn_str("max"), pn_int(1LL)); pn_dict_set(_d956, pn_str("ret"), pn_str("null")); _d956; })); pn_dict_set(_d922, pn_str("getenv"), ({ PVal _d957 = pn_dict_new(); pn_dict_set(_d957, pn_str("min"), pn_int(1LL)); pn_dict_set(_d957, pn_str("max"), pn_int(1LL)); pn_dict_set(_d957, pn_str("ret"), pn_str("any")); _d957; })); pn_dict_set(_d922, pn_str("getenv_or"), ({ PVal _d958 = pn_dict_new(); pn_dict_set(_d958, pn_str("min"), pn_int(2LL)); pn_dict_set(_d958, pn_str("max"), pn_int(2LL)); pn_dict_set(_d958, pn_str("ret"), pn_str("string")); _d958; })); pn_dict_set(_d922, pn_str("bit_and"), ({ PVal _d959 = pn_dict_new(); pn_dict_set(_d959, pn_str("min"), pn_int(2LL)); pn_dict_set(_d959, pn_str("max"), pn_int(2LL)); pn_dict_set(_d959, pn_str("ret"), pn_str("int")); _d959; })); pn_dict_set(_d922, pn_str("bit_or"), ({ PVal _d960 = pn_dict_new(); pn_dict_set(_d960, pn_str("min"), pn_int(2LL)); pn_dict_set(_d960, pn_str("max"), pn_int(2LL)); pn_dict_set(_d960, pn_str("ret"), pn_str("int")); _d960; })); pn_dict_set(_d922, pn_str("bit_xor"), ({ PVal _d961 = pn_dict_new(); pn_dict_set(_d961, pn_str("min"), pn_int(2LL)); pn_dict_set(_d961, pn_str("max"), pn_int(2LL)); pn_dict_set(_d961, pn_str("ret"), pn_str("int")); _d961; })); pn_dict_set(_d922, pn_str("bit_not"), ({ PVal _d962 = pn_dict_new(); pn_dict_set(_d962, pn_str("min"), pn_int(1LL)); pn_dict_set(_d962, pn_str("max"), pn_int(1LL)); pn_dict_set(_d962, pn_str("ret"), pn_str("int")); _d962; })); pn_dict_set(_d922, pn_str("bit_shl"), ({ PVal _d963 = pn_dict_new(); pn_dict_set(_d963, pn_str("min"), pn_int(2LL)); pn_dict_set(_d963, pn_str("max"), pn_int(2LL)); pn_dict_set(_d963, pn_str("ret"), pn_str("int")); _d963; })); pn_dict_set(_d922, pn_str("bit_shr"), ({ PVal _d964 = pn_dict_new(); pn_dict_set(_d964, pn_str("min"), pn_int(2LL)); pn_dict_set(_d964, pn_str("max"), pn_int(2LL)); pn_dict_set(_d964, pn_str("ret"), pn_str("int")); _d964; })); pn_dict_set(_d922, pn_str("sqrt"), ({ PVal _d965 = pn_dict_new(); pn_dict_set(_d965, pn_str("min"), pn_int(1LL)); pn_dict_set(_d965, pn_str("max"), pn_int(1LL)); pn_dict_set(_d965, pn_str("ret"), pn_str("float")); _d965; })); pn_dict_set(_d922, pn_str("sin"), ({ PVal _d966 = pn_dict_new(); pn_dict_set(_d966, pn_str("min"), pn_int(1LL)); pn_dict_set(_d966, pn_str("max"), pn_int(1LL)); pn_dict_set(_d966, pn_str("ret"), pn_str("float")); _d966; })); pn_dict_set(_d922, pn_str("cos"), ({ PVal _d967 = pn_dict_new(); pn_dict_set(_d967, pn_str("min"), pn_int(1LL)); pn_dict_set(_d967, pn_str("max"), pn_int(1LL)); pn_dict_set(_d967, pn_str("ret"), pn_str("float")); _d967; })); pn_dict_set(_d922, pn_str("floor"), ({ PVal _d968 = pn_dict_new(); pn_dict_set(_d968, pn_str("min"), pn_int(1LL)); pn_dict_set(_d968, pn_str("max"), pn_int(1LL)); pn_dict_set(_d968, pn_str("ret"), pn_str("int")); _d968; })); pn_dict_set(_d922, pn_str("ceil"), ({ PVal _d969 = pn_dict_new(); pn_dict_set(_d969, pn_str("min"), pn_int(1LL)); pn_dict_set(_d969, pn_str("max"), pn_int(1LL)); pn_dict_set(_d969, pn_str("ret"), pn_str("int")); _d969; })); pn_dict_set(_d922, pn_str("exp"), ({ PVal _d970 = pn_dict_new(); pn_dict_set(_d970, pn_str("min"), pn_int(1LL)); pn_dict_set(_d970, pn_str("max"), pn_int(1LL)); pn_dict_set(_d970, pn_str("ret"), pn_str("float")); _d970; })); pn_dict_set(_d922, pn_str("log"), ({ PVal _d971 = pn_dict_new(); pn_dict_set(_d971, pn_str("min"), pn_int(1LL)); pn_dict_set(_d971, pn_str("max"), pn_int(1LL)); pn_dict_set(_d971, pn_str("ret"), pn_str("float")); _d971; })); pn_dict_set(_d922, pn_str("tan"), ({ PVal _d972 = pn_dict_new(); pn_dict_set(_d972, pn_str("min"), pn_int(1LL)); pn_dict_set(_d972, pn_str("max"), pn_int(1LL)); pn_dict_set(_d972, pn_str("ret"), pn_str("float")); _d972; })); pn_dict_set(_d922, pn_str("asin"), ({ PVal _d973 = pn_dict_new(); pn_dict_set(_d973, pn_str("min"), pn_int(1LL)); pn_dict_set(_d973, pn_str("max"), pn_int(1LL)); pn_dict_set(_d973, pn_str("ret"), pn_str("float")); _d973; })); pn_dict_set(_d922, pn_str("acos"), ({ PVal _d974 = pn_dict_new(); pn_dict_set(_d974, pn_str("min"), pn_int(1LL)); pn_dict_set(_d974, pn_str("max"), pn_int(1LL)); pn_dict_set(_d974, pn_str("ret"), pn_str("float")); _d974; })); pn_dict_set(_d922, pn_str("atan"), ({ PVal _d975 = pn_dict_new(); pn_dict_set(_d975, pn_str("min"), pn_int(1LL)); pn_dict_set(_d975, pn_str("max"), pn_int(1LL)); pn_dict_set(_d975, pn_str("ret"), pn_str("float")); _d975; })); pn_dict_set(_d922, pn_str("atan2"), ({ PVal _d976 = pn_dict_new(); pn_dict_set(_d976, pn_str("min"), pn_int(2LL)); pn_dict_set(_d976, pn_str("max"), pn_int(2LL)); pn_dict_set(_d976, pn_str("ret"), pn_str("float")); _d976; })); pn_dict_set(_d922, pn_str("pow"), ({ PVal _d977 = pn_dict_new(); pn_dict_set(_d977, pn_str("min"), pn_int(2LL)); pn_dict_set(_d977, pn_str("max"), pn_int(2LL)); pn_dict_set(_d977, pn_str("ret"), pn_str("float")); _d977; })); pn_dict_set(_d922, pn_str("round"), ({ PVal _d978 = pn_dict_new(); pn_dict_set(_d978, pn_str("min"), pn_int(1LL)); pn_dict_set(_d978, pn_str("max"), pn_int(1LL)); pn_dict_set(_d978, pn_str("ret"), pn_str("int")); _d978; })); pn_dict_set(_d922, pn_str("tcp_listen"), ({ PVal _d979 = pn_dict_new(); pn_dict_set(_d979, pn_str("min"), pn_int(2LL)); pn_dict_set(_d979, pn_str("max"), pn_int(2LL)); pn_dict_set(_d979, pn_str("ret"), pn_str("int")); _d979; })); pn_dict_set(_d922, pn_str("tcp_accept"), ({ PVal _d980 = pn_dict_new(); pn_dict_set(_d980, pn_str("min"), pn_int(1LL)); pn_dict_set(_d980, pn_str("max"), pn_int(1LL)); pn_dict_set(_d980, pn_str("ret"), pn_str("int")); _d980; })); pn_dict_set(_d922, pn_str("tcp_connect"), ({ PVal _d981 = pn_dict_new(); pn_dict_set(_d981, pn_str("min"), pn_int(2LL)); pn_dict_set(_d981, pn_str("max"), pn_int(2LL)); pn_dict_set(_d981, pn_str("ret"), pn_str("int")); _d981; })); pn_dict_set(_d922, pn_str("tcp_write"), ({ PVal _d982 = pn_dict_new(); pn_dict_set(_d982, pn_str("min"), pn_int(2LL)); pn_dict_set(_d982, pn_str("max"), pn_int(2LL)); pn_dict_set(_d982, pn_str("ret"), pn_str("int")); _d982; })); pn_dict_set(_d922, pn_str("tcp_read"), ({ PVal _d983 = pn_dict_new(); pn_dict_set(_d983, pn_str("min"), pn_int(2LL)); pn_dict_set(_d983, pn_str("max"), pn_int(2LL)); pn_dict_set(_d983, pn_str("ret"), pn_str("string")); _d983; })); pn_dict_set(_d922, pn_str("tcp_close"), ({ PVal _d984 = pn_dict_new(); pn_dict_set(_d984, pn_str("min"), pn_int(1LL)); pn_dict_set(_d984, pn_str("max"), pn_int(1LL)); pn_dict_set(_d984, pn_str("ret"), pn_str("null")); _d984; })); pn_dict_set(_d922, pn_str("tcp_set_timeout"), ({ PVal _d985 = pn_dict_new(); pn_dict_set(_d985, pn_str("min"), pn_int(2LL)); pn_dict_set(_d985, pn_str("max"), pn_int(2LL)); pn_dict_set(_d985, pn_str("ret"), pn_str("null")); _d985; })); pn_dict_set(_d922, pn_str("tcp_ready"), ({ PVal _d986 = pn_dict_new(); pn_dict_set(_d986, pn_str("min"), pn_int(2LL)); pn_dict_set(_d986, pn_str("max"), pn_int(2LL)); pn_dict_set(_d986, pn_str("ret"), pn_str("bool")); _d986; })); pn_dict_set(_d922, pn_str("tcp_bound_port"), ({ PVal _d987 = pn_dict_new(); pn_dict_set(_d987, pn_str("min"), pn_int(1LL)); pn_dict_set(_d987, pn_str("max"), pn_int(1LL)); pn_dict_set(_d987, pn_str("ret"), pn_str("int")); _d987; })); pn_dict_set(_d922, pn_str("fs_rename"), ({ PVal _d988 = pn_dict_new(); pn_dict_set(_d988, pn_str("min"), pn_int(2LL)); pn_dict_set(_d988, pn_str("max"), pn_int(2LL)); pn_dict_set(_d988, pn_str("ret"), pn_str("bool")); _d988; })); pn_dict_set(_d922, pn_str("fs_is_dir"), ({ PVal _d989 = pn_dict_new(); pn_dict_set(_d989, pn_str("min"), pn_int(1LL)); pn_dict_set(_d989, pn_str("max"), pn_int(1LL)); pn_dict_set(_d989, pn_str("ret"), pn_str("bool")); _d989; })); pn_dict_set(_d922, pn_str("fs_copy"), ({ PVal _d990 = pn_dict_new(); pn_dict_set(_d990, pn_str("min"), pn_int(2LL)); pn_dict_set(_d990, pn_str("max"), pn_int(2LL)); pn_dict_set(_d990, pn_str("ret"), pn_str("bool")); _d990; })); pn_dict_set(_d922, pn_str("tcp_poll_many"), ({ PVal _d991 = pn_dict_new(); pn_dict_set(_d991, pn_str("min"), pn_int(2LL)); pn_dict_set(_d991, pn_str("max"), pn_int(2LL)); pn_dict_set(_d991, pn_str("ret"), pn_str("array")); _d991; })); pn_dict_set(_d922, pn_str("env_set"), ({ PVal _d992 = pn_dict_new(); pn_dict_set(_d992, pn_str("min"), pn_int(2LL)); pn_dict_set(_d992, pn_str("max"), pn_int(2LL)); pn_dict_set(_d992, pn_str("ret"), pn_str("bool")); _d992; })); pn_dict_set(_d922, pn_str("env_unset"), ({ PVal _d993 = pn_dict_new(); pn_dict_set(_d993, pn_str("min"), pn_int(1LL)); pn_dict_set(_d993, pn_str("max"), pn_int(1LL)); pn_dict_set(_d993, pn_str("ret"), pn_str("bool")); _d993; })); pn_dict_set(_d922, pn_str("cwd"), ({ PVal _d994 = pn_dict_new(); pn_dict_set(_d994, pn_str("min"), pn_int(0LL)); pn_dict_set(_d994, pn_str("max"), pn_int(0LL)); pn_dict_set(_d994, pn_str("ret"), pn_str("string")); _d994; })); pn_dict_set(_d922, pn_str("chdir"), ({ PVal _d995 = pn_dict_new(); pn_dict_set(_d995, pn_str("min"), pn_int(1LL)); pn_dict_set(_d995, pn_str("max"), pn_int(1LL)); pn_dict_set(_d995, pn_str("ret"), pn_str("bool")); _d995; })); pn_dict_set(_d922, pn_str("getpid"), ({ PVal _d996 = pn_dict_new(); pn_dict_set(_d996, pn_str("min"), pn_int(0LL)); pn_dict_set(_d996, pn_str("max"), pn_int(0LL)); pn_dict_set(_d996, pn_str("ret"), pn_str("int")); _d996; })); pn_dict_set(_d922, pn_str("mono_ns"), ({ PVal _d997 = pn_dict_new(); pn_dict_set(_d997, pn_str("min"), pn_int(0LL)); pn_dict_set(_d997, pn_str("max"), pn_int(0LL)); pn_dict_set(_d997, pn_str("ret"), pn_str("int")); _d997; })); pn_dict_set(_d922, pn_str("random_bytes"), ({ PVal _d998 = pn_dict_new(); pn_dict_set(_d998, pn_str("min"), pn_int(1LL)); pn_dict_set(_d998, pn_str("max"), pn_int(1LL)); pn_dict_set(_d998, pn_str("ret"), pn_str("array")); _d998; })); pn_dict_set(_d922, pn_str("random_int"), ({ PVal _d999 = pn_dict_new(); pn_dict_set(_d999, pn_str("min"), pn_int(2LL)); pn_dict_set(_d999, pn_str("max"), pn_int(2LL)); pn_dict_set(_d999, pn_str("ret"), pn_str("int")); _d999; })); pn_dict_set(_d922, pn_str("sleep_ms"), ({ PVal _d1000 = pn_dict_new(); pn_dict_set(_d1000, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1000, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1000, pn_str("ret"), pn_str("null")); _d1000; })); pn_dict_set(_d922, pn_str("fs_remove"), ({ PVal _d1001 = pn_dict_new(); pn_dict_set(_d1001, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1001, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1001, pn_str("ret"), pn_str("bool")); _d1001; })); pn_dict_set(_d922, pn_str("fs_size"), ({ PVal _d1002 = pn_dict_new(); pn_dict_set(_d1002, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1002, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1002, pn_str("ret"), pn_str("int")); _d1002; })); pn_dict_set(_d922, pn_str("stdin_line"), ({ PVal _d1003 = pn_dict_new(); pn_dict_set(_d1003, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1003, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1003, pn_str("ret"), pn_str("any")); _d1003; })); pn_dict_set(_d922, pn_str("stdin_bytes"), ({ PVal _d1004 = pn_dict_new(); pn_dict_set(_d1004, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1004, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1004, pn_str("ret"), pn_str("string")); _d1004; })); pn_dict_set(_d922, pn_str("stdout_raw"), ({ PVal _d1005 = pn_dict_new(); pn_dict_set(_d1005, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1005, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1005, pn_str("ret"), pn_str("null")); _d1005; })); pn_dict_set(_d922, pn_str("process_run"), ({ PVal _d1006 = pn_dict_new(); pn_dict_set(_d1006, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1006, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1006, pn_str("ret"), pn_str("dict")); _d1006; })); pn_dict_set(_d922, pn_str("args"), ({ PVal _d1007 = pn_dict_new(); pn_dict_set(_d1007, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1007, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1007, pn_str("ret"), pn_str("array")); _d1007; })); pn_dict_set(_d922, pn_str("now"), ({ PVal _d1008 = pn_dict_new(); pn_dict_set(_d1008, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1008, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1008, pn_str("ret"), pn_str("float")); _d1008; })); pn_dict_set(_d922, pn_str("webgl_init"), ({ PVal _d1009 = pn_dict_new(); pn_dict_set(_d1009, pn_str("min"), pn_int(3LL)); pn_dict_set(_d1009, pn_str("max"), pn_int(3LL)); pn_dict_set(_d1009, pn_str("ret"), pn_str("bool")); _d1009; })); pn_dict_set(_d922, pn_str("webgl_viewport"), ({ PVal _d1010 = pn_dict_new(); pn_dict_set(_d1010, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1010, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1010, pn_str("ret"), pn_str("null")); _d1010; })); pn_dict_set(_d922, pn_str("webgl_canvas_width"), ({ PVal _d1011 = pn_dict_new(); pn_dict_set(_d1011, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1011, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1011, pn_str("ret"), pn_str("int")); _d1011; })); pn_dict_set(_d922, pn_str("webgl_canvas_height"), ({ PVal _d1012 = pn_dict_new(); pn_dict_set(_d1012, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1012, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1012, pn_str("ret"), pn_str("int")); _d1012; })); pn_dict_set(_d922, pn_str("webgl_clear_color"), ({ PVal _d1013 = pn_dict_new(); pn_dict_set(_d1013, pn_str("min"), pn_int(4LL)); pn_dict_set(_d1013, pn_str("max"), pn_int(4LL)); pn_dict_set(_d1013, pn_str("ret"), pn_str("null")); _d1013; })); pn_dict_set(_d922, pn_str("webgl_clear_depth"), ({ PVal _d1014 = pn_dict_new(); pn_dict_set(_d1014, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1014, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1014, pn_str("ret"), pn_str("null")); _d1014; })); pn_dict_set(_d922, pn_str("webgl_clear_stencil"), ({ PVal _d1015 = pn_dict_new(); pn_dict_set(_d1015, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1015, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1015, pn_str("ret"), pn_str("null")); _d1015; })); pn_dict_set(_d922, pn_str("webgl_auto_resize"), ({ PVal _d1016 = pn_dict_new(); pn_dict_set(_d1016, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1016, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1016, pn_str("ret"), pn_str("null")); _d1016; })); pn_dict_set(_d922, pn_str("webgl_clear"), ({ PVal _d1017 = pn_dict_new(); pn_dict_set(_d1017, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1017, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1017, pn_str("ret"), pn_str("null")); _d1017; })); pn_dict_set(_d922, pn_str("webgl_enable"), ({ PVal _d1018 = pn_dict_new(); pn_dict_set(_d1018, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1018, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1018, pn_str("ret"), pn_str("null")); _d1018; })); pn_dict_set(_d922, pn_str("webgl_disable"), ({ PVal _d1019 = pn_dict_new(); pn_dict_set(_d1019, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1019, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1019, pn_str("ret"), pn_str("null")); _d1019; })); pn_dict_set(_d922, pn_str("webgl_blend_func"), ({ PVal _d1020 = pn_dict_new(); pn_dict_set(_d1020, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1020, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1020, pn_str("ret"), pn_str("null")); _d1020; })); pn_dict_set(_d922, pn_str("webgl_blend_func_separate"), ({ PVal _d1021 = pn_dict_new(); pn_dict_set(_d1021, pn_str("min"), pn_int(4LL)); pn_dict_set(_d1021, pn_str("max"), pn_int(4LL)); pn_dict_set(_d1021, pn_str("ret"), pn_str("null")); _d1021; })); pn_dict_set(_d922, pn_str("webgl_depth_mask"), ({ PVal _d1022 = pn_dict_new(); pn_dict_set(_d1022, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1022, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1022, pn_str("ret"), pn_str("null")); _d1022; })); pn_dict_set(_d922, pn_str("webgl_color_mask"), ({ PVal _d1023 = pn_dict_new(); pn_dict_set(_d1023, pn_str("min"), pn_int(4LL)); pn_dict_set(_d1023, pn_str("max"), pn_int(4LL)); pn_dict_set(_d1023, pn_str("ret"), pn_str("null")); _d1023; })); pn_dict_set(_d922, pn_str("webgl_depth_func"), ({ PVal _d1024 = pn_dict_new(); pn_dict_set(_d1024, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1024, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1024, pn_str("ret"), pn_str("null")); _d1024; })); pn_dict_set(_d922, pn_str("webgl_cull_face"), ({ PVal _d1025 = pn_dict_new(); pn_dict_set(_d1025, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1025, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1025, pn_str("ret"), pn_str("null")); _d1025; })); pn_dict_set(_d922, pn_str("webgl_front_face"), ({ PVal _d1026 = pn_dict_new(); pn_dict_set(_d1026, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1026, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1026, pn_str("ret"), pn_str("null")); _d1026; })); pn_dict_set(_d922, pn_str("webgl_line_width"), ({ PVal _d1027 = pn_dict_new(); pn_dict_set(_d1027, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1027, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1027, pn_str("ret"), pn_str("null")); _d1027; })); pn_dict_set(_d922, pn_str("webgl_gl_error"), ({ PVal _d1028 = pn_dict_new(); pn_dict_set(_d1028, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1028, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1028, pn_str("ret"), pn_str("int")); _d1028; })); pn_dict_set(_d922, pn_str("webgl_viewport_auto"), ({ PVal _d1029 = pn_dict_new(); pn_dict_set(_d1029, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1029, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1029, pn_str("ret"), pn_str("null")); _d1029; })); pn_dict_set(_d922, pn_str("webgl_shader"), ({ PVal _d1030 = pn_dict_new(); pn_dict_set(_d1030, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1030, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1030, pn_str("ret"), pn_str("int")); _d1030; })); pn_dict_set(_d922, pn_str("webgl_program"), ({ PVal _d1031 = pn_dict_new(); pn_dict_set(_d1031, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1031, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1031, pn_str("ret"), pn_str("int")); _d1031; })); pn_dict_set(_d922, pn_str("webgl_use_program"), ({ PVal _d1032 = pn_dict_new(); pn_dict_set(_d1032, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1032, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1032, pn_str("ret"), pn_str("null")); _d1032; })); pn_dict_set(_d922, pn_str("webgl_uniform"), ({ PVal _d1033 = pn_dict_new(); pn_dict_set(_d1033, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1033, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1033, pn_str("ret"), pn_str("int")); _d1033; })); pn_dict_set(_d922, pn_str("webgl_attrib"), ({ PVal _d1034 = pn_dict_new(); pn_dict_set(_d1034, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1034, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1034, pn_str("ret"), pn_str("int")); _d1034; })); pn_dict_set(_d922, pn_str("webgl_uniform1i"), ({ PVal _d1035 = pn_dict_new(); pn_dict_set(_d1035, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1035, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1035, pn_str("ret"), pn_str("null")); _d1035; })); pn_dict_set(_d922, pn_str("webgl_uniform1f"), ({ PVal _d1036 = pn_dict_new(); pn_dict_set(_d1036, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1036, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1036, pn_str("ret"), pn_str("null")); _d1036; })); pn_dict_set(_d922, pn_str("webgl_uniform2f"), ({ PVal _d1037 = pn_dict_new(); pn_dict_set(_d1037, pn_str("min"), pn_int(3LL)); pn_dict_set(_d1037, pn_str("max"), pn_int(3LL)); pn_dict_set(_d1037, pn_str("ret"), pn_str("null")); _d1037; })); pn_dict_set(_d922, pn_str("webgl_uniform3f"), ({ PVal _d1038 = pn_dict_new(); pn_dict_set(_d1038, pn_str("min"), pn_int(4LL)); pn_dict_set(_d1038, pn_str("max"), pn_int(4LL)); pn_dict_set(_d1038, pn_str("ret"), pn_str("null")); _d1038; })); pn_dict_set(_d922, pn_str("webgl_uniform4f"), ({ PVal _d1039 = pn_dict_new(); pn_dict_set(_d1039, pn_str("min"), pn_int(5LL)); pn_dict_set(_d1039, pn_str("max"), pn_int(5LL)); pn_dict_set(_d1039, pn_str("ret"), pn_str("null")); _d1039; })); pn_dict_set(_d922, pn_str("webgl_uniform_matrix4"), ({ PVal _d1040 = pn_dict_new(); pn_dict_set(_d1040, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1040, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1040, pn_str("ret"), pn_str("null")); _d1040; })); pn_dict_set(_d922, pn_str("webgl_buffer"), ({ PVal _d1041 = pn_dict_new(); pn_dict_set(_d1041, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1041, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1041, pn_str("ret"), pn_str("int")); _d1041; })); pn_dict_set(_d922, pn_str("webgl_buffer_dynamic"), ({ PVal _d1042 = pn_dict_new(); pn_dict_set(_d1042, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1042, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1042, pn_str("ret"), pn_str("int")); _d1042; })); pn_dict_set(_d922, pn_str("webgl_buffer_update"), ({ PVal _d1043 = pn_dict_new(); pn_dict_set(_d1043, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1043, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1043, pn_str("ret"), pn_str("null")); _d1043; })); pn_dict_set(_d922, pn_str("webgl_index_buffer"), ({ PVal _d1044 = pn_dict_new(); pn_dict_set(_d1044, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1044, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1044, pn_str("ret"), pn_str("int")); _d1044; })); pn_dict_set(_d922, pn_str("webgl_bind_attrib"), ({ PVal _d1045 = pn_dict_new(); pn_dict_set(_d1045, pn_str("min"), pn_int(3LL)); pn_dict_set(_d1045, pn_str("max"), pn_int(3LL)); pn_dict_set(_d1045, pn_str("ret"), pn_str("null")); _d1045; })); pn_dict_set(_d922, pn_str("webgl_attrib_divisor"), ({ PVal _d1046 = pn_dict_new(); pn_dict_set(_d1046, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1046, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1046, pn_str("ret"), pn_str("null")); _d1046; })); pn_dict_set(_d922, pn_str("webgl_disable_attrib"), ({ PVal _d1047 = pn_dict_new(); pn_dict_set(_d1047, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1047, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1047, pn_str("ret"), pn_str("null")); _d1047; })); pn_dict_set(_d922, pn_str("webgl_delete_buffer"), ({ PVal _d1048 = pn_dict_new(); pn_dict_set(_d1048, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1048, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1048, pn_str("ret"), pn_str("null")); _d1048; })); pn_dict_set(_d922, pn_str("webgl_delete_shader"), ({ PVal _d1049 = pn_dict_new(); pn_dict_set(_d1049, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1049, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1049, pn_str("ret"), pn_str("null")); _d1049; })); pn_dict_set(_d922, pn_str("webgl_delete_program"), ({ PVal _d1050 = pn_dict_new(); pn_dict_set(_d1050, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1050, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1050, pn_str("ret"), pn_str("null")); _d1050; })); pn_dict_set(_d922, pn_str("webgl_texture_rgba"), ({ PVal _d1051 = pn_dict_new(); pn_dict_set(_d1051, pn_str("min"), pn_int(3LL)); pn_dict_set(_d1051, pn_str("max"), pn_int(3LL)); pn_dict_set(_d1051, pn_str("ret"), pn_str("int")); _d1051; })); pn_dict_set(_d922, pn_str("webgl_texture_empty"), ({ PVal _d1052 = pn_dict_new(); pn_dict_set(_d1052, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1052, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1052, pn_str("ret"), pn_str("int")); _d1052; })); pn_dict_set(_d922, pn_str("webgl_texture_params"), ({ PVal _d1053 = pn_dict_new(); pn_dict_set(_d1053, pn_str("min"), pn_int(5LL)); pn_dict_set(_d1053, pn_str("max"), pn_int(5LL)); pn_dict_set(_d1053, pn_str("ret"), pn_str("null")); _d1053; })); pn_dict_set(_d922, pn_str("webgl_bind_texture"), ({ PVal _d1054 = pn_dict_new(); pn_dict_set(_d1054, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1054, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1054, pn_str("ret"), pn_str("null")); _d1054; })); pn_dict_set(_d922, pn_str("webgl_delete_texture"), ({ PVal _d1055 = pn_dict_new(); pn_dict_set(_d1055, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1055, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1055, pn_str("ret"), pn_str("null")); _d1055; })); pn_dict_set(_d922, pn_str("webgl_framebuffer"), ({ PVal _d1056 = pn_dict_new(); pn_dict_set(_d1056, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1056, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1056, pn_str("ret"), pn_str("int")); _d1056; })); pn_dict_set(_d922, pn_str("webgl_bind_framebuffer"), ({ PVal _d1057 = pn_dict_new(); pn_dict_set(_d1057, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1057, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1057, pn_str("ret"), pn_str("null")); _d1057; })); pn_dict_set(_d922, pn_str("webgl_read_pixel"), ({ PVal _d1058 = pn_dict_new(); pn_dict_set(_d1058, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1058, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1058, pn_str("ret"), pn_str("array")); _d1058; })); pn_dict_set(_d922, pn_str("webgl_scissor"), ({ PVal _d1059 = pn_dict_new(); pn_dict_set(_d1059, pn_str("min"), pn_int(4LL)); pn_dict_set(_d1059, pn_str("max"), pn_int(4LL)); pn_dict_set(_d1059, pn_str("ret"), pn_str("null")); _d1059; })); pn_dict_set(_d922, pn_str("webgl_bind_index_buffer"), ({ PVal _d1060 = pn_dict_new(); pn_dict_set(_d1060, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1060, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1060, pn_str("ret"), pn_str("null")); _d1060; })); pn_dict_set(_d922, pn_str("webgl_draw_arrays"), ({ PVal _d1061 = pn_dict_new(); pn_dict_set(_d1061, pn_str("min"), pn_int(3LL)); pn_dict_set(_d1061, pn_str("max"), pn_int(3LL)); pn_dict_set(_d1061, pn_str("ret"), pn_str("null")); _d1061; })); pn_dict_set(_d922, pn_str("webgl_draw_arrays_instanced"), ({ PVal _d1062 = pn_dict_new(); pn_dict_set(_d1062, pn_str("min"), pn_int(4LL)); pn_dict_set(_d1062, pn_str("max"), pn_int(4LL)); pn_dict_set(_d1062, pn_str("ret"), pn_str("null")); _d1062; })); pn_dict_set(_d922, pn_str("webgl_draw_elements"), ({ PVal _d1063 = pn_dict_new(); pn_dict_set(_d1063, pn_str("min"), pn_int(2LL)); pn_dict_set(_d1063, pn_str("max"), pn_int(2LL)); pn_dict_set(_d1063, pn_str("ret"), pn_str("null")); _d1063; })); pn_dict_set(_d922, pn_str("webgl_draw_elements_instanced"), ({ PVal _d1064 = pn_dict_new(); pn_dict_set(_d1064, pn_str("min"), pn_int(3LL)); pn_dict_set(_d1064, pn_str("max"), pn_int(3LL)); pn_dict_set(_d1064, pn_str("ret"), pn_str("null")); _d1064; })); pn_dict_set(_d922, pn_str("webgl_animate"), ({ PVal _d1065 = pn_dict_new(); pn_dict_set(_d1065, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1065, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1065, pn_str("ret"), pn_str("null")); _d1065; })); pn_dict_set(_d922, pn_str("webgl_key_down"), ({ PVal _d1066 = pn_dict_new(); pn_dict_set(_d1066, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1066, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1066, pn_str("ret"), pn_str("bool")); _d1066; })); pn_dict_set(_d922, pn_str("webgl_mouse_down"), ({ PVal _d1067 = pn_dict_new(); pn_dict_set(_d1067, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1067, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1067, pn_str("ret"), pn_str("bool")); _d1067; })); pn_dict_set(_d922, pn_str("webgl_mouse_x"), ({ PVal _d1068 = pn_dict_new(); pn_dict_set(_d1068, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1068, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1068, pn_str("ret"), pn_str("float")); _d1068; })); pn_dict_set(_d922, pn_str("webgl_mouse_y"), ({ PVal _d1069 = pn_dict_new(); pn_dict_set(_d1069, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1069, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1069, pn_str("ret"), pn_str("float")); _d1069; })); pn_dict_set(_d922, pn_str("webgl_mouse_dx"), ({ PVal _d1070 = pn_dict_new(); pn_dict_set(_d1070, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1070, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1070, pn_str("ret"), pn_str("float")); _d1070; })); pn_dict_set(_d922, pn_str("webgl_mouse_dy"), ({ PVal _d1071 = pn_dict_new(); pn_dict_set(_d1071, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1071, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1071, pn_str("ret"), pn_str("float")); _d1071; })); pn_dict_set(_d922, pn_str("webgl_wheel"), ({ PVal _d1072 = pn_dict_new(); pn_dict_set(_d1072, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1072, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1072, pn_str("ret"), pn_str("float")); _d1072; })); pn_dict_set(_d922, pn_str("webgl_elapsed"), ({ PVal _d1073 = pn_dict_new(); pn_dict_set(_d1073, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1073, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1073, pn_str("ret"), pn_str("float")); _d1073; })); pn_dict_set(_d922, pn_str("webgl_fps"), ({ PVal _d1074 = pn_dict_new(); pn_dict_set(_d1074, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1074, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1074, pn_str("ret"), pn_str("float")); _d1074; })); pn_dict_set(_d922, pn_str("webgl_fullscreen"), ({ PVal _d1075 = pn_dict_new(); pn_dict_set(_d1075, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1075, pn_str("max"), pn_int(0LL)); pn_dict_set(_d1075, pn_str("ret"), pn_str("null")); _d1075; })); pn_dict_set(_d922, pn_str("webgl_set_title"), ({ PVal _d1076 = pn_dict_new(); pn_dict_set(_d1076, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1076, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1076, pn_str("ret"), pn_str("null")); _d1076; })); pn_dict_set(_d922, pn_str("webgl_log"), ({ PVal _d1077 = pn_dict_new(); pn_dict_set(_d1077, pn_str("min"), pn_int(1LL)); pn_dict_set(_d1077, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1077, pn_str("ret"), pn_str("null")); _d1077; })); pn_dict_set(_d922, pn_str("exit"), ({ PVal _d1078 = pn_dict_new(); pn_dict_set(_d1078, pn_str("min"), pn_int(0LL)); pn_dict_set(_d1078, pn_str("max"), pn_int(1LL)); pn_dict_set(_d1078, pn_str("ret"), pn_str("null")); _d1078; })); _d922; }); return _rv; }
  return pn_null();
}

static PVal pf_m6_types_compatible(PVal pv_expected, PVal pv_actual) {
  if (pn_truthy(({ PVal _o1079 = ({ PVal _o1080 = ({ PVal _o1081 = ({ PVal _l1082 = pv_expected; PVal _r1082 = pn_str(""); pn_bool(pn_eq(_l1082, _r1082)); }); pn_truthy(_o1081) ? _o1081 : (({ PVal _l1083 = pv_expected; PVal _r1083 = pn_str("any"); pn_bool(pn_eq(_l1083, _r1083)); })); }); pn_truthy(_o1080) ? _o1080 : (({ PVal _l1084 = pv_actual; PVal _r1084 = pn_str(""); pn_bool(pn_eq(_l1084, _r1084)); })); }); pn_truthy(_o1079) ? _o1079 : (({ PVal _l1085 = pv_actual; PVal _r1085 = pn_str("any"); pn_bool(pn_eq(_l1085, _r1085)); })); }))) {
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l1086 = pv_expected; PVal _r1086 = pv_actual; pn_bool(pn_eq(_l1086, _r1086)); }))) {
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _a1087 = ({ PVal _l1088 = pv_expected; PVal _r1088 = pn_str("float"); pn_bool(pn_eq(_l1088, _r1088)); }); pn_truthy(_a1087) ? (({ PVal _l1089 = pv_actual; PVal _r1089 = pn_str("int"); pn_bool(pn_eq(_l1089, _r1089)); })) : _a1087; }))) {
    { PVal _rv = pn_bool(1); return _rv; }
  }
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_m6_make_checker(PVal pv_ctx) {
  { PVal _rv = ({ PVal _d1090 = pn_dict_new(); pn_dict_set(_d1090, pn_str("ctx"), pv_ctx); pn_dict_set(_d1090, pn_str("scopes"), ({ PVal _l1091 = pn_list_new(); pn_list_push(_l1091, pn_dict_new()); _l1091; })); pn_dict_set(_d1090, pn_str("funcs"), pn_dict_new()); pn_dict_set(_d1090, pn_str("structs"), pn_dict_new()); pn_dict_set(_d1090, pn_str("builtins"), pf_m6_builtin_signatures()); pn_dict_set(_d1090, pn_str("ret_stack"), pn_list_new()); pn_dict_set(_d1090, pn_str("loop_depth"), pn_int(0LL)); _d1090; }); return _rv; }
  return pn_null();
}

static PVal pf_m6_push_scope(PVal pv_c) {
  (void)(pn_list_push(pn_get(pv_c, pn_str("scopes")), pn_dict_new()));
  return pn_null();
}

static PVal pf_m6_pop_scope(PVal pv_c) {
  PVal pv_sc = pn_list_pop(pn_get(pv_c, pn_str("scopes")));
  if (pn_truthy(({ PVal _l1092 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r1092 = pn_int(1LL); pn_bool(pn_cmp(_l1092, _r1092) >= 0); }))) {
    { PVal _it1093 = pn_iter_keys(pv_sc); for (int64_t _i1093 = 0; _i1093 < _it1093.u.l->len; _i1093++) { PVal pv_name = _it1093.u.l->items[_i1093];
      PVal pv_info = pn_get(pv_sc, pv_name);
      if (pn_truthy(({ PVal _a1094 = ({ PVal _a1095 = pn_bool(!pn_truthy(pn_get(pv_info, pn_str("used")))); pn_truthy(_a1095) ? (pn_bool(!pn_truthy(pn_starts_with(pv_name, pn_str("_"))))) : _a1095; }); pn_truthy(_a1094) ? (({ PVal _l1096 = pn_get(pv_info, pn_str("kind")); PVal _r1096 = pn_str("var"); pn_bool(pn_eq(_l1096, _r1096)); })) : _a1094; }))) {
        (void)(pf_m1_report_warning(pn_get(pv_c, pn_str("ctx")), pn_str("W402"), ({ PVal _l1097 = ({ PVal _l1098 = pn_str("unused variable '"); PVal _r1098 = pv_name; pn_add(_l1098, _r1098); }); PVal _r1097 = pn_str("'"); pn_add(_l1097, _r1097); }), pn_get(pv_info, pn_str("line")), pn_get(pv_info, pn_str("col")), pn_str("prefix with '_' if intentionally unused")));
      }
    } }
  }
  return pn_null();
}

static PVal pf_m6_collect_names(PVal pv_c) {
  PVal pv_names = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1099 = pv_i; PVal _r1099 = pn_len(pn_get(pv_c, pn_str("scopes"))); pn_bool(pn_cmp(_l1099, _r1099) < 0); }))) {
    PVal pv_sc = pn_get(pn_get(pv_c, pn_str("scopes")), pv_i);
    { PVal _it1100 = pn_iter_keys(pv_sc); for (int64_t _i1100 = 0; _i1100 < _it1100.u.l->len; _i1100++) { PVal pv_k = _it1100.u.l->items[_i1100];
      (void)(pn_list_push(pv_names, pv_k));
    } }
    pv_i = ({ PVal _l1101 = pv_i; PVal _r1101 = pn_int(1LL); pn_add(_l1101, _r1101); });
  }
  { PVal _it1102 = pn_iter_keys(pn_get(pv_c, pn_str("funcs"))); for (int64_t _i1102 = 0; _i1102 < _it1102.u.l->len; _i1102++) { PVal pv_fk = _it1102.u.l->items[_i1102];
    (void)(pn_list_push(pv_names, pv_fk));
  } }
  { PVal _it1103 = pn_iter_keys(pn_get(pv_c, pn_str("builtins"))); for (int64_t _i1103 = 0; _i1103 < _it1103.u.l->len; _i1103++) { PVal pv_bk = _it1103.u.l->items[_i1103];
    (void)(pn_list_push(pv_names, pv_bk));
  } }
  { PVal _rv = pv_names; return _rv; }
  return pn_null();
}

static PVal pf_m6_lookup_var(PVal pv_c, PVal pv_name) {
  PVal pv_i = ({ PVal _l1104 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r1104 = pn_int(1LL); pn_sub(_l1104, _r1104); });
  while (pn_truthy(({ PVal _l1105 = pv_i; PVal _r1105 = pn_int(0LL); pn_bool(pn_cmp(_l1105, _r1105) >= 0); }))) {
    PVal pv_sc = pn_get(pn_get(pv_c, pn_str("scopes")), pv_i);
    if (pn_truthy(pn_dict_has(pv_sc, pv_name))) {
      { PVal _rv = pn_get(pv_sc, pv_name); return _rv; }
    }
    pv_i = ({ PVal _l1106 = pv_i; PVal _r1106 = pn_int(1LL); pn_sub(_l1106, _r1106); });
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_m6_define_var(PVal pv_c, PVal pv_name, PVal pv_ty, PVal pv_mutable, PVal pv_kind, PVal pv_line, PVal pv_col) {
  PVal pv_top = pn_get(pn_get(pv_c, pn_str("scopes")), ({ PVal _l1107 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r1107 = pn_int(1LL); pn_sub(_l1107, _r1107); }));
  if (pn_truthy(pn_dict_has(pv_top, pv_name))) {
    (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E302"), ({ PVal _l1108 = ({ PVal _l1109 = pn_str("duplicate declaration '"); PVal _r1109 = pv_name; pn_add(_l1109, _r1109); }); PVal _r1108 = pn_str("' in this scope"); pn_add(_l1108, _r1108); }), pv_line, pv_col, pn_str("choose a different variable name")));
    return pn_null();
  }
  if (pn_truthy(({ PVal _a1110 = ({ PVal _l1111 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r1111 = pn_int(1LL); pn_bool(pn_cmp(_l1111, _r1111) > 0); }); pn_truthy(_a1110) ? (({ PVal _l1112 = pf_m6_lookup_var(pv_c, pv_name); PVal _r1112 = pn_null(); pn_bool(!pn_eq(_l1112, _r1112)); })) : _a1110; }))) {
    (void)(pf_m1_report_warning(pn_get(pv_c, pn_str("ctx")), pn_str("W403"), ({ PVal _l1113 = ({ PVal _l1114 = pn_str("variable '"); PVal _r1114 = pv_name; pn_add(_l1114, _r1114); }); PVal _r1113 = pn_str("' shadows an outer binding"); pn_add(_l1113, _r1113); }), pv_line, pv_col, pn_str("rename it to avoid confusion")));
  }
  pn_set(pv_top, pv_name, ({ PVal _d1115 = pn_dict_new(); pn_dict_set(_d1115, pn_str("ty"), pv_ty); pn_dict_set(_d1115, pn_str("mutable"), pv_mutable); pn_dict_set(_d1115, pn_str("used"), pn_bool(0)); pn_dict_set(_d1115, pn_str("kind"), pv_kind); pn_dict_set(_d1115, pn_str("line"), pv_line); pn_dict_set(_d1115, pn_str("col"), pv_col); _d1115; }));
  return pn_null();
}

static PVal pf_m6_always_returns(PVal pv_stmts) {
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1116 = pv_i; PVal _r1116 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1116, _r1116) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _o1117 = ({ PVal _l1118 = pn_get(pv_s, pn_str("k")); PVal _r1118 = pn_str("Return"); pn_bool(pn_eq(_l1118, _r1118)); }); pn_truthy(_o1117) ? _o1117 : (({ PVal _l1119 = pn_get(pv_s, pn_str("k")); PVal _r1119 = pn_str("Throw"); pn_bool(pn_eq(_l1119, _r1119)); })); }))) {
      { PVal _rv = pn_bool(1); return _rv; }
    }
    if (pn_truthy(({ PVal _a1120 = ({ PVal _l1121 = pn_get(pv_s, pn_str("k")); PVal _r1121 = pn_str("If"); pn_bool(pn_eq(_l1121, _r1121)); }); pn_truthy(_a1120) ? (({ PVal _l1122 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r1122 = pn_int(0LL); pn_bool(pn_cmp(_l1122, _r1122) > 0); })) : _a1120; }))) {
      if (pn_truthy(({ PVal _a1123 = pf_m6_always_returns(pn_get(pv_s, pn_str("then"))); pn_truthy(_a1123) ? (pf_m6_always_returns(pn_get(pv_s, pn_str("else")))) : _a1123; }))) {
        { PVal _rv = pn_bool(1); return _rv; }
      }
    }
    pv_i = ({ PVal _l1124 = pv_i; PVal _r1124 = pn_int(1LL); pn_add(_l1124, _r1124); });
  }
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_m6_check(PVal pv_ctx, PVal pv_prog) {
  PVal pv_c = pf_m6_make_checker(pv_ctx);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1125 = pv_i; PVal _r1125 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1125, _r1125) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1126 = pn_get(pv_s, pn_str("k")); PVal _r1126 = pn_str("Fn"); pn_bool(pn_eq(_l1126, _r1126)); }))) {
      PVal pv_fname = pn_get(pv_s, pn_str("name"));
      if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("funcs")), pv_fname))) {
        (void)(pf_m1_report_error(pv_ctx, pn_str("E302"), ({ PVal _l1127 = ({ PVal _l1128 = pn_str("duplicate function '"); PVal _r1128 = pv_fname; pn_add(_l1128, _r1128); }); PVal _r1127 = pn_str("'"); pn_add(_l1127, _r1127); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("rename one of the functions")));
      } else {
        PVal pv_ptypes = pn_list_new();
        PVal pv_j = pn_int(0LL);
        while (pn_truthy(({ PVal _l1129 = pv_j; PVal _r1129 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l1129, _r1129) < 0); }))) {
          (void)(pn_list_push(pv_ptypes, pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_j), pn_str("ty"))));
          pv_j = ({ PVal _l1130 = pv_j; PVal _r1130 = pn_int(1LL); pn_add(_l1130, _r1130); });
        }
        pn_set(pn_get(pv_c, pn_str("funcs")), pv_fname, ({ PVal _d1131 = pn_dict_new(); pn_dict_set(_d1131, pn_str("params"), pv_ptypes); pn_dict_set(_d1131, pn_str("ret"), pn_get(pv_s, pn_str("ret"))); pn_dict_set(_d1131, pn_str("line"), pn_get(pv_s, pn_str("line"))); pn_dict_set(_d1131, pn_str("col"), pn_get(pv_s, pn_str("col"))); _d1131; }));
      }
    } else {
      if (pn_truthy(({ PVal _l1132 = pn_get(pv_s, pn_str("k")); PVal _r1132 = pn_str("Struct"); pn_bool(pn_eq(_l1132, _r1132)); }))) {
        PVal pv_sname = pn_get(pv_s, pn_str("name"));
        if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("structs")), pv_sname))) {
          (void)(pf_m1_report_error(pv_ctx, pn_str("E302"), ({ PVal _l1133 = ({ PVal _l1134 = pn_str("duplicate struct '"); PVal _r1134 = pv_sname; pn_add(_l1134, _r1134); }); PVal _r1133 = pn_str("'"); pn_add(_l1133, _r1133); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("rename one of the structs")));
        } else {
          PVal pv_seen_fields = pn_dict_new();
          PVal pv_fi = pn_int(0LL);
          while (pn_truthy(({ PVal _l1135 = pv_fi; PVal _r1135 = pn_len(pn_get(pv_s, pn_str("fields"))); pn_bool(pn_cmp(_l1135, _r1135) < 0); }))) {
            PVal pv_fld = pn_get(pn_get(pv_s, pn_str("fields")), pv_fi);
            PVal pv_flname = pn_get(pv_fld, pn_str("name"));
            if (pn_truthy(pn_dict_has(pv_seen_fields, pv_flname))) {
              (void)(pf_m1_report_error(pv_ctx, pn_str("E312"), ({ PVal _l1136 = ({ PVal _l1137 = ({ PVal _l1138 = ({ PVal _l1139 = pn_str("duplicate field '"); PVal _r1139 = pv_flname; pn_add(_l1139, _r1139); }); PVal _r1138 = pn_str("' in struct '"); pn_add(_l1138, _r1138); }); PVal _r1137 = pv_sname; pn_add(_l1137, _r1137); }); PVal _r1136 = pn_str("'"); pn_add(_l1136, _r1136); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("remove or rename the duplicate field")));
            } else {
              pn_set(pv_seen_fields, pv_flname, pn_bool(1));
            }
            pv_fi = ({ PVal _l1140 = pv_fi; PVal _r1140 = pn_int(1LL); pn_add(_l1140, _r1140); });
          }
          pn_set(pn_get(pv_c, pn_str("structs")), pv_sname, pn_get(pv_s, pn_str("fields")));
        }
      } else {
        if (pn_truthy(({ PVal _l1141 = pn_get(pv_s, pn_str("k")); PVal _r1141 = pn_str("Import"); pn_bool(pn_eq(_l1141, _r1141)); }))) {
          PVal pv_imported_sigs = pn_null();
          if (pn_truthy(({ PVal _a1142 = ({ PVal _a1143 = ({ PVal _a1144 = ({ PVal _a1145 = pn_dict_has(pv_ctx, pn_str("path")); pn_truthy(_a1145) ? (({ PVal _l1146 = pn_len(pn_get(pv_ctx, pn_str("path"))); PVal _r1146 = pn_int(0LL); pn_bool(pn_cmp(_l1146, _r1146) > 0); })) : _a1145; }); pn_truthy(_a1144) ? (pn_bool(!pn_truthy(pn_starts_with(pn_get(pv_ctx, pn_str("path")), pn_str("<"))))) : _a1144; }); pn_truthy(_a1143) ? (pn_dict_has(pv_s, pn_str("path"))) : _a1143; }); pn_truthy(_a1142) ? (({ PVal _l1147 = pn_len(pn_get(pv_s, pn_str("path"))); PVal _r1147 = pn_int(0LL); pn_bool(pn_cmp(_l1147, _r1147) > 0); })) : _a1142; }))) {
            PVal pv_dep = pf_m6_chk_resolve_module(pn_get(pv_ctx, pn_str("path")), pn_get(pv_s, pn_str("path")));
            PVal pv_vis = pn_dict_new();
            pv_imported_sigs = pf_m6_chk_load_exports(pv_dep, pv_vis);
          }
          PVal pv_aliases = pn_null();
          if (pn_truthy(pn_dict_has(pv_s, pn_str("aliases")))) {
            pv_aliases = pn_get(pv_s, pn_str("aliases"));
          }
          PVal pv_ni = pn_int(0LL);
          while (pn_truthy(({ PVal _l1148 = pv_ni; PVal _r1148 = pn_len(pn_get(pv_s, pn_str("names"))); pn_bool(pn_cmp(_l1148, _r1148) < 0); }))) {
            PVal pv_nm = pn_get(pn_get(pv_s, pn_str("names")), pv_ni);
            PVal pv_orig = pv_nm;
            if (pn_truthy(({ PVal _a1149 = ({ PVal _l1150 = pv_aliases; PVal _r1150 = pn_null(); pn_bool(!pn_eq(_l1150, _r1150)); }); pn_truthy(_a1149) ? (pn_dict_has(pv_aliases, pv_nm)) : _a1149; }))) {
              pv_orig = pn_get(pv_aliases, pv_nm);
            }
            if (pn_truthy(({ PVal _a1151 = ({ PVal _l1152 = pv_imported_sigs; PVal _r1152 = pn_null(); pn_bool(!pn_eq(_l1152, _r1152)); }); pn_truthy(_a1151) ? (pn_dict_has(pn_get(pv_imported_sigs, pn_str("fns")), pv_orig)) : _a1151; }))) {
              if (pn_truthy(pn_bool(!pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("funcs")), pv_nm))))) {
                pn_set(pn_get(pv_c, pn_str("funcs")), pv_nm, pn_get(pn_get(pv_imported_sigs, pn_str("fns")), pv_orig));
              }
              (void)(pf_m6_define_var(pv_c, pv_nm, pn_str("fn"), pn_bool(0), pn_str("import"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
            } else {
              if (pn_truthy(({ PVal _a1153 = ({ PVal _l1154 = pv_imported_sigs; PVal _r1154 = pn_null(); pn_bool(!pn_eq(_l1154, _r1154)); }); pn_truthy(_a1153) ? (pn_dict_has(pn_get(pv_imported_sigs, pn_str("vars")), pv_orig)) : _a1153; }))) {
                (void)(pf_m6_define_var(pv_c, pv_nm, pn_get(pn_get(pv_imported_sigs, pn_str("vars")), pv_orig), pn_bool(0), pn_str("import"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
              } else {
                (void)(pf_m6_define_var(pv_c, pv_nm, pn_str("any"), pn_bool(0), pn_str("import"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
              }
            }
            pv_ni = ({ PVal _l1155 = pv_ni; PVal _r1155 = pn_int(1LL); pn_add(_l1155, _r1155); });
          }
        }
      }
    }
    pv_i = ({ PVal _l1156 = pv_i; PVal _r1156 = pn_int(1LL); pn_add(_l1156, _r1156); });
  }
  (void)(pf_m6_check_stmts(pv_c, pv_stmts));
  return pn_null();
}

static PVal pf_m6_check_stmts(PVal pv_c, PVal pv_stmts) {
  PVal pv_terminated = pn_bool(0);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1157 = pv_i; PVal _r1157 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1157, _r1157) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(pv_terminated)) {
      (void)(pf_m1_report_warning(pn_get(pv_c, pn_str("ctx")), pn_str("W401"), pn_str("unreachable code"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("remove dead statements after return/break/continue/throw")));
      break;
    }
    (void)(pf_m6_check_stmt(pv_c, pv_s));
    if (pn_truthy(({ PVal _o1158 = ({ PVal _o1159 = ({ PVal _o1160 = ({ PVal _l1161 = pn_get(pv_s, pn_str("k")); PVal _r1161 = pn_str("Return"); pn_bool(pn_eq(_l1161, _r1161)); }); pn_truthy(_o1160) ? _o1160 : (({ PVal _l1162 = pn_get(pv_s, pn_str("k")); PVal _r1162 = pn_str("Break"); pn_bool(pn_eq(_l1162, _r1162)); })); }); pn_truthy(_o1159) ? _o1159 : (({ PVal _l1163 = pn_get(pv_s, pn_str("k")); PVal _r1163 = pn_str("Continue"); pn_bool(pn_eq(_l1163, _r1163)); })); }); pn_truthy(_o1158) ? _o1158 : (({ PVal _l1164 = pn_get(pv_s, pn_str("k")); PVal _r1164 = pn_str("Throw"); pn_bool(pn_eq(_l1164, _r1164)); })); }))) {
      pv_terminated = pn_bool(1);
    }
    pv_i = ({ PVal _l1165 = pv_i; PVal _r1165 = pn_int(1LL); pn_add(_l1165, _r1165); });
  }
  return pn_null();
}

static PVal pf_m6_check_stmt(PVal pv_c, PVal pv_s) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l1166 = pv_k; PVal _r1166 = pn_str("Let"); pn_bool(pn_eq(_l1166, _r1166)); }))) {
    PVal pv_vt = pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("val")));
    PVal pv_declared = pn_get(pv_s, pn_str("ty"));
    if (pn_truthy(({ PVal _a1167 = ({ PVal _l1168 = pv_declared; PVal _r1168 = pn_str(""); pn_bool(!pn_eq(_l1168, _r1168)); }); pn_truthy(_a1167) ? (pn_bool(!pn_truthy(pf_m6_types_compatible(pv_declared, pv_vt)))) : _a1167; }))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1169 = ({ PVal _l1170 = ({ PVal _l1171 = ({ PVal _l1172 = ({ PVal _l1173 = pn_str("type mismatch for '"); PVal _r1173 = pn_get(pv_s, pn_str("name")); pn_add(_l1173, _r1173); }); PVal _r1172 = pn_str("': expected "); pn_add(_l1172, _r1172); }); PVal _r1171 = pv_declared; pn_add(_l1171, _r1171); }); PVal _r1170 = pn_str(", got "); pn_add(_l1170, _r1170); }); PVal _r1169 = pv_vt; pn_add(_l1169, _r1169); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("change the value or type annotation")));
    }
    if (pn_truthy(({ PVal _l1174 = pv_declared; PVal _r1174 = pn_str(""); pn_bool(pn_eq(_l1174, _r1174)); }))) {
      pv_declared = pv_vt;
    }
    if (pn_truthy(({ PVal _l1175 = pv_declared; PVal _r1175 = pn_str(""); pn_bool(pn_eq(_l1175, _r1175)); }))) {
      pv_declared = pn_str("any");
    }
    (void)(pf_m6_define_var(pv_c, pn_get(pv_s, pn_str("name")), pv_declared, pn_get(pv_s, pn_str("mutable")), pn_str("var"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1176 = pv_k; PVal _r1176 = pn_str("Assign"); pn_bool(pn_eq(_l1176, _r1176)); }))) {
    PVal pv_rhs_ty = pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("val")));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    if (pn_truthy(({ PVal _l1177 = pn_get(pv_tgt, pn_str("k")); PVal _r1177 = pn_str("Ident"); pn_bool(pn_eq(_l1177, _r1177)); }))) {
      PVal pv_info = pf_m6_lookup_var(pv_c, pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l1178 = pv_info; PVal _r1178 = pn_null(); pn_bool(pn_eq(_l1178, _r1178)); }))) {
        PVal pv_hint = pf_m1_suggest_identifier(pn_get(pv_tgt, pn_str("name")), pf_m6_collect_names(pv_c));
        PVal pv_hmsg = ({ PVal _l1179 = ({ PVal _l1180 = ({ PVal _l1181 = ({ PVal _l1182 = pn_str("declare '"); PVal _r1182 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1182, _r1182); }); PVal _r1181 = pn_str("' with 'var "); pn_add(_l1181, _r1181); }); PVal _r1180 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1180, _r1180); }); PVal _r1179 = pn_str(" = ...'"); pn_add(_l1179, _r1179); });
        if (pn_truthy(({ PVal _l1183 = pv_hint; PVal _r1183 = pn_str(""); pn_bool(!pn_eq(_l1183, _r1183)); }))) {
          pv_hmsg = ({ PVal _l1184 = ({ PVal _l1185 = pn_str("did you mean '"); PVal _r1185 = pv_hint; pn_add(_l1185, _r1185); }); PVal _r1184 = pn_str("'?"); pn_add(_l1184, _r1184); });
        }
        (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E301"), ({ PVal _l1186 = ({ PVal _l1187 = pn_str("undefined variable '"); PVal _r1187 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1187, _r1187); }); PVal _r1186 = pn_str("'"); pn_add(_l1186, _r1186); }), pn_get(pv_tgt, pn_str("line")), pn_get(pv_tgt, pn_str("col")), pv_hmsg));
        return pn_null();
      }
      pn_set(pv_info, pn_str("used"), pn_bool(1));
      if (pn_truthy(pn_bool(!pn_truthy(pn_get(pv_info, pn_str("mutable")))))) {
        (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E303"), ({ PVal _l1188 = ({ PVal _l1189 = pn_str("cannot assign to immutable variable '"); PVal _r1189 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1189, _r1189); }); PVal _r1188 = pn_str("'"); pn_add(_l1188, _r1188); }), pn_get(pv_tgt, pn_str("line")), pn_get(pv_tgt, pn_str("col")), ({ PVal _l1190 = ({ PVal _l1191 = pn_str("declare it with 'var "); PVal _r1191 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1191, _r1191); }); PVal _r1190 = pn_str(" = ...' to allow mutation"); pn_add(_l1190, _r1190); })));
      }
      if (pn_truthy(pn_bool(!pn_truthy(pf_m6_types_compatible(pn_get(pv_info, pn_str("ty")), pv_rhs_ty))))) {
        (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1192 = ({ PVal _l1193 = ({ PVal _l1194 = ({ PVal _l1195 = ({ PVal _l1196 = pn_str("cannot assign "); PVal _r1196 = pv_rhs_ty; pn_add(_l1196, _r1196); }); PVal _r1195 = pn_str(" to '"); pn_add(_l1195, _r1195); }); PVal _r1194 = pn_get(pv_tgt, pn_str("name")); pn_add(_l1194, _r1194); }); PVal _r1193 = pn_str("' of type "); pn_add(_l1193, _r1193); }); PVal _r1192 = pn_get(pv_info, pn_str("ty")); pn_add(_l1192, _r1192); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("ensure assigned value matches declared type")));
      }
      if (pn_truthy(({ PVal _a1197 = ({ PVal _l1198 = pn_get(pv_s, pn_str("op")); PVal _r1198 = pn_str("/="); pn_bool(pn_eq(_l1198, _r1198)); }); pn_truthy(_a1197) ? (({ PVal _o1199 = ({ PVal _l1200 = pn_get(pv_info, pn_str("ty")); PVal _r1200 = pn_str("float"); pn_bool(pn_eq(_l1200, _r1200)); }); pn_truthy(_o1199) ? _o1199 : (({ PVal _l1201 = pv_rhs_ty; PVal _r1201 = pn_str("float"); pn_bool(pn_eq(_l1201, _r1201)); })); })) : _a1197; }))) {
        pn_set(pv_s, pn_str("div_float"), pn_bool(1));
      }
    } else {
      if (pn_truthy(({ PVal _l1202 = pn_get(pv_tgt, pn_str("k")); PVal _r1202 = pn_str("Index"); pn_bool(pn_eq(_l1202, _r1202)); }))) {
        (void)(pf_m6_check_expr(pv_c, pn_get(pv_tgt, pn_str("obj"))));
        (void)(pf_m6_check_expr(pv_c, pn_get(pv_tgt, pn_str("idx"))));
        if (pn_truthy(({ PVal _a1203 = ({ PVal _l1204 = pn_get(pv_s, pn_str("op")); PVal _r1204 = pn_str("/="); pn_bool(pn_eq(_l1204, _r1204)); }); pn_truthy(_a1203) ? (({ PVal _l1205 = pv_rhs_ty; PVal _r1205 = pn_str("float"); pn_bool(pn_eq(_l1205, _r1205)); })) : _a1203; }))) {
          pn_set(pv_s, pn_str("div_float"), pn_bool(1));
        }
      } else {
        if (pn_truthy(({ PVal _l1206 = pn_get(pv_tgt, pn_str("k")); PVal _r1206 = pn_str("Field"); pn_bool(pn_eq(_l1206, _r1206)); }))) {
          (void)(pf_m6_check_expr(pv_c, pn_get(pv_tgt, pn_str("obj"))));
          if (pn_truthy(({ PVal _a1207 = ({ PVal _l1208 = pn_get(pv_s, pn_str("op")); PVal _r1208 = pn_str("/="); pn_bool(pn_eq(_l1208, _r1208)); }); pn_truthy(_a1207) ? (({ PVal _l1209 = pv_rhs_ty; PVal _r1209 = pn_str("float"); pn_bool(pn_eq(_l1209, _r1209)); })) : _a1207; }))) {
            pn_set(pv_s, pn_str("div_float"), pn_bool(1));
          }
        }
      }
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1210 = pv_k; PVal _r1210 = pn_str("Fn"); pn_bool(pn_eq(_l1210, _r1210)); }))) {
    (void)(pf_m6_push_scope(pv_c));
    (void)(pn_list_push(pn_get(pv_c, pn_str("ret_stack")), pn_get(pv_s, pn_str("ret"))));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1211 = pv_i; PVal _r1211 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l1211, _r1211) < 0); }))) {
      PVal pv_prm = pn_get(pn_get(pv_s, pn_str("params")), pv_i);
      (void)(pf_m6_define_var(pv_c, pn_get(pv_prm, pn_str("name")), pn_get(pv_prm, pn_str("ty")), pn_bool(1), pn_str("param"), pn_get(pv_prm, pn_str("line")), pn_get(pv_prm, pn_str("col"))));
      pv_i = ({ PVal _l1212 = pv_i; PVal _r1212 = pn_int(1LL); pn_add(_l1212, _r1212); });
    }
    (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    if (pn_truthy(({ PVal _a1213 = ({ PVal _a1214 = ({ PVal _l1215 = pn_get(pv_s, pn_str("ret")); PVal _r1215 = pn_str("any"); pn_bool(!pn_eq(_l1215, _r1215)); }); pn_truthy(_a1214) ? (({ PVal _l1216 = pn_get(pv_s, pn_str("ret")); PVal _r1216 = pn_str("null"); pn_bool(!pn_eq(_l1216, _r1216)); })) : _a1214; }); pn_truthy(_a1213) ? (pn_bool(!pn_truthy(pf_m6_always_returns(pn_get(pv_s, pn_str("body")))))) : _a1213; }))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E308"), ({ PVal _l1217 = ({ PVal _l1218 = ({ PVal _l1219 = pn_str("function '"); PVal _r1219 = pn_get(pv_s, pn_str("name")); pn_add(_l1219, _r1219); }); PVal _r1218 = pn_str("' may exit without returning "); pn_add(_l1218, _r1218); }); PVal _r1217 = pn_get(pv_s, pn_str("ret")); pn_add(_l1217, _r1217); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("add a 'return' statement on every path")));
    }
    (void)(pn_list_pop(pn_get(pv_c, pn_str("ret_stack"))));
    (void)(pf_m6_pop_scope(pv_c));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1220 = pv_k; PVal _r1220 = pn_str("Return"); pn_bool(pn_eq(_l1220, _r1220)); }))) {
    if (pn_truthy(({ PVal _l1221 = pn_len(pn_get(pv_c, pn_str("ret_stack"))); PVal _r1221 = pn_int(0LL); pn_bool(pn_eq(_l1221, _r1221)); }))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E310"), pn_str("'return' outside of function"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("only use 'return' inside an 'fn' body")));
      return pn_null();
    }
    PVal pv_expected = pn_get(pn_get(pv_c, pn_str("ret_stack")), ({ PVal _l1222 = pn_len(pn_get(pv_c, pn_str("ret_stack"))); PVal _r1222 = pn_int(1LL); pn_sub(_l1222, _r1222); }));
    PVal pv_actual = pn_str("null");
    if (pn_truthy(({ PVal _l1223 = pn_get(pv_s, pn_str("val")); PVal _r1223 = pn_null(); pn_bool(!pn_eq(_l1223, _r1223)); }))) {
      pv_actual = pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("val")));
    }
    if (pn_truthy(pn_bool(!pn_truthy(pf_m6_types_compatible(pv_expected, pv_actual))))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E307"), ({ PVal _l1224 = ({ PVal _l1225 = ({ PVal _l1226 = pn_str("return type mismatch: expected "); PVal _r1226 = pv_expected; pn_add(_l1226, _r1226); }); PVal _r1225 = pn_str(", got "); pn_add(_l1225, _r1225); }); PVal _r1224 = pv_actual; pn_add(_l1224, _r1224); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), ({ PVal _l1227 = pn_str("return a value of type "); PVal _r1227 = pv_expected; pn_add(_l1227, _r1227); })));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _o1228 = ({ PVal _l1229 = pv_k; PVal _r1229 = pn_str("Break"); pn_bool(pn_eq(_l1229, _r1229)); }); pn_truthy(_o1228) ? _o1228 : (({ PVal _l1230 = pv_k; PVal _r1230 = pn_str("Continue"); pn_bool(pn_eq(_l1230, _r1230)); })); }))) {
    if (pn_truthy(({ PVal _l1231 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1231 = pn_int(0LL); pn_bool(pn_eq(_l1231, _r1231)); }))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E310"), ({ PVal _l1232 = ({ PVal _l1233 = pn_str("'"); PVal _r1233 = pn_lower(pv_k); pn_add(_l1233, _r1233); }); PVal _r1232 = pn_str("' outside of loop"); pn_add(_l1232, _r1232); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("use inside 'while' or 'for'")));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1234 = pv_k; PVal _r1234 = pn_str("If"); pn_bool(pn_eq(_l1234, _r1234)); }))) {
    PVal pv_ct = pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("cond")));
    if (pn_truthy(({ PVal _a1235 = ({ PVal _l1236 = pv_ct; PVal _r1236 = pn_str("any"); pn_bool(!pn_eq(_l1236, _r1236)); }); pn_truthy(_a1235) ? (({ PVal _l1237 = pv_ct; PVal _r1237 = pn_str("bool"); pn_bool(!pn_eq(_l1237, _r1237)); })) : _a1235; }))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1238 = pn_str("condition must be bool, got "); PVal _r1238 = pv_ct; pn_add(_l1238, _r1238); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("use a boolean comparison")));
    }
    (void)(pf_m6_push_scope(pv_c));
    (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("then"))));
    (void)(pf_m6_pop_scope(pv_c));
    if (pn_truthy(({ PVal _l1239 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r1239 = pn_int(0LL); pn_bool(pn_cmp(_l1239, _r1239) > 0); }))) {
      (void)(pf_m6_push_scope(pv_c));
      (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("else"))));
      (void)(pf_m6_pop_scope(pv_c));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1240 = pv_k; PVal _r1240 = pn_str("While"); pn_bool(pn_eq(_l1240, _r1240)); }))) {
    PVal pv_ct = pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("cond")));
    if (pn_truthy(({ PVal _a1241 = ({ PVal _l1242 = pv_ct; PVal _r1242 = pn_str("any"); pn_bool(!pn_eq(_l1242, _r1242)); }); pn_truthy(_a1241) ? (({ PVal _l1243 = pv_ct; PVal _r1243 = pn_str("bool"); pn_bool(!pn_eq(_l1243, _r1243)); })) : _a1241; }))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1244 = pn_str("while condition must be bool, got "); PVal _r1244 = pv_ct; pn_add(_l1244, _r1244); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("use a boolean expression")));
    }
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l1245 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1245 = pn_int(1LL); pn_add(_l1245, _r1245); }));
    (void)(pf_m6_push_scope(pv_c));
    (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    (void)(pf_m6_pop_scope(pv_c));
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l1246 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1246 = pn_int(1LL); pn_sub(_l1246, _r1246); }));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1247 = pv_k; PVal _r1247 = pn_str("For"); pn_bool(pn_eq(_l1247, _r1247)); }))) {
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("iter"))));
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l1248 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1248 = pn_int(1LL); pn_add(_l1248, _r1248); }));
    (void)(pf_m6_push_scope(pv_c));
    (void)(pf_m6_define_var(pv_c, pn_get(pv_s, pn_str("var")), pn_str("any"), pn_bool(0), pn_str("loop"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
    (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    (void)(pf_m6_pop_scope(pv_c));
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l1249 = pn_get(pv_c, pn_str("loop_depth")); PVal _r1249 = pn_int(1LL); pn_sub(_l1249, _r1249); }));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1250 = pv_k; PVal _r1250 = pn_str("Try"); pn_bool(pn_eq(_l1250, _r1250)); }))) {
    (void)(pf_m6_push_scope(pv_c));
    (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    (void)(pf_m6_pop_scope(pv_c));
    if (pn_truthy(({ PVal _l1251 = pn_len(pn_get(pv_s, pn_str("catch"))); PVal _r1251 = pn_int(0LL); pn_bool(pn_cmp(_l1251, _r1251) > 0); }))) {
      (void)(pf_m6_push_scope(pv_c));
      (void)(pf_m6_define_var(pv_c, pn_get(pv_s, pn_str("err")), pn_str("any"), pn_bool(0), pn_str("param"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
      (void)(pf_m6_check_stmts(pv_c, pn_get(pv_s, pn_str("catch"))));
      (void)(pf_m6_pop_scope(pv_c));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _o1252 = ({ PVal _l1253 = pv_k; PVal _r1253 = pn_str("Throw"); pn_bool(pn_eq(_l1253, _r1253)); }); pn_truthy(_o1252) ? _o1252 : (({ PVal _l1254 = pv_k; PVal _r1254 = pn_str("Assert"); pn_bool(pn_eq(_l1254, _r1254)); })); }))) {
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("val"))));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l1255 = pv_k; PVal _r1255 = pn_str("ExprStmt"); pn_bool(pn_eq(_l1255, _r1255)); }))) {
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_s, pn_str("expr"))));
    return pn_null();
  }
  return pn_null();
}

static PVal pf_m6_check_expr(PVal pv_c, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1256 = pv_k; PVal _r1256 = pn_str("Int"); pn_bool(pn_eq(_l1256, _r1256)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1257 = pv_k; PVal _r1257 = pn_str("Float"); pn_bool(pn_eq(_l1257, _r1257)); }))) {
    { PVal _rv = pn_str("float"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1258 = pv_k; PVal _r1258 = pn_str("Str"); pn_bool(pn_eq(_l1258, _r1258)); }))) {
    { PVal _rv = pn_str("string"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1259 = pv_k; PVal _r1259 = pn_str("Bool"); pn_bool(pn_eq(_l1259, _r1259)); }))) {
    { PVal _rv = pn_str("bool"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1260 = pv_k; PVal _r1260 = pn_str("Null"); pn_bool(pn_eq(_l1260, _r1260)); }))) {
    { PVal _rv = pn_str("null"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1261 = pv_k; PVal _r1261 = pn_str("Array"); pn_bool(pn_eq(_l1261, _r1261)); }))) {
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1262 = pv_i; PVal _r1262 = pn_len(pn_get(pv_e, pn_str("items"))); pn_bool(pn_cmp(_l1262, _r1262) < 0); }))) {
      (void)(pf_m6_check_expr(pv_c, pn_get(pn_get(pv_e, pn_str("items")), pv_i)));
      pv_i = ({ PVal _l1263 = pv_i; PVal _r1263 = pn_int(1LL); pn_add(_l1263, _r1263); });
    }
    { PVal _rv = pn_str("array"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1264 = pv_k; PVal _r1264 = pn_str("Dict"); pn_bool(pn_eq(_l1264, _r1264)); }))) {
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1265 = pv_i; PVal _r1265 = pn_len(pn_get(pv_e, pn_str("entries"))); pn_bool(pn_cmp(_l1265, _r1265) < 0); }))) {
      PVal pv_pair = pn_get(pn_get(pv_e, pn_str("entries")), pv_i);
      (void)(pf_m6_check_expr(pv_c, pn_get(pv_pair, pn_int(0LL))));
      (void)(pf_m6_check_expr(pv_c, pn_get(pv_pair, pn_int(1LL))));
      pv_i = ({ PVal _l1266 = pv_i; PVal _r1266 = pn_int(1LL); pn_add(_l1266, _r1266); });
    }
    { PVal _rv = pn_str("dict"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1267 = pv_k; PVal _r1267 = pn_str("Ident"); pn_bool(pn_eq(_l1267, _r1267)); }))) {
    PVal pv_name = pn_get(pv_e, pn_str("name"));
    PVal pv_info = pf_m6_lookup_var(pv_c, pv_name);
    if (pn_truthy(({ PVal _l1268 = pv_info; PVal _r1268 = pn_null(); pn_bool(!pn_eq(_l1268, _r1268)); }))) {
      pn_set(pv_info, pn_str("used"), pn_bool(1));
      { PVal _rv = pn_get(pv_info, pn_str("ty")); return _rv; }
    }
    if (pn_truthy(({ PVal _o1269 = pn_dict_has(pn_get(pv_c, pn_str("funcs")), pv_name); pn_truthy(_o1269) ? _o1269 : (pn_dict_has(pn_get(pv_c, pn_str("builtins")), pv_name)); }))) {
      { PVal _rv = pn_str("fn"); return _rv; }
    }
    PVal pv_hint = pf_m1_suggest_identifier(pv_name, pf_m6_collect_names(pv_c));
    PVal pv_hmsg = ({ PVal _l1270 = ({ PVal _l1271 = pn_str("declare '"); PVal _r1271 = pv_name; pn_add(_l1271, _r1271); }); PVal _r1270 = pn_str("' before use"); pn_add(_l1270, _r1270); });
    if (pn_truthy(({ PVal _l1272 = pv_hint; PVal _r1272 = pn_str(""); pn_bool(!pn_eq(_l1272, _r1272)); }))) {
      pv_hmsg = ({ PVal _l1273 = ({ PVal _l1274 = pn_str("did you mean '"); PVal _r1274 = pv_hint; pn_add(_l1274, _r1274); }); PVal _r1273 = pn_str("'?"); pn_add(_l1273, _r1273); });
    }
    (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E301"), ({ PVal _l1275 = ({ PVal _l1276 = pn_str("undefined variable '"); PVal _r1276 = pv_name; pn_add(_l1276, _r1276); }); PVal _r1275 = pn_str("'"); pn_add(_l1275, _r1275); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pv_hmsg));
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1277 = pv_k; PVal _r1277 = pn_str("Un"); pn_bool(pn_eq(_l1277, _r1277)); }))) {
    PVal pv_et = pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l1278 = pn_get(pv_e, pn_str("op")); PVal _r1278 = pn_str("not"); pn_bool(pn_eq(_l1278, _r1278)); }))) {
      { PVal _rv = pn_str("bool"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1279 = pn_get(pv_e, pn_str("op")); PVal _r1279 = pn_str("-"); pn_bool(pn_eq(_l1279, _r1279)); }))) {
      if (pn_truthy(({ PVal _a1280 = ({ PVal _a1281 = ({ PVal _l1282 = pv_et; PVal _r1282 = pn_str("any"); pn_bool(!pn_eq(_l1282, _r1282)); }); pn_truthy(_a1281) ? (({ PVal _l1283 = pv_et; PVal _r1283 = pn_str("int"); pn_bool(!pn_eq(_l1283, _r1283)); })) : _a1281; }); pn_truthy(_a1280) ? (({ PVal _l1284 = pv_et; PVal _r1284 = pn_str("float"); pn_bool(!pn_eq(_l1284, _r1284)); })) : _a1280; }))) {
        (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1285 = pn_str("cannot negate "); PVal _r1285 = pv_et; pn_add(_l1285, _r1285); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("unary '-' expects int or float")));
      }
      { PVal _rv = pv_et; return _rv; }
    }
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1286 = pv_k; PVal _r1286 = pn_str("Bin"); pn_bool(pn_eq(_l1286, _r1286)); }))) {
    PVal pv_lt = pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("l")));
    PVal pv_rt = pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("r")));
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _a1287 = ({ PVal _a1288 = ({ PVal _o1289 = ({ PVal _o1290 = ({ PVal _l1291 = pv_op; PVal _r1291 = pn_str("/"); pn_bool(pn_eq(_l1291, _r1291)); }); pn_truthy(_o1290) ? _o1290 : (({ PVal _l1292 = pv_op; PVal _r1292 = pn_str("div"); pn_bool(pn_eq(_l1292, _r1292)); })); }); pn_truthy(_o1289) ? _o1289 : (({ PVal _l1293 = pv_op; PVal _r1293 = pn_str("%"); pn_bool(pn_eq(_l1293, _r1293)); })); }); pn_truthy(_a1288) ? (({ PVal _l1294 = pn_get(pn_get(pv_e, pn_str("r")), pn_str("k")); PVal _r1294 = pn_str("Int"); pn_bool(pn_eq(_l1294, _r1294)); })) : _a1288; }); pn_truthy(_a1287) ? (({ PVal _l1295 = pn_get(pn_get(pv_e, pn_str("r")), pn_str("v")); PVal _r1295 = pn_int(0LL); pn_bool(pn_eq(_l1295, _r1295)); })) : _a1287; }))) {
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E309"), pn_str("division by zero"), pn_get(pn_get(pv_e, pn_str("r")), pn_str("line")), pn_get(pn_get(pv_e, pn_str("r")), pn_str("col")), pn_str("divisor cannot be constant 0")));
    }
    if (pn_truthy(({ PVal _a1296 = ({ PVal _o1297 = ({ PVal _l1298 = pv_op; PVal _r1298 = pn_str("/"); pn_bool(pn_eq(_l1298, _r1298)); }); pn_truthy(_o1297) ? _o1297 : (({ PVal _l1299 = pv_op; PVal _r1299 = pn_str("div"); pn_bool(pn_eq(_l1299, _r1299)); })); }); pn_truthy(_a1296) ? (({ PVal _o1300 = ({ PVal _l1301 = pv_lt; PVal _r1301 = pn_str("float"); pn_bool(pn_eq(_l1301, _r1301)); }); pn_truthy(_o1300) ? _o1300 : (({ PVal _l1302 = pv_rt; PVal _r1302 = pn_str("float"); pn_bool(pn_eq(_l1302, _r1302)); })); })) : _a1296; }))) {
      pn_set(pv_e, pn_str("div_float"), pn_bool(1));
    }
    if (pn_truthy(({ PVal _o1303 = ({ PVal _o1304 = ({ PVal _o1305 = ({ PVal _o1306 = ({ PVal _o1307 = ({ PVal _o1308 = ({ PVal _o1309 = ({ PVal _l1310 = pv_op; PVal _r1310 = pn_str("=="); pn_bool(pn_eq(_l1310, _r1310)); }); pn_truthy(_o1309) ? _o1309 : (({ PVal _l1311 = pv_op; PVal _r1311 = pn_str("!="); pn_bool(pn_eq(_l1311, _r1311)); })); }); pn_truthy(_o1308) ? _o1308 : (({ PVal _l1312 = pv_op; PVal _r1312 = pn_str("<"); pn_bool(pn_eq(_l1312, _r1312)); })); }); pn_truthy(_o1307) ? _o1307 : (({ PVal _l1313 = pv_op; PVal _r1313 = pn_str("<="); pn_bool(pn_eq(_l1313, _r1313)); })); }); pn_truthy(_o1306) ? _o1306 : (({ PVal _l1314 = pv_op; PVal _r1314 = pn_str(">"); pn_bool(pn_eq(_l1314, _r1314)); })); }); pn_truthy(_o1305) ? _o1305 : (({ PVal _l1315 = pv_op; PVal _r1315 = pn_str(">="); pn_bool(pn_eq(_l1315, _r1315)); })); }); pn_truthy(_o1304) ? _o1304 : (({ PVal _l1316 = pv_op; PVal _r1316 = pn_str("and"); pn_bool(pn_eq(_l1316, _r1316)); })); }); pn_truthy(_o1303) ? _o1303 : (({ PVal _l1317 = pv_op; PVal _r1317 = pn_str("or"); pn_bool(pn_eq(_l1317, _r1317)); })); }))) {
      { PVal _rv = pn_str("bool"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1318 = pv_op; PVal _r1318 = pn_str("+"); pn_bool(pn_eq(_l1318, _r1318)); }))) {
      if (pn_truthy(({ PVal _o1319 = ({ PVal _l1320 = pv_lt; PVal _r1320 = pn_str("string"); pn_bool(pn_eq(_l1320, _r1320)); }); pn_truthy(_o1319) ? _o1319 : (({ PVal _l1321 = pv_rt; PVal _r1321 = pn_str("string"); pn_bool(pn_eq(_l1321, _r1321)); })); }))) {
        { PVal _rv = pn_str("string"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1322 = ({ PVal _l1323 = pv_lt; PVal _r1323 = pn_str("int"); pn_bool(pn_eq(_l1323, _r1323)); }); pn_truthy(_a1322) ? (({ PVal _l1324 = pv_rt; PVal _r1324 = pn_str("int"); pn_bool(pn_eq(_l1324, _r1324)); })) : _a1322; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1325 = ({ PVal _o1326 = ({ PVal _l1327 = pv_lt; PVal _r1327 = pn_str("int"); pn_bool(pn_eq(_l1327, _r1327)); }); pn_truthy(_o1326) ? _o1326 : (({ PVal _l1328 = pv_lt; PVal _r1328 = pn_str("float"); pn_bool(pn_eq(_l1328, _r1328)); })); }); pn_truthy(_a1325) ? (({ PVal _o1329 = ({ PVal _l1330 = pv_rt; PVal _r1330 = pn_str("int"); pn_bool(pn_eq(_l1330, _r1330)); }); pn_truthy(_o1329) ? _o1329 : (({ PVal _l1331 = pv_rt; PVal _r1331 = pn_str("float"); pn_bool(pn_eq(_l1331, _r1331)); })); })) : _a1325; }))) {
        { PVal _rv = pn_str("float"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1332 = ({ PVal _l1333 = pv_lt; PVal _r1333 = pn_str("array"); pn_bool(pn_eq(_l1333, _r1333)); }); pn_truthy(_a1332) ? (({ PVal _l1334 = pv_rt; PVal _r1334 = pn_str("array"); pn_bool(pn_eq(_l1334, _r1334)); })) : _a1332; }))) {
        { PVal _rv = pn_str("array"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1335 = ({ PVal _l1336 = pv_lt; PVal _r1336 = pn_str("any"); pn_bool(!pn_eq(_l1336, _r1336)); }); pn_truthy(_a1335) ? (({ PVal _l1337 = pv_rt; PVal _r1337 = pn_str("any"); pn_bool(!pn_eq(_l1337, _r1337)); })) : _a1335; }))) {
        (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1338 = ({ PVal _l1339 = ({ PVal _l1340 = pn_str("invalid operands for '+': "); PVal _r1340 = pv_lt; pn_add(_l1340, _r1340); }); PVal _r1339 = pn_str(" and "); pn_add(_l1339, _r1339); }); PVal _r1338 = pv_rt; pn_add(_l1338, _r1338); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("convert with str(...) or match types")));
      }
      { PVal _rv = pn_str("any"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1341 = ({ PVal _o1342 = ({ PVal _o1343 = ({ PVal _o1344 = ({ PVal _l1345 = pv_op; PVal _r1345 = pn_str("-"); pn_bool(pn_eq(_l1345, _r1345)); }); pn_truthy(_o1344) ? _o1344 : (({ PVal _l1346 = pv_op; PVal _r1346 = pn_str("*"); pn_bool(pn_eq(_l1346, _r1346)); })); }); pn_truthy(_o1343) ? _o1343 : (({ PVal _l1347 = pv_op; PVal _r1347 = pn_str("/"); pn_bool(pn_eq(_l1347, _r1347)); })); }); pn_truthy(_o1342) ? _o1342 : (({ PVal _l1348 = pv_op; PVal _r1348 = pn_str("div"); pn_bool(pn_eq(_l1348, _r1348)); })); }); pn_truthy(_o1341) ? _o1341 : (({ PVal _l1349 = pv_op; PVal _r1349 = pn_str("%"); pn_bool(pn_eq(_l1349, _r1349)); })); }))) {
      if (pn_truthy(({ PVal _a1350 = ({ PVal _a1351 = ({ PVal _l1352 = pv_lt; PVal _r1352 = pn_str("any"); pn_bool(!pn_eq(_l1352, _r1352)); }); pn_truthy(_a1351) ? (({ PVal _l1353 = pv_lt; PVal _r1353 = pn_str("int"); pn_bool(!pn_eq(_l1353, _r1353)); })) : _a1351; }); pn_truthy(_a1350) ? (({ PVal _l1354 = pv_lt; PVal _r1354 = pn_str("float"); pn_bool(!pn_eq(_l1354, _r1354)); })) : _a1350; }))) {
        (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1355 = ({ PVal _l1356 = ({ PVal _l1357 = pn_str("operator '"); PVal _r1357 = pv_op; pn_add(_l1357, _r1357); }); PVal _r1356 = pn_str("' requires numeric left operand, got "); pn_add(_l1356, _r1356); }); PVal _r1355 = pv_lt; pn_add(_l1355, _r1355); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("use int or float")));
      }
      if (pn_truthy(({ PVal _a1358 = ({ PVal _a1359 = ({ PVal _l1360 = pv_rt; PVal _r1360 = pn_str("any"); pn_bool(!pn_eq(_l1360, _r1360)); }); pn_truthy(_a1359) ? (({ PVal _l1361 = pv_rt; PVal _r1361 = pn_str("int"); pn_bool(!pn_eq(_l1361, _r1361)); })) : _a1359; }); pn_truthy(_a1358) ? (({ PVal _l1362 = pv_rt; PVal _r1362 = pn_str("float"); pn_bool(!pn_eq(_l1362, _r1362)); })) : _a1358; }))) {
        (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1363 = ({ PVal _l1364 = ({ PVal _l1365 = pn_str("operator '"); PVal _r1365 = pv_op; pn_add(_l1365, _r1365); }); PVal _r1364 = pn_str("' requires numeric right operand, got "); pn_add(_l1364, _r1364); }); PVal _r1363 = pv_rt; pn_add(_l1363, _r1363); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("use int or float")));
      }
      if (pn_truthy(({ PVal _a1366 = ({ PVal _l1367 = pv_lt; PVal _r1367 = pn_str("int"); pn_bool(pn_eq(_l1367, _r1367)); }); pn_truthy(_a1366) ? (({ PVal _l1368 = pv_rt; PVal _r1368 = pn_str("int"); pn_bool(pn_eq(_l1368, _r1368)); })) : _a1366; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1369 = ({ PVal _o1370 = ({ PVal _l1371 = pv_lt; PVal _r1371 = pn_str("int"); pn_bool(pn_eq(_l1371, _r1371)); }); pn_truthy(_o1370) ? _o1370 : (({ PVal _l1372 = pv_lt; PVal _r1372 = pn_str("float"); pn_bool(pn_eq(_l1372, _r1372)); })); }); pn_truthy(_a1369) ? (({ PVal _o1373 = ({ PVal _l1374 = pv_rt; PVal _r1374 = pn_str("int"); pn_bool(pn_eq(_l1374, _r1374)); }); pn_truthy(_o1373) ? _o1373 : (({ PVal _l1375 = pv_rt; PVal _r1375 = pn_str("float"); pn_bool(pn_eq(_l1375, _r1375)); })); })) : _a1369; }))) {
        { PVal _rv = pn_str("float"); return _rv; }
      }
      { PVal _rv = pn_str("any"); return _rv; }
    }
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1376 = pv_k; PVal _r1376 = pn_str("Call"); pn_bool(pn_eq(_l1376, _r1376)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_arg_types = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1377 = pv_i; PVal _r1377 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l1377, _r1377) < 0); }))) {
      (void)(pn_list_push(pv_arg_types, pf_m6_check_expr(pv_c, pn_get(pn_get(pv_e, pn_str("args")), pv_i))));
      pv_i = ({ PVal _l1378 = pv_i; PVal _r1378 = pn_int(1LL); pn_add(_l1378, _r1378); });
    }
    if (pn_truthy(({ PVal _l1379 = pn_get(pv_callee, pn_str("k")); PVal _r1379 = pn_str("Ident"); pn_bool(pn_eq(_l1379, _r1379)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("funcs")), pv_name))) {
        PVal pv_sig = pn_get(pn_get(pv_c, pn_str("funcs")), pv_name);
        PVal pv_expected_n = pn_len(pn_get(pv_sig, pn_str("params")));
        if (pn_truthy(({ PVal _l1380 = pn_len(pv_arg_types); PVal _r1380 = pv_expected_n; pn_bool(!pn_eq(_l1380, _r1380)); }))) {
          (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E305"), ({ PVal _l1381 = ({ PVal _l1382 = ({ PVal _l1383 = ({ PVal _l1384 = ({ PVal _l1385 = pn_str("function '"); PVal _r1385 = pv_name; pn_add(_l1385, _r1385); }); PVal _r1384 = pn_str("' expects "); pn_add(_l1384, _r1384); }); PVal _r1383 = pn_to_str(pv_expected_n); pn_add(_l1383, _r1383); }); PVal _r1382 = pn_str(" argument(s), got "); pn_add(_l1382, _r1382); }); PVal _r1381 = pn_to_str(pn_len(pv_arg_types)); pn_add(_l1381, _r1381); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), ({ PVal _l1386 = ({ PVal _l1387 = pn_str("pass exactly "); PVal _r1387 = pn_to_str(pv_expected_n); pn_add(_l1387, _r1387); }); PVal _r1386 = pn_str(" argument(s)"); pn_add(_l1386, _r1386); })));
        } else {
          PVal pv_j = pn_int(0LL);
          while (pn_truthy(({ PVal _l1388 = pv_j; PVal _r1388 = pv_expected_n; pn_bool(pn_cmp(_l1388, _r1388) < 0); }))) {
            if (pn_truthy(pn_bool(!pn_truthy(pf_m6_types_compatible(pn_get(pn_get(pv_sig, pn_str("params")), pv_j), pn_get(pv_arg_types, pv_j)))))) {
              (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E306"), ({ PVal _l1389 = ({ PVal _l1390 = ({ PVal _l1391 = ({ PVal _l1392 = ({ PVal _l1393 = ({ PVal _l1394 = ({ PVal _l1395 = pn_str("argument "); PVal _r1395 = pn_to_str(({ PVal _l1396 = pv_j; PVal _r1396 = pn_int(1LL); pn_add(_l1396, _r1396); })); pn_add(_l1395, _r1395); }); PVal _r1394 = pn_str(" of '"); pn_add(_l1394, _r1394); }); PVal _r1393 = pv_name; pn_add(_l1393, _r1393); }); PVal _r1392 = pn_str("': expected "); pn_add(_l1392, _r1392); }); PVal _r1391 = pn_get(pn_get(pv_sig, pn_str("params")), pv_j); pn_add(_l1391, _r1391); }); PVal _r1390 = pn_str(", got "); pn_add(_l1390, _r1390); }); PVal _r1389 = pn_get(pv_arg_types, pv_j); pn_add(_l1389, _r1389); }), pn_get(pn_get(pn_get(pv_e, pn_str("args")), pv_j), pn_str("line")), pn_get(pn_get(pn_get(pv_e, pn_str("args")), pv_j), pn_str("col")), ({ PVal _l1397 = pn_str("pass a value of type "); PVal _r1397 = pn_get(pn_get(pv_sig, pn_str("params")), pv_j); pn_add(_l1397, _r1397); })));
            }
            pv_j = ({ PVal _l1398 = pv_j; PVal _r1398 = pn_int(1LL); pn_add(_l1398, _r1398); });
          }
        }
        { PVal _rv = pn_get(pv_sig, pn_str("ret")); return _rv; }
      }
      if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("builtins")), pv_name))) {
        PVal pv_b = pn_get(pn_get(pv_c, pn_str("builtins")), pv_name);
        if (pn_truthy(({ PVal _o1399 = ({ PVal _l1400 = pn_len(pv_arg_types); PVal _r1400 = pn_get(pv_b, pn_str("min")); pn_bool(pn_cmp(_l1400, _r1400) < 0); }); pn_truthy(_o1399) ? _o1399 : (({ PVal _l1401 = pn_len(pv_arg_types); PVal _r1401 = pn_get(pv_b, pn_str("max")); pn_bool(pn_cmp(_l1401, _r1401) > 0); })); }))) {
          (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E305"), ({ PVal _l1402 = ({ PVal _l1403 = ({ PVal _l1404 = ({ PVal _l1405 = ({ PVal _l1406 = ({ PVal _l1407 = ({ PVal _l1408 = pn_str("builtin '"); PVal _r1408 = pv_name; pn_add(_l1408, _r1408); }); PVal _r1407 = pn_str("' expects "); pn_add(_l1407, _r1407); }); PVal _r1406 = pn_to_str(pn_get(pv_b, pn_str("min"))); pn_add(_l1406, _r1406); }); PVal _r1405 = pn_str(".."); pn_add(_l1405, _r1405); }); PVal _r1404 = pn_to_str(pn_get(pv_b, pn_str("max"))); pn_add(_l1404, _r1404); }); PVal _r1403 = pn_str(" arg(s), got "); pn_add(_l1403, _r1403); }); PVal _r1402 = pn_to_str(pn_len(pv_arg_types)); pn_add(_l1402, _r1402); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("fix argument count")));
        }
        { PVal _rv = pn_get(pv_b, pn_str("ret")); return _rv; }
      }
      PVal pv_info = pf_m6_lookup_var(pv_c, pv_name);
      if (pn_truthy(({ PVal _l1409 = pv_info; PVal _r1409 = pn_null(); pn_bool(!pn_eq(_l1409, _r1409)); }))) {
        pn_set(pv_info, pn_str("used"), pn_bool(1));
        if (pn_truthy(({ PVal _a1410 = ({ PVal _l1411 = pn_get(pv_info, pn_str("ty")); PVal _r1411 = pn_str("any"); pn_bool(!pn_eq(_l1411, _r1411)); }); pn_truthy(_a1410) ? (({ PVal _l1412 = pn_get(pv_info, pn_str("ty")); PVal _r1412 = pn_str("fn"); pn_bool(!pn_eq(_l1412, _r1412)); })) : _a1410; }))) {
          (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E311"), ({ PVal _l1413 = ({ PVal _l1414 = ({ PVal _l1415 = ({ PVal _l1416 = pn_str("'"); PVal _r1416 = pv_name; pn_add(_l1416, _r1416); }); PVal _r1415 = pn_str("' of type "); pn_add(_l1415, _r1415); }); PVal _r1414 = pn_get(pv_info, pn_str("ty")); pn_add(_l1414, _r1414); }); PVal _r1413 = pn_str(" is not callable"); pn_add(_l1413, _r1413); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("only functions can be called with '(...)'")));
        }
        { PVal _rv = pn_str("any"); return _rv; }
      }
      PVal pv_hint = pf_m1_suggest_identifier(pv_name, pf_m6_collect_names(pv_c));
      PVal pv_hmsg = ({ PVal _l1417 = ({ PVal _l1418 = pn_str("define 'fn "); PVal _r1418 = pv_name; pn_add(_l1418, _r1418); }); PVal _r1417 = pn_str("(...) { ... }' before calling it"); pn_add(_l1417, _r1417); });
      if (pn_truthy(({ PVal _l1419 = pv_hint; PVal _r1419 = pn_str(""); pn_bool(!pn_eq(_l1419, _r1419)); }))) {
        pv_hmsg = ({ PVal _l1420 = ({ PVal _l1421 = pn_str("did you mean '"); PVal _r1421 = pv_hint; pn_add(_l1421, _r1421); }); PVal _r1420 = pn_str("'?"); pn_add(_l1420, _r1420); });
      }
      (void)(pf_m1_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E301"), ({ PVal _l1422 = ({ PVal _l1423 = pn_str("undefined function '"); PVal _r1423 = pv_name; pn_add(_l1423, _r1423); }); PVal _r1422 = pn_str("'"); pn_add(_l1422, _r1422); }), pn_get(pv_callee, pn_str("line")), pn_get(pv_callee, pn_str("col")), pv_hmsg));
      { PVal _rv = pn_str("any"); return _rv; }
    }
    (void)(pf_m6_check_expr(pv_c, pv_callee));
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1424 = pv_k; PVal _r1424 = pn_str("Index"); pn_bool(pn_eq(_l1424, _r1424)); }))) {
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("obj"))));
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("idx"))));
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1425 = pv_k; PVal _r1425 = pn_str("Slice"); pn_bool(pn_eq(_l1425, _r1425)); }))) {
    PVal pv_ot = pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("obj")));
    if (pn_truthy(({ PVal _l1426 = pn_get(pv_e, pn_str("start")); PVal _r1426 = pn_null(); pn_bool(!pn_eq(_l1426, _r1426)); }))) {
      (void)(pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("start"))));
    }
    if (pn_truthy(({ PVal _l1427 = pn_get(pv_e, pn_str("end")); PVal _r1427 = pn_null(); pn_bool(!pn_eq(_l1427, _r1427)); }))) {
      (void)(pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("end"))));
    }
    if (pn_truthy(({ PVal _l1428 = pv_ot; PVal _r1428 = pn_str("string"); pn_bool(pn_eq(_l1428, _r1428)); }))) {
      { PVal _rv = pn_str("string"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1429 = pv_ot; PVal _r1429 = pn_str("array"); pn_bool(pn_eq(_l1429, _r1429)); }))) {
      { PVal _rv = pn_str("array"); return _rv; }
    }
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1430 = pv_k; PVal _r1430 = pn_str("Method"); pn_bool(pn_eq(_l1430, _r1430)); }))) {
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("obj"))));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1431 = pv_i; PVal _r1431 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l1431, _r1431) < 0); }))) {
      (void)(pf_m6_check_expr(pv_c, pn_get(pn_get(pv_e, pn_str("args")), pv_i)));
      pv_i = ({ PVal _l1432 = pv_i; PVal _r1432 = pn_int(1LL); pn_add(_l1432, _r1432); });
    }
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1433 = pv_k; PVal _r1433 = pn_str("Field"); pn_bool(pn_eq(_l1433, _r1433)); }))) {
    (void)(pf_m6_check_expr(pv_c, pn_get(pv_e, pn_str("obj"))));
    { PVal _rv = pn_str("any"); return _rv; }
  }
  { PVal _rv = pn_str("any"); return _rv; }
  return pn_null();
}

static PVal pf_m7_c_escape(PVal pv_text) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1434 = pv_i; PVal _r1434 = pn_len(pv_text); pn_bool(pn_cmp(_l1434, _r1434) < 0); }))) {
    PVal pv_ch = pn_get(pv_text, pv_i);
    if (pn_truthy(({ PVal _l1435 = pv_ch; PVal _r1435 = pn_str("\\"); pn_bool(pn_eq(_l1435, _r1435)); }))) {
      pv_out = ({ PVal _l1436 = pv_out; PVal _r1436 = pn_str("\\\\"); pn_add(_l1436, _r1436); });
    } else {
      if (pn_truthy(({ PVal _l1437 = pv_ch; PVal _r1437 = pn_str("\""); pn_bool(pn_eq(_l1437, _r1437)); }))) {
        pv_out = ({ PVal _l1438 = pv_out; PVal _r1438 = pn_str("\\\""); pn_add(_l1438, _r1438); });
      } else {
        if (pn_truthy(({ PVal _l1439 = pv_ch; PVal _r1439 = pn_str("\n"); pn_bool(pn_eq(_l1439, _r1439)); }))) {
          pv_out = ({ PVal _l1440 = pv_out; PVal _r1440 = pn_str("\\n"); pn_add(_l1440, _r1440); });
        } else {
          if (pn_truthy(({ PVal _l1441 = pv_ch; PVal _r1441 = pn_str("\r"); pn_bool(pn_eq(_l1441, _r1441)); }))) {
            pv_out = ({ PVal _l1442 = pv_out; PVal _r1442 = pn_str("\\r"); pn_add(_l1442, _r1442); });
          } else {
            if (pn_truthy(({ PVal _l1443 = pv_ch; PVal _r1443 = pn_str("\t"); pn_bool(pn_eq(_l1443, _r1443)); }))) {
              pv_out = ({ PVal _l1444 = pv_out; PVal _r1444 = pn_str("\\t"); pn_add(_l1444, _r1444); });
            } else {
              pv_out = ({ PVal _l1445 = pv_out; PVal _r1445 = pv_ch; pn_add(_l1445, _r1445); });
            }
          }
        }
      }
    }
    pv_i = ({ PVal _l1446 = pv_i; PVal _r1446 = pn_int(1LL); pn_add(_l1446, _r1446); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_m7_c_type(PVal pv_ty) {
  if (pn_truthy(({ PVal _l1447 = pv_ty; PVal _r1447 = pn_str("int"); pn_bool(pn_eq(_l1447, _r1447)); }))) {
    { PVal _rv = pn_str("long long"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1448 = pv_ty; PVal _r1448 = pn_str("float"); pn_bool(pn_eq(_l1448, _r1448)); }))) {
    { PVal _rv = pn_str("double"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1449 = pv_ty; PVal _r1449 = pn_str("bool"); pn_bool(pn_eq(_l1449, _r1449)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1450 = pv_ty; PVal _r1450 = pn_str("string"); pn_bool(pn_eq(_l1450, _r1450)); }))) {
    { PVal _rv = pn_str("const char*"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1451 = pv_ty; PVal _r1451 = pn_str("array"); pn_bool(pn_eq(_l1451, _r1451)); }))) {
    { PVal _rv = pn_str("PanoArr"); return _rv; }
  }
  { PVal _rv = pn_str("long long"); return _rv; }
  return pn_null();
}

static PVal pf_m7_infer_type(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1452 = pv_k; PVal _r1452 = pn_str("Int"); pn_bool(pn_eq(_l1452, _r1452)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1453 = pv_k; PVal _r1453 = pn_str("Float"); pn_bool(pn_eq(_l1453, _r1453)); }))) {
    { PVal _rv = pn_str("float"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1454 = pv_k; PVal _r1454 = pn_str("Bool"); pn_bool(pn_eq(_l1454, _r1454)); }))) {
    { PVal _rv = pn_str("bool"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1455 = pv_k; PVal _r1455 = pn_str("Str"); pn_bool(pn_eq(_l1455, _r1455)); }))) {
    { PVal _rv = pn_str("string"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1456 = pv_k; PVal _r1456 = pn_str("Array"); pn_bool(pn_eq(_l1456, _r1456)); }))) {
    { PVal _rv = pn_str("array"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1457 = pv_k; PVal _r1457 = pn_str("Ident"); pn_bool(pn_eq(_l1457, _r1457)); }))) {
    if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("vars")), pn_get(pv_e, pn_str("name"))))) {
      { PVal _rv = pn_get(pn_get(pv_state, pn_str("vars")), pn_get(pv_e, pn_str("name"))); return _rv; }
    }
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1458 = pv_k; PVal _r1458 = pn_str("Un"); pn_bool(pn_eq(_l1458, _r1458)); }))) {
    if (pn_truthy(({ PVal _l1459 = pn_get(pv_e, pn_str("op")); PVal _r1459 = pn_str("not"); pn_bool(pn_eq(_l1459, _r1459)); }))) {
      { PVal _rv = pn_str("bool"); return _rv; }
    }
    { PVal _rv = pf_m7_infer_type(pv_state, pn_get(pv_e, pn_str("e"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l1460 = pv_k; PVal _r1460 = pn_str("Bin"); pn_bool(pn_eq(_l1460, _r1460)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _o1461 = ({ PVal _o1462 = ({ PVal _o1463 = ({ PVal _o1464 = ({ PVal _o1465 = ({ PVal _o1466 = ({ PVal _o1467 = ({ PVal _l1468 = pv_op; PVal _r1468 = pn_str("=="); pn_bool(pn_eq(_l1468, _r1468)); }); pn_truthy(_o1467) ? _o1467 : (({ PVal _l1469 = pv_op; PVal _r1469 = pn_str("!="); pn_bool(pn_eq(_l1469, _r1469)); })); }); pn_truthy(_o1466) ? _o1466 : (({ PVal _l1470 = pv_op; PVal _r1470 = pn_str("<"); pn_bool(pn_eq(_l1470, _r1470)); })); }); pn_truthy(_o1465) ? _o1465 : (({ PVal _l1471 = pv_op; PVal _r1471 = pn_str("<="); pn_bool(pn_eq(_l1471, _r1471)); })); }); pn_truthy(_o1464) ? _o1464 : (({ PVal _l1472 = pv_op; PVal _r1472 = pn_str(">"); pn_bool(pn_eq(_l1472, _r1472)); })); }); pn_truthy(_o1463) ? _o1463 : (({ PVal _l1473 = pv_op; PVal _r1473 = pn_str(">="); pn_bool(pn_eq(_l1473, _r1473)); })); }); pn_truthy(_o1462) ? _o1462 : (({ PVal _l1474 = pv_op; PVal _r1474 = pn_str("and"); pn_bool(pn_eq(_l1474, _r1474)); })); }); pn_truthy(_o1461) ? _o1461 : (({ PVal _l1475 = pv_op; PVal _r1475 = pn_str("or"); pn_bool(pn_eq(_l1475, _r1475)); })); }))) {
      { PVal _rv = pn_str("bool"); return _rv; }
    }
    PVal pv_lt = pf_m7_infer_type(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rt = pf_m7_infer_type(pv_state, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _a1476 = ({ PVal _l1477 = pv_op; PVal _r1477 = pn_str("+"); pn_bool(pn_eq(_l1477, _r1477)); }); pn_truthy(_a1476) ? (({ PVal _o1478 = ({ PVal _l1479 = pv_lt; PVal _r1479 = pn_str("string"); pn_bool(pn_eq(_l1479, _r1479)); }); pn_truthy(_o1478) ? _o1478 : (({ PVal _l1480 = pv_rt; PVal _r1480 = pn_str("string"); pn_bool(pn_eq(_l1480, _r1480)); })); })) : _a1476; }))) {
      { PVal _rv = pn_str("string"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1481 = ({ PVal _l1482 = pv_lt; PVal _r1482 = pn_str("float"); pn_bool(pn_eq(_l1482, _r1482)); }); pn_truthy(_o1481) ? _o1481 : (({ PVal _l1483 = pv_rt; PVal _r1483 = pn_str("float"); pn_bool(pn_eq(_l1483, _r1483)); })); }))) {
      { PVal _rv = pn_str("float"); return _rv; }
    }
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _a1484 = ({ PVal _l1485 = pv_k; PVal _r1485 = pn_str("Call"); pn_bool(pn_eq(_l1485, _r1485)); }); pn_truthy(_a1484) ? (({ PVal _l1486 = pn_get(pn_get(pv_e, pn_str("callee")), pn_str("k")); PVal _r1486 = pn_str("Ident"); pn_bool(pn_eq(_l1486, _r1486)); })) : _a1484; }))) {
    PVal pv_name = pn_get(pn_get(pv_e, pn_str("callee")), pn_str("name"));
    if (pn_truthy(({ PVal _o1487 = ({ PVal _l1488 = pv_name; PVal _r1488 = pn_str("len"); pn_bool(pn_eq(_l1488, _r1488)); }); pn_truthy(_o1487) ? _o1487 : (({ PVal _l1489 = pv_name; PVal _r1489 = pn_str("int"); pn_bool(pn_eq(_l1489, _r1489)); })); }))) {
      { PVal _rv = pn_str("int"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1490 = pv_name; PVal _r1490 = pn_str("float"); pn_bool(pn_eq(_l1490, _r1490)); }))) {
      { PVal _rv = pn_str("float"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1491 = pv_name; PVal _r1491 = pn_str("str"); pn_bool(pn_eq(_l1491, _r1491)); }))) {
      { PVal _rv = pn_str("string"); return _rv; }
    }
    if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("fn_rets")), pv_name))) {
      { PVal _rv = pn_get(pn_get(pv_state, pn_str("fn_rets")), pv_name); return _rv; }
    }
  }
  if (pn_truthy(({ PVal _l1492 = pv_k; PVal _r1492 = pn_str("Index"); pn_bool(pn_eq(_l1492, _r1492)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  { PVal _rv = pn_str("int"); return _rv; }
  return pn_null();
}

static PVal pf_m7_emit_print(PVal pv_state, PVal pv_args) {
  if (pn_truthy(({ PVal _l1493 = pn_len(pv_args); PVal _r1493 = pn_int(0LL); pn_bool(pn_eq(_l1493, _r1493)); }))) {
    pn_set(pv_state, pn_str("need_puts"), pn_bool(1));
    { PVal _rv = pn_str("puts(\"\")"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1494 = pn_len(pv_args); PVal _r1494 = pn_int(1LL); pn_bool(pn_eq(_l1494, _r1494)); }))) {
    PVal pv_a = pn_get(pv_args, pn_int(0LL));
    PVal pv_ty = pf_m7_infer_type(pv_state, pv_a);
    PVal pv_code = pf_m7_emit_expr(pv_state, pv_a);
    if (pn_truthy(({ PVal _l1495 = pv_ty; PVal _r1495 = pn_str("string"); pn_bool(pn_eq(_l1495, _r1495)); }))) {
      pn_set(pv_state, pn_str("need_puts"), pn_bool(1));
      { PVal _rv = ({ PVal _l1496 = ({ PVal _l1497 = pn_str("puts("); PVal _r1497 = pv_code; pn_add(_l1497, _r1497); }); PVal _r1496 = pn_str(")"); pn_add(_l1496, _r1496); }); return _rv; }
    }
    pn_set(pv_state, pn_str("need_printf"), pn_bool(1));
    if (pn_truthy(({ PVal _l1498 = pv_ty; PVal _r1498 = pn_str("float"); pn_bool(pn_eq(_l1498, _r1498)); }))) {
      { PVal _rv = ({ PVal _l1499 = ({ PVal _l1500 = pn_str("printf(\"%g\\n\", (double)("); PVal _r1500 = pv_code; pn_add(_l1500, _r1500); }); PVal _r1499 = pn_str("))"); pn_add(_l1499, _r1499); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l1501 = pv_ty; PVal _r1501 = pn_str("bool"); pn_bool(pn_eq(_l1501, _r1501)); }))) {
      { PVal _rv = ({ PVal _l1502 = ({ PVal _l1503 = pn_str("puts(("); PVal _r1503 = pv_code; pn_add(_l1503, _r1503); }); PVal _r1502 = pn_str(") ? \"true\" : \"false\")"); pn_add(_l1502, _r1502); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l1504 = ({ PVal _l1505 = pn_str("printf(\"%lld\\n\", (long long)("); PVal _r1505 = pv_code; pn_add(_l1505, _r1505); }); PVal _r1504 = pn_str("))"); pn_add(_l1504, _r1504); }); return _rv; }
  }
  pn_set(pv_state, pn_str("need_printf"), pn_bool(1));
  PVal pv_fmt = pn_str("");
  PVal pv_vals = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1506 = pv_i; PVal _r1506 = pn_len(pv_args); pn_bool(pn_cmp(_l1506, _r1506) < 0); }))) {
    if (pn_truthy(({ PVal _l1507 = pv_i; PVal _r1507 = pn_int(0LL); pn_bool(pn_cmp(_l1507, _r1507) > 0); }))) {
      pv_fmt = ({ PVal _l1508 = pv_fmt; PVal _r1508 = pn_str(" "); pn_add(_l1508, _r1508); });
    }
    PVal pv_a = pn_get(pv_args, pv_i);
    PVal pv_ty = pf_m7_infer_type(pv_state, pv_a);
    PVal pv_code = pf_m7_emit_expr(pv_state, pv_a);
    if (pn_truthy(({ PVal _l1509 = pv_ty; PVal _r1509 = pn_str("string"); pn_bool(pn_eq(_l1509, _r1509)); }))) {
      pv_fmt = ({ PVal _l1510 = pv_fmt; PVal _r1510 = pn_str("%s"); pn_add(_l1510, _r1510); });
      (void)(pn_list_push(pv_vals, pv_code));
    } else {
      if (pn_truthy(({ PVal _l1511 = pv_ty; PVal _r1511 = pn_str("float"); pn_bool(pn_eq(_l1511, _r1511)); }))) {
        pv_fmt = ({ PVal _l1512 = pv_fmt; PVal _r1512 = pn_str("%g"); pn_add(_l1512, _r1512); });
        (void)(pn_list_push(pv_vals, ({ PVal _l1513 = ({ PVal _l1514 = pn_str("(double)("); PVal _r1514 = pv_code; pn_add(_l1514, _r1514); }); PVal _r1513 = pn_str(")"); pn_add(_l1513, _r1513); })));
      } else {
        if (pn_truthy(({ PVal _l1515 = pv_ty; PVal _r1515 = pn_str("bool"); pn_bool(pn_eq(_l1515, _r1515)); }))) {
          pv_fmt = ({ PVal _l1516 = pv_fmt; PVal _r1516 = pn_str("%s"); pn_add(_l1516, _r1516); });
          (void)(pn_list_push(pv_vals, ({ PVal _l1517 = ({ PVal _l1518 = pn_str("("); PVal _r1518 = pv_code; pn_add(_l1518, _r1518); }); PVal _r1517 = pn_str(") ? \"true\" : \"false\""); pn_add(_l1517, _r1517); })));
        } else {
          pv_fmt = ({ PVal _l1519 = pv_fmt; PVal _r1519 = pn_str("%lld"); pn_add(_l1519, _r1519); });
          (void)(pn_list_push(pv_vals, ({ PVal _l1520 = ({ PVal _l1521 = pn_str("(long long)("); PVal _r1521 = pv_code; pn_add(_l1521, _r1521); }); PVal _r1520 = pn_str(")"); pn_add(_l1520, _r1520); })));
        }
      }
    }
    pv_i = ({ PVal _l1522 = pv_i; PVal _r1522 = pn_int(1LL); pn_add(_l1522, _r1522); });
  }
  { PVal _rv = ({ PVal _l1523 = ({ PVal _l1524 = ({ PVal _l1525 = ({ PVal _l1526 = pn_str("printf(\""); PVal _r1526 = pv_fmt; pn_add(_l1526, _r1526); }); PVal _r1525 = pn_str("\\n\", "); pn_add(_l1525, _r1525); }); PVal _r1524 = pn_join(pv_vals, pn_str(", ")); pn_add(_l1524, _r1524); }); PVal _r1523 = pn_str(")"); pn_add(_l1523, _r1523); }); return _rv; }
  return pn_null();
}

static PVal pf_m7_emit_expr(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1527 = pv_k; PVal _r1527 = pn_str("Int"); pn_bool(pn_eq(_l1527, _r1527)); }))) {
    { PVal _rv = ({ PVal _l1528 = pn_to_str(pn_get(pv_e, pn_str("v"))); PVal _r1528 = pn_str("LL"); pn_add(_l1528, _r1528); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1529 = pv_k; PVal _r1529 = pn_str("Float"); pn_bool(pn_eq(_l1529, _r1529)); }))) {
    PVal pv_fs = pn_to_str(pn_get(pv_e, pn_str("v")));
    if (pn_truthy(({ PVal _a1530 = ({ PVal _a1531 = ({ PVal _l1532 = pn_index_of(pv_fs, pn_str(".")); PVal _r1532 = pn_int(0LL); pn_bool(pn_cmp(_l1532, _r1532) < 0); }); pn_truthy(_a1531) ? (({ PVal _l1533 = pn_index_of(pv_fs, pn_str("e")); PVal _r1533 = pn_int(0LL); pn_bool(pn_cmp(_l1533, _r1533) < 0); })) : _a1531; }); pn_truthy(_a1530) ? (({ PVal _l1534 = pn_index_of(pv_fs, pn_str("E")); PVal _r1534 = pn_int(0LL); pn_bool(pn_cmp(_l1534, _r1534) < 0); })) : _a1530; }))) {
      pv_fs = ({ PVal _l1535 = pv_fs; PVal _r1535 = pn_str(".0"); pn_add(_l1535, _r1535); });
    }
    { PVal _rv = pv_fs; return _rv; }
  }
  if (pn_truthy(({ PVal _l1536 = pv_k; PVal _r1536 = pn_str("Bool"); pn_bool(pn_eq(_l1536, _r1536)); }))) {
    if (pn_truthy(pn_get(pv_e, pn_str("v")))) {
      { PVal _rv = pn_str("1"); return _rv; }
    }
    { PVal _rv = pn_str("0"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1537 = pv_k; PVal _r1537 = pn_str("Null"); pn_bool(pn_eq(_l1537, _r1537)); }))) {
    { PVal _rv = pn_str("0LL"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1538 = pv_k; PVal _r1538 = pn_str("Str"); pn_bool(pn_eq(_l1538, _r1538)); }))) {
    { PVal _rv = ({ PVal _l1539 = ({ PVal _l1540 = pn_str("\""); PVal _r1540 = pf_m7_c_escape(pn_get(pv_e, pn_str("v"))); pn_add(_l1540, _r1540); }); PVal _r1539 = pn_str("\""); pn_add(_l1539, _r1539); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1541 = pv_k; PVal _r1541 = pn_str("Ident"); pn_bool(pn_eq(_l1541, _r1541)); }))) {
    { PVal _rv = pn_get(pv_e, pn_str("name")); return _rv; }
  }
  if (pn_truthy(({ PVal _l1542 = pv_k; PVal _r1542 = pn_str("Array"); pn_bool(pn_eq(_l1542, _r1542)); }))) {
    pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
    PVal pv_items = pn_get(pv_e, pn_str("items"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1543 = pv_i; PVal _r1543 = pn_len(pv_items); pn_bool(pn_cmp(_l1543, _r1543) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_m7_emit_expr(pv_state, pn_get(pv_items, pv_i))));
      pv_i = ({ PVal _l1544 = pv_i; PVal _r1544 = pn_int(1LL); pn_add(_l1544, _r1544); });
    }
    if (pn_truthy(({ PVal _l1545 = pn_len(pv_parts); PVal _r1545 = pn_int(0LL); pn_bool(pn_eq(_l1545, _r1545)); }))) {
      { PVal _rv = pn_str("pano_arr_new(0)"); return _rv; }
    }
    { PVal _rv = ({ PVal _l1546 = ({ PVal _l1547 = ({ PVal _l1548 = ({ PVal _l1549 = pn_str("pano_arr_of("); PVal _r1549 = pn_to_str(pn_len(pv_parts)); pn_add(_l1549, _r1549); }); PVal _r1548 = pn_str(", (long long[]){"); pn_add(_l1548, _r1548); }); PVal _r1547 = pn_join(pv_parts, pn_str(", ")); pn_add(_l1547, _r1547); }); PVal _r1546 = pn_str("})"); pn_add(_l1546, _r1546); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1550 = pv_k; PVal _r1550 = pn_str("Index"); pn_bool(pn_eq(_l1550, _r1550)); }))) {
    pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
    { PVal _rv = ({ PVal _l1551 = ({ PVal _l1552 = ({ PVal _l1553 = ({ PVal _l1554 = pn_str("("); PVal _r1554 = pf_m7_emit_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l1554, _r1554); }); PVal _r1553 = pn_str(".data["); pn_add(_l1553, _r1553); }); PVal _r1552 = pf_m7_emit_expr(pv_state, pn_get(pv_e, pn_str("idx"))); pn_add(_l1552, _r1552); }); PVal _r1551 = pn_str("])"); pn_add(_l1551, _r1551); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1555 = pv_k; PVal _r1555 = pn_str("Un"); pn_bool(pn_eq(_l1555, _r1555)); }))) {
    if (pn_truthy(({ PVal _l1556 = pn_get(pv_e, pn_str("op")); PVal _r1556 = pn_str("not"); pn_bool(pn_eq(_l1556, _r1556)); }))) {
      { PVal _rv = ({ PVal _l1557 = ({ PVal _l1558 = pn_str("(!"); PVal _r1558 = pf_m7_emit_expr(pv_state, pn_get(pv_e, pn_str("e"))); pn_add(_l1558, _r1558); }); PVal _r1557 = pn_str(")"); pn_add(_l1557, _r1557); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l1559 = ({ PVal _l1560 = pn_str("(-"); PVal _r1560 = pf_m7_emit_expr(pv_state, pn_get(pv_e, pn_str("e"))); pn_add(_l1560, _r1560); }); PVal _r1559 = pn_str(")"); pn_add(_l1559, _r1559); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1561 = pv_k; PVal _r1561 = pn_str("Bin"); pn_bool(pn_eq(_l1561, _r1561)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    PVal pv_lt = pf_m7_infer_type(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rt = pf_m7_infer_type(pv_state, pn_get(pv_e, pn_str("r")));
    PVal pv_lc = pf_m7_emit_expr(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rc = pf_m7_emit_expr(pv_state, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _a1562 = ({ PVal _l1563 = pv_lt; PVal _r1563 = pn_str("string"); pn_bool(pn_eq(_l1563, _r1563)); }); pn_truthy(_a1562) ? (({ PVal _l1564 = pv_rt; PVal _r1564 = pn_str("string"); pn_bool(pn_eq(_l1564, _r1564)); })) : _a1562; }))) {
      if (pn_truthy(({ PVal _l1565 = pv_op; PVal _r1565 = pn_str("+"); pn_bool(pn_eq(_l1565, _r1565)); }))) {
        pn_set(pv_state, pn_str("need_strcat"), pn_bool(1));
        { PVal _rv = ({ PVal _l1566 = ({ PVal _l1567 = ({ PVal _l1568 = ({ PVal _l1569 = pn_str("pano_str_cat("); PVal _r1569 = pv_lc; pn_add(_l1569, _r1569); }); PVal _r1568 = pn_str(", "); pn_add(_l1568, _r1568); }); PVal _r1567 = pv_rc; pn_add(_l1567, _r1567); }); PVal _r1566 = pn_str(")"); pn_add(_l1566, _r1566); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1570 = pv_op; PVal _r1570 = pn_str("=="); pn_bool(pn_eq(_l1570, _r1570)); }))) {
        pn_set(pv_state, pn_str("need_strcmp"), pn_bool(1));
        { PVal _rv = ({ PVal _l1571 = ({ PVal _l1572 = ({ PVal _l1573 = ({ PVal _l1574 = pn_str("(strcmp("); PVal _r1574 = pv_lc; pn_add(_l1574, _r1574); }); PVal _r1573 = pn_str(", "); pn_add(_l1573, _r1573); }); PVal _r1572 = pv_rc; pn_add(_l1572, _r1572); }); PVal _r1571 = pn_str(") == 0)"); pn_add(_l1571, _r1571); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1575 = pv_op; PVal _r1575 = pn_str("!="); pn_bool(pn_eq(_l1575, _r1575)); }))) {
        pn_set(pv_state, pn_str("need_strcmp"), pn_bool(1));
        { PVal _rv = ({ PVal _l1576 = ({ PVal _l1577 = ({ PVal _l1578 = ({ PVal _l1579 = pn_str("(strcmp("); PVal _r1579 = pv_lc; pn_add(_l1579, _r1579); }); PVal _r1578 = pn_str(", "); pn_add(_l1578, _r1578); }); PVal _r1577 = pv_rc; pn_add(_l1577, _r1577); }); PVal _r1576 = pn_str(") != 0)"); pn_add(_l1576, _r1576); }); return _rv; }
      }
    }
    if (pn_truthy(({ PVal _a1580 = ({ PVal _a1581 = ({ PVal _o1582 = ({ PVal _l1583 = pv_op; PVal _r1583 = pn_str("/"); pn_bool(pn_eq(_l1583, _r1583)); }); pn_truthy(_o1582) ? _o1582 : (({ PVal _l1584 = pv_op; PVal _r1584 = pn_str("div"); pn_bool(pn_eq(_l1584, _r1584)); })); }); pn_truthy(_a1581) ? (({ PVal _l1585 = pv_lt; PVal _r1585 = pn_str("int"); pn_bool(pn_eq(_l1585, _r1585)); })) : _a1581; }); pn_truthy(_a1580) ? (({ PVal _l1586 = pv_rt; PVal _r1586 = pn_str("int"); pn_bool(pn_eq(_l1586, _r1586)); })) : _a1580; }))) {
      pn_set(pv_state, pn_str("need_idiv"), pn_bool(1));
      pn_set(pv_state, pn_str("need_exit"), pn_bool(1));
      { PVal _rv = ({ PVal _l1587 = ({ PVal _l1588 = ({ PVal _l1589 = ({ PVal _l1590 = pn_str("pano_idiv("); PVal _r1590 = pv_lc; pn_add(_l1590, _r1590); }); PVal _r1589 = pn_str(", "); pn_add(_l1589, _r1589); }); PVal _r1588 = pv_rc; pn_add(_l1588, _r1588); }); PVal _r1587 = pn_str(")"); pn_add(_l1587, _r1587); }); return _rv; }
    }
    if (pn_truthy(({ PVal _a1591 = ({ PVal _a1592 = ({ PVal _l1593 = pv_op; PVal _r1593 = pn_str("%"); pn_bool(pn_eq(_l1593, _r1593)); }); pn_truthy(_a1592) ? (({ PVal _l1594 = pv_lt; PVal _r1594 = pn_str("int"); pn_bool(pn_eq(_l1594, _r1594)); })) : _a1592; }); pn_truthy(_a1591) ? (({ PVal _l1595 = pv_rt; PVal _r1595 = pn_str("int"); pn_bool(pn_eq(_l1595, _r1595)); })) : _a1591; }))) {
      pn_set(pv_state, pn_str("need_imod"), pn_bool(1));
      pn_set(pv_state, pn_str("need_exit"), pn_bool(1));
      { PVal _rv = ({ PVal _l1596 = ({ PVal _l1597 = ({ PVal _l1598 = ({ PVal _l1599 = pn_str("pano_imod("); PVal _r1599 = pv_lc; pn_add(_l1599, _r1599); }); PVal _r1598 = pn_str(", "); pn_add(_l1598, _r1598); }); PVal _r1597 = pv_rc; pn_add(_l1597, _r1597); }); PVal _r1596 = pn_str(")"); pn_add(_l1596, _r1596); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l1600 = pv_op; PVal _r1600 = pn_str("div"); pn_bool(pn_eq(_l1600, _r1600)); }))) {
      pv_op = pn_str("/");
    } else {
      if (pn_truthy(({ PVal _l1601 = pv_op; PVal _r1601 = pn_str("and"); pn_bool(pn_eq(_l1601, _r1601)); }))) {
        pv_op = pn_str("&&");
      } else {
        if (pn_truthy(({ PVal _l1602 = pv_op; PVal _r1602 = pn_str("or"); pn_bool(pn_eq(_l1602, _r1602)); }))) {
          pv_op = pn_str("||");
        }
      }
    }
    { PVal _rv = ({ PVal _l1603 = ({ PVal _l1604 = ({ PVal _l1605 = ({ PVal _l1606 = ({ PVal _l1607 = ({ PVal _l1608 = pn_str("("); PVal _r1608 = pv_lc; pn_add(_l1608, _r1608); }); PVal _r1607 = pn_str(" "); pn_add(_l1607, _r1607); }); PVal _r1606 = pv_op; pn_add(_l1606, _r1606); }); PVal _r1605 = pn_str(" "); pn_add(_l1605, _r1605); }); PVal _r1604 = pv_rc; pn_add(_l1604, _r1604); }); PVal _r1603 = pn_str(")"); pn_add(_l1603, _r1603); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1609 = pv_k; PVal _r1609 = pn_str("Method"); pn_bool(pn_eq(_l1609, _r1609)); }))) {
    PVal pv_obj = pf_m7_emit_expr(pv_state, pn_get(pv_e, pn_str("obj")));
    PVal pv_name = pn_get(pv_e, pn_str("name"));
    if (pn_truthy(({ PVal _l1610 = pv_name; PVal _r1610 = pn_str("push"); pn_bool(pn_eq(_l1610, _r1610)); }))) {
      pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
      { PVal _rv = ({ PVal _l1611 = ({ PVal _l1612 = ({ PVal _l1613 = ({ PVal _l1614 = pn_str("pano_arr_push(&"); PVal _r1614 = pv_obj; pn_add(_l1614, _r1614); }); PVal _r1613 = pn_str(", "); pn_add(_l1613, _r1613); }); PVal _r1612 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1612, _r1612); }); PVal _r1611 = pn_str(")"); pn_add(_l1611, _r1611); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l1615 = pv_name; PVal _r1615 = pn_str("pop"); pn_bool(pn_eq(_l1615, _r1615)); }))) {
      pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
      { PVal _rv = ({ PVal _l1616 = ({ PVal _l1617 = pn_str("pano_arr_pop(&"); PVal _r1617 = pv_obj; pn_add(_l1617, _r1617); }); PVal _r1616 = pn_str(")"); pn_add(_l1616, _r1616); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l1618 = pv_name; PVal _r1618 = pn_str("len"); pn_bool(pn_eq(_l1618, _r1618)); }))) {
      if (pn_truthy(({ PVal _l1619 = pf_m7_infer_type(pv_state, pn_get(pv_e, pn_str("obj"))); PVal _r1619 = pn_str("string"); pn_bool(pn_eq(_l1619, _r1619)); }))) {
        pn_set(pv_state, pn_str("need_strlen"), pn_bool(1));
        { PVal _rv = ({ PVal _l1620 = ({ PVal _l1621 = pn_str("((long long)strlen("); PVal _r1621 = pv_obj; pn_add(_l1621, _r1621); }); PVal _r1620 = pn_str("))"); pn_add(_l1620, _r1620); }); return _rv; }
      }
      pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
      { PVal _rv = ({ PVal _l1622 = ({ PVal _l1623 = pn_str("("); PVal _r1623 = pv_obj; pn_add(_l1623, _r1623); }); PVal _r1622 = pn_str(".len)"); pn_add(_l1622, _r1622); }); return _rv; }
    }
  }
  if (pn_truthy(({ PVal _l1624 = pv_k; PVal _r1624 = pn_str("Call"); pn_bool(pn_eq(_l1624, _r1624)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    if (pn_truthy(({ PVal _l1625 = pn_get(pv_callee, pn_str("k")); PVal _r1625 = pn_str("Ident"); pn_bool(pn_eq(_l1625, _r1625)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(({ PVal _l1626 = pv_name; PVal _r1626 = pn_str("print"); pn_bool(pn_eq(_l1626, _r1626)); }))) {
        { PVal _rv = pf_m7_emit_print(pv_state, pn_get(pv_e, pn_str("args"))); return _rv; }
      }
      if (pn_truthy(({ PVal _l1627 = pv_name; PVal _r1627 = pn_str("abs"); pn_bool(pn_eq(_l1627, _r1627)); }))) {
        PVal pv_at = pf_m7_infer_type(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)));
        if (pn_truthy(({ PVal _l1628 = pv_at; PVal _r1628 = pn_str("float"); pn_bool(pn_eq(_l1628, _r1628)); }))) {
          pn_set(pv_state, pn_str("need_math"), pn_bool(1));
          { PVal _rv = ({ PVal _l1629 = ({ PVal _l1630 = pn_str("fabs("); PVal _r1630 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1630, _r1630); }); PVal _r1629 = pn_str(")"); pn_add(_l1629, _r1629); }); return _rv; }
        }
        pn_set(pv_state, pn_str("need_llabs"), pn_bool(1));
        { PVal _rv = ({ PVal _l1631 = ({ PVal _l1632 = pn_str("llabs("); PVal _r1632 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1632, _r1632); }); PVal _r1631 = pn_str(")"); pn_add(_l1631, _r1631); }); return _rv; }
      }
      if (pn_truthy(({ PVal _o1633 = ({ PVal _o1634 = ({ PVal _o1635 = ({ PVal _o1636 = ({ PVal _o1637 = ({ PVal _o1638 = ({ PVal _o1639 = ({ PVal _o1640 = ({ PVal _l1641 = pv_name; PVal _r1641 = pn_str("sqrt"); pn_bool(pn_eq(_l1641, _r1641)); }); pn_truthy(_o1640) ? _o1640 : (({ PVal _l1642 = pv_name; PVal _r1642 = pn_str("sin"); pn_bool(pn_eq(_l1642, _r1642)); })); }); pn_truthy(_o1639) ? _o1639 : (({ PVal _l1643 = pv_name; PVal _r1643 = pn_str("cos"); pn_bool(pn_eq(_l1643, _r1643)); })); }); pn_truthy(_o1638) ? _o1638 : (({ PVal _l1644 = pv_name; PVal _r1644 = pn_str("tan"); pn_bool(pn_eq(_l1644, _r1644)); })); }); pn_truthy(_o1637) ? _o1637 : (({ PVal _l1645 = pv_name; PVal _r1645 = pn_str("asin"); pn_bool(pn_eq(_l1645, _r1645)); })); }); pn_truthy(_o1636) ? _o1636 : (({ PVal _l1646 = pv_name; PVal _r1646 = pn_str("acos"); pn_bool(pn_eq(_l1646, _r1646)); })); }); pn_truthy(_o1635) ? _o1635 : (({ PVal _l1647 = pv_name; PVal _r1647 = pn_str("atan"); pn_bool(pn_eq(_l1647, _r1647)); })); }); pn_truthy(_o1634) ? _o1634 : (({ PVal _l1648 = pv_name; PVal _r1648 = pn_str("exp"); pn_bool(pn_eq(_l1648, _r1648)); })); }); pn_truthy(_o1633) ? _o1633 : (({ PVal _l1649 = pv_name; PVal _r1649 = pn_str("log"); pn_bool(pn_eq(_l1649, _r1649)); })); }))) {
        pn_set(pv_state, pn_str("need_math"), pn_bool(1));
        { PVal _rv = ({ PVal _l1650 = ({ PVal _l1651 = ({ PVal _l1652 = pv_name; PVal _r1652 = pn_str("((double)("); pn_add(_l1652, _r1652); }); PVal _r1651 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1651, _r1651); }); PVal _r1650 = pn_str("))"); pn_add(_l1650, _r1650); }); return _rv; }
      }
      if (pn_truthy(({ PVal _o1653 = ({ PVal _o1654 = ({ PVal _l1655 = pv_name; PVal _r1655 = pn_str("floor"); pn_bool(pn_eq(_l1655, _r1655)); }); pn_truthy(_o1654) ? _o1654 : (({ PVal _l1656 = pv_name; PVal _r1656 = pn_str("ceil"); pn_bool(pn_eq(_l1656, _r1656)); })); }); pn_truthy(_o1653) ? _o1653 : (({ PVal _l1657 = pv_name; PVal _r1657 = pn_str("round"); pn_bool(pn_eq(_l1657, _r1657)); })); }))) {
        pn_set(pv_state, pn_str("need_math"), pn_bool(1));
        { PVal _rv = ({ PVal _l1658 = ({ PVal _l1659 = ({ PVal _l1660 = ({ PVal _l1661 = pn_str("((long long)"); PVal _r1661 = pv_name; pn_add(_l1661, _r1661); }); PVal _r1660 = pn_str("((double)("); pn_add(_l1660, _r1660); }); PVal _r1659 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1659, _r1659); }); PVal _r1658 = pn_str(")))"); pn_add(_l1658, _r1658); }); return _rv; }
      }
      if (pn_truthy(({ PVal _o1662 = ({ PVal _l1663 = pv_name; PVal _r1663 = pn_str("atan2"); pn_bool(pn_eq(_l1663, _r1663)); }); pn_truthy(_o1662) ? _o1662 : (({ PVal _l1664 = pv_name; PVal _r1664 = pn_str("pow"); pn_bool(pn_eq(_l1664, _r1664)); })); }))) {
        pn_set(pv_state, pn_str("need_math"), pn_bool(1));
        { PVal _rv = ({ PVal _l1665 = ({ PVal _l1666 = ({ PVal _l1667 = ({ PVal _l1668 = ({ PVal _l1669 = pv_name; PVal _r1669 = pn_str("((double)("); pn_add(_l1669, _r1669); }); PVal _r1668 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1668, _r1668); }); PVal _r1667 = pn_str("), (double)("); pn_add(_l1667, _r1667); }); PVal _r1666 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(1LL))); pn_add(_l1666, _r1666); }); PVal _r1665 = pn_str("))"); pn_add(_l1665, _r1665); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1670 = pv_name; PVal _r1670 = pn_str("len"); pn_bool(pn_eq(_l1670, _r1670)); }))) {
        PVal pv_ty = pf_m7_infer_type(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)));
        PVal pv_code = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)));
        if (pn_truthy(({ PVal _l1671 = pv_ty; PVal _r1671 = pn_str("string"); pn_bool(pn_eq(_l1671, _r1671)); }))) {
          pn_set(pv_state, pn_str("need_strlen"), pn_bool(1));
          { PVal _rv = ({ PVal _l1672 = ({ PVal _l1673 = pn_str("((long long)strlen("); PVal _r1673 = pv_code; pn_add(_l1673, _r1673); }); PVal _r1672 = pn_str("))"); pn_add(_l1672, _r1672); }); return _rv; }
        }
        pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
        { PVal _rv = ({ PVal _l1674 = ({ PVal _l1675 = pn_str("("); PVal _r1675 = pv_code; pn_add(_l1675, _r1675); }); PVal _r1674 = pn_str(".len)"); pn_add(_l1674, _r1674); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1676 = pv_name; PVal _r1676 = pn_str("int"); pn_bool(pn_eq(_l1676, _r1676)); }))) {
        { PVal _rv = ({ PVal _l1677 = ({ PVal _l1678 = pn_str("((long long)("); PVal _r1678 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1678, _r1678); }); PVal _r1677 = pn_str("))"); pn_add(_l1677, _r1677); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1679 = pv_name; PVal _r1679 = pn_str("float"); pn_bool(pn_eq(_l1679, _r1679)); }))) {
        { PVal _rv = ({ PVal _l1680 = ({ PVal _l1681 = pn_str("((double)("); PVal _r1681 = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1681, _r1681); }); PVal _r1680 = pn_str("))"); pn_add(_l1680, _r1680); }); return _rv; }
      }
    }
    PVal pv_call_args = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1682 = pv_i; PVal _r1682 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l1682, _r1682) < 0); }))) {
      (void)(pn_list_push(pv_call_args, pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pv_i))));
      pv_i = ({ PVal _l1683 = pv_i; PVal _r1683 = pn_int(1LL); pn_add(_l1683, _r1683); });
    }
    { PVal _rv = ({ PVal _l1684 = ({ PVal _l1685 = ({ PVal _l1686 = pf_m7_emit_expr(pv_state, pv_callee); PVal _r1686 = pn_str("("); pn_add(_l1686, _r1686); }); PVal _r1685 = pn_join(pv_call_args, pn_str(", ")); pn_add(_l1685, _r1685); }); PVal _r1684 = pn_str(")"); pn_add(_l1684, _r1684); }); return _rv; }
  }
  { PVal _rv = pn_str("0LL"); return _rv; }
  return pn_null();
}

static PVal pf_m7_emit_stmt(PVal pv_state, PVal pv_s, PVal pv_indent) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l1687 = pv_k; PVal _r1687 = pn_str("Let"); pn_bool(pn_eq(_l1687, _r1687)); }))) {
    PVal pv_ty = pn_get(pv_s, pn_str("ty"));
    if (pn_truthy(({ PVal _o1688 = ({ PVal _l1689 = pv_ty; PVal _r1689 = pn_str(""); pn_bool(pn_eq(_l1689, _r1689)); }); pn_truthy(_o1688) ? _o1688 : (({ PVal _l1690 = pv_ty; PVal _r1690 = pn_str("any"); pn_bool(pn_eq(_l1690, _r1690)); })); }))) {
      pv_ty = pf_m7_infer_type(pv_state, pn_get(pv_s, pn_str("val")));
    }
    pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_s, pn_str("name")), pv_ty);
    { PVal _rv = ({ PVal _l1691 = ({ PVal _l1692 = ({ PVal _l1693 = ({ PVal _l1694 = ({ PVal _l1695 = ({ PVal _l1696 = pv_indent; PVal _r1696 = pf_m7_c_type(pv_ty); pn_add(_l1696, _r1696); }); PVal _r1695 = pn_str(" "); pn_add(_l1695, _r1695); }); PVal _r1694 = pn_get(pv_s, pn_str("name")); pn_add(_l1694, _r1694); }); PVal _r1693 = pn_str(" = "); pn_add(_l1693, _r1693); }); PVal _r1692 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1692, _r1692); }); PVal _r1691 = pn_str(";\n"); pn_add(_l1691, _r1691); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1697 = pv_k; PVal _r1697 = pn_str("Assign"); pn_bool(pn_eq(_l1697, _r1697)); }))) {
    if (pn_truthy(({ PVal _a1698 = ({ PVal _a1699 = ({ PVal _l1700 = pn_get(pv_s, pn_str("op")); PVal _r1700 = pn_str("/="); pn_bool(pn_eq(_l1700, _r1700)); }); pn_truthy(_a1699) ? (({ PVal _l1701 = pn_get(pn_get(pv_s, pn_str("target")), pn_str("k")); PVal _r1701 = pn_str("Ident"); pn_bool(pn_eq(_l1701, _r1701)); })) : _a1699; }); pn_truthy(_a1698) ? (({ PVal _l1702 = pf_m7_infer_type(pv_state, pn_get(pv_s, pn_str("target"))); PVal _r1702 = pn_str("int"); pn_bool(pn_eq(_l1702, _r1702)); })) : _a1698; }))) {
      pn_set(pv_state, pn_str("need_idiv"), pn_bool(1));
      pn_set(pv_state, pn_str("need_exit"), pn_bool(1));
      { PVal _rv = ({ PVal _l1703 = ({ PVal _l1704 = ({ PVal _l1705 = ({ PVal _l1706 = ({ PVal _l1707 = ({ PVal _l1708 = pv_indent; PVal _r1708 = pn_get(pn_get(pv_s, pn_str("target")), pn_str("name")); pn_add(_l1708, _r1708); }); PVal _r1707 = pn_str(" = pano_idiv("); pn_add(_l1707, _r1707); }); PVal _r1706 = pn_get(pn_get(pv_s, pn_str("target")), pn_str("name")); pn_add(_l1706, _r1706); }); PVal _r1705 = pn_str(", "); pn_add(_l1705, _r1705); }); PVal _r1704 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1704, _r1704); }); PVal _r1703 = pn_str(");\n"); pn_add(_l1703, _r1703); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l1709 = ({ PVal _l1710 = ({ PVal _l1711 = ({ PVal _l1712 = ({ PVal _l1713 = ({ PVal _l1714 = pv_indent; PVal _r1714 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("target"))); pn_add(_l1714, _r1714); }); PVal _r1713 = pn_str(" "); pn_add(_l1713, _r1713); }); PVal _r1712 = pn_get(pv_s, pn_str("op")); pn_add(_l1712, _r1712); }); PVal _r1711 = pn_str(" "); pn_add(_l1711, _r1711); }); PVal _r1710 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1710, _r1710); }); PVal _r1709 = pn_str(";\n"); pn_add(_l1709, _r1709); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1715 = pv_k; PVal _r1715 = pn_str("Return"); pn_bool(pn_eq(_l1715, _r1715)); }))) {
    if (pn_truthy(({ PVal _l1716 = pn_get(pv_s, pn_str("val")); PVal _r1716 = pn_null(); pn_bool(pn_eq(_l1716, _r1716)); }))) {
      { PVal _rv = ({ PVal _l1717 = pv_indent; PVal _r1717 = pn_str("return 0;\n"); pn_add(_l1717, _r1717); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l1718 = ({ PVal _l1719 = ({ PVal _l1720 = pv_indent; PVal _r1720 = pn_str("return "); pn_add(_l1720, _r1720); }); PVal _r1719 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1719, _r1719); }); PVal _r1718 = pn_str(";\n"); pn_add(_l1718, _r1718); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1721 = pv_k; PVal _r1721 = pn_str("Break"); pn_bool(pn_eq(_l1721, _r1721)); }))) {
    { PVal _rv = ({ PVal _l1722 = pv_indent; PVal _r1722 = pn_str("break;\n"); pn_add(_l1722, _r1722); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1723 = pv_k; PVal _r1723 = pn_str("Continue"); pn_bool(pn_eq(_l1723, _r1723)); }))) {
    { PVal _rv = ({ PVal _l1724 = pv_indent; PVal _r1724 = pn_str("continue;\n"); pn_add(_l1724, _r1724); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1725 = pv_k; PVal _r1725 = pn_str("Assert"); pn_bool(pn_eq(_l1725, _r1725)); }))) {
    pn_set(pv_state, pn_str("need_puts"), pn_bool(1));
    pn_set(pv_state, pn_str("need_exit"), pn_bool(1));
    { PVal _rv = ({ PVal _l1726 = ({ PVal _l1727 = ({ PVal _l1728 = pv_indent; PVal _r1728 = pn_str("if (!("); pn_add(_l1728, _r1728); }); PVal _r1727 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1727, _r1727); }); PVal _r1726 = pn_str(")) { puts(\"assertion failed\"); exit(1); }\n"); pn_add(_l1726, _r1726); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1729 = pv_k; PVal _r1729 = pn_str("If"); pn_bool(pn_eq(_l1729, _r1729)); }))) {
    PVal pv_out = ({ PVal _l1730 = ({ PVal _l1731 = ({ PVal _l1732 = pv_indent; PVal _r1732 = pn_str("if ("); pn_add(_l1732, _r1732); }); PVal _r1731 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l1731, _r1731); }); PVal _r1730 = pn_str(") {\n"); pn_add(_l1730, _r1730); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1733 = pv_i; PVal _r1733 = pn_len(pn_get(pv_s, pn_str("then"))); pn_bool(pn_cmp(_l1733, _r1733) < 0); }))) {
      pv_out = ({ PVal _l1734 = pv_out; PVal _r1734 = pf_m7_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("then")), pv_i), ({ PVal _l1735 = pv_indent; PVal _r1735 = pn_str("  "); pn_add(_l1735, _r1735); })); pn_add(_l1734, _r1734); });
      pv_i = ({ PVal _l1736 = pv_i; PVal _r1736 = pn_int(1LL); pn_add(_l1736, _r1736); });
    }
    pv_out = ({ PVal _l1737 = ({ PVal _l1738 = pv_out; PVal _r1738 = pv_indent; pn_add(_l1738, _r1738); }); PVal _r1737 = pn_str("}"); pn_add(_l1737, _r1737); });
    if (pn_truthy(({ PVal _l1739 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r1739 = pn_int(0LL); pn_bool(pn_cmp(_l1739, _r1739) > 0); }))) {
      pv_out = ({ PVal _l1740 = pv_out; PVal _r1740 = pn_str(" else {\n"); pn_add(_l1740, _r1740); });
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l1741 = pv_j; PVal _r1741 = pn_len(pn_get(pv_s, pn_str("else"))); pn_bool(pn_cmp(_l1741, _r1741) < 0); }))) {
        pv_out = ({ PVal _l1742 = pv_out; PVal _r1742 = pf_m7_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("else")), pv_j), ({ PVal _l1743 = pv_indent; PVal _r1743 = pn_str("  "); pn_add(_l1743, _r1743); })); pn_add(_l1742, _r1742); });
        pv_j = ({ PVal _l1744 = pv_j; PVal _r1744 = pn_int(1LL); pn_add(_l1744, _r1744); });
      }
      pv_out = ({ PVal _l1745 = ({ PVal _l1746 = pv_out; PVal _r1746 = pv_indent; pn_add(_l1746, _r1746); }); PVal _r1745 = pn_str("}"); pn_add(_l1745, _r1745); });
    }
    { PVal _rv = ({ PVal _l1747 = pv_out; PVal _r1747 = pn_str("\n"); pn_add(_l1747, _r1747); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1748 = pv_k; PVal _r1748 = pn_str("While"); pn_bool(pn_eq(_l1748, _r1748)); }))) {
    PVal pv_out = ({ PVal _l1749 = ({ PVal _l1750 = ({ PVal _l1751 = pv_indent; PVal _r1751 = pn_str("while ("); pn_add(_l1751, _r1751); }); PVal _r1750 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l1750, _r1750); }); PVal _r1749 = pn_str(") {\n"); pn_add(_l1749, _r1749); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1752 = pv_i; PVal _r1752 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1752, _r1752) < 0); }))) {
      pv_out = ({ PVal _l1753 = pv_out; PVal _r1753 = pf_m7_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l1754 = pv_indent; PVal _r1754 = pn_str("  "); pn_add(_l1754, _r1754); })); pn_add(_l1753, _r1753); });
      pv_i = ({ PVal _l1755 = pv_i; PVal _r1755 = pn_int(1LL); pn_add(_l1755, _r1755); });
    }
    { PVal _rv = ({ PVal _l1756 = ({ PVal _l1757 = pv_out; PVal _r1757 = pv_indent; pn_add(_l1757, _r1757); }); PVal _r1756 = pn_str("}\n"); pn_add(_l1756, _r1756); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1758 = pv_k; PVal _r1758 = pn_str("For"); pn_bool(pn_eq(_l1758, _r1758)); }))) {
    PVal pv_it = pn_get(pv_s, pn_str("iter"));
    if (pn_truthy(({ PVal _a1759 = ({ PVal _a1760 = ({ PVal _l1761 = pn_get(pv_it, pn_str("k")); PVal _r1761 = pn_str("Call"); pn_bool(pn_eq(_l1761, _r1761)); }); pn_truthy(_a1760) ? (({ PVal _l1762 = pn_get(pn_get(pv_it, pn_str("callee")), pn_str("k")); PVal _r1762 = pn_str("Ident"); pn_bool(pn_eq(_l1762, _r1762)); })) : _a1760; }); pn_truthy(_a1759) ? (({ PVal _l1763 = pn_get(pn_get(pv_it, pn_str("callee")), pn_str("name")); PVal _r1763 = pn_str("range"); pn_bool(pn_eq(_l1763, _r1763)); })) : _a1759; }))) {
      PVal pv_start = pn_str("0LL");
      PVal pv_stop = pn_str("0LL");
      if (pn_truthy(({ PVal _l1764 = pn_len(pn_get(pv_it, pn_str("args"))); PVal _r1764 = pn_int(1LL); pn_bool(pn_eq(_l1764, _r1764)); }))) {
        pv_stop = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_it, pn_str("args")), pn_int(0LL)));
      } else {
        if (pn_truthy(({ PVal _l1765 = pn_len(pn_get(pv_it, pn_str("args"))); PVal _r1765 = pn_int(2LL); pn_bool(pn_cmp(_l1765, _r1765) >= 0); }))) {
          pv_start = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_it, pn_str("args")), pn_int(0LL)));
          pv_stop = pf_m7_emit_expr(pv_state, pn_get(pn_get(pv_it, pn_str("args")), pn_int(1LL)));
        }
      }
      pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_s, pn_str("var")), pn_str("int"));
      PVal pv_out = ({ PVal _l1766 = ({ PVal _l1767 = ({ PVal _l1768 = ({ PVal _l1769 = ({ PVal _l1770 = ({ PVal _l1771 = ({ PVal _l1772 = ({ PVal _l1773 = ({ PVal _l1774 = ({ PVal _l1775 = ({ PVal _l1776 = pv_indent; PVal _r1776 = pn_str("for (long long "); pn_add(_l1776, _r1776); }); PVal _r1775 = pn_get(pv_s, pn_str("var")); pn_add(_l1775, _r1775); }); PVal _r1774 = pn_str(" = "); pn_add(_l1774, _r1774); }); PVal _r1773 = pv_start; pn_add(_l1773, _r1773); }); PVal _r1772 = pn_str("; "); pn_add(_l1772, _r1772); }); PVal _r1771 = pn_get(pv_s, pn_str("var")); pn_add(_l1771, _r1771); }); PVal _r1770 = pn_str(" < "); pn_add(_l1770, _r1770); }); PVal _r1769 = pv_stop; pn_add(_l1769, _r1769); }); PVal _r1768 = pn_str("; "); pn_add(_l1768, _r1768); }); PVal _r1767 = pn_get(pv_s, pn_str("var")); pn_add(_l1767, _r1767); }); PVal _r1766 = pn_str("++) {\n"); pn_add(_l1766, _r1766); });
      PVal pv_i = pn_int(0LL);
      while (pn_truthy(({ PVal _l1777 = pv_i; PVal _r1777 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1777, _r1777) < 0); }))) {
        pv_out = ({ PVal _l1778 = pv_out; PVal _r1778 = pf_m7_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l1779 = pv_indent; PVal _r1779 = pn_str("  "); pn_add(_l1779, _r1779); })); pn_add(_l1778, _r1778); });
        pv_i = ({ PVal _l1780 = pv_i; PVal _r1780 = pn_int(1LL); pn_add(_l1780, _r1780); });
      }
      { PVal _rv = ({ PVal _l1781 = ({ PVal _l1782 = pv_out; PVal _r1782 = pv_indent; pn_add(_l1782, _r1782); }); PVal _r1781 = pn_str("}\n"); pn_add(_l1781, _r1781); }); return _rv; }
    }
    pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
    pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_s, pn_str("var")), pn_str("int"));
    PVal pv_arr_expr = pf_m7_emit_expr(pv_state, pv_it);
    PVal pv_out = ({ PVal _l1783 = ({ PVal _l1784 = ({ PVal _l1785 = ({ PVal _l1786 = ({ PVal _l1787 = pv_indent; PVal _r1787 = pn_str("{ PanoArr _arr = "); pn_add(_l1787, _r1787); }); PVal _r1786 = pv_arr_expr; pn_add(_l1786, _r1786); }); PVal _r1785 = pn_str("; for (long long _i = 0; _i < _arr.len; _i++) { long long "); pn_add(_l1785, _r1785); }); PVal _r1784 = pn_get(pv_s, pn_str("var")); pn_add(_l1784, _r1784); }); PVal _r1783 = pn_str(" = _arr.data[_i];\n"); pn_add(_l1783, _r1783); });
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l1788 = pv_j; PVal _r1788 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1788, _r1788) < 0); }))) {
      pv_out = ({ PVal _l1789 = pv_out; PVal _r1789 = pf_m7_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_j), ({ PVal _l1790 = pv_indent; PVal _r1790 = pn_str("  "); pn_add(_l1790, _r1790); })); pn_add(_l1789, _r1789); });
      pv_j = ({ PVal _l1791 = pv_j; PVal _r1791 = pn_int(1LL); pn_add(_l1791, _r1791); });
    }
    { PVal _rv = ({ PVal _l1792 = ({ PVal _l1793 = pv_out; PVal _r1793 = pv_indent; pn_add(_l1793, _r1793); }); PVal _r1792 = pn_str("} }\n"); pn_add(_l1792, _r1792); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1794 = pv_k; PVal _r1794 = pn_str("ExprStmt"); pn_bool(pn_eq(_l1794, _r1794)); }))) {
    { PVal _rv = ({ PVal _l1795 = ({ PVal _l1796 = pv_indent; PVal _r1796 = pf_m7_emit_expr(pv_state, pn_get(pv_s, pn_str("expr"))); pn_add(_l1796, _r1796); }); PVal _r1795 = pn_str(";\n"); pn_add(_l1795, _r1795); }); return _rv; }
  }
  { PVal _rv = pn_str(""); return _rv; }
  return pn_null();
}

static PVal pf_m7_emit_c(PVal pv_prog) {
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_fn_rets = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1797 = pv_i; PVal _r1797 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1797, _r1797) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1798 = pn_get(pv_s, pn_str("k")); PVal _r1798 = pn_str("Fn"); pn_bool(pn_eq(_l1798, _r1798)); }))) {
      PVal pv_ret = pn_get(pv_s, pn_str("ret"));
      if (pn_truthy(({ PVal _o1799 = ({ PVal _l1800 = pv_ret; PVal _r1800 = pn_str("any"); pn_bool(pn_eq(_l1800, _r1800)); }); pn_truthy(_o1799) ? _o1799 : (({ PVal _l1801 = pv_ret; PVal _r1801 = pn_str("null"); pn_bool(pn_eq(_l1801, _r1801)); })); }))) {
        pv_ret = pn_str("int");
      }
      pn_set(pv_fn_rets, pn_get(pv_s, pn_str("name")), pv_ret);
    }
    pv_i = ({ PVal _l1802 = pv_i; PVal _r1802 = pn_int(1LL); pn_add(_l1802, _r1802); });
  }
  PVal pv_protos = pn_str("");
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1803 = pv_i; PVal _r1803 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1803, _r1803) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1804 = pn_get(pv_s, pn_str("k")); PVal _r1804 = pn_str("Fn"); pn_bool(pn_eq(_l1804, _r1804)); }))) {
      PVal pv_ptypes = pn_list_new();
      PVal pv_pi = pn_int(0LL);
      while (pn_truthy(({ PVal _l1805 = pv_pi; PVal _r1805 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l1805, _r1805) < 0); }))) {
        (void)(pn_list_push(pv_ptypes, pf_m7_c_type(pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_pi), pn_str("ty")))));
        pv_pi = ({ PVal _l1806 = pv_pi; PVal _r1806 = pn_int(1LL); pn_add(_l1806, _r1806); });
      }
      PVal pv_pret = pn_get(pv_s, pn_str("ret"));
      if (pn_truthy(({ PVal _o1807 = ({ PVal _l1808 = pv_pret; PVal _r1808 = pn_str("any"); pn_bool(pn_eq(_l1808, _r1808)); }); pn_truthy(_o1807) ? _o1807 : (({ PVal _l1809 = pv_pret; PVal _r1809 = pn_str("null"); pn_bool(pn_eq(_l1809, _r1809)); })); }))) {
        pv_pret = pn_str("int");
      }
      pv_protos = ({ PVal _l1810 = ({ PVal _l1811 = ({ PVal _l1812 = ({ PVal _l1813 = ({ PVal _l1814 = ({ PVal _l1815 = pv_protos; PVal _r1815 = pf_m7_c_type(pv_pret); pn_add(_l1815, _r1815); }); PVal _r1814 = pn_str(" "); pn_add(_l1814, _r1814); }); PVal _r1813 = pn_get(pv_s, pn_str("name")); pn_add(_l1813, _r1813); }); PVal _r1812 = pn_str("("); pn_add(_l1812, _r1812); }); PVal _r1811 = pn_join(pv_ptypes, pn_str(", ")); pn_add(_l1811, _r1811); }); PVal _r1810 = pn_str(");\n"); pn_add(_l1810, _r1810); });
    }
    pv_i = ({ PVal _l1816 = pv_i; PVal _r1816 = pn_int(1LL); pn_add(_l1816, _r1816); });
  }
  if (pn_truthy(({ PVal _l1817 = pn_len(pv_protos); PVal _r1817 = pn_int(0LL); pn_bool(pn_cmp(_l1817, _r1817) > 0); }))) {
    pv_protos = ({ PVal _l1818 = pv_protos; PVal _r1818 = pn_str("\n"); pn_add(_l1818, _r1818); });
  }
  PVal pv_state = ({ PVal _d1819 = pn_dict_new(); pn_dict_set(_d1819, pn_str("vars"), pn_dict_new()); pn_dict_set(_d1819, pn_str("fn_rets"), pv_fn_rets); pn_dict_set(_d1819, pn_str("need_puts"), pn_bool(0)); pn_dict_set(_d1819, pn_str("need_printf"), pn_bool(0)); pn_dict_set(_d1819, pn_str("need_llabs"), pn_bool(0)); pn_dict_set(_d1819, pn_str("need_strlen"), pn_bool(0)); pn_dict_set(_d1819, pn_str("need_strcmp"), pn_bool(0)); pn_dict_set(_d1819, pn_str("need_strcat"), pn_bool(0)); pn_dict_set(_d1819, pn_str("need_arr"), pn_bool(0)); pn_dict_set(_d1819, pn_str("need_exit"), pn_bool(0)); pn_dict_set(_d1819, pn_str("need_idiv"), pn_bool(0)); pn_dict_set(_d1819, pn_str("need_imod"), pn_bool(0)); pn_dict_set(_d1819, pn_str("need_math"), pn_bool(0)); _d1819; });
  PVal pv_body = pn_str("");
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1820 = pv_i; PVal _r1820 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1820, _r1820) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1821 = pn_get(pv_s, pn_str("k")); PVal _r1821 = pn_str("Fn"); pn_bool(pn_eq(_l1821, _r1821)); }))) {
      pn_set(pv_state, pn_str("vars"), pn_dict_new());
      PVal pv_params = pn_list_new();
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l1822 = pv_j; PVal _r1822 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l1822, _r1822) < 0); }))) {
        PVal pv_prm = pn_get(pn_get(pv_s, pn_str("params")), pv_j);
        pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_prm, pn_str("name")), pn_get(pv_prm, pn_str("ty")));
        (void)(pn_list_push(pv_params, ({ PVal _l1823 = ({ PVal _l1824 = pf_m7_c_type(pn_get(pv_prm, pn_str("ty"))); PVal _r1824 = pn_str(" "); pn_add(_l1824, _r1824); }); PVal _r1823 = pn_get(pv_prm, pn_str("name")); pn_add(_l1823, _r1823); })));
        pv_j = ({ PVal _l1825 = pv_j; PVal _r1825 = pn_int(1LL); pn_add(_l1825, _r1825); });
      }
      PVal pv_ret = pn_get(pv_s, pn_str("ret"));
      if (pn_truthy(({ PVal _o1826 = ({ PVal _l1827 = pv_ret; PVal _r1827 = pn_str("any"); pn_bool(pn_eq(_l1827, _r1827)); }); pn_truthy(_o1826) ? _o1826 : (({ PVal _l1828 = pv_ret; PVal _r1828 = pn_str("null"); pn_bool(pn_eq(_l1828, _r1828)); })); }))) {
        pv_ret = pn_str("int");
      }
      pv_body = ({ PVal _l1829 = ({ PVal _l1830 = ({ PVal _l1831 = ({ PVal _l1832 = ({ PVal _l1833 = ({ PVal _l1834 = pv_body; PVal _r1834 = pf_m7_c_type(pv_ret); pn_add(_l1834, _r1834); }); PVal _r1833 = pn_str(" "); pn_add(_l1833, _r1833); }); PVal _r1832 = pn_get(pv_s, pn_str("name")); pn_add(_l1832, _r1832); }); PVal _r1831 = pn_str("("); pn_add(_l1831, _r1831); }); PVal _r1830 = pn_join(pv_params, pn_str(", ")); pn_add(_l1830, _r1830); }); PVal _r1829 = pn_str(") {\n"); pn_add(_l1829, _r1829); });
      PVal pv_b = pn_int(0LL);
      while (pn_truthy(({ PVal _l1835 = pv_b; PVal _r1835 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1835, _r1835) < 0); }))) {
        pv_body = ({ PVal _l1836 = pv_body; PVal _r1836 = pf_m7_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_b), pn_str("  ")); pn_add(_l1836, _r1836); });
        pv_b = ({ PVal _l1837 = pv_b; PVal _r1837 = pn_int(1LL); pn_add(_l1837, _r1837); });
      }
      pv_body = ({ PVal _l1838 = pv_body; PVal _r1838 = pn_str("}\n\n"); pn_add(_l1838, _r1838); });
    }
    pv_i = ({ PVal _l1839 = pv_i; PVal _r1839 = pn_int(1LL); pn_add(_l1839, _r1839); });
  }
  pn_set(pv_state, pn_str("vars"), pn_dict_new());
  pv_body = ({ PVal _l1840 = pv_body; PVal _r1840 = pn_str("int main(void) {\n"); pn_add(_l1840, _r1840); });
  PVal pv_m = pn_int(0LL);
  while (pn_truthy(({ PVal _l1841 = pv_m; PVal _r1841 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1841, _r1841) < 0); }))) {
    PVal pv_sm = pn_get(pv_stmts, pv_m);
    if (pn_truthy(({ PVal _a1842 = ({ PVal _a1843 = ({ PVal _l1844 = pn_get(pv_sm, pn_str("k")); PVal _r1844 = pn_str("Fn"); pn_bool(!pn_eq(_l1844, _r1844)); }); pn_truthy(_a1843) ? (({ PVal _l1845 = pn_get(pv_sm, pn_str("k")); PVal _r1845 = pn_str("Struct"); pn_bool(!pn_eq(_l1845, _r1845)); })) : _a1843; }); pn_truthy(_a1842) ? (({ PVal _l1846 = pn_get(pv_sm, pn_str("k")); PVal _r1846 = pn_str("Import"); pn_bool(!pn_eq(_l1846, _r1846)); })) : _a1842; }))) {
      pv_body = ({ PVal _l1847 = pv_body; PVal _r1847 = pf_m7_emit_stmt(pv_state, pv_sm, pn_str("  ")); pn_add(_l1847, _r1847); });
    }
    pv_m = ({ PVal _l1848 = pv_m; PVal _r1848 = pn_int(1LL); pn_add(_l1848, _r1848); });
  }
  pv_body = ({ PVal _l1849 = pv_body; PVal _r1849 = pn_str("  return 0;\n}\n"); pn_add(_l1849, _r1849); });
  PVal pv_head = pn_str("");
  if (pn_truthy(pn_get(pv_state, pn_str("need_puts")))) {
    pv_head = ({ PVal _l1850 = pv_head; PVal _r1850 = pn_str("extern int puts(const char*);\n"); pn_add(_l1850, _r1850); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_printf")))) {
    pv_head = ({ PVal _l1851 = pv_head; PVal _r1851 = pn_str("extern int printf(const char*, ...);\n"); pn_add(_l1851, _r1851); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_llabs")))) {
    pv_head = ({ PVal _l1852 = pv_head; PVal _r1852 = pn_str("extern long long llabs(long long);\n"); pn_add(_l1852, _r1852); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_math")))) {
    pv_head = ({ PVal _l1853 = pv_head; PVal _r1853 = pn_str("extern double fabs(double);\nextern double sqrt(double);\nextern double sin(double);\nextern double cos(double);\nextern double tan(double);\nextern double asin(double);\nextern double acos(double);\nextern double atan(double);\nextern double atan2(double, double);\nextern double pow(double, double);\nextern double exp(double);\nextern double log(double);\nextern double floor(double);\nextern double ceil(double);\nextern double round(double);\n"); pn_add(_l1853, _r1853); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_exit")))) {
    pv_head = ({ PVal _l1854 = pv_head; PVal _r1854 = pn_str("extern void exit(int);\n"); pn_add(_l1854, _r1854); });
  }
  if (pn_truthy(({ PVal _o1855 = pn_get(pv_state, pn_str("need_strlen")); pn_truthy(_o1855) ? _o1855 : (pn_get(pv_state, pn_str("need_strcat"))); }))) {
    pv_head = ({ PVal _l1856 = pv_head; PVal _r1856 = pn_str("extern unsigned long strlen(const char*);\n"); pn_add(_l1856, _r1856); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_strcmp")))) {
    pv_head = ({ PVal _l1857 = pv_head; PVal _r1857 = pn_str("extern int strcmp(const char*, const char*);\n"); pn_add(_l1857, _r1857); });
  }
  if (pn_truthy(({ PVal _o1858 = pn_get(pv_state, pn_str("need_strcat")); pn_truthy(_o1858) ? _o1858 : (pn_get(pv_state, pn_str("need_arr"))); }))) {
    pv_head = ({ PVal _l1859 = pv_head; PVal _r1859 = pn_str("extern void* malloc(unsigned long);\n"); pn_add(_l1859, _r1859); });
    pv_head = ({ PVal _l1860 = pv_head; PVal _r1860 = pn_str("extern void* memcpy(void*, const void*, unsigned long);\n"); pn_add(_l1860, _r1860); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_arr")))) {
    pv_head = ({ PVal _l1861 = pv_head; PVal _r1861 = pn_str("extern void* realloc(void*, unsigned long);\n"); pn_add(_l1861, _r1861); });
    pv_head = ({ PVal _l1862 = pv_head; PVal _r1862 = pn_str("typedef struct { long long *data; long long len; long long cap; } PanoArr;\n"); pn_add(_l1862, _r1862); });
    pv_head = ({ PVal _l1863 = pv_head; PVal _r1863 = pn_str("static PanoArr pano_arr_new(long long cap) { PanoArr a; a.len = 0; a.cap = cap > 0 ? cap : 8; a.data = (long long*)malloc((unsigned long)a.cap * 8UL); return a; }\n"); pn_add(_l1863, _r1863); });
    pv_head = ({ PVal _l1864 = pv_head; PVal _r1864 = pn_str("static PanoArr pano_arr_of(long long n, long long *vals) { PanoArr a = pano_arr_new(n); a.len = n; memcpy(a.data, vals, (unsigned long)n * 8UL); return a; }\n"); pn_add(_l1864, _r1864); });
    pv_head = ({ PVal _l1865 = pv_head; PVal _r1865 = pn_str("static void pano_arr_push(PanoArr *a, long long v) { if (a->len >= a->cap) { a->cap *= 2; a->data = (long long*)realloc(a->data, (unsigned long)a->cap * 8UL); } a->data[a->len++] = v; }\n"); pn_add(_l1865, _r1865); });
    pv_head = ({ PVal _l1866 = pv_head; PVal _r1866 = pn_str("static long long pano_arr_pop(PanoArr *a) { return a->len > 0 ? a->data[--a->len] : 0; }\n"); pn_add(_l1866, _r1866); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_strcat")))) {
    pv_head = ({ PVal _l1867 = pv_head; PVal _r1867 = pn_str("static const char* pano_str_cat(const char* a, const char* b) { unsigned long la = strlen(a), lb = strlen(b); char* out = (char*)malloc(la + lb + 1); memcpy(out, a, la); memcpy(out + la, b, lb + 1); return out; }\n"); pn_add(_l1867, _r1867); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_idiv")))) {
    pv_head = ({ PVal _l1868 = pv_head; PVal _r1868 = pn_str("static long long pano_idiv(long long a, long long b) { if (b == 0) exit(1); if (b == -1) return (long long)(0ULL - (unsigned long long)a); long long q = a / b, r = a % b; if (r != 0 && ((r < 0) != (b < 0))) q--; return q; }\n"); pn_add(_l1868, _r1868); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_imod")))) {
    pv_head = ({ PVal _l1869 = pv_head; PVal _r1869 = pn_str("static long long pano_imod(long long a, long long b) { if (b == 0) exit(1); long long r = a % b; if (r != 0 && ((r < 0) != (b < 0))) r += b; return r; }\n"); pn_add(_l1869, _r1869); });
  }
  if (pn_truthy(({ PVal _l1870 = pn_len(pv_head); PVal _r1870 = pn_int(0LL); pn_bool(pn_cmp(_l1870, _r1870) > 0); }))) {
    pv_head = ({ PVal _l1871 = pv_head; PVal _r1871 = pn_str("\n"); pn_add(_l1871, _r1871); });
  }
  { PVal _rv = ({ PVal _l1872 = ({ PVal _l1873 = pv_head; PVal _r1873 = pv_protos; pn_add(_l1873, _r1873); }); PVal _r1872 = pv_body; pn_add(_l1872, _r1872); }); return _rv; }
  return pn_null();
}

static PVal pf_m7_fast_scalar(PVal pv_t) {
  { PVal _rv = ({ PVal _o1874 = ({ PVal _o1875 = ({ PVal _o1876 = ({ PVal _l1877 = pv_t; PVal _r1877 = pn_str("int"); pn_bool(pn_eq(_l1877, _r1877)); }); pn_truthy(_o1876) ? _o1876 : (({ PVal _l1878 = pv_t; PVal _r1878 = pn_str("float"); pn_bool(pn_eq(_l1878, _r1878)); })); }); pn_truthy(_o1875) ? _o1875 : (({ PVal _l1879 = pv_t; PVal _r1879 = pn_str("bool"); pn_bool(pn_eq(_l1879, _r1879)); })); }); pn_truthy(_o1874) ? _o1874 : (({ PVal _l1880 = pv_t; PVal _r1880 = pn_str("string"); pn_bool(pn_eq(_l1880, _r1880)); })); }); return _rv; }
  return pn_null();
}

static PVal pf_m7_fast_num(PVal pv_t) {
  { PVal _rv = ({ PVal _o1881 = ({ PVal _l1882 = pv_t; PVal _r1882 = pn_str("int"); pn_bool(pn_eq(_l1882, _r1882)); }); pn_truthy(_o1881) ? _o1881 : (({ PVal _l1883 = pv_t; PVal _r1883 = pn_str("float"); pn_bool(pn_eq(_l1883, _r1883)); })); }); return _rv; }
  return pn_null();
}

static PVal pf_m7_fast_copy(PVal pv_d) {
  PVal pv_out = pn_dict_new();
  { PVal _it1884 = pn_iter_keys(pv_d); for (int64_t _i1884 = 0; _i1884 < _it1884.u.l->len; _i1884++) { PVal pv_k = _it1884.u.l->items[_i1884];
    pn_set(pv_out, pv_k, pn_get(pv_d, pv_k));
  } }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_m7_fast_expr(PVal pv_st, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1885 = pv_k; PVal _r1885 = pn_str("Int"); pn_bool(pn_eq(_l1885, _r1885)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1886 = pv_k; PVal _r1886 = pn_str("Float"); pn_bool(pn_eq(_l1886, _r1886)); }))) {
    { PVal _rv = pn_str("float"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1887 = pv_k; PVal _r1887 = pn_str("Bool"); pn_bool(pn_eq(_l1887, _r1887)); }))) {
    { PVal _rv = pn_str("bool"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1888 = pv_k; PVal _r1888 = pn_str("Str"); pn_bool(pn_eq(_l1888, _r1888)); }))) {
    { PVal _rv = pn_str("string"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1889 = pv_k; PVal _r1889 = pn_str("Ident"); pn_bool(pn_eq(_l1889, _r1889)); }))) {
    if (pn_truthy(pn_dict_has(pn_get(pv_st, pn_str("vars")), pn_get(pv_e, pn_str("name"))))) {
      { PVal _rv = pn_get(pn_get(pv_st, pn_str("vars")), pn_get(pv_e, pn_str("name"))); return _rv; }
    }
    { PVal _rv = pn_str("bad"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1890 = pv_k; PVal _r1890 = pn_str("Un"); pn_bool(pn_eq(_l1890, _r1890)); }))) {
    PVal pv_t = pf_m7_fast_expr(pv_st, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _o1891 = ({ PVal _l1892 = pv_t; PVal _r1892 = pn_str("bad"); pn_bool(pn_eq(_l1892, _r1892)); }); pn_truthy(_o1891) ? _o1891 : (({ PVal _l1893 = pv_t; PVal _r1893 = pn_str("void"); pn_bool(pn_eq(_l1893, _r1893)); })); }))) {
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1894 = pn_get(pv_e, pn_str("op")); PVal _r1894 = pn_str("not"); pn_bool(pn_eq(_l1894, _r1894)); }))) {
      if (pn_truthy(({ PVal _o1895 = ({ PVal _l1896 = pv_t; PVal _r1896 = pn_str("int"); pn_bool(pn_eq(_l1896, _r1896)); }); pn_truthy(_o1895) ? _o1895 : (({ PVal _l1897 = pv_t; PVal _r1897 = pn_str("bool"); pn_bool(pn_eq(_l1897, _r1897)); })); }))) {
        { PVal _rv = pn_str("bool"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(pf_m7_fast_num(pv_t))) {
      { PVal _rv = pv_t; return _rv; }
    }
    { PVal _rv = pn_str("bad"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1898 = pv_k; PVal _r1898 = pn_str("Bin"); pn_bool(pn_eq(_l1898, _r1898)); }))) {
    PVal pv_lt = pf_m7_fast_expr(pv_st, pn_get(pv_e, pn_str("l")));
    if (pn_truthy(({ PVal _o1899 = ({ PVal _l1900 = pv_lt; PVal _r1900 = pn_str("bad"); pn_bool(pn_eq(_l1900, _r1900)); }); pn_truthy(_o1899) ? _o1899 : (({ PVal _l1901 = pv_lt; PVal _r1901 = pn_str("void"); pn_bool(pn_eq(_l1901, _r1901)); })); }))) {
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    PVal pv_rt = pf_m7_fast_expr(pv_st, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _o1902 = ({ PVal _l1903 = pv_rt; PVal _r1903 = pn_str("bad"); pn_bool(pn_eq(_l1903, _r1903)); }); pn_truthy(_o1902) ? _o1902 : (({ PVal _l1904 = pv_rt; PVal _r1904 = pn_str("void"); pn_bool(pn_eq(_l1904, _r1904)); })); }))) {
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _l1905 = pv_op; PVal _r1905 = pn_str("+"); pn_bool(pn_eq(_l1905, _r1905)); }))) {
      if (pn_truthy(({ PVal _o1906 = ({ PVal _l1907 = pv_lt; PVal _r1907 = pn_str("string"); pn_bool(pn_eq(_l1907, _r1907)); }); pn_truthy(_o1906) ? _o1906 : (({ PVal _l1908 = pv_rt; PVal _r1908 = pn_str("string"); pn_bool(pn_eq(_l1908, _r1908)); })); }))) {
        if (pn_truthy(({ PVal _a1909 = ({ PVal _l1910 = pv_lt; PVal _r1910 = pn_str("string"); pn_bool(pn_eq(_l1910, _r1910)); }); pn_truthy(_a1909) ? (({ PVal _l1911 = pv_rt; PVal _r1911 = pn_str("string"); pn_bool(pn_eq(_l1911, _r1911)); })) : _a1909; }))) {
          { PVal _rv = pn_str("string"); return _rv; }
        }
        { PVal _rv = pn_str("bad"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1912 = ({ PVal _l1913 = pv_lt; PVal _r1913 = pn_str("int"); pn_bool(pn_eq(_l1913, _r1913)); }); pn_truthy(_a1912) ? (({ PVal _l1914 = pv_rt; PVal _r1914 = pn_str("int"); pn_bool(pn_eq(_l1914, _r1914)); })) : _a1912; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1915 = pf_m7_fast_num(pv_lt); pn_truthy(_a1915) ? (pf_m7_fast_num(pv_rt)) : _a1915; }))) {
        { PVal _rv = pn_str("float"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1916 = ({ PVal _o1917 = ({ PVal _o1918 = ({ PVal _o1919 = ({ PVal _l1920 = pv_op; PVal _r1920 = pn_str("-"); pn_bool(pn_eq(_l1920, _r1920)); }); pn_truthy(_o1919) ? _o1919 : (({ PVal _l1921 = pv_op; PVal _r1921 = pn_str("*"); pn_bool(pn_eq(_l1921, _r1921)); })); }); pn_truthy(_o1918) ? _o1918 : (({ PVal _l1922 = pv_op; PVal _r1922 = pn_str("/"); pn_bool(pn_eq(_l1922, _r1922)); })); }); pn_truthy(_o1917) ? _o1917 : (({ PVal _l1923 = pv_op; PVal _r1923 = pn_str("div"); pn_bool(pn_eq(_l1923, _r1923)); })); }); pn_truthy(_o1916) ? _o1916 : (({ PVal _l1924 = pv_op; PVal _r1924 = pn_str("%"); pn_bool(pn_eq(_l1924, _r1924)); })); }))) {
      if (pn_truthy(pn_bool(!pn_truthy(({ PVal _a1925 = pf_m7_fast_num(pv_lt); pn_truthy(_a1925) ? (pf_m7_fast_num(pv_rt)) : _a1925; }))))) {
        { PVal _rv = pn_str("bad"); return _rv; }
      }
      if (pn_truthy(({ PVal _l1926 = pv_op; PVal _r1926 = pn_str("%"); pn_bool(pn_eq(_l1926, _r1926)); }))) {
        if (pn_truthy(({ PVal _a1927 = ({ PVal _l1928 = pv_lt; PVal _r1928 = pn_str("int"); pn_bool(pn_eq(_l1928, _r1928)); }); pn_truthy(_a1927) ? (({ PVal _l1929 = pv_rt; PVal _r1929 = pn_str("int"); pn_bool(pn_eq(_l1929, _r1929)); })) : _a1927; }))) {
          { PVal _rv = pn_str("int"); return _rv; }
        }
        { PVal _rv = pn_str("bad"); return _rv; }
      }
      if (pn_truthy(({ PVal _l1930 = pv_op; PVal _r1930 = pn_str("div"); pn_bool(pn_eq(_l1930, _r1930)); }))) {
        if (pn_truthy(({ PVal _a1931 = ({ PVal _l1932 = pv_lt; PVal _r1932 = pn_str("int"); pn_bool(pn_eq(_l1932, _r1932)); }); pn_truthy(_a1931) ? (({ PVal _l1933 = pv_rt; PVal _r1933 = pn_str("int"); pn_bool(pn_eq(_l1933, _r1933)); })) : _a1931; }))) {
          { PVal _rv = pn_str("int"); return _rv; }
        }
        { PVal _rv = pn_str("bad"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1934 = ({ PVal _l1935 = pv_lt; PVal _r1935 = pn_str("int"); pn_bool(pn_eq(_l1935, _r1935)); }); pn_truthy(_a1934) ? (({ PVal _l1936 = pv_rt; PVal _r1936 = pn_str("int"); pn_bool(pn_eq(_l1936, _r1936)); })) : _a1934; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      { PVal _rv = pn_str("float"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1937 = ({ PVal _l1938 = pv_op; PVal _r1938 = pn_str("=="); pn_bool(pn_eq(_l1938, _r1938)); }); pn_truthy(_o1937) ? _o1937 : (({ PVal _l1939 = pv_op; PVal _r1939 = pn_str("!="); pn_bool(pn_eq(_l1939, _r1939)); })); }))) {
      if (pn_truthy(({ PVal _a1940 = ({ PVal _l1941 = pv_lt; PVal _r1941 = pn_str("string"); pn_bool(pn_eq(_l1941, _r1941)); }); pn_truthy(_a1940) ? (({ PVal _l1942 = pv_rt; PVal _r1942 = pn_str("string"); pn_bool(pn_eq(_l1942, _r1942)); })) : _a1940; }))) {
        { PVal _rv = pn_str("bool"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1943 = pf_m7_fast_num(pv_lt); pn_truthy(_a1943) ? (pf_m7_fast_num(pv_rt)) : _a1943; }))) {
        { PVal _rv = pn_str("bool"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1944 = ({ PVal _l1945 = pv_lt; PVal _r1945 = pn_str("bool"); pn_bool(pn_eq(_l1945, _r1945)); }); pn_truthy(_a1944) ? (({ PVal _l1946 = pv_rt; PVal _r1946 = pn_str("bool"); pn_bool(pn_eq(_l1946, _r1946)); })) : _a1944; }))) {
        { PVal _rv = pn_str("bool"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1947 = ({ PVal _o1948 = ({ PVal _o1949 = ({ PVal _l1950 = pv_op; PVal _r1950 = pn_str("<"); pn_bool(pn_eq(_l1950, _r1950)); }); pn_truthy(_o1949) ? _o1949 : (({ PVal _l1951 = pv_op; PVal _r1951 = pn_str("<="); pn_bool(pn_eq(_l1951, _r1951)); })); }); pn_truthy(_o1948) ? _o1948 : (({ PVal _l1952 = pv_op; PVal _r1952 = pn_str(">"); pn_bool(pn_eq(_l1952, _r1952)); })); }); pn_truthy(_o1947) ? _o1947 : (({ PVal _l1953 = pv_op; PVal _r1953 = pn_str(">="); pn_bool(pn_eq(_l1953, _r1953)); })); }))) {
      if (pn_truthy(({ PVal _a1954 = pf_m7_fast_num(pv_lt); pn_truthy(_a1954) ? (pf_m7_fast_num(pv_rt)) : _a1954; }))) {
        { PVal _rv = pn_str("bool"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1955 = ({ PVal _l1956 = pv_op; PVal _r1956 = pn_str("and"); pn_bool(pn_eq(_l1956, _r1956)); }); pn_truthy(_o1955) ? _o1955 : (({ PVal _l1957 = pv_op; PVal _r1957 = pn_str("or"); pn_bool(pn_eq(_l1957, _r1957)); })); }))) {
      if (pn_truthy(({ PVal _a1958 = ({ PVal _o1959 = ({ PVal _l1960 = pv_lt; PVal _r1960 = pn_str("bool"); pn_bool(pn_eq(_l1960, _r1960)); }); pn_truthy(_o1959) ? _o1959 : (({ PVal _l1961 = pv_lt; PVal _r1961 = pn_str("int"); pn_bool(pn_eq(_l1961, _r1961)); })); }); pn_truthy(_a1958) ? (({ PVal _o1962 = ({ PVal _l1963 = pv_rt; PVal _r1963 = pn_str("bool"); pn_bool(pn_eq(_l1963, _r1963)); }); pn_truthy(_o1962) ? _o1962 : (({ PVal _l1964 = pv_rt; PVal _r1964 = pn_str("int"); pn_bool(pn_eq(_l1964, _r1964)); })); })) : _a1958; }))) {
        { PVal _rv = pn_str("bool"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    { PVal _rv = pn_str("bad"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1965 = pv_k; PVal _r1965 = pn_str("Call"); pn_bool(pn_eq(_l1965, _r1965)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    if (pn_truthy(({ PVal _l1966 = pn_get(pv_callee, pn_str("k")); PVal _r1966 = pn_str("Ident"); pn_bool(!pn_eq(_l1966, _r1966)); }))) {
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    PVal pv_name = pn_get(pv_callee, pn_str("name"));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    PVal pv_ats = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1967 = pv_i; PVal _r1967 = pn_len(pv_args); pn_bool(pn_cmp(_l1967, _r1967) < 0); }))) {
      PVal pv_at = pf_m7_fast_expr(pv_st, pn_get(pv_args, pv_i));
      if (pn_truthy(({ PVal _o1968 = ({ PVal _l1969 = pv_at; PVal _r1969 = pn_str("bad"); pn_bool(pn_eq(_l1969, _r1969)); }); pn_truthy(_o1968) ? _o1968 : (({ PVal _l1970 = pv_at; PVal _r1970 = pn_str("void"); pn_bool(pn_eq(_l1970, _r1970)); })); }))) {
        { PVal _rv = pn_str("bad"); return _rv; }
      }
      (void)(pn_list_push(pv_ats, pv_at));
      pv_i = ({ PVal _l1971 = pv_i; PVal _r1971 = pn_int(1LL); pn_add(_l1971, _r1971); });
    }
    if (pn_truthy(({ PVal _l1972 = pv_name; PVal _r1972 = pn_str("print"); pn_bool(pn_eq(_l1972, _r1972)); }))) {
      { PVal _rv = pn_str("void"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1973 = pv_name; PVal _r1973 = pn_str("len"); pn_bool(pn_eq(_l1973, _r1973)); }))) {
      if (pn_truthy(({ PVal _a1974 = ({ PVal _l1975 = pn_len(pv_ats); PVal _r1975 = pn_int(1LL); pn_bool(pn_eq(_l1975, _r1975)); }); pn_truthy(_a1974) ? (({ PVal _l1976 = pn_get(pv_ats, pn_int(0LL)); PVal _r1976 = pn_str("string"); pn_bool(pn_eq(_l1976, _r1976)); })) : _a1974; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1977 = pv_name; PVal _r1977 = pn_str("abs"); pn_bool(pn_eq(_l1977, _r1977)); }))) {
      if (pn_truthy(({ PVal _a1978 = ({ PVal _l1979 = pn_len(pv_ats); PVal _r1979 = pn_int(1LL); pn_bool(pn_eq(_l1979, _r1979)); }); pn_truthy(_a1978) ? (({ PVal _o1980 = ({ PVal _l1981 = pn_get(pv_ats, pn_int(0LL)); PVal _r1981 = pn_str("int"); pn_bool(pn_eq(_l1981, _r1981)); }); pn_truthy(_o1980) ? _o1980 : (({ PVal _l1982 = pn_get(pv_ats, pn_int(0LL)); PVal _r1982 = pn_str("float"); pn_bool(pn_eq(_l1982, _r1982)); })); })) : _a1978; }))) {
        { PVal _rv = pn_get(pv_ats, pn_int(0LL)); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1983 = ({ PVal _o1984 = ({ PVal _o1985 = ({ PVal _o1986 = ({ PVal _o1987 = ({ PVal _o1988 = ({ PVal _o1989 = ({ PVal _o1990 = ({ PVal _l1991 = pv_name; PVal _r1991 = pn_str("sqrt"); pn_bool(pn_eq(_l1991, _r1991)); }); pn_truthy(_o1990) ? _o1990 : (({ PVal _l1992 = pv_name; PVal _r1992 = pn_str("sin"); pn_bool(pn_eq(_l1992, _r1992)); })); }); pn_truthy(_o1989) ? _o1989 : (({ PVal _l1993 = pv_name; PVal _r1993 = pn_str("cos"); pn_bool(pn_eq(_l1993, _r1993)); })); }); pn_truthy(_o1988) ? _o1988 : (({ PVal _l1994 = pv_name; PVal _r1994 = pn_str("tan"); pn_bool(pn_eq(_l1994, _r1994)); })); }); pn_truthy(_o1987) ? _o1987 : (({ PVal _l1995 = pv_name; PVal _r1995 = pn_str("asin"); pn_bool(pn_eq(_l1995, _r1995)); })); }); pn_truthy(_o1986) ? _o1986 : (({ PVal _l1996 = pv_name; PVal _r1996 = pn_str("acos"); pn_bool(pn_eq(_l1996, _r1996)); })); }); pn_truthy(_o1985) ? _o1985 : (({ PVal _l1997 = pv_name; PVal _r1997 = pn_str("atan"); pn_bool(pn_eq(_l1997, _r1997)); })); }); pn_truthy(_o1984) ? _o1984 : (({ PVal _l1998 = pv_name; PVal _r1998 = pn_str("exp"); pn_bool(pn_eq(_l1998, _r1998)); })); }); pn_truthy(_o1983) ? _o1983 : (({ PVal _l1999 = pv_name; PVal _r1999 = pn_str("log"); pn_bool(pn_eq(_l1999, _r1999)); })); }))) {
      if (pn_truthy(({ PVal _a2000 = ({ PVal _l2001 = pn_len(pv_ats); PVal _r2001 = pn_int(1LL); pn_bool(pn_eq(_l2001, _r2001)); }); pn_truthy(_a2000) ? (pf_m7_fast_num(pn_get(pv_ats, pn_int(0LL)))) : _a2000; }))) {
        { PVal _rv = pn_str("float"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _o2002 = ({ PVal _o2003 = ({ PVal _l2004 = pv_name; PVal _r2004 = pn_str("floor"); pn_bool(pn_eq(_l2004, _r2004)); }); pn_truthy(_o2003) ? _o2003 : (({ PVal _l2005 = pv_name; PVal _r2005 = pn_str("ceil"); pn_bool(pn_eq(_l2005, _r2005)); })); }); pn_truthy(_o2002) ? _o2002 : (({ PVal _l2006 = pv_name; PVal _r2006 = pn_str("round"); pn_bool(pn_eq(_l2006, _r2006)); })); }))) {
      if (pn_truthy(({ PVal _a2007 = ({ PVal _l2008 = pn_len(pv_ats); PVal _r2008 = pn_int(1LL); pn_bool(pn_eq(_l2008, _r2008)); }); pn_truthy(_a2007) ? (pf_m7_fast_num(pn_get(pv_ats, pn_int(0LL)))) : _a2007; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _o2009 = ({ PVal _l2010 = pv_name; PVal _r2010 = pn_str("atan2"); pn_bool(pn_eq(_l2010, _r2010)); }); pn_truthy(_o2009) ? _o2009 : (({ PVal _l2011 = pv_name; PVal _r2011 = pn_str("pow"); pn_bool(pn_eq(_l2011, _r2011)); })); }))) {
      if (pn_truthy(({ PVal _a2012 = ({ PVal _a2013 = ({ PVal _l2014 = pn_len(pv_ats); PVal _r2014 = pn_int(2LL); pn_bool(pn_eq(_l2014, _r2014)); }); pn_truthy(_a2013) ? (pf_m7_fast_num(pn_get(pv_ats, pn_int(0LL)))) : _a2013; }); pn_truthy(_a2012) ? (pf_m7_fast_num(pn_get(pv_ats, pn_int(1LL)))) : _a2012; }))) {
        { PVal _rv = pn_str("float"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _l2015 = pv_name; PVal _r2015 = pn_str("int"); pn_bool(pn_eq(_l2015, _r2015)); }))) {
      if (pn_truthy(({ PVal _a2016 = ({ PVal _l2017 = pn_len(pv_ats); PVal _r2017 = pn_int(1LL); pn_bool(pn_eq(_l2017, _r2017)); }); pn_truthy(_a2016) ? (({ PVal _o2018 = ({ PVal _o2019 = ({ PVal _l2020 = pn_get(pv_ats, pn_int(0LL)); PVal _r2020 = pn_str("int"); pn_bool(pn_eq(_l2020, _r2020)); }); pn_truthy(_o2019) ? _o2019 : (({ PVal _l2021 = pn_get(pv_ats, pn_int(0LL)); PVal _r2021 = pn_str("float"); pn_bool(pn_eq(_l2021, _r2021)); })); }); pn_truthy(_o2018) ? _o2018 : (({ PVal _l2022 = pn_get(pv_ats, pn_int(0LL)); PVal _r2022 = pn_str("bool"); pn_bool(pn_eq(_l2022, _r2022)); })); })) : _a2016; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(({ PVal _l2023 = pv_name; PVal _r2023 = pn_str("float"); pn_bool(pn_eq(_l2023, _r2023)); }))) {
      if (pn_truthy(({ PVal _a2024 = ({ PVal _l2025 = pn_len(pv_ats); PVal _r2025 = pn_int(1LL); pn_bool(pn_eq(_l2025, _r2025)); }); pn_truthy(_a2024) ? (({ PVal _o2026 = ({ PVal _o2027 = ({ PVal _l2028 = pn_get(pv_ats, pn_int(0LL)); PVal _r2028 = pn_str("int"); pn_bool(pn_eq(_l2028, _r2028)); }); pn_truthy(_o2027) ? _o2027 : (({ PVal _l2029 = pn_get(pv_ats, pn_int(0LL)); PVal _r2029 = pn_str("float"); pn_bool(pn_eq(_l2029, _r2029)); })); }); pn_truthy(_o2026) ? _o2026 : (({ PVal _l2030 = pn_get(pv_ats, pn_int(0LL)); PVal _r2030 = pn_str("bool"); pn_bool(pn_eq(_l2030, _r2030)); })); })) : _a2024; }))) {
        { PVal _rv = pn_str("float"); return _rv; }
      }
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    if (pn_truthy(pn_bool(!pn_truthy(pn_dict_has(pn_get(pv_st, pn_str("fns")), pv_name))))) {
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    PVal pv_fdef = pn_get(pn_get(pv_st, pn_str("fns")), pv_name);
    PVal pv_params = pn_get(pv_fdef, pn_str("params"));
    if (pn_truthy(({ PVal _l2031 = pn_len(pv_params); PVal _r2031 = pn_len(pv_ats); pn_bool(!pn_eq(_l2031, _r2031)); }))) {
      { PVal _rv = pn_str("bad"); return _rv; }
    }
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l2032 = pv_j; PVal _r2032 = pn_len(pv_params); pn_bool(pn_cmp(_l2032, _r2032) < 0); }))) {
      if (pn_truthy(({ PVal _l2033 = pn_get(pn_get(pv_params, pv_j), pn_str("ty")); PVal _r2033 = pn_get(pv_ats, pv_j); pn_bool(!pn_eq(_l2033, _r2033)); }))) {
        { PVal _rv = pn_str("bad"); return _rv; }
      }
      pv_j = ({ PVal _l2034 = pv_j; PVal _r2034 = pn_int(1LL); pn_add(_l2034, _r2034); });
    }
    { PVal _rv = pn_get(pv_fdef, pn_str("ret")); return _rv; }
  }
  { PVal _rv = pn_str("bad"); return _rv; }
  return pn_null();
}

static PVal pf_m7_fast_block(PVal pv_st, PVal pv_stmts) {
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2035 = pv_i; PVal _r2035 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2035, _r2035) < 0); }))) {
    if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_stmt(pv_st, pn_get(pv_stmts, pv_i)))))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    pv_i = ({ PVal _l2036 = pv_i; PVal _r2036 = pn_int(1LL); pn_add(_l2036, _r2036); });
  }
  { PVal _rv = pn_bool(1); return _rv; }
  return pn_null();
}

static PVal pf_m7_fast_stmt(PVal pv_st, PVal pv_s) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l2037 = pv_k; PVal _r2037 = pn_str("Let"); pn_bool(pn_eq(_l2037, _r2037)); }))) {
    PVal pv_ty = pn_get(pv_s, pn_str("ty"));
    PVal pv_vt = pf_m7_fast_expr(pv_st, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _o2038 = ({ PVal _l2039 = pv_vt; PVal _r2039 = pn_str("bad"); pn_bool(pn_eq(_l2039, _r2039)); }); pn_truthy(_o2038) ? _o2038 : (({ PVal _l2040 = pv_vt; PVal _r2040 = pn_str("void"); pn_bool(pn_eq(_l2040, _r2040)); })); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    if (pn_truthy(({ PVal _l2041 = pv_ty; PVal _r2041 = pn_str(""); pn_bool(pn_eq(_l2041, _r2041)); }))) {
      pn_set(pn_get(pv_st, pn_str("vars")), pn_get(pv_s, pn_str("name")), pv_vt);
      { PVal _rv = pn_bool(1); return _rv; }
    }
    if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_scalar(pv_ty))))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    if (pn_truthy(({ PVal _l2042 = pv_ty; PVal _r2042 = pv_vt; pn_bool(!pn_eq(_l2042, _r2042)); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    pn_set(pn_get(pv_st, pn_str("vars")), pn_get(pv_s, pn_str("name")), pv_ty);
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l2043 = pv_k; PVal _r2043 = pn_str("Assign"); pn_bool(pn_eq(_l2043, _r2043)); }))) {
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    if (pn_truthy(({ PVal _l2044 = pn_get(pv_tgt, pn_str("k")); PVal _r2044 = pn_str("Ident"); pn_bool(!pn_eq(_l2044, _r2044)); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    if (pn_truthy(pn_bool(!pn_truthy(pn_dict_has(pn_get(pv_st, pn_str("vars")), pn_get(pv_tgt, pn_str("name"))))))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    PVal pv_tt = pn_get(pn_get(pv_st, pn_str("vars")), pn_get(pv_tgt, pn_str("name")));
    PVal pv_vt = pf_m7_fast_expr(pv_st, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _o2045 = ({ PVal _l2046 = pv_vt; PVal _r2046 = pn_str("bad"); pn_bool(pn_eq(_l2046, _r2046)); }); pn_truthy(_o2045) ? _o2045 : (({ PVal _l2047 = pv_vt; PVal _r2047 = pn_str("void"); pn_bool(pn_eq(_l2047, _r2047)); })); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    PVal pv_op = pn_get(pv_s, pn_str("op"));
    if (pn_truthy(({ PVal _l2048 = pv_op; PVal _r2048 = pn_str("="); pn_bool(pn_eq(_l2048, _r2048)); }))) {
      { PVal _rv = ({ PVal _l2049 = pv_tt; PVal _r2049 = pv_vt; pn_bool(pn_eq(_l2049, _r2049)); }); return _rv; }
    }
    if (pn_truthy(({ PVal _o2050 = pn_bool(!pn_truthy(pf_m7_fast_num(pv_tt))); pn_truthy(_o2050) ? _o2050 : (pn_bool(!pn_truthy(pf_m7_fast_num(pv_vt)))); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    { PVal _rv = ({ PVal _o2051 = ({ PVal _o2052 = ({ PVal _o2053 = ({ PVal _l2054 = pv_op; PVal _r2054 = pn_str("+="); pn_bool(pn_eq(_l2054, _r2054)); }); pn_truthy(_o2053) ? _o2053 : (({ PVal _l2055 = pv_op; PVal _r2055 = pn_str("-="); pn_bool(pn_eq(_l2055, _r2055)); })); }); pn_truthy(_o2052) ? _o2052 : (({ PVal _l2056 = pv_op; PVal _r2056 = pn_str("*="); pn_bool(pn_eq(_l2056, _r2056)); })); }); pn_truthy(_o2051) ? _o2051 : (({ PVal _l2057 = pv_op; PVal _r2057 = pn_str("/="); pn_bool(pn_eq(_l2057, _r2057)); })); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2058 = pv_k; PVal _r2058 = pn_str("Return"); pn_bool(pn_eq(_l2058, _r2058)); }))) {
    if (pn_truthy(({ PVal _l2059 = pn_get(pv_st, pn_str("ret")); PVal _r2059 = pn_str(""); pn_bool(pn_eq(_l2059, _r2059)); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    if (pn_truthy(({ PVal _l2060 = pn_get(pv_s, pn_str("val")); PVal _r2060 = pn_null(); pn_bool(pn_eq(_l2060, _r2060)); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    PVal pv_vt = pf_m7_fast_expr(pv_st, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _o2061 = ({ PVal _l2062 = pv_vt; PVal _r2062 = pn_str("bad"); pn_bool(pn_eq(_l2062, _r2062)); }); pn_truthy(_o2061) ? _o2061 : (({ PVal _l2063 = pv_vt; PVal _r2063 = pn_str("void"); pn_bool(pn_eq(_l2063, _r2063)); })); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    { PVal _rv = ({ PVal _l2064 = pv_vt; PVal _r2064 = pn_get(pv_st, pn_str("ret")); pn_bool(pn_eq(_l2064, _r2064)); }); return _rv; }
  }
  if (pn_truthy(({ PVal _o2065 = ({ PVal _l2066 = pv_k; PVal _r2066 = pn_str("Break"); pn_bool(pn_eq(_l2066, _r2066)); }); pn_truthy(_o2065) ? _o2065 : (({ PVal _l2067 = pv_k; PVal _r2067 = pn_str("Continue"); pn_bool(pn_eq(_l2067, _r2067)); })); }))) {
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l2068 = pv_k; PVal _r2068 = pn_str("Assert"); pn_bool(pn_eq(_l2068, _r2068)); }))) {
    PVal pv_vt = pf_m7_fast_expr(pv_st, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _o2069 = ({ PVal _o2070 = ({ PVal _l2071 = pv_vt; PVal _r2071 = pn_str("bad"); pn_bool(pn_eq(_l2071, _r2071)); }); pn_truthy(_o2070) ? _o2070 : (({ PVal _l2072 = pv_vt; PVal _r2072 = pn_str("void"); pn_bool(pn_eq(_l2072, _r2072)); })); }); pn_truthy(_o2069) ? _o2069 : (({ PVal _l2073 = pv_vt; PVal _r2073 = pn_str("string"); pn_bool(pn_eq(_l2073, _r2073)); })); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l2074 = pv_k; PVal _r2074 = pn_str("If"); pn_bool(pn_eq(_l2074, _r2074)); }))) {
    PVal pv_ct = pf_m7_fast_expr(pv_st, pn_get(pv_s, pn_str("cond")));
    if (pn_truthy(({ PVal _o2075 = ({ PVal _o2076 = ({ PVal _l2077 = pv_ct; PVal _r2077 = pn_str("bad"); pn_bool(pn_eq(_l2077, _r2077)); }); pn_truthy(_o2076) ? _o2076 : (({ PVal _l2078 = pv_ct; PVal _r2078 = pn_str("void"); pn_bool(pn_eq(_l2078, _r2078)); })); }); pn_truthy(_o2075) ? _o2075 : (({ PVal _l2079 = pv_ct; PVal _r2079 = pn_str("string"); pn_bool(pn_eq(_l2079, _r2079)); })); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    PVal pv_saved = pf_m7_fast_copy(pn_get(pv_st, pn_str("vars")));
    if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_block(pv_st, pn_get(pv_s, pn_str("then"))))))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    pn_set(pv_st, pn_str("vars"), pv_saved);
    if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_block(pv_st, pn_get(pv_s, pn_str("else"))))))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    pn_set(pv_st, pn_str("vars"), pv_saved);
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l2080 = pv_k; PVal _r2080 = pn_str("While"); pn_bool(pn_eq(_l2080, _r2080)); }))) {
    PVal pv_ct = pf_m7_fast_expr(pv_st, pn_get(pv_s, pn_str("cond")));
    if (pn_truthy(({ PVal _o2081 = ({ PVal _o2082 = ({ PVal _l2083 = pv_ct; PVal _r2083 = pn_str("bad"); pn_bool(pn_eq(_l2083, _r2083)); }); pn_truthy(_o2082) ? _o2082 : (({ PVal _l2084 = pv_ct; PVal _r2084 = pn_str("void"); pn_bool(pn_eq(_l2084, _r2084)); })); }); pn_truthy(_o2081) ? _o2081 : (({ PVal _l2085 = pv_ct; PVal _r2085 = pn_str("string"); pn_bool(pn_eq(_l2085, _r2085)); })); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    PVal pv_saved = pf_m7_fast_copy(pn_get(pv_st, pn_str("vars")));
    if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_block(pv_st, pn_get(pv_s, pn_str("body"))))))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    pn_set(pv_st, pn_str("vars"), pv_saved);
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l2086 = pv_k; PVal _r2086 = pn_str("For"); pn_bool(pn_eq(_l2086, _r2086)); }))) {
    PVal pv_it = pn_get(pv_s, pn_str("iter"));
    if (pn_truthy(({ PVal _l2087 = pn_get(pv_it, pn_str("k")); PVal _r2087 = pn_str("Call"); pn_bool(!pn_eq(_l2087, _r2087)); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    if (pn_truthy(({ PVal _o2088 = ({ PVal _l2089 = pn_get(pn_get(pv_it, pn_str("callee")), pn_str("k")); PVal _r2089 = pn_str("Ident"); pn_bool(!pn_eq(_l2089, _r2089)); }); pn_truthy(_o2088) ? _o2088 : (({ PVal _l2090 = pn_get(pn_get(pv_it, pn_str("callee")), pn_str("name")); PVal _r2090 = pn_str("range"); pn_bool(!pn_eq(_l2090, _r2090)); })); }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    PVal pv_ia = pn_get(pv_it, pn_str("args"));
    if (pn_truthy(({ PVal _a2091 = ({ PVal _l2092 = pn_len(pv_ia); PVal _r2092 = pn_int(1LL); pn_bool(!pn_eq(_l2092, _r2092)); }); pn_truthy(_a2091) ? (({ PVal _l2093 = pn_len(pv_ia); PVal _r2093 = pn_int(2LL); pn_bool(!pn_eq(_l2093, _r2093)); })) : _a2091; }))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    PVal pv_saved = pf_m7_fast_copy(pn_get(pv_st, pn_str("vars")));
    PVal pv_q = pn_int(0LL);
    while (pn_truthy(({ PVal _l2094 = pv_q; PVal _r2094 = pn_len(pv_ia); pn_bool(pn_cmp(_l2094, _r2094) < 0); }))) {
      if (pn_truthy(({ PVal _l2095 = pf_m7_fast_expr(pv_st, pn_get(pv_ia, pv_q)); PVal _r2095 = pn_str("int"); pn_bool(!pn_eq(_l2095, _r2095)); }))) {
        { PVal _rv = pn_bool(0); return _rv; }
      }
      pv_q = ({ PVal _l2096 = pv_q; PVal _r2096 = pn_int(1LL); pn_add(_l2096, _r2096); });
    }
    pn_set(pn_get(pv_st, pn_str("vars")), pn_get(pv_s, pn_str("var")), pn_str("int"));
    if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_block(pv_st, pn_get(pv_s, pn_str("body"))))))) {
      { PVal _rv = pn_bool(0); return _rv; }
    }
    pn_set(pv_st, pn_str("vars"), pv_saved);
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l2097 = pv_k; PVal _r2097 = pn_str("ExprStmt"); pn_bool(pn_eq(_l2097, _r2097)); }))) {
    PVal pv_vt = pf_m7_fast_expr(pv_st, pn_get(pv_s, pn_str("expr")));
    { PVal _rv = ({ PVal _l2098 = pv_vt; PVal _r2098 = pn_str("bad"); pn_bool(!pn_eq(_l2098, _r2098)); }); return _rv; }
  }
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_m7_can_emit_fast(PVal pv_prog) {
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_fns = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2099 = pv_i; PVal _r2099 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2099, _r2099) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l2100 = pn_get(pv_s, pn_str("k")); PVal _r2100 = pn_str("Fn"); pn_bool(pn_eq(_l2100, _r2100)); }))) {
      if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_scalar(pn_get(pv_s, pn_str("ret"))))))) {
        { PVal _rv = pn_bool(0); return _rv; }
      }
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l2101 = pv_j; PVal _r2101 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l2101, _r2101) < 0); }))) {
        if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_scalar(pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_j), pn_str("ty"))))))) {
          { PVal _rv = pn_bool(0); return _rv; }
        }
        pv_j = ({ PVal _l2102 = pv_j; PVal _r2102 = pn_int(1LL); pn_add(_l2102, _r2102); });
      }
      pn_set(pv_fns, pn_get(pv_s, pn_str("name")), pv_s);
    } else {
      if (pn_truthy(({ PVal _o2103 = ({ PVal _l2104 = pn_get(pv_s, pn_str("k")); PVal _r2104 = pn_str("Struct"); pn_bool(pn_eq(_l2104, _r2104)); }); pn_truthy(_o2103) ? _o2103 : (({ PVal _l2105 = pn_get(pv_s, pn_str("k")); PVal _r2105 = pn_str("Import"); pn_bool(pn_eq(_l2105, _r2105)); })); }))) {
        { PVal _rv = pn_bool(0); return _rv; }
      }
    }
    pv_i = ({ PVal _l2106 = pv_i; PVal _r2106 = pn_int(1LL); pn_add(_l2106, _r2106); });
  }
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2107 = pv_i; PVal _r2107 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2107, _r2107) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l2108 = pn_get(pv_s, pn_str("k")); PVal _r2108 = pn_str("Fn"); pn_bool(pn_eq(_l2108, _r2108)); }))) {
      PVal pv_vars = pn_dict_new();
      PVal pv_p = pn_int(0LL);
      while (pn_truthy(({ PVal _l2109 = pv_p; PVal _r2109 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l2109, _r2109) < 0); }))) {
        pn_set(pv_vars, pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_p), pn_str("name")), pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_p), pn_str("ty")));
        pv_p = ({ PVal _l2110 = pv_p; PVal _r2110 = pn_int(1LL); pn_add(_l2110, _r2110); });
      }
      PVal pv_st = ({ PVal _d2111 = pn_dict_new(); pn_dict_set(_d2111, pn_str("vars"), pv_vars); pn_dict_set(_d2111, pn_str("fns"), pv_fns); pn_dict_set(_d2111, pn_str("ret"), pn_get(pv_s, pn_str("ret"))); _d2111; });
      if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_block(pv_st, pn_get(pv_s, pn_str("body"))))))) {
        { PVal _rv = pn_bool(0); return _rv; }
      }
    }
    pv_i = ({ PVal _l2112 = pv_i; PVal _r2112 = pn_int(1LL); pn_add(_l2112, _r2112); });
  }
  PVal pv_top = ({ PVal _d2113 = pn_dict_new(); pn_dict_set(_d2113, pn_str("vars"), pn_dict_new()); pn_dict_set(_d2113, pn_str("fns"), pv_fns); pn_dict_set(_d2113, pn_str("ret"), pn_str("")); _d2113; });
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2114 = pv_i; PVal _r2114 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2114, _r2114) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l2115 = pn_get(pv_s, pn_str("k")); PVal _r2115 = pn_str("Fn"); pn_bool(!pn_eq(_l2115, _r2115)); }))) {
      if (pn_truthy(pn_bool(!pn_truthy(pf_m7_fast_stmt(pv_top, pv_s))))) {
        { PVal _rv = pn_bool(0); return _rv; }
      }
    }
    pv_i = ({ PVal _l2116 = pv_i; PVal _r2116 = pn_int(1LL); pn_add(_l2116, _r2116); });
  }
  { PVal _rv = pn_bool(1); return _rv; }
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
  (void)(pn_list_push(pv_c, pn_str("static PVal pn_slice(PVal obj, PVal start, PVal end) {\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (obj.tag == PN_LIST) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t n = obj.u.l->len;\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t st = (start.tag == PN_NULL) ? 0 : start.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t en = (end.tag == PN_NULL) ? n : end.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (st < 0) st += n; if (en < 0) en += n;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (st < 0) st = 0; else if (st > n) st = n;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (en < 0) en = 0; else if (en > n) en = n;\n")));
  (void)(pn_list_push(pv_c, pn_str("    PVal out = pn_list_new_cap(en > st ? en - st : 8);\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (en > st) { memcpy(out.u.l->items, obj.u.l->items + st, sizeof(PVal) * (size_t)(en - st)); out.u.l->len = en - st; }\n")));
  (void)(pn_list_push(pv_c, pn_str("    return out;\n")));
  (void)(pn_list_push(pv_c, pn_str("  }\n")));
  (void)(pn_list_push(pv_c, pn_str("  if (obj.tag == PN_STR) {\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t n = (int64_t)pn_utf8_len(obj.u.s->data, obj.u.s->len);\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t st = (start.tag == PN_NULL) ? 0 : start.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("    int64_t en = (end.tag == PN_NULL) ? n : end.u.i;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (st < 0) st += n; if (en < 0) en += n;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (st < 0) st = 0; else if (st > n) st = n;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (en < 0) en = 0; else if (en > n) en = n;\n")));
  (void)(pn_list_push(pv_c, pn_str("    if (en <= st) return pn_str_n(\"\", 0);\n")));
  (void)(pn_list_push(pv_c, pn_str("    size_t b0 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, st);\n")));
  (void)(pn_list_push(pv_c, pn_str("    size_t b1 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, en);\n")));
  (void)(pn_list_push(pv_c, pn_str("    return pn_str_n(obj.u.s->data + b0, b1 - b0);\n")));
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
  { PVal _rv = pn_join(pv_c, pn_str("")); return _rv; }
  return pn_null();
}

static PVal pf_m8_c_str_escape(PVal pv_text) {
  PVal pv_raw = pn_utf8_bytes(pv_text);
  PVal pv_parts = pn_list_new();
  PVal pv_i = pn_int(0LL);
  PVal pv_n = pn_len(pv_raw);
  PVal pv_run_start = pn_int(0LL);
  while (pn_truthy(({ PVal _l2117 = pv_i; PVal _r2117 = pv_n; pn_bool(pn_cmp(_l2117, _r2117) < 0); }))) {
    PVal pv_b = pn_get(pv_raw, pv_i);
    PVal pv_esc = pn_str("");
    if (pn_truthy(({ PVal _l2118 = pv_b; PVal _r2118 = pn_int(92LL); pn_bool(pn_eq(_l2118, _r2118)); }))) {
      pv_esc = pn_str("\\\\");
    } else {
      if (pn_truthy(({ PVal _l2119 = pv_b; PVal _r2119 = pn_int(34LL); pn_bool(pn_eq(_l2119, _r2119)); }))) {
        pv_esc = pn_str("\\\"");
      } else {
        if (pn_truthy(({ PVal _l2120 = pv_b; PVal _r2120 = pn_int(10LL); pn_bool(pn_eq(_l2120, _r2120)); }))) {
          pv_esc = pn_str("\\n");
        } else {
          if (pn_truthy(({ PVal _l2121 = pv_b; PVal _r2121 = pn_int(13LL); pn_bool(pn_eq(_l2121, _r2121)); }))) {
            pv_esc = pn_str("\\r");
          } else {
            if (pn_truthy(({ PVal _l2122 = pv_b; PVal _r2122 = pn_int(9LL); pn_bool(pn_eq(_l2122, _r2122)); }))) {
              pv_esc = pn_str("\\t");
            } else {
              if (pn_truthy(({ PVal _l2123 = pv_b; PVal _r2123 = pn_int(0LL); pn_bool(pn_eq(_l2123, _r2123)); }))) {
                pv_esc = pn_str("\\0");
              } else {
                if (pn_truthy(({ PVal _o2124 = ({ PVal _l2125 = pv_b; PVal _r2125 = pn_int(32LL); pn_bool(pn_cmp(_l2125, _r2125) < 0); }); pn_truthy(_o2124) ? _o2124 : (({ PVal _l2126 = pv_b; PVal _r2126 = pn_int(126LL); pn_bool(pn_cmp(_l2126, _r2126) > 0); })); }))) {
                  PVal pv_hex = pn_str("0123456789abcdef");
                  pv_esc = ({ PVal _l2127 = ({ PVal _l2128 = pn_str("\\x"); PVal _r2128 = pn_get(pv_hex, ({ PVal _l2129 = pv_b; PVal _r2129 = pn_int(16LL); pn_fdiv(_l2129, _r2129); })); pn_add(_l2128, _r2128); }); PVal _r2127 = pn_get(pv_hex, ({ PVal _l2130 = pv_b; PVal _r2130 = pn_int(16LL); pn_mod(_l2130, _r2130); })); pn_add(_l2127, _r2127); });
                }
              }
            }
          }
        }
      }
    }
    if (pn_truthy(({ PVal _l2131 = pn_len(pv_esc); PVal _r2131 = pn_int(0LL); pn_bool(pn_cmp(_l2131, _r2131) > 0); }))) {
      if (pn_truthy(({ PVal _l2132 = pv_i; PVal _r2132 = pv_run_start; pn_bool(pn_cmp(_l2132, _r2132) > 0); }))) {
        (void)(pn_list_push(pv_parts, pn_utf8_string(pn_slice(pv_raw, pv_run_start, pv_i))));
      }
      (void)(pn_list_push(pv_parts, pv_esc));
      pv_run_start = ({ PVal _l2133 = pv_i; PVal _r2133 = pn_int(1LL); pn_add(_l2133, _r2133); });
    }
    pv_i = ({ PVal _l2134 = pv_i; PVal _r2134 = pn_int(1LL); pn_add(_l2134, _r2134); });
  }
  if (pn_truthy(({ PVal _l2135 = pv_run_start; PVal _r2135 = pn_int(0LL); pn_bool(pn_eq(_l2135, _r2135)); }))) {
    { PVal _rv = pv_text; return _rv; }
  }
  if (pn_truthy(({ PVal _l2136 = pv_n; PVal _r2136 = pv_run_start; pn_bool(pn_cmp(_l2136, _r2136) > 0); }))) {
    (void)(pn_list_push(pv_parts, pn_utf8_string(pn_slice(pv_raw, pv_run_start, pv_n))));
  }
  { PVal _rv = pn_join(pv_parts, pn_str("")); return _rv; }
  return pn_null();
}

static PVal pf_m8_c_var(PVal pv_name) {
  { PVal _rv = ({ PVal _l2137 = pn_str("pv_"); PVal _r2137 = pv_name; pn_add(_l2137, _r2137); }); return _rv; }
  return pn_null();
}

static PVal pf_m8_c_fn(PVal pv_name) {
  { PVal _rv = ({ PVal _l2138 = pn_str("pf_"); PVal _r2138 = pv_name; pn_add(_l2138, _r2138); }); return _rv; }
  return pn_null();
}

static PVal pf_m8_next_tmp(PVal pv_state) {
  PVal pv_id = pn_get(pv_state, pn_str("tmp"));
  pn_set(pv_state, pn_str("tmp"), ({ PVal _l2139 = pv_id; PVal _r2139 = pn_int(1LL); pn_add(_l2139, _r2139); }));
  { PVal _rv = pn_to_str(pv_id); return _rv; }
  return pn_null();
}

static PVal pf_m8_dirname_simple(PVal pv_path) {
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  if (pn_truthy(({ PVal _l2140 = pn_len(pv_parts); PVal _r2140 = pn_int(1LL); pn_bool(pn_cmp(_l2140, _r2140) <= 0); }))) {
    { PVal _rv = pn_str("."); return _rv; }
  }
  (void)(pn_list_pop(pv_parts));
  PVal pv_joined = pn_join(pv_parts, pn_str("/"));
  if (pn_truthy(({ PVal _l2141 = pn_len(pv_joined); PVal _r2141 = pn_int(0LL); pn_bool(pn_eq(_l2141, _r2141)); }))) {
    { PVal _rv = pn_str("/"); return _rv; }
  }
  { PVal _rv = pv_joined; return _rv; }
  return pn_null();
}

static PVal pf_m8_normalize_path(PVal pv_path) {
  PVal pv_absolute = pn_starts_with(pv_path, pn_str("/"));
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  PVal pv_stack = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2142 = pv_i; PVal _r2142 = pn_len(pv_parts); pn_bool(pn_cmp(_l2142, _r2142) < 0); }))) {
    PVal pv_p = pn_get(pv_parts, pv_i);
    if (pn_truthy(({ PVal _o2143 = ({ PVal _l2144 = pv_p; PVal _r2144 = pn_str(""); pn_bool(pn_eq(_l2144, _r2144)); }); pn_truthy(_o2143) ? _o2143 : (({ PVal _l2145 = pv_p; PVal _r2145 = pn_str("."); pn_bool(pn_eq(_l2145, _r2145)); })); }))) {
      pv_i = ({ PVal _l2146 = pv_i; PVal _r2146 = pn_int(1LL); pn_add(_l2146, _r2146); });
      continue;
    }
    if (pn_truthy(({ PVal _l2147 = pv_p; PVal _r2147 = pn_str(".."); pn_bool(pn_eq(_l2147, _r2147)); }))) {
      if (pn_truthy(({ PVal _a2148 = ({ PVal _l2149 = pn_len(pv_stack); PVal _r2149 = pn_int(0LL); pn_bool(pn_cmp(_l2149, _r2149) > 0); }); pn_truthy(_a2148) ? (({ PVal _l2150 = pn_get(pv_stack, ({ PVal _l2151 = pn_len(pv_stack); PVal _r2151 = pn_int(1LL); pn_sub(_l2151, _r2151); })); PVal _r2150 = pn_str(".."); pn_bool(!pn_eq(_l2150, _r2150)); })) : _a2148; }))) {
        (void)(pn_list_pop(pv_stack));
      } else {
        if (pn_truthy(pn_bool(!pn_truthy(pv_absolute)))) {
          (void)(pn_list_push(pv_stack, pn_str("..")));
        }
      }
    } else {
      (void)(pn_list_push(pv_stack, pv_p));
    }
    pv_i = ({ PVal _l2152 = pv_i; PVal _r2152 = pn_int(1LL); pn_add(_l2152, _r2152); });
  }
  PVal pv_out = pn_join(pv_stack, pn_str("/"));
  if (pn_truthy(pv_absolute)) {
    { PVal _rv = ({ PVal _l2153 = pn_str("/"); PVal _r2153 = pv_out; pn_add(_l2153, _r2153); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2154 = pn_len(pv_out); PVal _r2154 = pn_int(0LL); pn_bool(pn_eq(_l2154, _r2154)); }))) {
    { PVal _rv = pn_str("."); return _rv; }
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_m8_resolve_module(PVal pv_base_file, PVal pv_imp_path) {
  PVal pv_target = pv_imp_path;
  if (pn_truthy(pn_bool(!pn_truthy(pn_starts_with(pv_target, pn_str("/")))))) {
    pv_target = ({ PVal _l2155 = ({ PVal _l2156 = pf_m8_dirname_simple(pv_base_file); PVal _r2156 = pn_str("/"); pn_add(_l2156, _r2156); }); PVal _r2155 = pv_target; pn_add(_l2155, _r2155); });
  }
  if (pn_truthy(pn_bool(!pn_truthy(pn_ends_with(pv_target, pn_str(".pn")))))) {
    pv_target = ({ PVal _l2157 = pv_target; PVal _r2157 = pn_str(".pn"); pn_add(_l2157, _r2157); });
  }
  { PVal _rv = pf_m8_normalize_path(pv_target); return _rv; }
  return pn_null();
}

static PVal pf_m8_collect_modules(PVal pv_file_path, PVal pv_visited, PVal pv_mod_exports, PVal pv_mod_counter, PVal pv_fn_nodes, PVal pv_main_stmts, PVal pv_is_entry) {
  PVal pv_norm = pf_m8_normalize_path(pv_file_path);
  if (pn_truthy(pn_dict_has(pv_visited, pv_norm))) {
    return pn_null();
  }
  pn_set(pv_visited, pv_norm, pn_bool(1));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_norm))))) {
    (void)(pn_print((PVal[]){({ PVal _l2158 = pn_str("error: imported module not found: "); PVal _r2158 = pv_norm; pn_add(_l2158, _r2158); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  PVal pv_src = pn_read_file(pv_norm);
  PVal pv_ctx = pf_m1_make_context(pv_norm, pv_src);
  PVal pv_toks = pf_m2_tokenize(pv_ctx);
  PVal pv_prog = pf_m4_parse(pv_ctx, pv_toks);
  if (pn_truthy(({ PVal _l2159 = pn_get(pv_ctx, pn_str("errors")); PVal _r2159 = pn_int(0LL); pn_bool(pn_cmp(_l2159, _r2159) > 0); }))) {
    (void)(pn_print((PVal[]){pf_m1_format_human(pv_ctx)}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  PVal pv_prefix = pn_str("");
  if (pn_truthy(pn_bool(!pn_truthy(pv_is_entry)))) {
    PVal pv_mid = pn_get(pv_mod_counter, pn_str("n"));
    pn_set(pv_mod_counter, pn_str("n"), ({ PVal _l2160 = pv_mid; PVal _r2160 = pn_int(1LL); pn_add(_l2160, _r2160); }));
    pv_prefix = ({ PVal _l2161 = ({ PVal _l2162 = pn_str("m"); PVal _r2162 = pn_to_str(pv_mid); pn_add(_l2162, _r2162); }); PVal _r2161 = pn_str("_"); pn_add(_l2161, _r2161); });
  }
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2163 = pv_i; PVal _r2163 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2163, _r2163) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _a2164 = ({ PVal _a2165 = ({ PVal _l2166 = pn_get(pv_s, pn_str("k")); PVal _r2166 = pn_str("Import"); pn_bool(pn_eq(_l2166, _r2166)); }); pn_truthy(_a2165) ? (pn_dict_has(pv_s, pn_str("path"))) : _a2165; }); pn_truthy(_a2164) ? (({ PVal _l2167 = pn_len(pn_get(pv_s, pn_str("path"))); PVal _r2167 = pn_int(0LL); pn_bool(pn_cmp(_l2167, _r2167) > 0); })) : _a2164; }))) {
      PVal pv_dep = pf_m8_resolve_module(pv_norm, pn_get(pv_s, pn_str("path")));
      (void)(pf_m8_collect_modules(pv_dep, pv_visited, pv_mod_exports, pv_mod_counter, pv_fn_nodes, pv_main_stmts, pn_bool(0)));
    }
    pv_i = ({ PVal _l2168 = pv_i; PVal _r2168 = pn_int(1LL); pn_add(_l2168, _r2168); });
  }
  PVal pv_local_fns = pn_dict_new();
  PVal pv_exports = pn_dict_new();
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2169 = pv_i; PVal _r2169 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2169, _r2169) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l2170 = pn_get(pv_s, pn_str("k")); PVal _r2170 = pn_str("Fn"); pn_bool(pn_eq(_l2170, _r2170)); }))) {
      PVal pv_mangled = ({ PVal _l2171 = pv_prefix; PVal _r2171 = pn_get(pv_s, pn_str("name")); pn_add(_l2171, _r2171); });
      pn_set(pv_local_fns, pn_get(pv_s, pn_str("name")), pv_mangled);
      pn_set(pv_exports, pn_get(pv_s, pn_str("name")), pv_mangled);
    }
    pv_i = ({ PVal _l2172 = pv_i; PVal _r2172 = pn_int(1LL); pn_add(_l2172, _r2172); });
  }
  pn_set(pv_mod_exports, pv_norm, pv_exports);
  PVal pv_mod_fn_map = pn_dict_new();
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2173 = pv_i; PVal _r2173 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2173, _r2173) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _a2174 = ({ PVal _a2175 = ({ PVal _l2176 = pn_get(pv_s, pn_str("k")); PVal _r2176 = pn_str("Import"); pn_bool(pn_eq(_l2176, _r2176)); }); pn_truthy(_a2175) ? (pn_dict_has(pv_s, pn_str("path"))) : _a2175; }); pn_truthy(_a2174) ? (({ PVal _l2177 = pn_len(pn_get(pv_s, pn_str("path"))); PVal _r2177 = pn_int(0LL); pn_bool(pn_cmp(_l2177, _r2177) > 0); })) : _a2174; }))) {
      PVal pv_dep = pf_m8_resolve_module(pv_norm, pn_get(pv_s, pn_str("path")));
      if (pn_truthy(pn_dict_has(pv_mod_exports, pv_dep))) {
        PVal pv_dep_exp = pn_get(pv_mod_exports, pv_dep);
        PVal pv_s_aliases = pn_dict_new();
        if (pn_truthy(pn_dict_has(pv_s, pn_str("aliases")))) {
          pv_s_aliases = pn_get(pv_s, pn_str("aliases"));
        }
        PVal pv_ni = pn_int(0LL);
        while (pn_truthy(({ PVal _l2178 = pv_ni; PVal _r2178 = pn_len(pn_get(pv_s, pn_str("names"))); pn_bool(pn_cmp(_l2178, _r2178) < 0); }))) {
          PVal pv_local_name = pn_get(pn_get(pv_s, pn_str("names")), pv_ni);
          PVal pv_orig_name = pv_local_name;
          if (pn_truthy(pn_dict_has(pv_s_aliases, pv_local_name))) {
            pv_orig_name = pn_get(pv_s_aliases, pv_local_name);
          }
          if (pn_truthy(pn_dict_has(pv_dep_exp, pv_orig_name))) {
            pn_set(pv_mod_fn_map, pv_local_name, pn_get(pv_dep_exp, pv_orig_name));
          }
          pv_ni = ({ PVal _l2179 = pv_ni; PVal _r2179 = pn_int(1LL); pn_add(_l2179, _r2179); });
        }
      }
    }
    pv_i = ({ PVal _l2180 = pv_i; PVal _r2180 = pn_int(1LL); pn_add(_l2180, _r2180); });
  }
  { PVal _it2181 = pn_iter_keys(pv_local_fns); for (int64_t _i2181 = 0; _i2181 < _it2181.u.l->len; _i2181++) { PVal pv_lname = _it2181.u.l->items[_i2181];
    pn_set(pv_mod_fn_map, pv_lname, pn_get(pv_local_fns, pv_lname));
  } }
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2182 = pv_i; PVal _r2182 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2182, _r2182) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l2183 = pn_get(pv_s, pn_str("k")); PVal _r2183 = pn_str("Fn"); pn_bool(pn_eq(_l2183, _r2183)); }))) {
      pn_set(pv_s, pn_str("_mangled"), pn_get(pv_local_fns, pn_get(pv_s, pn_str("name"))));
      pn_set(pv_s, pn_str("_fn_map"), pv_mod_fn_map);
      (void)(pn_list_push(pv_fn_nodes, pv_s));
    } else {
      if (pn_truthy(({ PVal _a2184 = ({ PVal _a2185 = pv_is_entry; pn_truthy(_a2185) ? (({ PVal _l2186 = pn_get(pv_s, pn_str("k")); PVal _r2186 = pn_str("Import"); pn_bool(!pn_eq(_l2186, _r2186)); })) : _a2185; }); pn_truthy(_a2184) ? (({ PVal _l2187 = pn_get(pv_s, pn_str("k")); PVal _r2187 = pn_str("Struct"); pn_bool(!pn_eq(_l2187, _r2187)); })) : _a2184; }))) {
        pn_set(pv_s, pn_str("_fn_map"), pv_mod_fn_map);
        (void)(pn_list_push(pv_main_stmts, pv_s));
      } else {
        if (pn_truthy(({ PVal _a2188 = pn_bool(!pn_truthy(pv_is_entry)); pn_truthy(_a2188) ? (({ PVal _l2189 = pn_get(pv_s, pn_str("k")); PVal _r2189 = pn_str("Let"); pn_bool(pn_eq(_l2189, _r2189)); })) : _a2188; }))) {
          pn_set(pv_s, pn_str("_fn_map"), pv_mod_fn_map);
          (void)(pn_list_push(pv_main_stmts, pv_s));
        }
      }
    }
    pv_i = ({ PVal _l2190 = pv_i; PVal _r2190 = pn_int(1LL); pn_add(_l2190, _r2190); });
  }
  return pn_null();
}

static PVal pf_m8_emit_full_expr(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l2191 = pv_k; PVal _r2191 = pn_str("Null"); pn_bool(pn_eq(_l2191, _r2191)); }))) {
    { PVal _rv = pn_str("pn_null()"); return _rv; }
  }
  if (pn_truthy(({ PVal _l2192 = pv_k; PVal _r2192 = pn_str("Bool"); pn_bool(pn_eq(_l2192, _r2192)); }))) {
    if (pn_truthy(pn_get(pv_e, pn_str("v")))) {
      { PVal _rv = pn_str("pn_bool(1)"); return _rv; }
    }
    { PVal _rv = pn_str("pn_bool(0)"); return _rv; }
  }
  if (pn_truthy(({ PVal _l2193 = pv_k; PVal _r2193 = pn_str("Int"); pn_bool(pn_eq(_l2193, _r2193)); }))) {
    { PVal _rv = ({ PVal _l2194 = ({ PVal _l2195 = pn_str("pn_int("); PVal _r2195 = pn_to_str(pn_get(pv_e, pn_str("v"))); pn_add(_l2195, _r2195); }); PVal _r2194 = pn_str("LL)"); pn_add(_l2194, _r2194); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2196 = pv_k; PVal _r2196 = pn_str("Float"); pn_bool(pn_eq(_l2196, _r2196)); }))) {
    { PVal _rv = ({ PVal _l2197 = ({ PVal _l2198 = pn_str("pn_float("); PVal _r2198 = pn_to_str(pn_get(pv_e, pn_str("v"))); pn_add(_l2198, _r2198); }); PVal _r2197 = pn_str(")"); pn_add(_l2197, _r2197); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2199 = pv_k; PVal _r2199 = pn_str("Str"); pn_bool(pn_eq(_l2199, _r2199)); }))) {
    PVal pv_sv = pn_get(pv_e, pn_str("v"));
    PVal pv_sbytes = pn_utf8_bytes(pv_sv);
    if (pn_truthy(({ PVal _l2200 = pn_len(pv_sbytes); PVal _r2200 = pn_int(0LL); pn_bool(pn_eq(_l2200, _r2200)); }))) {
      { PVal _rv = pn_str("pn_str(\"\")"); return _rv; }
    }
    PVal pv_has_nul = pn_bool(0);
    PVal pv_bi = pn_int(0LL);
    while (pn_truthy(({ PVal _l2201 = pv_bi; PVal _r2201 = pn_len(pv_sbytes); pn_bool(pn_cmp(_l2201, _r2201) < 0); }))) {
      if (pn_truthy(({ PVal _l2202 = pn_get(pv_sbytes, pv_bi); PVal _r2202 = pn_int(0LL); pn_bool(pn_eq(_l2202, _r2202)); }))) {
        pv_has_nul = pn_bool(1);
        break;
      }
      pv_bi = ({ PVal _l2203 = pv_bi; PVal _r2203 = pn_int(1LL); pn_add(_l2203, _r2203); });
    }
    if (pn_truthy(pv_has_nul)) {
      { PVal _rv = ({ PVal _l2204 = ({ PVal _l2205 = ({ PVal _l2206 = ({ PVal _l2207 = pn_str("pn_str_n(\""); PVal _r2207 = pf_m8_c_str_escape(pv_sv); pn_add(_l2207, _r2207); }); PVal _r2206 = pn_str("\", "); pn_add(_l2206, _r2206); }); PVal _r2205 = pn_to_str(pn_len(pv_sbytes)); pn_add(_l2205, _r2205); }); PVal _r2204 = pn_str(")"); pn_add(_l2204, _r2204); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l2208 = ({ PVal _l2209 = pn_str("pn_str(\""); PVal _r2209 = pf_m8_c_str_escape(pv_sv); pn_add(_l2209, _r2209); }); PVal _r2208 = pn_str("\")"); pn_add(_l2208, _r2208); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2210 = pv_k; PVal _r2210 = pn_str("Ident"); pn_bool(pn_eq(_l2210, _r2210)); }))) {
    { PVal _rv = pf_m8_c_var(pn_get(pv_e, pn_str("name"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l2211 = pv_k; PVal _r2211 = pn_str("Array"); pn_bool(pn_eq(_l2211, _r2211)); }))) {
    PVal pv_items = pn_get(pv_e, pn_str("items"));
    if (pn_truthy(({ PVal _l2212 = pn_len(pv_items); PVal _r2212 = pn_int(0LL); pn_bool(pn_eq(_l2212, _r2212)); }))) {
      { PVal _rv = pn_str("pn_list_new()"); return _rv; }
    }
    PVal pv_t = pf_m8_next_tmp(pv_state);
    PVal pv_s = ({ PVal _l2213 = ({ PVal _l2214 = pn_str("({ PVal _l"); PVal _r2214 = pv_t; pn_add(_l2214, _r2214); }); PVal _r2213 = pn_str(" = pn_list_new(); "); pn_add(_l2213, _r2213); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2215 = pv_i; PVal _r2215 = pn_len(pv_items); pn_bool(pn_cmp(_l2215, _r2215) < 0); }))) {
      pv_s = ({ PVal _l2216 = ({ PVal _l2217 = ({ PVal _l2218 = ({ PVal _l2219 = ({ PVal _l2220 = pv_s; PVal _r2220 = pn_str("pn_list_push(_l"); pn_add(_l2220, _r2220); }); PVal _r2219 = pv_t; pn_add(_l2219, _r2219); }); PVal _r2218 = pn_str(", "); pn_add(_l2218, _r2218); }); PVal _r2217 = pf_m8_emit_full_expr(pv_state, pn_get(pv_items, pv_i)); pn_add(_l2217, _r2217); }); PVal _r2216 = pn_str("); "); pn_add(_l2216, _r2216); });
      pv_i = ({ PVal _l2221 = pv_i; PVal _r2221 = pn_int(1LL); pn_add(_l2221, _r2221); });
    }
    { PVal _rv = ({ PVal _l2222 = ({ PVal _l2223 = ({ PVal _l2224 = pv_s; PVal _r2224 = pn_str("_l"); pn_add(_l2224, _r2224); }); PVal _r2223 = pv_t; pn_add(_l2223, _r2223); }); PVal _r2222 = pn_str("; })"); pn_add(_l2222, _r2222); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2225 = pv_k; PVal _r2225 = pn_str("Dict"); pn_bool(pn_eq(_l2225, _r2225)); }))) {
    PVal pv_entries = pn_get(pv_e, pn_str("entries"));
    if (pn_truthy(({ PVal _l2226 = pn_len(pv_entries); PVal _r2226 = pn_int(0LL); pn_bool(pn_eq(_l2226, _r2226)); }))) {
      { PVal _rv = pn_str("pn_dict_new()"); return _rv; }
    }
    PVal pv_t = pf_m8_next_tmp(pv_state);
    PVal pv_s = ({ PVal _l2227 = ({ PVal _l2228 = pn_str("({ PVal _d"); PVal _r2228 = pv_t; pn_add(_l2228, _r2228); }); PVal _r2227 = pn_str(" = pn_dict_new(); "); pn_add(_l2227, _r2227); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2229 = pv_i; PVal _r2229 = pn_len(pv_entries); pn_bool(pn_cmp(_l2229, _r2229) < 0); }))) {
      PVal pv_pair = pn_get(pv_entries, pv_i);
      pv_s = ({ PVal _l2230 = ({ PVal _l2231 = ({ PVal _l2232 = ({ PVal _l2233 = ({ PVal _l2234 = ({ PVal _l2235 = ({ PVal _l2236 = pv_s; PVal _r2236 = pn_str("pn_dict_set(_d"); pn_add(_l2236, _r2236); }); PVal _r2235 = pv_t; pn_add(_l2235, _r2235); }); PVal _r2234 = pn_str(", "); pn_add(_l2234, _r2234); }); PVal _r2233 = pf_m8_emit_full_expr(pv_state, pn_get(pv_pair, pn_int(0LL))); pn_add(_l2233, _r2233); }); PVal _r2232 = pn_str(", "); pn_add(_l2232, _r2232); }); PVal _r2231 = pf_m8_emit_full_expr(pv_state, pn_get(pv_pair, pn_int(1LL))); pn_add(_l2231, _r2231); }); PVal _r2230 = pn_str("); "); pn_add(_l2230, _r2230); });
      pv_i = ({ PVal _l2237 = pv_i; PVal _r2237 = pn_int(1LL); pn_add(_l2237, _r2237); });
    }
    { PVal _rv = ({ PVal _l2238 = ({ PVal _l2239 = ({ PVal _l2240 = pv_s; PVal _r2240 = pn_str("_d"); pn_add(_l2240, _r2240); }); PVal _r2239 = pv_t; pn_add(_l2239, _r2239); }); PVal _r2238 = pn_str("; })"); pn_add(_l2238, _r2238); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2241 = pv_k; PVal _r2241 = pn_str("Un"); pn_bool(pn_eq(_l2241, _r2241)); }))) {
    PVal pv_inner = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l2242 = pn_get(pv_e, pn_str("op")); PVal _r2242 = pn_str("not"); pn_bool(pn_eq(_l2242, _r2242)); }))) {
      { PVal _rv = ({ PVal _l2243 = ({ PVal _l2244 = pn_str("pn_bool(!pn_truthy("); PVal _r2244 = pv_inner; pn_add(_l2244, _r2244); }); PVal _r2243 = pn_str("))"); pn_add(_l2243, _r2243); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l2245 = ({ PVal _l2246 = pn_str("pn_neg("); PVal _r2246 = pv_inner; pn_add(_l2246, _r2246); }); PVal _r2245 = pn_str(")"); pn_add(_l2245, _r2245); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2247 = pv_k; PVal _r2247 = pn_str("Bin"); pn_bool(pn_eq(_l2247, _r2247)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _l2248 = pv_op; PVal _r2248 = pn_str("and"); pn_bool(pn_eq(_l2248, _r2248)); }))) {
      PVal pv_t = pf_m8_next_tmp(pv_state);
      PVal pv_lv = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("l")));
      PVal pv_rv = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("r")));
      { PVal _rv = ({ PVal _l2249 = ({ PVal _l2250 = ({ PVal _l2251 = ({ PVal _l2252 = ({ PVal _l2253 = ({ PVal _l2254 = ({ PVal _l2255 = ({ PVal _l2256 = ({ PVal _l2257 = ({ PVal _l2258 = pn_str("({ PVal _a"); PVal _r2258 = pv_t; pn_add(_l2258, _r2258); }); PVal _r2257 = pn_str(" = "); pn_add(_l2257, _r2257); }); PVal _r2256 = pv_lv; pn_add(_l2256, _r2256); }); PVal _r2255 = pn_str("; pn_truthy(_a"); pn_add(_l2255, _r2255); }); PVal _r2254 = pv_t; pn_add(_l2254, _r2254); }); PVal _r2253 = pn_str(") ? ("); pn_add(_l2253, _r2253); }); PVal _r2252 = pv_rv; pn_add(_l2252, _r2252); }); PVal _r2251 = pn_str(") : _a"); pn_add(_l2251, _r2251); }); PVal _r2250 = pv_t; pn_add(_l2250, _r2250); }); PVal _r2249 = pn_str("; })"); pn_add(_l2249, _r2249); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2259 = pv_op; PVal _r2259 = pn_str("or"); pn_bool(pn_eq(_l2259, _r2259)); }))) {
      PVal pv_t = pf_m8_next_tmp(pv_state);
      PVal pv_lv = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("l")));
      PVal pv_rv = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("r")));
      { PVal _rv = ({ PVal _l2260 = ({ PVal _l2261 = ({ PVal _l2262 = ({ PVal _l2263 = ({ PVal _l2264 = ({ PVal _l2265 = ({ PVal _l2266 = ({ PVal _l2267 = ({ PVal _l2268 = ({ PVal _l2269 = pn_str("({ PVal _o"); PVal _r2269 = pv_t; pn_add(_l2269, _r2269); }); PVal _r2268 = pn_str(" = "); pn_add(_l2268, _r2268); }); PVal _r2267 = pv_lv; pn_add(_l2267, _r2267); }); PVal _r2266 = pn_str("; pn_truthy(_o"); pn_add(_l2266, _r2266); }); PVal _r2265 = pv_t; pn_add(_l2265, _r2265); }); PVal _r2264 = pn_str(") ? _o"); pn_add(_l2264, _r2264); }); PVal _r2263 = pv_t; pn_add(_l2263, _r2263); }); PVal _r2262 = pn_str(" : ("); pn_add(_l2262, _r2262); }); PVal _r2261 = pv_rv; pn_add(_l2261, _r2261); }); PVal _r2260 = pn_str("); })"); pn_add(_l2260, _r2260); }); return _rv; }
    }
    PVal pv_t = pf_m8_next_tmp(pv_state);
    PVal pv_lc = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rc = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("r")));
    PVal pv_wrap = ({ PVal _l2270 = ({ PVal _l2271 = ({ PVal _l2272 = ({ PVal _l2273 = ({ PVal _l2274 = ({ PVal _l2275 = ({ PVal _l2276 = ({ PVal _l2277 = pn_str("({ PVal _l"); PVal _r2277 = pv_t; pn_add(_l2277, _r2277); }); PVal _r2276 = pn_str(" = "); pn_add(_l2276, _r2276); }); PVal _r2275 = pv_lc; pn_add(_l2275, _r2275); }); PVal _r2274 = pn_str("; PVal _r"); pn_add(_l2274, _r2274); }); PVal _r2273 = pv_t; pn_add(_l2273, _r2273); }); PVal _r2272 = pn_str(" = "); pn_add(_l2272, _r2272); }); PVal _r2271 = pv_rc; pn_add(_l2271, _r2271); }); PVal _r2270 = pn_str("; "); pn_add(_l2270, _r2270); });
    PVal pv_lv = ({ PVal _l2278 = pn_str("_l"); PVal _r2278 = pv_t; pn_add(_l2278, _r2278); });
    PVal pv_rv = ({ PVal _l2279 = pn_str("_r"); PVal _r2279 = pv_t; pn_add(_l2279, _r2279); });
    if (pn_truthy(({ PVal _l2280 = pv_op; PVal _r2280 = pn_str("+"); pn_bool(pn_eq(_l2280, _r2280)); }))) {
      { PVal _rv = ({ PVal _l2281 = ({ PVal _l2282 = ({ PVal _l2283 = ({ PVal _l2284 = ({ PVal _l2285 = pv_wrap; PVal _r2285 = pn_str("pn_add("); pn_add(_l2285, _r2285); }); PVal _r2284 = pv_lv; pn_add(_l2284, _r2284); }); PVal _r2283 = pn_str(", "); pn_add(_l2283, _r2283); }); PVal _r2282 = pv_rv; pn_add(_l2282, _r2282); }); PVal _r2281 = pn_str("); })"); pn_add(_l2281, _r2281); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2286 = pv_op; PVal _r2286 = pn_str("-"); pn_bool(pn_eq(_l2286, _r2286)); }))) {
      { PVal _rv = ({ PVal _l2287 = ({ PVal _l2288 = ({ PVal _l2289 = ({ PVal _l2290 = ({ PVal _l2291 = pv_wrap; PVal _r2291 = pn_str("pn_sub("); pn_add(_l2291, _r2291); }); PVal _r2290 = pv_lv; pn_add(_l2290, _r2290); }); PVal _r2289 = pn_str(", "); pn_add(_l2289, _r2289); }); PVal _r2288 = pv_rv; pn_add(_l2288, _r2288); }); PVal _r2287 = pn_str("); })"); pn_add(_l2287, _r2287); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2292 = pv_op; PVal _r2292 = pn_str("*"); pn_bool(pn_eq(_l2292, _r2292)); }))) {
      { PVal _rv = ({ PVal _l2293 = ({ PVal _l2294 = ({ PVal _l2295 = ({ PVal _l2296 = ({ PVal _l2297 = pv_wrap; PVal _r2297 = pn_str("pn_mul("); pn_add(_l2297, _r2297); }); PVal _r2296 = pv_lv; pn_add(_l2296, _r2296); }); PVal _r2295 = pn_str(", "); pn_add(_l2295, _r2295); }); PVal _r2294 = pv_rv; pn_add(_l2294, _r2294); }); PVal _r2293 = pn_str("); })"); pn_add(_l2293, _r2293); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2298 = pv_op; PVal _r2298 = pn_str("/"); pn_bool(pn_eq(_l2298, _r2298)); }))) {
      { PVal _rv = ({ PVal _l2299 = ({ PVal _l2300 = ({ PVal _l2301 = ({ PVal _l2302 = ({ PVal _l2303 = pv_wrap; PVal _r2303 = pn_str("pn_div("); pn_add(_l2303, _r2303); }); PVal _r2302 = pv_lv; pn_add(_l2302, _r2302); }); PVal _r2301 = pn_str(", "); pn_add(_l2301, _r2301); }); PVal _r2300 = pv_rv; pn_add(_l2300, _r2300); }); PVal _r2299 = pn_str("); })"); pn_add(_l2299, _r2299); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2304 = pv_op; PVal _r2304 = pn_str("div"); pn_bool(pn_eq(_l2304, _r2304)); }))) {
      { PVal _rv = ({ PVal _l2305 = ({ PVal _l2306 = ({ PVal _l2307 = ({ PVal _l2308 = ({ PVal _l2309 = pv_wrap; PVal _r2309 = pn_str("pn_fdiv("); pn_add(_l2309, _r2309); }); PVal _r2308 = pv_lv; pn_add(_l2308, _r2308); }); PVal _r2307 = pn_str(", "); pn_add(_l2307, _r2307); }); PVal _r2306 = pv_rv; pn_add(_l2306, _r2306); }); PVal _r2305 = pn_str("); })"); pn_add(_l2305, _r2305); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2310 = pv_op; PVal _r2310 = pn_str("%"); pn_bool(pn_eq(_l2310, _r2310)); }))) {
      { PVal _rv = ({ PVal _l2311 = ({ PVal _l2312 = ({ PVal _l2313 = ({ PVal _l2314 = ({ PVal _l2315 = pv_wrap; PVal _r2315 = pn_str("pn_mod("); pn_add(_l2315, _r2315); }); PVal _r2314 = pv_lv; pn_add(_l2314, _r2314); }); PVal _r2313 = pn_str(", "); pn_add(_l2313, _r2313); }); PVal _r2312 = pv_rv; pn_add(_l2312, _r2312); }); PVal _r2311 = pn_str("); })"); pn_add(_l2311, _r2311); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2316 = pv_op; PVal _r2316 = pn_str("=="); pn_bool(pn_eq(_l2316, _r2316)); }))) {
      { PVal _rv = ({ PVal _l2317 = ({ PVal _l2318 = ({ PVal _l2319 = ({ PVal _l2320 = ({ PVal _l2321 = pv_wrap; PVal _r2321 = pn_str("pn_bool(pn_eq("); pn_add(_l2321, _r2321); }); PVal _r2320 = pv_lv; pn_add(_l2320, _r2320); }); PVal _r2319 = pn_str(", "); pn_add(_l2319, _r2319); }); PVal _r2318 = pv_rv; pn_add(_l2318, _r2318); }); PVal _r2317 = pn_str(")); })"); pn_add(_l2317, _r2317); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2322 = pv_op; PVal _r2322 = pn_str("!="); pn_bool(pn_eq(_l2322, _r2322)); }))) {
      { PVal _rv = ({ PVal _l2323 = ({ PVal _l2324 = ({ PVal _l2325 = ({ PVal _l2326 = ({ PVal _l2327 = pv_wrap; PVal _r2327 = pn_str("pn_bool(!pn_eq("); pn_add(_l2327, _r2327); }); PVal _r2326 = pv_lv; pn_add(_l2326, _r2326); }); PVal _r2325 = pn_str(", "); pn_add(_l2325, _r2325); }); PVal _r2324 = pv_rv; pn_add(_l2324, _r2324); }); PVal _r2323 = pn_str(")); })"); pn_add(_l2323, _r2323); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2328 = pv_op; PVal _r2328 = pn_str("<"); pn_bool(pn_eq(_l2328, _r2328)); }))) {
      { PVal _rv = ({ PVal _l2329 = ({ PVal _l2330 = ({ PVal _l2331 = ({ PVal _l2332 = ({ PVal _l2333 = pv_wrap; PVal _r2333 = pn_str("pn_bool(pn_cmp("); pn_add(_l2333, _r2333); }); PVal _r2332 = pv_lv; pn_add(_l2332, _r2332); }); PVal _r2331 = pn_str(", "); pn_add(_l2331, _r2331); }); PVal _r2330 = pv_rv; pn_add(_l2330, _r2330); }); PVal _r2329 = pn_str(") < 0); })"); pn_add(_l2329, _r2329); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2334 = pv_op; PVal _r2334 = pn_str("<="); pn_bool(pn_eq(_l2334, _r2334)); }))) {
      { PVal _rv = ({ PVal _l2335 = ({ PVal _l2336 = ({ PVal _l2337 = ({ PVal _l2338 = ({ PVal _l2339 = pv_wrap; PVal _r2339 = pn_str("pn_bool(pn_cmp("); pn_add(_l2339, _r2339); }); PVal _r2338 = pv_lv; pn_add(_l2338, _r2338); }); PVal _r2337 = pn_str(", "); pn_add(_l2337, _r2337); }); PVal _r2336 = pv_rv; pn_add(_l2336, _r2336); }); PVal _r2335 = pn_str(") <= 0); })"); pn_add(_l2335, _r2335); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2340 = pv_op; PVal _r2340 = pn_str(">"); pn_bool(pn_eq(_l2340, _r2340)); }))) {
      { PVal _rv = ({ PVal _l2341 = ({ PVal _l2342 = ({ PVal _l2343 = ({ PVal _l2344 = ({ PVal _l2345 = pv_wrap; PVal _r2345 = pn_str("pn_bool(pn_cmp("); pn_add(_l2345, _r2345); }); PVal _r2344 = pv_lv; pn_add(_l2344, _r2344); }); PVal _r2343 = pn_str(", "); pn_add(_l2343, _r2343); }); PVal _r2342 = pv_rv; pn_add(_l2342, _r2342); }); PVal _r2341 = pn_str(") > 0); })"); pn_add(_l2341, _r2341); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2346 = pv_op; PVal _r2346 = pn_str(">="); pn_bool(pn_eq(_l2346, _r2346)); }))) {
      { PVal _rv = ({ PVal _l2347 = ({ PVal _l2348 = ({ PVal _l2349 = ({ PVal _l2350 = ({ PVal _l2351 = pv_wrap; PVal _r2351 = pn_str("pn_bool(pn_cmp("); pn_add(_l2351, _r2351); }); PVal _r2350 = pv_lv; pn_add(_l2350, _r2350); }); PVal _r2349 = pn_str(", "); pn_add(_l2349, _r2349); }); PVal _r2348 = pv_rv; pn_add(_l2348, _r2348); }); PVal _r2347 = pn_str(") >= 0); })"); pn_add(_l2347, _r2347); }); return _rv; }
    }
  }
  if (pn_truthy(({ PVal _l2352 = pv_k; PVal _r2352 = pn_str("Index"); pn_bool(pn_eq(_l2352, _r2352)); }))) {
    { PVal _rv = ({ PVal _l2353 = ({ PVal _l2354 = ({ PVal _l2355 = ({ PVal _l2356 = pn_str("pn_get("); PVal _r2356 = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l2356, _r2356); }); PVal _r2355 = pn_str(", "); pn_add(_l2355, _r2355); }); PVal _r2354 = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("idx"))); pn_add(_l2354, _r2354); }); PVal _r2353 = pn_str(")"); pn_add(_l2353, _r2353); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2357 = pv_k; PVal _r2357 = pn_str("Slice"); pn_bool(pn_eq(_l2357, _r2357)); }))) {
    PVal pv_sc = pn_str("pn_null()");
    if (pn_truthy(({ PVal _l2358 = pn_get(pv_e, pn_str("start")); PVal _r2358 = pn_null(); pn_bool(!pn_eq(_l2358, _r2358)); }))) {
      pv_sc = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("start")));
    }
    PVal pv_ec = pn_str("pn_null()");
    if (pn_truthy(({ PVal _l2359 = pn_get(pv_e, pn_str("end")); PVal _r2359 = pn_null(); pn_bool(!pn_eq(_l2359, _r2359)); }))) {
      pv_ec = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("end")));
    }
    { PVal _rv = ({ PVal _l2360 = ({ PVal _l2361 = ({ PVal _l2362 = ({ PVal _l2363 = ({ PVal _l2364 = ({ PVal _l2365 = pn_str("pn_slice("); PVal _r2365 = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l2365, _r2365); }); PVal _r2364 = pn_str(", "); pn_add(_l2364, _r2364); }); PVal _r2363 = pv_sc; pn_add(_l2363, _r2363); }); PVal _r2362 = pn_str(", "); pn_add(_l2362, _r2362); }); PVal _r2361 = pv_ec; pn_add(_l2361, _r2361); }); PVal _r2360 = pn_str(")"); pn_add(_l2360, _r2360); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2366 = pv_k; PVal _r2366 = pn_str("Field"); pn_bool(pn_eq(_l2366, _r2366)); }))) {
    { PVal _rv = ({ PVal _l2367 = ({ PVal _l2368 = ({ PVal _l2369 = ({ PVal _l2370 = pn_str("pn_dict_get("); PVal _r2370 = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l2370, _r2370); }); PVal _r2369 = pn_str(", pn_str(\""); pn_add(_l2369, _r2369); }); PVal _r2368 = pf_m8_c_str_escape(pn_get(pv_e, pn_str("name"))); pn_add(_l2368, _r2368); }); PVal _r2367 = pn_str("\"))"); pn_add(_l2367, _r2367); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2371 = pv_k; PVal _r2371 = pn_str("Method"); pn_bool(pn_eq(_l2371, _r2371)); }))) {
    PVal pv_obj = pf_m8_emit_full_expr(pv_state, pn_get(pv_e, pn_str("obj")));
    PVal pv_name = pn_get(pv_e, pn_str("name"));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    if (pn_truthy(({ PVal _l2372 = pv_name; PVal _r2372 = pn_str("push"); pn_bool(pn_eq(_l2372, _r2372)); }))) {
      { PVal _rv = ({ PVal _l2373 = ({ PVal _l2374 = ({ PVal _l2375 = ({ PVal _l2376 = pn_str("pn_list_push("); PVal _r2376 = pv_obj; pn_add(_l2376, _r2376); }); PVal _r2375 = pn_str(", "); pn_add(_l2375, _r2375); }); PVal _r2374 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2374, _r2374); }); PVal _r2373 = pn_str(")"); pn_add(_l2373, _r2373); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2377 = pv_name; PVal _r2377 = pn_str("pop"); pn_bool(pn_eq(_l2377, _r2377)); }))) {
      { PVal _rv = ({ PVal _l2378 = ({ PVal _l2379 = pn_str("pn_list_pop("); PVal _r2379 = pv_obj; pn_add(_l2379, _r2379); }); PVal _r2378 = pn_str(")"); pn_add(_l2378, _r2378); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2380 = pv_name; PVal _r2380 = pn_str("len"); pn_bool(pn_eq(_l2380, _r2380)); }))) {
      { PVal _rv = ({ PVal _l2381 = ({ PVal _l2382 = pn_str("pn_len("); PVal _r2382 = pv_obj; pn_add(_l2382, _r2382); }); PVal _r2381 = pn_str(")"); pn_add(_l2381, _r2381); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2383 = pv_name; PVal _r2383 = pn_str("has"); pn_bool(pn_eq(_l2383, _r2383)); }))) {
      { PVal _rv = ({ PVal _l2384 = ({ PVal _l2385 = ({ PVal _l2386 = ({ PVal _l2387 = pn_str("pn_dict_has("); PVal _r2387 = pv_obj; pn_add(_l2387, _r2387); }); PVal _r2386 = pn_str(", "); pn_add(_l2386, _r2386); }); PVal _r2385 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2385, _r2385); }); PVal _r2384 = pn_str(")"); pn_add(_l2384, _r2384); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2388 = pv_name; PVal _r2388 = pn_str("split"); pn_bool(pn_eq(_l2388, _r2388)); }))) {
      if (pn_truthy(({ PVal _l2389 = pn_len(pv_args); PVal _r2389 = pn_int(0LL); pn_bool(pn_eq(_l2389, _r2389)); }))) {
        { PVal _rv = ({ PVal _l2390 = ({ PVal _l2391 = pn_str("pn_split("); PVal _r2391 = pv_obj; pn_add(_l2391, _r2391); }); PVal _r2390 = pn_str(", pn_str(\" \"))"); pn_add(_l2390, _r2390); }); return _rv; }
      }
      { PVal _rv = ({ PVal _l2392 = ({ PVal _l2393 = ({ PVal _l2394 = ({ PVal _l2395 = pn_str("pn_split("); PVal _r2395 = pv_obj; pn_add(_l2395, _r2395); }); PVal _r2394 = pn_str(", "); pn_add(_l2394, _r2394); }); PVal _r2393 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2393, _r2393); }); PVal _r2392 = pn_str(")"); pn_add(_l2392, _r2392); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2396 = pv_name; PVal _r2396 = pn_str("join"); pn_bool(pn_eq(_l2396, _r2396)); }))) {
      if (pn_truthy(({ PVal _l2397 = pn_len(pv_args); PVal _r2397 = pn_int(0LL); pn_bool(pn_eq(_l2397, _r2397)); }))) {
        { PVal _rv = ({ PVal _l2398 = ({ PVal _l2399 = pn_str("pn_join("); PVal _r2399 = pv_obj; pn_add(_l2399, _r2399); }); PVal _r2398 = pn_str(", pn_str(\" \"))"); pn_add(_l2398, _r2398); }); return _rv; }
      }
      { PVal _rv = ({ PVal _l2400 = ({ PVal _l2401 = ({ PVal _l2402 = ({ PVal _l2403 = pn_str("pn_join("); PVal _r2403 = pv_obj; pn_add(_l2403, _r2403); }); PVal _r2402 = pn_str(", "); pn_add(_l2402, _r2402); }); PVal _r2401 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2401, _r2401); }); PVal _r2400 = pn_str(")"); pn_add(_l2400, _r2400); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2404 = pv_name; PVal _r2404 = pn_str("trim"); pn_bool(pn_eq(_l2404, _r2404)); }))) {
      { PVal _rv = ({ PVal _l2405 = ({ PVal _l2406 = pn_str("pn_trim("); PVal _r2406 = pv_obj; pn_add(_l2406, _r2406); }); PVal _r2405 = pn_str(")"); pn_add(_l2405, _r2405); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2407 = pv_name; PVal _r2407 = pn_str("lower"); pn_bool(pn_eq(_l2407, _r2407)); }))) {
      { PVal _rv = ({ PVal _l2408 = ({ PVal _l2409 = pn_str("pn_lower("); PVal _r2409 = pv_obj; pn_add(_l2409, _r2409); }); PVal _r2408 = pn_str(")"); pn_add(_l2408, _r2408); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2410 = pv_name; PVal _r2410 = pn_str("upper"); pn_bool(pn_eq(_l2410, _r2410)); }))) {
      { PVal _rv = ({ PVal _l2411 = ({ PVal _l2412 = pn_str("pn_upper("); PVal _r2412 = pv_obj; pn_add(_l2412, _r2412); }); PVal _r2411 = pn_str(")"); pn_add(_l2411, _r2411); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2413 = pv_name; PVal _r2413 = pn_str("replace"); pn_bool(pn_eq(_l2413, _r2413)); }))) {
      { PVal _rv = ({ PVal _l2414 = ({ PVal _l2415 = ({ PVal _l2416 = ({ PVal _l2417 = ({ PVal _l2418 = ({ PVal _l2419 = pn_str("pn_replace("); PVal _r2419 = pv_obj; pn_add(_l2419, _r2419); }); PVal _r2418 = pn_str(", "); pn_add(_l2418, _r2418); }); PVal _r2417 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2417, _r2417); }); PVal _r2416 = pn_str(", "); pn_add(_l2416, _r2416); }); PVal _r2415 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(1LL))); pn_add(_l2415, _r2415); }); PVal _r2414 = pn_str(")"); pn_add(_l2414, _r2414); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2420 = pv_name; PVal _r2420 = pn_str("index_of"); pn_bool(pn_eq(_l2420, _r2420)); }))) {
      { PVal _rv = ({ PVal _l2421 = ({ PVal _l2422 = ({ PVal _l2423 = ({ PVal _l2424 = pn_str("pn_index_of("); PVal _r2424 = pv_obj; pn_add(_l2424, _r2424); }); PVal _r2423 = pn_str(", "); pn_add(_l2423, _r2423); }); PVal _r2422 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2422, _r2422); }); PVal _r2421 = pn_str(")"); pn_add(_l2421, _r2421); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2425 = pv_name; PVal _r2425 = pn_str("starts_with"); pn_bool(pn_eq(_l2425, _r2425)); }))) {
      { PVal _rv = ({ PVal _l2426 = ({ PVal _l2427 = ({ PVal _l2428 = ({ PVal _l2429 = pn_str("pn_starts_with("); PVal _r2429 = pv_obj; pn_add(_l2429, _r2429); }); PVal _r2428 = pn_str(", "); pn_add(_l2428, _r2428); }); PVal _r2427 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2427, _r2427); }); PVal _r2426 = pn_str(")"); pn_add(_l2426, _r2426); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2430 = pv_name; PVal _r2430 = pn_str("ends_with"); pn_bool(pn_eq(_l2430, _r2430)); }))) {
      { PVal _rv = ({ PVal _l2431 = ({ PVal _l2432 = ({ PVal _l2433 = ({ PVal _l2434 = pn_str("pn_ends_with("); PVal _r2434 = pv_obj; pn_add(_l2434, _r2434); }); PVal _r2433 = pn_str(", "); pn_add(_l2433, _r2433); }); PVal _r2432 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2432, _r2432); }); PVal _r2431 = pn_str(")"); pn_add(_l2431, _r2431); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2435 = pv_name; PVal _r2435 = pn_str("keys"); pn_bool(pn_eq(_l2435, _r2435)); }))) {
      { PVal _rv = ({ PVal _l2436 = ({ PVal _l2437 = pn_str("pn_keys("); PVal _r2437 = pv_obj; pn_add(_l2437, _r2437); }); PVal _r2436 = pn_str(")"); pn_add(_l2436, _r2436); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2438 = pv_name; PVal _r2438 = pn_str("values"); pn_bool(pn_eq(_l2438, _r2438)); }))) {
      { PVal _rv = ({ PVal _l2439 = ({ PVal _l2440 = pn_str("pn_values("); PVal _r2440 = pv_obj; pn_add(_l2440, _r2440); }); PVal _r2439 = pn_str(")"); pn_add(_l2439, _r2439); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2441 = pv_name; PVal _r2441 = pn_str("reverse"); pn_bool(pn_eq(_l2441, _r2441)); }))) {
      { PVal _rv = ({ PVal _l2442 = ({ PVal _l2443 = pn_str("pn_reverse("); PVal _r2443 = pv_obj; pn_add(_l2443, _r2443); }); PVal _r2442 = pn_str(")"); pn_add(_l2442, _r2442); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2444 = pv_name; PVal _r2444 = pn_str("sort"); pn_bool(pn_eq(_l2444, _r2444)); }))) {
      { PVal _rv = ({ PVal _l2445 = ({ PVal _l2446 = pn_str("pn_sort("); PVal _r2446 = pv_obj; pn_add(_l2446, _r2446); }); PVal _r2445 = pn_str(")"); pn_add(_l2445, _r2445); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2447 = pv_name; PVal _r2447 = pn_str("extend"); pn_bool(pn_eq(_l2447, _r2447)); }))) {
      { PVal _rv = ({ PVal _l2448 = ({ PVal _l2449 = ({ PVal _l2450 = ({ PVal _l2451 = pn_str("pn_extend("); PVal _r2451 = pv_obj; pn_add(_l2451, _r2451); }); PVal _r2450 = pn_str(", "); pn_add(_l2450, _r2450); }); PVal _r2449 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2449, _r2449); }); PVal _r2448 = pn_str(")"); pn_add(_l2448, _r2448); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2452 = pv_name; PVal _r2452 = pn_str("remove"); pn_bool(pn_eq(_l2452, _r2452)); }))) {
      { PVal _rv = ({ PVal _l2453 = ({ PVal _l2454 = ({ PVal _l2455 = ({ PVal _l2456 = pn_str("pn_remove("); PVal _r2456 = pv_obj; pn_add(_l2456, _r2456); }); PVal _r2455 = pn_str(", "); pn_add(_l2455, _r2455); }); PVal _r2454 = pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2454, _r2454); }); PVal _r2453 = pn_str(")"); pn_add(_l2453, _r2453); }); return _rv; }
    }
    { PVal _rv = pn_str("pn_null()"); return _rv; }
  }
  if (pn_truthy(({ PVal _l2457 = pv_k; PVal _r2457 = pn_str("Call"); pn_bool(pn_eq(_l2457, _r2457)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    PVal pv_ac = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2458 = pv_i; PVal _r2458 = pn_len(pv_args); pn_bool(pn_cmp(_l2458, _r2458) < 0); }))) {
      (void)(pn_list_push(pv_ac, pf_m8_emit_full_expr(pv_state, pn_get(pv_args, pv_i))));
      pv_i = ({ PVal _l2459 = pv_i; PVal _r2459 = pn_int(1LL); pn_add(_l2459, _r2459); });
    }
    if (pn_truthy(({ PVal _l2460 = pn_get(pv_callee, pn_str("k")); PVal _r2460 = pn_str("Ident"); pn_bool(pn_eq(_l2460, _r2460)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(({ PVal _a2461 = pn_dict_has(pv_state, pn_str("aliases")); pn_truthy(_a2461) ? (pn_dict_has(pn_get(pv_state, pn_str("aliases")), pv_name)) : _a2461; }))) {
        pv_name = pn_get(pn_get(pv_state, pn_str("aliases")), pv_name);
      }
      if (pn_truthy(({ PVal _l2462 = pv_name; PVal _r2462 = pn_str("print"); pn_bool(pn_eq(_l2462, _r2462)); }))) {
        if (pn_truthy(({ PVal _l2463 = pn_len(pv_ac); PVal _r2463 = pn_int(0LL); pn_bool(pn_eq(_l2463, _r2463)); }))) {
          { PVal _rv = pn_str("pn_print(NULL, 0)"); return _rv; }
        }
        { PVal _rv = ({ PVal _l2464 = ({ PVal _l2465 = ({ PVal _l2466 = ({ PVal _l2467 = pn_str("pn_print((PVal[]){"); PVal _r2467 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2467, _r2467); }); PVal _r2466 = pn_str("}, "); pn_add(_l2466, _r2466); }); PVal _r2465 = pn_to_str(pn_len(pv_ac)); pn_add(_l2465, _r2465); }); PVal _r2464 = pn_str(")"); pn_add(_l2464, _r2464); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2468 = pv_name; PVal _r2468 = pn_str("len"); pn_bool(pn_eq(_l2468, _r2468)); }))) {
        { PVal _rv = ({ PVal _l2469 = ({ PVal _l2470 = pn_str("pn_len("); PVal _r2470 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2470, _r2470); }); PVal _r2469 = pn_str(")"); pn_add(_l2469, _r2469); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2471 = pv_name; PVal _r2471 = pn_str("str"); pn_bool(pn_eq(_l2471, _r2471)); }))) {
        { PVal _rv = ({ PVal _l2472 = ({ PVal _l2473 = pn_str("pn_to_str("); PVal _r2473 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2473, _r2473); }); PVal _r2472 = pn_str(")"); pn_add(_l2472, _r2472); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2474 = pv_name; PVal _r2474 = pn_str("int"); pn_bool(pn_eq(_l2474, _r2474)); }))) {
        if (pn_truthy(({ PVal _l2475 = pn_len(pv_ac); PVal _r2475 = pn_int(2LL); pn_bool(pn_cmp(_l2475, _r2475) >= 0); }))) {
          { PVal _rv = ({ PVal _l2476 = ({ PVal _l2477 = ({ PVal _l2478 = ({ PVal _l2479 = pn_str("pn_to_int_base("); PVal _r2479 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2479, _r2479); }); PVal _r2478 = pn_str(", "); pn_add(_l2478, _r2478); }); PVal _r2477 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2477, _r2477); }); PVal _r2476 = pn_str(")"); pn_add(_l2476, _r2476); }); return _rv; }
        }
        { PVal _rv = ({ PVal _l2480 = ({ PVal _l2481 = pn_str("pn_to_int("); PVal _r2481 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2481, _r2481); }); PVal _r2480 = pn_str(")"); pn_add(_l2480, _r2480); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2482 = pv_name; PVal _r2482 = pn_str("float"); pn_bool(pn_eq(_l2482, _r2482)); }))) {
        { PVal _rv = ({ PVal _l2483 = ({ PVal _l2484 = pn_str("pn_to_float("); PVal _r2484 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2484, _r2484); }); PVal _r2483 = pn_str(")"); pn_add(_l2483, _r2483); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2485 = pv_name; PVal _r2485 = pn_str("bool"); pn_bool(pn_eq(_l2485, _r2485)); }))) {
        { PVal _rv = ({ PVal _l2486 = ({ PVal _l2487 = pn_str("pn_bool(pn_truthy("); PVal _r2487 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2487, _r2487); }); PVal _r2486 = pn_str("))"); pn_add(_l2486, _r2486); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2488 = pv_name; PVal _r2488 = pn_str("abs"); pn_bool(pn_eq(_l2488, _r2488)); }))) {
        { PVal _rv = ({ PVal _l2489 = ({ PVal _l2490 = pn_str("pn_abs("); PVal _r2490 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2490, _r2490); }); PVal _r2489 = pn_str(")"); pn_add(_l2489, _r2489); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2491 = pv_name; PVal _r2491 = pn_str("min"); pn_bool(pn_eq(_l2491, _r2491)); }))) {
        { PVal _rv = ({ PVal _l2492 = ({ PVal _l2493 = ({ PVal _l2494 = ({ PVal _l2495 = pn_str("pn_min((PVal[]){"); PVal _r2495 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2495, _r2495); }); PVal _r2494 = pn_str("}, "); pn_add(_l2494, _r2494); }); PVal _r2493 = pn_to_str(pn_len(pv_ac)); pn_add(_l2493, _r2493); }); PVal _r2492 = pn_str(")"); pn_add(_l2492, _r2492); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2496 = pv_name; PVal _r2496 = pn_str("max"); pn_bool(pn_eq(_l2496, _r2496)); }))) {
        { PVal _rv = ({ PVal _l2497 = ({ PVal _l2498 = ({ PVal _l2499 = ({ PVal _l2500 = pn_str("pn_max((PVal[]){"); PVal _r2500 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2500, _r2500); }); PVal _r2499 = pn_str("}, "); pn_add(_l2499, _r2499); }); PVal _r2498 = pn_to_str(pn_len(pv_ac)); pn_add(_l2498, _r2498); }); PVal _r2497 = pn_str(")"); pn_add(_l2497, _r2497); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2501 = pv_name; PVal _r2501 = pn_str("sum"); pn_bool(pn_eq(_l2501, _r2501)); }))) {
        { PVal _rv = ({ PVal _l2502 = ({ PVal _l2503 = pn_str("pn_sum("); PVal _r2503 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2503, _r2503); }); PVal _r2502 = pn_str(")"); pn_add(_l2502, _r2502); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2504 = pv_name; PVal _r2504 = pn_str("type_of"); pn_bool(pn_eq(_l2504, _r2504)); }))) {
        { PVal _rv = ({ PVal _l2505 = ({ PVal _l2506 = pn_str("pn_type_of("); PVal _r2506 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2506, _r2506); }); PVal _r2505 = pn_str(")"); pn_add(_l2505, _r2505); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2507 = pv_name; PVal _r2507 = pn_str("ord"); pn_bool(pn_eq(_l2507, _r2507)); }))) {
        { PVal _rv = ({ PVal _l2508 = ({ PVal _l2509 = pn_str("pn_ord("); PVal _r2509 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2509, _r2509); }); PVal _r2508 = pn_str(")"); pn_add(_l2508, _r2508); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2510 = pv_name; PVal _r2510 = pn_str("chr"); pn_bool(pn_eq(_l2510, _r2510)); }))) {
        { PVal _rv = ({ PVal _l2511 = ({ PVal _l2512 = pn_str("pn_chr("); PVal _r2512 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2512, _r2512); }); PVal _r2511 = pn_str(")"); pn_add(_l2511, _r2511); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2513 = pv_name; PVal _r2513 = pn_str("utf8_bytes"); pn_bool(pn_eq(_l2513, _r2513)); }))) {
        { PVal _rv = ({ PVal _l2514 = ({ PVal _l2515 = pn_str("pn_utf8_bytes("); PVal _r2515 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2515, _r2515); }); PVal _r2514 = pn_str(")"); pn_add(_l2514, _r2514); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2516 = pv_name; PVal _r2516 = pn_str("utf8_string"); pn_bool(pn_eq(_l2516, _r2516)); }))) {
        { PVal _rv = ({ PVal _l2517 = ({ PVal _l2518 = pn_str("pn_utf8_string("); PVal _r2518 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2518, _r2518); }); PVal _r2517 = pn_str(")"); pn_add(_l2517, _r2517); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2519 = pv_name; PVal _r2519 = pn_str("substring"); pn_bool(pn_eq(_l2519, _r2519)); }))) {
        { PVal _rv = ({ PVal _l2520 = ({ PVal _l2521 = ({ PVal _l2522 = ({ PVal _l2523 = ({ PVal _l2524 = ({ PVal _l2525 = pn_str("pn_substring("); PVal _r2525 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2525, _r2525); }); PVal _r2524 = pn_str(", "); pn_add(_l2524, _r2524); }); PVal _r2523 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2523, _r2523); }); PVal _r2522 = pn_str(", "); pn_add(_l2522, _r2522); }); PVal _r2521 = pn_get(pv_ac, pn_int(2LL)); pn_add(_l2521, _r2521); }); PVal _r2520 = pn_str(")"); pn_add(_l2520, _r2520); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2526 = pv_name; PVal _r2526 = pn_str("starts_with"); pn_bool(pn_eq(_l2526, _r2526)); }))) {
        { PVal _rv = ({ PVal _l2527 = ({ PVal _l2528 = ({ PVal _l2529 = ({ PVal _l2530 = pn_str("pn_starts_with("); PVal _r2530 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2530, _r2530); }); PVal _r2529 = pn_str(", "); pn_add(_l2529, _r2529); }); PVal _r2528 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2528, _r2528); }); PVal _r2527 = pn_str(")"); pn_add(_l2527, _r2527); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2531 = pv_name; PVal _r2531 = pn_str("ends_with"); pn_bool(pn_eq(_l2531, _r2531)); }))) {
        { PVal _rv = ({ PVal _l2532 = ({ PVal _l2533 = ({ PVal _l2534 = ({ PVal _l2535 = pn_str("pn_ends_with("); PVal _r2535 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2535, _r2535); }); PVal _r2534 = pn_str(", "); pn_add(_l2534, _r2534); }); PVal _r2533 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2533, _r2533); }); PVal _r2532 = pn_str(")"); pn_add(_l2532, _r2532); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2536 = pv_name; PVal _r2536 = pn_str("index_of"); pn_bool(pn_eq(_l2536, _r2536)); }))) {
        if (pn_truthy(({ PVal _l2537 = pn_len(pv_ac); PVal _r2537 = pn_int(3LL); pn_bool(pn_cmp(_l2537, _r2537) >= 0); }))) {
          { PVal _rv = ({ PVal _l2538 = ({ PVal _l2539 = ({ PVal _l2540 = ({ PVal _l2541 = ({ PVal _l2542 = ({ PVal _l2543 = pn_str("pn_index_of_from("); PVal _r2543 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2543, _r2543); }); PVal _r2542 = pn_str(", "); pn_add(_l2542, _r2542); }); PVal _r2541 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2541, _r2541); }); PVal _r2540 = pn_str(", "); pn_add(_l2540, _r2540); }); PVal _r2539 = pn_get(pv_ac, pn_int(2LL)); pn_add(_l2539, _r2539); }); PVal _r2538 = pn_str(")"); pn_add(_l2538, _r2538); }); return _rv; }
        }
        { PVal _rv = ({ PVal _l2544 = ({ PVal _l2545 = ({ PVal _l2546 = ({ PVal _l2547 = pn_str("pn_index_of("); PVal _r2547 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2547, _r2547); }); PVal _r2546 = pn_str(", "); pn_add(_l2546, _r2546); }); PVal _r2545 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2545, _r2545); }); PVal _r2544 = pn_str(")"); pn_add(_l2544, _r2544); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2548 = pv_name; PVal _r2548 = pn_str("trim"); pn_bool(pn_eq(_l2548, _r2548)); }))) {
        { PVal _rv = ({ PVal _l2549 = ({ PVal _l2550 = pn_str("pn_trim("); PVal _r2550 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2550, _r2550); }); PVal _r2549 = pn_str(")"); pn_add(_l2549, _r2549); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2551 = pv_name; PVal _r2551 = pn_str("lower"); pn_bool(pn_eq(_l2551, _r2551)); }))) {
        { PVal _rv = ({ PVal _l2552 = ({ PVal _l2553 = pn_str("pn_lower("); PVal _r2553 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2553, _r2553); }); PVal _r2552 = pn_str(")"); pn_add(_l2552, _r2552); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2554 = pv_name; PVal _r2554 = pn_str("upper"); pn_bool(pn_eq(_l2554, _r2554)); }))) {
        { PVal _rv = ({ PVal _l2555 = ({ PVal _l2556 = pn_str("pn_upper("); PVal _r2556 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2556, _r2556); }); PVal _r2555 = pn_str(")"); pn_add(_l2555, _r2555); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2557 = pv_name; PVal _r2557 = pn_str("replace"); pn_bool(pn_eq(_l2557, _r2557)); }))) {
        if (pn_truthy(({ PVal _l2558 = pn_len(pv_ac); PVal _r2558 = pn_int(4LL); pn_bool(pn_cmp(_l2558, _r2558) >= 0); }))) {
          { PVal _rv = ({ PVal _l2559 = ({ PVal _l2560 = ({ PVal _l2561 = ({ PVal _l2562 = ({ PVal _l2563 = ({ PVal _l2564 = ({ PVal _l2565 = ({ PVal _l2566 = pn_str("pn_replace_n("); PVal _r2566 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2566, _r2566); }); PVal _r2565 = pn_str(", "); pn_add(_l2565, _r2565); }); PVal _r2564 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2564, _r2564); }); PVal _r2563 = pn_str(", "); pn_add(_l2563, _r2563); }); PVal _r2562 = pn_get(pv_ac, pn_int(2LL)); pn_add(_l2562, _r2562); }); PVal _r2561 = pn_str(", "); pn_add(_l2561, _r2561); }); PVal _r2560 = pn_get(pv_ac, pn_int(3LL)); pn_add(_l2560, _r2560); }); PVal _r2559 = pn_str(")"); pn_add(_l2559, _r2559); }); return _rv; }
        }
        { PVal _rv = ({ PVal _l2567 = ({ PVal _l2568 = ({ PVal _l2569 = ({ PVal _l2570 = ({ PVal _l2571 = ({ PVal _l2572 = pn_str("pn_replace("); PVal _r2572 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2572, _r2572); }); PVal _r2571 = pn_str(", "); pn_add(_l2571, _r2571); }); PVal _r2570 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2570, _r2570); }); PVal _r2569 = pn_str(", "); pn_add(_l2569, _r2569); }); PVal _r2568 = pn_get(pv_ac, pn_int(2LL)); pn_add(_l2568, _r2568); }); PVal _r2567 = pn_str(")"); pn_add(_l2567, _r2567); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2573 = pv_name; PVal _r2573 = pn_str("split"); pn_bool(pn_eq(_l2573, _r2573)); }))) {
        if (pn_truthy(({ PVal _l2574 = pn_len(pv_ac); PVal _r2574 = pn_int(2LL); pn_bool(pn_cmp(_l2574, _r2574) < 0); }))) {
          { PVal _rv = ({ PVal _l2575 = ({ PVal _l2576 = pn_str("pn_split_ws("); PVal _r2576 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2576, _r2576); }); PVal _r2575 = pn_str(")"); pn_add(_l2575, _r2575); }); return _rv; }
        }
        { PVal _rv = ({ PVal _l2577 = ({ PVal _l2578 = ({ PVal _l2579 = ({ PVal _l2580 = pn_str("pn_split("); PVal _r2580 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2580, _r2580); }); PVal _r2579 = pn_str(", "); pn_add(_l2579, _r2579); }); PVal _r2578 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2578, _r2578); }); PVal _r2577 = pn_str(")"); pn_add(_l2577, _r2577); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2581 = pv_name; PVal _r2581 = pn_str("join"); pn_bool(pn_eq(_l2581, _r2581)); }))) {
        { PVal _rv = ({ PVal _l2582 = ({ PVal _l2583 = ({ PVal _l2584 = ({ PVal _l2585 = pn_str("pn_join("); PVal _r2585 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2585, _r2585); }); PVal _r2584 = pn_str(", "); pn_add(_l2584, _r2584); }); PVal _r2583 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2583, _r2583); }); PVal _r2582 = pn_str(")"); pn_add(_l2582, _r2582); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2586 = pv_name; PVal _r2586 = pn_str("range"); pn_bool(pn_eq(_l2586, _r2586)); }))) {
        { PVal _rv = ({ PVal _l2587 = ({ PVal _l2588 = ({ PVal _l2589 = ({ PVal _l2590 = pn_str("pn_range((PVal[]){"); PVal _r2590 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2590, _r2590); }); PVal _r2589 = pn_str("}, "); pn_add(_l2589, _r2589); }); PVal _r2588 = pn_to_str(pn_len(pv_ac)); pn_add(_l2588, _r2588); }); PVal _r2587 = pn_str(")"); pn_add(_l2587, _r2587); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2591 = pv_name; PVal _r2591 = pn_str("read_file"); pn_bool(pn_eq(_l2591, _r2591)); }))) {
        { PVal _rv = ({ PVal _l2592 = ({ PVal _l2593 = pn_str("pn_read_file("); PVal _r2593 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2593, _r2593); }); PVal _r2592 = pn_str(")"); pn_add(_l2592, _r2592); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2594 = pv_name; PVal _r2594 = pn_str("write_file"); pn_bool(pn_eq(_l2594, _r2594)); }))) {
        { PVal _rv = ({ PVal _l2595 = ({ PVal _l2596 = ({ PVal _l2597 = ({ PVal _l2598 = pn_str("pn_write_file("); PVal _r2598 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2598, _r2598); }); PVal _r2597 = pn_str(", "); pn_add(_l2597, _r2597); }); PVal _r2596 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2596, _r2596); }); PVal _r2595 = pn_str(")"); pn_add(_l2595, _r2595); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2599 = pv_name; PVal _r2599 = pn_str("append_file"); pn_bool(pn_eq(_l2599, _r2599)); }))) {
        { PVal _rv = ({ PVal _l2600 = ({ PVal _l2601 = ({ PVal _l2602 = ({ PVal _l2603 = pn_str("pn_append_file("); PVal _r2603 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2603, _r2603); }); PVal _r2602 = pn_str(", "); pn_add(_l2602, _r2602); }); PVal _r2601 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2601, _r2601); }); PVal _r2600 = pn_str(")"); pn_add(_l2600, _r2600); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2604 = pv_name; PVal _r2604 = pn_str("read_bytes"); pn_bool(pn_eq(_l2604, _r2604)); }))) {
        { PVal _rv = ({ PVal _l2605 = ({ PVal _l2606 = pn_str("pn_read_bytes("); PVal _r2606 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2606, _r2606); }); PVal _r2605 = pn_str(")"); pn_add(_l2605, _r2605); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2607 = pv_name; PVal _r2607 = pn_str("write_bytes"); pn_bool(pn_eq(_l2607, _r2607)); }))) {
        { PVal _rv = ({ PVal _l2608 = ({ PVal _l2609 = ({ PVal _l2610 = ({ PVal _l2611 = pn_str("pn_write_bytes("); PVal _r2611 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2611, _r2611); }); PVal _r2610 = pn_str(", "); pn_add(_l2610, _r2610); }); PVal _r2609 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2609, _r2609); }); PVal _r2608 = pn_str(")"); pn_add(_l2608, _r2608); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2612 = pv_name; PVal _r2612 = pn_str("list_dir"); pn_bool(pn_eq(_l2612, _r2612)); }))) {
        { PVal _rv = ({ PVal _l2613 = ({ PVal _l2614 = pn_str("pn_list_dir("); PVal _r2614 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2614, _r2614); }); PVal _r2613 = pn_str(")"); pn_add(_l2613, _r2613); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2615 = pv_name; PVal _r2615 = pn_str("make_dir"); pn_bool(pn_eq(_l2615, _r2615)); }))) {
        { PVal _rv = ({ PVal _l2616 = ({ PVal _l2617 = pn_str("pn_make_dir("); PVal _r2617 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2617, _r2617); }); PVal _r2616 = pn_str(")"); pn_add(_l2616, _r2616); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2618 = pv_name; PVal _r2618 = pn_str("getenv"); pn_bool(pn_eq(_l2618, _r2618)); }))) {
        { PVal _rv = ({ PVal _l2619 = ({ PVal _l2620 = pn_str("pn_getenv("); PVal _r2620 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2620, _r2620); }); PVal _r2619 = pn_str(")"); pn_add(_l2619, _r2619); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2621 = pv_name; PVal _r2621 = pn_str("getenv_or"); pn_bool(pn_eq(_l2621, _r2621)); }))) {
        { PVal _rv = ({ PVal _l2622 = ({ PVal _l2623 = ({ PVal _l2624 = ({ PVal _l2625 = pn_str("pn_getenv_or("); PVal _r2625 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2625, _r2625); }); PVal _r2624 = pn_str(", "); pn_add(_l2624, _r2624); }); PVal _r2623 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2623, _r2623); }); PVal _r2622 = pn_str(")"); pn_add(_l2622, _r2622); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2626 = pv_name; PVal _r2626 = pn_str("bit_and"); pn_bool(pn_eq(_l2626, _r2626)); }))) {
        { PVal _rv = ({ PVal _l2627 = ({ PVal _l2628 = ({ PVal _l2629 = ({ PVal _l2630 = pn_str("pn_bit_and("); PVal _r2630 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2630, _r2630); }); PVal _r2629 = pn_str(", "); pn_add(_l2629, _r2629); }); PVal _r2628 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2628, _r2628); }); PVal _r2627 = pn_str(")"); pn_add(_l2627, _r2627); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2631 = pv_name; PVal _r2631 = pn_str("bit_or"); pn_bool(pn_eq(_l2631, _r2631)); }))) {
        { PVal _rv = ({ PVal _l2632 = ({ PVal _l2633 = ({ PVal _l2634 = ({ PVal _l2635 = pn_str("pn_bit_or("); PVal _r2635 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2635, _r2635); }); PVal _r2634 = pn_str(", "); pn_add(_l2634, _r2634); }); PVal _r2633 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2633, _r2633); }); PVal _r2632 = pn_str(")"); pn_add(_l2632, _r2632); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2636 = pv_name; PVal _r2636 = pn_str("bit_xor"); pn_bool(pn_eq(_l2636, _r2636)); }))) {
        { PVal _rv = ({ PVal _l2637 = ({ PVal _l2638 = ({ PVal _l2639 = ({ PVal _l2640 = pn_str("pn_bit_xor("); PVal _r2640 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2640, _r2640); }); PVal _r2639 = pn_str(", "); pn_add(_l2639, _r2639); }); PVal _r2638 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2638, _r2638); }); PVal _r2637 = pn_str(")"); pn_add(_l2637, _r2637); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2641 = pv_name; PVal _r2641 = pn_str("bit_not"); pn_bool(pn_eq(_l2641, _r2641)); }))) {
        { PVal _rv = ({ PVal _l2642 = ({ PVal _l2643 = pn_str("pn_bit_not("); PVal _r2643 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2643, _r2643); }); PVal _r2642 = pn_str(")"); pn_add(_l2642, _r2642); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2644 = pv_name; PVal _r2644 = pn_str("bit_shl"); pn_bool(pn_eq(_l2644, _r2644)); }))) {
        { PVal _rv = ({ PVal _l2645 = ({ PVal _l2646 = ({ PVal _l2647 = ({ PVal _l2648 = pn_str("pn_bit_shl("); PVal _r2648 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2648, _r2648); }); PVal _r2647 = pn_str(", "); pn_add(_l2647, _r2647); }); PVal _r2646 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2646, _r2646); }); PVal _r2645 = pn_str(")"); pn_add(_l2645, _r2645); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2649 = pv_name; PVal _r2649 = pn_str("bit_shr"); pn_bool(pn_eq(_l2649, _r2649)); }))) {
        { PVal _rv = ({ PVal _l2650 = ({ PVal _l2651 = ({ PVal _l2652 = ({ PVal _l2653 = pn_str("pn_bit_shr("); PVal _r2653 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2653, _r2653); }); PVal _r2652 = pn_str(", "); pn_add(_l2652, _r2652); }); PVal _r2651 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2651, _r2651); }); PVal _r2650 = pn_str(")"); pn_add(_l2650, _r2650); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2654 = pv_name; PVal _r2654 = pn_str("sqrt"); pn_bool(pn_eq(_l2654, _r2654)); }))) {
        { PVal _rv = ({ PVal _l2655 = ({ PVal _l2656 = pn_str("pn_sqrt("); PVal _r2656 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2656, _r2656); }); PVal _r2655 = pn_str(")"); pn_add(_l2655, _r2655); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2657 = pv_name; PVal _r2657 = pn_str("sin"); pn_bool(pn_eq(_l2657, _r2657)); }))) {
        { PVal _rv = ({ PVal _l2658 = ({ PVal _l2659 = pn_str("pn_sin("); PVal _r2659 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2659, _r2659); }); PVal _r2658 = pn_str(")"); pn_add(_l2658, _r2658); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2660 = pv_name; PVal _r2660 = pn_str("cos"); pn_bool(pn_eq(_l2660, _r2660)); }))) {
        { PVal _rv = ({ PVal _l2661 = ({ PVal _l2662 = pn_str("pn_cos("); PVal _r2662 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2662, _r2662); }); PVal _r2661 = pn_str(")"); pn_add(_l2661, _r2661); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2663 = pv_name; PVal _r2663 = pn_str("floor"); pn_bool(pn_eq(_l2663, _r2663)); }))) {
        { PVal _rv = ({ PVal _l2664 = ({ PVal _l2665 = pn_str("pn_floor("); PVal _r2665 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2665, _r2665); }); PVal _r2664 = pn_str(")"); pn_add(_l2664, _r2664); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2666 = pv_name; PVal _r2666 = pn_str("ceil"); pn_bool(pn_eq(_l2666, _r2666)); }))) {
        { PVal _rv = ({ PVal _l2667 = ({ PVal _l2668 = pn_str("pn_ceil("); PVal _r2668 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2668, _r2668); }); PVal _r2667 = pn_str(")"); pn_add(_l2667, _r2667); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2669 = pv_name; PVal _r2669 = pn_str("exp"); pn_bool(pn_eq(_l2669, _r2669)); }))) {
        { PVal _rv = ({ PVal _l2670 = ({ PVal _l2671 = pn_str("pn_exp("); PVal _r2671 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2671, _r2671); }); PVal _r2670 = pn_str(")"); pn_add(_l2670, _r2670); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2672 = pv_name; PVal _r2672 = pn_str("log"); pn_bool(pn_eq(_l2672, _r2672)); }))) {
        { PVal _rv = ({ PVal _l2673 = ({ PVal _l2674 = pn_str("pn_log("); PVal _r2674 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2674, _r2674); }); PVal _r2673 = pn_str(")"); pn_add(_l2673, _r2673); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2675 = pv_name; PVal _r2675 = pn_str("tan"); pn_bool(pn_eq(_l2675, _r2675)); }))) {
        { PVal _rv = ({ PVal _l2676 = ({ PVal _l2677 = pn_str("pn_tan("); PVal _r2677 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2677, _r2677); }); PVal _r2676 = pn_str(")"); pn_add(_l2676, _r2676); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2678 = pv_name; PVal _r2678 = pn_str("asin"); pn_bool(pn_eq(_l2678, _r2678)); }))) {
        { PVal _rv = ({ PVal _l2679 = ({ PVal _l2680 = pn_str("pn_asin("); PVal _r2680 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2680, _r2680); }); PVal _r2679 = pn_str(")"); pn_add(_l2679, _r2679); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2681 = pv_name; PVal _r2681 = pn_str("acos"); pn_bool(pn_eq(_l2681, _r2681)); }))) {
        { PVal _rv = ({ PVal _l2682 = ({ PVal _l2683 = pn_str("pn_acos("); PVal _r2683 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2683, _r2683); }); PVal _r2682 = pn_str(")"); pn_add(_l2682, _r2682); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2684 = pv_name; PVal _r2684 = pn_str("atan"); pn_bool(pn_eq(_l2684, _r2684)); }))) {
        { PVal _rv = ({ PVal _l2685 = ({ PVal _l2686 = pn_str("pn_atan("); PVal _r2686 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2686, _r2686); }); PVal _r2685 = pn_str(")"); pn_add(_l2685, _r2685); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2687 = pv_name; PVal _r2687 = pn_str("atan2"); pn_bool(pn_eq(_l2687, _r2687)); }))) {
        { PVal _rv = ({ PVal _l2688 = ({ PVal _l2689 = ({ PVal _l2690 = ({ PVal _l2691 = pn_str("pn_atan2("); PVal _r2691 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2691, _r2691); }); PVal _r2690 = pn_str(", "); pn_add(_l2690, _r2690); }); PVal _r2689 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2689, _r2689); }); PVal _r2688 = pn_str(")"); pn_add(_l2688, _r2688); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2692 = pv_name; PVal _r2692 = pn_str("pow"); pn_bool(pn_eq(_l2692, _r2692)); }))) {
        { PVal _rv = ({ PVal _l2693 = ({ PVal _l2694 = ({ PVal _l2695 = ({ PVal _l2696 = pn_str("pn_pow("); PVal _r2696 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2696, _r2696); }); PVal _r2695 = pn_str(", "); pn_add(_l2695, _r2695); }); PVal _r2694 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2694, _r2694); }); PVal _r2693 = pn_str(")"); pn_add(_l2693, _r2693); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2697 = pv_name; PVal _r2697 = pn_str("round"); pn_bool(pn_eq(_l2697, _r2697)); }))) {
        { PVal _rv = ({ PVal _l2698 = ({ PVal _l2699 = pn_str("pn_round("); PVal _r2699 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2699, _r2699); }); PVal _r2698 = pn_str(")"); pn_add(_l2698, _r2698); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2700 = pv_name; PVal _r2700 = pn_str("tcp_listen"); pn_bool(pn_eq(_l2700, _r2700)); }))) {
        { PVal _rv = ({ PVal _l2701 = ({ PVal _l2702 = ({ PVal _l2703 = ({ PVal _l2704 = pn_str("pn_tcp_listen("); PVal _r2704 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2704, _r2704); }); PVal _r2703 = pn_str(", "); pn_add(_l2703, _r2703); }); PVal _r2702 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2702, _r2702); }); PVal _r2701 = pn_str(")"); pn_add(_l2701, _r2701); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2705 = pv_name; PVal _r2705 = pn_str("tcp_accept"); pn_bool(pn_eq(_l2705, _r2705)); }))) {
        { PVal _rv = ({ PVal _l2706 = ({ PVal _l2707 = pn_str("pn_tcp_accept("); PVal _r2707 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2707, _r2707); }); PVal _r2706 = pn_str(")"); pn_add(_l2706, _r2706); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2708 = pv_name; PVal _r2708 = pn_str("tcp_connect"); pn_bool(pn_eq(_l2708, _r2708)); }))) {
        { PVal _rv = ({ PVal _l2709 = ({ PVal _l2710 = ({ PVal _l2711 = ({ PVal _l2712 = pn_str("pn_tcp_connect("); PVal _r2712 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2712, _r2712); }); PVal _r2711 = pn_str(", "); pn_add(_l2711, _r2711); }); PVal _r2710 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2710, _r2710); }); PVal _r2709 = pn_str(")"); pn_add(_l2709, _r2709); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2713 = pv_name; PVal _r2713 = pn_str("tcp_write"); pn_bool(pn_eq(_l2713, _r2713)); }))) {
        { PVal _rv = ({ PVal _l2714 = ({ PVal _l2715 = ({ PVal _l2716 = ({ PVal _l2717 = pn_str("pn_tcp_write("); PVal _r2717 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2717, _r2717); }); PVal _r2716 = pn_str(", "); pn_add(_l2716, _r2716); }); PVal _r2715 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2715, _r2715); }); PVal _r2714 = pn_str(")"); pn_add(_l2714, _r2714); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2718 = pv_name; PVal _r2718 = pn_str("tcp_read"); pn_bool(pn_eq(_l2718, _r2718)); }))) {
        { PVal _rv = ({ PVal _l2719 = ({ PVal _l2720 = ({ PVal _l2721 = ({ PVal _l2722 = pn_str("pn_tcp_read("); PVal _r2722 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2722, _r2722); }); PVal _r2721 = pn_str(", "); pn_add(_l2721, _r2721); }); PVal _r2720 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2720, _r2720); }); PVal _r2719 = pn_str(")"); pn_add(_l2719, _r2719); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2723 = pv_name; PVal _r2723 = pn_str("tcp_close"); pn_bool(pn_eq(_l2723, _r2723)); }))) {
        { PVal _rv = ({ PVal _l2724 = ({ PVal _l2725 = pn_str("pn_tcp_close("); PVal _r2725 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2725, _r2725); }); PVal _r2724 = pn_str(")"); pn_add(_l2724, _r2724); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2726 = pv_name; PVal _r2726 = pn_str("tcp_set_timeout"); pn_bool(pn_eq(_l2726, _r2726)); }))) {
        { PVal _rv = ({ PVal _l2727 = ({ PVal _l2728 = ({ PVal _l2729 = ({ PVal _l2730 = pn_str("pn_tcp_set_timeout("); PVal _r2730 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2730, _r2730); }); PVal _r2729 = pn_str(", "); pn_add(_l2729, _r2729); }); PVal _r2728 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2728, _r2728); }); PVal _r2727 = pn_str(")"); pn_add(_l2727, _r2727); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2731 = pv_name; PVal _r2731 = pn_str("tcp_ready"); pn_bool(pn_eq(_l2731, _r2731)); }))) {
        { PVal _rv = ({ PVal _l2732 = ({ PVal _l2733 = ({ PVal _l2734 = ({ PVal _l2735 = pn_str("pn_tcp_ready("); PVal _r2735 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2735, _r2735); }); PVal _r2734 = pn_str(", "); pn_add(_l2734, _r2734); }); PVal _r2733 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2733, _r2733); }); PVal _r2732 = pn_str(")"); pn_add(_l2732, _r2732); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2736 = pv_name; PVal _r2736 = pn_str("tcp_bound_port"); pn_bool(pn_eq(_l2736, _r2736)); }))) {
        { PVal _rv = ({ PVal _l2737 = ({ PVal _l2738 = pn_str("pn_tcp_bound_port("); PVal _r2738 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2738, _r2738); }); PVal _r2737 = pn_str(")"); pn_add(_l2737, _r2737); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2739 = pv_name; PVal _r2739 = pn_str("fs_rename"); pn_bool(pn_eq(_l2739, _r2739)); }))) {
        { PVal _rv = ({ PVal _l2740 = ({ PVal _l2741 = ({ PVal _l2742 = ({ PVal _l2743 = pn_str("pn_fs_rename("); PVal _r2743 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2743, _r2743); }); PVal _r2742 = pn_str(", "); pn_add(_l2742, _r2742); }); PVal _r2741 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2741, _r2741); }); PVal _r2740 = pn_str(")"); pn_add(_l2740, _r2740); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2744 = pv_name; PVal _r2744 = pn_str("fs_is_dir"); pn_bool(pn_eq(_l2744, _r2744)); }))) {
        { PVal _rv = ({ PVal _l2745 = ({ PVal _l2746 = pn_str("pn_fs_is_dir("); PVal _r2746 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2746, _r2746); }); PVal _r2745 = pn_str(")"); pn_add(_l2745, _r2745); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2747 = pv_name; PVal _r2747 = pn_str("fs_copy"); pn_bool(pn_eq(_l2747, _r2747)); }))) {
        { PVal _rv = ({ PVal _l2748 = ({ PVal _l2749 = ({ PVal _l2750 = ({ PVal _l2751 = pn_str("pn_fs_copy("); PVal _r2751 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2751, _r2751); }); PVal _r2750 = pn_str(", "); pn_add(_l2750, _r2750); }); PVal _r2749 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2749, _r2749); }); PVal _r2748 = pn_str(")"); pn_add(_l2748, _r2748); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2752 = pv_name; PVal _r2752 = pn_str("tcp_poll_many"); pn_bool(pn_eq(_l2752, _r2752)); }))) {
        { PVal _rv = ({ PVal _l2753 = ({ PVal _l2754 = ({ PVal _l2755 = ({ PVal _l2756 = pn_str("pn_tcp_poll_many("); PVal _r2756 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2756, _r2756); }); PVal _r2755 = pn_str(", "); pn_add(_l2755, _r2755); }); PVal _r2754 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2754, _r2754); }); PVal _r2753 = pn_str(")"); pn_add(_l2753, _r2753); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2757 = pv_name; PVal _r2757 = pn_str("env_set"); pn_bool(pn_eq(_l2757, _r2757)); }))) {
        { PVal _rv = ({ PVal _l2758 = ({ PVal _l2759 = ({ PVal _l2760 = ({ PVal _l2761 = pn_str("pn_env_set("); PVal _r2761 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2761, _r2761); }); PVal _r2760 = pn_str(", "); pn_add(_l2760, _r2760); }); PVal _r2759 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2759, _r2759); }); PVal _r2758 = pn_str(")"); pn_add(_l2758, _r2758); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2762 = pv_name; PVal _r2762 = pn_str("env_unset"); pn_bool(pn_eq(_l2762, _r2762)); }))) {
        { PVal _rv = ({ PVal _l2763 = ({ PVal _l2764 = pn_str("pn_env_unset("); PVal _r2764 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2764, _r2764); }); PVal _r2763 = pn_str(")"); pn_add(_l2763, _r2763); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2765 = pv_name; PVal _r2765 = pn_str("cwd"); pn_bool(pn_eq(_l2765, _r2765)); }))) {
        { PVal _rv = pn_str("pn_cwd()"); return _rv; }
      }
      if (pn_truthy(({ PVal _l2766 = pv_name; PVal _r2766 = pn_str("chdir"); pn_bool(pn_eq(_l2766, _r2766)); }))) {
        { PVal _rv = ({ PVal _l2767 = ({ PVal _l2768 = pn_str("pn_chdir("); PVal _r2768 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2768, _r2768); }); PVal _r2767 = pn_str(")"); pn_add(_l2767, _r2767); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2769 = pv_name; PVal _r2769 = pn_str("getpid"); pn_bool(pn_eq(_l2769, _r2769)); }))) {
        { PVal _rv = pn_str("pn_getpid()"); return _rv; }
      }
      if (pn_truthy(({ PVal _l2770 = pv_name; PVal _r2770 = pn_str("mono_ns"); pn_bool(pn_eq(_l2770, _r2770)); }))) {
        { PVal _rv = pn_str("pn_mono_ns()"); return _rv; }
      }
      if (pn_truthy(({ PVal _l2771 = pv_name; PVal _r2771 = pn_str("random_bytes"); pn_bool(pn_eq(_l2771, _r2771)); }))) {
        { PVal _rv = ({ PVal _l2772 = ({ PVal _l2773 = pn_str("pn_random_bytes("); PVal _r2773 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2773, _r2773); }); PVal _r2772 = pn_str(")"); pn_add(_l2772, _r2772); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2774 = pv_name; PVal _r2774 = pn_str("random_int"); pn_bool(pn_eq(_l2774, _r2774)); }))) {
        { PVal _rv = ({ PVal _l2775 = ({ PVal _l2776 = ({ PVal _l2777 = ({ PVal _l2778 = pn_str("pn_random_int("); PVal _r2778 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2778, _r2778); }); PVal _r2777 = pn_str(", "); pn_add(_l2777, _r2777); }); PVal _r2776 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2776, _r2776); }); PVal _r2775 = pn_str(")"); pn_add(_l2775, _r2775); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2779 = pv_name; PVal _r2779 = pn_str("sleep_ms"); pn_bool(pn_eq(_l2779, _r2779)); }))) {
        { PVal _rv = ({ PVal _l2780 = ({ PVal _l2781 = pn_str("pn_sleep_ms("); PVal _r2781 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2781, _r2781); }); PVal _r2780 = pn_str(")"); pn_add(_l2780, _r2780); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2782 = pv_name; PVal _r2782 = pn_str("fs_remove"); pn_bool(pn_eq(_l2782, _r2782)); }))) {
        { PVal _rv = ({ PVal _l2783 = ({ PVal _l2784 = pn_str("pn_fs_remove("); PVal _r2784 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2784, _r2784); }); PVal _r2783 = pn_str(")"); pn_add(_l2783, _r2783); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2785 = pv_name; PVal _r2785 = pn_str("fs_size"); pn_bool(pn_eq(_l2785, _r2785)); }))) {
        { PVal _rv = ({ PVal _l2786 = ({ PVal _l2787 = pn_str("pn_fs_size("); PVal _r2787 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2787, _r2787); }); PVal _r2786 = pn_str(")"); pn_add(_l2786, _r2786); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2788 = pv_name; PVal _r2788 = pn_str("stdin_line"); pn_bool(pn_eq(_l2788, _r2788)); }))) {
        { PVal _rv = pn_str("pn_stdin_line()"); return _rv; }
      }
      if (pn_truthy(({ PVal _l2789 = pv_name; PVal _r2789 = pn_str("stdin_bytes"); pn_bool(pn_eq(_l2789, _r2789)); }))) {
        { PVal _rv = ({ PVal _l2790 = ({ PVal _l2791 = pn_str("pn_stdin_bytes("); PVal _r2791 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2791, _r2791); }); PVal _r2790 = pn_str(")"); pn_add(_l2790, _r2790); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2792 = pv_name; PVal _r2792 = pn_str("stdout_raw"); pn_bool(pn_eq(_l2792, _r2792)); }))) {
        { PVal _rv = ({ PVal _l2793 = ({ PVal _l2794 = pn_str("pn_stdout_raw("); PVal _r2794 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2794, _r2794); }); PVal _r2793 = pn_str(")"); pn_add(_l2793, _r2793); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2795 = pv_name; PVal _r2795 = pn_str("process_run"); pn_bool(pn_eq(_l2795, _r2795)); }))) {
        { PVal _rv = ({ PVal _l2796 = ({ PVal _l2797 = pn_str("pn_process_run("); PVal _r2797 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2797, _r2797); }); PVal _r2796 = pn_str(")"); pn_add(_l2796, _r2796); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2798 = pv_name; PVal _r2798 = pn_str("file_exists"); pn_bool(pn_eq(_l2798, _r2798)); }))) {
        { PVal _rv = ({ PVal _l2799 = ({ PVal _l2800 = pn_str("pn_file_exists("); PVal _r2800 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2800, _r2800); }); PVal _r2799 = pn_str(")"); pn_add(_l2799, _r2799); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2801 = pv_name; PVal _r2801 = pn_str("args"); pn_bool(pn_eq(_l2801, _r2801)); }))) {
        { PVal _rv = pn_str("pn_args()"); return _rv; }
      }
      if (pn_truthy(({ PVal _l2802 = pv_name; PVal _r2802 = pn_str("now"); pn_bool(pn_eq(_l2802, _r2802)); }))) {
        { PVal _rv = pn_str("pn_now()"); return _rv; }
      }
      if (pn_truthy(({ PVal _l2803 = pv_name; PVal _r2803 = pn_str("exit"); pn_bool(pn_eq(_l2803, _r2803)); }))) {
        if (pn_truthy(({ PVal _l2804 = pn_len(pv_ac); PVal _r2804 = pn_int(0LL); pn_bool(pn_eq(_l2804, _r2804)); }))) {
          { PVal _rv = pn_str("pn_exit(pn_int(0))"); return _rv; }
        }
        { PVal _rv = ({ PVal _l2805 = ({ PVal _l2806 = pn_str("pn_exit("); PVal _r2806 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2806, _r2806); }); PVal _r2805 = pn_str(")"); pn_add(_l2805, _r2805); }); return _rv; }
      }
      if (pn_truthy(({ PVal _a2807 = pn_dict_has(pv_state, pn_str("fn_map")); pn_truthy(_a2807) ? (pn_dict_has(pn_get(pv_state, pn_str("fn_map")), pv_name)) : _a2807; }))) {
        { PVal _rv = ({ PVal _l2808 = ({ PVal _l2809 = ({ PVal _l2810 = pf_m8_c_fn(pn_get(pn_get(pv_state, pn_str("fn_map")), pv_name)); PVal _r2810 = pn_str("("); pn_add(_l2810, _r2810); }); PVal _r2809 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2809, _r2809); }); PVal _r2808 = pn_str(")"); pn_add(_l2808, _r2808); }); return _rv; }
      }
      if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("fn_names")), pv_name))) {
        { PVal _rv = ({ PVal _l2811 = ({ PVal _l2812 = ({ PVal _l2813 = pf_m8_c_fn(pv_name); PVal _r2813 = pn_str("("); pn_add(_l2813, _r2813); }); PVal _r2812 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2812, _r2812); }); PVal _r2811 = pn_str(")"); pn_add(_l2811, _r2811); }); return _rv; }
      }
    }
  }
  { PVal _rv = pn_str("pn_null()"); return _rv; }
  return pn_null();
}

static PVal pf_m8_emit_full_stmt(PVal pv_state, PVal pv_s, PVal pv_indent, PVal pv_top_level) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l2814 = pv_k; PVal _r2814 = pn_str("Let"); pn_bool(pn_eq(_l2814, _r2814)); }))) {
    PVal pv_vexpr = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(pv_top_level)) {
      { PVal _rv = ({ PVal _l2815 = ({ PVal _l2816 = ({ PVal _l2817 = ({ PVal _l2818 = pv_indent; PVal _r2818 = pf_m8_c_var(pn_get(pv_s, pn_str("name"))); pn_add(_l2818, _r2818); }); PVal _r2817 = pn_str(" = "); pn_add(_l2817, _r2817); }); PVal _r2816 = pv_vexpr; pn_add(_l2816, _r2816); }); PVal _r2815 = pn_str(";\n"); pn_add(_l2815, _r2815); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l2819 = ({ PVal _l2820 = ({ PVal _l2821 = ({ PVal _l2822 = ({ PVal _l2823 = pv_indent; PVal _r2823 = pn_str("PVal "); pn_add(_l2823, _r2823); }); PVal _r2822 = pf_m8_c_var(pn_get(pv_s, pn_str("name"))); pn_add(_l2822, _r2822); }); PVal _r2821 = pn_str(" = "); pn_add(_l2821, _r2821); }); PVal _r2820 = pv_vexpr; pn_add(_l2820, _r2820); }); PVal _r2819 = pn_str(";\n"); pn_add(_l2819, _r2819); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2824 = pv_k; PVal _r2824 = pn_str("Assign"); pn_bool(pn_eq(_l2824, _r2824)); }))) {
    PVal pv_op = pn_get(pv_s, pn_str("op"));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    PVal pv_rhs = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _l2825 = pn_get(pv_tgt, pn_str("k")); PVal _r2825 = pn_str("Ident"); pn_bool(pn_eq(_l2825, _r2825)); }))) {
      PVal pv_vn = pf_m8_c_var(pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l2826 = pv_op; PVal _r2826 = pn_str("="); pn_bool(pn_eq(_l2826, _r2826)); }))) {
        { PVal _rv = ({ PVal _l2827 = ({ PVal _l2828 = ({ PVal _l2829 = ({ PVal _l2830 = pv_indent; PVal _r2830 = pv_vn; pn_add(_l2830, _r2830); }); PVal _r2829 = pn_str(" = "); pn_add(_l2829, _r2829); }); PVal _r2828 = pv_rhs; pn_add(_l2828, _r2828); }); PVal _r2827 = pn_str(";\n"); pn_add(_l2827, _r2827); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2831 = pv_op; PVal _r2831 = pn_str("+="); pn_bool(pn_eq(_l2831, _r2831)); }))) {
        { PVal _rv = ({ PVal _l2832 = ({ PVal _l2833 = ({ PVal _l2834 = ({ PVal _l2835 = ({ PVal _l2836 = ({ PVal _l2837 = pv_indent; PVal _r2837 = pv_vn; pn_add(_l2837, _r2837); }); PVal _r2836 = pn_str(" = pn_add("); pn_add(_l2836, _r2836); }); PVal _r2835 = pv_vn; pn_add(_l2835, _r2835); }); PVal _r2834 = pn_str(", "); pn_add(_l2834, _r2834); }); PVal _r2833 = pv_rhs; pn_add(_l2833, _r2833); }); PVal _r2832 = pn_str(");\n"); pn_add(_l2832, _r2832); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2838 = pv_op; PVal _r2838 = pn_str("-="); pn_bool(pn_eq(_l2838, _r2838)); }))) {
        { PVal _rv = ({ PVal _l2839 = ({ PVal _l2840 = ({ PVal _l2841 = ({ PVal _l2842 = ({ PVal _l2843 = ({ PVal _l2844 = pv_indent; PVal _r2844 = pv_vn; pn_add(_l2844, _r2844); }); PVal _r2843 = pn_str(" = pn_sub("); pn_add(_l2843, _r2843); }); PVal _r2842 = pv_vn; pn_add(_l2842, _r2842); }); PVal _r2841 = pn_str(", "); pn_add(_l2841, _r2841); }); PVal _r2840 = pv_rhs; pn_add(_l2840, _r2840); }); PVal _r2839 = pn_str(");\n"); pn_add(_l2839, _r2839); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2845 = pv_op; PVal _r2845 = pn_str("*="); pn_bool(pn_eq(_l2845, _r2845)); }))) {
        { PVal _rv = ({ PVal _l2846 = ({ PVal _l2847 = ({ PVal _l2848 = ({ PVal _l2849 = ({ PVal _l2850 = ({ PVal _l2851 = pv_indent; PVal _r2851 = pv_vn; pn_add(_l2851, _r2851); }); PVal _r2850 = pn_str(" = pn_mul("); pn_add(_l2850, _r2850); }); PVal _r2849 = pv_vn; pn_add(_l2849, _r2849); }); PVal _r2848 = pn_str(", "); pn_add(_l2848, _r2848); }); PVal _r2847 = pv_rhs; pn_add(_l2847, _r2847); }); PVal _r2846 = pn_str(");\n"); pn_add(_l2846, _r2846); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2852 = pv_op; PVal _r2852 = pn_str("/="); pn_bool(pn_eq(_l2852, _r2852)); }))) {
        { PVal _rv = ({ PVal _l2853 = ({ PVal _l2854 = ({ PVal _l2855 = ({ PVal _l2856 = ({ PVal _l2857 = ({ PVal _l2858 = pv_indent; PVal _r2858 = pv_vn; pn_add(_l2858, _r2858); }); PVal _r2857 = pn_str(" = pn_div("); pn_add(_l2857, _r2857); }); PVal _r2856 = pv_vn; pn_add(_l2856, _r2856); }); PVal _r2855 = pn_str(", "); pn_add(_l2855, _r2855); }); PVal _r2854 = pv_rhs; pn_add(_l2854, _r2854); }); PVal _r2853 = pn_str(");\n"); pn_add(_l2853, _r2853); }); return _rv; }
      }
    }
    if (pn_truthy(({ PVal _l2859 = pn_get(pv_tgt, pn_str("k")); PVal _r2859 = pn_str("Index"); pn_bool(pn_eq(_l2859, _r2859)); }))) {
      PVal pv_obj = pf_m8_emit_full_expr(pv_state, pn_get(pv_tgt, pn_str("obj")));
      PVal pv_idx = pf_m8_emit_full_expr(pv_state, pn_get(pv_tgt, pn_str("idx")));
      if (pn_truthy(({ PVal _l2860 = pv_op; PVal _r2860 = pn_str("="); pn_bool(pn_eq(_l2860, _r2860)); }))) {
        { PVal _rv = ({ PVal _l2861 = ({ PVal _l2862 = ({ PVal _l2863 = ({ PVal _l2864 = ({ PVal _l2865 = ({ PVal _l2866 = ({ PVal _l2867 = pv_indent; PVal _r2867 = pn_str("pn_set("); pn_add(_l2867, _r2867); }); PVal _r2866 = pv_obj; pn_add(_l2866, _r2866); }); PVal _r2865 = pn_str(", "); pn_add(_l2865, _r2865); }); PVal _r2864 = pv_idx; pn_add(_l2864, _r2864); }); PVal _r2863 = pn_str(", "); pn_add(_l2863, _r2863); }); PVal _r2862 = pv_rhs; pn_add(_l2862, _r2862); }); PVal _r2861 = pn_str(");\n"); pn_add(_l2861, _r2861); }); return _rv; }
      }
      PVal pv_t = pf_m8_next_tmp(pv_state);
      PVal pv_comb = ({ PVal _l2868 = ({ PVal _l2869 = ({ PVal _l2870 = ({ PVal _l2871 = ({ PVal _l2872 = ({ PVal _l2873 = pn_str("pn_add(pn_get(_o"); PVal _r2873 = pv_t; pn_add(_l2873, _r2873); }); PVal _r2872 = pn_str(", _i"); pn_add(_l2872, _r2872); }); PVal _r2871 = pv_t; pn_add(_l2871, _r2871); }); PVal _r2870 = pn_str("), "); pn_add(_l2870, _r2870); }); PVal _r2869 = pv_rhs; pn_add(_l2869, _r2869); }); PVal _r2868 = pn_str(")"); pn_add(_l2868, _r2868); });
      if (pn_truthy(({ PVal _l2874 = pv_op; PVal _r2874 = pn_str("-="); pn_bool(pn_eq(_l2874, _r2874)); }))) {
        pv_comb = ({ PVal _l2875 = ({ PVal _l2876 = ({ PVal _l2877 = ({ PVal _l2878 = ({ PVal _l2879 = ({ PVal _l2880 = pn_str("pn_sub(pn_get(_o"); PVal _r2880 = pv_t; pn_add(_l2880, _r2880); }); PVal _r2879 = pn_str(", _i"); pn_add(_l2879, _r2879); }); PVal _r2878 = pv_t; pn_add(_l2878, _r2878); }); PVal _r2877 = pn_str("), "); pn_add(_l2877, _r2877); }); PVal _r2876 = pv_rhs; pn_add(_l2876, _r2876); }); PVal _r2875 = pn_str(")"); pn_add(_l2875, _r2875); });
      }
      if (pn_truthy(({ PVal _l2881 = pv_op; PVal _r2881 = pn_str("*="); pn_bool(pn_eq(_l2881, _r2881)); }))) {
        pv_comb = ({ PVal _l2882 = ({ PVal _l2883 = ({ PVal _l2884 = ({ PVal _l2885 = ({ PVal _l2886 = ({ PVal _l2887 = pn_str("pn_mul(pn_get(_o"); PVal _r2887 = pv_t; pn_add(_l2887, _r2887); }); PVal _r2886 = pn_str(", _i"); pn_add(_l2886, _r2886); }); PVal _r2885 = pv_t; pn_add(_l2885, _r2885); }); PVal _r2884 = pn_str("), "); pn_add(_l2884, _r2884); }); PVal _r2883 = pv_rhs; pn_add(_l2883, _r2883); }); PVal _r2882 = pn_str(")"); pn_add(_l2882, _r2882); });
      }
      if (pn_truthy(({ PVal _l2888 = pv_op; PVal _r2888 = pn_str("/="); pn_bool(pn_eq(_l2888, _r2888)); }))) {
        pv_comb = ({ PVal _l2889 = ({ PVal _l2890 = ({ PVal _l2891 = ({ PVal _l2892 = ({ PVal _l2893 = ({ PVal _l2894 = pn_str("pn_div(pn_get(_o"); PVal _r2894 = pv_t; pn_add(_l2894, _r2894); }); PVal _r2893 = pn_str(", _i"); pn_add(_l2893, _r2893); }); PVal _r2892 = pv_t; pn_add(_l2892, _r2892); }); PVal _r2891 = pn_str("), "); pn_add(_l2891, _r2891); }); PVal _r2890 = pv_rhs; pn_add(_l2890, _r2890); }); PVal _r2889 = pn_str(")"); pn_add(_l2889, _r2889); });
      }
      { PVal _rv = ({ PVal _l2895 = ({ PVal _l2896 = ({ PVal _l2897 = ({ PVal _l2898 = ({ PVal _l2899 = ({ PVal _l2900 = ({ PVal _l2901 = ({ PVal _l2902 = ({ PVal _l2903 = ({ PVal _l2904 = ({ PVal _l2905 = ({ PVal _l2906 = ({ PVal _l2907 = ({ PVal _l2908 = ({ PVal _l2909 = pv_indent; PVal _r2909 = pn_str("{ PVal _o"); pn_add(_l2909, _r2909); }); PVal _r2908 = pv_t; pn_add(_l2908, _r2908); }); PVal _r2907 = pn_str(" = "); pn_add(_l2907, _r2907); }); PVal _r2906 = pv_obj; pn_add(_l2906, _r2906); }); PVal _r2905 = pn_str("; PVal _i"); pn_add(_l2905, _r2905); }); PVal _r2904 = pv_t; pn_add(_l2904, _r2904); }); PVal _r2903 = pn_str(" = "); pn_add(_l2903, _r2903); }); PVal _r2902 = pv_idx; pn_add(_l2902, _r2902); }); PVal _r2901 = pn_str("; pn_set(_o"); pn_add(_l2901, _r2901); }); PVal _r2900 = pv_t; pn_add(_l2900, _r2900); }); PVal _r2899 = pn_str(", _i"); pn_add(_l2899, _r2899); }); PVal _r2898 = pv_t; pn_add(_l2898, _r2898); }); PVal _r2897 = pn_str(", "); pn_add(_l2897, _r2897); }); PVal _r2896 = pv_comb; pn_add(_l2896, _r2896); }); PVal _r2895 = pn_str("); }\n"); pn_add(_l2895, _r2895); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2910 = pn_get(pv_tgt, pn_str("k")); PVal _r2910 = pn_str("Field"); pn_bool(pn_eq(_l2910, _r2910)); }))) {
      PVal pv_obj = pf_m8_emit_full_expr(pv_state, pn_get(pv_tgt, pn_str("obj")));
      PVal pv_key = ({ PVal _l2911 = ({ PVal _l2912 = pn_str("pn_str(\""); PVal _r2912 = pf_m8_c_str_escape(pn_get(pv_tgt, pn_str("name"))); pn_add(_l2912, _r2912); }); PVal _r2911 = pn_str("\")"); pn_add(_l2911, _r2911); });
      if (pn_truthy(({ PVal _l2913 = pv_op; PVal _r2913 = pn_str("="); pn_bool(pn_eq(_l2913, _r2913)); }))) {
        { PVal _rv = ({ PVal _l2914 = ({ PVal _l2915 = ({ PVal _l2916 = ({ PVal _l2917 = ({ PVal _l2918 = ({ PVal _l2919 = ({ PVal _l2920 = pv_indent; PVal _r2920 = pn_str("pn_dict_set("); pn_add(_l2920, _r2920); }); PVal _r2919 = pv_obj; pn_add(_l2919, _r2919); }); PVal _r2918 = pn_str(", "); pn_add(_l2918, _r2918); }); PVal _r2917 = pv_key; pn_add(_l2917, _r2917); }); PVal _r2916 = pn_str(", "); pn_add(_l2916, _r2916); }); PVal _r2915 = pv_rhs; pn_add(_l2915, _r2915); }); PVal _r2914 = pn_str(");\n"); pn_add(_l2914, _r2914); }); return _rv; }
      }
      PVal pv_t = pf_m8_next_tmp(pv_state);
      PVal pv_comb = ({ PVal _l2921 = ({ PVal _l2922 = ({ PVal _l2923 = ({ PVal _l2924 = ({ PVal _l2925 = ({ PVal _l2926 = pn_str("pn_add(pn_get(_o"); PVal _r2926 = pv_t; pn_add(_l2926, _r2926); }); PVal _r2925 = pn_str(", "); pn_add(_l2925, _r2925); }); PVal _r2924 = pv_key; pn_add(_l2924, _r2924); }); PVal _r2923 = pn_str("), "); pn_add(_l2923, _r2923); }); PVal _r2922 = pv_rhs; pn_add(_l2922, _r2922); }); PVal _r2921 = pn_str(")"); pn_add(_l2921, _r2921); });
      if (pn_truthy(({ PVal _l2927 = pv_op; PVal _r2927 = pn_str("-="); pn_bool(pn_eq(_l2927, _r2927)); }))) {
        pv_comb = ({ PVal _l2928 = ({ PVal _l2929 = ({ PVal _l2930 = ({ PVal _l2931 = ({ PVal _l2932 = ({ PVal _l2933 = pn_str("pn_sub(pn_get(_o"); PVal _r2933 = pv_t; pn_add(_l2933, _r2933); }); PVal _r2932 = pn_str(", "); pn_add(_l2932, _r2932); }); PVal _r2931 = pv_key; pn_add(_l2931, _r2931); }); PVal _r2930 = pn_str("), "); pn_add(_l2930, _r2930); }); PVal _r2929 = pv_rhs; pn_add(_l2929, _r2929); }); PVal _r2928 = pn_str(")"); pn_add(_l2928, _r2928); });
      }
      if (pn_truthy(({ PVal _l2934 = pv_op; PVal _r2934 = pn_str("*="); pn_bool(pn_eq(_l2934, _r2934)); }))) {
        pv_comb = ({ PVal _l2935 = ({ PVal _l2936 = ({ PVal _l2937 = ({ PVal _l2938 = ({ PVal _l2939 = ({ PVal _l2940 = pn_str("pn_mul(pn_get(_o"); PVal _r2940 = pv_t; pn_add(_l2940, _r2940); }); PVal _r2939 = pn_str(", "); pn_add(_l2939, _r2939); }); PVal _r2938 = pv_key; pn_add(_l2938, _r2938); }); PVal _r2937 = pn_str("), "); pn_add(_l2937, _r2937); }); PVal _r2936 = pv_rhs; pn_add(_l2936, _r2936); }); PVal _r2935 = pn_str(")"); pn_add(_l2935, _r2935); });
      }
      if (pn_truthy(({ PVal _l2941 = pv_op; PVal _r2941 = pn_str("/="); pn_bool(pn_eq(_l2941, _r2941)); }))) {
        pv_comb = ({ PVal _l2942 = ({ PVal _l2943 = ({ PVal _l2944 = ({ PVal _l2945 = ({ PVal _l2946 = ({ PVal _l2947 = pn_str("pn_div(pn_get(_o"); PVal _r2947 = pv_t; pn_add(_l2947, _r2947); }); PVal _r2946 = pn_str(", "); pn_add(_l2946, _r2946); }); PVal _r2945 = pv_key; pn_add(_l2945, _r2945); }); PVal _r2944 = pn_str("), "); pn_add(_l2944, _r2944); }); PVal _r2943 = pv_rhs; pn_add(_l2943, _r2943); }); PVal _r2942 = pn_str(")"); pn_add(_l2942, _r2942); });
      }
      { PVal _rv = ({ PVal _l2948 = ({ PVal _l2949 = ({ PVal _l2950 = ({ PVal _l2951 = ({ PVal _l2952 = ({ PVal _l2953 = ({ PVal _l2954 = ({ PVal _l2955 = ({ PVal _l2956 = ({ PVal _l2957 = ({ PVal _l2958 = pv_indent; PVal _r2958 = pn_str("{ PVal _o"); pn_add(_l2958, _r2958); }); PVal _r2957 = pv_t; pn_add(_l2957, _r2957); }); PVal _r2956 = pn_str(" = "); pn_add(_l2956, _r2956); }); PVal _r2955 = pv_obj; pn_add(_l2955, _r2955); }); PVal _r2954 = pn_str("; pn_dict_set(_o"); pn_add(_l2954, _r2954); }); PVal _r2953 = pv_t; pn_add(_l2953, _r2953); }); PVal _r2952 = pn_str(", "); pn_add(_l2952, _r2952); }); PVal _r2951 = pv_key; pn_add(_l2951, _r2951); }); PVal _r2950 = pn_str(", "); pn_add(_l2950, _r2950); }); PVal _r2949 = pv_comb; pn_add(_l2949, _r2949); }); PVal _r2948 = pn_str("); }\n"); pn_add(_l2948, _r2948); }); return _rv; }
    }
    { PVal _rv = pn_str(""); return _rv; }
  }
  if (pn_truthy(({ PVal _l2959 = pv_k; PVal _r2959 = pn_str("Return"); pn_bool(pn_eq(_l2959, _r2959)); }))) {
    PVal pv_pop = pn_str("");
    if (pn_truthy(({ PVal _l2960 = pn_get(pv_state, pn_str("try_depth")); PVal _r2960 = pn_int(0LL); pn_bool(pn_cmp(_l2960, _r2960) > 0); }))) {
      pv_pop = ({ PVal _l2961 = ({ PVal _l2962 = pn_str("pn_try_top -= "); PVal _r2962 = pn_to_str(pn_get(pv_state, pn_str("try_depth"))); pn_add(_l2962, _r2962); }); PVal _r2961 = pn_str("; "); pn_add(_l2961, _r2961); });
    }
    if (pn_truthy(({ PVal _l2963 = pn_get(pv_s, pn_str("val")); PVal _r2963 = pn_null(); pn_bool(pn_eq(_l2963, _r2963)); }))) {
      { PVal _rv = ({ PVal _l2964 = ({ PVal _l2965 = pv_indent; PVal _r2965 = pv_pop; pn_add(_l2965, _r2965); }); PVal _r2964 = pn_str("return pn_null();\n"); pn_add(_l2964, _r2964); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l2966 = ({ PVal _l2967 = ({ PVal _l2968 = ({ PVal _l2969 = ({ PVal _l2970 = pv_indent; PVal _r2970 = pn_str("{ PVal _rv = "); pn_add(_l2970, _r2970); }); PVal _r2969 = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l2969, _r2969); }); PVal _r2968 = pn_str("; "); pn_add(_l2968, _r2968); }); PVal _r2967 = pv_pop; pn_add(_l2967, _r2967); }); PVal _r2966 = pn_str("return _rv; }\n"); pn_add(_l2966, _r2966); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2971 = pv_k; PVal _r2971 = pn_str("Break"); pn_bool(pn_eq(_l2971, _r2971)); }))) {
    { PVal _rv = ({ PVal _l2972 = pv_indent; PVal _r2972 = pn_str("break;\n"); pn_add(_l2972, _r2972); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2973 = pv_k; PVal _r2973 = pn_str("Continue"); pn_bool(pn_eq(_l2973, _r2973)); }))) {
    { PVal _rv = ({ PVal _l2974 = pv_indent; PVal _r2974 = pn_str("continue;\n"); pn_add(_l2974, _r2974); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2975 = pv_k; PVal _r2975 = pn_str("Throw"); pn_bool(pn_eq(_l2975, _r2975)); }))) {
    { PVal _rv = ({ PVal _l2976 = ({ PVal _l2977 = ({ PVal _l2978 = pv_indent; PVal _r2978 = pn_str("pn_throw_val("); pn_add(_l2978, _r2978); }); PVal _r2977 = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l2977, _r2977); }); PVal _r2976 = pn_str(");\n"); pn_add(_l2976, _r2976); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2979 = pv_k; PVal _r2979 = pn_str("Try"); pn_bool(pn_eq(_l2979, _r2979)); }))) {
    PVal pv_t = pf_m8_next_tmp(pv_state);
    PVal pv_out = ({ PVal _l2980 = ({ PVal _l2981 = ({ PVal _l2982 = ({ PVal _l2983 = ({ PVal _l2984 = ({ PVal _l2985 = ({ PVal _l2986 = pv_indent; PVal _r2986 = pn_str("{ jmp_buf _jb"); pn_add(_l2986, _r2986); }); PVal _r2985 = pv_t; pn_add(_l2985, _r2985); }); PVal _r2984 = pn_str("; pn_try_stack[pn_try_top++] = &_jb"); pn_add(_l2984, _r2984); }); PVal _r2983 = pv_t; pn_add(_l2983, _r2983); }); PVal _r2982 = pn_str("; if (setjmp(_jb"); pn_add(_l2982, _r2982); }); PVal _r2981 = pv_t; pn_add(_l2981, _r2981); }); PVal _r2980 = pn_str(") == 0) {\n"); pn_add(_l2980, _r2980); });
    pn_set(pv_state, pn_str("try_depth"), ({ PVal _l2987 = pn_get(pv_state, pn_str("try_depth")); PVal _r2987 = pn_int(1LL); pn_add(_l2987, _r2987); }));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2988 = pv_i; PVal _r2988 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l2988, _r2988) < 0); }))) {
      pv_out = ({ PVal _l2989 = pv_out; PVal _r2989 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l2990 = pv_indent; PVal _r2990 = pn_str("  "); pn_add(_l2990, _r2990); }), pn_bool(0)); pn_add(_l2989, _r2989); });
      pv_i = ({ PVal _l2991 = pv_i; PVal _r2991 = pn_int(1LL); pn_add(_l2991, _r2991); });
    }
    pn_set(pv_state, pn_str("try_depth"), ({ PVal _l2992 = pn_get(pv_state, pn_str("try_depth")); PVal _r2992 = pn_int(1LL); pn_sub(_l2992, _r2992); }));
    pv_out = ({ PVal _l2993 = ({ PVal _l2994 = pv_out; PVal _r2994 = pv_indent; pn_add(_l2994, _r2994); }); PVal _r2993 = pn_str("  pn_try_top--;\n"); pn_add(_l2993, _r2993); });
    pv_out = ({ PVal _l2995 = ({ PVal _l2996 = pv_out; PVal _r2996 = pv_indent; pn_add(_l2996, _r2996); }); PVal _r2995 = pn_str("} else {\n"); pn_add(_l2995, _r2995); });
    pv_out = ({ PVal _l2997 = ({ PVal _l2998 = ({ PVal _l2999 = ({ PVal _l3000 = pv_out; PVal _r3000 = pv_indent; pn_add(_l3000, _r3000); }); PVal _r2999 = pn_str("  PVal "); pn_add(_l2999, _r2999); }); PVal _r2998 = pf_m8_c_var(pn_get(pv_s, pn_str("err"))); pn_add(_l2998, _r2998); }); PVal _r2997 = pn_str(" = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;\n"); pn_add(_l2997, _r2997); });
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l3001 = pv_j; PVal _r3001 = pn_len(pn_get(pv_s, pn_str("catch"))); pn_bool(pn_cmp(_l3001, _r3001) < 0); }))) {
      pv_out = ({ PVal _l3002 = pv_out; PVal _r3002 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("catch")), pv_j), ({ PVal _l3003 = pv_indent; PVal _r3003 = pn_str("  "); pn_add(_l3003, _r3003); }), pn_bool(0)); pn_add(_l3002, _r3002); });
      pv_j = ({ PVal _l3004 = pv_j; PVal _r3004 = pn_int(1LL); pn_add(_l3004, _r3004); });
    }
    { PVal _rv = ({ PVal _l3005 = ({ PVal _l3006 = pv_out; PVal _r3006 = pv_indent; pn_add(_l3006, _r3006); }); PVal _r3005 = pn_str("} }\n"); pn_add(_l3005, _r3005); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3007 = pv_k; PVal _r3007 = pn_str("Assert"); pn_bool(pn_eq(_l3007, _r3007)); }))) {
    { PVal _rv = ({ PVal _l3008 = ({ PVal _l3009 = ({ PVal _l3010 = pv_indent; PVal _r3010 = pn_str("if (!pn_truthy("); pn_add(_l3010, _r3010); }); PVal _r3009 = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l3009, _r3009); }); PVal _r3008 = pn_str(")) pn_die(\"assertion failed\");\n"); pn_add(_l3008, _r3008); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3011 = pv_k; PVal _r3011 = pn_str("If"); pn_bool(pn_eq(_l3011, _r3011)); }))) {
    PVal pv_out = ({ PVal _l3012 = ({ PVal _l3013 = ({ PVal _l3014 = pv_indent; PVal _r3014 = pn_str("if (pn_truthy("); pn_add(_l3014, _r3014); }); PVal _r3013 = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l3013, _r3013); }); PVal _r3012 = pn_str(")) {\n"); pn_add(_l3012, _r3012); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3015 = pv_i; PVal _r3015 = pn_len(pn_get(pv_s, pn_str("then"))); pn_bool(pn_cmp(_l3015, _r3015) < 0); }))) {
      pv_out = ({ PVal _l3016 = pv_out; PVal _r3016 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("then")), pv_i), ({ PVal _l3017 = pv_indent; PVal _r3017 = pn_str("  "); pn_add(_l3017, _r3017); }), pn_bool(0)); pn_add(_l3016, _r3016); });
      pv_i = ({ PVal _l3018 = pv_i; PVal _r3018 = pn_int(1LL); pn_add(_l3018, _r3018); });
    }
    pv_out = ({ PVal _l3019 = ({ PVal _l3020 = pv_out; PVal _r3020 = pv_indent; pn_add(_l3020, _r3020); }); PVal _r3019 = pn_str("}"); pn_add(_l3019, _r3019); });
    if (pn_truthy(({ PVal _l3021 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r3021 = pn_int(0LL); pn_bool(pn_cmp(_l3021, _r3021) > 0); }))) {
      pv_out = ({ PVal _l3022 = pv_out; PVal _r3022 = pn_str(" else {\n"); pn_add(_l3022, _r3022); });
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l3023 = pv_j; PVal _r3023 = pn_len(pn_get(pv_s, pn_str("else"))); pn_bool(pn_cmp(_l3023, _r3023) < 0); }))) {
        pv_out = ({ PVal _l3024 = pv_out; PVal _r3024 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("else")), pv_j), ({ PVal _l3025 = pv_indent; PVal _r3025 = pn_str("  "); pn_add(_l3025, _r3025); }), pn_bool(0)); pn_add(_l3024, _r3024); });
        pv_j = ({ PVal _l3026 = pv_j; PVal _r3026 = pn_int(1LL); pn_add(_l3026, _r3026); });
      }
      pv_out = ({ PVal _l3027 = ({ PVal _l3028 = pv_out; PVal _r3028 = pv_indent; pn_add(_l3028, _r3028); }); PVal _r3027 = pn_str("}"); pn_add(_l3027, _r3027); });
    }
    { PVal _rv = ({ PVal _l3029 = pv_out; PVal _r3029 = pn_str("\n"); pn_add(_l3029, _r3029); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3030 = pv_k; PVal _r3030 = pn_str("While"); pn_bool(pn_eq(_l3030, _r3030)); }))) {
    PVal pv_out = ({ PVal _l3031 = ({ PVal _l3032 = ({ PVal _l3033 = pv_indent; PVal _r3033 = pn_str("while (pn_truthy("); pn_add(_l3033, _r3033); }); PVal _r3032 = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l3032, _r3032); }); PVal _r3031 = pn_str(")) {\n"); pn_add(_l3031, _r3031); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3034 = pv_i; PVal _r3034 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l3034, _r3034) < 0); }))) {
      pv_out = ({ PVal _l3035 = pv_out; PVal _r3035 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l3036 = pv_indent; PVal _r3036 = pn_str("  "); pn_add(_l3036, _r3036); }), pn_bool(0)); pn_add(_l3035, _r3035); });
      pv_i = ({ PVal _l3037 = pv_i; PVal _r3037 = pn_int(1LL); pn_add(_l3037, _r3037); });
    }
    { PVal _rv = ({ PVal _l3038 = ({ PVal _l3039 = pv_out; PVal _r3039 = pv_indent; pn_add(_l3039, _r3039); }); PVal _r3038 = pn_str("}\n"); pn_add(_l3038, _r3038); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3040 = pv_k; PVal _r3040 = pn_str("For"); pn_bool(pn_eq(_l3040, _r3040)); }))) {
    PVal pv_t = pf_m8_next_tmp(pv_state);
    PVal pv_it_expr = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("iter")));
    PVal pv_out = ({ PVal _l3041 = ({ PVal _l3042 = ({ PVal _l3043 = ({ PVal _l3044 = ({ PVal _l3045 = ({ PVal _l3046 = ({ PVal _l3047 = ({ PVal _l3048 = ({ PVal _l3049 = ({ PVal _l3050 = ({ PVal _l3051 = ({ PVal _l3052 = ({ PVal _l3053 = ({ PVal _l3054 = ({ PVal _l3055 = ({ PVal _l3056 = ({ PVal _l3057 = ({ PVal _l3058 = ({ PVal _l3059 = pv_indent; PVal _r3059 = pn_str("{ PVal _it"); pn_add(_l3059, _r3059); }); PVal _r3058 = pv_t; pn_add(_l3058, _r3058); }); PVal _r3057 = pn_str(" = pn_iter_keys("); pn_add(_l3057, _r3057); }); PVal _r3056 = pv_it_expr; pn_add(_l3056, _r3056); }); PVal _r3055 = pn_str("); for (int64_t _i"); pn_add(_l3055, _r3055); }); PVal _r3054 = pv_t; pn_add(_l3054, _r3054); }); PVal _r3053 = pn_str(" = 0; _i"); pn_add(_l3053, _r3053); }); PVal _r3052 = pv_t; pn_add(_l3052, _r3052); }); PVal _r3051 = pn_str(" < _it"); pn_add(_l3051, _r3051); }); PVal _r3050 = pv_t; pn_add(_l3050, _r3050); }); PVal _r3049 = pn_str(".u.l->len; _i"); pn_add(_l3049, _r3049); }); PVal _r3048 = pv_t; pn_add(_l3048, _r3048); }); PVal _r3047 = pn_str("++) { PVal "); pn_add(_l3047, _r3047); }); PVal _r3046 = pf_m8_c_var(pn_get(pv_s, pn_str("var"))); pn_add(_l3046, _r3046); }); PVal _r3045 = pn_str(" = _it"); pn_add(_l3045, _r3045); }); PVal _r3044 = pv_t; pn_add(_l3044, _r3044); }); PVal _r3043 = pn_str(".u.l->items[_i"); pn_add(_l3043, _r3043); }); PVal _r3042 = pv_t; pn_add(_l3042, _r3042); }); PVal _r3041 = pn_str("];\n"); pn_add(_l3041, _r3041); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3060 = pv_i; PVal _r3060 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l3060, _r3060) < 0); }))) {
      pv_out = ({ PVal _l3061 = pv_out; PVal _r3061 = pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l3062 = pv_indent; PVal _r3062 = pn_str("  "); pn_add(_l3062, _r3062); }), pn_bool(0)); pn_add(_l3061, _r3061); });
      pv_i = ({ PVal _l3063 = pv_i; PVal _r3063 = pn_int(1LL); pn_add(_l3063, _r3063); });
    }
    { PVal _rv = ({ PVal _l3064 = ({ PVal _l3065 = pv_out; PVal _r3065 = pv_indent; pn_add(_l3065, _r3065); }); PVal _r3064 = pn_str("} }\n"); pn_add(_l3064, _r3064); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3066 = pv_k; PVal _r3066 = pn_str("ExprStmt"); pn_bool(pn_eq(_l3066, _r3066)); }))) {
    { PVal _rv = ({ PVal _l3067 = ({ PVal _l3068 = ({ PVal _l3069 = pv_indent; PVal _r3069 = pn_str("(void)("); pn_add(_l3069, _r3069); }); PVal _r3068 = pf_m8_emit_full_expr(pv_state, pn_get(pv_s, pn_str("expr"))); pn_add(_l3068, _r3068); }); PVal _r3067 = pn_str(");\n"); pn_add(_l3067, _r3067); }); return _rv; }
  }
  { PVal _rv = pn_str(""); return _rv; }
  return pn_null();
}

static PVal pf_m8_emit_full_bundle(PVal pv_entry_path) {
  PVal pv_visited = pn_dict_new();
  PVal pv_mod_exports = pn_dict_new();
  PVal pv_mod_counter = ({ PVal _d3070 = pn_dict_new(); pn_dict_set(_d3070, pn_str("n"), pn_int(1LL)); _d3070; });
  PVal pv_fn_nodes = pn_list_new();
  PVal pv_main_stmts = pn_list_new();
  (void)(pf_m8_collect_modules(pv_entry_path, pv_visited, pv_mod_exports, pv_mod_counter, pv_fn_nodes, pv_main_stmts, pn_bool(1)));
  PVal pv_fn_names = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3071 = pv_i; PVal _r3071 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l3071, _r3071) < 0); }))) {
    pn_set(pv_fn_names, pn_get(pn_get(pv_fn_nodes, pv_i), pn_str("name")), pn_bool(1));
    pv_i = ({ PVal _l3072 = pv_i; PVal _r3072 = pn_int(1LL); pn_add(_l3072, _r3072); });
  }
  PVal pv_state = ({ PVal _d3073 = pn_dict_new(); pn_dict_set(_d3073, pn_str("fn_names"), pv_fn_names); pn_dict_set(_d3073, pn_str("fn_map"), pn_dict_new()); pn_dict_set(_d3073, pn_str("tmp"), pn_int(0LL)); pn_dict_set(_d3073, pn_str("try_depth"), pn_int(0LL)); pn_dict_set(_d3073, pn_str("aliases"), pn_dict_new()); _d3073; });
  PVal pv_parts = pn_list_new();
  (void)(pn_list_push(pv_parts, pf_m9_runtime_c_header()));
  PVal pv_seen_globals = pn_dict_new();
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3074 = pv_i; PVal _r3074 = pn_len(pv_main_stmts); pn_bool(pn_cmp(_l3074, _r3074) < 0); }))) {
    PVal pv_ms = pn_get(pv_main_stmts, pv_i);
    if (pn_truthy(({ PVal _a3075 = ({ PVal _l3076 = pn_get(pv_ms, pn_str("k")); PVal _r3076 = pn_str("Let"); pn_bool(pn_eq(_l3076, _r3076)); }); pn_truthy(_a3075) ? (pn_bool(!pn_truthy(pn_dict_has(pv_seen_globals, pn_get(pv_ms, pn_str("name")))))) : _a3075; }))) {
      pn_set(pv_seen_globals, pn_get(pv_ms, pn_str("name")), pn_bool(1));
      (void)(pn_list_push(pv_parts, ({ PVal _l3077 = ({ PVal _l3078 = pn_str("static PVal "); PVal _r3078 = pf_m8_c_var(pn_get(pv_ms, pn_str("name"))); pn_add(_l3078, _r3078); }); PVal _r3077 = pn_str(";\n"); pn_add(_l3077, _r3077); })));
    }
    pv_i = ({ PVal _l3079 = pv_i; PVal _r3079 = pn_int(1LL); pn_add(_l3079, _r3079); });
  }
  (void)(pn_list_push(pv_parts, pn_str("\n")));
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3080 = pv_i; PVal _r3080 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l3080, _r3080) < 0); }))) {
    PVal pv_f = pn_get(pv_fn_nodes, pv_i);
    PVal pv_ps = pn_list_new();
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l3081 = pv_j; PVal _r3081 = pn_len(pn_get(pv_f, pn_str("params"))); pn_bool(pn_cmp(_l3081, _r3081) < 0); }))) {
      (void)(pn_list_push(pv_ps, ({ PVal _l3082 = pn_str("PVal "); PVal _r3082 = pf_m8_c_var(pn_get(pn_get(pn_get(pv_f, pn_str("params")), pv_j), pn_str("name"))); pn_add(_l3082, _r3082); })));
      pv_j = ({ PVal _l3083 = pv_j; PVal _r3083 = pn_int(1LL); pn_add(_l3083, _r3083); });
    }
    PVal pv_sig = pn_str("void");
    if (pn_truthy(({ PVal _l3084 = pn_len(pv_ps); PVal _r3084 = pn_int(0LL); pn_bool(pn_cmp(_l3084, _r3084) > 0); }))) {
      pv_sig = pn_join(pv_ps, pn_str(", "));
    }
    PVal pv_fn_sym = pn_get(pv_f, pn_str("name"));
    if (pn_truthy(pn_dict_has(pv_f, pn_str("_mangled")))) {
      pv_fn_sym = pn_get(pv_f, pn_str("_mangled"));
    }
    (void)(pn_list_push(pv_parts, ({ PVal _l3085 = ({ PVal _l3086 = ({ PVal _l3087 = ({ PVal _l3088 = pn_str("static PVal "); PVal _r3088 = pf_m8_c_fn(pv_fn_sym); pn_add(_l3088, _r3088); }); PVal _r3087 = pn_str("("); pn_add(_l3087, _r3087); }); PVal _r3086 = pv_sig; pn_add(_l3086, _r3086); }); PVal _r3085 = pn_str(");\n"); pn_add(_l3085, _r3085); })));
    pv_i = ({ PVal _l3089 = pv_i; PVal _r3089 = pn_int(1LL); pn_add(_l3089, _r3089); });
  }
  (void)(pn_list_push(pv_parts, pn_str("\n")));
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3090 = pv_i; PVal _r3090 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l3090, _r3090) < 0); }))) {
    PVal pv_f = pn_get(pv_fn_nodes, pv_i);
    PVal pv_ps = pn_list_new();
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l3091 = pv_j; PVal _r3091 = pn_len(pn_get(pv_f, pn_str("params"))); pn_bool(pn_cmp(_l3091, _r3091) < 0); }))) {
      (void)(pn_list_push(pv_ps, ({ PVal _l3092 = pn_str("PVal "); PVal _r3092 = pf_m8_c_var(pn_get(pn_get(pn_get(pv_f, pn_str("params")), pv_j), pn_str("name"))); pn_add(_l3092, _r3092); })));
      pv_j = ({ PVal _l3093 = pv_j; PVal _r3093 = pn_int(1LL); pn_add(_l3093, _r3093); });
    }
    PVal pv_sig = pn_str("void");
    if (pn_truthy(({ PVal _l3094 = pn_len(pv_ps); PVal _r3094 = pn_int(0LL); pn_bool(pn_cmp(_l3094, _r3094) > 0); }))) {
      pv_sig = pn_join(pv_ps, pn_str(", "));
    }
    PVal pv_fn_sym = pn_get(pv_f, pn_str("name"));
    if (pn_truthy(pn_dict_has(pv_f, pn_str("_mangled")))) {
      pv_fn_sym = pn_get(pv_f, pn_str("_mangled"));
    }
    (void)(pn_list_push(pv_parts, ({ PVal _l3095 = ({ PVal _l3096 = ({ PVal _l3097 = ({ PVal _l3098 = pn_str("static PVal "); PVal _r3098 = pf_m8_c_fn(pv_fn_sym); pn_add(_l3098, _r3098); }); PVal _r3097 = pn_str("("); pn_add(_l3097, _r3097); }); PVal _r3096 = pv_sig; pn_add(_l3096, _r3096); }); PVal _r3095 = pn_str(") {\n"); pn_add(_l3095, _r3095); })));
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
    while (pn_truthy(({ PVal _l3099 = pv_b; PVal _r3099 = pn_len(pn_get(pv_f, pn_str("body"))); pn_bool(pn_cmp(_l3099, _r3099) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_m8_emit_full_stmt(pv_state, pn_get(pn_get(pv_f, pn_str("body")), pv_b), pn_str("  "), pn_bool(0))));
      pv_b = ({ PVal _l3100 = pv_b; PVal _r3100 = pn_int(1LL); pn_add(_l3100, _r3100); });
    }
    (void)(pn_list_push(pv_parts, pn_str("  return pn_null();\n}\n\n")));
    pv_i = ({ PVal _l3101 = pv_i; PVal _r3101 = pn_int(1LL); pn_add(_l3101, _r3101); });
  }
  (void)(pn_list_push(pv_parts, pn_str("int main(int argc, char **argv) {\n")));
  (void)(pn_list_push(pv_parts, pn_str("  pn_argc = argc;\n  pn_argv = argv;\n")));
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3102 = pv_i; PVal _r3102 = pn_len(pv_main_stmts); pn_bool(pn_cmp(_l3102, _r3102) < 0); }))) {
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
    pv_i = ({ PVal _l3103 = pv_i; PVal _r3103 = pn_int(1LL); pn_add(_l3103, _r3103); });
  }
  (void)(pn_list_push(pv_parts, pn_str("  return 0;\n}\n")));
  { PVal _rv = pn_join(pv_parts, pn_str("")); return _rv; }
  return pn_null();
}

static PVal pf_m10_make_runtime(PVal pv_prog) {
  PVal pv_funcs = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3104 = pv_i; PVal _r3104 = pn_len(pn_get(pv_prog, pn_str("stmts"))); pn_bool(pn_cmp(_l3104, _r3104) < 0); }))) {
    PVal pv_s = pn_get(pn_get(pv_prog, pn_str("stmts")), pv_i);
    if (pn_truthy(({ PVal _l3105 = pn_get(pv_s, pn_str("k")); PVal _r3105 = pn_str("Fn"); pn_bool(pn_eq(_l3105, _r3105)); }))) {
      pn_set(pv_funcs, pn_get(pv_s, pn_str("name")), pv_s);
    }
    pv_i = ({ PVal _l3106 = pv_i; PVal _r3106 = pn_int(1LL); pn_add(_l3106, _r3106); });
  }
  { PVal _rv = ({ PVal _d3107 = pn_dict_new(); pn_dict_set(_d3107, pn_str("envs"), ({ PVal _l3108 = pn_list_new(); pn_list_push(_l3108, pn_dict_new()); _l3108; })); pn_dict_set(_d3107, pn_str("funcs"), pv_funcs); pn_dict_set(_d3107, pn_str("ret"), pn_bool(0)); pn_dict_set(_d3107, pn_str("ret_val"), pn_null()); pn_dict_set(_d3107, pn_str("brk"), pn_bool(0)); pn_dict_set(_d3107, pn_str("cont"), pn_bool(0)); pn_dict_set(_d3107, pn_str("throwing"), pn_bool(0)); pn_dict_set(_d3107, pn_str("err_val"), pn_null()); _d3107; }); return _rv; }
  return pn_null();
}

static PVal pf_m10_vm_env_get(PVal pv_rt, PVal pv_name) {
  PVal pv_i = ({ PVal _l3109 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3109 = pn_int(1LL); pn_sub(_l3109, _r3109); });
  while (pn_truthy(({ PVal _l3110 = pv_i; PVal _r3110 = pn_int(0LL); pn_bool(pn_cmp(_l3110, _r3110) >= 0); }))) {
    PVal pv_frame = pn_get(pn_get(pv_rt, pn_str("envs")), pv_i);
    if (pn_truthy(pn_dict_has(pv_frame, pv_name))) {
      { PVal _rv = pn_get(pv_frame, pv_name); return _rv; }
    }
    pv_i = ({ PVal _l3111 = pv_i; PVal _r3111 = pn_int(1LL); pn_sub(_l3111, _r3111); });
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_m10_vm_env_set(PVal pv_rt, PVal pv_name, PVal pv_value) {
  PVal pv_i = ({ PVal _l3112 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3112 = pn_int(1LL); pn_sub(_l3112, _r3112); });
  while (pn_truthy(({ PVal _l3113 = pv_i; PVal _r3113 = pn_int(0LL); pn_bool(pn_cmp(_l3113, _r3113) >= 0); }))) {
    PVal pv_frame = pn_get(pn_get(pv_rt, pn_str("envs")), pv_i);
    if (pn_truthy(pn_dict_has(pv_frame, pv_name))) {
      pn_set(pv_frame, pv_name, pv_value);
      return pn_null();
    }
    pv_i = ({ PVal _l3114 = pv_i; PVal _r3114 = pn_int(1LL); pn_sub(_l3114, _r3114); });
  }
  pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l3115 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3115 = pn_int(1LL); pn_sub(_l3115, _r3115); })), pv_name, pv_value);
  return pn_null();
}

static PVal pf_m10_run_block(PVal pv_rt, PVal pv_stmts) {
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3116 = pv_i; PVal _r3116 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3116, _r3116) < 0); }))) {
    (void)(pf_m10_run_stmt(pv_rt, pn_get(pv_stmts, pv_i)));
    if (pn_truthy(({ PVal _o3117 = ({ PVal _o3118 = ({ PVal _o3119 = pn_get(pv_rt, pn_str("ret")); pn_truthy(_o3119) ? _o3119 : (pn_get(pv_rt, pn_str("brk"))); }); pn_truthy(_o3118) ? _o3118 : (pn_get(pv_rt, pn_str("cont"))); }); pn_truthy(_o3117) ? _o3117 : (pn_get(pv_rt, pn_str("throwing"))); }))) {
      return pn_null();
    }
    pv_i = ({ PVal _l3120 = pv_i; PVal _r3120 = pn_int(1LL); pn_add(_l3120, _r3120); });
  }
  return pn_null();
}

static PVal pf_m10_run_stmt(PVal pv_rt, PVal pv_s) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l3121 = pv_k; PVal _r3121 = pn_str("Let"); pn_bool(pn_eq(_l3121, _r3121)); }))) {
    pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l3122 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3122 = pn_int(1LL); pn_sub(_l3122, _r3122); })), pn_get(pv_s, pn_str("name")), pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3123 = pv_k; PVal _r3123 = pn_str("Assign"); pn_bool(pn_eq(_l3123, _r3123)); }))) {
    PVal pv_val = pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("val")));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    PVal pv_op = pn_get(pv_s, pn_str("op"));
    if (pn_truthy(({ PVal _l3124 = pn_get(pv_tgt, pn_str("k")); PVal _r3124 = pn_str("Ident"); pn_bool(pn_eq(_l3124, _r3124)); }))) {
      PVal pv_cur = pf_m10_vm_env_get(pv_rt, pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l3125 = pv_op; PVal _r3125 = pn_str("="); pn_bool(pn_eq(_l3125, _r3125)); }))) {
        (void)(pf_m10_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), pv_val));
      } else {
        if (pn_truthy(({ PVal _l3126 = pv_op; PVal _r3126 = pn_str("+="); pn_bool(pn_eq(_l3126, _r3126)); }))) {
          (void)(pf_m10_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l3127 = pv_cur; PVal _r3127 = pv_val; pn_add(_l3127, _r3127); })));
        } else {
          if (pn_truthy(({ PVal _l3128 = pv_op; PVal _r3128 = pn_str("-="); pn_bool(pn_eq(_l3128, _r3128)); }))) {
            (void)(pf_m10_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l3129 = pv_cur; PVal _r3129 = pv_val; pn_sub(_l3129, _r3129); })));
          } else {
            if (pn_truthy(({ PVal _l3130 = pv_op; PVal _r3130 = pn_str("*="); pn_bool(pn_eq(_l3130, _r3130)); }))) {
              (void)(pf_m10_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l3131 = pv_cur; PVal _r3131 = pv_val; pn_mul(_l3131, _r3131); })));
            } else {
              if (pn_truthy(({ PVal _l3132 = pv_op; PVal _r3132 = pn_str("/="); pn_bool(pn_eq(_l3132, _r3132)); }))) {
                (void)(pf_m10_vm_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l3133 = pv_cur; PVal _r3133 = pv_val; pn_div(_l3133, _r3133); })));
              }
            }
          }
        }
      }
    } else {
      if (pn_truthy(({ PVal _l3134 = pn_get(pv_tgt, pn_str("k")); PVal _r3134 = pn_str("Index"); pn_bool(pn_eq(_l3134, _r3134)); }))) {
        PVal pv_obj = pf_m10_eval_expr(pv_rt, pn_get(pv_tgt, pn_str("obj")));
        PVal pv_idx = pf_m10_eval_expr(pv_rt, pn_get(pv_tgt, pn_str("idx")));
        if (pn_truthy(({ PVal _l3135 = pv_op; PVal _r3135 = pn_str("="); pn_bool(pn_eq(_l3135, _r3135)); }))) {
          pn_set(pv_obj, pv_idx, pv_val);
        } else {
          if (pn_truthy(({ PVal _l3136 = pv_op; PVal _r3136 = pn_str("+="); pn_bool(pn_eq(_l3136, _r3136)); }))) {
            pn_set(pv_obj, pv_idx, ({ PVal _l3137 = pn_get(pv_obj, pv_idx); PVal _r3137 = pv_val; pn_add(_l3137, _r3137); }));
          } else {
            if (pn_truthy(({ PVal _l3138 = pv_op; PVal _r3138 = pn_str("-="); pn_bool(pn_eq(_l3138, _r3138)); }))) {
              pn_set(pv_obj, pv_idx, ({ PVal _l3139 = pn_get(pv_obj, pv_idx); PVal _r3139 = pv_val; pn_sub(_l3139, _r3139); }));
            } else {
              if (pn_truthy(({ PVal _l3140 = pv_op; PVal _r3140 = pn_str("*="); pn_bool(pn_eq(_l3140, _r3140)); }))) {
                pn_set(pv_obj, pv_idx, ({ PVal _l3141 = pn_get(pv_obj, pv_idx); PVal _r3141 = pv_val; pn_mul(_l3141, _r3141); }));
              } else {
                if (pn_truthy(({ PVal _l3142 = pv_op; PVal _r3142 = pn_str("/="); pn_bool(pn_eq(_l3142, _r3142)); }))) {
                  pn_set(pv_obj, pv_idx, ({ PVal _l3143 = pn_get(pv_obj, pv_idx); PVal _r3143 = pv_val; pn_div(_l3143, _r3143); }));
                }
              }
            }
          }
        }
      } else {
        if (pn_truthy(({ PVal _l3144 = pn_get(pv_tgt, pn_str("k")); PVal _r3144 = pn_str("Field"); pn_bool(pn_eq(_l3144, _r3144)); }))) {
          PVal pv_obj = pf_m10_eval_expr(pv_rt, pn_get(pv_tgt, pn_str("obj")));
          PVal pv_key = pn_get(pv_tgt, pn_str("name"));
          if (pn_truthy(({ PVal _l3145 = pv_op; PVal _r3145 = pn_str("="); pn_bool(pn_eq(_l3145, _r3145)); }))) {
            pn_set(pv_obj, pv_key, pv_val);
          } else {
            if (pn_truthy(({ PVal _l3146 = pv_op; PVal _r3146 = pn_str("+="); pn_bool(pn_eq(_l3146, _r3146)); }))) {
              pn_set(pv_obj, pv_key, ({ PVal _l3147 = pn_get(pv_obj, pv_key); PVal _r3147 = pv_val; pn_add(_l3147, _r3147); }));
            } else {
              if (pn_truthy(({ PVal _l3148 = pv_op; PVal _r3148 = pn_str("-="); pn_bool(pn_eq(_l3148, _r3148)); }))) {
                pn_set(pv_obj, pv_key, ({ PVal _l3149 = pn_get(pv_obj, pv_key); PVal _r3149 = pv_val; pn_sub(_l3149, _r3149); }));
              } else {
                if (pn_truthy(({ PVal _l3150 = pv_op; PVal _r3150 = pn_str("*="); pn_bool(pn_eq(_l3150, _r3150)); }))) {
                  pn_set(pv_obj, pv_key, ({ PVal _l3151 = pn_get(pv_obj, pv_key); PVal _r3151 = pv_val; pn_mul(_l3151, _r3151); }));
                } else {
                  if (pn_truthy(({ PVal _l3152 = pv_op; PVal _r3152 = pn_str("/="); pn_bool(pn_eq(_l3152, _r3152)); }))) {
                    pn_set(pv_obj, pv_key, ({ PVal _l3153 = pn_get(pv_obj, pv_key); PVal _r3153 = pv_val; pn_div(_l3153, _r3153); }));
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
  if (pn_truthy(({ PVal _l3154 = pv_k; PVal _r3154 = pn_str("Return"); pn_bool(pn_eq(_l3154, _r3154)); }))) {
    if (pn_truthy(({ PVal _l3155 = pn_get(pv_s, pn_str("val")); PVal _r3155 = pn_null(); pn_bool(!pn_eq(_l3155, _r3155)); }))) {
      pn_set(pv_rt, pn_str("ret_val"), pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))));
    } else {
      pn_set(pv_rt, pn_str("ret_val"), pn_null());
    }
    pn_set(pv_rt, pn_str("ret"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3156 = pv_k; PVal _r3156 = pn_str("Break"); pn_bool(pn_eq(_l3156, _r3156)); }))) {
    pn_set(pv_rt, pn_str("brk"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3157 = pv_k; PVal _r3157 = pn_str("Continue"); pn_bool(pn_eq(_l3157, _r3157)); }))) {
    pn_set(pv_rt, pn_str("cont"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3158 = pv_k; PVal _r3158 = pn_str("If"); pn_bool(pn_eq(_l3158, _r3158)); }))) {
    if (pn_truthy(pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("cond"))))) {
      (void)(pf_m10_run_block(pv_rt, pn_get(pv_s, pn_str("then"))));
    } else {
      if (pn_truthy(({ PVal _l3159 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r3159 = pn_int(0LL); pn_bool(pn_cmp(_l3159, _r3159) > 0); }))) {
        (void)(pf_m10_run_block(pv_rt, pn_get(pv_s, pn_str("else"))));
      }
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3160 = pv_k; PVal _r3160 = pn_str("While"); pn_bool(pn_eq(_l3160, _r3160)); }))) {
    while (pn_truthy(pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("cond"))))) {
      (void)(pf_m10_run_block(pv_rt, pn_get(pv_s, pn_str("body"))));
      if (pn_truthy(({ PVal _o3161 = pn_get(pv_rt, pn_str("ret")); pn_truthy(_o3161) ? _o3161 : (pn_get(pv_rt, pn_str("throwing"))); }))) {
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
  if (pn_truthy(({ PVal _l3162 = pv_k; PVal _r3162 = pn_str("For"); pn_bool(pn_eq(_l3162, _r3162)); }))) {
    PVal pv_iter = pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("iter")));
    if (pn_truthy(({ PVal _l3163 = pn_type_of(pv_iter); PVal _r3163 = pn_str("dict"); pn_bool(pn_eq(_l3163, _r3163)); }))) {
      pv_iter = pn_keys(pv_iter);
    }
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3164 = pv_i; PVal _r3164 = pn_len(pv_iter); pn_bool(pn_cmp(_l3164, _r3164) < 0); }))) {
      pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l3165 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3165 = pn_int(1LL); pn_sub(_l3165, _r3165); })), pn_get(pv_s, pn_str("var")), pn_get(pv_iter, pv_i));
      (void)(pf_m10_run_block(pv_rt, pn_get(pv_s, pn_str("body"))));
      if (pn_truthy(({ PVal _o3166 = pn_get(pv_rt, pn_str("ret")); pn_truthy(_o3166) ? _o3166 : (pn_get(pv_rt, pn_str("throwing"))); }))) {
        return pn_null();
      }
      if (pn_truthy(pn_get(pv_rt, pn_str("brk")))) {
        pn_set(pv_rt, pn_str("brk"), pn_bool(0));
        break;
      }
      if (pn_truthy(pn_get(pv_rt, pn_str("cont")))) {
        pn_set(pv_rt, pn_str("cont"), pn_bool(0));
      }
      pv_i = ({ PVal _l3167 = pv_i; PVal _r3167 = pn_int(1LL); pn_add(_l3167, _r3167); });
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3168 = pv_k; PVal _r3168 = pn_str("Throw"); pn_bool(pn_eq(_l3168, _r3168)); }))) {
    pn_set(pv_rt, pn_str("err_val"), pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))));
    pn_set(pv_rt, pn_str("throwing"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3169 = pv_k; PVal _r3169 = pn_str("Try"); pn_bool(pn_eq(_l3169, _r3169)); }))) {
    (void)(pf_m10_run_block(pv_rt, pn_get(pv_s, pn_str("body"))));
    if (pn_truthy(pn_get(pv_rt, pn_str("throwing")))) {
      PVal pv_err = pn_get(pv_rt, pn_str("err_val"));
      pn_set(pv_rt, pn_str("throwing"), pn_bool(0));
      pn_set(pv_rt, pn_str("err_val"), pn_null());
      if (pn_truthy(({ PVal _l3170 = pn_len(pn_get(pv_s, pn_str("catch"))); PVal _r3170 = pn_int(0LL); pn_bool(pn_cmp(_l3170, _r3170) > 0); }))) {
        pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l3171 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r3171 = pn_int(1LL); pn_sub(_l3171, _r3171); })), pn_get(pv_s, pn_str("err")), pv_err);
        (void)(pf_m10_run_block(pv_rt, pn_get(pv_s, pn_str("catch"))));
      }
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3172 = pv_k; PVal _r3172 = pn_str("Assert"); pn_bool(pn_eq(_l3172, _r3172)); }))) {
    if (pn_truthy(pn_bool(!pn_truthy(pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))))))) {
      (void)(pn_print((PVal[]){({ PVal _l3173 = pn_str("assertion failed at line "); PVal _r3173 = pn_to_str(pn_get(pv_s, pn_str("line"))); pn_add(_l3173, _r3173); })}, 1));
      (void)(pn_exit(pn_int(1LL)));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l3174 = pv_k; PVal _r3174 = pn_str("ExprStmt"); pn_bool(pn_eq(_l3174, _r3174)); }))) {
    (void)(pf_m10_eval_expr(pv_rt, pn_get(pv_s, pn_str("expr"))));
    return pn_null();
  }
  return pn_null();
}

static PVal pf_m10_eval_expr(PVal pv_rt, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _o3175 = ({ PVal _o3176 = ({ PVal _o3177 = ({ PVal _l3178 = pv_k; PVal _r3178 = pn_str("Int"); pn_bool(pn_eq(_l3178, _r3178)); }); pn_truthy(_o3177) ? _o3177 : (({ PVal _l3179 = pv_k; PVal _r3179 = pn_str("Float"); pn_bool(pn_eq(_l3179, _r3179)); })); }); pn_truthy(_o3176) ? _o3176 : (({ PVal _l3180 = pv_k; PVal _r3180 = pn_str("Str"); pn_bool(pn_eq(_l3180, _r3180)); })); }); pn_truthy(_o3175) ? _o3175 : (({ PVal _l3181 = pv_k; PVal _r3181 = pn_str("Bool"); pn_bool(pn_eq(_l3181, _r3181)); })); }))) {
    { PVal _rv = pn_get(pv_e, pn_str("v")); return _rv; }
  }
  if (pn_truthy(({ PVal _l3182 = pv_k; PVal _r3182 = pn_str("Null"); pn_bool(pn_eq(_l3182, _r3182)); }))) {
    { PVal _rv = pn_null(); return _rv; }
  }
  if (pn_truthy(({ PVal _l3183 = pv_k; PVal _r3183 = pn_str("Ident"); pn_bool(pn_eq(_l3183, _r3183)); }))) {
    { PVal _rv = pf_m10_vm_env_get(pv_rt, pn_get(pv_e, pn_str("name"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l3184 = pv_k; PVal _r3184 = pn_str("Array"); pn_bool(pn_eq(_l3184, _r3184)); }))) {
    PVal pv_out = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3185 = pv_i; PVal _r3185 = pn_len(pn_get(pv_e, pn_str("items"))); pn_bool(pn_cmp(_l3185, _r3185) < 0); }))) {
      (void)(pn_list_push(pv_out, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("items")), pv_i))));
      pv_i = ({ PVal _l3186 = pv_i; PVal _r3186 = pn_int(1LL); pn_add(_l3186, _r3186); });
    }
    { PVal _rv = pv_out; return _rv; }
  }
  if (pn_truthy(({ PVal _l3187 = pv_k; PVal _r3187 = pn_str("Dict"); pn_bool(pn_eq(_l3187, _r3187)); }))) {
    PVal pv_out = pn_dict_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3188 = pv_i; PVal _r3188 = pn_len(pn_get(pv_e, pn_str("entries"))); pn_bool(pn_cmp(_l3188, _r3188) < 0); }))) {
      PVal pv_pair = pn_get(pn_get(pv_e, pn_str("entries")), pv_i);
      pn_set(pv_out, pf_m10_eval_expr(pv_rt, pn_get(pv_pair, pn_int(0LL))), pf_m10_eval_expr(pv_rt, pn_get(pv_pair, pn_int(1LL))));
      pv_i = ({ PVal _l3189 = pv_i; PVal _r3189 = pn_int(1LL); pn_add(_l3189, _r3189); });
    }
    { PVal _rv = pv_out; return _rv; }
  }
  if (pn_truthy(({ PVal _l3190 = pv_k; PVal _r3190 = pn_str("Un"); pn_bool(pn_eq(_l3190, _r3190)); }))) {
    PVal pv_val = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l3191 = pn_get(pv_e, pn_str("op")); PVal _r3191 = pn_str("not"); pn_bool(pn_eq(_l3191, _r3191)); }))) {
      { PVal _rv = pn_bool(!pn_truthy(pv_val)); return _rv; }
    }
    { PVal _rv = pn_neg(pv_val); return _rv; }
  }
  if (pn_truthy(({ PVal _l3192 = pv_k; PVal _r3192 = pn_str("Bin"); pn_bool(pn_eq(_l3192, _r3192)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _l3193 = pv_op; PVal _r3193 = pn_str("and"); pn_bool(pn_eq(_l3193, _r3193)); }))) {
      PVal pv_lv = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("l")));
      if (pn_truthy(pn_bool(!pn_truthy(pv_lv)))) {
        { PVal _rv = pn_bool(0); return _rv; }
      }
      { PVal _rv = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("r"))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3194 = pv_op; PVal _r3194 = pn_str("or"); pn_bool(pn_eq(_l3194, _r3194)); }))) {
      PVal pv_lv = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("l")));
      if (pn_truthy(pv_lv)) {
        { PVal _rv = pn_bool(1); return _rv; }
      }
      { PVal _rv = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("r"))); return _rv; }
    }
    PVal pv_l = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("l")));
    PVal pv_r = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _l3195 = pv_op; PVal _r3195 = pn_str("+"); pn_bool(pn_eq(_l3195, _r3195)); }))) {
      { PVal _rv = ({ PVal _l3196 = pv_l; PVal _r3196 = pv_r; pn_add(_l3196, _r3196); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3197 = pv_op; PVal _r3197 = pn_str("-"); pn_bool(pn_eq(_l3197, _r3197)); }))) {
      { PVal _rv = ({ PVal _l3198 = pv_l; PVal _r3198 = pv_r; pn_sub(_l3198, _r3198); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3199 = pv_op; PVal _r3199 = pn_str("*"); pn_bool(pn_eq(_l3199, _r3199)); }))) {
      { PVal _rv = ({ PVal _l3200 = pv_l; PVal _r3200 = pv_r; pn_mul(_l3200, _r3200); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3201 = pv_op; PVal _r3201 = pn_str("/"); pn_bool(pn_eq(_l3201, _r3201)); }))) {
      if (pn_truthy(({ PVal _o3202 = ({ PVal _l3203 = pn_type_of(pv_l); PVal _r3203 = pn_str("float"); pn_bool(pn_eq(_l3203, _r3203)); }); pn_truthy(_o3202) ? _o3202 : (({ PVal _l3204 = pn_type_of(pv_r); PVal _r3204 = pn_str("float"); pn_bool(pn_eq(_l3204, _r3204)); })); }))) {
        { PVal _rv = ({ PVal _l3205 = pn_to_float(pv_l); PVal _r3205 = pn_to_float(pv_r); pn_div(_l3205, _r3205); }); return _rv; }
      }
      { PVal _rv = ({ PVal _l3206 = pv_l; PVal _r3206 = pv_r; pn_fdiv(_l3206, _r3206); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3207 = pv_op; PVal _r3207 = pn_str("div"); pn_bool(pn_eq(_l3207, _r3207)); }))) {
      { PVal _rv = ({ PVal _l3208 = pv_l; PVal _r3208 = pv_r; pn_fdiv(_l3208, _r3208); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3209 = pv_op; PVal _r3209 = pn_str("%"); pn_bool(pn_eq(_l3209, _r3209)); }))) {
      { PVal _rv = ({ PVal _l3210 = pv_l; PVal _r3210 = pv_r; pn_mod(_l3210, _r3210); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3211 = pv_op; PVal _r3211 = pn_str("=="); pn_bool(pn_eq(_l3211, _r3211)); }))) {
      { PVal _rv = ({ PVal _l3212 = pv_l; PVal _r3212 = pv_r; pn_bool(pn_eq(_l3212, _r3212)); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3213 = pv_op; PVal _r3213 = pn_str("!="); pn_bool(pn_eq(_l3213, _r3213)); }))) {
      { PVal _rv = ({ PVal _l3214 = pv_l; PVal _r3214 = pv_r; pn_bool(!pn_eq(_l3214, _r3214)); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3215 = pv_op; PVal _r3215 = pn_str("<"); pn_bool(pn_eq(_l3215, _r3215)); }))) {
      { PVal _rv = ({ PVal _l3216 = pv_l; PVal _r3216 = pv_r; pn_bool(pn_cmp(_l3216, _r3216) < 0); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3217 = pv_op; PVal _r3217 = pn_str("<="); pn_bool(pn_eq(_l3217, _r3217)); }))) {
      { PVal _rv = ({ PVal _l3218 = pv_l; PVal _r3218 = pv_r; pn_bool(pn_cmp(_l3218, _r3218) <= 0); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3219 = pv_op; PVal _r3219 = pn_str(">"); pn_bool(pn_eq(_l3219, _r3219)); }))) {
      { PVal _rv = ({ PVal _l3220 = pv_l; PVal _r3220 = pv_r; pn_bool(pn_cmp(_l3220, _r3220) > 0); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3221 = pv_op; PVal _r3221 = pn_str(">="); pn_bool(pn_eq(_l3221, _r3221)); }))) {
      { PVal _rv = ({ PVal _l3222 = pv_l; PVal _r3222 = pv_r; pn_bool(pn_cmp(_l3222, _r3222) >= 0); }); return _rv; }
    }
  }
  if (pn_truthy(({ PVal _l3223 = pv_k; PVal _r3223 = pn_str("Index"); pn_bool(pn_eq(_l3223, _r3223)); }))) {
    { PVal _rv = pn_get(pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("obj"))), pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("idx")))); return _rv; }
  }
  if (pn_truthy(({ PVal _l3224 = pv_k; PVal _r3224 = pn_str("Slice"); pn_bool(pn_eq(_l3224, _r3224)); }))) {
    PVal pv_obj = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("obj")));
    PVal pv_n = pn_len(pv_obj);
    PVal pv_st = pn_int(0LL);
    if (pn_truthy(({ PVal _l3225 = pn_get(pv_e, pn_str("start")); PVal _r3225 = pn_null(); pn_bool(!pn_eq(_l3225, _r3225)); }))) {
      pv_st = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("start")));
    }
    PVal pv_en = pv_n;
    if (pn_truthy(({ PVal _l3226 = pn_get(pv_e, pn_str("end")); PVal _r3226 = pn_null(); pn_bool(!pn_eq(_l3226, _r3226)); }))) {
      pv_en = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("end")));
    }
    if (pn_truthy(({ PVal _l3227 = pv_st; PVal _r3227 = pn_int(0LL); pn_bool(pn_cmp(_l3227, _r3227) < 0); }))) {
      pv_st = ({ PVal _l3228 = pv_st; PVal _r3228 = pv_n; pn_add(_l3228, _r3228); });
    }
    if (pn_truthy(({ PVal _l3229 = pv_en; PVal _r3229 = pn_int(0LL); pn_bool(pn_cmp(_l3229, _r3229) < 0); }))) {
      pv_en = ({ PVal _l3230 = pv_en; PVal _r3230 = pv_n; pn_add(_l3230, _r3230); });
    }
    if (pn_truthy(({ PVal _l3231 = pv_st; PVal _r3231 = pn_int(0LL); pn_bool(pn_cmp(_l3231, _r3231) < 0); }))) {
      pv_st = pn_int(0LL);
    }
    if (pn_truthy(({ PVal _l3232 = pv_st; PVal _r3232 = pv_n; pn_bool(pn_cmp(_l3232, _r3232) > 0); }))) {
      pv_st = pv_n;
    }
    if (pn_truthy(({ PVal _l3233 = pv_en; PVal _r3233 = pn_int(0LL); pn_bool(pn_cmp(_l3233, _r3233) < 0); }))) {
      pv_en = pn_int(0LL);
    }
    if (pn_truthy(({ PVal _l3234 = pv_en; PVal _r3234 = pv_n; pn_bool(pn_cmp(_l3234, _r3234) > 0); }))) {
      pv_en = pv_n;
    }
    if (pn_truthy(({ PVal _l3235 = pn_type_of(pv_obj); PVal _r3235 = pn_str("string"); pn_bool(pn_eq(_l3235, _r3235)); }))) {
      if (pn_truthy(({ PVal _l3236 = pv_en; PVal _r3236 = pv_st; pn_bool(pn_cmp(_l3236, _r3236) <= 0); }))) {
        { PVal _rv = pn_str(""); return _rv; }
      }
      { PVal _rv = pn_substring(pv_obj, pv_st, pv_en); return _rv; }
    }
    PVal pv_out = pn_list_new();
    PVal pv_si = pv_st;
    while (pn_truthy(({ PVal _l3237 = pv_si; PVal _r3237 = pv_en; pn_bool(pn_cmp(_l3237, _r3237) < 0); }))) {
      (void)(pn_list_push(pv_out, pn_get(pv_obj, pv_si)));
      pv_si = ({ PVal _l3238 = pv_si; PVal _r3238 = pn_int(1LL); pn_add(_l3238, _r3238); });
    }
    { PVal _rv = pv_out; return _rv; }
  }
  if (pn_truthy(({ PVal _l3239 = pv_k; PVal _r3239 = pn_str("Field"); pn_bool(pn_eq(_l3239, _r3239)); }))) {
    { PVal _rv = pn_get(pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("obj"))), pn_get(pv_e, pn_str("name"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l3240 = pv_k; PVal _r3240 = pn_str("Call"); pn_bool(pn_eq(_l3240, _r3240)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_vals = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3241 = pv_i; PVal _r3241 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l3241, _r3241) < 0); }))) {
      (void)(pn_list_push(pv_vals, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pv_i))));
      pv_i = ({ PVal _l3242 = pv_i; PVal _r3242 = pn_int(1LL); pn_add(_l3242, _r3242); });
    }
    if (pn_truthy(({ PVal _l3243 = pn_get(pv_callee, pn_str("k")); PVal _r3243 = pn_str("Ident"); pn_bool(pn_eq(_l3243, _r3243)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(({ PVal _l3244 = pv_name; PVal _r3244 = pn_str("print"); pn_bool(pn_eq(_l3244, _r3244)); }))) {
        PVal pv_parts = pn_list_new();
        PVal pv_j = pn_int(0LL);
        while (pn_truthy(({ PVal _l3245 = pv_j; PVal _r3245 = pn_len(pv_vals); pn_bool(pn_cmp(_l3245, _r3245) < 0); }))) {
          (void)(pn_list_push(pv_parts, pn_to_str(pn_get(pv_vals, pv_j))));
          pv_j = ({ PVal _l3246 = pv_j; PVal _r3246 = pn_int(1LL); pn_add(_l3246, _r3246); });
        }
        (void)(pn_print((PVal[]){pn_join(pv_parts, pn_str(" "))}, 1));
        { PVal _rv = pn_null(); return _rv; }
      }
      if (pn_truthy(({ PVal _l3247 = pv_name; PVal _r3247 = pn_str("len"); pn_bool(pn_eq(_l3247, _r3247)); }))) {
        { PVal _rv = pn_len(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3248 = pv_name; PVal _r3248 = pn_str("str"); pn_bool(pn_eq(_l3248, _r3248)); }))) {
        { PVal _rv = pn_to_str(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3249 = pv_name; PVal _r3249 = pn_str("int"); pn_bool(pn_eq(_l3249, _r3249)); }))) {
        if (pn_truthy(({ PVal _l3250 = pn_len(pv_vals); PVal _r3250 = pn_int(2LL); pn_bool(pn_cmp(_l3250, _r3250) >= 0); }))) {
          { PVal _rv = pn_to_int_base(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
        }
        { PVal _rv = pn_to_int(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3251 = pv_name; PVal _r3251 = pn_str("float"); pn_bool(pn_eq(_l3251, _r3251)); }))) {
        { PVal _rv = pn_to_float(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3252 = pv_name; PVal _r3252 = pn_str("bool"); pn_bool(pn_eq(_l3252, _r3252)); }))) {
        { PVal _rv = pn_bool(pn_truthy(pn_get(pv_vals, pn_int(0LL)))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3253 = pv_name; PVal _r3253 = pn_str("abs"); pn_bool(pn_eq(_l3253, _r3253)); }))) {
        { PVal _rv = pn_abs(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3254 = pv_name; PVal _r3254 = pn_str("min"); pn_bool(pn_eq(_l3254, _r3254)); }))) {
        PVal pv_m = pn_get(pv_vals, pn_int(0LL));
        PVal pv_mi = pn_int(1LL);
        while (pn_truthy(({ PVal _l3255 = pv_mi; PVal _r3255 = pn_len(pv_vals); pn_bool(pn_cmp(_l3255, _r3255) < 0); }))) {
          if (pn_truthy(({ PVal _l3256 = pn_get(pv_vals, pv_mi); PVal _r3256 = pv_m; pn_bool(pn_cmp(_l3256, _r3256) < 0); }))) {
            pv_m = pn_get(pv_vals, pv_mi);
          }
          pv_mi = ({ PVal _l3257 = pv_mi; PVal _r3257 = pn_int(1LL); pn_add(_l3257, _r3257); });
        }
        { PVal _rv = pv_m; return _rv; }
      }
      if (pn_truthy(({ PVal _l3258 = pv_name; PVal _r3258 = pn_str("max"); pn_bool(pn_eq(_l3258, _r3258)); }))) {
        PVal pv_mx = pn_get(pv_vals, pn_int(0LL));
        PVal pv_xi = pn_int(1LL);
        while (pn_truthy(({ PVal _l3259 = pv_xi; PVal _r3259 = pn_len(pv_vals); pn_bool(pn_cmp(_l3259, _r3259) < 0); }))) {
          if (pn_truthy(({ PVal _l3260 = pn_get(pv_vals, pv_xi); PVal _r3260 = pv_mx; pn_bool(pn_cmp(_l3260, _r3260) > 0); }))) {
            pv_mx = pn_get(pv_vals, pv_xi);
          }
          pv_xi = ({ PVal _l3261 = pv_xi; PVal _r3261 = pn_int(1LL); pn_add(_l3261, _r3261); });
        }
        { PVal _rv = pv_mx; return _rv; }
      }
      if (pn_truthy(({ PVal _l3262 = pv_name; PVal _r3262 = pn_str("sum"); pn_bool(pn_eq(_l3262, _r3262)); }))) {
        PVal pv_total = pn_int(0LL);
        PVal pv_si = pn_int(0LL);
        while (pn_truthy(({ PVal _l3263 = pv_si; PVal _r3263 = pn_len(pn_get(pv_vals, pn_int(0LL))); pn_bool(pn_cmp(_l3263, _r3263) < 0); }))) {
          pv_total = ({ PVal _l3264 = pv_total; PVal _r3264 = pn_get(pn_get(pv_vals, pn_int(0LL)), pv_si); pn_add(_l3264, _r3264); });
          pv_si = ({ PVal _l3265 = pv_si; PVal _r3265 = pn_int(1LL); pn_add(_l3265, _r3265); });
        }
        { PVal _rv = pv_total; return _rv; }
      }
      if (pn_truthy(({ PVal _l3266 = pv_name; PVal _r3266 = pn_str("ord"); pn_bool(pn_eq(_l3266, _r3266)); }))) {
        { PVal _rv = pn_ord(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3267 = pv_name; PVal _r3267 = pn_str("chr"); pn_bool(pn_eq(_l3267, _r3267)); }))) {
        { PVal _rv = pn_chr(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3268 = pv_name; PVal _r3268 = pn_str("substring"); pn_bool(pn_eq(_l3268, _r3268)); }))) {
        { PVal _rv = pn_substring(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)), pn_get(pv_vals, pn_int(2LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3269 = pv_name; PVal _r3269 = pn_str("index_of"); pn_bool(pn_eq(_l3269, _r3269)); }))) {
        if (pn_truthy(({ PVal _l3270 = pn_len(pv_vals); PVal _r3270 = pn_int(3LL); pn_bool(pn_cmp(_l3270, _r3270) >= 0); }))) {
          { PVal _rv = pn_index_of_from(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)), pn_get(pv_vals, pn_int(2LL))); return _rv; }
        }
        { PVal _rv = pn_index_of(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3271 = pv_name; PVal _r3271 = pn_str("starts_with"); pn_bool(pn_eq(_l3271, _r3271)); }))) {
        { PVal _rv = pn_starts_with(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3272 = pv_name; PVal _r3272 = pn_str("ends_with"); pn_bool(pn_eq(_l3272, _r3272)); }))) {
        { PVal _rv = pn_ends_with(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3273 = pv_name; PVal _r3273 = pn_str("trim"); pn_bool(pn_eq(_l3273, _r3273)); }))) {
        { PVal _rv = pn_trim(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3274 = pv_name; PVal _r3274 = pn_str("lower"); pn_bool(pn_eq(_l3274, _r3274)); }))) {
        { PVal _rv = pn_lower(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3275 = pv_name; PVal _r3275 = pn_str("upper"); pn_bool(pn_eq(_l3275, _r3275)); }))) {
        { PVal _rv = pn_upper(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3276 = pv_name; PVal _r3276 = pn_str("replace"); pn_bool(pn_eq(_l3276, _r3276)); }))) {
        if (pn_truthy(({ PVal _l3277 = pn_len(pv_vals); PVal _r3277 = pn_int(4LL); pn_bool(pn_cmp(_l3277, _r3277) >= 0); }))) {
          { PVal _rv = pn_replace_n(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)), pn_get(pv_vals, pn_int(2LL)), pn_get(pv_vals, pn_int(3LL))); return _rv; }
        }
        { PVal _rv = pn_replace(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)), pn_get(pv_vals, pn_int(2LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3278 = pv_name; PVal _r3278 = pn_str("split"); pn_bool(pn_eq(_l3278, _r3278)); }))) {
        if (pn_truthy(({ PVal _l3279 = pn_len(pv_vals); PVal _r3279 = pn_int(2LL); pn_bool(pn_cmp(_l3279, _r3279) < 0); }))) {
          PVal pv_s = pn_get(pv_vals, pn_int(0LL));
          PVal pv_parts = pn_list_new();
          PVal pv_cur = pn_str("");
          PVal pv_wi = pn_int(0LL);
          while (pn_truthy(({ PVal _l3280 = pv_wi; PVal _r3280 = pn_len(pv_s); pn_bool(pn_cmp(_l3280, _r3280) < 0); }))) {
            PVal pv_ch = pn_get(pv_s, pv_wi);
            if (pn_truthy(({ PVal _o3281 = ({ PVal _o3282 = ({ PVal _o3283 = ({ PVal _l3284 = pv_ch; PVal _r3284 = pn_str(" "); pn_bool(pn_eq(_l3284, _r3284)); }); pn_truthy(_o3283) ? _o3283 : (({ PVal _l3285 = pv_ch; PVal _r3285 = pn_str("\t"); pn_bool(pn_eq(_l3285, _r3285)); })); }); pn_truthy(_o3282) ? _o3282 : (({ PVal _l3286 = pv_ch; PVal _r3286 = pn_str("\n"); pn_bool(pn_eq(_l3286, _r3286)); })); }); pn_truthy(_o3281) ? _o3281 : (({ PVal _l3287 = pv_ch; PVal _r3287 = pn_str("\r"); pn_bool(pn_eq(_l3287, _r3287)); })); }))) {
              if (pn_truthy(({ PVal _l3288 = pn_len(pv_cur); PVal _r3288 = pn_int(0LL); pn_bool(pn_cmp(_l3288, _r3288) > 0); }))) {
                (void)(pn_list_push(pv_parts, pv_cur));
                pv_cur = pn_str("");
              }
            } else {
              pv_cur = ({ PVal _l3289 = pv_cur; PVal _r3289 = pv_ch; pn_add(_l3289, _r3289); });
            }
            pv_wi = ({ PVal _l3290 = pv_wi; PVal _r3290 = pn_int(1LL); pn_add(_l3290, _r3290); });
          }
          if (pn_truthy(({ PVal _l3291 = pn_len(pv_cur); PVal _r3291 = pn_int(0LL); pn_bool(pn_cmp(_l3291, _r3291) > 0); }))) {
            (void)(pn_list_push(pv_parts, pv_cur));
          }
          { PVal _rv = pv_parts; return _rv; }
        }
        { PVal _rv = pn_split(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3292 = pv_name; PVal _r3292 = pn_str("join"); pn_bool(pn_eq(_l3292, _r3292)); }))) {
        if (pn_truthy(({ PVal _l3293 = pn_len(pv_vals); PVal _r3293 = pn_int(2LL); pn_bool(pn_cmp(_l3293, _r3293) < 0); }))) {
          { PVal _rv = pn_join(pn_get(pv_vals, pn_int(0LL)), pn_str(" ")); return _rv; }
        }
        { PVal _rv = pn_join(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3294 = pv_name; PVal _r3294 = pn_str("type_of"); pn_bool(pn_eq(_l3294, _r3294)); }))) {
        { PVal _rv = pn_type_of(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3295 = pv_name; PVal _r3295 = pn_str("sqrt"); pn_bool(pn_eq(_l3295, _r3295)); }))) {
        { PVal _rv = pn_sqrt(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3296 = pv_name; PVal _r3296 = pn_str("sin"); pn_bool(pn_eq(_l3296, _r3296)); }))) {
        { PVal _rv = pn_sin(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3297 = pv_name; PVal _r3297 = pn_str("cos"); pn_bool(pn_eq(_l3297, _r3297)); }))) {
        { PVal _rv = pn_cos(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3298 = pv_name; PVal _r3298 = pn_str("tan"); pn_bool(pn_eq(_l3298, _r3298)); }))) {
        { PVal _rv = pn_tan(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3299 = pv_name; PVal _r3299 = pn_str("asin"); pn_bool(pn_eq(_l3299, _r3299)); }))) {
        { PVal _rv = pn_asin(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3300 = pv_name; PVal _r3300 = pn_str("acos"); pn_bool(pn_eq(_l3300, _r3300)); }))) {
        { PVal _rv = pn_acos(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3301 = pv_name; PVal _r3301 = pn_str("atan"); pn_bool(pn_eq(_l3301, _r3301)); }))) {
        { PVal _rv = pn_atan(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3302 = pv_name; PVal _r3302 = pn_str("atan2"); pn_bool(pn_eq(_l3302, _r3302)); }))) {
        { PVal _rv = pn_atan2(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3303 = pv_name; PVal _r3303 = pn_str("pow"); pn_bool(pn_eq(_l3303, _r3303)); }))) {
        { PVal _rv = pn_pow(pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3304 = pv_name; PVal _r3304 = pn_str("floor"); pn_bool(pn_eq(_l3304, _r3304)); }))) {
        { PVal _rv = pn_floor(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3305 = pv_name; PVal _r3305 = pn_str("ceil"); pn_bool(pn_eq(_l3305, _r3305)); }))) {
        { PVal _rv = pn_ceil(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3306 = pv_name; PVal _r3306 = pn_str("round"); pn_bool(pn_eq(_l3306, _r3306)); }))) {
        { PVal _rv = pn_round(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3307 = pv_name; PVal _r3307 = pn_str("exp"); pn_bool(pn_eq(_l3307, _r3307)); }))) {
        { PVal _rv = pn_exp(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3308 = pv_name; PVal _r3308 = pn_str("log"); pn_bool(pn_eq(_l3308, _r3308)); }))) {
        { PVal _rv = pn_log(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l3309 = pv_name; PVal _r3309 = pn_str("range"); pn_bool(pn_eq(_l3309, _r3309)); }))) {
        if (pn_truthy(({ PVal _l3310 = pn_len(pv_vals); PVal _r3310 = pn_int(1LL); pn_bool(pn_eq(_l3310, _r3310)); }))) {
          { PVal _rv = pn_range((PVal[]){pn_get(pv_vals, pn_int(0LL))}, 1); return _rv; }
        }
        if (pn_truthy(({ PVal _l3311 = pn_len(pv_vals); PVal _r3311 = pn_int(2LL); pn_bool(pn_eq(_l3311, _r3311)); }))) {
          { PVal _rv = pn_range((PVal[]){pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))}, 2); return _rv; }
        }
        { PVal _rv = pn_range((PVal[]){pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)), pn_get(pv_vals, pn_int(2LL))}, 3); return _rv; }
      }
      if (pn_truthy(pn_dict_has(pn_get(pv_rt, pn_str("funcs")), pv_name))) {
        PVal pv_fn_node = pn_get(pn_get(pv_rt, pn_str("funcs")), pv_name);
        PVal pv_frame = pn_dict_new();
        PVal pv_p = pn_int(0LL);
        while (pn_truthy(({ PVal _l3312 = pv_p; PVal _r3312 = pn_len(pn_get(pv_fn_node, pn_str("params"))); pn_bool(pn_cmp(_l3312, _r3312) < 0); }))) {
          pn_set(pv_frame, pn_get(pn_get(pn_get(pv_fn_node, pn_str("params")), pv_p), pn_str("name")), pn_get(pv_vals, pv_p));
          pv_p = ({ PVal _l3313 = pv_p; PVal _r3313 = pn_int(1LL); pn_add(_l3313, _r3313); });
        }
        (void)(pn_list_push(pn_get(pv_rt, pn_str("envs")), pv_frame));
        (void)(pf_m10_run_block(pv_rt, pn_get(pv_fn_node, pn_str("body"))));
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
  if (pn_truthy(({ PVal _l3314 = pv_k; PVal _r3314 = pn_str("Method"); pn_bool(pn_eq(_l3314, _r3314)); }))) {
    PVal pv_obj = pf_m10_eval_expr(pv_rt, pn_get(pv_e, pn_str("obj")));
    PVal pv_mname = pn_get(pv_e, pn_str("name"));
    if (pn_truthy(({ PVal _l3315 = pv_mname; PVal _r3315 = pn_str("push"); pn_bool(pn_eq(_l3315, _r3315)); }))) {
      (void)(pn_list_push(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))));
      { PVal _rv = pn_null(); return _rv; }
    }
    if (pn_truthy(({ PVal _l3316 = pv_mname; PVal _r3316 = pn_str("pop"); pn_bool(pn_eq(_l3316, _r3316)); }))) {
      { PVal _rv = pn_list_pop(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l3317 = pv_mname; PVal _r3317 = pn_str("len"); pn_bool(pn_eq(_l3317, _r3317)); }))) {
      { PVal _rv = pn_len(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l3318 = pv_mname; PVal _r3318 = pn_str("has"); pn_bool(pn_eq(_l3318, _r3318)); }))) {
      { PVal _rv = pn_dict_has(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3319 = pv_mname; PVal _r3319 = pn_str("upper"); pn_bool(pn_eq(_l3319, _r3319)); }))) {
      { PVal _rv = pn_upper(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l3320 = pv_mname; PVal _r3320 = pn_str("lower"); pn_bool(pn_eq(_l3320, _r3320)); }))) {
      { PVal _rv = pn_lower(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l3321 = pv_mname; PVal _r3321 = pn_str("trim"); pn_bool(pn_eq(_l3321, _r3321)); }))) {
      { PVal _rv = pn_trim(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l3322 = pv_mname; PVal _r3322 = pn_str("split"); pn_bool(pn_eq(_l3322, _r3322)); }))) {
      if (pn_truthy(({ PVal _l3323 = pn_len(pn_get(pv_e, pn_str("args"))); PVal _r3323 = pn_int(0LL); pn_bool(pn_eq(_l3323, _r3323)); }))) {
        { PVal _rv = pn_split(pv_obj, pn_str(" ")); return _rv; }
      }
      { PVal _rv = pn_split(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3324 = pv_mname; PVal _r3324 = pn_str("join"); pn_bool(pn_eq(_l3324, _r3324)); }))) {
      if (pn_truthy(({ PVal _l3325 = pn_len(pn_get(pv_e, pn_str("args"))); PVal _r3325 = pn_int(0LL); pn_bool(pn_eq(_l3325, _r3325)); }))) {
        { PVal _rv = pn_join(pv_obj, pn_str(" ")); return _rv; }
      }
      { PVal _rv = pn_join(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3326 = pv_mname; PVal _r3326 = pn_str("replace"); pn_bool(pn_eq(_l3326, _r3326)); }))) {
      { PVal _rv = pn_replace(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))), pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(1LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3327 = pv_mname; PVal _r3327 = pn_str("index_of"); pn_bool(pn_eq(_l3327, _r3327)); }))) {
      { PVal _rv = pn_index_of(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3328 = pv_mname; PVal _r3328 = pn_str("starts_with"); pn_bool(pn_eq(_l3328, _r3328)); }))) {
      { PVal _rv = pn_starts_with(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3329 = pv_mname; PVal _r3329 = pn_str("ends_with"); pn_bool(pn_eq(_l3329, _r3329)); }))) {
      { PVal _rv = pn_ends_with(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3330 = pv_mname; PVal _r3330 = pn_str("keys"); pn_bool(pn_eq(_l3330, _r3330)); }))) {
      { PVal _rv = pn_keys(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l3331 = pv_mname; PVal _r3331 = pn_str("values"); pn_bool(pn_eq(_l3331, _r3331)); }))) {
      { PVal _rv = pn_values(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l3332 = pv_mname; PVal _r3332 = pn_str("reverse"); pn_bool(pn_eq(_l3332, _r3332)); }))) {
      { PVal _rv = pn_reverse(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l3333 = pv_mname; PVal _r3333 = pn_str("sort"); pn_bool(pn_eq(_l3333, _r3333)); }))) {
      { PVal _rv = pn_sort(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l3334 = pv_mname; PVal _r3334 = pn_str("extend"); pn_bool(pn_eq(_l3334, _r3334)); }))) {
      { PVal _rv = pn_extend(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l3335 = pv_mname; PVal _r3335 = pn_str("remove"); pn_bool(pn_eq(_l3335, _r3335)); }))) {
      { PVal _rv = pn_remove(pv_obj, pf_m10_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_m10_execute(PVal pv_prog) {
  PVal pv_rt = pf_m10_make_runtime(pv_prog);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3336 = pv_i; PVal _r3336 = pn_len(pn_get(pv_prog, pn_str("stmts"))); pn_bool(pn_cmp(_l3336, _r3336) < 0); }))) {
    PVal pv_s = pn_get(pn_get(pv_prog, pn_str("stmts")), pv_i);
    if (pn_truthy(({ PVal _a3337 = ({ PVal _a3338 = ({ PVal _l3339 = pn_get(pv_s, pn_str("k")); PVal _r3339 = pn_str("Fn"); pn_bool(!pn_eq(_l3339, _r3339)); }); pn_truthy(_a3338) ? (({ PVal _l3340 = pn_get(pv_s, pn_str("k")); PVal _r3340 = pn_str("Struct"); pn_bool(!pn_eq(_l3340, _r3340)); })) : _a3338; }); pn_truthy(_a3337) ? (({ PVal _l3341 = pn_get(pv_s, pn_str("k")); PVal _r3341 = pn_str("Import"); pn_bool(!pn_eq(_l3341, _r3341)); })) : _a3337; }))) {
      (void)(pf_m10_run_stmt(pv_rt, pv_s));
      if (pn_truthy(({ PVal _o3342 = pn_get(pv_rt, pn_str("ret")); pn_truthy(_o3342) ? _o3342 : (pn_get(pv_rt, pn_str("throwing"))); }))) {
        break;
      }
    }
    pv_i = ({ PVal _l3343 = pv_i; PVal _r3343 = pn_int(1LL); pn_add(_l3343, _r3343); });
  }
  if (pn_truthy(pn_get(pv_rt, pn_str("throwing")))) {
    (void)(pn_print((PVal[]){({ PVal _l3344 = pn_str("uncaught error: "); PVal _r3344 = pn_to_str(pn_get(pv_rt, pn_str("err_val"))); pn_add(_l3344, _r3344); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  return pn_null();
}

static PVal pf_m10_vm_new_session(void) {
  { PVal _rv = ({ PVal _d3345 = pn_dict_new(); pn_dict_set(_d3345, pn_str("envs"), ({ PVal _l3346 = pn_list_new(); pn_list_push(_l3346, pn_dict_new()); _l3346; })); pn_dict_set(_d3345, pn_str("funcs"), pn_dict_new()); pn_dict_set(_d3345, pn_str("ret"), pn_bool(0)); pn_dict_set(_d3345, pn_str("ret_val"), pn_null()); pn_dict_set(_d3345, pn_str("brk"), pn_bool(0)); pn_dict_set(_d3345, pn_str("cont"), pn_bool(0)); pn_dict_set(_d3345, pn_str("throwing"), pn_bool(0)); pn_dict_set(_d3345, pn_str("err_val"), pn_null()); _d3345; }); return _rv; }
  return pn_null();
}

static PVal pf_m10_vm_eval_program(PVal pv_rt, PVal pv_prog) {
  PVal pv_last = pn_null();
  PVal pv_i = pn_int(0LL);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  while (pn_truthy(({ PVal _l3347 = pv_i; PVal _r3347 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3347, _r3347) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l3348 = pn_get(pv_s, pn_str("k")); PVal _r3348 = pn_str("Fn"); pn_bool(pn_eq(_l3348, _r3348)); }))) {
      pn_set(pn_get(pv_rt, pn_str("funcs")), pn_get(pv_s, pn_str("name")), pv_s);
      pv_last = pn_null();
    } else {
      if (pn_truthy(({ PVal _l3349 = pn_get(pv_s, pn_str("k")); PVal _r3349 = pn_str("ExprStmt"); pn_bool(pn_eq(_l3349, _r3349)); }))) {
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
      { PVal _rv = ({ PVal _d3350 = pn_dict_new(); pn_dict_set(_d3350, pn_str("ok"), pn_bool(0)); pn_dict_set(_d3350, pn_str("err"), pv_err); _d3350; }); return _rv; }
    }
    pv_i = ({ PVal _l3351 = pv_i; PVal _r3351 = pn_int(1LL); pn_add(_l3351, _r3351); });
  }
  { PVal _rv = ({ PVal _d3352 = pn_dict_new(); pn_dict_set(_d3352, pn_str("ok"), pn_bool(1)); pn_dict_set(_d3352, pn_str("value"), pv_last); _d3352; }); return _rv; }
  return pn_null();
}

static PVal pf_m12_web_runtime_js(void) {
  PVal pv_s = pn_str("");
  pv_s = ({ PVal _l3353 = pv_s; PVal _r3353 = pn_str("// Pano WebGL2 + browser runtime (Pano 3D).\n// Generated by Pano toolchain: pano web / pano emit-js.\n(function () {\n  \"use strict\";\n\n  function fmt(v) {\n    if (v === null || v === undefined) return \"null\";\n    if (typeof v === \"boolean\") return v ? \"true\" : \"false\";\n    if (typeof v === \"number\") {\n      if (Number.isInteger(v)) return String(v);\n      return String(Number(v.toPrecision(15)));\n    }\n    if (typeof v === \"string\") return v;\n    if (Array.isArray(v)) {\n      var parts = [];\n      for (var i = 0; i < v.length; i++) parts.push(fmt(v[i]));\n      return \"[\" + parts.join(\", \") + \"]\";\n    }\n    if (typeof v === \"object\") {\n      var keys = Object.keys(v);\n      var out = [];\n      for (var k = 0; k < keys.length; k++) out.push(keys[k] + \": \" + fmt(v[keys[k]]));\n      return \"{\" + out.join(\", \") + \"}\";\n    }\n    return String(v);\n  }\n  function truthy(v) {\n    if (v === null || v === undefined || v === false) return false;\n    if (typeof v === \"number\") return v !== 0 && !Number.isNaN(v);\n    if (typeof v === \"string\") return v.length > 0;\n    return true;\n  }\n  function deepEq(a, b) {\n    if (a === b) return true;\n    if (a === null || b === null || a === undefined || b === undefined) return false;\n    if (Array.isArray(a) && Array.isArray(b)) {\n      if (a.length !== b.length) return false;\n      for (var i = 0; i < a.length; i++) if (!deepEq(a[i], b[i])) return false;\n      return true;\n    }\n    if (typeof a === \"object\" && typeof b === \"object\" && !Array.isArray(a) && !Array.isArray(b)) {\n      var ka = Object.keys(a), kb = Object.keys(b);\n      if (ka.length !== kb.length) return false;\n      for (var j = 0; j < ka.length; j++) {\n        if (!Object.prototype.hasOwnProperty.call(b, ka[j])) return false;\n        if (!deepEq(a[ka[j]], b[ka[j]])) return false;\n      }\n      return true;\n    }\n    return false;\n  }\n  function num(v) {\n    if (typeof v === \"number\") return v;\n    if (typeof v === \"boolean\") return v ? 1 : 0;\n    if (typeof v === \"string\") return Number(v);\n    return 0;\n  }\n  function add(a, b) {\n    if (typeof a === \"string\" || typeof b === \"string\") return fmt(a) + fmt(b);\n    return num(a) + num(b);\n  }\n  function sub(a, b) { return num(a) - num(b); }\n  function mul(a, b) { return num(a) * num(b); }\n  function div(a, b) {\n    var x = num(a), y = num(b);\n    if (y === 0) throw new Error(\"division by zero\");\n    if (Number.isInteger(x) && Number.isInteger(y)) return Math.floor(x / y);\n    return x / y;\n  }\n  function fdiv(a, b) {\n    var x = num(a), y = num(b);\n    if (y === 0) throw new Error(\"division by zero\");\n    return x / y;\n  }\n  function idiv(a, b) {\n    var x = num(a), y = num(b);\n    if (y === 0) throw new Error(\"division by zero\");\n    return Math.floor(x / y);\n  }\n  function mod(a, b) {\n    var x = num(a), y = num(b);\n    if (y === 0) throw new Error(\"modulo by zero\");\n    if (Number.isInteger(x) && Number.isInteger(y)) {\n      var r = ((x % y) + y) % y;\n      return r;\n    }\n    return x % y;\n  }\n  function cmp(a, b) {\n    if (typeof a === \"string\" && typeof b === \"string\") return a < b ? -1 : (a > b ? 1 : 0);\n    var x = num(a), y = num(b);\n    return x < y ? -1 : (x > y ? 1 : 0);\n  }\n  function get(obj, idx) {\n    if (obj === null || obj === undefined) return null;\n    if (typeof obj === \"string\") {\n      var i = num(idx);\n      if (i < 0) i = obj.length + i;\n      var c = obj.charAt(i);\n      return c === \"\" ? null : c;\n    }\n"); pn_add(_l3353, _r3353); });
  pv_s = ({ PVal _l3354 = pv_s; PVal _r3354 = pn_str("    if (Array.isArray(obj)) {\n      var j = num(idx);\n      if (j < 0) j = obj.length + j;\n      return j >= 0 && j < obj.length ? obj[j] : null;\n    }\n    if (typeof obj === \"object\") {\n      var key = String(idx);\n      return Object.prototype.hasOwnProperty.call(obj, key) ? obj[key] : null;\n    }\n    return null;\n  }\n  function slice(obj, start, end) {\n    if (obj === null || obj === undefined) return null;\n    if (typeof obj === \"string\") {\n      var cps = Array.from(obj);\n      var n = cps.length;\n      var s = (start === null || start === undefined) ? 0 : Math.trunc(num(start));\n      var e = (end === null || end === undefined) ? n : Math.trunc(num(end));\n      if (s < 0) s += n;\n      if (e < 0) e += n;\n      if (s < 0) s = 0; else if (s > n) s = n;\n      if (e < 0) e = 0; else if (e > n) e = n;\n      return s >= e ? \"\" : cps.slice(s, e).join(\"\");\n    }\n    if (Array.isArray(obj)) {\n      var an = obj.length;\n      var as = (start === null || start === undefined) ? 0 : Math.trunc(num(start));\n      var ae = (end === null || end === undefined) ? an : Math.trunc(num(end));\n      if (as < 0) as += an;\n      if (ae < 0) ae += an;\n      if (as < 0) as = 0; else if (as > an) as = an;\n      if (ae < 0) ae = 0; else if (ae > an) ae = an;\n      return as >= ae ? [] : obj.slice(as, ae);\n    }\n    throw new Error(\"cannot slice value\");\n  }\n  function set(obj, idx, val) {\n    if (Array.isArray(obj)) {\n      var j = num(idx);\n      if (j < 0) j = obj.length + j;\n      obj[j] = val;\n      return val;\n    }\n    if (typeof obj === \"object\" && obj !== null) {\n      obj[String(idx)] = val;\n      return val;\n    }\n    return val;\n  }\n  function field(obj, name) {\n    if (obj === null || obj === undefined) return null;\n    if (typeof obj === \"object\") {\n      if (Object.prototype.hasOwnProperty.call(obj, name)) return obj[name];\n      return null;\n    }\n    return null;\n  }\n  function makeDict(entries) {\n    var d = {};\n    for (var i = 0; i < entries.length; i++) d[String(entries[i][0])] = entries[i][1];\n    return d;\n  }\n  function iterable(v) {\n    if (v === null || v === undefined) return [];\n    if (Array.isArray(v)) return v;\n    if (typeof v === \"string\") return v.split(\"\");\n    if (typeof v === \"object\") return Object.keys(v);\n    return [];\n  }\n  function range(args) {\n    var a = 0, b = 0, step = 1;\n    if (args.length === 1) { b = num(args[0]); }\n    else if (args.length === 2) { a = num(args[0]); b = num(args[1]); }\n    else if (args.length >= 3) { a = num(args[0]); b = num(args[1]); step = num(args[2]); }\n    var out = [];\n    if (step === 0) return out;\n    if (step > 0) { for (var i = a; i < b; i += step) out.push(i); }\n    else { for (var j = a; j > b; j += step) out.push(j); }\n    return out;\n  }\n  function method(obj, name, args) {\n    if (name === \"len\") return len(obj);\n    if (name === \"push\") { obj.push(args[0]); return null; }\n    if (name === \"pop\") return obj.length > 0 ? obj.pop() : null;\n    if (name === \"has\") {\n      if (Array.isArray(obj)) return obj.some(function (x) { return deepEq(x, args[0]); });\n      if (typeof obj === \"object\" && obj !== null) return Object.prototype.hasOwnProperty.call(obj, String(args[0]));\n      if (typeof obj === \"string\") return obj.indexOf(String(args[0])) >= 0;\n      return false;\n    }\n    if (name === \"split\") {\n      var sep = args.length > 0 ? String(args[0]) : \" \";\n      return String(obj).split(sep);\n    }\n"); pn_add(_l3354, _r3354); });
  pv_s = ({ PVal _l3355 = pv_s; PVal _r3355 = pn_str("    if (name === \"join\") return obj.map(fmt).join(args.length > 0 ? String(args[0]) : \" \");\n    if (name === \"trim\") return String(obj).trim();\n    if (name === \"lower\") return String(obj).toLowerCase();\n    if (name === \"upper\") return String(obj).toUpperCase();\n    if (name === \"replace\") {\n      if (args.length >= 3 && fmt(args[2]) === \"1\") return String(obj).replace(String(args[0]), String(args[1]));\n      return String(obj).split(String(args[0])).join(String(args[1]));\n    }\n    if (name === \"index_of\") return String(obj).indexOf(String(args[0]));\n    if (name === \"starts_with\") return String(obj).startsWith(String(args[0]));\n    if (name === \"ends_with\") return String(obj).endsWith(String(args[0]));\n    if (name === \"keys\") return Object.keys(obj);\n    if (name === \"values\") return Object.keys(obj).map(function (k) { return obj[k]; });\n    if (name === \"remove\") {\n      if (Array.isArray(obj)) {\n        var idx = num(args[0]);\n        if (idx < 0) idx = obj.length + idx;\n        if (idx >= 0 && idx < obj.length) return obj.splice(idx, 1)[0];\n        return null;\n      }\n      if (typeof obj === \"object\" && obj !== null) {\n        var key = String(args[0]);\n        var val = obj[key];\n        delete obj[key];\n        return val === undefined ? null : val;\n      }\n      return null;\n    }\n    if (name === \"reverse\") { if (Array.isArray(obj)) obj.reverse(); return obj; }\n    if (name === \"sort\") {\n      if (Array.isArray(obj)) {\n        if (args.length > 0 && typeof args[0] === \"function\") obj.sort(args[0]);\n        else obj.sort(function (a, b) { return cmp(a, b); });\n      }\n      return obj;\n    }\n    if (name === \"extend\") {\n      if (Array.isArray(obj)) { for (var i = 0; i < args[0].length; i++) obj.push(args[0][i]); }\n      return null;\n    }\n    if (name === \"map\") return obj.map(function (x, i) { return args[0](x, i); });\n    if (name === \"filter\") return obj.filter(function (x, i) { return truthy(args[0](x, i)); });\n    throw new Error(\"unsupported Pano method in JS backend: \" + name);\n  }\n  function len(v) {\n    if (v === null || v === undefined) return 0;\n    if (typeof v === \"string\") {\n      var c = 0;\n      for (var i = 0; i < v.length; i++) {\n        var code = v.charCodeAt(i);\n        if (code >= 0xd800 && code <= 0xdbff && i + 1 < v.length) {\n          var next = v.charCodeAt(i + 1);\n          if (next >= 0xdc00 && next <= 0xdfff) i++;\n        }\n        c++;\n      }\n      return c;\n    }\n    if (Array.isArray(v)) return v.length;\n    if (typeof v === \"object\") return Object.keys(v).length;\n    return 0;\n  }\n  function utf8Bytes(s) {\n    var out = [];\n    var str = String(s);\n    for (var i = 0; i < str.length; i++) {\n      var code = str.codePointAt(i);\n      if (code > 0xffff) i++;\n      if (code < 0x80) out.push(code);\n      else if (code < 0x800) { out.push(0xc0 | (code >> 6)); out.push(0x80 | (code & 63)); }\n      else if (code < 0x10000) { out.push(0xe0 | (code >> 12)); out.push(0x80 | ((code >> 6) & 63)); out.push(0x80 | (code & 63)); }\n      else { out.push(0xf0 | (code >> 18)); out.push(0x80 | ((code >> 12) & 63)); out.push(0x80 | ((code >> 6) & 63)); out.push(0x80 | (code & 63)); }\n    }\n    return out;\n  }\n  function utf8String(arr) {\n    var bytes = arr.map(function (x) { return num(x) & 255; });\n    if (typeof TextDecoder !== \"undefined\") return new TextDecoder(\"utf-8\").decode(new Uint8Array(bytes));\n    var s = \"\";\n"); pn_add(_l3355, _r3355); });
  pv_s = ({ PVal _l3356 = pv_s; PVal _r3356 = pn_str("    for (var i = 0; i < bytes.length; i++) s += String.fromCharCode(bytes[i]);\n    return s;\n  }\n  function print(args) {\n    var str = args.map(fmt).join(\" \");\n    if (typeof console !== \"undefined\") console.log(str);\n    if (typeof document !== \"undefined\") {\n      var el = document.getElementById(\"pano-log\");\n      if (el) {\n        el.textContent += (el.textContent ? \"\\n\" : \"\") + str;\n        el.scrollTop = el.scrollHeight;\n      }\n    }\n  }\n\n  // ----- WebGL2 runtime -----\n  var G = {\n    gl: null, canvas: null, width: 0, height: 0, title: \"Pano 3D\",\n    shaders: [], programs: [], uniforms: [], attribs: [], buffers: [],\n    textures: [], framebuffers: [], renderbuffers: [],\n    currentProgram: null, enabledAttribs: [], errorHooks: false, autoResize: false, resizeHooked: false,\n    frames: 0, startMs: 0, lastMs: 0, fps: 0, animating: false,\n    keys: {}, mouseX: 0, mouseY: 0, mouseDX: 0, mouseDY: 0, mouseDown: false, wheelDelta: 0,\n    dragX: 0, dragY: 0, logLine: \"\"\n  };\n\n  function showFatal(msg) {\n    if (typeof console !== \"undefined\") console.error(msg);\n    if (typeof document !== \"undefined\") {\n      var el = document.getElementById(\"pano-error\");\n      if (el) { el.style.display = \"block\"; el.textContent = msg; }\n    }\n  }\n  function hudText(msg) {\n    G.logLine = msg;\n    if (typeof document !== \"undefined\") {\n      var el = document.getElementById(\"pano-status\");\n      if (el) el.textContent = msg;\n    }\n  }\n  function updateDataset() {\n    if (typeof document === \"undefined\" || !document.body) return;\n    document.body.dataset.panoFrames = String(G.frames);\n    document.body.dataset.panoTime = ((typeof performance !== \"undefined\" ? performance.now() : Date.now()) / 1000).toFixed(3);\n    document.body.dataset.panoGl = G.gl ? \"ok\" : \"none\";\n    if (G.logLine) document.body.dataset.panoStatus = G.logLine;\n  }\n\n  function installErrorHooks() {\n    if (G.errorHooks || typeof window === \"undefined\") return;\n    G.errorHooks = true;\n    window.addEventListener(\"error\", function (ev) {\n      var detail = ev && ev.error && ev.error.stack ? ev.error.stack : (ev && ev.message ? ev.message : \"unknown runtime error\");\n      showFatal(\"Uncaught error:\\n\" + detail);\n    });\n    window.addEventListener(\"unhandledrejection\", function (ev) {\n      var reason = ev && ev.reason;\n      var detail = reason && reason.stack ? reason.stack : String(reason || \"unhandled promise rejection\");\n      showFatal(\"Unhandled rejection:\\n\" + detail);\n    });\n  }\n  function glInit(title, w, h) {\n    if (typeof document === \"undefined\") return false;\n    installErrorHooks();\n    G.title = String(title);\n    G.width = Math.max(1, Math.floor(num(w)));\n    G.height = Math.max(1, Math.floor(num(h)));\n    document.title = G.title;\n    if (document.body) document.body.style.cssText = \"margin:0;overflow:hidden;background:#0b0e14;color:#dbe4f0;font-family:ui-monospace,Menlo,Consolas,monospace;\";\n    var old = document.getElementById(\"pano-canvas\");\n    if (old) old.remove();\n    var canvas = document.createElement(\"canvas\");\n    canvas.id = \"pano-canvas\";\n    canvas.width = G.width;\n    canvas.height = G.height;\n    canvas.style.cssText = \"display:block;width:100vw;height:100vh;object-fit:contain;background:#0b0e14;touch-action:none;\";\n    document.body.appendChild(canvas);\n    G.canvas = canvas;\n    var hud = document.getElementById(\"pano-hud\");\n    if (!hud) {\n      hud = document.createElement(\"div\");\n"); pn_add(_l3356, _r3356); });
  pv_s = ({ PVal _l3357 = pv_s; PVal _r3357 = pn_str("      hud.id = \"pano-hud\";\n      hud.style.cssText = \"position:fixed;left:12px;bottom:10px;font-size:12px;line-height:1.45;color:#dbe4f0;background:rgba(11,14,20,0.62);padding:8px 11px;border:1px solid rgba(219,228,240,0.18);border-radius:7px;pointer-events:none;white-space:pre;\";\n      hud.innerHTML = \"<b id=\\\"pano-title\\\"></b>\\n<span id=\\\"pano-status\\\"></span>\";\n      document.body.appendChild(hud);\n    }\n    var titleEl = document.getElementById(\"pano-title\");\n    if (titleEl) titleEl.textContent = G.title;\n    var err = document.getElementById(\"pano-error\");\n    if (!err) {\n      err = document.createElement(\"pre\");\n      err.id = \"pano-error\";\n      err.style.cssText = \"display:none;position:fixed;top:8px;left:8px;right:8px;max-height:40vh;overflow:auto;background:#3b0d0d;color:#ffd7d7;padding:10px;font-size:12px;z-index:10;white-space:pre-wrap;\";\n      document.body.appendChild(err);\n    }\n    var log = document.getElementById(\"pano-log\");\n    if (!log) {\n      log = document.createElement(\"pre\");\n      log.id = \"pano-log\";\n      log.style.cssText = \"display:none;\";\n      document.body.appendChild(log);\n    }\n    var gl = canvas.getContext(\"webgl2\", { antialias: true, alpha: false, powerPreference: \"high-performance\" });\n    if (!gl) {\n      showFatal(\"WebGL2 is not available in this browser/environment.\");\n      updateDataset();\n      return false;\n    }\n    G.gl = gl;\n    G.shaders = []; G.programs = []; G.uniforms = []; G.attribs = []; G.buffers = [];\n    G.textures = []; G.framebuffers = []; G.renderbuffers = [];\n    G.currentProgram = null;\n    G.enabledAttribs = [];\n    gl.viewport(0, 0, G.width, G.height);\n    window.addEventListener(\"keydown\", function (ev) {\n      G.keys[String(ev.key).toLowerCase()] = true;\n      if ([\"ArrowUp\", \"ArrowDown\", \"ArrowLeft\", \"ArrowRight\", \" \"].indexOf(ev.key) >= 0) ev.preventDefault();\n    });\n    window.addEventListener(\"keyup\", function (ev) { G.keys[String(ev.key).toLowerCase()] = false; });\n    window.addEventListener(\"blur\", function () { G.keys = {}; G.mouseDown = false; });\n    canvas.addEventListener(\"pointerdown\", function (ev) {\n      G.mouseDown = true; G.mouseX = ev.clientX; G.mouseY = ev.clientY; G.dragX = ev.clientX; G.dragY = ev.clientY;\n      if (canvas.setPointerCapture) { try { canvas.setPointerCapture(ev.pointerId); } catch (e) {} }\n    });\n    window.addEventListener(\"pointerup\", function () { G.mouseDown = false; });\n    window.addEventListener(\"pointermove\", function (ev) {\n      var rect = canvas.getBoundingClientRect();\n      G.mouseX = ev.clientX - rect.left;\n      G.mouseY = ev.clientY - rect.top;\n      if (G.mouseDown) { G.mouseDX += ev.clientX - G.dragX; G.mouseDY += ev.clientY - G.dragY; }\n      G.dragX = ev.clientX; G.dragY = ev.clientY;\n    });\n    canvas.addEventListener(\"wheel\", function (ev) { G.wheelDelta += ev.deltaY; ev.preventDefault(); }, { passive: false });\n    G.startMs = (typeof performance !== \"undefined\" ? performance.now() : Date.now());\n    G.lastMs = G.startMs;\n    updateDataset();\n    return true;\n  }\n  function glShader(type, src) {\n    var gl = G.gl; if (!gl) return -1;\n    var sh = gl.createShader(num(type));\n    gl.shaderSource(sh, String(src));\n    gl.compileShader(sh);\n    if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) {\n      var info = gl.getShaderInfoLog(sh) || \"unknown shader compile error\";\n      gl.deleteShader(sh);\n      showFatal(\"Shader compile error:\\n\" + info);\n"); pn_add(_l3357, _r3357); });
  pv_s = ({ PVal _l3358 = pv_s; PVal _r3358 = pn_str("      throw new Error(\"shader compile error: \" + info);\n    }\n    G.shaders.push(sh);\n    return G.shaders.length - 1;\n  }\n  function glProgram(vsId, fsId) {\n    var gl = G.gl; if (!gl) return -1;\n    var vs = G.shaders[num(vsId)];\n    var fs = G.shaders[num(fsId)];\n    if (!vs || !fs) {\n      showFatal(\"Program link error:\\ninvalid shader handle (\" + vsId + \", \" + fsId + \")\");\n      throw new Error(\"program link error: invalid shader handle\");\n    }\n    var p = gl.createProgram();\n    gl.attachShader(p, vs);\n    gl.attachShader(p, fs);\n    gl.linkProgram(p);\n    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) {\n      var info = gl.getProgramInfoLog(p) || \"unknown program link error\";\n      gl.deleteProgram(p);\n      showFatal(\"Program link error:\\n\" + info);\n      throw new Error(\"program link error: \" + info);\n    }\n    G.programs.push(p);\n    return G.programs.length - 1;\n  }\n  function glUseProgram(progId) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(progId);\n    var p = idx >= 0 && idx < G.programs.length ? G.programs[idx] : null;\n    if (!p) return null;\n    if (G.currentProgram !== null && G.currentProgram !== p) {\n      for (var i = 0; i < G.enabledAttribs.length; i++) {\n        gl.disableVertexAttribArray(G.enabledAttribs[i]);\n      }\n      G.enabledAttribs = [];\n    }\n    gl.useProgram(p);\n    G.currentProgram = p;\n    return null;\n  }\n  function glUniformLoc(progId, name) {\n    var gl = G.gl; if (!gl) return -1;\n    var p = G.programs[num(progId)];\n    if (!p) return -1;\n    G.uniforms.push(gl.getUniformLocation(p, String(name)));\n    return G.uniforms.length - 1;\n  }\n  function glAttribLoc(progId, name) {\n    var gl = G.gl; if (!gl) return -1;\n    var p = G.programs[num(progId)];\n    if (!p) return -1;\n    G.attribs.push(gl.getAttribLocation(p, String(name)));\n    return G.attribs.length - 1;\n  }\n  function glBufferWithUsage(data, usage) {\n    var gl = G.gl; if (!gl) return -1;\n    var buf = gl.createBuffer();\n    var arr = new Float32Array(data.map(num));\n    gl.bindBuffer(gl.ARRAY_BUFFER, buf);\n    gl.bufferData(gl.ARRAY_BUFFER, arr, usage);\n    G.buffers.push({ buf: buf, kind: \"array\", usage: usage, byteLen: arr.byteLength });\n    return G.buffers.length - 1;\n  }\n  function glBuffer(data) {\n    var gl = G.gl; if (!gl) return -1;\n    return glBufferWithUsage(data, gl.STATIC_DRAW);\n  }\n  function glBufferDynamic(data) {\n    var gl = G.gl; if (!gl) return -1;\n    return glBufferWithUsage(data, gl.DYNAMIC_DRAW);\n  }\n  function glBufferUpdate(id, data) {\n    var gl = G.gl; if (!gl) return null;\n    var b = G.buffers[num(id)];\n    if (!b || b.kind !== \"array\") return null;\n    var arr = new Float32Array(data.map(num));\n    gl.bindBuffer(gl.ARRAY_BUFFER, b.buf);\n    if (arr.byteLength === b.byteLen) {\n      gl.bufferSubData(gl.ARRAY_BUFFER, 0, arr);\n    } else {\n      gl.bufferData(gl.ARRAY_BUFFER, arr, b.usage || gl.DYNAMIC_DRAW);\n      b.byteLen = arr.byteLength;\n    }\n    return null;\n  }\n  function glIndexBuffer(data) {\n    var gl = G.gl; if (!gl) return -1;\n    var buf = gl.createBuffer();\n    var arr = new Uint32Array(data.map(function (x) { return num(x) >>> 0; }));\n    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, buf);\n    gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, arr, gl.STATIC_DRAW);\n    G.buffers.push({ buf: buf, kind: \"element\", usage: gl.STATIC_DRAW, byteLen: arr.byteLength });\n    return G.buffers.length - 1;\n  }\n  function glBindIndex(id) {\n    var gl = G.gl; if (!gl) return null;\n"); pn_add(_l3358, _r3358); });
  pv_s = ({ PVal _l3359 = pv_s; PVal _r3359 = pn_str("    var b = G.buffers[num(id)];\n    if (b && b.kind === \"element\") gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, b.buf);\n    return null;\n  }\n  function glBindAttrib(locId, bufId, size) {\n    var gl = G.gl; if (!gl) return null;\n    var loc = G.attribs[num(locId)];\n    if (typeof loc !== \"number\" || loc < 0) return null;\n    var b = G.buffers[num(bufId)];\n    if (!b || b.kind !== \"array\") return null;\n    gl.bindBuffer(gl.ARRAY_BUFFER, b.buf);\n    gl.enableVertexAttribArray(loc);\n    if (G.enabledAttribs.indexOf(loc) < 0) G.enabledAttribs.push(loc);\n    gl.vertexAttribPointer(loc, Math.max(1, num(size)), gl.FLOAT, false, 0, 0);\n    return null;\n  }\n  function installAutoResize() {\n    if (G.resizeHooked || typeof window === \"undefined\") return;\n    G.resizeHooked = true;\n    window.addEventListener(\"resize\", function () {\n      if (!G.autoResize || !G.gl) return;\n      var dpr = Math.min((typeof devicePixelRatio !== \"undefined\" ? devicePixelRatio : 1), 2);\n      var cw = Math.max(1, Math.floor(window.innerWidth * dpr));\n      var ch = Math.max(1, Math.floor(window.innerHeight * dpr));\n      G.width = cw; G.height = ch;\n      if (G.canvas) { G.canvas.width = cw; G.canvas.height = ch; G.canvas.style.objectFit = \"fill\"; }\n      G.gl.viewport(0, 0, cw, ch);\n    });\n  }\n  function glDisableAttrib(locId) {\n    var gl = G.gl; if (!gl) return null;\n    var loc = G.attribs[num(locId)];\n    if (typeof loc !== \"number\" || loc < 0) return null;\n    gl.disableVertexAttribArray(loc);\n    var pos = G.enabledAttribs.indexOf(loc);\n    if (pos >= 0) G.enabledAttribs.splice(pos, 1);\n    return null;\n  }\n  function glDeleteBuffer(id) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(id);\n    var b = idx >= 0 && idx < G.buffers.length ? G.buffers[idx] : null;\n    if (b && b.buf) { gl.deleteBuffer(b.buf); G.buffers[idx] = null; }\n    return null;\n  }\n  function glDeleteShader(id) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(id);\n    var s = idx >= 0 && idx < G.shaders.length ? G.shaders[idx] : null;\n    if (s) { gl.deleteShader(s); G.shaders[idx] = null; }\n    return null;\n  }\n  function glDeleteProgram(id) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(id);\n    var p = idx >= 0 && idx < G.programs.length ? G.programs[idx] : null;\n    if (p) {\n      if (G.currentProgram === p) G.currentProgram = null;\n      gl.deleteProgram(p);\n      G.programs[idx] = null;\n    }\n    return null;\n  }\n  function glAttribDivisor(locId, div) {\n    var gl = G.gl; if (!gl) return null;\n    var loc = G.attribs[num(locId)];\n    if (typeof loc !== \"number\" || loc < 0) return null;\n    gl.vertexAttribDivisor(loc, Math.max(0, Math.floor(num(div))));\n    return null;\n  }\n  function glTextureRgba(w, h, pixels) {\n    var gl = G.gl; if (!gl) return -1;\n    var tw = Math.max(1, Math.floor(num(w)));\n    var th = Math.max(1, Math.floor(num(h)));\n    var tex = gl.createTexture();\n    gl.bindTexture(gl.TEXTURE_2D, tex);\n    var data = new Uint8Array(tw * th * 4);\n    if (Array.isArray(pixels)) {\n      var lim = Math.min(data.length, pixels.length);\n      for (var i = 0; i < lim; i++) {\n        var v = num(pixels[i]);\n        data[i] = v < 0 ? 0 : (v > 255 ? 255 : Math.floor(v));\n      }\n    }\n    gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1);\n    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, tw, th, 0, gl.RGBA, gl.UNSIGNED_BYTE, data);\n    gl.generateMipmap(gl.TEXTURE_2D);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR);\n"); pn_add(_l3359, _r3359); });
  pv_s = ({ PVal _l3360 = pv_s; PVal _r3360 = pn_str("    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.REPEAT);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.REPEAT);\n    G.textures.push({ tex: tex, width: tw, height: th });\n    return G.textures.length - 1;\n  }\n  function glTextureEmpty(w, h) {\n    var gl = G.gl; if (!gl) return -1;\n    var tw = Math.max(1, Math.floor(num(w)));\n    var th = Math.max(1, Math.floor(num(h)));\n    var tex = gl.createTexture();\n    gl.bindTexture(gl.TEXTURE_2D, tex);\n    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, tw, th, 0, gl.RGBA, gl.UNSIGNED_BYTE, null);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);\n    G.textures.push({ tex: tex, width: tw, height: th });\n    return G.textures.length - 1;\n  }\n  function glTextureParams(texId, minF, magF, wrapS, wrapT) {\n    var gl = G.gl; if (!gl) return null;\n    var t = G.textures[num(texId)];\n    if (!t || !t.tex) return null;\n    gl.bindTexture(gl.TEXTURE_2D, t.tex);\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, num(minF));\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, num(magF));\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, num(wrapS));\n    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, num(wrapT));\n    return null;\n  }\n  function glBindTexture(texId, unit) {\n    var gl = G.gl; if (!gl) return null;\n    var u = Math.max(0, Math.floor(num(unit)));\n    gl.activeTexture(gl.TEXTURE0 + u);\n    var idx = num(texId);\n    var t = idx >= 0 && idx < G.textures.length ? G.textures[idx] : null;\n    gl.bindTexture(gl.TEXTURE_2D, t && t.tex ? t.tex : null);\n    return null;\n  }\n  function glDeleteTexture(texId) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(texId);\n    var t = idx >= 0 && idx < G.textures.length ? G.textures[idx] : null;\n    if (t && t.tex) { gl.deleteTexture(t.tex); G.textures[idx] = null; }\n    return null;\n  }\n  function glFramebuffer(texId) {\n    var gl = G.gl; if (!gl) return -1;\n    var t = G.textures[num(texId)];\n    if (!t || !t.tex) return -1;\n    var fb = gl.createFramebuffer();\n    gl.bindFramebuffer(gl.FRAMEBUFFER, fb);\n    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, t.tex, 0);\n    var rb = gl.createRenderbuffer();\n    gl.bindRenderbuffer(gl.RENDERBUFFER, rb);\n    gl.renderbufferStorage(gl.RENDERBUFFER, gl.DEPTH_COMPONENT24, t.width, t.height);\n    gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.RENDERBUFFER, rb);\n    var status = gl.checkFramebufferStatus(gl.FRAMEBUFFER);\n    gl.bindFramebuffer(gl.FRAMEBUFFER, null);\n    if (status !== gl.FRAMEBUFFER_COMPLETE) {\n      gl.deleteFramebuffer(fb);\n      gl.deleteRenderbuffer(rb);\n      return -1;\n    }\n    G.renderbuffers.push(rb);\n    G.framebuffers.push({ fb: fb, rb: rb, width: t.width, height: t.height });\n    return G.framebuffers.length - 1;\n  }\n  function glBindFramebuffer(fbId) {\n    var gl = G.gl; if (!gl) return null;\n    var idx = num(fbId);\n    if (idx < 0) {\n      gl.bindFramebuffer(gl.FRAMEBUFFER, null);\n      gl.viewport(0, 0, G.width, G.height);\n      return null;\n    }\n    var f = idx < G.framebuffers.length ? G.framebuffers[idx] : null;\n    if (!f || !f.fb) return null;\n    gl.bindFramebuffer(gl.FRAMEBUFFER, f.fb);\n"); pn_add(_l3360, _r3360); });
  pv_s = ({ PVal _l3361 = pv_s; PVal _r3361 = pn_str("    gl.viewport(0, 0, f.width, f.height);\n    return null;\n  }\n  function glReadPixel(x, y) {\n    var gl = G.gl; if (!gl) return [0, 0, 0, 0];\n    var out = new Uint8Array(4);\n    gl.readPixels(Math.floor(num(x)), Math.floor(num(y)), 1, 1, gl.RGBA, gl.UNSIGNED_BYTE, out);\n    return [out[0], out[1], out[2], out[3]];\n  }\n  function loc(id) { return G.uniforms[num(id)]; }\n  function glAnimate(name) {\n    if (G.animating) return null;\n    var fnName = \"pf_\" + String(name);\n    var fn = typeof globalThis !== \"undefined\" ? globalThis[fnName] : undefined;\n    if (typeof fn !== \"function\") {\n      showFatal(\"webgl_animate: function not found: \" + String(name));\n      throw new Error(\"webgl_animate: function not found: \" + String(name));\n    }\n    G.animating = true;\n    G.startMs = (typeof performance !== \"undefined\" ? performance.now() : Date.now());\n    G.lastMs = G.startMs;\n    function tick(ms) {\n      if (!G.animating) return;\n      var t = (ms - G.startMs) / 1000.0;\n      var dt = (ms - G.lastMs) / 1000.0;\n      if (dt > 0.1) dt = 0.1;\n      if (dt > 0) {\n        var instFps = 1.0 / dt;\n        G.fps = G.fps <= 0 ? instFps : (G.fps * 0.9 + instFps * 0.1);\n      }\n      G.lastMs = ms;\n      G.frames++;\n      try {\n        fn(t, dt);\n      } catch (err) {\n        G.animating = false;\n        showFatal(\"Runtime error in frame \" + G.frames + \":\\n\" + (err && err.stack ? err.stack : String(err)));\n        return;\n      }\n      G.mouseDX = 0; G.mouseDY = 0; G.wheelDelta = 0;\n      updateDataset();\n      if (typeof requestAnimationFrame === \"function\") requestAnimationFrame(tick);\n    }\n    if (typeof requestAnimationFrame === \"function\") requestAnimationFrame(tick);\n    return null;\n  }\n  function glCall(name, args) {\n    var gl = G.gl;\n    if (name === \"webgl_init\") return glInit(args[0], args[1], args[2]);\n    if (name === \"webgl_canvas_width\") return G.width;\n    if (name === \"webgl_canvas_height\") return G.height;\n    if (name === \"webgl_set_title\") { G.title = String(args[0]); if (typeof document !== \"undefined\") document.title = G.title; var el = document.getElementById(\"pano-title\"); if (el) el.textContent = G.title; updateDataset(); return null; }\n    if (name === \"webgl_log\") { hudText(String(args[0])); return null; }\n    if (name === \"webgl_elapsed\") { return ((typeof performance !== \"undefined\" ? performance.now() : Date.now()) - G.startMs) / 1000.0; }\n    if (name === \"webgl_fps\") return G.fps;\n    if (name === \"webgl_animate\") return glAnimate(args[0]);\n    if (name === \"webgl_key_down\") return !!G.keys[String(args[0]).toLowerCase()];\n    if (name === \"webgl_mouse_down\") return G.mouseDown;\n    if (name === \"webgl_mouse_x\") return G.mouseX;\n    if (name === \"webgl_mouse_y\") return G.mouseY;\n    if (name === \"webgl_mouse_dx\") return G.mouseDX;\n    if (name === \"webgl_mouse_dy\") return G.mouseDY;\n    if (name === \"webgl_wheel\") return G.wheelDelta;\n    if (!gl) {\n      if (name === \"webgl_shader\" || name === \"webgl_program\" || name === \"webgl_uniform\" || name === \"webgl_attrib\" || name === \"webgl_buffer\" || name === \"webgl_buffer_dynamic\" || name === \"webgl_index_buffer\" || name === \"webgl_texture_rgba\" || name === \"webgl_texture_empty\" || name === \"webgl_framebuffer\") return -1;\n      if (name === \"webgl_read_pixel\") return [0, 0, 0, 0];\n      if (name === \"webgl_gl_error\") return -1;\n      return null;\n    }\n"); pn_add(_l3361, _r3361); });
  pv_s = ({ PVal _l3362 = pv_s; PVal _r3362 = pn_str("    if (name === \"webgl_viewport\") { G.width = Math.floor(num(args[0])); G.height = Math.floor(num(args[1])); if (G.canvas) { G.canvas.width = G.width; G.canvas.height = G.height; } gl.viewport(0, 0, G.width, G.height); return null; }\n    if (name === \"webgl_viewport_auto\") {\n      var dpr = Math.min((typeof devicePixelRatio !== \"undefined\" ? devicePixelRatio : 1), 2);\n      var cw = Math.max(1, Math.floor(window.innerWidth * dpr));\n      var ch = Math.max(1, Math.floor(window.innerHeight * dpr));\n      G.width = cw; G.height = ch;\n      if (G.canvas) { G.canvas.width = cw; G.canvas.height = ch; G.canvas.style.objectFit = \"fill\"; }\n      gl.viewport(0, 0, cw, ch);\n      return null;\n    }\n    if (name === \"webgl_fullscreen\") {\n      if (document.documentElement.requestFullscreen) document.documentElement.requestFullscreen().catch(function () {});\n      return null;\n    }\n    if (name === \"webgl_clear_color\") { gl.clearColor(num(args[0]), num(args[1]), num(args[2]), num(args[3])); return null; }\n    if (name === \"webgl_clear_depth\") { gl.clearDepth(num(args[0])); return null; }\n    if (name === \"webgl_clear_stencil\") { gl.clearStencil(Math.floor(num(args[0]))); return null; }\n    if (name === \"webgl_auto_resize\") { G.autoResize = truthy(args[0]); installAutoResize(); return null; }\n    if (name === \"webgl_clear\") { gl.clear(num(args[0])); return null; }\n    if (name === \"webgl_enable\") { gl.enable(num(args[0])); return null; }\n    if (name === \"webgl_disable\") { gl.disable(num(args[0])); return null; }\n    if (name === \"webgl_blend_func\") { gl.blendFunc(num(args[0]), num(args[1])); return null; }\n    if (name === \"webgl_blend_func_separate\") { gl.blendFuncSeparate(num(args[0]), num(args[1]), num(args[2]), num(args[3])); return null; }\n    if (name === \"webgl_depth_mask\") { gl.depthMask(truthy(args[0])); return null; }\n    if (name === \"webgl_color_mask\") { gl.colorMask(truthy(args[0]), truthy(args[1]), truthy(args[2]), truthy(args[3])); return null; }\n    if (name === \"webgl_depth_func\") { gl.depthFunc(num(args[0])); return null; }\n    if (name === \"webgl_cull_face\") { gl.cullFace(num(args[0])); return null; }\n    if (name === \"webgl_front_face\") { gl.frontFace(num(args[0])); return null; }\n    if (name === \"webgl_line_width\") { gl.lineWidth(num(args[0])); return null; }\n    if (name === \"webgl_gl_error\") return gl.getError();\n    if (name === \"webgl_shader\") return glShader(args[0], args[1]);\n    if (name === \"webgl_program\") return glProgram(args[0], args[1]);\n    if (name === \"webgl_use_program\") return glUseProgram(args[0]);\n    if (name === \"webgl_uniform\") return glUniformLoc(args[0], args[1]);\n    if (name === \"webgl_attrib\") return glAttribLoc(args[0], args[1]);\n    if (name === \"webgl_uniform1i\") { gl.uniform1i(loc(args[0]), num(args[1]) | 0); return null; }\n    if (name === \"webgl_uniform1f\") { gl.uniform1f(loc(args[0]), num(args[1])); return null; }\n    if (name === \"webgl_uniform2f\") { gl.uniform2f(loc(args[0]), num(args[1]), num(args[2])); return null; }\n    if (name === \"webgl_uniform3f\") { gl.uniform3f(loc(args[0]), num(args[1]), num(args[2]), num(args[3])); return null; }\n    if (name === \"webgl_uniform4f\") { gl.uniform4f(loc(args[0]), num(args[1]), num(args[2]), num(args[3]), num(args[4])); return null; }\n    if (name === \"webgl_uniform_matrix4\") { gl.uniformMatrix4fv(loc(args[0]), false, new Float32Array(args[1].map(num))); return null; }\n    if (name === \"webgl_buffer\") return glBuffer(args[0]);\n"); pn_add(_l3362, _r3362); });
  pv_s = ({ PVal _l3363 = pv_s; PVal _r3363 = pn_str("    if (name === \"webgl_buffer_dynamic\") return glBufferDynamic(args[0]);\n    if (name === \"webgl_buffer_update\") return glBufferUpdate(args[0], args[1]);\n    if (name === \"webgl_index_buffer\") return glIndexBuffer(args[0]);\n    if (name === \"webgl_bind_index_buffer\") return glBindIndex(args[0]);\n    if (name === \"webgl_bind_attrib\") return glBindAttrib(args[0], args[1], args[2]);\n    if (name === \"webgl_attrib_divisor\") return glAttribDivisor(args[0], args[1]);\n    if (name === \"webgl_disable_attrib\") return glDisableAttrib(args[0]);\n    if (name === \"webgl_delete_buffer\") return glDeleteBuffer(args[0]);\n    if (name === \"webgl_delete_shader\") return glDeleteShader(args[0]);\n    if (name === \"webgl_delete_program\") return glDeleteProgram(args[0]);\n    if (name === \"webgl_texture_rgba\") return glTextureRgba(args[0], args[1], args[2]);\n    if (name === \"webgl_texture_empty\") return glTextureEmpty(args[0], args[1]);\n    if (name === \"webgl_texture_params\") return glTextureParams(args[0], args[1], args[2], args[3], args[4]);\n    if (name === \"webgl_bind_texture\") return glBindTexture(args[0], args[1]);\n    if (name === \"webgl_delete_texture\") return glDeleteTexture(args[0]);\n    if (name === \"webgl_framebuffer\") return glFramebuffer(args[0]);\n    if (name === \"webgl_bind_framebuffer\") return glBindFramebuffer(args[0]);\n    if (name === \"webgl_read_pixel\") return glReadPixel(args[0], args[1]);\n    if (name === \"webgl_scissor\") { gl.scissor(Math.floor(num(args[0])), Math.floor(num(args[1])), Math.max(0, Math.floor(num(args[2]))), Math.max(0, Math.floor(num(args[3])))); return null; }\n    if (name === \"webgl_draw_arrays\") { gl.drawArrays(num(args[0]), num(args[1]), num(args[2])); return null; }\n    if (name === \"webgl_draw_arrays_instanced\") { gl.drawArraysInstanced(num(args[0]), num(args[1]), num(args[2]), Math.max(0, Math.floor(num(args[3])))); return null; }\n    if (name === \"webgl_draw_elements\") { gl.drawElements(num(args[0]), num(args[1]), gl.UNSIGNED_INT, 0); return null; }\n    if (name === \"webgl_draw_elements_instanced\") { gl.drawElementsInstanced(num(args[0]), num(args[1]), gl.UNSIGNED_INT, 0, Math.max(0, Math.floor(num(args[2])))); return null; }\n    throw new Error(\"unknown webgl builtin: \" + name);\n  }\n\n  // ----- Generic builtins -----\n  function call(name, args) {\n    if (name.indexOf(\"webgl_\") === 0) return glCall(name, args);\n    switch (name) {\n      case \"print\": print(args); return null;\n      case \"len\": return len(args[0]);\n      case \"str\": return fmt(args[0]);\n      case \"int\": if (args.length > 1) return parseInt(String(args[0]), num(args[1])) | 0; return Math.trunc(num(args[0]));\n      case \"float\": return num(args[0]);\n      case \"bool\": return truthy(args[0]);\n      case \"abs\": return Math.abs(num(args[0]));\n      case \"min\": { var m = args[0]; for (var i = 1; i < args.length; i++) if (cmp(args[i], m) < 0) m = args[i]; return m; }\n      case \"max\": { var mx = args[0]; for (var j = 1; j < args.length; j++) if (cmp(args[j], mx) > 0) mx = args[j]; return mx; }\n      case \"sum\": { var s = 0; for (var k = 0; k < args[0].length; k++) s = add(s, args[0][k]); return s; }\n      case \"range\": return range(args);\n      case \"type_of\":\n        if (args[0] === null || args[0] === undefined) return \"null\";\n        if (typeof args[0] === \"boolean\") return \"bool\";\n        if (typeof args[0] === \"number\") return Number.isInteger(args[0]) ? \"int\" : \"float\";\n"); pn_add(_l3363, _r3363); });
  pv_s = ({ PVal _l3364 = pv_s; PVal _r3364 = pn_str("        if (typeof args[0] === \"string\") return \"string\";\n        if (Array.isArray(args[0])) return \"array\";\n        if (typeof args[0] === \"object\") return \"dict\";\n        return \"null\";\n      case \"ord\": { var st = String(args[0]); return st.length > 0 ? st.codePointAt(0) : 0; }\n      case \"chr\": return String.fromCodePoint(num(args[0]));\n      case \"utf8_bytes\": return utf8Bytes(args[0]);\n      case \"utf8_string\": return utf8String(args[0]);\n      case \"substring\": {\n        var ss = String(args[0]); var a = Math.max(0, num(args[1])); var b = Math.min(ss.length, num(args[2]));\n        return b > a ? ss.slice(a, b) : \"\";\n      }\n      case \"starts_with\": return String(args[0]).startsWith(String(args[1]));\n      case \"ends_with\": return String(args[0]).endsWith(String(args[1]));\n      case \"index_of\": {\n        var hay = String(args[0]); var needle = String(args[1]);\n        var from = args.length > 2 ? num(args[2]) : 0;\n        var pos = hay.indexOf(needle, from);\n        return pos;\n      }\n      case \"trim\": return String(args[0]).trim();\n      case \"lower\": return String(args[0]).toLowerCase();\n      case \"upper\": return String(args[0]).toUpperCase();\n      case \"replace\":\n        if (args.length >= 4 && num(args[3]) === 1) return String(args[0]).replace(String(args[1]), String(args[2]));\n        return String(args[0]).split(String(args[1])).join(String(args[2]));\n      case \"split\": {\n        if (args.length < 2) {\n          var ss2 = String(args[0]).trim(); return ss2 === \"\" ? [] : ss2.split(/\\s+/);\n        }\n        return String(args[0]).split(String(args[1]));\n      }\n      case \"join\": return args[0].map(fmt).join(String(args[1]));\n      case \"sqrt\": return Math.sqrt(num(args[0]));\n      case \"sin\": return Math.sin(num(args[0]));\n      case \"cos\": return Math.cos(num(args[0]));\n      case \"tan\": return Math.tan(num(args[0]));\n      case \"asin\": return Math.asin(num(args[0]));\n      case \"acos\": return Math.acos(num(args[0]));\n      case \"atan\": return Math.atan(num(args[0]));\n      case \"atan2\": return Math.atan2(num(args[0]), num(args[1]));\n      case \"pow\": return Math.pow(num(args[0]), num(args[1]));\n      case \"floor\": return Math.floor(num(args[0]));\n      case \"ceil\": return Math.ceil(num(args[0]));\n      case \"round\": return Math.round(num(args[0]));\n      case \"exp\": return Math.exp(num(args[0]));\n      case \"log\": return Math.log(num(args[0]));\n      case \"now\": return (typeof performance !== \"undefined\" ? performance.now() : Date.now()) / 1000.0;\n      case \"getpid\": return 1;\n      case \"exit\": if (typeof console !== \"undefined\") console.warn(\"Pano program exited with code \" + num(args[0] || 0)); return null;\n      case \"bit_and\": return num(args[0]) & num(args[1]);\n      case \"bit_or\": return num(args[0]) | num(args[1]);\n      case \"bit_xor\": return num(args[0]) ^ num(args[1]);\n      case \"bit_not\": return ~num(args[0]);\n      case \"bit_shl\": return num(args[0]) << num(args[1]);\n      case \"bit_shr\": return num(args[0]) >> num(args[1]);\n      default: throw new Error(\"unsupported Pano builtin in JS backend: \" + name);\n    }\n  }\n\n  var api = {\n    debug: function () { return {frames:G.frames, fps:G.fps, animating:G.animating, cw:G.width, ch:G.height, programs:G.programs.length, textures:G.textures.length, buffers:G.buffers.length, glErr:G.gl ? G.gl.getError() : -1}; },\n    fmt: fmt, truthy: truthy, deepEq: deepEq, num: num,\n"); pn_add(_l3364, _r3364); });
  pv_s = ({ PVal _l3365 = pv_s; PVal _r3365 = pn_str("    add: add, sub: sub, mul: mul, div: div, fdiv: fdiv, idiv: idiv, mod: mod, cmp: cmp,\n    get: get, set: set, slice: slice, field: field, makeDict: makeDict,\n    iterable: iterable, range: range, method: method, len: len,\n    utf8Bytes: utf8Bytes, utf8String: utf8String, print: print,\n    call: call, gl: G\n  };\n  if (typeof globalThis !== \"undefined\") globalThis.__pano = api;\n  if (typeof module !== \"undefined\" && module.exports) module.exports = api;\n})();\n"); pn_add(_l3365, _r3365); });
  { PVal _rv = pv_s; return _rv; }
  return pn_null();
}

static PVal pf_m11_js_hex4(PVal pv_n) {
  PVal pv_hex = pn_str("0123456789abcdef");
  { PVal _rv = ({ PVal _l3366 = ({ PVal _l3367 = ({ PVal _l3368 = ({ PVal _l3369 = pn_str(""); PVal _r3369 = pn_get(pv_hex, ({ PVal _l3370 = pv_n; PVal _r3370 = pn_int(4096LL); pn_fdiv(_l3370, _r3370); })); pn_add(_l3369, _r3369); }); PVal _r3368 = pn_get(pv_hex, ({ PVal _l3371 = ({ PVal _l3372 = pv_n; PVal _r3372 = pn_int(256LL); pn_fdiv(_l3372, _r3372); }); PVal _r3371 = pn_int(16LL); pn_mod(_l3371, _r3371); })); pn_add(_l3368, _r3368); }); PVal _r3367 = pn_get(pv_hex, ({ PVal _l3373 = ({ PVal _l3374 = pv_n; PVal _r3374 = pn_int(16LL); pn_fdiv(_l3374, _r3374); }); PVal _r3373 = pn_int(16LL); pn_mod(_l3373, _r3373); })); pn_add(_l3367, _r3367); }); PVal _r3366 = pn_get(pv_hex, ({ PVal _l3375 = pv_n; PVal _r3375 = pn_int(16LL); pn_mod(_l3375, _r3375); })); pn_add(_l3366, _r3366); }); return _rv; }
  return pn_null();
}

static PVal pf_m11_js_u_escape(PVal pv_cp) {
  if (pn_truthy(({ PVal _l3376 = pv_cp; PVal _r3376 = pn_int(65536LL); pn_bool(pn_cmp(_l3376, _r3376) < 0); }))) {
    { PVal _rv = ({ PVal _l3377 = pn_str("\\u"); PVal _r3377 = pf_m11_js_hex4(pv_cp); pn_add(_l3377, _r3377); }); return _rv; }
  }
  PVal pv_v = ({ PVal _l3378 = pv_cp; PVal _r3378 = pn_int(65536LL); pn_sub(_l3378, _r3378); });
  { PVal _rv = ({ PVal _l3379 = ({ PVal _l3380 = ({ PVal _l3381 = pn_str("\\u"); PVal _r3381 = pf_m11_js_hex4(({ PVal _l3382 = pn_int(55296LL); PVal _r3382 = ({ PVal _l3383 = pv_v; PVal _r3383 = pn_int(1024LL); pn_fdiv(_l3383, _r3383); }); pn_add(_l3382, _r3382); })); pn_add(_l3381, _r3381); }); PVal _r3380 = pn_str("\\u"); pn_add(_l3380, _r3380); }); PVal _r3379 = pf_m11_js_hex4(({ PVal _l3384 = pn_int(56320LL); PVal _r3384 = ({ PVal _l3385 = pv_v; PVal _r3385 = pn_int(1024LL); pn_mod(_l3385, _r3385); }); pn_add(_l3384, _r3384); })); pn_add(_l3379, _r3379); }); return _rv; }
  return pn_null();
}

static PVal pf_m11_js_str_escape(PVal pv_text) {
  PVal pv_raw = pn_utf8_bytes(pv_text);
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  PVal pv_n = pn_len(pv_raw);
  while (pn_truthy(({ PVal _l3386 = pv_i; PVal _r3386 = pv_n; pn_bool(pn_cmp(_l3386, _r3386) < 0); }))) {
    PVal pv_b = pn_get(pv_raw, pv_i);
    if (pn_truthy(({ PVal _l3387 = pv_b; PVal _r3387 = pn_int(92LL); pn_bool(pn_eq(_l3387, _r3387)); }))) {
      pv_out = ({ PVal _l3388 = pv_out; PVal _r3388 = pn_str("\\\\"); pn_add(_l3388, _r3388); });
    } else {
      if (pn_truthy(({ PVal _l3389 = pv_b; PVal _r3389 = pn_int(34LL); pn_bool(pn_eq(_l3389, _r3389)); }))) {
        pv_out = ({ PVal _l3390 = pv_out; PVal _r3390 = pn_str("\\\""); pn_add(_l3390, _r3390); });
      } else {
        if (pn_truthy(({ PVal _l3391 = pv_b; PVal _r3391 = pn_int(10LL); pn_bool(pn_eq(_l3391, _r3391)); }))) {
          pv_out = ({ PVal _l3392 = pv_out; PVal _r3392 = pn_str("\\n"); pn_add(_l3392, _r3392); });
        } else {
          if (pn_truthy(({ PVal _l3393 = pv_b; PVal _r3393 = pn_int(13LL); pn_bool(pn_eq(_l3393, _r3393)); }))) {
            pv_out = ({ PVal _l3394 = pv_out; PVal _r3394 = pn_str("\\r"); pn_add(_l3394, _r3394); });
          } else {
            if (pn_truthy(({ PVal _l3395 = pv_b; PVal _r3395 = pn_int(9LL); pn_bool(pn_eq(_l3395, _r3395)); }))) {
              pv_out = ({ PVal _l3396 = pv_out; PVal _r3396 = pn_str("\\t"); pn_add(_l3396, _r3396); });
            } else {
              if (pn_truthy(({ PVal _l3397 = pv_b; PVal _r3397 = pn_int(0LL); pn_bool(pn_eq(_l3397, _r3397)); }))) {
                pv_out = ({ PVal _l3398 = pv_out; PVal _r3398 = pn_str("\\0"); pn_add(_l3398, _r3398); });
              } else {
                if (pn_truthy(({ PVal _a3399 = ({ PVal _a3400 = ({ PVal _l3401 = pv_b; PVal _r3401 = pn_int(60LL); pn_bool(pn_eq(_l3401, _r3401)); }); pn_truthy(_a3400) ? (({ PVal _l3402 = ({ PVal _l3403 = pv_i; PVal _r3403 = pn_int(1LL); pn_add(_l3403, _r3403); }); PVal _r3402 = pv_n; pn_bool(pn_cmp(_l3402, _r3402) < 0); })) : _a3400; }); pn_truthy(_a3399) ? (({ PVal _o3404 = ({ PVal _l3405 = pn_get(pv_raw, ({ PVal _l3406 = pv_i; PVal _r3406 = pn_int(1LL); pn_add(_l3406, _r3406); })); PVal _r3405 = pn_int(47LL); pn_bool(pn_eq(_l3405, _r3405)); }); pn_truthy(_o3404) ? _o3404 : (({ PVal _l3407 = pn_get(pv_raw, ({ PVal _l3408 = pv_i; PVal _r3408 = pn_int(1LL); pn_add(_l3408, _r3408); })); PVal _r3407 = pn_int(33LL); pn_bool(pn_eq(_l3407, _r3407)); })); })) : _a3399; }))) {
                  pv_out = ({ PVal _l3409 = pv_out; PVal _r3409 = pn_str("\\u003c"); pn_add(_l3409, _r3409); });
                } else {
                  if (pn_truthy(({ PVal _a3410 = ({ PVal _l3411 = pv_b; PVal _r3411 = pn_int(32LL); pn_bool(pn_cmp(_l3411, _r3411) >= 0); }); pn_truthy(_a3410) ? (({ PVal _l3412 = pv_b; PVal _r3412 = pn_int(126LL); pn_bool(pn_cmp(_l3412, _r3412) <= 0); })) : _a3410; }))) {
                    pv_out = ({ PVal _l3413 = pv_out; PVal _r3413 = pn_chr(pv_b); pn_add(_l3413, _r3413); });
                  } else {
                    if (pn_truthy(({ PVal _a3414 = ({ PVal _a3415 = ({ PVal _l3416 = pv_b; PVal _r3416 = pn_int(194LL); pn_bool(pn_cmp(_l3416, _r3416) >= 0); }); pn_truthy(_a3415) ? (({ PVal _l3417 = pv_b; PVal _r3417 = pn_int(223LL); pn_bool(pn_cmp(_l3417, _r3417) <= 0); })) : _a3415; }); pn_truthy(_a3414) ? (({ PVal _l3418 = ({ PVal _l3419 = pv_i; PVal _r3419 = pn_int(1LL); pn_add(_l3419, _r3419); }); PVal _r3418 = pv_n; pn_bool(pn_cmp(_l3418, _r3418) < 0); })) : _a3414; }))) {
                      PVal pv_cp = ({ PVal _l3420 = ({ PVal _l3421 = ({ PVal _l3422 = pv_b; PVal _r3422 = pn_int(192LL); pn_sub(_l3422, _r3422); }); PVal _r3421 = pn_int(64LL); pn_mul(_l3421, _r3421); }); PVal _r3420 = ({ PVal _l3423 = pn_get(pv_raw, ({ PVal _l3424 = pv_i; PVal _r3424 = pn_int(1LL); pn_add(_l3424, _r3424); })); PVal _r3423 = pn_int(128LL); pn_sub(_l3423, _r3423); }); pn_add(_l3420, _r3420); });
                      pv_out = ({ PVal _l3425 = pv_out; PVal _r3425 = pf_m11_js_u_escape(pv_cp); pn_add(_l3425, _r3425); });
                      pv_i = ({ PVal _l3426 = pv_i; PVal _r3426 = pn_int(1LL); pn_add(_l3426, _r3426); });
                    } else {
                      if (pn_truthy(({ PVal _a3427 = ({ PVal _a3428 = ({ PVal _l3429 = pv_b; PVal _r3429 = pn_int(224LL); pn_bool(pn_cmp(_l3429, _r3429) >= 0); }); pn_truthy(_a3428) ? (({ PVal _l3430 = pv_b; PVal _r3430 = pn_int(239LL); pn_bool(pn_cmp(_l3430, _r3430) <= 0); })) : _a3428; }); pn_truthy(_a3427) ? (({ PVal _l3431 = ({ PVal _l3432 = pv_i; PVal _r3432 = pn_int(2LL); pn_add(_l3432, _r3432); }); PVal _r3431 = pv_n; pn_bool(pn_cmp(_l3431, _r3431) < 0); })) : _a3427; }))) {
                        PVal pv_cp = ({ PVal _l3433 = ({ PVal _l3434 = ({ PVal _l3435 = ({ PVal _l3436 = pv_b; PVal _r3436 = pn_int(224LL); pn_sub(_l3436, _r3436); }); PVal _r3435 = pn_int(4096LL); pn_mul(_l3435, _r3435); }); PVal _r3434 = ({ PVal _l3437 = ({ PVal _l3438 = pn_get(pv_raw, ({ PVal _l3439 = pv_i; PVal _r3439 = pn_int(1LL); pn_add(_l3439, _r3439); })); PVal _r3438 = pn_int(128LL); pn_sub(_l3438, _r3438); }); PVal _r3437 = pn_int(64LL); pn_mul(_l3437, _r3437); }); pn_add(_l3434, _r3434); }); PVal _r3433 = ({ PVal _l3440 = pn_get(pv_raw, ({ PVal _l3441 = pv_i; PVal _r3441 = pn_int(2LL); pn_add(_l3441, _r3441); })); PVal _r3440 = pn_int(128LL); pn_sub(_l3440, _r3440); }); pn_add(_l3433, _r3433); });
                        pv_out = ({ PVal _l3442 = pv_out; PVal _r3442 = pf_m11_js_u_escape(pv_cp); pn_add(_l3442, _r3442); });
                        pv_i = ({ PVal _l3443 = pv_i; PVal _r3443 = pn_int(2LL); pn_add(_l3443, _r3443); });
                      } else {
                        if (pn_truthy(({ PVal _a3444 = ({ PVal _a3445 = ({ PVal _l3446 = pv_b; PVal _r3446 = pn_int(240LL); pn_bool(pn_cmp(_l3446, _r3446) >= 0); }); pn_truthy(_a3445) ? (({ PVal _l3447 = pv_b; PVal _r3447 = pn_int(244LL); pn_bool(pn_cmp(_l3447, _r3447) <= 0); })) : _a3445; }); pn_truthy(_a3444) ? (({ PVal _l3448 = ({ PVal _l3449 = pv_i; PVal _r3449 = pn_int(3LL); pn_add(_l3449, _r3449); }); PVal _r3448 = pv_n; pn_bool(pn_cmp(_l3448, _r3448) < 0); })) : _a3444; }))) {
                          PVal pv_cp = ({ PVal _l3450 = ({ PVal _l3451 = ({ PVal _l3452 = ({ PVal _l3453 = ({ PVal _l3454 = pv_b; PVal _r3454 = pn_int(240LL); pn_sub(_l3454, _r3454); }); PVal _r3453 = pn_int(262144LL); pn_mul(_l3453, _r3453); }); PVal _r3452 = ({ PVal _l3455 = ({ PVal _l3456 = pn_get(pv_raw, ({ PVal _l3457 = pv_i; PVal _r3457 = pn_int(1LL); pn_add(_l3457, _r3457); })); PVal _r3456 = pn_int(128LL); pn_sub(_l3456, _r3456); }); PVal _r3455 = pn_int(4096LL); pn_mul(_l3455, _r3455); }); pn_add(_l3452, _r3452); }); PVal _r3451 = ({ PVal _l3458 = ({ PVal _l3459 = pn_get(pv_raw, ({ PVal _l3460 = pv_i; PVal _r3460 = pn_int(2LL); pn_add(_l3460, _r3460); })); PVal _r3459 = pn_int(128LL); pn_sub(_l3459, _r3459); }); PVal _r3458 = pn_int(64LL); pn_mul(_l3458, _r3458); }); pn_add(_l3451, _r3451); }); PVal _r3450 = ({ PVal _l3461 = pn_get(pv_raw, ({ PVal _l3462 = pv_i; PVal _r3462 = pn_int(3LL); pn_add(_l3462, _r3462); })); PVal _r3461 = pn_int(128LL); pn_sub(_l3461, _r3461); }); pn_add(_l3450, _r3450); });
                          pv_out = ({ PVal _l3463 = pv_out; PVal _r3463 = pf_m11_js_u_escape(pv_cp); pn_add(_l3463, _r3463); });
                          pv_i = ({ PVal _l3464 = pv_i; PVal _r3464 = pn_int(3LL); pn_add(_l3464, _r3464); });
                        } else {
                          pv_out = ({ PVal _l3465 = pv_out; PVal _r3465 = pf_m11_js_u_escape(pn_int(65533LL)); pn_add(_l3465, _r3465); });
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
    pv_i = ({ PVal _l3466 = pv_i; PVal _r3466 = pn_int(1LL); pn_add(_l3466, _r3466); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_m11_js_var(PVal pv_name) {
  { PVal _rv = ({ PVal _l3467 = pn_str("pv_"); PVal _r3467 = pv_name; pn_add(_l3467, _r3467); }); return _rv; }
  return pn_null();
}

static PVal pf_m11_js_fn(PVal pv_name) {
  { PVal _rv = ({ PVal _l3468 = pn_str("pf_"); PVal _r3468 = pv_name; pn_add(_l3468, _r3468); }); return _rv; }
  return pn_null();
}

static PVal pf_m11_js_num_lit(PVal pv_v) {
  PVal pv_s = pn_to_str(pv_v);
  PVal pv_has_dot = pn_bool(0);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3469 = pv_i; PVal _r3469 = pn_len(pv_s); pn_bool(pn_cmp(_l3469, _r3469) < 0); }))) {
    PVal pv_c = pn_substring(pv_s, pv_i, ({ PVal _l3470 = pv_i; PVal _r3470 = pn_int(1LL); pn_add(_l3470, _r3470); }));
    if (pn_truthy(({ PVal _o3471 = ({ PVal _o3472 = ({ PVal _l3473 = pv_c; PVal _r3473 = pn_str("."); pn_bool(pn_eq(_l3473, _r3473)); }); pn_truthy(_o3472) ? _o3472 : (({ PVal _l3474 = pv_c; PVal _r3474 = pn_str("e"); pn_bool(pn_eq(_l3474, _r3474)); })); }); pn_truthy(_o3471) ? _o3471 : (({ PVal _l3475 = pv_c; PVal _r3475 = pn_str("E"); pn_bool(pn_eq(_l3475, _r3475)); })); }))) {
      pv_has_dot = pn_bool(1);
    }
    pv_i = ({ PVal _l3476 = pv_i; PVal _r3476 = pn_int(1LL); pn_add(_l3476, _r3476); });
  }
  if (pn_truthy(pn_bool(!pn_truthy(pv_has_dot)))) {
    pv_s = ({ PVal _l3477 = pv_s; PVal _r3477 = pn_str(".0"); pn_add(_l3477, _r3477); });
  }
  { PVal _rv = pv_s; return _rv; }
  return pn_null();
}

static PVal pf_m11_js_dirname(PVal pv_path) {
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  if (pn_truthy(({ PVal _l3478 = pn_len(pv_parts); PVal _r3478 = pn_int(1LL); pn_bool(pn_cmp(_l3478, _r3478) <= 0); }))) {
    { PVal _rv = pn_str("."); return _rv; }
  }
  (void)(pn_list_pop(pv_parts));
  PVal pv_joined = pn_join(pv_parts, pn_str("/"));
  if (pn_truthy(({ PVal _l3479 = pn_len(pv_joined); PVal _r3479 = pn_int(0LL); pn_bool(pn_eq(_l3479, _r3479)); }))) {
    { PVal _rv = pn_str("/"); return _rv; }
  }
  { PVal _rv = pv_joined; return _rv; }
  return pn_null();
}

static PVal pf_m11_js_normalize(PVal pv_path) {
  PVal pv_absolute = pn_starts_with(pv_path, pn_str("/"));
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  PVal pv_stack = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3480 = pv_i; PVal _r3480 = pn_len(pv_parts); pn_bool(pn_cmp(_l3480, _r3480) < 0); }))) {
    PVal pv_p = pn_get(pv_parts, pv_i);
    if (pn_truthy(({ PVal _o3481 = ({ PVal _l3482 = pv_p; PVal _r3482 = pn_str(""); pn_bool(pn_eq(_l3482, _r3482)); }); pn_truthy(_o3481) ? _o3481 : (({ PVal _l3483 = pv_p; PVal _r3483 = pn_str("."); pn_bool(pn_eq(_l3483, _r3483)); })); }))) {
      pv_i = ({ PVal _l3484 = pv_i; PVal _r3484 = pn_int(1LL); pn_add(_l3484, _r3484); });
      continue;
    }
    if (pn_truthy(({ PVal _l3485 = pv_p; PVal _r3485 = pn_str(".."); pn_bool(pn_eq(_l3485, _r3485)); }))) {
      if (pn_truthy(({ PVal _a3486 = ({ PVal _l3487 = pn_len(pv_stack); PVal _r3487 = pn_int(0LL); pn_bool(pn_cmp(_l3487, _r3487) > 0); }); pn_truthy(_a3486) ? (({ PVal _l3488 = pn_get(pv_stack, ({ PVal _l3489 = pn_len(pv_stack); PVal _r3489 = pn_int(1LL); pn_sub(_l3489, _r3489); })); PVal _r3488 = pn_str(".."); pn_bool(!pn_eq(_l3488, _r3488)); })) : _a3486; }))) {
        (void)(pn_list_pop(pv_stack));
      } else {
        if (pn_truthy(pn_bool(!pn_truthy(pv_absolute)))) {
          (void)(pn_list_push(pv_stack, pn_str("..")));
        }
      }
    } else {
      (void)(pn_list_push(pv_stack, pv_p));
    }
    pv_i = ({ PVal _l3490 = pv_i; PVal _r3490 = pn_int(1LL); pn_add(_l3490, _r3490); });
  }
  PVal pv_out = pn_join(pv_stack, pn_str("/"));
  if (pn_truthy(pv_absolute)) {
    { PVal _rv = ({ PVal _l3491 = pn_str("/"); PVal _r3491 = pv_out; pn_add(_l3491, _r3491); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3492 = pn_len(pv_out); PVal _r3492 = pn_int(0LL); pn_bool(pn_eq(_l3492, _r3492)); }))) {
    { PVal _rv = pn_str("."); return _rv; }
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_m11_js_resolve_module(PVal pv_base_file, PVal pv_imp_path) {
  PVal pv_target = pv_imp_path;
  if (pn_truthy(pn_bool(!pn_truthy(pn_starts_with(pv_target, pn_str("/")))))) {
    pv_target = ({ PVal _l3493 = ({ PVal _l3494 = pf_m11_js_dirname(pv_base_file); PVal _r3494 = pn_str("/"); pn_add(_l3494, _r3494); }); PVal _r3493 = pv_target; pn_add(_l3493, _r3493); });
  }
  if (pn_truthy(pn_bool(!pn_truthy(pn_ends_with(pv_target, pn_str(".pn")))))) {
    pv_target = ({ PVal _l3495 = pv_target; PVal _r3495 = pn_str(".pn"); pn_add(_l3495, _r3495); });
  }
  { PVal _rv = pf_m11_js_normalize(pv_target); return _rv; }
  return pn_null();
}

static PVal pf_m11_js_collect(PVal pv_file_path, PVal pv_visited, PVal pv_mod_exports, PVal pv_mod_counter, PVal pv_fn_nodes, PVal pv_main_stmts, PVal pv_is_entry) {
  PVal pv_norm = pf_m11_js_normalize(pv_file_path);
  if (pn_truthy(pn_dict_has(pv_visited, pv_norm))) {
    return pn_null();
  }
  pn_set(pv_visited, pv_norm, pn_bool(1));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_norm))))) {
    (void)(pn_print((PVal[]){({ PVal _l3496 = pn_str("error: imported module not found: "); PVal _r3496 = pv_norm; pn_add(_l3496, _r3496); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  PVal pv_src = pn_read_file(pv_norm);
  PVal pv_ctx = pf_m1_make_context(pv_norm, pv_src);
  PVal pv_prog = pf_m4_parse(pv_ctx, pf_m2_tokenize(pv_ctx));
  if (pn_truthy(({ PVal _l3497 = pn_get(pv_ctx, pn_str("errors")); PVal _r3497 = pn_int(0LL); pn_bool(pn_eq(_l3497, _r3497)); }))) {
    (void)(pf_m6_check(pv_ctx, pv_prog));
  }
  if (pn_truthy(({ PVal _l3498 = pn_get(pv_ctx, pn_str("errors")); PVal _r3498 = pn_int(0LL); pn_bool(pn_cmp(_l3498, _r3498) > 0); }))) {
    (void)(pn_print((PVal[]){pf_m1_format_human(pv_ctx)}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  PVal pv_prefix = pn_str("");
  if (pn_truthy(pn_bool(!pn_truthy(pv_is_entry)))) {
    PVal pv_mid = pn_get(pv_mod_counter, pn_str("n"));
    pn_set(pv_mod_counter, pn_str("n"), ({ PVal _l3499 = pv_mid; PVal _r3499 = pn_int(1LL); pn_add(_l3499, _r3499); }));
    pv_prefix = ({ PVal _l3500 = ({ PVal _l3501 = pn_str("m"); PVal _r3501 = pn_to_str(pv_mid); pn_add(_l3501, _r3501); }); PVal _r3500 = pn_str("_"); pn_add(_l3500, _r3500); });
  }
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3502 = pv_i; PVal _r3502 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3502, _r3502) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _a3503 = ({ PVal _a3504 = ({ PVal _l3505 = pn_get(pv_s, pn_str("k")); PVal _r3505 = pn_str("Import"); pn_bool(pn_eq(_l3505, _r3505)); }); pn_truthy(_a3504) ? (pn_dict_has(pv_s, pn_str("path"))) : _a3504; }); pn_truthy(_a3503) ? (({ PVal _l3506 = pn_len(pn_get(pv_s, pn_str("path"))); PVal _r3506 = pn_int(0LL); pn_bool(pn_cmp(_l3506, _r3506) > 0); })) : _a3503; }))) {
      PVal pv_dep = pf_m11_js_resolve_module(pv_norm, pn_get(pv_s, pn_str("path")));
      (void)(pf_m11_js_collect(pv_dep, pv_visited, pv_mod_exports, pv_mod_counter, pv_fn_nodes, pv_main_stmts, pn_bool(0)));
    }
    pv_i = ({ PVal _l3507 = pv_i; PVal _r3507 = pn_int(1LL); pn_add(_l3507, _r3507); });
  }
  PVal pv_local_fns = pn_dict_new();
  PVal pv_exports = pn_dict_new();
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3508 = pv_i; PVal _r3508 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3508, _r3508) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l3509 = pn_get(pv_s, pn_str("k")); PVal _r3509 = pn_str("Fn"); pn_bool(pn_eq(_l3509, _r3509)); }))) {
      PVal pv_mangled = ({ PVal _l3510 = pv_prefix; PVal _r3510 = pn_get(pv_s, pn_str("name")); pn_add(_l3510, _r3510); });
      pn_set(pv_local_fns, pn_get(pv_s, pn_str("name")), pv_mangled);
      pn_set(pv_exports, pn_get(pv_s, pn_str("name")), pv_mangled);
    }
    pv_i = ({ PVal _l3511 = pv_i; PVal _r3511 = pn_int(1LL); pn_add(_l3511, _r3511); });
  }
  pn_set(pv_mod_exports, pv_norm, pv_exports);
  PVal pv_mod_fn_map = pn_dict_new();
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3512 = pv_i; PVal _r3512 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3512, _r3512) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _a3513 = ({ PVal _a3514 = ({ PVal _l3515 = pn_get(pv_s, pn_str("k")); PVal _r3515 = pn_str("Import"); pn_bool(pn_eq(_l3515, _r3515)); }); pn_truthy(_a3514) ? (pn_dict_has(pv_s, pn_str("path"))) : _a3514; }); pn_truthy(_a3513) ? (({ PVal _l3516 = pn_len(pn_get(pv_s, pn_str("path"))); PVal _r3516 = pn_int(0LL); pn_bool(pn_cmp(_l3516, _r3516) > 0); })) : _a3513; }))) {
      PVal pv_dep = pf_m11_js_resolve_module(pv_norm, pn_get(pv_s, pn_str("path")));
      if (pn_truthy(pn_dict_has(pv_mod_exports, pv_dep))) {
        PVal pv_dep_exp = pn_get(pv_mod_exports, pv_dep);
        PVal pv_s_aliases = pn_dict_new();
        if (pn_truthy(pn_dict_has(pv_s, pn_str("aliases")))) {
          pv_s_aliases = pn_get(pv_s, pn_str("aliases"));
        }
        PVal pv_ni = pn_int(0LL);
        while (pn_truthy(({ PVal _l3517 = pv_ni; PVal _r3517 = pn_len(pn_get(pv_s, pn_str("names"))); pn_bool(pn_cmp(_l3517, _r3517) < 0); }))) {
          PVal pv_local_name = pn_get(pn_get(pv_s, pn_str("names")), pv_ni);
          PVal pv_orig_name = pv_local_name;
          if (pn_truthy(pn_dict_has(pv_s_aliases, pv_local_name))) {
            pv_orig_name = pn_get(pv_s_aliases, pv_local_name);
          }
          if (pn_truthy(pn_dict_has(pv_dep_exp, pv_orig_name))) {
            pn_set(pv_mod_fn_map, pv_local_name, pn_get(pv_dep_exp, pv_orig_name));
          }
          pv_ni = ({ PVal _l3518 = pv_ni; PVal _r3518 = pn_int(1LL); pn_add(_l3518, _r3518); });
        }
      }
    }
    pv_i = ({ PVal _l3519 = pv_i; PVal _r3519 = pn_int(1LL); pn_add(_l3519, _r3519); });
  }
  { PVal _it3520 = pn_iter_keys(pv_local_fns); for (int64_t _i3520 = 0; _i3520 < _it3520.u.l->len; _i3520++) { PVal pv_lname = _it3520.u.l->items[_i3520];
    pn_set(pv_mod_fn_map, pv_lname, pn_get(pv_local_fns, pv_lname));
  } }
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3521 = pv_i; PVal _r3521 = pn_len(pv_stmts); pn_bool(pn_cmp(_l3521, _r3521) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l3522 = pn_get(pv_s, pn_str("k")); PVal _r3522 = pn_str("Fn"); pn_bool(pn_eq(_l3522, _r3522)); }))) {
      pn_set(pv_s, pn_str("_mangled"), pn_get(pv_local_fns, pn_get(pv_s, pn_str("name"))));
      pn_set(pv_s, pn_str("_fn_map"), pv_mod_fn_map);
      (void)(pn_list_push(pv_fn_nodes, pv_s));
    } else {
      if (pn_truthy(({ PVal _a3523 = ({ PVal _a3524 = pv_is_entry; pn_truthy(_a3524) ? (({ PVal _l3525 = pn_get(pv_s, pn_str("k")); PVal _r3525 = pn_str("Import"); pn_bool(!pn_eq(_l3525, _r3525)); })) : _a3524; }); pn_truthy(_a3523) ? (({ PVal _l3526 = pn_get(pv_s, pn_str("k")); PVal _r3526 = pn_str("Struct"); pn_bool(!pn_eq(_l3526, _r3526)); })) : _a3523; }))) {
        pn_set(pv_s, pn_str("_fn_map"), pv_mod_fn_map);
        (void)(pn_list_push(pv_main_stmts, pv_s));
      } else {
        if (pn_truthy(({ PVal _a3527 = pn_bool(!pn_truthy(pv_is_entry)); pn_truthy(_a3527) ? (({ PVal _l3528 = pn_get(pv_s, pn_str("k")); PVal _r3528 = pn_str("Let"); pn_bool(pn_eq(_l3528, _r3528)); })) : _a3527; }))) {
          pn_set(pv_s, pn_str("_fn_map"), pv_mod_fn_map);
          (void)(pn_list_push(pv_main_stmts, pv_s));
        }
      }
    }
    pv_i = ({ PVal _l3529 = pv_i; PVal _r3529 = pn_int(1LL); pn_add(_l3529, _r3529); });
  }
  return pn_null();
}

static PVal pf_m11_js_emit_expr(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l3530 = pv_k; PVal _r3530 = pn_str("Null"); pn_bool(pn_eq(_l3530, _r3530)); }))) {
    { PVal _rv = pn_str("null"); return _rv; }
  }
  if (pn_truthy(({ PVal _l3531 = pv_k; PVal _r3531 = pn_str("Bool"); pn_bool(pn_eq(_l3531, _r3531)); }))) {
    if (pn_truthy(pn_get(pv_e, pn_str("v")))) {
      { PVal _rv = pn_str("true"); return _rv; }
    }
    { PVal _rv = pn_str("false"); return _rv; }
  }
  if (pn_truthy(({ PVal _l3532 = pv_k; PVal _r3532 = pn_str("Int"); pn_bool(pn_eq(_l3532, _r3532)); }))) {
    { PVal _rv = pn_to_str(pn_get(pv_e, pn_str("v"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l3533 = pv_k; PVal _r3533 = pn_str("Float"); pn_bool(pn_eq(_l3533, _r3533)); }))) {
    { PVal _rv = pf_m11_js_num_lit(pn_get(pv_e, pn_str("v"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l3534 = pv_k; PVal _r3534 = pn_str("Str"); pn_bool(pn_eq(_l3534, _r3534)); }))) {
    { PVal _rv = ({ PVal _l3535 = ({ PVal _l3536 = pn_str("\""); PVal _r3536 = pf_m11_js_str_escape(pn_get(pv_e, pn_str("v"))); pn_add(_l3536, _r3536); }); PVal _r3535 = pn_str("\""); pn_add(_l3535, _r3535); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3537 = pv_k; PVal _r3537 = pn_str("Ident"); pn_bool(pn_eq(_l3537, _r3537)); }))) {
    { PVal _rv = pf_m11_js_var(pn_get(pv_e, pn_str("name"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l3538 = pv_k; PVal _r3538 = pn_str("Array"); pn_bool(pn_eq(_l3538, _r3538)); }))) {
    PVal pv_items = pn_get(pv_e, pn_str("items"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3539 = pv_i; PVal _r3539 = pn_len(pv_items); pn_bool(pn_cmp(_l3539, _r3539) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_m11_js_emit_expr(pv_state, pn_get(pv_items, pv_i))));
      pv_i = ({ PVal _l3540 = pv_i; PVal _r3540 = pn_int(1LL); pn_add(_l3540, _r3540); });
    }
    { PVal _rv = ({ PVal _l3541 = ({ PVal _l3542 = pn_str("["); PVal _r3542 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3542, _r3542); }); PVal _r3541 = pn_str("]"); pn_add(_l3541, _r3541); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3543 = pv_k; PVal _r3543 = pn_str("Dict"); pn_bool(pn_eq(_l3543, _r3543)); }))) {
    PVal pv_entries = pn_get(pv_e, pn_str("entries"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3544 = pv_i; PVal _r3544 = pn_len(pv_entries); pn_bool(pn_cmp(_l3544, _r3544) < 0); }))) {
      PVal pv_pair = pn_get(pv_entries, pv_i);
      (void)(pn_list_push(pv_parts, ({ PVal _l3545 = ({ PVal _l3546 = ({ PVal _l3547 = ({ PVal _l3548 = pn_str("["); PVal _r3548 = pf_m11_js_emit_expr(pv_state, pn_get(pv_pair, pn_int(0LL))); pn_add(_l3548, _r3548); }); PVal _r3547 = pn_str(", "); pn_add(_l3547, _r3547); }); PVal _r3546 = pf_m11_js_emit_expr(pv_state, pn_get(pv_pair, pn_int(1LL))); pn_add(_l3546, _r3546); }); PVal _r3545 = pn_str("]"); pn_add(_l3545, _r3545); })));
      pv_i = ({ PVal _l3549 = pv_i; PVal _r3549 = pn_int(1LL); pn_add(_l3549, _r3549); });
    }
    { PVal _rv = ({ PVal _l3550 = ({ PVal _l3551 = pn_str("__pano.makeDict(["); PVal _r3551 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3551, _r3551); }); PVal _r3550 = pn_str("])"); pn_add(_l3550, _r3550); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3552 = pv_k; PVal _r3552 = pn_str("Un"); pn_bool(pn_eq(_l3552, _r3552)); }))) {
    PVal pv_inner = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l3553 = pn_get(pv_e, pn_str("op")); PVal _r3553 = pn_str("not"); pn_bool(pn_eq(_l3553, _r3553)); }))) {
      { PVal _rv = ({ PVal _l3554 = ({ PVal _l3555 = pn_str("(!__pano.truthy("); PVal _r3555 = pv_inner; pn_add(_l3555, _r3555); }); PVal _r3554 = pn_str("))"); pn_add(_l3554, _r3554); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l3556 = ({ PVal _l3557 = pn_str("(-__pano.num("); PVal _r3557 = pv_inner; pn_add(_l3557, _r3557); }); PVal _r3556 = pn_str("))"); pn_add(_l3556, _r3556); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3558 = pv_k; PVal _r3558 = pn_str("Bin"); pn_bool(pn_eq(_l3558, _r3558)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    PVal pv_l = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_r = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _l3559 = pv_op; PVal _r3559 = pn_str("and"); pn_bool(pn_eq(_l3559, _r3559)); }))) {
      { PVal _rv = ({ PVal _l3560 = ({ PVal _l3561 = ({ PVal _l3562 = ({ PVal _l3563 = pn_str("(function(_v){ return __pano.truthy(_v) ? ("); PVal _r3563 = pv_r; pn_add(_l3563, _r3563); }); PVal _r3562 = pn_str(") : _v; })("); pn_add(_l3562, _r3562); }); PVal _r3561 = pv_l; pn_add(_l3561, _r3561); }); PVal _r3560 = pn_str(")"); pn_add(_l3560, _r3560); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3564 = pv_op; PVal _r3564 = pn_str("or"); pn_bool(pn_eq(_l3564, _r3564)); }))) {
      { PVal _rv = ({ PVal _l3565 = ({ PVal _l3566 = ({ PVal _l3567 = ({ PVal _l3568 = pn_str("(function(_v){ return __pano.truthy(_v) ? _v : ("); PVal _r3568 = pv_r; pn_add(_l3568, _r3568); }); PVal _r3567 = pn_str("); })("); pn_add(_l3567, _r3567); }); PVal _r3566 = pv_l; pn_add(_l3566, _r3566); }); PVal _r3565 = pn_str(")"); pn_add(_l3565, _r3565); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3569 = pv_op; PVal _r3569 = pn_str("+"); pn_bool(pn_eq(_l3569, _r3569)); }))) {
      { PVal _rv = ({ PVal _l3570 = ({ PVal _l3571 = ({ PVal _l3572 = ({ PVal _l3573 = pn_str("__pano.add("); PVal _r3573 = pv_l; pn_add(_l3573, _r3573); }); PVal _r3572 = pn_str(", "); pn_add(_l3572, _r3572); }); PVal _r3571 = pv_r; pn_add(_l3571, _r3571); }); PVal _r3570 = pn_str(")"); pn_add(_l3570, _r3570); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3574 = pv_op; PVal _r3574 = pn_str("-"); pn_bool(pn_eq(_l3574, _r3574)); }))) {
      { PVal _rv = ({ PVal _l3575 = ({ PVal _l3576 = ({ PVal _l3577 = ({ PVal _l3578 = pn_str("__pano.sub("); PVal _r3578 = pv_l; pn_add(_l3578, _r3578); }); PVal _r3577 = pn_str(", "); pn_add(_l3577, _r3577); }); PVal _r3576 = pv_r; pn_add(_l3576, _r3576); }); PVal _r3575 = pn_str(")"); pn_add(_l3575, _r3575); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3579 = pv_op; PVal _r3579 = pn_str("*"); pn_bool(pn_eq(_l3579, _r3579)); }))) {
      { PVal _rv = ({ PVal _l3580 = ({ PVal _l3581 = ({ PVal _l3582 = ({ PVal _l3583 = pn_str("__pano.mul("); PVal _r3583 = pv_l; pn_add(_l3583, _r3583); }); PVal _r3582 = pn_str(", "); pn_add(_l3582, _r3582); }); PVal _r3581 = pv_r; pn_add(_l3581, _r3581); }); PVal _r3580 = pn_str(")"); pn_add(_l3580, _r3580); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3584 = pv_op; PVal _r3584 = pn_str("/"); pn_bool(pn_eq(_l3584, _r3584)); }))) {
      if (pn_truthy(({ PVal _a3585 = pn_dict_has(pv_e, pn_str("div_float")); pn_truthy(_a3585) ? (pn_get(pv_e, pn_str("div_float"))) : _a3585; }))) {
        { PVal _rv = ({ PVal _l3586 = ({ PVal _l3587 = ({ PVal _l3588 = ({ PVal _l3589 = pn_str("__pano.fdiv("); PVal _r3589 = pv_l; pn_add(_l3589, _r3589); }); PVal _r3588 = pn_str(", "); pn_add(_l3588, _r3588); }); PVal _r3587 = pv_r; pn_add(_l3587, _r3587); }); PVal _r3586 = pn_str(")"); pn_add(_l3586, _r3586); }); return _rv; }
      }
      { PVal _rv = ({ PVal _l3590 = ({ PVal _l3591 = ({ PVal _l3592 = ({ PVal _l3593 = pn_str("__pano.div("); PVal _r3593 = pv_l; pn_add(_l3593, _r3593); }); PVal _r3592 = pn_str(", "); pn_add(_l3592, _r3592); }); PVal _r3591 = pv_r; pn_add(_l3591, _r3591); }); PVal _r3590 = pn_str(")"); pn_add(_l3590, _r3590); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3594 = pv_op; PVal _r3594 = pn_str("div"); pn_bool(pn_eq(_l3594, _r3594)); }))) {
      { PVal _rv = ({ PVal _l3595 = ({ PVal _l3596 = ({ PVal _l3597 = ({ PVal _l3598 = pn_str("__pano.idiv("); PVal _r3598 = pv_l; pn_add(_l3598, _r3598); }); PVal _r3597 = pn_str(", "); pn_add(_l3597, _r3597); }); PVal _r3596 = pv_r; pn_add(_l3596, _r3596); }); PVal _r3595 = pn_str(")"); pn_add(_l3595, _r3595); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3599 = pv_op; PVal _r3599 = pn_str("%"); pn_bool(pn_eq(_l3599, _r3599)); }))) {
      { PVal _rv = ({ PVal _l3600 = ({ PVal _l3601 = ({ PVal _l3602 = ({ PVal _l3603 = pn_str("__pano.mod("); PVal _r3603 = pv_l; pn_add(_l3603, _r3603); }); PVal _r3602 = pn_str(", "); pn_add(_l3602, _r3602); }); PVal _r3601 = pv_r; pn_add(_l3601, _r3601); }); PVal _r3600 = pn_str(")"); pn_add(_l3600, _r3600); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3604 = pv_op; PVal _r3604 = pn_str("=="); pn_bool(pn_eq(_l3604, _r3604)); }))) {
      { PVal _rv = ({ PVal _l3605 = ({ PVal _l3606 = ({ PVal _l3607 = ({ PVal _l3608 = pn_str("__pano.deepEq("); PVal _r3608 = pv_l; pn_add(_l3608, _r3608); }); PVal _r3607 = pn_str(", "); pn_add(_l3607, _r3607); }); PVal _r3606 = pv_r; pn_add(_l3606, _r3606); }); PVal _r3605 = pn_str(")"); pn_add(_l3605, _r3605); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3609 = pv_op; PVal _r3609 = pn_str("!="); pn_bool(pn_eq(_l3609, _r3609)); }))) {
      { PVal _rv = ({ PVal _l3610 = ({ PVal _l3611 = ({ PVal _l3612 = ({ PVal _l3613 = pn_str("(!__pano.deepEq("); PVal _r3613 = pv_l; pn_add(_l3613, _r3613); }); PVal _r3612 = pn_str(", "); pn_add(_l3612, _r3612); }); PVal _r3611 = pv_r; pn_add(_l3611, _r3611); }); PVal _r3610 = pn_str("))"); pn_add(_l3610, _r3610); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3614 = pv_op; PVal _r3614 = pn_str("<"); pn_bool(pn_eq(_l3614, _r3614)); }))) {
      { PVal _rv = ({ PVal _l3615 = ({ PVal _l3616 = ({ PVal _l3617 = ({ PVal _l3618 = pn_str("(__pano.cmp("); PVal _r3618 = pv_l; pn_add(_l3618, _r3618); }); PVal _r3617 = pn_str(", "); pn_add(_l3617, _r3617); }); PVal _r3616 = pv_r; pn_add(_l3616, _r3616); }); PVal _r3615 = pn_str(") < 0)"); pn_add(_l3615, _r3615); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3619 = pv_op; PVal _r3619 = pn_str("<="); pn_bool(pn_eq(_l3619, _r3619)); }))) {
      { PVal _rv = ({ PVal _l3620 = ({ PVal _l3621 = ({ PVal _l3622 = ({ PVal _l3623 = pn_str("(__pano.cmp("); PVal _r3623 = pv_l; pn_add(_l3623, _r3623); }); PVal _r3622 = pn_str(", "); pn_add(_l3622, _r3622); }); PVal _r3621 = pv_r; pn_add(_l3621, _r3621); }); PVal _r3620 = pn_str(") <= 0)"); pn_add(_l3620, _r3620); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3624 = pv_op; PVal _r3624 = pn_str(">"); pn_bool(pn_eq(_l3624, _r3624)); }))) {
      { PVal _rv = ({ PVal _l3625 = ({ PVal _l3626 = ({ PVal _l3627 = ({ PVal _l3628 = pn_str("(__pano.cmp("); PVal _r3628 = pv_l; pn_add(_l3628, _r3628); }); PVal _r3627 = pn_str(", "); pn_add(_l3627, _r3627); }); PVal _r3626 = pv_r; pn_add(_l3626, _r3626); }); PVal _r3625 = pn_str(") > 0)"); pn_add(_l3625, _r3625); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3629 = pv_op; PVal _r3629 = pn_str(">="); pn_bool(pn_eq(_l3629, _r3629)); }))) {
      { PVal _rv = ({ PVal _l3630 = ({ PVal _l3631 = ({ PVal _l3632 = ({ PVal _l3633 = pn_str("(__pano.cmp("); PVal _r3633 = pv_l; pn_add(_l3633, _r3633); }); PVal _r3632 = pn_str(", "); pn_add(_l3632, _r3632); }); PVal _r3631 = pv_r; pn_add(_l3631, _r3631); }); PVal _r3630 = pn_str(") >= 0)"); pn_add(_l3630, _r3630); }); return _rv; }
    }
    { PVal _rv = pn_str("null"); return _rv; }
  }
  if (pn_truthy(({ PVal _l3634 = pv_k; PVal _r3634 = pn_str("Index"); pn_bool(pn_eq(_l3634, _r3634)); }))) {
    { PVal _rv = ({ PVal _l3635 = ({ PVal _l3636 = ({ PVal _l3637 = ({ PVal _l3638 = pn_str("__pano.get("); PVal _r3638 = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l3638, _r3638); }); PVal _r3637 = pn_str(", "); pn_add(_l3637, _r3637); }); PVal _r3636 = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("idx"))); pn_add(_l3636, _r3636); }); PVal _r3635 = pn_str(")"); pn_add(_l3635, _r3635); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3639 = pv_k; PVal _r3639 = pn_str("Slice"); pn_bool(pn_eq(_l3639, _r3639)); }))) {
    PVal pv_sc = pn_str("null");
    if (pn_truthy(({ PVal _l3640 = pn_get(pv_e, pn_str("start")); PVal _r3640 = pn_null(); pn_bool(!pn_eq(_l3640, _r3640)); }))) {
      pv_sc = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("start")));
    }
    PVal pv_ec = pn_str("null");
    if (pn_truthy(({ PVal _l3641 = pn_get(pv_e, pn_str("end")); PVal _r3641 = pn_null(); pn_bool(!pn_eq(_l3641, _r3641)); }))) {
      pv_ec = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("end")));
    }
    { PVal _rv = ({ PVal _l3642 = ({ PVal _l3643 = ({ PVal _l3644 = ({ PVal _l3645 = ({ PVal _l3646 = ({ PVal _l3647 = pn_str("__pano.slice("); PVal _r3647 = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l3647, _r3647); }); PVal _r3646 = pn_str(", "); pn_add(_l3646, _r3646); }); PVal _r3645 = pv_sc; pn_add(_l3645, _r3645); }); PVal _r3644 = pn_str(", "); pn_add(_l3644, _r3644); }); PVal _r3643 = pv_ec; pn_add(_l3643, _r3643); }); PVal _r3642 = pn_str(")"); pn_add(_l3642, _r3642); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3648 = pv_k; PVal _r3648 = pn_str("Field"); pn_bool(pn_eq(_l3648, _r3648)); }))) {
    { PVal _rv = ({ PVal _l3649 = ({ PVal _l3650 = ({ PVal _l3651 = ({ PVal _l3652 = pn_str("__pano.field("); PVal _r3652 = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l3652, _r3652); }); PVal _r3651 = pn_str(", \""); pn_add(_l3651, _r3651); }); PVal _r3650 = pf_m11_js_str_escape(pn_get(pv_e, pn_str("name"))); pn_add(_l3650, _r3650); }); PVal _r3649 = pn_str("\")"); pn_add(_l3649, _r3649); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3653 = pv_k; PVal _r3653 = pn_str("Method"); pn_bool(pn_eq(_l3653, _r3653)); }))) {
    PVal pv_obj = pf_m11_js_emit_expr(pv_state, pn_get(pv_e, pn_str("obj")));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3654 = pv_i; PVal _r3654 = pn_len(pv_args); pn_bool(pn_cmp(_l3654, _r3654) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_m11_js_emit_expr(pv_state, pn_get(pv_args, pv_i))));
      pv_i = ({ PVal _l3655 = pv_i; PVal _r3655 = pn_int(1LL); pn_add(_l3655, _r3655); });
    }
    { PVal _rv = ({ PVal _l3656 = ({ PVal _l3657 = ({ PVal _l3658 = ({ PVal _l3659 = ({ PVal _l3660 = ({ PVal _l3661 = pn_str("__pano.method("); PVal _r3661 = pv_obj; pn_add(_l3661, _r3661); }); PVal _r3660 = pn_str(", \""); pn_add(_l3660, _r3660); }); PVal _r3659 = pf_m11_js_str_escape(pn_get(pv_e, pn_str("name"))); pn_add(_l3659, _r3659); }); PVal _r3658 = pn_str("\", ["); pn_add(_l3658, _r3658); }); PVal _r3657 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3657, _r3657); }); PVal _r3656 = pn_str("])"); pn_add(_l3656, _r3656); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3662 = pv_k; PVal _r3662 = pn_str("Call"); pn_bool(pn_eq(_l3662, _r3662)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3663 = pv_i; PVal _r3663 = pn_len(pv_args); pn_bool(pn_cmp(_l3663, _r3663) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_m11_js_emit_expr(pv_state, pn_get(pv_args, pv_i))));
      pv_i = ({ PVal _l3664 = pv_i; PVal _r3664 = pn_int(1LL); pn_add(_l3664, _r3664); });
    }
    if (pn_truthy(({ PVal _l3665 = pn_get(pv_callee, pn_str("k")); PVal _r3665 = pn_str("Ident"); pn_bool(pn_eq(_l3665, _r3665)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(({ PVal _a3666 = pn_dict_has(pv_state, pn_str("aliases")); pn_truthy(_a3666) ? (pn_dict_has(pn_get(pv_state, pn_str("aliases")), pv_name)) : _a3666; }))) {
        pv_name = pn_get(pn_get(pv_state, pn_str("aliases")), pv_name);
      }
      if (pn_truthy(({ PVal _a3667 = pn_dict_has(pv_state, pn_str("fn_map")); pn_truthy(_a3667) ? (pn_dict_has(pn_get(pv_state, pn_str("fn_map")), pv_name)) : _a3667; }))) {
        { PVal _rv = ({ PVal _l3668 = ({ PVal _l3669 = ({ PVal _l3670 = pf_m11_js_fn(pn_get(pn_get(pv_state, pn_str("fn_map")), pv_name)); PVal _r3670 = pn_str("("); pn_add(_l3670, _r3670); }); PVal _r3669 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3669, _r3669); }); PVal _r3668 = pn_str(")"); pn_add(_l3668, _r3668); }); return _rv; }
      }
      if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("fn_names")), pv_name))) {
        { PVal _rv = ({ PVal _l3671 = ({ PVal _l3672 = ({ PVal _l3673 = pf_m11_js_fn(pv_name); PVal _r3673 = pn_str("("); pn_add(_l3673, _r3673); }); PVal _r3672 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3672, _r3672); }); PVal _r3671 = pn_str(")"); pn_add(_l3671, _r3671); }); return _rv; }
      }
      { PVal _rv = ({ PVal _l3674 = ({ PVal _l3675 = ({ PVal _l3676 = ({ PVal _l3677 = pn_str("__pano.call(\""); PVal _r3677 = pf_m11_js_str_escape(pv_name); pn_add(_l3677, _r3677); }); PVal _r3676 = pn_str("\", ["); pn_add(_l3676, _r3676); }); PVal _r3675 = pn_join(pv_parts, pn_str(", ")); pn_add(_l3675, _r3675); }); PVal _r3674 = pn_str("])"); pn_add(_l3674, _r3674); }); return _rv; }
    }
  }
  { PVal _rv = pn_str("null"); return _rv; }
  return pn_null();
}

static PVal pf_m11_js_emit_stmt(PVal pv_state, PVal pv_s, PVal pv_indent, PVal pv_top_level) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l3678 = pv_k; PVal _r3678 = pn_str("Let"); pn_bool(pn_eq(_l3678, _r3678)); }))) {
    PVal pv_vexpr = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(pv_top_level)) {
      { PVal _rv = ({ PVal _l3679 = ({ PVal _l3680 = ({ PVal _l3681 = ({ PVal _l3682 = ({ PVal _l3683 = pv_indent; PVal _r3683 = pn_str("var "); pn_add(_l3683, _r3683); }); PVal _r3682 = pf_m11_js_var(pn_get(pv_s, pn_str("name"))); pn_add(_l3682, _r3682); }); PVal _r3681 = pn_str(" = "); pn_add(_l3681, _r3681); }); PVal _r3680 = pv_vexpr; pn_add(_l3680, _r3680); }); PVal _r3679 = pn_str(";\n"); pn_add(_l3679, _r3679); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l3684 = ({ PVal _l3685 = ({ PVal _l3686 = ({ PVal _l3687 = ({ PVal _l3688 = pv_indent; PVal _r3688 = pn_str("let "); pn_add(_l3688, _r3688); }); PVal _r3687 = pf_m11_js_var(pn_get(pv_s, pn_str("name"))); pn_add(_l3687, _r3687); }); PVal _r3686 = pn_str(" = "); pn_add(_l3686, _r3686); }); PVal _r3685 = pv_vexpr; pn_add(_l3685, _r3685); }); PVal _r3684 = pn_str(";\n"); pn_add(_l3684, _r3684); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3689 = pv_k; PVal _r3689 = pn_str("Assign"); pn_bool(pn_eq(_l3689, _r3689)); }))) {
    PVal pv_op = pn_get(pv_s, pn_str("op"));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    PVal pv_rhs = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val")));
    PVal pv_use_fdiv = ({ PVal _a3690 = pn_dict_has(pv_s, pn_str("div_float")); pn_truthy(_a3690) ? (pn_get(pv_s, pn_str("div_float"))) : _a3690; });
    PVal pv_div_fn = pn_str("__pano.div");
    if (pn_truthy(pv_use_fdiv)) {
      pv_div_fn = pn_str("__pano.fdiv");
    }
    if (pn_truthy(({ PVal _l3691 = pn_get(pv_tgt, pn_str("k")); PVal _r3691 = pn_str("Ident"); pn_bool(pn_eq(_l3691, _r3691)); }))) {
      PVal pv_vn = pf_m11_js_var(pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l3692 = pv_op; PVal _r3692 = pn_str("="); pn_bool(pn_eq(_l3692, _r3692)); }))) {
        { PVal _rv = ({ PVal _l3693 = ({ PVal _l3694 = ({ PVal _l3695 = ({ PVal _l3696 = pv_indent; PVal _r3696 = pv_vn; pn_add(_l3696, _r3696); }); PVal _r3695 = pn_str(" = "); pn_add(_l3695, _r3695); }); PVal _r3694 = pv_rhs; pn_add(_l3694, _r3694); }); PVal _r3693 = pn_str(";\n"); pn_add(_l3693, _r3693); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3697 = pv_op; PVal _r3697 = pn_str("+="); pn_bool(pn_eq(_l3697, _r3697)); }))) {
        { PVal _rv = ({ PVal _l3698 = ({ PVal _l3699 = ({ PVal _l3700 = ({ PVal _l3701 = ({ PVal _l3702 = ({ PVal _l3703 = pv_indent; PVal _r3703 = pv_vn; pn_add(_l3703, _r3703); }); PVal _r3702 = pn_str(" = __pano.add("); pn_add(_l3702, _r3702); }); PVal _r3701 = pv_vn; pn_add(_l3701, _r3701); }); PVal _r3700 = pn_str(", "); pn_add(_l3700, _r3700); }); PVal _r3699 = pv_rhs; pn_add(_l3699, _r3699); }); PVal _r3698 = pn_str(");\n"); pn_add(_l3698, _r3698); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3704 = pv_op; PVal _r3704 = pn_str("-="); pn_bool(pn_eq(_l3704, _r3704)); }))) {
        { PVal _rv = ({ PVal _l3705 = ({ PVal _l3706 = ({ PVal _l3707 = ({ PVal _l3708 = ({ PVal _l3709 = ({ PVal _l3710 = pv_indent; PVal _r3710 = pv_vn; pn_add(_l3710, _r3710); }); PVal _r3709 = pn_str(" = __pano.sub("); pn_add(_l3709, _r3709); }); PVal _r3708 = pv_vn; pn_add(_l3708, _r3708); }); PVal _r3707 = pn_str(", "); pn_add(_l3707, _r3707); }); PVal _r3706 = pv_rhs; pn_add(_l3706, _r3706); }); PVal _r3705 = pn_str(");\n"); pn_add(_l3705, _r3705); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3711 = pv_op; PVal _r3711 = pn_str("*="); pn_bool(pn_eq(_l3711, _r3711)); }))) {
        { PVal _rv = ({ PVal _l3712 = ({ PVal _l3713 = ({ PVal _l3714 = ({ PVal _l3715 = ({ PVal _l3716 = ({ PVal _l3717 = pv_indent; PVal _r3717 = pv_vn; pn_add(_l3717, _r3717); }); PVal _r3716 = pn_str(" = __pano.mul("); pn_add(_l3716, _r3716); }); PVal _r3715 = pv_vn; pn_add(_l3715, _r3715); }); PVal _r3714 = pn_str(", "); pn_add(_l3714, _r3714); }); PVal _r3713 = pv_rhs; pn_add(_l3713, _r3713); }); PVal _r3712 = pn_str(");\n"); pn_add(_l3712, _r3712); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3718 = pv_op; PVal _r3718 = pn_str("/="); pn_bool(pn_eq(_l3718, _r3718)); }))) {
        { PVal _rv = ({ PVal _l3719 = ({ PVal _l3720 = ({ PVal _l3721 = ({ PVal _l3722 = ({ PVal _l3723 = ({ PVal _l3724 = ({ PVal _l3725 = ({ PVal _l3726 = pv_indent; PVal _r3726 = pv_vn; pn_add(_l3726, _r3726); }); PVal _r3725 = pn_str(" = "); pn_add(_l3725, _r3725); }); PVal _r3724 = pv_div_fn; pn_add(_l3724, _r3724); }); PVal _r3723 = pn_str("("); pn_add(_l3723, _r3723); }); PVal _r3722 = pv_vn; pn_add(_l3722, _r3722); }); PVal _r3721 = pn_str(", "); pn_add(_l3721, _r3721); }); PVal _r3720 = pv_rhs; pn_add(_l3720, _r3720); }); PVal _r3719 = pn_str(");\n"); pn_add(_l3719, _r3719); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l3727 = pv_op; PVal _r3727 = pn_str("%="); pn_bool(pn_eq(_l3727, _r3727)); }))) {
        { PVal _rv = ({ PVal _l3728 = ({ PVal _l3729 = ({ PVal _l3730 = ({ PVal _l3731 = ({ PVal _l3732 = ({ PVal _l3733 = pv_indent; PVal _r3733 = pv_vn; pn_add(_l3733, _r3733); }); PVal _r3732 = pn_str(" = __pano.mod("); pn_add(_l3732, _r3732); }); PVal _r3731 = pv_vn; pn_add(_l3731, _r3731); }); PVal _r3730 = pn_str(", "); pn_add(_l3730, _r3730); }); PVal _r3729 = pv_rhs; pn_add(_l3729, _r3729); }); PVal _r3728 = pn_str(");\n"); pn_add(_l3728, _r3728); }); return _rv; }
      }
    }
    if (pn_truthy(({ PVal _l3734 = pn_get(pv_tgt, pn_str("k")); PVal _r3734 = pn_str("Index"); pn_bool(pn_eq(_l3734, _r3734)); }))) {
      PVal pv_obj = pf_m11_js_emit_expr(pv_state, pn_get(pv_tgt, pn_str("obj")));
      PVal pv_idx = pf_m11_js_emit_expr(pv_state, pn_get(pv_tgt, pn_str("idx")));
      if (pn_truthy(({ PVal _l3735 = pv_op; PVal _r3735 = pn_str("="); pn_bool(pn_eq(_l3735, _r3735)); }))) {
        { PVal _rv = ({ PVal _l3736 = ({ PVal _l3737 = ({ PVal _l3738 = ({ PVal _l3739 = ({ PVal _l3740 = ({ PVal _l3741 = ({ PVal _l3742 = pv_indent; PVal _r3742 = pn_str("__pano.set("); pn_add(_l3742, _r3742); }); PVal _r3741 = pv_obj; pn_add(_l3741, _r3741); }); PVal _r3740 = pn_str(", "); pn_add(_l3740, _r3740); }); PVal _r3739 = pv_idx; pn_add(_l3739, _r3739); }); PVal _r3738 = pn_str(", "); pn_add(_l3738, _r3738); }); PVal _r3737 = pv_rhs; pn_add(_l3737, _r3737); }); PVal _r3736 = pn_str(");\n"); pn_add(_l3736, _r3736); }); return _rv; }
      }
      PVal pv_getter = ({ PVal _l3743 = ({ PVal _l3744 = ({ PVal _l3745 = ({ PVal _l3746 = pn_str("__pano.get("); PVal _r3746 = pv_obj; pn_add(_l3746, _r3746); }); PVal _r3745 = pn_str(", "); pn_add(_l3745, _r3745); }); PVal _r3744 = pv_idx; pn_add(_l3744, _r3744); }); PVal _r3743 = pn_str(")"); pn_add(_l3743, _r3743); });
      PVal pv_comb = ({ PVal _l3747 = ({ PVal _l3748 = ({ PVal _l3749 = ({ PVal _l3750 = pn_str("__pano.add("); PVal _r3750 = pv_getter; pn_add(_l3750, _r3750); }); PVal _r3749 = pn_str(", "); pn_add(_l3749, _r3749); }); PVal _r3748 = pv_rhs; pn_add(_l3748, _r3748); }); PVal _r3747 = pn_str(")"); pn_add(_l3747, _r3747); });
      if (pn_truthy(({ PVal _l3751 = pv_op; PVal _r3751 = pn_str("-="); pn_bool(pn_eq(_l3751, _r3751)); }))) {
        pv_comb = ({ PVal _l3752 = ({ PVal _l3753 = ({ PVal _l3754 = ({ PVal _l3755 = pn_str("__pano.sub("); PVal _r3755 = pv_getter; pn_add(_l3755, _r3755); }); PVal _r3754 = pn_str(", "); pn_add(_l3754, _r3754); }); PVal _r3753 = pv_rhs; pn_add(_l3753, _r3753); }); PVal _r3752 = pn_str(")"); pn_add(_l3752, _r3752); });
      }
      if (pn_truthy(({ PVal _l3756 = pv_op; PVal _r3756 = pn_str("*="); pn_bool(pn_eq(_l3756, _r3756)); }))) {
        pv_comb = ({ PVal _l3757 = ({ PVal _l3758 = ({ PVal _l3759 = ({ PVal _l3760 = pn_str("__pano.mul("); PVal _r3760 = pv_getter; pn_add(_l3760, _r3760); }); PVal _r3759 = pn_str(", "); pn_add(_l3759, _r3759); }); PVal _r3758 = pv_rhs; pn_add(_l3758, _r3758); }); PVal _r3757 = pn_str(")"); pn_add(_l3757, _r3757); });
      }
      if (pn_truthy(({ PVal _l3761 = pv_op; PVal _r3761 = pn_str("/="); pn_bool(pn_eq(_l3761, _r3761)); }))) {
        pv_comb = ({ PVal _l3762 = ({ PVal _l3763 = ({ PVal _l3764 = ({ PVal _l3765 = ({ PVal _l3766 = pv_div_fn; PVal _r3766 = pn_str("("); pn_add(_l3766, _r3766); }); PVal _r3765 = pv_getter; pn_add(_l3765, _r3765); }); PVal _r3764 = pn_str(", "); pn_add(_l3764, _r3764); }); PVal _r3763 = pv_rhs; pn_add(_l3763, _r3763); }); PVal _r3762 = pn_str(")"); pn_add(_l3762, _r3762); });
      }
      if (pn_truthy(({ PVal _l3767 = pv_op; PVal _r3767 = pn_str("%="); pn_bool(pn_eq(_l3767, _r3767)); }))) {
        pv_comb = ({ PVal _l3768 = ({ PVal _l3769 = ({ PVal _l3770 = ({ PVal _l3771 = pn_str("__pano.mod("); PVal _r3771 = pv_getter; pn_add(_l3771, _r3771); }); PVal _r3770 = pn_str(", "); pn_add(_l3770, _r3770); }); PVal _r3769 = pv_rhs; pn_add(_l3769, _r3769); }); PVal _r3768 = pn_str(")"); pn_add(_l3768, _r3768); });
      }
      { PVal _rv = ({ PVal _l3772 = ({ PVal _l3773 = ({ PVal _l3774 = ({ PVal _l3775 = ({ PVal _l3776 = ({ PVal _l3777 = ({ PVal _l3778 = pv_indent; PVal _r3778 = pn_str("__pano.set("); pn_add(_l3778, _r3778); }); PVal _r3777 = pv_obj; pn_add(_l3777, _r3777); }); PVal _r3776 = pn_str(", "); pn_add(_l3776, _r3776); }); PVal _r3775 = pv_idx; pn_add(_l3775, _r3775); }); PVal _r3774 = pn_str(", "); pn_add(_l3774, _r3774); }); PVal _r3773 = pv_comb; pn_add(_l3773, _r3773); }); PVal _r3772 = pn_str(");\n"); pn_add(_l3772, _r3772); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l3779 = pn_get(pv_tgt, pn_str("k")); PVal _r3779 = pn_str("Field"); pn_bool(pn_eq(_l3779, _r3779)); }))) {
      PVal pv_obj = pf_m11_js_emit_expr(pv_state, pn_get(pv_tgt, pn_str("obj")));
      PVal pv_key = ({ PVal _l3780 = ({ PVal _l3781 = pn_str("\""); PVal _r3781 = pf_m11_js_str_escape(pn_get(pv_tgt, pn_str("name"))); pn_add(_l3781, _r3781); }); PVal _r3780 = pn_str("\""); pn_add(_l3780, _r3780); });
      if (pn_truthy(({ PVal _l3782 = pv_op; PVal _r3782 = pn_str("="); pn_bool(pn_eq(_l3782, _r3782)); }))) {
        { PVal _rv = ({ PVal _l3783 = ({ PVal _l3784 = ({ PVal _l3785 = ({ PVal _l3786 = ({ PVal _l3787 = ({ PVal _l3788 = ({ PVal _l3789 = pv_indent; PVal _r3789 = pn_str("__pano.set("); pn_add(_l3789, _r3789); }); PVal _r3788 = pv_obj; pn_add(_l3788, _r3788); }); PVal _r3787 = pn_str(", "); pn_add(_l3787, _r3787); }); PVal _r3786 = pv_key; pn_add(_l3786, _r3786); }); PVal _r3785 = pn_str(", "); pn_add(_l3785, _r3785); }); PVal _r3784 = pv_rhs; pn_add(_l3784, _r3784); }); PVal _r3783 = pn_str(");\n"); pn_add(_l3783, _r3783); }); return _rv; }
      }
      PVal pv_getter = ({ PVal _l3790 = ({ PVal _l3791 = ({ PVal _l3792 = ({ PVal _l3793 = pn_str("__pano.field("); PVal _r3793 = pv_obj; pn_add(_l3793, _r3793); }); PVal _r3792 = pn_str(", "); pn_add(_l3792, _r3792); }); PVal _r3791 = pv_key; pn_add(_l3791, _r3791); }); PVal _r3790 = pn_str(")"); pn_add(_l3790, _r3790); });
      PVal pv_comb = ({ PVal _l3794 = ({ PVal _l3795 = ({ PVal _l3796 = ({ PVal _l3797 = pn_str("__pano.add("); PVal _r3797 = pv_getter; pn_add(_l3797, _r3797); }); PVal _r3796 = pn_str(", "); pn_add(_l3796, _r3796); }); PVal _r3795 = pv_rhs; pn_add(_l3795, _r3795); }); PVal _r3794 = pn_str(")"); pn_add(_l3794, _r3794); });
      if (pn_truthy(({ PVal _l3798 = pv_op; PVal _r3798 = pn_str("-="); pn_bool(pn_eq(_l3798, _r3798)); }))) {
        pv_comb = ({ PVal _l3799 = ({ PVal _l3800 = ({ PVal _l3801 = ({ PVal _l3802 = pn_str("__pano.sub("); PVal _r3802 = pv_getter; pn_add(_l3802, _r3802); }); PVal _r3801 = pn_str(", "); pn_add(_l3801, _r3801); }); PVal _r3800 = pv_rhs; pn_add(_l3800, _r3800); }); PVal _r3799 = pn_str(")"); pn_add(_l3799, _r3799); });
      }
      if (pn_truthy(({ PVal _l3803 = pv_op; PVal _r3803 = pn_str("*="); pn_bool(pn_eq(_l3803, _r3803)); }))) {
        pv_comb = ({ PVal _l3804 = ({ PVal _l3805 = ({ PVal _l3806 = ({ PVal _l3807 = pn_str("__pano.mul("); PVal _r3807 = pv_getter; pn_add(_l3807, _r3807); }); PVal _r3806 = pn_str(", "); pn_add(_l3806, _r3806); }); PVal _r3805 = pv_rhs; pn_add(_l3805, _r3805); }); PVal _r3804 = pn_str(")"); pn_add(_l3804, _r3804); });
      }
      if (pn_truthy(({ PVal _l3808 = pv_op; PVal _r3808 = pn_str("/="); pn_bool(pn_eq(_l3808, _r3808)); }))) {
        pv_comb = ({ PVal _l3809 = ({ PVal _l3810 = ({ PVal _l3811 = ({ PVal _l3812 = ({ PVal _l3813 = pv_div_fn; PVal _r3813 = pn_str("("); pn_add(_l3813, _r3813); }); PVal _r3812 = pv_getter; pn_add(_l3812, _r3812); }); PVal _r3811 = pn_str(", "); pn_add(_l3811, _r3811); }); PVal _r3810 = pv_rhs; pn_add(_l3810, _r3810); }); PVal _r3809 = pn_str(")"); pn_add(_l3809, _r3809); });
      }
      if (pn_truthy(({ PVal _l3814 = pv_op; PVal _r3814 = pn_str("%="); pn_bool(pn_eq(_l3814, _r3814)); }))) {
        pv_comb = ({ PVal _l3815 = ({ PVal _l3816 = ({ PVal _l3817 = ({ PVal _l3818 = pn_str("__pano.mod("); PVal _r3818 = pv_getter; pn_add(_l3818, _r3818); }); PVal _r3817 = pn_str(", "); pn_add(_l3817, _r3817); }); PVal _r3816 = pv_rhs; pn_add(_l3816, _r3816); }); PVal _r3815 = pn_str(")"); pn_add(_l3815, _r3815); });
      }
      { PVal _rv = ({ PVal _l3819 = ({ PVal _l3820 = ({ PVal _l3821 = ({ PVal _l3822 = ({ PVal _l3823 = ({ PVal _l3824 = ({ PVal _l3825 = pv_indent; PVal _r3825 = pn_str("__pano.set("); pn_add(_l3825, _r3825); }); PVal _r3824 = pv_obj; pn_add(_l3824, _r3824); }); PVal _r3823 = pn_str(", "); pn_add(_l3823, _r3823); }); PVal _r3822 = pv_key; pn_add(_l3822, _r3822); }); PVal _r3821 = pn_str(", "); pn_add(_l3821, _r3821); }); PVal _r3820 = pv_comb; pn_add(_l3820, _r3820); }); PVal _r3819 = pn_str(");\n"); pn_add(_l3819, _r3819); }); return _rv; }
    }
    { PVal _rv = pn_str(""); return _rv; }
  }
  if (pn_truthy(({ PVal _l3826 = pv_k; PVal _r3826 = pn_str("Return"); pn_bool(pn_eq(_l3826, _r3826)); }))) {
    if (pn_truthy(({ PVal _l3827 = pn_get(pv_s, pn_str("val")); PVal _r3827 = pn_null(); pn_bool(pn_eq(_l3827, _r3827)); }))) {
      { PVal _rv = ({ PVal _l3828 = pv_indent; PVal _r3828 = pn_str("return null;\n"); pn_add(_l3828, _r3828); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l3829 = ({ PVal _l3830 = ({ PVal _l3831 = pv_indent; PVal _r3831 = pn_str("return "); pn_add(_l3831, _r3831); }); PVal _r3830 = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l3830, _r3830); }); PVal _r3829 = pn_str(";\n"); pn_add(_l3829, _r3829); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3832 = pv_k; PVal _r3832 = pn_str("Break"); pn_bool(pn_eq(_l3832, _r3832)); }))) {
    { PVal _rv = ({ PVal _l3833 = pv_indent; PVal _r3833 = pn_str("break;\n"); pn_add(_l3833, _r3833); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3834 = pv_k; PVal _r3834 = pn_str("Continue"); pn_bool(pn_eq(_l3834, _r3834)); }))) {
    { PVal _rv = ({ PVal _l3835 = pv_indent; PVal _r3835 = pn_str("continue;\n"); pn_add(_l3835, _r3835); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3836 = pv_k; PVal _r3836 = pn_str("Throw"); pn_bool(pn_eq(_l3836, _r3836)); }))) {
    { PVal _rv = ({ PVal _l3837 = ({ PVal _l3838 = ({ PVal _l3839 = pv_indent; PVal _r3839 = pn_str("throw "); pn_add(_l3839, _r3839); }); PVal _r3838 = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l3838, _r3838); }); PVal _r3837 = pn_str(";\n"); pn_add(_l3837, _r3837); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3840 = pv_k; PVal _r3840 = pn_str("Try"); pn_bool(pn_eq(_l3840, _r3840)); }))) {
    PVal pv_out = ({ PVal _l3841 = pv_indent; PVal _r3841 = pn_str("try {\n"); pn_add(_l3841, _r3841); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3842 = pv_i; PVal _r3842 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l3842, _r3842) < 0); }))) {
      pv_out = ({ PVal _l3843 = pv_out; PVal _r3843 = pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l3844 = pv_indent; PVal _r3844 = pn_str("  "); pn_add(_l3844, _r3844); }), pn_bool(0)); pn_add(_l3843, _r3843); });
      pv_i = ({ PVal _l3845 = pv_i; PVal _r3845 = pn_int(1LL); pn_add(_l3845, _r3845); });
    }
    pv_out = ({ PVal _l3846 = ({ PVal _l3847 = pv_out; PVal _r3847 = pv_indent; pn_add(_l3847, _r3847); }); PVal _r3846 = pn_str("} catch (_e) {\n"); pn_add(_l3846, _r3846); });
    pv_out = ({ PVal _l3848 = ({ PVal _l3849 = ({ PVal _l3850 = ({ PVal _l3851 = pv_out; PVal _r3851 = pv_indent; pn_add(_l3851, _r3851); }); PVal _r3850 = pn_str("  let "); pn_add(_l3850, _r3850); }); PVal _r3849 = pf_m11_js_var(pn_get(pv_s, pn_str("err"))); pn_add(_l3849, _r3849); }); PVal _r3848 = pn_str(" = (_e && typeof _e === \"object\" && \"__panoVal\" in _e) ? _e.__panoVal : _e;\n"); pn_add(_l3848, _r3848); });
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l3852 = pv_j; PVal _r3852 = pn_len(pn_get(pv_s, pn_str("catch"))); pn_bool(pn_cmp(_l3852, _r3852) < 0); }))) {
      pv_out = ({ PVal _l3853 = pv_out; PVal _r3853 = pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("catch")), pv_j), ({ PVal _l3854 = pv_indent; PVal _r3854 = pn_str("  "); pn_add(_l3854, _r3854); }), pn_bool(0)); pn_add(_l3853, _r3853); });
      pv_j = ({ PVal _l3855 = pv_j; PVal _r3855 = pn_int(1LL); pn_add(_l3855, _r3855); });
    }
    { PVal _rv = ({ PVal _l3856 = ({ PVal _l3857 = pv_out; PVal _r3857 = pv_indent; pn_add(_l3857, _r3857); }); PVal _r3856 = pn_str("}\n"); pn_add(_l3856, _r3856); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3858 = pv_k; PVal _r3858 = pn_str("Assert"); pn_bool(pn_eq(_l3858, _r3858)); }))) {
    { PVal _rv = ({ PVal _l3859 = ({ PVal _l3860 = ({ PVal _l3861 = pv_indent; PVal _r3861 = pn_str("if (!__pano.truthy("); pn_add(_l3861, _r3861); }); PVal _r3860 = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l3860, _r3860); }); PVal _r3859 = pn_str(")) throw new Error(\"assertion failed\");\n"); pn_add(_l3859, _r3859); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3862 = pv_k; PVal _r3862 = pn_str("If"); pn_bool(pn_eq(_l3862, _r3862)); }))) {
    PVal pv_out = ({ PVal _l3863 = ({ PVal _l3864 = ({ PVal _l3865 = pv_indent; PVal _r3865 = pn_str("if (__pano.truthy("); pn_add(_l3865, _r3865); }); PVal _r3864 = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l3864, _r3864); }); PVal _r3863 = pn_str(")) {\n"); pn_add(_l3863, _r3863); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3866 = pv_i; PVal _r3866 = pn_len(pn_get(pv_s, pn_str("then"))); pn_bool(pn_cmp(_l3866, _r3866) < 0); }))) {
      pv_out = ({ PVal _l3867 = pv_out; PVal _r3867 = pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("then")), pv_i), ({ PVal _l3868 = pv_indent; PVal _r3868 = pn_str("  "); pn_add(_l3868, _r3868); }), pn_bool(0)); pn_add(_l3867, _r3867); });
      pv_i = ({ PVal _l3869 = pv_i; PVal _r3869 = pn_int(1LL); pn_add(_l3869, _r3869); });
    }
    pv_out = ({ PVal _l3870 = ({ PVal _l3871 = pv_out; PVal _r3871 = pv_indent; pn_add(_l3871, _r3871); }); PVal _r3870 = pn_str("}"); pn_add(_l3870, _r3870); });
    if (pn_truthy(({ PVal _l3872 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r3872 = pn_int(0LL); pn_bool(pn_cmp(_l3872, _r3872) > 0); }))) {
      pv_out = ({ PVal _l3873 = pv_out; PVal _r3873 = pn_str(" else {\n"); pn_add(_l3873, _r3873); });
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l3874 = pv_j; PVal _r3874 = pn_len(pn_get(pv_s, pn_str("else"))); pn_bool(pn_cmp(_l3874, _r3874) < 0); }))) {
        pv_out = ({ PVal _l3875 = pv_out; PVal _r3875 = pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("else")), pv_j), ({ PVal _l3876 = pv_indent; PVal _r3876 = pn_str("  "); pn_add(_l3876, _r3876); }), pn_bool(0)); pn_add(_l3875, _r3875); });
        pv_j = ({ PVal _l3877 = pv_j; PVal _r3877 = pn_int(1LL); pn_add(_l3877, _r3877); });
      }
      pv_out = ({ PVal _l3878 = ({ PVal _l3879 = pv_out; PVal _r3879 = pv_indent; pn_add(_l3879, _r3879); }); PVal _r3878 = pn_str("}"); pn_add(_l3878, _r3878); });
    }
    { PVal _rv = ({ PVal _l3880 = pv_out; PVal _r3880 = pn_str("\n"); pn_add(_l3880, _r3880); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3881 = pv_k; PVal _r3881 = pn_str("While"); pn_bool(pn_eq(_l3881, _r3881)); }))) {
    PVal pv_out = ({ PVal _l3882 = ({ PVal _l3883 = ({ PVal _l3884 = pv_indent; PVal _r3884 = pn_str("while (__pano.truthy("); pn_add(_l3884, _r3884); }); PVal _r3883 = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l3883, _r3883); }); PVal _r3882 = pn_str(")) {\n"); pn_add(_l3882, _r3882); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3885 = pv_i; PVal _r3885 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l3885, _r3885) < 0); }))) {
      pv_out = ({ PVal _l3886 = pv_out; PVal _r3886 = pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l3887 = pv_indent; PVal _r3887 = pn_str("  "); pn_add(_l3887, _r3887); }), pn_bool(0)); pn_add(_l3886, _r3886); });
      pv_i = ({ PVal _l3888 = pv_i; PVal _r3888 = pn_int(1LL); pn_add(_l3888, _r3888); });
    }
    { PVal _rv = ({ PVal _l3889 = ({ PVal _l3890 = pv_out; PVal _r3890 = pv_indent; pn_add(_l3890, _r3890); }); PVal _r3889 = pn_str("}\n"); pn_add(_l3889, _r3889); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3891 = pv_k; PVal _r3891 = pn_str("For"); pn_bool(pn_eq(_l3891, _r3891)); }))) {
    PVal pv_it_expr = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("iter")));
    PVal pv_out = ({ PVal _l3892 = ({ PVal _l3893 = ({ PVal _l3894 = ({ PVal _l3895 = ({ PVal _l3896 = pv_indent; PVal _r3896 = pn_str("for (let "); pn_add(_l3896, _r3896); }); PVal _r3895 = pf_m11_js_var(pn_get(pv_s, pn_str("var"))); pn_add(_l3895, _r3895); }); PVal _r3894 = pn_str(" of __pano.iterable("); pn_add(_l3894, _r3894); }); PVal _r3893 = pv_it_expr; pn_add(_l3893, _r3893); }); PVal _r3892 = pn_str(")) {\n"); pn_add(_l3892, _r3892); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l3897 = pv_i; PVal _r3897 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l3897, _r3897) < 0); }))) {
      pv_out = ({ PVal _l3898 = pv_out; PVal _r3898 = pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l3899 = pv_indent; PVal _r3899 = pn_str("  "); pn_add(_l3899, _r3899); }), pn_bool(0)); pn_add(_l3898, _r3898); });
      pv_i = ({ PVal _l3900 = pv_i; PVal _r3900 = pn_int(1LL); pn_add(_l3900, _r3900); });
    }
    { PVal _rv = ({ PVal _l3901 = ({ PVal _l3902 = pv_out; PVal _r3902 = pv_indent; pn_add(_l3902, _r3902); }); PVal _r3901 = pn_str("}\n"); pn_add(_l3901, _r3901); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l3903 = pv_k; PVal _r3903 = pn_str("ExprStmt"); pn_bool(pn_eq(_l3903, _r3903)); }))) {
    { PVal _rv = ({ PVal _l3904 = ({ PVal _l3905 = pv_indent; PVal _r3905 = pf_m11_js_emit_expr(pv_state, pn_get(pv_s, pn_str("expr"))); pn_add(_l3905, _r3905); }); PVal _r3904 = pn_str(";\n"); pn_add(_l3904, _r3904); }); return _rv; }
  }
  { PVal _rv = pn_str(""); return _rv; }
  return pn_null();
}

static PVal pf_m11_emit_js_program(PVal pv_entry_path) {
  PVal pv_visited = pn_dict_new();
  PVal pv_mod_exports = pn_dict_new();
  PVal pv_mod_counter = ({ PVal _d3906 = pn_dict_new(); pn_dict_set(_d3906, pn_str("n"), pn_int(1LL)); _d3906; });
  PVal pv_fn_nodes = pn_list_new();
  PVal pv_main_stmts = pn_list_new();
  (void)(pf_m11_js_collect(pv_entry_path, pv_visited, pv_mod_exports, pv_mod_counter, pv_fn_nodes, pv_main_stmts, pn_bool(1)));
  PVal pv_fn_names = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3907 = pv_i; PVal _r3907 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l3907, _r3907) < 0); }))) {
    pn_set(pv_fn_names, pn_get(pn_get(pv_fn_nodes, pv_i), pn_str("name")), pn_bool(1));
    pv_i = ({ PVal _l3908 = pv_i; PVal _r3908 = pn_int(1LL); pn_add(_l3908, _r3908); });
  }
  PVal pv_state = ({ PVal _d3909 = pn_dict_new(); pn_dict_set(_d3909, pn_str("fn_names"), pv_fn_names); pn_dict_set(_d3909, pn_str("fn_map"), pn_dict_new()); pn_dict_set(_d3909, pn_str("aliases"), pn_dict_new()); _d3909; });
  PVal pv_parts = pn_list_new();
  (void)(pn_list_push(pv_parts, pn_str("// Generated by Pano JS backend (pano emit-js / pano web)\n")));
  (void)(pn_list_push(pv_parts, pn_str("\"use strict\";\n")));
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3910 = pv_i; PVal _r3910 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l3910, _r3910) < 0); }))) {
    PVal pv_f = pn_get(pv_fn_nodes, pv_i);
    PVal pv_ps = pn_list_new();
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l3911 = pv_j; PVal _r3911 = pn_len(pn_get(pv_f, pn_str("params"))); pn_bool(pn_cmp(_l3911, _r3911) < 0); }))) {
      (void)(pn_list_push(pv_ps, pf_m11_js_var(pn_get(pn_get(pn_get(pv_f, pn_str("params")), pv_j), pn_str("name")))));
      pv_j = ({ PVal _l3912 = pv_j; PVal _r3912 = pn_int(1LL); pn_add(_l3912, _r3912); });
    }
    PVal pv_fn_sym = pn_get(pv_f, pn_str("name"));
    if (pn_truthy(pn_dict_has(pv_f, pn_str("_mangled")))) {
      pv_fn_sym = pn_get(pv_f, pn_str("_mangled"));
    }
    (void)(pn_list_push(pv_parts, ({ PVal _l3913 = ({ PVal _l3914 = ({ PVal _l3915 = ({ PVal _l3916 = pn_str("function "); PVal _r3916 = pf_m11_js_fn(pv_fn_sym); pn_add(_l3916, _r3916); }); PVal _r3915 = pn_str("("); pn_add(_l3915, _r3915); }); PVal _r3914 = pn_join(pv_ps, pn_str(", ")); pn_add(_l3914, _r3914); }); PVal _r3913 = pn_str(") {\n"); pn_add(_l3913, _r3913); })));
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
    while (pn_truthy(({ PVal _l3917 = pv_b; PVal _r3917 = pn_len(pn_get(pv_f, pn_str("body"))); pn_bool(pn_cmp(_l3917, _r3917) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_m11_js_emit_stmt(pv_state, pn_get(pn_get(pv_f, pn_str("body")), pv_b), pn_str("  "), pn_bool(0))));
      pv_b = ({ PVal _l3918 = pv_b; PVal _r3918 = pn_int(1LL); pn_add(_l3918, _r3918); });
    }
    (void)(pn_list_push(pv_parts, pn_str("}\n")));
    pv_i = ({ PVal _l3919 = pv_i; PVal _r3919 = pn_int(1LL); pn_add(_l3919, _r3919); });
  }
  (void)(pn_list_push(pv_parts, pn_str("\n// --- entry program ---\n")));
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3920 = pv_i; PVal _r3920 = pn_len(pv_main_stmts); pn_bool(pn_cmp(_l3920, _r3920) < 0); }))) {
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
    pv_i = ({ PVal _l3921 = pv_i; PVal _r3921 = pn_int(1LL); pn_add(_l3921, _r3921); });
  }
  { PVal _rv = pn_join(pv_parts, pn_str("")); return _rv; }
  return pn_null();
}

static PVal pf_m11_emit_js_bundle(PVal pv_entry_path) {
  { PVal _rv = ({ PVal _l3922 = ({ PVal _l3923 = pf_m12_web_runtime_js(); PVal _r3923 = pn_str("\n"); pn_add(_l3923, _r3923); }); PVal _r3922 = pf_m11_emit_js_program(pv_entry_path); pn_add(_l3922, _r3922); }); return _rv; }
  return pn_null();
}

static PVal pf_m11_js_html_escape(PVal pv_text) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3924 = pv_i; PVal _r3924 = pn_len(pv_text); pn_bool(pn_cmp(_l3924, _r3924) < 0); }))) {
    PVal pv_c = pn_substring(pv_text, pv_i, ({ PVal _l3925 = pv_i; PVal _r3925 = pn_int(1LL); pn_add(_l3925, _r3925); }));
    if (pn_truthy(({ PVal _l3926 = pv_c; PVal _r3926 = pn_str("&"); pn_bool(pn_eq(_l3926, _r3926)); }))) {
      pv_out = ({ PVal _l3927 = pv_out; PVal _r3927 = pn_str("&amp;"); pn_add(_l3927, _r3927); });
    } else {
      if (pn_truthy(({ PVal _l3928 = pv_c; PVal _r3928 = pn_str("<"); pn_bool(pn_eq(_l3928, _r3928)); }))) {
        pv_out = ({ PVal _l3929 = pv_out; PVal _r3929 = pn_str("&lt;"); pn_add(_l3929, _r3929); });
      } else {
        if (pn_truthy(({ PVal _l3930 = pv_c; PVal _r3930 = pn_str(">"); pn_bool(pn_eq(_l3930, _r3930)); }))) {
          pv_out = ({ PVal _l3931 = pv_out; PVal _r3931 = pn_str("&gt;"); pn_add(_l3931, _r3931); });
        } else {
          if (pn_truthy(({ PVal _l3932 = pv_c; PVal _r3932 = pn_str("\""); pn_bool(pn_eq(_l3932, _r3932)); }))) {
            pv_out = ({ PVal _l3933 = pv_out; PVal _r3933 = pn_str("&quot;"); pn_add(_l3933, _r3933); });
          } else {
            pv_out = ({ PVal _l3934 = pv_out; PVal _r3934 = pv_c; pn_add(_l3934, _r3934); });
          }
        }
      }
    }
    pv_i = ({ PVal _l3935 = pv_i; PVal _r3935 = pn_int(1LL); pn_add(_l3935, _r3935); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_m11_emit_web_bundle(PVal pv_entry_path, PVal pv_title, PVal pv_width, PVal pv_height) {
  PVal pv_program = pf_m11_emit_js_program(pv_entry_path);
  PVal pv_out = pn_str("<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n");
  pv_out = ({ PVal _l3936 = pv_out; PVal _r3936 = pn_str("<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n"); pn_add(_l3936, _r3936); });
  pv_out = ({ PVal _l3937 = ({ PVal _l3938 = ({ PVal _l3939 = pv_out; PVal _r3939 = pn_str("<title>"); pn_add(_l3939, _r3939); }); PVal _r3938 = pf_m11_js_html_escape(pv_title); pn_add(_l3938, _r3938); }); PVal _r3937 = pn_str("</title>\n"); pn_add(_l3937, _r3937); });
  pv_out = ({ PVal _l3940 = pv_out; PVal _r3940 = pn_str("<style>html,body{margin:0;height:100%;background:#0b0e14;overflow:hidden}#pano-error{font-family:ui-monospace,Menlo,Consolas,monospace}</style>\n"); pn_add(_l3940, _r3940); });
  pv_out = ({ PVal _l3941 = ({ PVal _l3942 = ({ PVal _l3943 = ({ PVal _l3944 = ({ PVal _l3945 = pv_out; PVal _r3945 = pn_str("</head>\n<body data-pano-width=\""); pn_add(_l3945, _r3945); }); PVal _r3944 = pn_to_str(pv_width); pn_add(_l3944, _r3944); }); PVal _r3943 = pn_str("\" data-pano-height=\""); pn_add(_l3943, _r3943); }); PVal _r3942 = pn_to_str(pv_height); pn_add(_l3942, _r3942); }); PVal _r3941 = pn_str("\">\n"); pn_add(_l3941, _r3941); });
  pv_out = ({ PVal _l3946 = ({ PVal _l3947 = ({ PVal _l3948 = ({ PVal _l3949 = ({ PVal _l3950 = pv_out; PVal _r3950 = pn_str("<script>\n"); pn_add(_l3950, _r3950); }); PVal _r3949 = pf_m12_web_runtime_js(); pn_add(_l3949, _r3949); }); PVal _r3948 = pn_str("\n"); pn_add(_l3948, _r3948); }); PVal _r3947 = pv_program; pn_add(_l3947, _r3947); }); PVal _r3946 = pn_str("\n</script>\n</body>\n</html>\n"); pn_add(_l3946, _r3946); });
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_m13_fmt_repeat_spaces(PVal pv_count) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l3951 = pv_i; PVal _r3951 = pv_count; pn_bool(pn_cmp(_l3951, _r3951) < 0); }))) {
    pv_out = ({ PVal _l3952 = pv_out; PVal _r3952 = pn_str(" "); pn_add(_l3952, _r3952); });
    pv_i = ({ PVal _l3953 = pv_i; PVal _r3953 = pn_int(1LL); pn_add(_l3953, _r3953); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_m13_fmt_rtrim(PVal pv_line) {
  PVal pv_end = pn_len(pv_line);
  while (pn_truthy(({ PVal _l3954 = pv_end; PVal _r3954 = pn_int(0LL); pn_bool(pn_cmp(_l3954, _r3954) > 0); }))) {
    PVal pv_ch = pn_get(pv_line, ({ PVal _l3955 = pv_end; PVal _r3955 = pn_int(1LL); pn_sub(_l3955, _r3955); }));
    if (pn_truthy(({ PVal _o3956 = ({ PVal _o3957 = ({ PVal _l3958 = pv_ch; PVal _r3958 = pn_str(" "); pn_bool(pn_eq(_l3958, _r3958)); }); pn_truthy(_o3957) ? _o3957 : (({ PVal _l3959 = pv_ch; PVal _r3959 = pn_str("\t"); pn_bool(pn_eq(_l3959, _r3959)); })); }); pn_truthy(_o3956) ? _o3956 : (({ PVal _l3960 = pv_ch; PVal _r3960 = pn_str("\r"); pn_bool(pn_eq(_l3960, _r3960)); })); }))) {
      pv_end = ({ PVal _l3961 = pv_end; PVal _r3961 = pn_int(1LL); pn_sub(_l3961, _r3961); });
    } else {
      break;
    }
  }
  { PVal _rv = pn_substring(pv_line, pn_int(0LL), pv_end); return _rv; }
  return pn_null();
}

static PVal pf_m13_fmt_ltrim(PVal pv_line) {
  PVal pv_start = pn_int(0LL);
  PVal pv_n = pn_len(pv_line);
  while (pn_truthy(({ PVal _l3962 = pv_start; PVal _r3962 = pv_n; pn_bool(pn_cmp(_l3962, _r3962) < 0); }))) {
    PVal pv_ch = pn_get(pv_line, pv_start);
    if (pn_truthy(({ PVal _o3963 = ({ PVal _l3964 = pv_ch; PVal _r3964 = pn_str(" "); pn_bool(pn_eq(_l3964, _r3964)); }); pn_truthy(_o3963) ? _o3963 : (({ PVal _l3965 = pv_ch; PVal _r3965 = pn_str("\t"); pn_bool(pn_eq(_l3965, _r3965)); })); }))) {
      pv_start = ({ PVal _l3966 = pv_start; PVal _r3966 = pn_int(1LL); pn_add(_l3966, _r3966); });
    } else {
      break;
    }
  }
  { PVal _rv = pn_substring(pv_line, pv_start, pv_n); return _rv; }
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
  while (pn_truthy(({ PVal _l3967 = pv_i; PVal _r3967 = pv_n; pn_bool(pn_cmp(_l3967, _r3967) < 0); }))) {
    PVal pv_ch = pn_get(pv_line, pv_i);
    if (pn_truthy(pv_blk)) {
      if (pn_truthy(({ PVal _a3968 = ({ PVal _a3969 = ({ PVal _l3970 = pv_ch; PVal _r3970 = pn_str("*"); pn_bool(pn_eq(_l3970, _r3970)); }); pn_truthy(_a3969) ? (({ PVal _l3971 = ({ PVal _l3972 = pv_i; PVal _r3972 = pn_int(1LL); pn_add(_l3972, _r3972); }); PVal _r3971 = pv_n; pn_bool(pn_cmp(_l3971, _r3971) < 0); })) : _a3969; }); pn_truthy(_a3968) ? (({ PVal _l3973 = pn_get(pv_line, ({ PVal _l3974 = pv_i; PVal _r3974 = pn_int(1LL); pn_add(_l3974, _r3974); })); PVal _r3973 = pn_str("/"); pn_bool(pn_eq(_l3973, _r3973)); })) : _a3968; }))) {
        pv_blk = pn_bool(0);
        pv_i = ({ PVal _l3975 = pv_i; PVal _r3975 = pn_int(2LL); pn_add(_l3975, _r3975); });
        continue;
      }
      pv_i = ({ PVal _l3976 = pv_i; PVal _r3976 = pn_int(1LL); pn_add(_l3976, _r3976); });
      continue;
    }
    if (pn_truthy(pv_in_str)) {
      if (pn_truthy(({ PVal _a3977 = ({ PVal _l3978 = pv_ch; PVal _r3978 = pn_str("\\"); pn_bool(pn_eq(_l3978, _r3978)); }); pn_truthy(_a3977) ? (({ PVal _l3979 = ({ PVal _l3980 = pv_i; PVal _r3980 = pn_int(1LL); pn_add(_l3980, _r3980); }); PVal _r3979 = pv_n; pn_bool(pn_cmp(_l3979, _r3979) < 0); })) : _a3977; }))) {
        pv_i = ({ PVal _l3981 = pv_i; PVal _r3981 = pn_int(2LL); pn_add(_l3981, _r3981); });
        continue;
      }
      if (pn_truthy(({ PVal _l3982 = pv_ch; PVal _r3982 = pn_str("\""); pn_bool(pn_eq(_l3982, _r3982)); }))) {
        pv_in_str = pn_bool(0);
      }
      pv_i = ({ PVal _l3983 = pv_i; PVal _r3983 = pn_int(1LL); pn_add(_l3983, _r3983); });
      continue;
    }
    if (pn_truthy(({ PVal _a3984 = ({ PVal _a3985 = ({ PVal _l3986 = pv_ch; PVal _r3986 = pn_str("/"); pn_bool(pn_eq(_l3986, _r3986)); }); pn_truthy(_a3985) ? (({ PVal _l3987 = ({ PVal _l3988 = pv_i; PVal _r3988 = pn_int(1LL); pn_add(_l3988, _r3988); }); PVal _r3987 = pv_n; pn_bool(pn_cmp(_l3987, _r3987) < 0); })) : _a3985; }); pn_truthy(_a3984) ? (({ PVal _l3989 = pn_get(pv_line, ({ PVal _l3990 = pv_i; PVal _r3990 = pn_int(1LL); pn_add(_l3990, _r3990); })); PVal _r3989 = pn_str("/"); pn_bool(pn_eq(_l3989, _r3989)); })) : _a3984; }))) {
      break;
    }
    if (pn_truthy(({ PVal _a3991 = ({ PVal _a3992 = ({ PVal _l3993 = pv_ch; PVal _r3993 = pn_str("/"); pn_bool(pn_eq(_l3993, _r3993)); }); pn_truthy(_a3992) ? (({ PVal _l3994 = ({ PVal _l3995 = pv_i; PVal _r3995 = pn_int(1LL); pn_add(_l3995, _r3995); }); PVal _r3994 = pv_n; pn_bool(pn_cmp(_l3994, _r3994) < 0); })) : _a3992; }); pn_truthy(_a3991) ? (({ PVal _l3996 = pn_get(pv_line, ({ PVal _l3997 = pv_i; PVal _r3997 = pn_int(1LL); pn_add(_l3997, _r3997); })); PVal _r3996 = pn_str("*"); pn_bool(pn_eq(_l3996, _r3996)); })) : _a3991; }))) {
      pv_blk = pn_bool(1);
      pv_i = ({ PVal _l3998 = pv_i; PVal _r3998 = pn_int(2LL); pn_add(_l3998, _r3998); });
      continue;
    }
    if (pn_truthy(({ PVal _l3999 = pv_ch; PVal _r3999 = pn_str("#"); pn_bool(pn_eq(_l3999, _r3999)); }))) {
      break;
    }
    if (pn_truthy(({ PVal _l4000 = pv_ch; PVal _r4000 = pn_str("\""); pn_bool(pn_eq(_l4000, _r4000)); }))) {
      pv_in_str = pn_bool(1);
      pv_saw_other = pn_bool(1);
      pv_i = ({ PVal _l4001 = pv_i; PVal _r4001 = pn_int(1LL); pn_add(_l4001, _r4001); });
      continue;
    }
    if (pn_truthy(({ PVal _o4002 = ({ PVal _l4003 = pv_ch; PVal _r4003 = pn_str("{"); pn_bool(pn_eq(_l4003, _r4003)); }); pn_truthy(_o4002) ? _o4002 : (({ PVal _l4004 = pv_ch; PVal _r4004 = pn_str("["); pn_bool(pn_eq(_l4004, _r4004)); })); }))) {
      pv_saw_other = pn_bool(1);
      pv_opens = ({ PVal _l4005 = pv_opens; PVal _r4005 = pn_int(1LL); pn_add(_l4005, _r4005); });
    } else {
      if (pn_truthy(({ PVal _o4006 = ({ PVal _l4007 = pv_ch; PVal _r4007 = pn_str("}"); pn_bool(pn_eq(_l4007, _r4007)); }); pn_truthy(_o4006) ? _o4006 : (({ PVal _l4008 = pv_ch; PVal _r4008 = pn_str("]"); pn_bool(pn_eq(_l4008, _r4008)); })); }))) {
        if (pn_truthy(pn_bool(!pn_truthy(pv_saw_other)))) {
          pv_lead_closes = ({ PVal _l4009 = pv_lead_closes; PVal _r4009 = pn_int(1LL); pn_add(_l4009, _r4009); });
        } else {
          if (pn_truthy(({ PVal _l4010 = pv_opens; PVal _r4010 = pn_int(0LL); pn_bool(pn_cmp(_l4010, _r4010) > 0); }))) {
            pv_opens = ({ PVal _l4011 = pv_opens; PVal _r4011 = pn_int(1LL); pn_sub(_l4011, _r4011); });
          } else {
            pv_closes = ({ PVal _l4012 = pv_closes; PVal _r4012 = pn_int(1LL); pn_add(_l4012, _r4012); });
          }
        }
      } else {
        if (pn_truthy(({ PVal _a4013 = ({ PVal _l4014 = pv_ch; PVal _r4014 = pn_str(" "); pn_bool(!pn_eq(_l4014, _r4014)); }); pn_truthy(_a4013) ? (({ PVal _l4015 = pv_ch; PVal _r4015 = pn_str("\t"); pn_bool(!pn_eq(_l4015, _r4015)); })) : _a4013; }))) {
          pv_saw_other = pn_bool(1);
        }
      }
    }
    pv_i = ({ PVal _l4016 = pv_i; PVal _r4016 = pn_int(1LL); pn_add(_l4016, _r4016); });
  }
  { PVal _rv = ({ PVal _d4017 = pn_dict_new(); pn_dict_set(_d4017, pn_str("opens"), pv_opens); pn_dict_set(_d4017, pn_str("closes"), pv_closes); pn_dict_set(_d4017, pn_str("lead_closes"), pv_lead_closes); pn_dict_set(_d4017, pn_str("in_block"), pv_blk); _d4017; }); return _rv; }
  return pn_null();
}

static PVal pf_m13_format_source(PVal pv_source) {
  PVal pv_lines = pn_split(pv_source, pn_str("\n"));
  PVal pv_out = pn_list_new();
  PVal pv_blank_run = pn_int(0LL);
  PVal pv_depth = pn_int(0LL);
  PVal pv_in_block = pn_bool(0);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4018 = pv_i; PVal _r4018 = pn_len(pv_lines); pn_bool(pn_cmp(_l4018, _r4018) < 0); }))) {
    PVal pv_raw = pf_m13_fmt_rtrim(pn_get(pv_lines, pv_i));
    PVal pv_trimmed = pf_m13_fmt_ltrim(pv_raw);
    if (pn_truthy(({ PVal _l4019 = pn_len(pv_trimmed); PVal _r4019 = pn_int(0LL); pn_bool(pn_eq(_l4019, _r4019)); }))) {
      pv_blank_run = ({ PVal _l4020 = pv_blank_run; PVal _r4020 = pn_int(1LL); pn_add(_l4020, _r4020); });
      if (pn_truthy(({ PVal _a4021 = ({ PVal _l4022 = pv_blank_run; PVal _r4022 = pn_int(1LL); pn_bool(pn_cmp(_l4022, _r4022) <= 0); }); pn_truthy(_a4021) ? (({ PVal _l4023 = pn_len(pv_out); PVal _r4023 = pn_int(0LL); pn_bool(pn_cmp(_l4023, _r4023) > 0); })) : _a4021; }))) {
        (void)(pn_list_push(pv_out, pn_str("")));
      }
      pv_i = ({ PVal _l4024 = pv_i; PVal _r4024 = pn_int(1LL); pn_add(_l4024, _r4024); });
      continue;
    }
    pv_blank_run = pn_int(0LL);
    if (pn_truthy(pv_in_block)) {
      PVal pv_st = pf_m13_fmt_scan_line(pv_raw, pn_bool(1));
      pv_in_block = pn_get(pv_st, pn_str("in_block"));
      (void)(pn_list_push(pv_out, pv_raw));
      pv_i = ({ PVal _l4025 = pv_i; PVal _r4025 = pn_int(1LL); pn_add(_l4025, _r4025); });
      continue;
    }
    PVal pv_st = pf_m13_fmt_scan_line(pv_trimmed, pn_bool(0));
    PVal pv_line_depth = ({ PVal _l4026 = pv_depth; PVal _r4026 = pn_get(pv_st, pn_str("lead_closes")); pn_sub(_l4026, _r4026); });
    if (pn_truthy(({ PVal _l4027 = pv_line_depth; PVal _r4027 = pn_int(0LL); pn_bool(pn_cmp(_l4027, _r4027) < 0); }))) {
      pv_line_depth = pn_int(0LL);
    }
    (void)(pn_list_push(pv_out, ({ PVal _l4028 = pf_m13_fmt_repeat_spaces(({ PVal _l4029 = pv_line_depth; PVal _r4029 = pn_int(4LL); pn_mul(_l4029, _r4029); })); PVal _r4028 = pv_trimmed; pn_add(_l4028, _r4028); })));
    pv_depth = ({ PVal _l4030 = ({ PVal _l4031 = pv_line_depth; PVal _r4031 = pn_get(pv_st, pn_str("opens")); pn_add(_l4031, _r4031); }); PVal _r4030 = pn_get(pv_st, pn_str("closes")); pn_sub(_l4030, _r4030); });
    if (pn_truthy(({ PVal _l4032 = pv_depth; PVal _r4032 = pn_int(0LL); pn_bool(pn_cmp(_l4032, _r4032) < 0); }))) {
      pv_depth = pn_int(0LL);
    }
    pv_in_block = pn_get(pv_st, pn_str("in_block"));
    pv_i = ({ PVal _l4033 = pv_i; PVal _r4033 = pn_int(1LL); pn_add(_l4033, _r4033); });
  }
  while (pn_truthy(({ PVal _a4034 = ({ PVal _l4035 = pn_len(pv_out); PVal _r4035 = pn_int(0LL); pn_bool(pn_cmp(_l4035, _r4035) > 0); }); pn_truthy(_a4034) ? (({ PVal _l4036 = pn_get(pv_out, ({ PVal _l4037 = pn_len(pv_out); PVal _r4037 = pn_int(1LL); pn_sub(_l4037, _r4037); })); PVal _r4036 = pn_str(""); pn_bool(pn_eq(_l4036, _r4036)); })) : _a4034; }))) {
    (void)(pn_list_pop(pv_out));
  }
  { PVal _rv = ({ PVal _l4038 = pn_join(pv_out, pn_str("\n")); PVal _r4038 = pn_str("\n"); pn_add(_l4038, _r4038); }); return _rv; }
  return pn_null();
}

static PVal pf_m14_mj_hex_val(PVal pv_ch) {
  PVal pv_c = pn_ord(pv_ch);
  if (pn_truthy(({ PVal _a4039 = ({ PVal _l4040 = pv_c; PVal _r4040 = pn_int(48LL); pn_bool(pn_cmp(_l4040, _r4040) >= 0); }); pn_truthy(_a4039) ? (({ PVal _l4041 = pv_c; PVal _r4041 = pn_int(57LL); pn_bool(pn_cmp(_l4041, _r4041) <= 0); })) : _a4039; }))) {
    { PVal _rv = ({ PVal _l4042 = pv_c; PVal _r4042 = pn_int(48LL); pn_sub(_l4042, _r4042); }); return _rv; }
  }
  if (pn_truthy(({ PVal _a4043 = ({ PVal _l4044 = pv_c; PVal _r4044 = pn_int(65LL); pn_bool(pn_cmp(_l4044, _r4044) >= 0); }); pn_truthy(_a4043) ? (({ PVal _l4045 = pv_c; PVal _r4045 = pn_int(70LL); pn_bool(pn_cmp(_l4045, _r4045) <= 0); })) : _a4043; }))) {
    { PVal _rv = ({ PVal _l4046 = pv_c; PVal _r4046 = pn_int(55LL); pn_sub(_l4046, _r4046); }); return _rv; }
  }
  if (pn_truthy(({ PVal _a4047 = ({ PVal _l4048 = pv_c; PVal _r4048 = pn_int(97LL); pn_bool(pn_cmp(_l4048, _r4048) >= 0); }); pn_truthy(_a4047) ? (({ PVal _l4049 = pv_c; PVal _r4049 = pn_int(102LL); pn_bool(pn_cmp(_l4049, _r4049) <= 0); })) : _a4047; }))) {
    { PVal _rv = ({ PVal _l4050 = pv_c; PVal _r4050 = pn_int(87LL); pn_sub(_l4050, _r4050); }); return _rv; }
  }
  { PVal _rv = pn_neg(pn_int(1LL)); return _rv; }
  return pn_null();
}

static PVal pf_m14_mj_hex2(PVal pv_n) {
  PVal pv_h = pn_str("0123456789abcdef");
  { PVal _rv = ({ PVal _l4051 = pn_get(pv_h, ({ PVal _l4052 = ({ PVal _l4053 = pv_n; PVal _r4053 = pn_int(16LL); pn_fdiv(_l4053, _r4053); }); PVal _r4052 = pn_int(16LL); pn_mod(_l4052, _r4052); })); PVal _r4051 = pn_get(pv_h, ({ PVal _l4054 = pv_n; PVal _r4054 = pn_int(16LL); pn_mod(_l4054, _r4054); })); pn_add(_l4051, _r4051); }); return _rv; }
  return pn_null();
}

static PVal pf_m14_mj_esc(PVal pv_text) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4055 = pv_i; PVal _r4055 = pn_len(pv_text); pn_bool(pn_cmp(_l4055, _r4055) < 0); }))) {
    PVal pv_ch = pn_get(pv_text, pv_i);
    PVal pv_code = pn_ord(pv_ch);
    if (pn_truthy(({ PVal _l4056 = pv_ch; PVal _r4056 = pn_str("\\"); pn_bool(pn_eq(_l4056, _r4056)); }))) {
      pv_out = ({ PVal _l4057 = pv_out; PVal _r4057 = pn_str("\\\\"); pn_add(_l4057, _r4057); });
    } else {
      if (pn_truthy(({ PVal _l4058 = pv_ch; PVal _r4058 = pn_str("\""); pn_bool(pn_eq(_l4058, _r4058)); }))) {
        pv_out = ({ PVal _l4059 = pv_out; PVal _r4059 = pn_str("\\\""); pn_add(_l4059, _r4059); });
      } else {
        if (pn_truthy(({ PVal _l4060 = pv_ch; PVal _r4060 = pn_str("\n"); pn_bool(pn_eq(_l4060, _r4060)); }))) {
          pv_out = ({ PVal _l4061 = pv_out; PVal _r4061 = pn_str("\\n"); pn_add(_l4061, _r4061); });
        } else {
          if (pn_truthy(({ PVal _l4062 = pv_ch; PVal _r4062 = pn_str("\r"); pn_bool(pn_eq(_l4062, _r4062)); }))) {
            pv_out = ({ PVal _l4063 = pv_out; PVal _r4063 = pn_str("\\r"); pn_add(_l4063, _r4063); });
          } else {
            if (pn_truthy(({ PVal _l4064 = pv_ch; PVal _r4064 = pn_str("\t"); pn_bool(pn_eq(_l4064, _r4064)); }))) {
              pv_out = ({ PVal _l4065 = pv_out; PVal _r4065 = pn_str("\\t"); pn_add(_l4065, _r4065); });
            } else {
              if (pn_truthy(({ PVal _l4066 = pv_code; PVal _r4066 = pn_int(8LL); pn_bool(pn_eq(_l4066, _r4066)); }))) {
                pv_out = ({ PVal _l4067 = pv_out; PVal _r4067 = pn_str("\\b"); pn_add(_l4067, _r4067); });
              } else {
                if (pn_truthy(({ PVal _l4068 = pv_code; PVal _r4068 = pn_int(12LL); pn_bool(pn_eq(_l4068, _r4068)); }))) {
                  pv_out = ({ PVal _l4069 = pv_out; PVal _r4069 = pn_str("\\f"); pn_add(_l4069, _r4069); });
                } else {
                  if (pn_truthy(({ PVal _a4070 = ({ PVal _l4071 = pv_code; PVal _r4071 = pn_int(0LL); pn_bool(pn_cmp(_l4071, _r4071) >= 0); }); pn_truthy(_a4070) ? (({ PVal _l4072 = pv_code; PVal _r4072 = pn_int(32LL); pn_bool(pn_cmp(_l4072, _r4072) < 0); })) : _a4070; }))) {
                    pv_out = ({ PVal _l4073 = ({ PVal _l4074 = pv_out; PVal _r4074 = pn_str("\\u00"); pn_add(_l4074, _r4074); }); PVal _r4073 = pf_m14_mj_hex2(pv_code); pn_add(_l4073, _r4073); });
                  } else {
                    pv_out = ({ PVal _l4075 = pv_out; PVal _r4075 = pv_ch; pn_add(_l4075, _r4075); });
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

static PVal pf_m14_mj_dump(PVal pv_v) {
  PVal pv_t = pn_type_of(pv_v);
  if (pn_truthy(({ PVal _l4076 = pv_t; PVal _r4076 = pn_str("null"); pn_bool(pn_eq(_l4076, _r4076)); }))) {
    { PVal _rv = pn_str("null"); return _rv; }
  }
  if (pn_truthy(({ PVal _l4077 = pv_t; PVal _r4077 = pn_str("bool"); pn_bool(pn_eq(_l4077, _r4077)); }))) {
    if (pn_truthy(pv_v)) {
      { PVal _rv = pn_str("true"); return _rv; }
    }
    { PVal _rv = pn_str("false"); return _rv; }
  }
  if (pn_truthy(({ PVal _o4078 = ({ PVal _l4079 = pv_t; PVal _r4079 = pn_str("int"); pn_bool(pn_eq(_l4079, _r4079)); }); pn_truthy(_o4078) ? _o4078 : (({ PVal _l4080 = pv_t; PVal _r4080 = pn_str("float"); pn_bool(pn_eq(_l4080, _r4080)); })); }))) {
    { PVal _rv = pn_to_str(pv_v); return _rv; }
  }
  if (pn_truthy(({ PVal _l4081 = pv_t; PVal _r4081 = pn_str("string"); pn_bool(pn_eq(_l4081, _r4081)); }))) {
    { PVal _rv = ({ PVal _l4082 = ({ PVal _l4083 = pn_str("\""); PVal _r4083 = pf_m14_mj_esc(pv_v); pn_add(_l4083, _r4083); }); PVal _r4082 = pn_str("\""); pn_add(_l4082, _r4082); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l4084 = pv_t; PVal _r4084 = pn_str("array"); pn_bool(pn_eq(_l4084, _r4084)); }))) {
    PVal pv_ps = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l4085 = pv_i; PVal _r4085 = pn_len(pv_v); pn_bool(pn_cmp(_l4085, _r4085) < 0); }))) {
      (void)(pn_list_push(pv_ps, pf_m14_mj_dump(pn_get(pv_v, pv_i))));
      pv_i = pn_add(pv_i, pn_int(1LL));
    }
    { PVal _rv = ({ PVal _l4086 = ({ PVal _l4087 = pn_str("["); PVal _r4087 = pn_join(pv_ps, pn_str(",")); pn_add(_l4087, _r4087); }); PVal _r4086 = pn_str("]"); pn_add(_l4086, _r4086); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l4088 = pv_t; PVal _r4088 = pn_str("dict"); pn_bool(pn_eq(_l4088, _r4088)); }))) {
    PVal pv_ps = pn_list_new();
    { PVal _it4089 = pn_iter_keys(pv_v); for (int64_t _i4089 = 0; _i4089 < _it4089.u.l->len; _i4089++) { PVal pv_k = _it4089.u.l->items[_i4089];
      (void)(pn_list_push(pv_ps, ({ PVal _l4090 = ({ PVal _l4091 = ({ PVal _l4092 = pn_str("\""); PVal _r4092 = pf_m14_mj_esc(pn_to_str(pv_k)); pn_add(_l4092, _r4092); }); PVal _r4091 = pn_str("\":"); pn_add(_l4091, _r4091); }); PVal _r4090 = pf_m14_mj_dump(pn_get(pv_v, pv_k)); pn_add(_l4090, _r4090); })));
    } }
    { PVal _rv = ({ PVal _l4093 = ({ PVal _l4094 = pn_str("{"); PVal _r4094 = pn_join(pv_ps, pn_str(",")); pn_add(_l4094, _r4094); }); PVal _r4093 = pn_str("}"); pn_add(_l4093, _r4093); }); return _rv; }
  }
  { PVal _rv = pn_str("null"); return _rv; }
  return pn_null();
}

static PVal pf_m14_mj_skip(PVal pv_p) {
  PVal pv_s = pn_get(pv_p, pn_str("s"));
  PVal pv_n = pn_get(pv_p, pn_str("n"));
  while (pn_truthy(({ PVal _l4095 = pn_get(pv_p, pn_str("i")); PVal _r4095 = pv_n; pn_bool(pn_cmp(_l4095, _r4095) < 0); }))) {
    PVal pv_ch = pn_get(pv_s, pn_get(pv_p, pn_str("i")));
    if (pn_truthy(({ PVal _o4096 = ({ PVal _o4097 = ({ PVal _o4098 = ({ PVal _l4099 = pv_ch; PVal _r4099 = pn_str(" "); pn_bool(pn_eq(_l4099, _r4099)); }); pn_truthy(_o4098) ? _o4098 : (({ PVal _l4100 = pv_ch; PVal _r4100 = pn_str("\t"); pn_bool(pn_eq(_l4100, _r4100)); })); }); pn_truthy(_o4097) ? _o4097 : (({ PVal _l4101 = pv_ch; PVal _r4101 = pn_str("\r"); pn_bool(pn_eq(_l4101, _r4101)); })); }); pn_truthy(_o4096) ? _o4096 : (({ PVal _l4102 = pv_ch; PVal _r4102 = pn_str("\n"); pn_bool(pn_eq(_l4102, _r4102)); })); }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4103 = pn_get(pv_p, pn_str("i")); PVal _r4103 = pn_int(1LL); pn_add(_l4103, _r4103); }));
    } else {
      break;
    }
  }
  return pn_null();
}

static PVal pf_m14_mj_str(PVal pv_p) {
  PVal pv_s = pn_get(pv_p, pn_str("s"));
  PVal pv_n = pn_get(pv_p, pn_str("n"));
  pn_set(pv_p, pn_str("i"), ({ PVal _l4104 = pn_get(pv_p, pn_str("i")); PVal _r4104 = pn_int(1LL); pn_add(_l4104, _r4104); }));
  PVal pv_out = pn_str("");
  while (pn_truthy(({ PVal _l4105 = pn_get(pv_p, pn_str("i")); PVal _r4105 = pv_n; pn_bool(pn_cmp(_l4105, _r4105) < 0); }))) {
    PVal pv_ch = pn_get(pv_s, pn_get(pv_p, pn_str("i")));
    if (pn_truthy(({ PVal _a4106 = ({ PVal _l4107 = pv_ch; PVal _r4107 = pn_str("\\"); pn_bool(pn_eq(_l4107, _r4107)); }); pn_truthy(_a4106) ? (({ PVal _l4108 = ({ PVal _l4109 = pn_get(pv_p, pn_str("i")); PVal _r4109 = pn_int(1LL); pn_add(_l4109, _r4109); }); PVal _r4108 = pv_n; pn_bool(pn_cmp(_l4108, _r4108) < 0); })) : _a4106; }))) {
      PVal pv_nx = pn_get(pv_s, ({ PVal _l4110 = pn_get(pv_p, pn_str("i")); PVal _r4110 = pn_int(1LL); pn_add(_l4110, _r4110); }));
      if (pn_truthy(({ PVal _l4111 = pv_nx; PVal _r4111 = pn_str("n"); pn_bool(pn_eq(_l4111, _r4111)); }))) {
        pv_out = ({ PVal _l4112 = pv_out; PVal _r4112 = pn_str("\n"); pn_add(_l4112, _r4112); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4113 = pn_get(pv_p, pn_str("i")); PVal _r4113 = pn_int(2LL); pn_add(_l4113, _r4113); }));
        continue;
      }
      if (pn_truthy(({ PVal _l4114 = pv_nx; PVal _r4114 = pn_str("t"); pn_bool(pn_eq(_l4114, _r4114)); }))) {
        pv_out = ({ PVal _l4115 = pv_out; PVal _r4115 = pn_str("\t"); pn_add(_l4115, _r4115); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4116 = pn_get(pv_p, pn_str("i")); PVal _r4116 = pn_int(2LL); pn_add(_l4116, _r4116); }));
        continue;
      }
      if (pn_truthy(({ PVal _l4117 = pv_nx; PVal _r4117 = pn_str("r"); pn_bool(pn_eq(_l4117, _r4117)); }))) {
        pv_out = ({ PVal _l4118 = pv_out; PVal _r4118 = pn_str("\r"); pn_add(_l4118, _r4118); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4119 = pn_get(pv_p, pn_str("i")); PVal _r4119 = pn_int(2LL); pn_add(_l4119, _r4119); }));
        continue;
      }
      if (pn_truthy(({ PVal _l4120 = pv_nx; PVal _r4120 = pn_str("b"); pn_bool(pn_eq(_l4120, _r4120)); }))) {
        pv_out = ({ PVal _l4121 = pv_out; PVal _r4121 = pn_chr(pn_int(8LL)); pn_add(_l4121, _r4121); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4122 = pn_get(pv_p, pn_str("i")); PVal _r4122 = pn_int(2LL); pn_add(_l4122, _r4122); }));
        continue;
      }
      if (pn_truthy(({ PVal _l4123 = pv_nx; PVal _r4123 = pn_str("f"); pn_bool(pn_eq(_l4123, _r4123)); }))) {
        pv_out = ({ PVal _l4124 = pv_out; PVal _r4124 = pn_chr(pn_int(12LL)); pn_add(_l4124, _r4124); });
        pn_set(pv_p, pn_str("i"), ({ PVal _l4125 = pn_get(pv_p, pn_str("i")); PVal _r4125 = pn_int(2LL); pn_add(_l4125, _r4125); }));
        continue;
      }
      if (pn_truthy(({ PVal _a4126 = ({ PVal _l4127 = pv_nx; PVal _r4127 = pn_str("u"); pn_bool(pn_eq(_l4127, _r4127)); }); pn_truthy(_a4126) ? (({ PVal _l4128 = ({ PVal _l4129 = pn_get(pv_p, pn_str("i")); PVal _r4129 = pn_int(5LL); pn_add(_l4129, _r4129); }); PVal _r4128 = pv_n; pn_bool(pn_cmp(_l4128, _r4128) < 0); })) : _a4126; }))) {
        PVal pv_d0 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4130 = pn_get(pv_p, pn_str("i")); PVal _r4130 = pn_int(2LL); pn_add(_l4130, _r4130); })));
        PVal pv_d1 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4131 = pn_get(pv_p, pn_str("i")); PVal _r4131 = pn_int(3LL); pn_add(_l4131, _r4131); })));
        PVal pv_d2 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4132 = pn_get(pv_p, pn_str("i")); PVal _r4132 = pn_int(4LL); pn_add(_l4132, _r4132); })));
        PVal pv_d3 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4133 = pn_get(pv_p, pn_str("i")); PVal _r4133 = pn_int(5LL); pn_add(_l4133, _r4133); })));
        if (pn_truthy(({ PVal _a4134 = ({ PVal _a4135 = ({ PVal _a4136 = ({ PVal _l4137 = pv_d0; PVal _r4137 = pn_int(0LL); pn_bool(pn_cmp(_l4137, _r4137) >= 0); }); pn_truthy(_a4136) ? (({ PVal _l4138 = pv_d1; PVal _r4138 = pn_int(0LL); pn_bool(pn_cmp(_l4138, _r4138) >= 0); })) : _a4136; }); pn_truthy(_a4135) ? (({ PVal _l4139 = pv_d2; PVal _r4139 = pn_int(0LL); pn_bool(pn_cmp(_l4139, _r4139) >= 0); })) : _a4135; }); pn_truthy(_a4134) ? (({ PVal _l4140 = pv_d3; PVal _r4140 = pn_int(0LL); pn_bool(pn_cmp(_l4140, _r4140) >= 0); })) : _a4134; }))) {
          PVal pv_cp = ({ PVal _l4141 = ({ PVal _l4142 = ({ PVal _l4143 = ({ PVal _l4144 = pv_d0; PVal _r4144 = pn_int(4096LL); pn_mul(_l4144, _r4144); }); PVal _r4143 = ({ PVal _l4145 = pv_d1; PVal _r4145 = pn_int(256LL); pn_mul(_l4145, _r4145); }); pn_add(_l4143, _r4143); }); PVal _r4142 = ({ PVal _l4146 = pv_d2; PVal _r4146 = pn_int(16LL); pn_mul(_l4146, _r4146); }); pn_add(_l4142, _r4142); }); PVal _r4141 = pv_d3; pn_add(_l4141, _r4141); });
          pn_set(pv_p, pn_str("i"), ({ PVal _l4147 = pn_get(pv_p, pn_str("i")); PVal _r4147 = pn_int(6LL); pn_add(_l4147, _r4147); }));
          if (pn_truthy(({ PVal _a4148 = ({ PVal _a4149 = ({ PVal _a4150 = ({ PVal _a4151 = ({ PVal _l4152 = pv_cp; PVal _r4152 = pn_int(55296LL); pn_bool(pn_cmp(_l4152, _r4152) >= 0); }); pn_truthy(_a4151) ? (({ PVal _l4153 = pv_cp; PVal _r4153 = pn_int(56319LL); pn_bool(pn_cmp(_l4153, _r4153) <= 0); })) : _a4151; }); pn_truthy(_a4150) ? (({ PVal _l4154 = ({ PVal _l4155 = pn_get(pv_p, pn_str("i")); PVal _r4155 = pn_int(5LL); pn_add(_l4155, _r4155); }); PVal _r4154 = pv_n; pn_bool(pn_cmp(_l4154, _r4154) < 0); })) : _a4150; }); pn_truthy(_a4149) ? (({ PVal _l4156 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4156 = pn_str("\\"); pn_bool(pn_eq(_l4156, _r4156)); })) : _a4149; }); pn_truthy(_a4148) ? (({ PVal _l4157 = pn_get(pv_s, ({ PVal _l4158 = pn_get(pv_p, pn_str("i")); PVal _r4158 = pn_int(1LL); pn_add(_l4158, _r4158); })); PVal _r4157 = pn_str("u"); pn_bool(pn_eq(_l4157, _r4157)); })) : _a4148; }))) {
            PVal pv_e0 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4159 = pn_get(pv_p, pn_str("i")); PVal _r4159 = pn_int(2LL); pn_add(_l4159, _r4159); })));
            PVal pv_e1 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4160 = pn_get(pv_p, pn_str("i")); PVal _r4160 = pn_int(3LL); pn_add(_l4160, _r4160); })));
            PVal pv_e2 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4161 = pn_get(pv_p, pn_str("i")); PVal _r4161 = pn_int(4LL); pn_add(_l4161, _r4161); })));
            PVal pv_e3 = pf_m14_mj_hex_val(pn_get(pv_s, ({ PVal _l4162 = pn_get(pv_p, pn_str("i")); PVal _r4162 = pn_int(5LL); pn_add(_l4162, _r4162); })));
            if (pn_truthy(({ PVal _a4163 = ({ PVal _a4164 = ({ PVal _a4165 = ({ PVal _l4166 = pv_e0; PVal _r4166 = pn_int(0LL); pn_bool(pn_cmp(_l4166, _r4166) >= 0); }); pn_truthy(_a4165) ? (({ PVal _l4167 = pv_e1; PVal _r4167 = pn_int(0LL); pn_bool(pn_cmp(_l4167, _r4167) >= 0); })) : _a4165; }); pn_truthy(_a4164) ? (({ PVal _l4168 = pv_e2; PVal _r4168 = pn_int(0LL); pn_bool(pn_cmp(_l4168, _r4168) >= 0); })) : _a4164; }); pn_truthy(_a4163) ? (({ PVal _l4169 = pv_e3; PVal _r4169 = pn_int(0LL); pn_bool(pn_cmp(_l4169, _r4169) >= 0); })) : _a4163; }))) {
              PVal pv_low = ({ PVal _l4170 = ({ PVal _l4171 = ({ PVal _l4172 = ({ PVal _l4173 = pv_e0; PVal _r4173 = pn_int(4096LL); pn_mul(_l4173, _r4173); }); PVal _r4172 = ({ PVal _l4174 = pv_e1; PVal _r4174 = pn_int(256LL); pn_mul(_l4174, _r4174); }); pn_add(_l4172, _r4172); }); PVal _r4171 = ({ PVal _l4175 = pv_e2; PVal _r4175 = pn_int(16LL); pn_mul(_l4175, _r4175); }); pn_add(_l4171, _r4171); }); PVal _r4170 = pv_e3; pn_add(_l4170, _r4170); });
              if (pn_truthy(({ PVal _a4176 = ({ PVal _l4177 = pv_low; PVal _r4177 = pn_int(56320LL); pn_bool(pn_cmp(_l4177, _r4177) >= 0); }); pn_truthy(_a4176) ? (({ PVal _l4178 = pv_low; PVal _r4178 = pn_int(57343LL); pn_bool(pn_cmp(_l4178, _r4178) <= 0); })) : _a4176; }))) {
                pv_cp = ({ PVal _l4179 = ({ PVal _l4180 = pn_int(65536LL); PVal _r4180 = ({ PVal _l4181 = ({ PVal _l4182 = pv_cp; PVal _r4182 = pn_int(55296LL); pn_sub(_l4182, _r4182); }); PVal _r4181 = pn_int(1024LL); pn_mul(_l4181, _r4181); }); pn_add(_l4180, _r4180); }); PVal _r4179 = ({ PVal _l4183 = pv_low; PVal _r4183 = pn_int(56320LL); pn_sub(_l4183, _r4183); }); pn_add(_l4179, _r4179); });
                pn_set(pv_p, pn_str("i"), ({ PVal _l4184 = pn_get(pv_p, pn_str("i")); PVal _r4184 = pn_int(6LL); pn_add(_l4184, _r4184); }));
              }
            }
          }
          pv_out = ({ PVal _l4185 = pv_out; PVal _r4185 = pn_chr(pv_cp); pn_add(_l4185, _r4185); });
          continue;
        }
      }
      pv_out = ({ PVal _l4186 = pv_out; PVal _r4186 = pv_nx; pn_add(_l4186, _r4186); });
      pn_set(pv_p, pn_str("i"), ({ PVal _l4187 = pn_get(pv_p, pn_str("i")); PVal _r4187 = pn_int(2LL); pn_add(_l4187, _r4187); }));
      continue;
    }
    if (pn_truthy(({ PVal _l4188 = pv_ch; PVal _r4188 = pn_str("\""); pn_bool(pn_eq(_l4188, _r4188)); }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4189 = pn_get(pv_p, pn_str("i")); PVal _r4189 = pn_int(1LL); pn_add(_l4189, _r4189); }));
      { PVal _rv = pv_out; return _rv; }
    }
    pv_out = ({ PVal _l4190 = pv_out; PVal _r4190 = pv_ch; pn_add(_l4190, _r4190); });
    pn_set(pv_p, pn_str("i"), ({ PVal _l4191 = pn_get(pv_p, pn_str("i")); PVal _r4191 = pn_int(1LL); pn_add(_l4191, _r4191); }));
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_m14_mj_val(PVal pv_p) {
  (void)(pf_m14_mj_skip(pv_p));
  PVal pv_s = pn_get(pv_p, pn_str("s"));
  PVal pv_n = pn_get(pv_p, pn_str("n"));
  if (pn_truthy(({ PVal _l4192 = pn_get(pv_p, pn_str("i")); PVal _r4192 = pv_n; pn_bool(pn_cmp(_l4192, _r4192) >= 0); }))) {
    { PVal _rv = pn_null(); return _rv; }
  }
  PVal pv_ch = pn_get(pv_s, pn_get(pv_p, pn_str("i")));
  if (pn_truthy(({ PVal _l4193 = pv_ch; PVal _r4193 = pn_str("\""); pn_bool(pn_eq(_l4193, _r4193)); }))) {
    { PVal _rv = pf_m14_mj_str(pv_p); return _rv; }
  }
  if (pn_truthy(({ PVal _l4194 = pv_ch; PVal _r4194 = pn_str("["); pn_bool(pn_eq(_l4194, _r4194)); }))) {
    pn_set(pv_p, pn_str("i"), ({ PVal _l4195 = pn_get(pv_p, pn_str("i")); PVal _r4195 = pn_int(1LL); pn_add(_l4195, _r4195); }));
    PVal pv_arr = pn_list_new();
    (void)(pf_m14_mj_skip(pv_p));
    if (pn_truthy(({ PVal _a4196 = ({ PVal _l4197 = pn_get(pv_p, pn_str("i")); PVal _r4197 = pv_n; pn_bool(pn_cmp(_l4197, _r4197) < 0); }); pn_truthy(_a4196) ? (({ PVal _l4198 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4198 = pn_str("]"); pn_bool(pn_eq(_l4198, _r4198)); })) : _a4196; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4199 = pn_get(pv_p, pn_str("i")); PVal _r4199 = pn_int(1LL); pn_add(_l4199, _r4199); }));
      { PVal _rv = pv_arr; return _rv; }
    }
    while (pn_truthy(({ PVal _l4200 = pn_get(pv_p, pn_str("i")); PVal _r4200 = pv_n; pn_bool(pn_cmp(_l4200, _r4200) < 0); }))) {
      (void)(pn_list_push(pv_arr, pf_m14_mj_val(pv_p)));
      (void)(pf_m14_mj_skip(pv_p));
      if (pn_truthy(({ PVal _a4201 = ({ PVal _l4202 = pn_get(pv_p, pn_str("i")); PVal _r4202 = pv_n; pn_bool(pn_cmp(_l4202, _r4202) < 0); }); pn_truthy(_a4201) ? (({ PVal _l4203 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4203 = pn_str(","); pn_bool(pn_eq(_l4203, _r4203)); })) : _a4201; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4204 = pn_get(pv_p, pn_str("i")); PVal _r4204 = pn_int(1LL); pn_add(_l4204, _r4204); }));
        continue;
      }
      if (pn_truthy(({ PVal _a4205 = ({ PVal _l4206 = pn_get(pv_p, pn_str("i")); PVal _r4206 = pv_n; pn_bool(pn_cmp(_l4206, _r4206) < 0); }); pn_truthy(_a4205) ? (({ PVal _l4207 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4207 = pn_str("]"); pn_bool(pn_eq(_l4207, _r4207)); })) : _a4205; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4208 = pn_get(pv_p, pn_str("i")); PVal _r4208 = pn_int(1LL); pn_add(_l4208, _r4208); }));
        break;
      }
      break;
    }
    { PVal _rv = pv_arr; return _rv; }
  }
  if (pn_truthy(({ PVal _l4209 = pv_ch; PVal _r4209 = pn_str("{"); pn_bool(pn_eq(_l4209, _r4209)); }))) {
    pn_set(pv_p, pn_str("i"), ({ PVal _l4210 = pn_get(pv_p, pn_str("i")); PVal _r4210 = pn_int(1LL); pn_add(_l4210, _r4210); }));
    PVal pv_obj = pn_dict_new();
    (void)(pf_m14_mj_skip(pv_p));
    if (pn_truthy(({ PVal _a4211 = ({ PVal _l4212 = pn_get(pv_p, pn_str("i")); PVal _r4212 = pv_n; pn_bool(pn_cmp(_l4212, _r4212) < 0); }); pn_truthy(_a4211) ? (({ PVal _l4213 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4213 = pn_str("}"); pn_bool(pn_eq(_l4213, _r4213)); })) : _a4211; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4214 = pn_get(pv_p, pn_str("i")); PVal _r4214 = pn_int(1LL); pn_add(_l4214, _r4214); }));
      { PVal _rv = pv_obj; return _rv; }
    }
    while (pn_truthy(({ PVal _l4215 = pn_get(pv_p, pn_str("i")); PVal _r4215 = pv_n; pn_bool(pn_cmp(_l4215, _r4215) < 0); }))) {
      (void)(pf_m14_mj_skip(pv_p));
      PVal pv_k = pf_m14_mj_str(pv_p);
      (void)(pf_m14_mj_skip(pv_p));
      if (pn_truthy(({ PVal _a4216 = ({ PVal _l4217 = pn_get(pv_p, pn_str("i")); PVal _r4217 = pv_n; pn_bool(pn_cmp(_l4217, _r4217) < 0); }); pn_truthy(_a4216) ? (({ PVal _l4218 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4218 = pn_str(":"); pn_bool(pn_eq(_l4218, _r4218)); })) : _a4216; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4219 = pn_get(pv_p, pn_str("i")); PVal _r4219 = pn_int(1LL); pn_add(_l4219, _r4219); }));
      }
      pn_set(pv_obj, pv_k, pf_m14_mj_val(pv_p));
      (void)(pf_m14_mj_skip(pv_p));
      if (pn_truthy(({ PVal _a4220 = ({ PVal _l4221 = pn_get(pv_p, pn_str("i")); PVal _r4221 = pv_n; pn_bool(pn_cmp(_l4221, _r4221) < 0); }); pn_truthy(_a4220) ? (({ PVal _l4222 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4222 = pn_str(","); pn_bool(pn_eq(_l4222, _r4222)); })) : _a4220; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4223 = pn_get(pv_p, pn_str("i")); PVal _r4223 = pn_int(1LL); pn_add(_l4223, _r4223); }));
        continue;
      }
      if (pn_truthy(({ PVal _a4224 = ({ PVal _l4225 = pn_get(pv_p, pn_str("i")); PVal _r4225 = pv_n; pn_bool(pn_cmp(_l4225, _r4225) < 0); }); pn_truthy(_a4224) ? (({ PVal _l4226 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4226 = pn_str("}"); pn_bool(pn_eq(_l4226, _r4226)); })) : _a4224; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4227 = pn_get(pv_p, pn_str("i")); PVal _r4227 = pn_int(1LL); pn_add(_l4227, _r4227); }));
        break;
      }
      break;
    }
    { PVal _rv = pv_obj; return _rv; }
  }
  if (pn_truthy(({ PVal _l4228 = pv_ch; PVal _r4228 = pn_str("t"); pn_bool(pn_eq(_l4228, _r4228)); }))) {
    if (pn_truthy(({ PVal _a4229 = ({ PVal _l4230 = ({ PVal _l4231 = pn_get(pv_p, pn_str("i")); PVal _r4231 = pn_int(4LL); pn_add(_l4231, _r4231); }); PVal _r4230 = pv_n; pn_bool(pn_cmp(_l4230, _r4230) <= 0); }); pn_truthy(_a4229) ? (({ PVal _l4232 = pn_substring(pv_s, pn_get(pv_p, pn_str("i")), ({ PVal _l4233 = pn_get(pv_p, pn_str("i")); PVal _r4233 = pn_int(4LL); pn_add(_l4233, _r4233); })); PVal _r4232 = pn_str("true"); pn_bool(pn_eq(_l4232, _r4232)); })) : _a4229; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4234 = pn_get(pv_p, pn_str("i")); PVal _r4234 = pn_int(4LL); pn_add(_l4234, _r4234); }));
      { PVal _rv = pn_bool(1); return _rv; }
    }
    pn_throw_val(pn_str("invalid JSON literal"));
  }
  if (pn_truthy(({ PVal _l4235 = pv_ch; PVal _r4235 = pn_str("f"); pn_bool(pn_eq(_l4235, _r4235)); }))) {
    if (pn_truthy(({ PVal _a4236 = ({ PVal _l4237 = ({ PVal _l4238 = pn_get(pv_p, pn_str("i")); PVal _r4238 = pn_int(5LL); pn_add(_l4238, _r4238); }); PVal _r4237 = pv_n; pn_bool(pn_cmp(_l4237, _r4237) <= 0); }); pn_truthy(_a4236) ? (({ PVal _l4239 = pn_substring(pv_s, pn_get(pv_p, pn_str("i")), ({ PVal _l4240 = pn_get(pv_p, pn_str("i")); PVal _r4240 = pn_int(5LL); pn_add(_l4240, _r4240); })); PVal _r4239 = pn_str("false"); pn_bool(pn_eq(_l4239, _r4239)); })) : _a4236; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4241 = pn_get(pv_p, pn_str("i")); PVal _r4241 = pn_int(5LL); pn_add(_l4241, _r4241); }));
      { PVal _rv = pn_bool(0); return _rv; }
    }
    pn_throw_val(pn_str("invalid JSON literal"));
  }
  if (pn_truthy(({ PVal _l4242 = pv_ch; PVal _r4242 = pn_str("n"); pn_bool(pn_eq(_l4242, _r4242)); }))) {
    if (pn_truthy(({ PVal _a4243 = ({ PVal _l4244 = ({ PVal _l4245 = pn_get(pv_p, pn_str("i")); PVal _r4245 = pn_int(4LL); pn_add(_l4245, _r4245); }); PVal _r4244 = pv_n; pn_bool(pn_cmp(_l4244, _r4244) <= 0); }); pn_truthy(_a4243) ? (({ PVal _l4246 = pn_substring(pv_s, pn_get(pv_p, pn_str("i")), ({ PVal _l4247 = pn_get(pv_p, pn_str("i")); PVal _r4247 = pn_int(4LL); pn_add(_l4247, _r4247); })); PVal _r4246 = pn_str("null"); pn_bool(pn_eq(_l4246, _r4246)); })) : _a4243; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4248 = pn_get(pv_p, pn_str("i")); PVal _r4248 = pn_int(4LL); pn_add(_l4248, _r4248); }));
      { PVal _rv = pn_null(); return _rv; }
    }
    pn_throw_val(pn_str("invalid JSON literal"));
  }
  PVal pv_start = pn_get(pv_p, pn_str("i"));
  if (pn_truthy(({ PVal _l4249 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4249 = pn_str("-"); pn_bool(pn_eq(_l4249, _r4249)); }))) {
    pn_set(pv_p, pn_str("i"), ({ PVal _l4250 = pn_get(pv_p, pn_str("i")); PVal _r4250 = pn_int(1LL); pn_add(_l4250, _r4250); }));
  }
  PVal pv_is_float = pn_bool(0);
  while (pn_truthy(({ PVal _l4251 = pn_get(pv_p, pn_str("i")); PVal _r4251 = pv_n; pn_bool(pn_cmp(_l4251, _r4251) < 0); }))) {
    PVal pv_c = pn_ord(pn_get(pv_s, pn_get(pv_p, pn_str("i"))));
    if (pn_truthy(({ PVal _a4252 = ({ PVal _l4253 = pv_c; PVal _r4253 = pn_int(48LL); pn_bool(pn_cmp(_l4253, _r4253) >= 0); }); pn_truthy(_a4252) ? (({ PVal _l4254 = pv_c; PVal _r4254 = pn_int(57LL); pn_bool(pn_cmp(_l4254, _r4254) <= 0); })) : _a4252; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4255 = pn_get(pv_p, pn_str("i")); PVal _r4255 = pn_int(1LL); pn_add(_l4255, _r4255); }));
    } else {
      break;
    }
  }
  if (pn_truthy(({ PVal _a4256 = ({ PVal _l4257 = pn_get(pv_p, pn_str("i")); PVal _r4257 = pv_n; pn_bool(pn_cmp(_l4257, _r4257) < 0); }); pn_truthy(_a4256) ? (({ PVal _l4258 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4258 = pn_str("."); pn_bool(pn_eq(_l4258, _r4258)); })) : _a4256; }))) {
    pv_is_float = pn_bool(1);
    pn_set(pv_p, pn_str("i"), ({ PVal _l4259 = pn_get(pv_p, pn_str("i")); PVal _r4259 = pn_int(1LL); pn_add(_l4259, _r4259); }));
    while (pn_truthy(({ PVal _l4260 = pn_get(pv_p, pn_str("i")); PVal _r4260 = pv_n; pn_bool(pn_cmp(_l4260, _r4260) < 0); }))) {
      PVal pv_c = pn_ord(pn_get(pv_s, pn_get(pv_p, pn_str("i"))));
      if (pn_truthy(({ PVal _a4261 = ({ PVal _l4262 = pv_c; PVal _r4262 = pn_int(48LL); pn_bool(pn_cmp(_l4262, _r4262) >= 0); }); pn_truthy(_a4261) ? (({ PVal _l4263 = pv_c; PVal _r4263 = pn_int(57LL); pn_bool(pn_cmp(_l4263, _r4263) <= 0); })) : _a4261; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4264 = pn_get(pv_p, pn_str("i")); PVal _r4264 = pn_int(1LL); pn_add(_l4264, _r4264); }));
      } else {
        break;
      }
    }
  }
  if (pn_truthy(({ PVal _a4265 = ({ PVal _l4266 = pn_get(pv_p, pn_str("i")); PVal _r4266 = pv_n; pn_bool(pn_cmp(_l4266, _r4266) < 0); }); pn_truthy(_a4265) ? (({ PVal _o4267 = ({ PVal _l4268 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4268 = pn_str("e"); pn_bool(pn_eq(_l4268, _r4268)); }); pn_truthy(_o4267) ? _o4267 : (({ PVal _l4269 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4269 = pn_str("E"); pn_bool(pn_eq(_l4269, _r4269)); })); })) : _a4265; }))) {
    pv_is_float = pn_bool(1);
    pn_set(pv_p, pn_str("i"), ({ PVal _l4270 = pn_get(pv_p, pn_str("i")); PVal _r4270 = pn_int(1LL); pn_add(_l4270, _r4270); }));
    if (pn_truthy(({ PVal _a4271 = ({ PVal _l4272 = pn_get(pv_p, pn_str("i")); PVal _r4272 = pv_n; pn_bool(pn_cmp(_l4272, _r4272) < 0); }); pn_truthy(_a4271) ? (({ PVal _o4273 = ({ PVal _l4274 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4274 = pn_str("+"); pn_bool(pn_eq(_l4274, _r4274)); }); pn_truthy(_o4273) ? _o4273 : (({ PVal _l4275 = pn_get(pv_s, pn_get(pv_p, pn_str("i"))); PVal _r4275 = pn_str("-"); pn_bool(pn_eq(_l4275, _r4275)); })); })) : _a4271; }))) {
      pn_set(pv_p, pn_str("i"), ({ PVal _l4276 = pn_get(pv_p, pn_str("i")); PVal _r4276 = pn_int(1LL); pn_add(_l4276, _r4276); }));
    }
    while (pn_truthy(({ PVal _l4277 = pn_get(pv_p, pn_str("i")); PVal _r4277 = pv_n; pn_bool(pn_cmp(_l4277, _r4277) < 0); }))) {
      PVal pv_c = pn_ord(pn_get(pv_s, pn_get(pv_p, pn_str("i"))));
      if (pn_truthy(({ PVal _a4278 = ({ PVal _l4279 = pv_c; PVal _r4279 = pn_int(48LL); pn_bool(pn_cmp(_l4279, _r4279) >= 0); }); pn_truthy(_a4278) ? (({ PVal _l4280 = pv_c; PVal _r4280 = pn_int(57LL); pn_bool(pn_cmp(_l4280, _r4280) <= 0); })) : _a4278; }))) {
        pn_set(pv_p, pn_str("i"), ({ PVal _l4281 = pn_get(pv_p, pn_str("i")); PVal _r4281 = pn_int(1LL); pn_add(_l4281, _r4281); }));
      } else {
        break;
      }
    }
  }
  PVal pv_raw_num = pn_substring(pv_s, pv_start, pn_get(pv_p, pn_str("i")));
  if (pn_truthy(({ PVal _o4282 = ({ PVal _l4283 = pn_len(pv_raw_num); PVal _r4283 = pn_int(0LL); pn_bool(pn_eq(_l4283, _r4283)); }); pn_truthy(_o4282) ? _o4282 : (({ PVal _l4284 = pv_raw_num; PVal _r4284 = pn_str("-"); pn_bool(pn_eq(_l4284, _r4284)); })); }))) {
    pn_throw_val(pn_str("invalid JSON number"));
  }
  if (pn_truthy(pv_is_float)) {
    { PVal _rv = pn_to_float(pv_raw_num); return _rv; }
  }
  { PVal _rv = pn_to_int(pv_raw_num); return _rv; }
  return pn_null();
}

static PVal pf_m14_mj_parse(PVal pv_text) {
  { PVal _rv = pf_m14_mj_val(({ PVal _d4285 = pn_dict_new(); pn_dict_set(_d4285, pn_str("s"), pv_text); pn_dict_set(_d4285, pn_str("n"), pn_len(pv_text)); pn_dict_set(_d4285, pn_str("i"), pn_int(0LL)); _d4285; })); return _rv; }
  return pn_null();
}

static PVal pf_m14_mcp_ok(PVal pv_id, PVal pv_result) {
  { PVal _rv = pf_m14_mj_dump(({ PVal _d4286 = pn_dict_new(); pn_dict_set(_d4286, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4286, pn_str("id"), pv_id); pn_dict_set(_d4286, pn_str("result"), pv_result); _d4286; })); return _rv; }
  return pn_null();
}

static PVal pf_m14_mcp_err(PVal pv_id, PVal pv_code, PVal pv_message) {
  { PVal _rv = pf_m14_mj_dump(({ PVal _d4287 = pn_dict_new(); pn_dict_set(_d4287, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4287, pn_str("id"), pv_id); pn_dict_set(_d4287, pn_str("error"), ({ PVal _d4288 = pn_dict_new(); pn_dict_set(_d4288, pn_str("code"), pv_code); pn_dict_set(_d4288, pn_str("message"), pv_message); _d4288; })); _d4287; })); return _rv; }
  return pn_null();
}

static PVal pf_m14_mcp_text_result(PVal pv_id, PVal pv_text, PVal pv_is_err) {
  { PVal _rv = pf_m14_mcp_ok(pv_id, ({ PVal _d4289 = pn_dict_new(); pn_dict_set(_d4289, pn_str("content"), ({ PVal _l4290 = pn_list_new(); pn_list_push(_l4290, ({ PVal _d4291 = pn_dict_new(); pn_dict_set(_d4291, pn_str("type"), pn_str("text")); pn_dict_set(_d4291, pn_str("text"), pv_text); _d4291; })); _l4290; })); pn_dict_set(_d4289, pn_str("isError"), pv_is_err); _d4289; })); return _rv; }
  return pn_null();
}

static PVal pf_m14_mcp_tools_list(void) {
  { PVal _rv = ({ PVal _l4292 = pn_list_new(); pn_list_push(_l4292, ({ PVal _d4293 = pn_dict_new(); pn_dict_set(_d4293, pn_str("name"), pn_str("pano_check")); pn_dict_set(_d4293, pn_str("description"), pn_str("Fast pre-compile static check of Pano source code")); pn_dict_set(_d4293, pn_str("inputSchema"), ({ PVal _d4294 = pn_dict_new(); pn_dict_set(_d4294, pn_str("type"), pn_str("object")); pn_dict_set(_d4294, pn_str("properties"), ({ PVal _d4295 = pn_dict_new(); pn_dict_set(_d4295, pn_str("source"), ({ PVal _d4296 = pn_dict_new(); pn_dict_set(_d4296, pn_str("type"), pn_str("string")); _d4296; })); _d4295; })); pn_dict_set(_d4294, pn_str("required"), ({ PVal _l4297 = pn_list_new(); pn_list_push(_l4297, pn_str("source")); _l4297; })); _d4294; })); _d4293; })); pn_list_push(_l4292, ({ PVal _d4298 = pn_dict_new(); pn_dict_set(_d4298, pn_str("name"), pn_str("pano_ast")); pn_dict_set(_d4298, pn_str("description"), pn_str("Summarize the AST of Pano source code")); pn_dict_set(_d4298, pn_str("inputSchema"), ({ PVal _d4299 = pn_dict_new(); pn_dict_set(_d4299, pn_str("type"), pn_str("object")); pn_dict_set(_d4299, pn_str("properties"), ({ PVal _d4300 = pn_dict_new(); pn_dict_set(_d4300, pn_str("source"), ({ PVal _d4301 = pn_dict_new(); pn_dict_set(_d4301, pn_str("type"), pn_str("string")); _d4301; })); _d4300; })); pn_dict_set(_d4299, pn_str("required"), ({ PVal _l4302 = pn_list_new(); pn_list_push(_l4302, pn_str("source")); _l4302; })); _d4299; })); _d4298; })); pn_list_push(_l4292, ({ PVal _d4303 = pn_dict_new(); pn_dict_set(_d4303, pn_str("name"), pn_str("pano_fmt")); pn_dict_set(_d4303, pn_str("description"), pn_str("Format Pano source code idempotently")); pn_dict_set(_d4303, pn_str("inputSchema"), ({ PVal _d4304 = pn_dict_new(); pn_dict_set(_d4304, pn_str("type"), pn_str("object")); pn_dict_set(_d4304, pn_str("properties"), ({ PVal _d4305 = pn_dict_new(); pn_dict_set(_d4305, pn_str("source"), ({ PVal _d4306 = pn_dict_new(); pn_dict_set(_d4306, pn_str("type"), pn_str("string")); _d4306; })); _d4305; })); pn_dict_set(_d4304, pn_str("required"), ({ PVal _l4307 = pn_list_new(); pn_list_push(_l4307, pn_str("source")); _l4307; })); _d4304; })); _d4303; })); pn_list_push(_l4292, ({ PVal _d4308 = pn_dict_new(); pn_dict_set(_d4308, pn_str("name"), pn_str("pano_doc")); pn_dict_set(_d4308, pn_str("description"), pn_str("List exported functions and constants from Pano source code")); pn_dict_set(_d4308, pn_str("inputSchema"), ({ PVal _d4309 = pn_dict_new(); pn_dict_set(_d4309, pn_str("type"), pn_str("object")); pn_dict_set(_d4309, pn_str("properties"), ({ PVal _d4310 = pn_dict_new(); pn_dict_set(_d4310, pn_str("source"), ({ PVal _d4311 = pn_dict_new(); pn_dict_set(_d4311, pn_str("type"), pn_str("string")); _d4311; })); _d4310; })); pn_dict_set(_d4309, pn_str("required"), ({ PVal _l4312 = pn_list_new(); pn_list_push(_l4312, pn_str("source")); _l4312; })); _d4309; })); _d4308; })); pn_list_push(_l4292, ({ PVal _d4313 = pn_dict_new(); pn_dict_set(_d4313, pn_str("name"), pn_str("pano_version")); pn_dict_set(_d4313, pn_str("description"), pn_str("Return Pano compiler version")); pn_dict_set(_d4313, pn_str("inputSchema"), ({ PVal _d4314 = pn_dict_new(); pn_dict_set(_d4314, pn_str("type"), pn_str("object")); pn_dict_set(_d4314, pn_str("properties"), pn_dict_new()); _d4314; })); _d4313; })); _l4292; }); return _rv; }
  return pn_null();
}

static PVal pf_m14_mcp_handle_tool(PVal pv_id, PVal pv_name, PVal pv_tool_args, PVal pv_version) {
  if (pn_truthy(({ PVal _l4315 = pv_name; PVal _r4315 = pn_str("pano_version"); pn_bool(pn_eq(_l4315, _r4315)); }))) {
    { PVal _rv = pf_m14_mcp_text_result(pv_id, ({ PVal _l4316 = ({ PVal _l4317 = pn_str("pano "); PVal _r4317 = pv_version; pn_add(_l4317, _r4317); }); PVal _r4316 = pn_str(" (Stage-2 self-hosted)"); pn_add(_l4316, _r4316); }), pn_bool(0)); return _rv; }
  }
  if (pn_truthy(({ PVal _o4318 = ({ PVal _l4319 = pn_type_of(pv_tool_args); PVal _r4319 = pn_str("dict"); pn_bool(!pn_eq(_l4319, _r4319)); }); pn_truthy(_o4318) ? _o4318 : (pn_bool(!pn_truthy(pn_dict_has(pv_tool_args, pn_str("source"))))); }))) {
    { PVal _rv = pf_m14_mcp_err(pv_id, pn_neg(pn_int(32602LL)), pn_str("missing required 'source' argument")); return _rv; }
  }
  PVal pv_src = pn_to_str(pn_get(pv_tool_args, pn_str("source")));
  if (pn_truthy(({ PVal _l4320 = pv_name; PVal _r4320 = pn_str("pano_fmt"); pn_bool(pn_eq(_l4320, _r4320)); }))) {
    { PVal _rv = pf_m14_mcp_text_result(pv_id, pf_m13_format_source(pv_src), pn_bool(0)); return _rv; }
  }
  if (pn_truthy(({ PVal _l4321 = pv_name; PVal _r4321 = pn_str("pano_doc"); pn_bool(pn_eq(_l4321, _r4321)); }))) {
    PVal pv_lines = pn_split(pv_src, pn_str("\n"));
    PVal pv_out = pn_list_new();
    PVal pv_li = pn_int(0LL);
    while (pn_truthy(({ PVal _l4322 = pv_li; PVal _r4322 = pn_len(pv_lines); pn_bool(pn_cmp(_l4322, _r4322) < 0); }))) {
      PVal pv_tr = pn_trim(pn_get(pv_lines, pv_li));
      if (pn_truthy(({ PVal _o4323 = pn_starts_with(pv_tr, pn_str("export fn ")); pn_truthy(_o4323) ? _o4323 : (pn_starts_with(pv_tr, pn_str("export let "))); }))) {
        PVal pv_sig = pv_tr;
        PVal pv_brace = pn_index_of(pv_sig, pn_str("{"));
        if (pn_truthy(({ PVal _l4324 = pv_brace; PVal _r4324 = pn_int(0LL); pn_bool(pn_cmp(_l4324, _r4324) > 0); }))) {
          pv_sig = pn_trim(pn_substring(pv_sig, pn_int(0LL), pv_brace));
        }
        (void)(pn_list_push(pv_out, pv_sig));
      }
      pv_li = ({ PVal _l4325 = pv_li; PVal _r4325 = pn_int(1LL); pn_add(_l4325, _r4325); });
    }
    { PVal _rv = pf_m14_mcp_text_result(pv_id, pn_join(pv_out, pn_str("\n")), pn_bool(0)); return _rv; }
  }
  PVal pv_t0 = pn_now();
  PVal pv_ctx = pf_m1_make_context(pn_str("<mcp>"), pv_src);
  PVal pv_toks = pf_m2_tokenize(pv_ctx);
  PVal pv_prog = pf_m4_parse(pv_ctx, pv_toks);
  if (pn_truthy(({ PVal _l4326 = pv_name; PVal _r4326 = pn_str("pano_ast"); pn_bool(pn_eq(_l4326, _r4326)); }))) {
    { PVal _rv = pf_m14_mcp_text_result(pv_id, pf_m5_summarize_program(pv_prog), ({ PVal _l4327 = pn_get(pv_ctx, pn_str("errors")); PVal _r4327 = pn_int(0LL); pn_bool(pn_cmp(_l4327, _r4327) > 0); })); return _rv; }
  }
  if (pn_truthy(({ PVal _l4328 = pv_name; PVal _r4328 = pn_str("pano_check"); pn_bool(pn_eq(_l4328, _r4328)); }))) {
    (void)(pf_m6_check(pv_ctx, pv_prog));
    PVal pv_ms = ({ PVal _l4329 = ({ PVal _l4330 = pn_now(); PVal _r4330 = pv_t0; pn_sub(_l4330, _r4330); }); PVal _r4329 = pn_float(1000.0); pn_mul(_l4329, _r4329); });
    { PVal _rv = pf_m14_mcp_text_result(pv_id, pf_m1_format_json(pv_ctx, pv_ms), ({ PVal _l4331 = pn_get(pv_ctx, pn_str("errors")); PVal _r4331 = pn_int(0LL); pn_bool(pn_cmp(_l4331, _r4331) > 0); })); return _rv; }
  }
  { PVal _rv = pf_m14_mcp_err(pv_id, pn_neg(pn_int(32601LL)), ({ PVal _l4332 = pn_str("unknown tool: "); PVal _r4332 = pv_name; pn_add(_l4332, _r4332); })); return _rv; }
  return pn_null();
}

static PVal pf_m14_run_mcp_server(PVal pv_version) {
  while (pn_truthy(pn_bool(1))) {
    PVal pv_line = pn_stdin_line();
    if (pn_truthy(({ PVal _l4333 = pv_line; PVal _r4333 = pn_null(); pn_bool(pn_eq(_l4333, _r4333)); }))) {
      break;
    }
    PVal pv_trimmed = pn_trim(pv_line);
    if (pn_truthy(({ PVal _l4334 = pn_len(pv_trimmed); PVal _r4334 = pn_int(0LL); pn_bool(pn_eq(_l4334, _r4334)); }))) {
      continue;
    }
    PVal pv_req = pn_null();
    { jmp_buf _jb4335; pn_try_stack[pn_try_top++] = &_jb4335; if (setjmp(_jb4335) == 0) {
      pv_req = pf_m14_mj_parse(pv_trimmed);
      pn_try_top--;
    } else {
      PVal pv_e = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;
      (void)(pn_print((PVal[]){pf_m14_mcp_err(pn_null(), pn_neg(pn_int(32700LL)), pn_str("parse error"))}, 1));
      continue;
    } }
    if (pn_truthy(({ PVal _o4336 = ({ PVal _l4337 = pn_type_of(pv_req); PVal _r4337 = pn_str("dict"); pn_bool(!pn_eq(_l4337, _r4337)); }); pn_truthy(_o4336) ? _o4336 : (pn_bool(!pn_truthy(pn_dict_has(pv_req, pn_str("method"))))); }))) {
      (void)(pn_print((PVal[]){pf_m14_mcp_err(pn_null(), pn_neg(pn_int(32600LL)), pn_str("invalid request"))}, 1));
      continue;
    }
    PVal pv_method = pn_get(pv_req, pn_str("method"));
    PVal pv_id = pn_null();
    if (pn_truthy(pn_dict_has(pv_req, pn_str("id")))) {
      pv_id = pn_get(pv_req, pn_str("id"));
    }
    if (pn_truthy(({ PVal _l4338 = pv_method; PVal _r4338 = pn_str("notifications/initialized"); pn_bool(pn_eq(_l4338, _r4338)); }))) {
      continue;
    }
    if (pn_truthy(({ PVal _l4339 = pv_method; PVal _r4339 = pn_str("initialize"); pn_bool(pn_eq(_l4339, _r4339)); }))) {
      (void)(pn_print((PVal[]){pf_m14_mcp_ok(pv_id, ({ PVal _d4340 = pn_dict_new(); pn_dict_set(_d4340, pn_str("protocolVersion"), pn_str("2024-11-05")); pn_dict_set(_d4340, pn_str("capabilities"), ({ PVal _d4341 = pn_dict_new(); pn_dict_set(_d4341, pn_str("tools"), pn_dict_new()); _d4341; })); pn_dict_set(_d4340, pn_str("serverInfo"), ({ PVal _d4342 = pn_dict_new(); pn_dict_set(_d4342, pn_str("name"), pn_str("pano-mcp")); pn_dict_set(_d4342, pn_str("version"), pv_version); _d4342; })); _d4340; }))}, 1));
      continue;
    }
    if (pn_truthy(({ PVal _l4343 = pv_method; PVal _r4343 = pn_str("tools/list"); pn_bool(pn_eq(_l4343, _r4343)); }))) {
      (void)(pn_print((PVal[]){pf_m14_mcp_ok(pv_id, ({ PVal _d4344 = pn_dict_new(); pn_dict_set(_d4344, pn_str("tools"), pf_m14_mcp_tools_list()); _d4344; }))}, 1));
      continue;
    }
    if (pn_truthy(({ PVal _l4345 = pv_method; PVal _r4345 = pn_str("tools/call"); pn_bool(pn_eq(_l4345, _r4345)); }))) {
      PVal pv_params = pn_get(pv_req, pn_str("params"));
      PVal pv_tname = pn_get(pv_params, pn_str("name"));
      PVal pv_targs = pn_dict_new();
      if (pn_truthy(pn_dict_has(pv_params, pn_str("arguments")))) {
        pv_targs = pn_get(pv_params, pn_str("arguments"));
      }
      (void)(pn_print((PVal[]){pf_m14_mcp_handle_tool(pv_id, pv_tname, pv_targs, pv_version)}, 1));
      continue;
    }
    (void)(pn_print((PVal[]){pf_m14_mcp_err(pv_id, pn_neg(pn_int(32601LL)), ({ PVal _l4346 = pn_str("method not found: "); PVal _r4346 = pn_to_str(pv_method); pn_add(_l4346, _r4346); }))}, 1));
  }
  return pn_null();
}

static PVal pf_m15_lsp_send(PVal pv_msg, PVal pv_framed) {
  PVal pv_body = pf_m14_mj_dump(pv_msg);
  if (pn_truthy(pv_framed)) {
    (void)(pn_stdout_raw(({ PVal _l4347 = ({ PVal _l4348 = ({ PVal _l4349 = pn_str("Content-Length: "); PVal _r4349 = pn_to_str(pn_len(pn_utf8_bytes(pv_body))); pn_add(_l4349, _r4349); }); PVal _r4348 = pn_str("\r\n\r\n"); pn_add(_l4348, _r4348); }); PVal _r4347 = pv_body; pn_add(_l4347, _r4347); })));
  } else {
    (void)(pn_print((PVal[]){pv_body}, 1));
  }
  return pn_null();
}

static PVal pf_m15_lsp_reply(PVal pv_id, PVal pv_result, PVal pv_framed) {
  (void)(pf_m15_lsp_send(({ PVal _d4350 = pn_dict_new(); pn_dict_set(_d4350, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4350, pn_str("id"), pv_id); pn_dict_set(_d4350, pn_str("result"), pv_result); _d4350; }), pv_framed));
  return pn_null();
}

static PVal pf_m15_lsp_error(PVal pv_id, PVal pv_code, PVal pv_message, PVal pv_framed) {
  (void)(pf_m15_lsp_send(({ PVal _d4351 = pn_dict_new(); pn_dict_set(_d4351, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4351, pn_str("id"), pv_id); pn_dict_set(_d4351, pn_str("error"), ({ PVal _d4352 = pn_dict_new(); pn_dict_set(_d4352, pn_str("code"), pv_code); pn_dict_set(_d4352, pn_str("message"), pv_message); _d4352; })); _d4351; }), pv_framed));
  return pn_null();
}

static PVal pf_m15_lsp_uri_to_path(PVal pv_uri) {
  if (pn_truthy(pn_starts_with(pv_uri, pn_str("file://")))) {
    { PVal _rv = pn_substring(pv_uri, pn_int(7LL), pn_len(pv_uri)); return _rv; }
  }
  { PVal _rv = pv_uri; return _rv; }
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
  while (pn_truthy(({ PVal _l4353 = pv_i; PVal _r4353 = pn_len(pv_items); pn_bool(pn_cmp(_l4353, _r4353) < 0); }))) {
    PVal pv_d = pn_get(pv_items, pv_i);
    PVal pv_line0 = ({ PVal _l4354 = pn_get(pv_d, pn_str("line")); PVal _r4354 = pn_int(1LL); pn_sub(_l4354, _r4354); });
    PVal pv_col0 = ({ PVal _l4355 = pn_get(pv_d, pn_str("col")); PVal _r4355 = pn_int(1LL); pn_sub(_l4355, _r4355); });
    if (pn_truthy(({ PVal _l4356 = pv_line0; PVal _r4356 = pn_int(0LL); pn_bool(pn_cmp(_l4356, _r4356) < 0); }))) {
      pv_line0 = pn_int(0LL);
    }
    if (pn_truthy(({ PVal _l4357 = pv_col0; PVal _r4357 = pn_int(0LL); pn_bool(pn_cmp(_l4357, _r4357) < 0); }))) {
      pv_col0 = pn_int(0LL);
    }
    PVal pv_sev = pn_int(1LL);
    if (pn_truthy(({ PVal _l4358 = pn_get(pv_d, pn_str("severity")); PVal _r4358 = pn_str("warning"); pn_bool(pn_eq(_l4358, _r4358)); }))) {
      pv_sev = pn_int(2LL);
    }
    PVal pv_message = pn_get(pv_d, pn_str("message"));
    if (pn_truthy(({ PVal _l4359 = pn_len(pn_get(pv_d, pn_str("help"))); PVal _r4359 = pn_int(0LL); pn_bool(pn_cmp(_l4359, _r4359) > 0); }))) {
      pv_message = ({ PVal _l4360 = ({ PVal _l4361 = ({ PVal _l4362 = pv_message; PVal _r4362 = pn_str(" (help: "); pn_add(_l4362, _r4362); }); PVal _r4361 = pn_get(pv_d, pn_str("help")); pn_add(_l4361, _r4361); }); PVal _r4360 = pn_str(")"); pn_add(_l4360, _r4360); });
    }
    (void)(pn_list_push(pv_diags, ({ PVal _d4363 = pn_dict_new(); pn_dict_set(_d4363, pn_str("range"), ({ PVal _d4364 = pn_dict_new(); pn_dict_set(_d4364, pn_str("start"), ({ PVal _d4365 = pn_dict_new(); pn_dict_set(_d4365, pn_str("line"), pv_line0); pn_dict_set(_d4365, pn_str("character"), pv_col0); _d4365; })); pn_dict_set(_d4364, pn_str("end"), ({ PVal _d4366 = pn_dict_new(); pn_dict_set(_d4366, pn_str("line"), pv_line0); pn_dict_set(_d4366, pn_str("character"), ({ PVal _l4367 = pv_col0; PVal _r4367 = pn_int(1LL); pn_add(_l4367, _r4367); })); _d4366; })); _d4364; })); pn_dict_set(_d4363, pn_str("severity"), pv_sev); pn_dict_set(_d4363, pn_str("code"), pn_get(pv_d, pn_str("code"))); pn_dict_set(_d4363, pn_str("source"), pn_str("pano")); pn_dict_set(_d4363, pn_str("message"), pv_message); _d4363; })));
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  (void)(pf_m15_lsp_send(({ PVal _d4368 = pn_dict_new(); pn_dict_set(_d4368, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4368, pn_str("method"), pn_str("textDocument/publishDiagnostics")); pn_dict_set(_d4368, pn_str("params"), ({ PVal _d4369 = pn_dict_new(); pn_dict_set(_d4369, pn_str("uri"), pv_uri); pn_dict_set(_d4369, pn_str("diagnostics"), pv_diags); _d4369; })); _d4368; }), pv_framed));
  return pn_null();
}

static PVal pf_m15_lsp_word_at(PVal pv_source, PVal pv_line0, PVal pv_col0) {
  PVal pv_lines = pn_split(pv_source, pn_str("\n"));
  if (pn_truthy(({ PVal _o4370 = ({ PVal _l4371 = pv_line0; PVal _r4371 = pn_int(0LL); pn_bool(pn_cmp(_l4371, _r4371) < 0); }); pn_truthy(_o4370) ? _o4370 : (({ PVal _l4372 = pv_line0; PVal _r4372 = pn_len(pv_lines); pn_bool(pn_cmp(_l4372, _r4372) >= 0); })); }))) {
    { PVal _rv = pn_str(""); return _rv; }
  }
  PVal pv_line = pn_get(pv_lines, pv_line0);
  PVal pv_n = pn_len(pv_line);
  if (pn_truthy(({ PVal _l4373 = pv_n; PVal _r4373 = pn_int(0LL); pn_bool(pn_eq(_l4373, _r4373)); }))) {
    { PVal _rv = pn_str(""); return _rv; }
  }
  PVal pv_pos = pv_col0;
  if (pn_truthy(({ PVal _l4374 = pv_pos; PVal _r4374 = pv_n; pn_bool(pn_cmp(_l4374, _r4374) >= 0); }))) {
    pv_pos = ({ PVal _l4375 = pv_n; PVal _r4375 = pn_int(1LL); pn_sub(_l4375, _r4375); });
  }
  if (pn_truthy(({ PVal _l4376 = pv_pos; PVal _r4376 = pn_int(0LL); pn_bool(pn_cmp(_l4376, _r4376) < 0); }))) {
    { PVal _rv = pn_str(""); return _rv; }
  }
  PVal pv_s = pv_pos;
  while (pn_truthy(({ PVal _l4377 = pv_s; PVal _r4377 = pn_int(0LL); pn_bool(pn_cmp(_l4377, _r4377) > 0); }))) {
    PVal pv_c = pn_ord(pn_get(pv_line, ({ PVal _l4378 = pv_s; PVal _r4378 = pn_int(1LL); pn_sub(_l4378, _r4378); })));
    if (pn_truthy(({ PVal _o4379 = ({ PVal _o4380 = ({ PVal _o4381 = ({ PVal _a4382 = ({ PVal _l4383 = pv_c; PVal _r4383 = pn_int(65LL); pn_bool(pn_cmp(_l4383, _r4383) >= 0); }); pn_truthy(_a4382) ? (({ PVal _l4384 = pv_c; PVal _r4384 = pn_int(90LL); pn_bool(pn_cmp(_l4384, _r4384) <= 0); })) : _a4382; }); pn_truthy(_o4381) ? _o4381 : (({ PVal _a4385 = ({ PVal _l4386 = pv_c; PVal _r4386 = pn_int(97LL); pn_bool(pn_cmp(_l4386, _r4386) >= 0); }); pn_truthy(_a4385) ? (({ PVal _l4387 = pv_c; PVal _r4387 = pn_int(122LL); pn_bool(pn_cmp(_l4387, _r4387) <= 0); })) : _a4385; })); }); pn_truthy(_o4380) ? _o4380 : (({ PVal _a4388 = ({ PVal _l4389 = pv_c; PVal _r4389 = pn_int(48LL); pn_bool(pn_cmp(_l4389, _r4389) >= 0); }); pn_truthy(_a4388) ? (({ PVal _l4390 = pv_c; PVal _r4390 = pn_int(57LL); pn_bool(pn_cmp(_l4390, _r4390) <= 0); })) : _a4388; })); }); pn_truthy(_o4379) ? _o4379 : (({ PVal _l4391 = pv_c; PVal _r4391 = pn_int(95LL); pn_bool(pn_eq(_l4391, _r4391)); })); }))) {
      pv_s = pn_sub(pv_s, pn_int(1LL));
    } else {
      break;
    }
  }
  PVal pv_e = pv_pos;
  while (pn_truthy(({ PVal _l4392 = pv_e; PVal _r4392 = pv_n; pn_bool(pn_cmp(_l4392, _r4392) < 0); }))) {
    PVal pv_c = pn_ord(pn_get(pv_line, pv_e));
    if (pn_truthy(({ PVal _o4393 = ({ PVal _o4394 = ({ PVal _o4395 = ({ PVal _a4396 = ({ PVal _l4397 = pv_c; PVal _r4397 = pn_int(65LL); pn_bool(pn_cmp(_l4397, _r4397) >= 0); }); pn_truthy(_a4396) ? (({ PVal _l4398 = pv_c; PVal _r4398 = pn_int(90LL); pn_bool(pn_cmp(_l4398, _r4398) <= 0); })) : _a4396; }); pn_truthy(_o4395) ? _o4395 : (({ PVal _a4399 = ({ PVal _l4400 = pv_c; PVal _r4400 = pn_int(97LL); pn_bool(pn_cmp(_l4400, _r4400) >= 0); }); pn_truthy(_a4399) ? (({ PVal _l4401 = pv_c; PVal _r4401 = pn_int(122LL); pn_bool(pn_cmp(_l4401, _r4401) <= 0); })) : _a4399; })); }); pn_truthy(_o4394) ? _o4394 : (({ PVal _a4402 = ({ PVal _l4403 = pv_c; PVal _r4403 = pn_int(48LL); pn_bool(pn_cmp(_l4403, _r4403) >= 0); }); pn_truthy(_a4402) ? (({ PVal _l4404 = pv_c; PVal _r4404 = pn_int(57LL); pn_bool(pn_cmp(_l4404, _r4404) <= 0); })) : _a4402; })); }); pn_truthy(_o4393) ? _o4393 : (({ PVal _l4405 = pv_c; PVal _r4405 = pn_int(95LL); pn_bool(pn_eq(_l4405, _r4405)); })); }))) {
      pv_e = pn_add(pv_e, pn_int(1LL));
    } else {
      break;
    }
  }
  if (pn_truthy(({ PVal _l4406 = pv_e; PVal _r4406 = pv_s; pn_bool(pn_cmp(_l4406, _r4406) <= 0); }))) {
    { PVal _rv = pn_str(""); return _rv; }
  }
  { PVal _rv = pn_substring(pv_line, pv_s, pv_e); return _rv; }
  return pn_null();
}

static PVal pf_m15_lsp_builtin_docs(void) {
  { PVal _rv = ({ PVal _d4407 = pn_dict_new(); pn_dict_set(_d4407, pn_str("print"), pn_str("fn print(values...) -> null \xe2\x80\x94 Write values to stdout and flush.")); pn_dict_set(_d4407, pn_str("len"), pn_str("fn len(x) -> int \xe2\x80\x94 Return length of string, array, or dict.")); pn_dict_set(_d4407, pn_str("str"), pn_str("fn str(x) -> string \xe2\x80\x94 Convert any value to its string representation.")); pn_dict_set(_d4407, pn_str("int"), pn_str("fn int(x) -> int \xe2\x80\x94 Convert string/float/bool to 64-bit integer.")); pn_dict_set(_d4407, pn_str("float"), pn_str("fn float(x) -> float \xe2\x80\x94 Convert string/int to IEEE 754 float.")); pn_dict_set(_d4407, pn_str("type_of"), pn_str("fn type_of(x) -> string \xe2\x80\x94 Return runtime type tag.")); pn_dict_set(_d4407, pn_str("substring"), pn_str("fn substring(s: string, start: int, end: int) -> string")); pn_dict_set(_d4407, pn_str("index_of"), pn_str("fn index_of(s: string, needle: string) -> int")); pn_dict_set(_d4407, pn_str("starts_with"), pn_str("fn starts_with(s: string, prefix: string) -> bool")); pn_dict_set(_d4407, pn_str("ends_with"), pn_str("fn ends_with(s: string, suffix: string) -> bool")); pn_dict_set(_d4407, pn_str("trim"), pn_str("fn trim(s: string) -> string")); pn_dict_set(_d4407, pn_str("read_file"), pn_str("fn read_file(path: string) -> string")); pn_dict_set(_d4407, pn_str("write_file"), pn_str("fn write_file(path: string, content: string) -> null")); pn_dict_set(_d4407, pn_str("append_file"), pn_str("fn append_file(path: string, content: string) -> null")); pn_dict_set(_d4407, pn_str("file_exists"), pn_str("fn file_exists(path: string) -> bool")); pn_dict_set(_d4407, pn_str("list_dir"), pn_str("fn list_dir(path: string) -> array")); pn_dict_set(_d4407, pn_str("make_dir"), pn_str("fn make_dir(path: string) -> bool")); pn_dict_set(_d4407, pn_str("fs_remove"), pn_str("fn fs_remove(path: string) -> bool")); pn_dict_set(_d4407, pn_str("fs_size"), pn_str("fn fs_size(path: string) -> int")); pn_dict_set(_d4407, pn_str("tcp_listen"), pn_str("fn tcp_listen(host: string, port: int) -> int")); pn_dict_set(_d4407, pn_str("tcp_accept"), pn_str("fn tcp_accept(listen_fd: int) -> int")); pn_dict_set(_d4407, pn_str("tcp_connect"), pn_str("fn tcp_connect(host: string, port: int) -> int")); pn_dict_set(_d4407, pn_str("tcp_write"), pn_str("fn tcp_write(fd: int, data: string) -> int")); pn_dict_set(_d4407, pn_str("tcp_read"), pn_str("fn tcp_read(fd: int, max_bytes: int) -> string")); pn_dict_set(_d4407, pn_str("tcp_ready"), pn_str("fn tcp_ready(fd: int, timeout_ms: int) -> bool \xe2\x80\x94 Poll socket readability.")); pn_dict_set(_d4407, pn_str("tcp_bound_port"), pn_str("fn tcp_bound_port(fd: int) -> int \xe2\x80\x94 Return bound port via getsockname().")); pn_dict_set(_d4407, pn_str("fs_rename"), pn_str("fn fs_rename(src: string, dst: string) -> bool \xe2\x80\x94 Atomic POSIX rename().")); pn_dict_set(_d4407, pn_str("fs_is_dir"), pn_str("fn fs_is_dir(path: string) -> bool \xe2\x80\x94 Return true if path is a directory.")); pn_dict_set(_d4407, pn_str("fs_copy"), pn_str("fn fs_copy(src: string, dst: string) -> bool \xe2\x80\x94 Buffered binary file copy.")); pn_dict_set(_d4407, pn_str("tcp_poll_many"), pn_str("fn tcp_poll_many(fds: array, timeout_ms: int) -> array \xe2\x80\x94 Multiplex poll() across sockets.")); pn_dict_set(_d4407, pn_str("env_set"), pn_str("fn env_set(key: string, val: string) -> bool \xe2\x80\x94 Set environment variable.")); pn_dict_set(_d4407, pn_str("env_unset"), pn_str("fn env_unset(key: string) -> bool \xe2\x80\x94 Unset environment variable.")); pn_dict_set(_d4407, pn_str("cwd"), pn_str("fn cwd() -> string \xe2\x80\x94 Return current working directory.")); pn_dict_set(_d4407, pn_str("chdir"), pn_str("fn chdir(path: string) -> bool \xe2\x80\x94 Change working directory.")); pn_dict_set(_d4407, pn_str("getpid"), pn_str("fn getpid() -> int \xe2\x80\x94 Return current process ID.")); pn_dict_set(_d4407, pn_str("mono_ns"), pn_str("fn mono_ns() -> int \xe2\x80\x94 Return CLOCK_MONOTONIC nanoseconds.")); pn_dict_set(_d4407, pn_str("tcp_set_timeout"), pn_str("fn tcp_set_timeout(fd: int, timeout_ms: int) -> null")); pn_dict_set(_d4407, pn_str("tcp_close"), pn_str("fn tcp_close(fd: int) -> null")); pn_dict_set(_d4407, pn_str("random_bytes"), pn_str("fn random_bytes(count: int) -> array \xe2\x80\x94 CSPRNG bytes from /dev/urandom.")); pn_dict_set(_d4407, pn_str("random_int"), pn_str("fn random_int(lo: int, hi: int) -> int \xe2\x80\x94 CSPRNG integer in [lo, hi].")); pn_dict_set(_d4407, pn_str("sleep_ms"), pn_str("fn sleep_ms(ms: int) -> null")); pn_dict_set(_d4407, pn_str("process_run"), pn_str("fn process_run(cmd: string) -> dict \xe2\x80\x94 Execute command via popen.")); pn_dict_set(_d4407, pn_str("stdin_line"), pn_str("fn stdin_line() -> string|null")); pn_dict_set(_d4407, pn_str("stdin_bytes"), pn_str("fn stdin_bytes(count: int) -> string")); pn_dict_set(_d4407, pn_str("stdout_raw"), pn_str("fn stdout_raw(data: string) -> null")); pn_dict_set(_d4407, pn_str("now"), pn_str("fn now() -> float \xe2\x80\x94 Monotonic/epoch seconds.")); pn_dict_set(_d4407, pn_str("args"), pn_str("fn args() -> array \xe2\x80\x94 CLI arguments.")); pn_dict_set(_d4407, pn_str("exit"), pn_str("fn exit(code?: int) -> null")); pn_dict_set(_d4407, pn_str("sqrt"), pn_str("fn sqrt(x: float) -> float")); pn_dict_set(_d4407, pn_str("sin"), pn_str("fn sin(x: float) -> float")); pn_dict_set(_d4407, pn_str("cos"), pn_str("fn cos(x: float) -> float")); pn_dict_set(_d4407, pn_str("tan"), pn_str("fn tan(x: float) -> float")); pn_dict_set(_d4407, pn_str("asin"), pn_str("fn asin(x: float) -> float")); pn_dict_set(_d4407, pn_str("acos"), pn_str("fn acos(x: float) -> float")); pn_dict_set(_d4407, pn_str("atan"), pn_str("fn atan(x: float) -> float")); pn_dict_set(_d4407, pn_str("atan2"), pn_str("fn atan2(y: float, x: float) -> float")); pn_dict_set(_d4407, pn_str("pow"), pn_str("fn pow(x: float, y: float) -> float")); pn_dict_set(_d4407, pn_str("floor"), pn_str("fn floor(x: float) -> int")); pn_dict_set(_d4407, pn_str("ceil"), pn_str("fn ceil(x: float) -> int")); pn_dict_set(_d4407, pn_str("round"), pn_str("fn round(x: float) -> int")); pn_dict_set(_d4407, pn_str("exp"), pn_str("fn exp(x: float) -> float")); pn_dict_set(_d4407, pn_str("log"), pn_str("fn log(x: float) -> float")); pn_dict_set(_d4407, pn_str("webgl_init"), pn_str("fn webgl_init(title: string, width: int, height: int) -> bool \xe2\x80\x94 Initialize WebGL2 canvas & HUD.")); pn_dict_set(_d4407, pn_str("webgl_shader"), pn_str("fn webgl_shader(type: int, src: string) -> int \xe2\x80\x94 Compile GLSL ES 3.00 shader.")); pn_dict_set(_d4407, pn_str("webgl_program"), pn_str("fn webgl_program(vs: int, fs: int) -> int \xe2\x80\x94 Link WebGL2 shader program.")); pn_dict_set(_d4407, pn_str("webgl_use_program"), pn_str("fn webgl_use_program(prog: int) -> null \xe2\x80\x94 Activate program and disable stale attribs.")); pn_dict_set(_d4407, pn_str("webgl_blend_func"), pn_str("fn webgl_blend_func(src: int, dst: int) -> null \xe2\x80\x94 Configure blend factors.")); pn_dict_set(_d4407, pn_str("webgl_depth_mask"), pn_str("fn webgl_depth_mask(enabled: bool) -> null \xe2\x80\x94 Toggle depth buffer writes.")); pn_dict_set(_d4407, pn_str("webgl_buffer_dynamic"), pn_str("fn webgl_buffer_dynamic(data: array) -> int \xe2\x80\x94 Create DYNAMIC_DRAW float buffer.")); pn_dict_set(_d4407, pn_str("webgl_buffer_update"), pn_str("fn webgl_buffer_update(buf: int, data: array) -> null \xe2\x80\x94 Upload updated float data.")); pn_dict_set(_d4407, pn_str("webgl_texture_rgba"), pn_str("fn webgl_texture_rgba(w: int, h: int, pixels: array) -> int \xe2\x80\x94 Upload RGBA8 texture with mipmaps.")); pn_dict_set(_d4407, pn_str("webgl_framebuffer"), pn_str("fn webgl_framebuffer(tex_id: int) -> int \xe2\x80\x94 Create offscreen FBO with depth attachment.")); pn_dict_set(_d4407, pn_str("webgl_bind_framebuffer"), pn_str("fn webgl_bind_framebuffer(fb_id: int) -> null \xe2\x80\x94 Bind FBO (-1 for screen).")); pn_dict_set(_d4407, pn_str("webgl_read_pixel"), pn_str("fn webgl_read_pixel(x: int, y: int) -> array \xe2\x80\x94 Read RGBA pixel bytes.")); pn_dict_set(_d4407, pn_str("webgl_gl_error"), pn_str("fn webgl_gl_error() -> int \xe2\x80\x94 Return current WebGL error code (0 = OK).")); _d4407; }); return _rv; }
  return pn_null();
}

static PVal pf_m15_lsp_fmt_fn_sig(PVal pv_s) {
  PVal pv_ps = pn_list_new();
  PVal pv_j = pn_int(0LL);
  while (pn_truthy(({ PVal _l4408 = pv_j; PVal _r4408 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l4408, _r4408) < 0); }))) {
    PVal pv_p = pn_get(pn_get(pv_s, pn_str("params")), pv_j);
    PVal pv_item = pn_get(pv_p, pn_str("name"));
    if (pn_truthy(({ PVal _l4409 = pn_len(pn_get(pv_p, pn_str("ty"))); PVal _r4409 = pn_int(0LL); pn_bool(pn_cmp(_l4409, _r4409) > 0); }))) {
      pv_item = ({ PVal _l4410 = ({ PVal _l4411 = pv_item; PVal _r4411 = pn_str(": "); pn_add(_l4411, _r4411); }); PVal _r4410 = pn_get(pv_p, pn_str("ty")); pn_add(_l4410, _r4410); });
    }
    (void)(pn_list_push(pv_ps, pv_item));
    pv_j = ({ PVal _l4412 = pv_j; PVal _r4412 = pn_int(1LL); pn_add(_l4412, _r4412); });
  }
  { PVal _rv = ({ PVal _l4413 = ({ PVal _l4414 = ({ PVal _l4415 = ({ PVal _l4416 = ({ PVal _l4417 = pn_str("fn "); PVal _r4417 = pn_get(pv_s, pn_str("name")); pn_add(_l4417, _r4417); }); PVal _r4416 = pn_str("("); pn_add(_l4416, _r4416); }); PVal _r4415 = pn_join(pv_ps, pn_str(", ")); pn_add(_l4415, _r4415); }); PVal _r4414 = pn_str(") -> "); pn_add(_l4414, _r4414); }); PVal _r4413 = pn_get(pv_s, pn_str("ret")); pn_add(_l4413, _r4413); }); return _rv; }
  return pn_null();
}

static PVal pf_m15_lsp_definition(PVal pv_uri, PVal pv_source, PVal pv_line0, PVal pv_col0) {
  PVal pv_word = pf_m15_lsp_word_at(pv_source, pv_line0, pv_col0);
  if (pn_truthy(({ PVal _l4418 = pn_len(pv_word); PVal _r4418 = pn_int(0LL); pn_bool(pn_eq(_l4418, _r4418)); }))) {
    { PVal _rv = pn_null(); return _rv; }
  }
  PVal pv_ctx = pf_m1_make_context(pn_str("<def>"), pv_source);
  PVal pv_prog = pf_m4_parse(pv_ctx, pf_m2_tokenize(pv_ctx));
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4419 = pv_i; PVal _r4419 = pn_len(pv_stmts); pn_bool(pn_cmp(_l4419, _r4419) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    PVal pv_k = pn_get(pv_s, pn_str("k"));
    if (pn_truthy(({ PVal _a4420 = ({ PVal _o4421 = ({ PVal _o4422 = ({ PVal _l4423 = pv_k; PVal _r4423 = pn_str("Fn"); pn_bool(pn_eq(_l4423, _r4423)); }); pn_truthy(_o4422) ? _o4422 : (({ PVal _l4424 = pv_k; PVal _r4424 = pn_str("Struct"); pn_bool(pn_eq(_l4424, _r4424)); })); }); pn_truthy(_o4421) ? _o4421 : (({ PVal _l4425 = pv_k; PVal _r4425 = pn_str("Let"); pn_bool(pn_eq(_l4425, _r4425)); })); }); pn_truthy(_a4420) ? (({ PVal _l4426 = pn_get(pv_s, pn_str("name")); PVal _r4426 = pv_word; pn_bool(pn_eq(_l4426, _r4426)); })) : _a4420; }))) {
      PVal pv_dl = pn_int(0LL);
      if (pn_truthy(({ PVal _a4427 = pn_dict_has(pv_s, pn_str("line")); pn_truthy(_a4427) ? (({ PVal _l4428 = pn_get(pv_s, pn_str("line")); PVal _r4428 = pn_int(0LL); pn_bool(pn_cmp(_l4428, _r4428) > 0); })) : _a4427; }))) {
        pv_dl = ({ PVal _l4429 = pn_get(pv_s, pn_str("line")); PVal _r4429 = pn_int(1LL); pn_sub(_l4429, _r4429); });
      }
      { PVal _rv = ({ PVal _d4430 = pn_dict_new(); pn_dict_set(_d4430, pn_str("uri"), pv_uri); pn_dict_set(_d4430, pn_str("range"), ({ PVal _d4431 = pn_dict_new(); pn_dict_set(_d4431, pn_str("start"), ({ PVal _d4432 = pn_dict_new(); pn_dict_set(_d4432, pn_str("line"), pv_dl); pn_dict_set(_d4432, pn_str("character"), pn_int(0LL)); _d4432; })); pn_dict_set(_d4431, pn_str("end"), ({ PVal _d4433 = pn_dict_new(); pn_dict_set(_d4433, pn_str("line"), pv_dl); pn_dict_set(_d4433, pn_str("character"), pn_len(pv_word)); _d4433; })); _d4431; })); _d4430; }); return _rv; }
    }
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_m15_lsp_hover(PVal pv_source, PVal pv_line0, PVal pv_col0) {
  PVal pv_word = pf_m15_lsp_word_at(pv_source, pv_line0, pv_col0);
  if (pn_truthy(({ PVal _l4434 = pn_len(pv_word); PVal _r4434 = pn_int(0LL); pn_bool(pn_eq(_l4434, _r4434)); }))) {
    { PVal _rv = pn_null(); return _rv; }
  }
  PVal pv_docs = pf_m15_lsp_builtin_docs();
  if (pn_truthy(pn_dict_has(pv_docs, pv_word))) {
    { PVal _rv = ({ PVal _d4435 = pn_dict_new(); pn_dict_set(_d4435, pn_str("contents"), ({ PVal _d4436 = pn_dict_new(); pn_dict_set(_d4436, pn_str("kind"), pn_str("markdown")); pn_dict_set(_d4436, pn_str("value"), ({ PVal _l4437 = ({ PVal _l4438 = pn_str("```pano\n"); PVal _r4438 = pn_get(pv_docs, pv_word); pn_add(_l4438, _r4438); }); PVal _r4437 = pn_str("\n```"); pn_add(_l4437, _r4437); })); _d4436; })); _d4435; }); return _rv; }
  }
  PVal pv_ctx = pf_m1_make_context(pn_str("<hover>"), pv_source);
  PVal pv_toks = pf_m2_tokenize(pv_ctx);
  PVal pv_prog = pf_m4_parse(pv_ctx, pv_toks);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4439 = pv_i; PVal _r4439 = pn_len(pv_stmts); pn_bool(pn_cmp(_l4439, _r4439) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _a4440 = ({ PVal _l4441 = pn_get(pv_s, pn_str("k")); PVal _r4441 = pn_str("Fn"); pn_bool(pn_eq(_l4441, _r4441)); }); pn_truthy(_a4440) ? (({ PVal _l4442 = pn_get(pv_s, pn_str("name")); PVal _r4442 = pv_word; pn_bool(pn_eq(_l4442, _r4442)); })) : _a4440; }))) {
      PVal pv_sig = pf_m15_lsp_fmt_fn_sig(pv_s);
      { PVal _rv = ({ PVal _d4443 = pn_dict_new(); pn_dict_set(_d4443, pn_str("contents"), ({ PVal _d4444 = pn_dict_new(); pn_dict_set(_d4444, pn_str("kind"), pn_str("markdown")); pn_dict_set(_d4444, pn_str("value"), ({ PVal _l4445 = ({ PVal _l4446 = pn_str("```pano\n"); PVal _r4446 = pv_sig; pn_add(_l4446, _r4446); }); PVal _r4445 = pn_str("\n```"); pn_add(_l4445, _r4445); })); _d4444; })); _d4443; }); return _rv; }
    }
    if (pn_truthy(({ PVal _a4447 = ({ PVal _l4448 = pn_get(pv_s, pn_str("k")); PVal _r4448 = pn_str("Struct"); pn_bool(pn_eq(_l4448, _r4448)); }); pn_truthy(_a4447) ? (({ PVal _l4449 = pn_get(pv_s, pn_str("name")); PVal _r4449 = pv_word; pn_bool(pn_eq(_l4449, _r4449)); })) : _a4447; }))) {
      PVal pv_sig = ({ PVal _l4450 = ({ PVal _l4451 = ({ PVal _l4452 = ({ PVal _l4453 = pn_str("struct "); PVal _r4453 = pn_get(pv_s, pn_str("name")); pn_add(_l4453, _r4453); }); PVal _r4452 = pn_str(" ("); pn_add(_l4452, _r4452); }); PVal _r4451 = pn_to_str(pn_len(pn_get(pv_s, pn_str("fields")))); pn_add(_l4451, _r4451); }); PVal _r4450 = pn_str(" fields)"); pn_add(_l4450, _r4450); });
      { PVal _rv = ({ PVal _d4454 = pn_dict_new(); pn_dict_set(_d4454, pn_str("contents"), ({ PVal _d4455 = pn_dict_new(); pn_dict_set(_d4455, pn_str("kind"), pn_str("markdown")); pn_dict_set(_d4455, pn_str("value"), ({ PVal _l4456 = ({ PVal _l4457 = pn_str("```pano\n"); PVal _r4457 = pv_sig; pn_add(_l4457, _r4457); }); PVal _r4456 = pn_str("\n```"); pn_add(_l4456, _r4456); })); _d4455; })); _d4454; }); return _rv; }
    }
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_m15_lsp_completions(PVal pv_source) {
  PVal pv_items = pn_list_new();
  PVal pv_kws = ({ PVal _l4458 = pn_list_new(); pn_list_push(_l4458, pn_str("fn")); pn_list_push(_l4458, pn_str("let")); pn_list_push(_l4458, pn_str("var")); pn_list_push(_l4458, pn_str("const")); pn_list_push(_l4458, pn_str("return")); pn_list_push(_l4458, pn_str("if")); pn_list_push(_l4458, pn_str("else")); pn_list_push(_l4458, pn_str("while")); pn_list_push(_l4458, pn_str("for")); pn_list_push(_l4458, pn_str("in")); pn_list_push(_l4458, pn_str("break")); pn_list_push(_l4458, pn_str("continue")); pn_list_push(_l4458, pn_str("import")); pn_list_push(_l4458, pn_str("export")); pn_list_push(_l4458, pn_str("from")); pn_list_push(_l4458, pn_str("struct")); pn_list_push(_l4458, pn_str("try")); pn_list_push(_l4458, pn_str("catch")); pn_list_push(_l4458, pn_str("throw")); pn_list_push(_l4458, pn_str("and")); pn_list_push(_l4458, pn_str("or")); pn_list_push(_l4458, pn_str("not")); pn_list_push(_l4458, pn_str("div")); pn_list_push(_l4458, pn_str("true")); pn_list_push(_l4458, pn_str("false")); pn_list_push(_l4458, pn_str("null")); _l4458; });
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4459 = pv_i; PVal _r4459 = pn_len(pv_kws); pn_bool(pn_cmp(_l4459, _r4459) < 0); }))) {
    (void)(pn_list_push(pv_items, ({ PVal _d4460 = pn_dict_new(); pn_dict_set(_d4460, pn_str("label"), pn_get(pv_kws, pv_i)); pn_dict_set(_d4460, pn_str("kind"), pn_int(14LL)); _d4460; })));
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  PVal pv_docs = pf_m15_lsp_builtin_docs();
  { PVal _it4461 = pn_iter_keys(pv_docs); for (int64_t _i4461 = 0; _i4461 < _it4461.u.l->len; _i4461++) { PVal pv_b = _it4461.u.l->items[_i4461];
    (void)(pn_list_push(pv_items, ({ PVal _d4462 = pn_dict_new(); pn_dict_set(_d4462, pn_str("label"), pv_b); pn_dict_set(_d4462, pn_str("kind"), pn_int(3LL)); pn_dict_set(_d4462, pn_str("detail"), pn_get(pv_docs, pv_b)); _d4462; })));
  } }
  PVal pv_ctx = pf_m1_make_context(pn_str("<complete>"), pv_source);
  PVal pv_toks = pf_m2_tokenize(pv_ctx);
  PVal pv_prog = pf_m4_parse(pv_ctx, pv_toks);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_j = pn_int(0LL);
  while (pn_truthy(({ PVal _l4463 = pv_j; PVal _r4463 = pn_len(pv_stmts); pn_bool(pn_cmp(_l4463, _r4463) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_j);
    if (pn_truthy(({ PVal _l4464 = pn_get(pv_s, pn_str("k")); PVal _r4464 = pn_str("Fn"); pn_bool(pn_eq(_l4464, _r4464)); }))) {
      (void)(pn_list_push(pv_items, ({ PVal _d4465 = pn_dict_new(); pn_dict_set(_d4465, pn_str("label"), pn_get(pv_s, pn_str("name"))); pn_dict_set(_d4465, pn_str("kind"), pn_int(3LL)); pn_dict_set(_d4465, pn_str("detail"), ({ PVal _l4466 = pn_str("-> "); PVal _r4466 = pn_get(pv_s, pn_str("ret")); pn_add(_l4466, _r4466); })); _d4465; })));
    } else {
      if (pn_truthy(({ PVal _l4467 = pn_get(pv_s, pn_str("k")); PVal _r4467 = pn_str("Struct"); pn_bool(pn_eq(_l4467, _r4467)); }))) {
        (void)(pn_list_push(pv_items, ({ PVal _d4468 = pn_dict_new(); pn_dict_set(_d4468, pn_str("label"), pn_get(pv_s, pn_str("name"))); pn_dict_set(_d4468, pn_str("kind"), pn_int(22LL)); _d4468; })));
      } else {
        if (pn_truthy(({ PVal _l4469 = pn_get(pv_s, pn_str("k")); PVal _r4469 = pn_str("Let"); pn_bool(pn_eq(_l4469, _r4469)); }))) {
          (void)(pn_list_push(pv_items, ({ PVal _d4470 = pn_dict_new(); pn_dict_set(_d4470, pn_str("label"), pn_get(pv_s, pn_str("name"))); pn_dict_set(_d4470, pn_str("kind"), pn_int(6LL)); _d4470; })));
        }
      }
    }
    pv_j = pn_add(pv_j, pn_int(1LL));
  }
  { PVal _rv = pv_items; return _rv; }
  return pn_null();
}

static PVal pf_m15_lsp_symbols(PVal pv_source) {
  PVal pv_syms = pn_list_new();
  PVal pv_ctx = pf_m1_make_context(pn_str("<symbols>"), pv_source);
  PVal pv_toks = pf_m2_tokenize(pv_ctx);
  PVal pv_prog = pf_m4_parse(pv_ctx, pv_toks);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4471 = pv_i; PVal _r4471 = pn_len(pv_stmts); pn_bool(pn_cmp(_l4471, _r4471) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    PVal pv_k = pn_get(pv_s, pn_str("k"));
    if (pn_truthy(({ PVal _o4472 = ({ PVal _o4473 = ({ PVal _l4474 = pv_k; PVal _r4474 = pn_str("Fn"); pn_bool(pn_eq(_l4474, _r4474)); }); pn_truthy(_o4473) ? _o4473 : (({ PVal _l4475 = pv_k; PVal _r4475 = pn_str("Struct"); pn_bool(pn_eq(_l4475, _r4475)); })); }); pn_truthy(_o4472) ? _o4472 : (({ PVal _l4476 = pv_k; PVal _r4476 = pn_str("Let"); pn_bool(pn_eq(_l4476, _r4476)); })); }))) {
      PVal pv_line0 = pn_int(0LL);
      if (pn_truthy(({ PVal _a4477 = pn_dict_has(pv_s, pn_str("line")); pn_truthy(_a4477) ? (({ PVal _l4478 = pn_get(pv_s, pn_str("line")); PVal _r4478 = pn_int(0LL); pn_bool(pn_cmp(_l4478, _r4478) > 0); })) : _a4477; }))) {
        pv_line0 = ({ PVal _l4479 = pn_get(pv_s, pn_str("line")); PVal _r4479 = pn_int(1LL); pn_sub(_l4479, _r4479); });
      }
      PVal pv_skind = pn_int(12LL);
      if (pn_truthy(({ PVal _l4480 = pv_k; PVal _r4480 = pn_str("Struct"); pn_bool(pn_eq(_l4480, _r4480)); }))) {
        pv_skind = pn_int(23LL);
      } else {
        if (pn_truthy(({ PVal _l4481 = pv_k; PVal _r4481 = pn_str("Let"); pn_bool(pn_eq(_l4481, _r4481)); }))) {
          pv_skind = pn_int(13LL);
        }
      }
      (void)(pn_list_push(pv_syms, ({ PVal _d4482 = pn_dict_new(); pn_dict_set(_d4482, pn_str("name"), pn_get(pv_s, pn_str("name"))); pn_dict_set(_d4482, pn_str("kind"), pv_skind); pn_dict_set(_d4482, pn_str("range"), ({ PVal _d4483 = pn_dict_new(); pn_dict_set(_d4483, pn_str("start"), ({ PVal _d4484 = pn_dict_new(); pn_dict_set(_d4484, pn_str("line"), pv_line0); pn_dict_set(_d4484, pn_str("character"), pn_int(0LL)); _d4484; })); pn_dict_set(_d4483, pn_str("end"), ({ PVal _d4485 = pn_dict_new(); pn_dict_set(_d4485, pn_str("line"), pv_line0); pn_dict_set(_d4485, pn_str("character"), pn_int(1LL)); _d4485; })); _d4483; })); pn_dict_set(_d4482, pn_str("selectionRange"), ({ PVal _d4486 = pn_dict_new(); pn_dict_set(_d4486, pn_str("start"), ({ PVal _d4487 = pn_dict_new(); pn_dict_set(_d4487, pn_str("line"), pv_line0); pn_dict_set(_d4487, pn_str("character"), pn_int(0LL)); _d4487; })); pn_dict_set(_d4486, pn_str("end"), ({ PVal _d4488 = pn_dict_new(); pn_dict_set(_d4488, pn_str("line"), pv_line0); pn_dict_set(_d4488, pn_str("character"), pn_int(1LL)); _d4488; })); _d4486; })); _d4482; })));
    }
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  { PVal _rv = pv_syms; return _rv; }
  return pn_null();
}

static PVal pf_m15_lsp_read_message(void) {
  while (pn_truthy(pn_bool(1))) {
    PVal pv_line = pn_stdin_line();
    if (pn_truthy(({ PVal _l4489 = pv_line; PVal _r4489 = pn_null(); pn_bool(pn_eq(_l4489, _r4489)); }))) {
      { PVal _rv = pn_null(); return _rv; }
    }
    PVal pv_tr = pn_trim(pv_line);
    if (pn_truthy(({ PVal _l4490 = pn_len(pv_tr); PVal _r4490 = pn_int(0LL); pn_bool(pn_eq(_l4490, _r4490)); }))) {
      continue;
    }
    if (pn_truthy(pn_starts_with(pv_tr, pn_str("Content-Length:")))) {
      PVal pv_cl_str = pn_trim(pn_substring(pv_tr, pn_int(15LL), pn_len(pv_tr)));
      PVal pv_cl = pn_to_int(pv_cl_str);
      while (pn_truthy(pn_bool(1))) {
        PVal pv_hdr = pn_stdin_line();
        if (pn_truthy(({ PVal _l4491 = pv_hdr; PVal _r4491 = pn_null(); pn_bool(pn_eq(_l4491, _r4491)); }))) {
          { PVal _rv = pn_null(); return _rv; }
        }
        if (pn_truthy(({ PVal _l4492 = pn_len(pn_trim(pv_hdr)); PVal _r4492 = pn_int(0LL); pn_bool(pn_eq(_l4492, _r4492)); }))) {
          break;
        }
      }
      PVal pv_body = pn_stdin_bytes(pv_cl);
      { PVal _rv = ({ PVal _d4493 = pn_dict_new(); pn_dict_set(_d4493, pn_str("body"), pv_body); pn_dict_set(_d4493, pn_str("framed"), pn_bool(1)); _d4493; }); return _rv; }
    }
    { PVal _rv = ({ PVal _d4494 = pn_dict_new(); pn_dict_set(_d4494, pn_str("body"), pv_tr); pn_dict_set(_d4494, pn_str("framed"), pn_bool(0)); _d4494; }); return _rv; }
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_m15_run_lsp_server(PVal pv_version) {
  PVal pv_docs = pn_dict_new();
  PVal pv_shutdown_seen = pn_bool(0);
  while (pn_truthy(pn_bool(1))) {
    PVal pv_msg = pf_m15_lsp_read_message();
    if (pn_truthy(({ PVal _l4495 = pv_msg; PVal _r4495 = pn_null(); pn_bool(pn_eq(_l4495, _r4495)); }))) {
      break;
    }
    PVal pv_framed = pn_get(pv_msg, pn_str("framed"));
    PVal pv_req = pn_null();
    { jmp_buf _jb4496; pn_try_stack[pn_try_top++] = &_jb4496; if (setjmp(_jb4496) == 0) {
      pv_req = pf_m14_mj_parse(pn_get(pv_msg, pn_str("body")));
      pn_try_top--;
    } else {
      PVal pv_e = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;
      (void)(pf_m15_lsp_error(pn_null(), pn_neg(pn_int(32700LL)), pn_str("parse error"), pv_framed));
      continue;
    } }
    if (pn_truthy(({ PVal _o4497 = ({ PVal _l4498 = pn_type_of(pv_req); PVal _r4498 = pn_str("dict"); pn_bool(!pn_eq(_l4498, _r4498)); }); pn_truthy(_o4497) ? _o4497 : (pn_bool(!pn_truthy(pn_dict_has(pv_req, pn_str("method"))))); }))) {
      (void)(pf_m15_lsp_error(pn_null(), pn_neg(pn_int(32600LL)), pn_str("invalid request"), pv_framed));
      continue;
    }
    PVal pv_method = pn_get(pv_req, pn_str("method"));
    PVal pv_id = pn_null();
    PVal pv_has_id = pn_dict_has(pv_req, pn_str("id"));
    if (pn_truthy(pv_has_id)) {
      pv_id = pn_get(pv_req, pn_str("id"));
    }
    if (pn_truthy(({ PVal _l4499 = pv_method; PVal _r4499 = pn_str("initialize"); pn_bool(pn_eq(_l4499, _r4499)); }))) {
      (void)(pf_m15_lsp_reply(pv_id, ({ PVal _d4500 = pn_dict_new(); pn_dict_set(_d4500, pn_str("capabilities"), ({ PVal _d4501 = pn_dict_new(); pn_dict_set(_d4501, pn_str("textDocumentSync"), pn_int(1LL)); pn_dict_set(_d4501, pn_str("hoverProvider"), pn_bool(1)); pn_dict_set(_d4501, pn_str("definitionProvider"), pn_bool(1)); pn_dict_set(_d4501, pn_str("completionProvider"), ({ PVal _d4502 = pn_dict_new(); pn_dict_set(_d4502, pn_str("triggerCharacters"), ({ PVal _l4503 = pn_list_new(); pn_list_push(_l4503, pn_str(".")); pn_list_push(_l4503, pn_str(":")); _l4503; })); _d4502; })); pn_dict_set(_d4501, pn_str("documentFormattingProvider"), pn_bool(1)); pn_dict_set(_d4501, pn_str("documentSymbolProvider"), pn_bool(1)); _d4501; })); pn_dict_set(_d4500, pn_str("serverInfo"), ({ PVal _d4504 = pn_dict_new(); pn_dict_set(_d4504, pn_str("name"), pn_str("pano-lsp")); pn_dict_set(_d4504, pn_str("version"), pv_version); _d4504; })); _d4500; }), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4505 = pv_method; PVal _r4505 = pn_str("initialized"); pn_bool(pn_eq(_l4505, _r4505)); }))) {
      continue;
    }
    if (pn_truthy(({ PVal _l4506 = pv_method; PVal _r4506 = pn_str("shutdown"); pn_bool(pn_eq(_l4506, _r4506)); }))) {
      pv_shutdown_seen = pn_bool(1);
      (void)(pf_m15_lsp_reply(pv_id, pn_null(), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4507 = pv_method; PVal _r4507 = pn_str("exit"); pn_bool(pn_eq(_l4507, _r4507)); }))) {
      if (pn_truthy(pv_shutdown_seen)) {
        (void)(pn_exit(pn_int(0LL)));
      }
      (void)(pn_exit(pn_int(1LL)));
    }
    if (pn_truthy(({ PVal _o4508 = pn_bool(!pn_truthy(pn_dict_has(pv_req, pn_str("params")))); pn_truthy(_o4508) ? _o4508 : (({ PVal _l4509 = pn_type_of(pn_get(pv_req, pn_str("params"))); PVal _r4509 = pn_str("dict"); pn_bool(!pn_eq(_l4509, _r4509)); })); }))) {
      if (pn_truthy(pv_has_id)) {
        (void)(pf_m15_lsp_error(pv_id, pn_neg(pn_int(32602LL)), pn_str("missing params"), pv_framed));
      }
      continue;
    }
    PVal pv_params = pn_get(pv_req, pn_str("params"));
    if (pn_truthy(({ PVal _l4510 = pv_method; PVal _r4510 = pn_str("textDocument/didOpen"); pn_bool(pn_eq(_l4510, _r4510)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_text = pn_get(pv_td, pn_str("text"));
      pn_set(pv_docs, pv_uri, pv_text);
      (void)(pf_m6_chk_invalidate_cache(pf_m15_lsp_uri_to_path(pv_uri)));
      (void)(pf_m15_lsp_publish_diagnostics(pv_uri, pv_text, pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4511 = pv_method; PVal _r4511 = pn_str("textDocument/didChange"); pn_bool(pn_eq(_l4511, _r4511)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_changes = pn_get(pv_params, pn_str("contentChanges"));
      if (pn_truthy(({ PVal _l4512 = pn_len(pv_changes); PVal _r4512 = pn_int(0LL); pn_bool(pn_cmp(_l4512, _r4512) > 0); }))) {
        PVal pv_text = pn_get(pn_get(pv_changes, pn_int(0LL)), pn_str("text"));
        pn_set(pv_docs, pv_uri, pv_text);
        (void)(pf_m6_chk_invalidate_cache(pf_m15_lsp_uri_to_path(pv_uri)));
        (void)(pf_m15_lsp_publish_diagnostics(pv_uri, pv_text, pv_framed));
      }
      continue;
    }
    if (pn_truthy(({ PVal _l4513 = pv_method; PVal _r4513 = pn_str("textDocument/didClose"); pn_bool(pn_eq(_l4513, _r4513)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      pn_set(pv_docs, pv_uri, pn_str(""));
      (void)(pf_m6_chk_invalidate_cache(pf_m15_lsp_uri_to_path(pv_uri)));
      (void)(pf_m15_lsp_send(({ PVal _d4514 = pn_dict_new(); pn_dict_set(_d4514, pn_str("jsonrpc"), pn_str("2.0")); pn_dict_set(_d4514, pn_str("method"), pn_str("textDocument/publishDiagnostics")); pn_dict_set(_d4514, pn_str("params"), ({ PVal _d4515 = pn_dict_new(); pn_dict_set(_d4515, pn_str("uri"), pv_uri); pn_dict_set(_d4515, pn_str("diagnostics"), pn_list_new()); _d4515; })); _d4514; }), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4516 = pv_method; PVal _r4516 = pn_str("textDocument/hover"); pn_bool(pn_eq(_l4516, _r4516)); }))) {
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
    if (pn_truthy(({ PVal _l4517 = pv_method; PVal _r4517 = pn_str("textDocument/definition"); pn_bool(pn_eq(_l4517, _r4517)); }))) {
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
    if (pn_truthy(({ PVal _l4518 = pv_method; PVal _r4518 = pn_str("textDocument/completion"); pn_bool(pn_eq(_l4518, _r4518)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_src = pn_str("");
      if (pn_truthy(pn_dict_has(pv_docs, pv_uri))) {
        pv_src = pn_get(pv_docs, pv_uri);
      }
      (void)(pf_m15_lsp_reply(pv_id, pf_m15_lsp_completions(pv_src), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4519 = pv_method; PVal _r4519 = pn_str("textDocument/formatting"); pn_bool(pn_eq(_l4519, _r4519)); }))) {
      PVal pv_td = pn_get(pv_params, pn_str("textDocument"));
      PVal pv_uri = pn_get(pv_td, pn_str("uri"));
      PVal pv_src = pn_str("");
      if (pn_truthy(pn_dict_has(pv_docs, pv_uri))) {
        pv_src = pn_get(pv_docs, pv_uri);
      }
      PVal pv_formatted = pf_m13_format_source(pv_src);
      PVal pv_lines = pn_split(pv_src, pn_str("\n"));
      PVal pv_last_line = pn_len(pv_lines);
      if (pn_truthy(({ PVal _l4520 = pv_last_line; PVal _r4520 = pn_int(0LL); pn_bool(pn_cmp(_l4520, _r4520) > 0); }))) {
        pv_last_line = ({ PVal _l4521 = pv_last_line; PVal _r4521 = pn_int(1LL); pn_sub(_l4521, _r4521); });
      }
      (void)(pf_m15_lsp_reply(pv_id, ({ PVal _l4522 = pn_list_new(); pn_list_push(_l4522, ({ PVal _d4523 = pn_dict_new(); pn_dict_set(_d4523, pn_str("range"), ({ PVal _d4524 = pn_dict_new(); pn_dict_set(_d4524, pn_str("start"), ({ PVal _d4525 = pn_dict_new(); pn_dict_set(_d4525, pn_str("line"), pn_int(0LL)); pn_dict_set(_d4525, pn_str("character"), pn_int(0LL)); _d4525; })); pn_dict_set(_d4524, pn_str("end"), ({ PVal _d4526 = pn_dict_new(); pn_dict_set(_d4526, pn_str("line"), ({ PVal _l4527 = pv_last_line; PVal _r4527 = pn_int(1LL); pn_add(_l4527, _r4527); })); pn_dict_set(_d4526, pn_str("character"), pn_int(0LL)); _d4526; })); _d4524; })); pn_dict_set(_d4523, pn_str("newText"), pv_formatted); _d4523; })); _l4522; }), pv_framed));
      continue;
    }
    if (pn_truthy(({ PVal _l4528 = pv_method; PVal _r4528 = pn_str("textDocument/documentSymbol"); pn_bool(pn_eq(_l4528, _r4528)); }))) {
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
      (void)(pf_m15_lsp_error(pv_id, pn_neg(pn_int(32601LL)), ({ PVal _l4529 = pn_str("method not found: "); PVal _r4529 = pn_to_str(pv_method); pn_add(_l4529, _r4529); }), pv_framed));
    }
  }
  return pn_null();
}

static PVal pf_m17_u32(PVal pv_x) {
  { PVal _rv = pn_bit_and(pv_x, pv_SHA_MASK); return _rv; }
  return pn_null();
}

static PVal pf_m17_rotr32(PVal pv_x, PVal pv_n) {
  PVal pv_v = pf_m17_u32(pv_x);
  { PVal _rv = pf_m17_u32(pn_bit_or(pn_bit_shr(pv_v, pv_n), pn_bit_shl(pv_v, ({ PVal _l4530 = pn_int(32LL); PVal _r4530 = pv_n; pn_sub(_l4530, _r4530); })))); return _rv; }
  return pn_null();
}

static PVal pf_m17_sha256_bytes(PVal pv_input_bytes) {
  PVal pv_data = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4531 = pv_i; PVal _r4531 = pn_len(pv_input_bytes); pn_bool(pn_cmp(_l4531, _r4531) < 0); }))) {
    (void)(pn_list_push(pv_data, pn_bit_and(pn_get(pv_input_bytes, pv_i), pn_int(255LL))));
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  PVal pv_bit_len = ({ PVal _l4532 = pn_len(pv_data); PVal _r4532 = pn_int(8LL); pn_mul(_l4532, _r4532); });
  (void)(pn_list_push(pv_data, pn_int(128LL)));
  while (pn_truthy(({ PVal _l4533 = ({ PVal _l4534 = pn_len(pv_data); PVal _r4534 = pn_int(64LL); pn_mod(_l4534, _r4534); }); PVal _r4533 = pn_int(56LL); pn_bool(!pn_eq(_l4533, _r4533)); }))) {
    (void)(pn_list_push(pv_data, pn_int(0LL)));
  }
  PVal pv_bi = pn_int(7LL);
  while (pn_truthy(({ PVal _l4535 = pv_bi; PVal _r4535 = pn_int(0LL); pn_bool(pn_cmp(_l4535, _r4535) >= 0); }))) {
    (void)(pn_list_push(pv_data, pn_bit_and(pn_bit_shr(pv_bit_len, ({ PVal _l4536 = pv_bi; PVal _r4536 = pn_int(8LL); pn_mul(_l4536, _r4536); })), pn_int(255LL))));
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
  while (pn_truthy(({ PVal _l4537 = pv_off; PVal _r4537 = pn_len(pv_data); pn_bool(pn_cmp(_l4537, _r4537) < 0); }))) {
    PVal pv_w = pn_list_new();
    PVal pv_wi = pn_int(0LL);
    while (pn_truthy(({ PVal _l4538 = pv_wi; PVal _r4538 = pn_int(16LL); pn_bool(pn_cmp(_l4538, _r4538) < 0); }))) {
      PVal pv_p = ({ PVal _l4539 = pv_off; PVal _r4539 = ({ PVal _l4540 = pv_wi; PVal _r4540 = pn_int(4LL); pn_mul(_l4540, _r4540); }); pn_add(_l4539, _r4539); });
      PVal pv_word = pn_bit_or(pn_bit_or(pn_bit_shl(pn_get(pv_data, pv_p), pn_int(24LL)), pn_bit_shl(pn_get(pv_data, ({ PVal _l4541 = pv_p; PVal _r4541 = pn_int(1LL); pn_add(_l4541, _r4541); })), pn_int(16LL))), pn_bit_or(pn_bit_shl(pn_get(pv_data, ({ PVal _l4542 = pv_p; PVal _r4542 = pn_int(2LL); pn_add(_l4542, _r4542); })), pn_int(8LL)), pn_get(pv_data, ({ PVal _l4543 = pv_p; PVal _r4543 = pn_int(3LL); pn_add(_l4543, _r4543); }))));
      (void)(pn_list_push(pv_w, pf_m17_u32(pv_word)));
      pv_wi = pn_add(pv_wi, pn_int(1LL));
    }
    while (pn_truthy(({ PVal _l4544 = pv_wi; PVal _r4544 = pn_int(64LL); pn_bool(pn_cmp(_l4544, _r4544) < 0); }))) {
      PVal pv_s0 = pn_bit_xor(pn_bit_xor(pf_m17_rotr32(pn_get(pv_w, ({ PVal _l4545 = pv_wi; PVal _r4545 = pn_int(15LL); pn_sub(_l4545, _r4545); })), pn_int(7LL)), pf_m17_rotr32(pn_get(pv_w, ({ PVal _l4546 = pv_wi; PVal _r4546 = pn_int(15LL); pn_sub(_l4546, _r4546); })), pn_int(18LL))), pn_bit_shr(pn_get(pv_w, ({ PVal _l4547 = pv_wi; PVal _r4547 = pn_int(15LL); pn_sub(_l4547, _r4547); })), pn_int(3LL)));
      PVal pv_s1 = pn_bit_xor(pn_bit_xor(pf_m17_rotr32(pn_get(pv_w, ({ PVal _l4548 = pv_wi; PVal _r4548 = pn_int(2LL); pn_sub(_l4548, _r4548); })), pn_int(17LL)), pf_m17_rotr32(pn_get(pv_w, ({ PVal _l4549 = pv_wi; PVal _r4549 = pn_int(2LL); pn_sub(_l4549, _r4549); })), pn_int(19LL))), pn_bit_shr(pn_get(pv_w, ({ PVal _l4550 = pv_wi; PVal _r4550 = pn_int(2LL); pn_sub(_l4550, _r4550); })), pn_int(10LL)));
      (void)(pn_list_push(pv_w, pf_m17_u32(({ PVal _l4551 = ({ PVal _l4552 = ({ PVal _l4553 = pn_get(pv_w, ({ PVal _l4554 = pv_wi; PVal _r4554 = pn_int(16LL); pn_sub(_l4554, _r4554); })); PVal _r4553 = pv_s0; pn_add(_l4553, _r4553); }); PVal _r4552 = pn_get(pv_w, ({ PVal _l4555 = pv_wi; PVal _r4555 = pn_int(7LL); pn_sub(_l4555, _r4555); })); pn_add(_l4552, _r4552); }); PVal _r4551 = pv_s1; pn_add(_l4551, _r4551); }))));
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
    while (pn_truthy(({ PVal _l4556 = pv_r; PVal _r4556 = pn_int(64LL); pn_bool(pn_cmp(_l4556, _r4556) < 0); }))) {
      PVal pv_S1 = pn_bit_xor(pn_bit_xor(pf_m17_rotr32(pv_e, pn_int(6LL)), pf_m17_rotr32(pv_e, pn_int(11LL))), pf_m17_rotr32(pv_e, pn_int(25LL)));
      PVal pv_ch = pn_bit_xor(pn_bit_and(pv_e, pv_f), pn_bit_and(pf_m17_u32(pn_bit_not(pv_e)), pv_g));
      PVal pv_t1 = pf_m17_u32(({ PVal _l4557 = ({ PVal _l4558 = ({ PVal _l4559 = ({ PVal _l4560 = pv_h; PVal _r4560 = pv_S1; pn_add(_l4560, _r4560); }); PVal _r4559 = pv_ch; pn_add(_l4559, _r4559); }); PVal _r4558 = pn_get(pv_SHA_K, pv_r); pn_add(_l4558, _r4558); }); PVal _r4557 = pn_get(pv_w, pv_r); pn_add(_l4557, _r4557); }));
      PVal pv_S0 = pn_bit_xor(pn_bit_xor(pf_m17_rotr32(pv_a, pn_int(2LL)), pf_m17_rotr32(pv_a, pn_int(13LL))), pf_m17_rotr32(pv_a, pn_int(22LL)));
      PVal pv_maj = pn_bit_xor(pn_bit_xor(pn_bit_and(pv_a, pv_b), pn_bit_and(pv_a, pv_c)), pn_bit_and(pv_b, pv_c));
      PVal pv_t2 = pf_m17_u32(({ PVal _l4561 = pv_S0; PVal _r4561 = pv_maj; pn_add(_l4561, _r4561); }));
      pv_h = pv_g;
      pv_g = pv_f;
      pv_f = pv_e;
      pv_e = pf_m17_u32(({ PVal _l4562 = pv_d; PVal _r4562 = pv_t1; pn_add(_l4562, _r4562); }));
      pv_d = pv_c;
      pv_c = pv_b;
      pv_b = pv_a;
      pv_a = pf_m17_u32(({ PVal _l4563 = pv_t1; PVal _r4563 = pv_t2; pn_add(_l4563, _r4563); }));
      pv_r = pn_add(pv_r, pn_int(1LL));
    }
    pv_h0 = pf_m17_u32(({ PVal _l4564 = pv_h0; PVal _r4564 = pv_a; pn_add(_l4564, _r4564); }));
    pv_h1 = pf_m17_u32(({ PVal _l4565 = pv_h1; PVal _r4565 = pv_b; pn_add(_l4565, _r4565); }));
    pv_h2 = pf_m17_u32(({ PVal _l4566 = pv_h2; PVal _r4566 = pv_c; pn_add(_l4566, _r4566); }));
    pv_h3 = pf_m17_u32(({ PVal _l4567 = pv_h3; PVal _r4567 = pv_d; pn_add(_l4567, _r4567); }));
    pv_h4 = pf_m17_u32(({ PVal _l4568 = pv_h4; PVal _r4568 = pv_e; pn_add(_l4568, _r4568); }));
    pv_h5 = pf_m17_u32(({ PVal _l4569 = pv_h5; PVal _r4569 = pv_f; pn_add(_l4569, _r4569); }));
    pv_h6 = pf_m17_u32(({ PVal _l4570 = pv_h6; PVal _r4570 = pv_g; pn_add(_l4570, _r4570); }));
    pv_h7 = pf_m17_u32(({ PVal _l4571 = pv_h7; PVal _r4571 = pv_h; pn_add(_l4571, _r4571); }));
    pv_off = pn_add(pv_off, pn_int(64LL));
  }
  PVal pv_words = ({ PVal _l4572 = pn_list_new(); pn_list_push(_l4572, pv_h0); pn_list_push(_l4572, pv_h1); pn_list_push(_l4572, pv_h2); pn_list_push(_l4572, pv_h3); pn_list_push(_l4572, pv_h4); pn_list_push(_l4572, pv_h5); pn_list_push(_l4572, pv_h6); pn_list_push(_l4572, pv_h7); _l4572; });
  PVal pv_out = pn_list_new();
  PVal pv_j = pn_int(0LL);
  while (pn_truthy(({ PVal _l4573 = pv_j; PVal _r4573 = pn_int(8LL); pn_bool(pn_cmp(_l4573, _r4573) < 0); }))) {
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

static PVal pf_m17_bytes_to_hex(PVal pv_bytes) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4574 = pv_i; PVal _r4574 = pn_len(pv_bytes); pn_bool(pn_cmp(_l4574, _r4574) < 0); }))) {
    PVal pv_b = pn_bit_and(pn_get(pv_bytes, pv_i), pn_int(255LL));
    pv_out = ({ PVal _l4575 = ({ PVal _l4576 = pv_out; PVal _r4576 = pn_get(pv_SHA_HEX, pn_bit_shr(pv_b, pn_int(4LL))); pn_add(_l4576, _r4576); }); PVal _r4575 = pn_get(pv_SHA_HEX, pn_bit_and(pv_b, pn_int(15LL))); pn_add(_l4575, _r4575); });
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_m17_sha256_hex(PVal pv_text) {
  { PVal _rv = pf_m17_bytes_to_hex(pf_m17_sha256_bytes(pn_utf8_bytes(pv_text))); return _rv; }
  return pn_null();
}

static PVal pf_m17_hmac_sha256_bytes(PVal pv_key_bytes, PVal pv_msg_bytes) {
  PVal pv_k = pn_list_new();
  if (pn_truthy(({ PVal _l4577 = pn_len(pv_key_bytes); PVal _r4577 = pn_int(64LL); pn_bool(pn_cmp(_l4577, _r4577) > 0); }))) {
    pv_k = pf_m17_sha256_bytes(pv_key_bytes);
  } else {
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l4578 = pv_i; PVal _r4578 = pn_len(pv_key_bytes); pn_bool(pn_cmp(_l4578, _r4578) < 0); }))) {
      (void)(pn_list_push(pv_k, pn_get(pv_key_bytes, pv_i)));
      pv_i = pn_add(pv_i, pn_int(1LL));
    }
  }
  while (pn_truthy(({ PVal _l4579 = pn_len(pv_k); PVal _r4579 = pn_int(64LL); pn_bool(pn_cmp(_l4579, _r4579) < 0); }))) {
    (void)(pn_list_push(pv_k, pn_int(0LL)));
  }
  PVal pv_inner = pn_list_new();
  PVal pv_outer = pn_list_new();
  PVal pv_j = pn_int(0LL);
  while (pn_truthy(({ PVal _l4580 = pv_j; PVal _r4580 = pn_int(64LL); pn_bool(pn_cmp(_l4580, _r4580) < 0); }))) {
    (void)(pn_list_push(pv_inner, pn_bit_xor(pn_get(pv_k, pv_j), pn_int(54LL))));
    (void)(pn_list_push(pv_outer, pn_bit_xor(pn_get(pv_k, pv_j), pn_int(92LL))));
    pv_j = pn_add(pv_j, pn_int(1LL));
  }
  PVal pv_m = pn_int(0LL);
  while (pn_truthy(({ PVal _l4581 = pv_m; PVal _r4581 = pn_len(pv_msg_bytes); pn_bool(pn_cmp(_l4581, _r4581) < 0); }))) {
    (void)(pn_list_push(pv_inner, pn_get(pv_msg_bytes, pv_m)));
    pv_m = pn_add(pv_m, pn_int(1LL));
  }
  PVal pv_ih = pf_m17_sha256_bytes(pv_inner);
  PVal pv_q = pn_int(0LL);
  while (pn_truthy(({ PVal _l4582 = pv_q; PVal _r4582 = pn_len(pv_ih); pn_bool(pn_cmp(_l4582, _r4582) < 0); }))) {
    (void)(pn_list_push(pv_outer, pn_get(pv_ih, pv_q)));
    pv_q = pn_add(pv_q, pn_int(1LL));
  }
  { PVal _rv = pf_m17_sha256_bytes(pv_outer); return _rv; }
  return pn_null();
}

static PVal pf_m17_hmac_sha256_hex(PVal pv_key, PVal pv_message) {
  { PVal _rv = pf_m17_bytes_to_hex(pf_m17_hmac_sha256_bytes(pn_utf8_bytes(pv_key), pn_utf8_bytes(pv_message))); return _rv; }
  return pn_null();
}

static PVal pf_m16_pkc_join(PVal pv_dir, PVal pv_name) {
  if (pn_truthy(({ PVal _o4583 = ({ PVal _l4584 = pv_dir; PVal _r4584 = pn_str("."); pn_bool(pn_eq(_l4584, _r4584)); }); pn_truthy(_o4583) ? _o4583 : (({ PVal _l4585 = pn_len(pv_dir); PVal _r4585 = pn_int(0LL); pn_bool(pn_eq(_l4585, _r4585)); })); }))) {
    { PVal _rv = pv_name; return _rv; }
  }
  if (pn_truthy(pn_ends_with(pv_dir, pn_str("/")))) {
    { PVal _rv = ({ PVal _l4586 = pv_dir; PVal _r4586 = pv_name; pn_add(_l4586, _r4586); }); return _rv; }
  }
  { PVal _rv = ({ PVal _l4587 = ({ PVal _l4588 = pv_dir; PVal _r4588 = pn_str("/"); pn_add(_l4588, _r4588); }); PVal _r4587 = pv_name; pn_add(_l4587, _r4587); }); return _rv; }
  return pn_null();
}

static PVal pf_m16_pkc_sort_strings(PVal pv_items) {
  PVal pv_out = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4589 = pv_i; PVal _r4589 = pn_len(pv_items); pn_bool(pn_cmp(_l4589, _r4589) < 0); }))) {
    (void)(pn_list_push(pv_out, pn_get(pv_items, pv_i)));
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  PVal pv_a = pn_int(0LL);
  while (pn_truthy(({ PVal _l4590 = pv_a; PVal _r4590 = pn_len(pv_out); pn_bool(pn_cmp(_l4590, _r4590) < 0); }))) {
    PVal pv_b = ({ PVal _l4591 = pv_a; PVal _r4591 = pn_int(1LL); pn_add(_l4591, _r4591); });
    while (pn_truthy(({ PVal _l4592 = pv_b; PVal _r4592 = pn_len(pv_out); pn_bool(pn_cmp(_l4592, _r4592) < 0); }))) {
      if (pn_truthy(({ PVal _l4593 = pn_get(pv_out, pv_b); PVal _r4593 = pn_get(pv_out, pv_a); pn_bool(pn_cmp(_l4593, _r4593) < 0); }))) {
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

static PVal pf_m16_pkc_init(PVal pv_argv) {
  PVal pv_name = pn_str("pano-app");
  if (pn_truthy(({ PVal _l4594 = pn_len(pv_argv); PVal _r4594 = pn_int(3LL); pn_bool(pn_cmp(_l4594, _r4594) >= 0); }))) {
    pv_name = pn_get(pv_argv, pn_int(2LL));
  }
  PVal pv_manifest_path = pn_str("pano.toml");
  if (pn_truthy(pn_file_exists(pv_manifest_path))) {
    (void)(pn_print((PVal[]){({ PVal _l4595 = ({ PVal _l4596 = pn_str("error: "); PVal _r4596 = pv_manifest_path; pn_add(_l4596, _r4596); }); PVal _r4595 = pn_str(" already exists"); pn_add(_l4595, _r4595); })}, 1));
    { PVal _rv = pn_int(1LL); return _rv; }
  }
  PVal pv_content = ({ PVal _l4597 = ({ PVal _l4598 = pn_str("[package]\nname = \""); PVal _r4598 = pv_name; pn_add(_l4598, _r4598); }); PVal _r4597 = pn_str("\"\nversion = \"0.1.0\"\nentry = \"main.pn\"\n\n[dependencies]\n"); pn_add(_l4597, _r4597); });
  (void)(pn_write_file(pv_manifest_path, pv_content));
  (void)(pn_print((PVal[]){({ PVal _l4599 = ({ PVal _l4600 = ({ PVal _l4601 = ({ PVal _l4602 = pn_str("created "); PVal _r4602 = pv_manifest_path; pn_add(_l4602, _r4602); }); PVal _r4601 = pn_str(" for package '"); pn_add(_l4601, _r4601); }); PVal _r4600 = pv_name; pn_add(_l4600, _r4600); }); PVal _r4599 = pn_str("'"); pn_add(_l4599, _r4599); })}, 1));
  { PVal _rv = pn_int(0LL); return _rv; }
  return pn_null();
}

static PVal pf_m16_pkc_hash(PVal pv_argv) {
  if (pn_truthy(({ PVal _l4603 = pn_len(pv_argv); PVal _r4603 = pn_int(3LL); pn_bool(pn_cmp(_l4603, _r4603) < 0); }))) {
    (void)(pn_print((PVal[]){pn_str("usage: pano pkg hash <file>")}, 1));
    { PVal _rv = pn_int(2LL); return _rv; }
  }
  PVal pv_fpath = pn_get(pv_argv, pn_int(2LL));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_fpath))))) {
    (void)(pn_print((PVal[]){({ PVal _l4604 = pn_str("error: file not found: "); PVal _r4604 = pv_fpath; pn_add(_l4604, _r4604); })}, 1));
    { PVal _rv = pn_int(1LL); return _rv; }
  }
  PVal pv_data = pn_read_file(pv_fpath);
  (void)(pn_print((PVal[]){({ PVal _l4605 = ({ PVal _l4606 = pf_m17_sha256_hex(pv_data); PVal _r4606 = pn_str("  "); pn_add(_l4606, _r4606); }); PVal _r4605 = pv_fpath; pn_add(_l4605, _r4605); })}, 1));
  { PVal _rv = pn_int(0LL); return _rv; }
  return pn_null();
}

static PVal pf_m16_pkc_lock(PVal pv_argv) {
  PVal pv_target_dir = pn_str(".");
  PVal pv_lock_path = pn_str("pano.lock.json");
  if (pn_truthy(({ PVal _l4607 = pn_len(pv_argv); PVal _r4607 = pn_int(3LL); pn_bool(pn_cmp(_l4607, _r4607) >= 0); }))) {
    pv_target_dir = pn_get(pv_argv, pn_int(2LL));
  }
  if (pn_truthy(({ PVal _l4608 = pn_len(pv_argv); PVal _r4608 = pn_int(4LL); pn_bool(pn_cmp(_l4608, _r4608) >= 0); }))) {
    pv_lock_path = pn_get(pv_argv, pn_int(3LL));
  }
  PVal pv_entries = pf_m16_pkc_sort_strings(pn_list_dir(pv_target_dir));
  PVal pv_files = pn_dict_new();
  PVal pv_count = pn_int(0LL);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l4609 = pv_i; PVal _r4609 = pn_len(pv_entries); pn_bool(pn_cmp(_l4609, _r4609) < 0); }))) {
    PVal pv_entry = pn_get(pv_entries, pv_i);
    if (pn_truthy(pn_ends_with(pv_entry, pn_str(".pn")))) {
      PVal pv_full = pf_m16_pkc_join(pv_target_dir, pv_entry);
      PVal pv_data = pn_read_file(pv_full);
      pn_set(pv_files, pv_full, ({ PVal _d4610 = pn_dict_new(); pn_dict_set(_d4610, pn_str("sha256"), pf_m17_sha256_hex(pv_data)); pn_dict_set(_d4610, pn_str("bytes"), pn_fs_size(pv_full)); _d4610; }));
      pv_count = pn_add(pv_count, pn_int(1LL));
    }
    pv_i = pn_add(pv_i, pn_int(1LL));
  }
  PVal pv_lock_obj = ({ PVal _d4611 = pn_dict_new(); pn_dict_set(_d4611, pn_str("version"), pn_int(1LL)); pn_dict_set(_d4611, pn_str("directory"), pv_target_dir); pn_dict_set(_d4611, pn_str("files"), pv_files); _d4611; });
  (void)(pn_write_file(pv_lock_path, ({ PVal _l4612 = pf_m14_mj_dump(pv_lock_obj); PVal _r4612 = pn_str("\n"); pn_add(_l4612, _r4612); })));
  (void)(pn_print((PVal[]){({ PVal _l4613 = ({ PVal _l4614 = ({ PVal _l4615 = ({ PVal _l4616 = pn_str("wrote "); PVal _r4616 = pv_lock_path; pn_add(_l4616, _r4616); }); PVal _r4615 = pn_str(" ("); pn_add(_l4615, _r4615); }); PVal _r4614 = pn_to_str(pv_count); pn_add(_l4614, _r4614); }); PVal _r4613 = pn_str(" file(s) locked)"); pn_add(_l4613, _r4613); })}, 1));
  { PVal _rv = pn_int(0LL); return _rv; }
  return pn_null();
}

static PVal pf_m16_pkc_verify(PVal pv_argv) {
  PVal pv_lock_path = pn_str("pano.lock.json");
  if (pn_truthy(({ PVal _l4617 = pn_len(pv_argv); PVal _r4617 = pn_int(3LL); pn_bool(pn_cmp(_l4617, _r4617) >= 0); }))) {
    pv_lock_path = pn_get(pv_argv, pn_int(2LL));
  }
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_lock_path))))) {
    (void)(pn_print((PVal[]){({ PVal _l4618 = pn_str("error: lockfile not found: "); PVal _r4618 = pv_lock_path; pn_add(_l4618, _r4618); })}, 1));
    { PVal _rv = pn_int(1LL); return _rv; }
  }
  PVal pv_raw = pn_read_file(pv_lock_path);
  PVal pv_lock_obj = pn_null();
  { jmp_buf _jb4619; pn_try_stack[pn_try_top++] = &_jb4619; if (setjmp(_jb4619) == 0) {
    pv_lock_obj = pf_m14_mj_parse(pv_raw);
    pn_try_top--;
  } else {
    PVal pv_e = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;
    (void)(pn_print((PVal[]){({ PVal _l4620 = pn_str("error: invalid JSON in "); PVal _r4620 = pv_lock_path; pn_add(_l4620, _r4620); })}, 1));
    { PVal _rv = pn_int(1LL); return _rv; }
  } }
  if (pn_truthy(({ PVal _o4621 = ({ PVal _l4622 = pn_type_of(pv_lock_obj); PVal _r4622 = pn_str("dict"); pn_bool(!pn_eq(_l4622, _r4622)); }); pn_truthy(_o4621) ? _o4621 : (pn_bool(!pn_truthy(pn_dict_has(pv_lock_obj, pn_str("files"))))); }))) {
    (void)(pn_print((PVal[]){({ PVal _l4623 = pn_str("error: malformed lockfile: "); PVal _r4623 = pv_lock_path; pn_add(_l4623, _r4623); })}, 1));
    { PVal _rv = pn_int(1LL); return _rv; }
  }
  PVal pv_files = pn_get(pv_lock_obj, pn_str("files"));
  PVal pv_ok_count = pn_int(0LL);
  PVal pv_bad_count = pn_int(0LL);
  { PVal _it4624 = pn_iter_keys(pv_files); for (int64_t _i4624 = 0; _i4624 < _it4624.u.l->len; _i4624++) { PVal pv_fpath = _it4624.u.l->items[_i4624];
    PVal pv_meta = pn_get(pv_files, pv_fpath);
    if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_fpath))))) {
      (void)(pn_print((PVal[]){({ PVal _l4625 = pn_str("MISSING "); PVal _r4625 = pv_fpath; pn_add(_l4625, _r4625); })}, 1));
      pv_bad_count = pn_add(pv_bad_count, pn_int(1LL));
      continue;
    }
    PVal pv_actual = pf_m17_sha256_hex(pn_read_file(pv_fpath));
    if (pn_truthy(({ PVal _l4626 = pv_actual; PVal _r4626 = pn_get(pv_meta, pn_str("sha256")); pn_bool(pn_eq(_l4626, _r4626)); }))) {
      pv_ok_count = pn_add(pv_ok_count, pn_int(1LL));
    } else {
      (void)(pn_print((PVal[]){({ PVal _l4627 = ({ PVal _l4628 = ({ PVal _l4629 = ({ PVal _l4630 = ({ PVal _l4631 = ({ PVal _l4632 = pn_str("MISMATCH "); PVal _r4632 = pv_fpath; pn_add(_l4632, _r4632); }); PVal _r4631 = pn_str(" (expected "); pn_add(_l4631, _r4631); }); PVal _r4630 = pn_get(pv_meta, pn_str("sha256")); pn_add(_l4630, _r4630); }); PVal _r4629 = pn_str(", got "); pn_add(_l4629, _r4629); }); PVal _r4628 = pv_actual; pn_add(_l4628, _r4628); }); PVal _r4627 = pn_str(")"); pn_add(_l4627, _r4627); })}, 1));
      pv_bad_count = pn_add(pv_bad_count, pn_int(1LL));
    }
  } }
  (void)(pn_print((PVal[]){({ PVal _l4633 = ({ PVal _l4634 = ({ PVal _l4635 = ({ PVal _l4636 = ({ PVal _l4637 = ({ PVal _l4638 = pn_str("verified "); PVal _r4638 = pv_lock_path; pn_add(_l4638, _r4638); }); PVal _r4637 = pn_str(": "); pn_add(_l4637, _r4637); }); PVal _r4636 = pn_to_str(pv_ok_count); pn_add(_l4636, _r4636); }); PVal _r4635 = pn_str(" ok, "); pn_add(_l4635, _r4635); }); PVal _r4634 = pn_to_str(pv_bad_count); pn_add(_l4634, _r4634); }); PVal _r4633 = pn_str(" failed"); pn_add(_l4633, _r4633); })}, 1));
  if (pn_truthy(({ PVal _l4639 = pv_bad_count; PVal _r4639 = pn_int(0LL); pn_bool(pn_cmp(_l4639, _r4639) > 0); }))) {
    { PVal _rv = pn_int(1LL); return _rv; }
  }
  { PVal _rv = pn_int(0LL); return _rv; }
  return pn_null();
}

static PVal pf_m16_run_pkg_cli(PVal pv_argv) {
  if (pn_truthy(({ PVal _l4640 = pn_len(pv_argv); PVal _r4640 = pn_int(2LL); pn_bool(pn_cmp(_l4640, _r4640) < 0); }))) {
    (void)(pn_print((PVal[]){pn_str("usage: pano pkg <init [name] | hash <file> | lock [dir] [lockfile] | verify [lockfile]>")}, 1));
    { PVal _rv = pn_int(2LL); return _rv; }
  }
  PVal pv_sub = pn_get(pv_argv, pn_int(1LL));
  if (pn_truthy(({ PVal _l4641 = pv_sub; PVal _r4641 = pn_str("init"); pn_bool(pn_eq(_l4641, _r4641)); }))) {
    { PVal _rv = pf_m16_pkc_init(pv_argv); return _rv; }
  }
  if (pn_truthy(({ PVal _l4642 = pv_sub; PVal _r4642 = pn_str("hash"); pn_bool(pn_eq(_l4642, _r4642)); }))) {
    { PVal _rv = pf_m16_pkc_hash(pv_argv); return _rv; }
  }
  if (pn_truthy(({ PVal _l4643 = pv_sub; PVal _r4643 = pn_str("lock"); pn_bool(pn_eq(_l4643, _r4643)); }))) {
    { PVal _rv = pf_m16_pkc_lock(pv_argv); return _rv; }
  }
  if (pn_truthy(({ PVal _l4644 = pv_sub; PVal _r4644 = pn_str("verify"); pn_bool(pn_eq(_l4644, _r4644)); }))) {
    { PVal _rv = pf_m16_pkc_verify(pv_argv); return _rv; }
  }
  (void)(pn_print((PVal[]){({ PVal _l4645 = ({ PVal _l4646 = pn_str("error: unknown pkg subcommand '"); PVal _r4646 = pv_sub; pn_add(_l4646, _r4646); }); PVal _r4645 = pn_str("'"); pn_add(_l4645, _r4645); })}, 1));
  (void)(pn_print((PVal[]){pn_str("usage: pano pkg <init [name] | hash <file> | lock [dir] [lockfile] | verify [lockfile]>")}, 1));
  { PVal _rv = pn_int(2LL); return _rv; }
  return pn_null();
}

static PVal pf_print_usage(void) {
  (void)(pn_print((PVal[]){({ PVal _l4647 = ({ PVal _l4648 = pn_str("pano "); PVal _r4648 = pv_VERSION; pn_add(_l4648, _r4648); }); PVal _r4647 = pn_str(" \xe2\x80\x94 self-hosted Pano compiler"); pn_add(_l4647, _r4647); })}, 1));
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
  while (pn_truthy(({ PVal _l4649 = pv_i; PVal _r4649 = pv_n; pn_bool(pn_cmp(_l4649, _r4649) < 0); }))) {
    PVal pv_c = pn_get(pv_line, pv_i);
    if (pn_truthy(pv_in_str)) {
      if (pn_truthy(({ PVal _a4650 = ({ PVal _l4651 = pv_c; PVal _r4651 = pn_str("\\"); pn_bool(pn_eq(_l4651, _r4651)); }); pn_truthy(_a4650) ? (({ PVal _l4652 = ({ PVal _l4653 = pv_i; PVal _r4653 = pn_int(1LL); pn_add(_l4653, _r4653); }); PVal _r4652 = pv_n; pn_bool(pn_cmp(_l4652, _r4652) < 0); })) : _a4650; }))) {
        pv_i = ({ PVal _l4654 = pv_i; PVal _r4654 = pn_int(2LL); pn_add(_l4654, _r4654); });
        continue;
      }
      if (pn_truthy(({ PVal _l4655 = pv_c; PVal _r4655 = pn_str("\""); pn_bool(pn_eq(_l4655, _r4655)); }))) {
        pv_in_str = pn_bool(0);
      }
    } else {
      if (pn_truthy(({ PVal _l4656 = pv_c; PVal _r4656 = pn_str("\""); pn_bool(pn_eq(_l4656, _r4656)); }))) {
        pv_in_str = pn_bool(1);
      } else {
        if (pn_truthy(({ PVal _a4657 = ({ PVal _a4658 = ({ PVal _l4659 = pv_c; PVal _r4659 = pn_str("/"); pn_bool(pn_eq(_l4659, _r4659)); }); pn_truthy(_a4658) ? (({ PVal _l4660 = ({ PVal _l4661 = pv_i; PVal _r4661 = pn_int(1LL); pn_add(_l4661, _r4661); }); PVal _r4660 = pv_n; pn_bool(pn_cmp(_l4660, _r4660) < 0); })) : _a4658; }); pn_truthy(_a4657) ? (({ PVal _l4662 = pn_get(pv_line, ({ PVal _l4663 = pv_i; PVal _r4663 = pn_int(1LL); pn_add(_l4663, _r4663); })); PVal _r4662 = pn_str("/"); pn_bool(pn_eq(_l4662, _r4662)); })) : _a4657; }))) {
          break;
        } else {
          if (pn_truthy(({ PVal _l4664 = pv_c; PVal _r4664 = pn_str("{"); pn_bool(pn_eq(_l4664, _r4664)); }))) {
            pv_d = ({ PVal _l4665 = pv_d; PVal _r4665 = pn_int(1LL); pn_add(_l4665, _r4665); });
          } else {
            if (pn_truthy(({ PVal _l4666 = pv_c; PVal _r4666 = pn_str("}"); pn_bool(pn_eq(_l4666, _r4666)); }))) {
              pv_d = ({ PVal _l4667 = pv_d; PVal _r4667 = pn_int(1LL); pn_sub(_l4667, _r4667); });
            }
          }
        }
      }
    }
    pv_i = ({ PVal _l4668 = pv_i; PVal _r4668 = pn_int(1LL); pn_add(_l4668, _r4668); });
  }
  { PVal _rv = pv_d; return _rv; }
  return pn_null();
}

static PVal pf_sort_strings(PVal pv_arr) {
  PVal pv_i = pn_int(1LL);
  while (pn_truthy(({ PVal _l4669 = pv_i; PVal _r4669 = pn_len(pv_arr); pn_bool(pn_cmp(_l4669, _r4669) < 0); }))) {
    PVal pv_key = pn_get(pv_arr, pv_i);
    PVal pv_j = ({ PVal _l4670 = pv_i; PVal _r4670 = pn_int(1LL); pn_sub(_l4670, _r4670); });
    while (pn_truthy(({ PVal _a4671 = ({ PVal _l4672 = pv_j; PVal _r4672 = pn_int(0LL); pn_bool(pn_cmp(_l4672, _r4672) >= 0); }); pn_truthy(_a4671) ? (({ PVal _l4673 = pn_get(pv_arr, pv_j); PVal _r4673 = pv_key; pn_bool(pn_cmp(_l4673, _r4673) > 0); })) : _a4671; }))) {
      pn_set(pv_arr, ({ PVal _l4674 = pv_j; PVal _r4674 = pn_int(1LL); pn_add(_l4674, _r4674); }), pn_get(pv_arr, pv_j));
      pv_j = ({ PVal _l4675 = pv_j; PVal _r4675 = pn_int(1LL); pn_sub(_l4675, _r4675); });
    }
    pn_set(pv_arr, ({ PVal _l4676 = pv_j; PVal _r4676 = pn_int(1LL); pn_add(_l4676, _r4676); }), pv_key);
    pv_i = ({ PVal _l4677 = pv_i; PVal _r4677 = pn_int(1LL); pn_add(_l4677, _r4677); });
  }
  return pn_null();
}

int main(int argc, char **argv) {
  pn_argc = argc;
  pn_argv = argv;
  pv_chk_export_cache = pn_dict_new();
  pv_SHA_MASK = pn_int(4294967295LL);
  pv_SHA_K = ({ PVal _l4678 = pn_list_new(); pn_list_push(_l4678, pn_int(1116352408LL)); pn_list_push(_l4678, pn_int(1899447441LL)); pn_list_push(_l4678, pn_int(3049323471LL)); pn_list_push(_l4678, pn_int(3921009573LL)); pn_list_push(_l4678, pn_int(961987163LL)); pn_list_push(_l4678, pn_int(1508970993LL)); pn_list_push(_l4678, pn_int(2453635748LL)); pn_list_push(_l4678, pn_int(2870763221LL)); pn_list_push(_l4678, pn_int(3624381080LL)); pn_list_push(_l4678, pn_int(310598401LL)); pn_list_push(_l4678, pn_int(607225278LL)); pn_list_push(_l4678, pn_int(1426881987LL)); pn_list_push(_l4678, pn_int(1925078388LL)); pn_list_push(_l4678, pn_int(2162078206LL)); pn_list_push(_l4678, pn_int(2614888103LL)); pn_list_push(_l4678, pn_int(3248222580LL)); pn_list_push(_l4678, pn_int(3835390401LL)); pn_list_push(_l4678, pn_int(4022224774LL)); pn_list_push(_l4678, pn_int(264347078LL)); pn_list_push(_l4678, pn_int(604807628LL)); pn_list_push(_l4678, pn_int(770255983LL)); pn_list_push(_l4678, pn_int(1249150122LL)); pn_list_push(_l4678, pn_int(1555081692LL)); pn_list_push(_l4678, pn_int(1996064986LL)); pn_list_push(_l4678, pn_int(2554220882LL)); pn_list_push(_l4678, pn_int(2821834349LL)); pn_list_push(_l4678, pn_int(2952996808LL)); pn_list_push(_l4678, pn_int(3210313671LL)); pn_list_push(_l4678, pn_int(3336571891LL)); pn_list_push(_l4678, pn_int(3584528711LL)); pn_list_push(_l4678, pn_int(113926993LL)); pn_list_push(_l4678, pn_int(338241895LL)); pn_list_push(_l4678, pn_int(666307205LL)); pn_list_push(_l4678, pn_int(773529912LL)); pn_list_push(_l4678, pn_int(1294757372LL)); pn_list_push(_l4678, pn_int(1396182291LL)); pn_list_push(_l4678, pn_int(1695183700LL)); pn_list_push(_l4678, pn_int(1986661051LL)); pn_list_push(_l4678, pn_int(2177026350LL)); pn_list_push(_l4678, pn_int(2456956037LL)); pn_list_push(_l4678, pn_int(2730485921LL)); pn_list_push(_l4678, pn_int(2820302411LL)); pn_list_push(_l4678, pn_int(3259730800LL)); pn_list_push(_l4678, pn_int(3345764771LL)); pn_list_push(_l4678, pn_int(3516065817LL)); pn_list_push(_l4678, pn_int(3600352804LL)); pn_list_push(_l4678, pn_int(4094571909LL)); pn_list_push(_l4678, pn_int(275423344LL)); pn_list_push(_l4678, pn_int(430227734LL)); pn_list_push(_l4678, pn_int(506948616LL)); pn_list_push(_l4678, pn_int(659060556LL)); pn_list_push(_l4678, pn_int(883997877LL)); pn_list_push(_l4678, pn_int(958139571LL)); pn_list_push(_l4678, pn_int(1322822218LL)); pn_list_push(_l4678, pn_int(1537002063LL)); pn_list_push(_l4678, pn_int(1747873779LL)); pn_list_push(_l4678, pn_int(1955562222LL)); pn_list_push(_l4678, pn_int(2024104815LL)); pn_list_push(_l4678, pn_int(2227730452LL)); pn_list_push(_l4678, pn_int(2361852424LL)); pn_list_push(_l4678, pn_int(2428436474LL)); pn_list_push(_l4678, pn_int(2756734187LL)); pn_list_push(_l4678, pn_int(3204031479LL)); pn_list_push(_l4678, pn_int(3329325298LL)); _l4678; });
  pv_SHA_HEX = pn_str("0123456789abcdef");
  pv_VERSION = pn_str("3.6.0");
  pv_argv = pn_args();
  if (pn_truthy(({ PVal _o4679 = ({ PVal _o4680 = ({ PVal _l4681 = pn_len(pv_argv); PVal _r4681 = pn_int(0LL); pn_bool(pn_eq(_l4681, _r4681)); }); pn_truthy(_o4680) ? _o4680 : (({ PVal _l4682 = pn_get(pv_argv, pn_int(0LL)); PVal _r4682 = pn_str("--help"); pn_bool(pn_eq(_l4682, _r4682)); })); }); pn_truthy(_o4679) ? _o4679 : (({ PVal _l4683 = pn_get(pv_argv, pn_int(0LL)); PVal _r4683 = pn_str("-h"); pn_bool(pn_eq(_l4683, _r4683)); })); }))) {
    (void)(pf_print_usage());
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_cmd = pn_get(pv_argv, pn_int(0LL));
  if (pn_truthy(({ PVal _l4684 = pv_cmd; PVal _r4684 = pn_str("version"); pn_bool(pn_eq(_l4684, _r4684)); }))) {
    (void)(pn_print((PVal[]){({ PVal _l4685 = pn_str("pano "); PVal _r4685 = pv_VERSION; pn_add(_l4685, _r4685); })}, 1));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4686 = pv_cmd; PVal _r4686 = pn_str("mcp"); pn_bool(pn_eq(_l4686, _r4686)); }))) {
    (void)(pf_m14_run_mcp_server(pv_VERSION));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4687 = pv_cmd; PVal _r4687 = pn_str("lsp"); pn_bool(pn_eq(_l4687, _r4687)); }))) {
    (void)(pf_m15_run_lsp_server(pv_VERSION));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4688 = pv_cmd; PVal _r4688 = pn_str("pkg"); pn_bool(pn_eq(_l4688, _r4688)); }))) {
    (void)(pn_exit(pf_m16_run_pkg_cli(pv_argv)));
  }
  if (pn_truthy(({ PVal _l4689 = pv_cmd; PVal _r4689 = pn_str("repl"); pn_bool(pn_eq(_l4689, _r4689)); }))) {
    (void)(pn_print((PVal[]){({ PVal _l4690 = ({ PVal _l4691 = pn_str("pano "); PVal _r4691 = pv_VERSION; pn_add(_l4691, _r4691); }); PVal _r4690 = pn_str(" REPL \xe2\x80\x94 type :help for commands, :quit to exit"); pn_add(_l4690, _r4690); })}, 1));
    PVal pv_rt = pf_m10_vm_new_session();
    PVal pv_buf = pn_str("");
    PVal pv_depth = pn_int(0LL);
    while (pn_truthy(pn_bool(1))) {
      if (pn_truthy(({ PVal _l4692 = pv_depth; PVal _r4692 = pn_int(0LL); pn_bool(pn_cmp(_l4692, _r4692) > 0); }))) {
        (void)(pn_stdout_raw(pn_str("... ")));
      } else {
        (void)(pn_stdout_raw(pn_str("pano> ")));
      }
      PVal pv_line = pn_stdin_line();
      if (pn_truthy(({ PVal _l4693 = pv_line; PVal _r4693 = pn_null(); pn_bool(pn_eq(_l4693, _r4693)); }))) {
        (void)(pn_print((PVal[]){pn_str("")}, 1));
        break;
      }
      PVal pv_tr = pn_trim(pv_line);
      if (pn_truthy(({ PVal _l4694 = pv_depth; PVal _r4694 = pn_int(0LL); pn_bool(pn_eq(_l4694, _r4694)); }))) {
        if (pn_truthy(({ PVal _l4695 = pn_len(pv_tr); PVal _r4695 = pn_int(0LL); pn_bool(pn_eq(_l4695, _r4695)); }))) {
          continue;
        }
        if (pn_truthy(({ PVal _o4696 = ({ PVal _o4697 = ({ PVal _l4698 = pv_tr; PVal _r4698 = pn_str(":quit"); pn_bool(pn_eq(_l4698, _r4698)); }); pn_truthy(_o4697) ? _o4697 : (({ PVal _l4699 = pv_tr; PVal _r4699 = pn_str(":exit"); pn_bool(pn_eq(_l4699, _r4699)); })); }); pn_truthy(_o4696) ? _o4696 : (({ PVal _l4700 = pv_tr; PVal _r4700 = pn_str(":q"); pn_bool(pn_eq(_l4700, _r4700)); })); }))) {
          break;
        }
        if (pn_truthy(({ PVal _l4701 = pv_tr; PVal _r4701 = pn_str(":help"); pn_bool(pn_eq(_l4701, _r4701)); }))) {
          (void)(pn_print((PVal[]){pn_str("REPL commands: :help  :vars  :reset  :quit")}, 1));
          continue;
        }
        if (pn_truthy(({ PVal _l4702 = pv_tr; PVal _r4702 = pn_str(":reset"); pn_bool(pn_eq(_l4702, _r4702)); }))) {
          pv_rt = pf_m10_vm_new_session();
          (void)(pn_print((PVal[]){pn_str("session reset")}, 1));
          continue;
        }
        if (pn_truthy(({ PVal _l4703 = pv_tr; PVal _r4703 = pn_str(":vars"); pn_bool(pn_eq(_l4703, _r4703)); }))) {
          PVal pv_top = pn_get(pn_get(pv_rt, pn_str("envs")), pn_int(0LL));
          PVal pv_names = pn_list_new();
          { PVal _it4704 = pn_iter_keys(pv_top); for (int64_t _i4704 = 0; _i4704 < _it4704.u.l->len; _i4704++) { PVal pv_vn = _it4704.u.l->items[_i4704];
            (void)(pn_list_push(pv_names, pv_vn));
          } }
          PVal pv_fns = pn_list_new();
          { PVal _it4705 = pn_iter_keys(pn_get(pv_rt, pn_str("funcs"))); for (int64_t _i4705 = 0; _i4705 < _it4705.u.l->len; _i4705++) { PVal pv_fnm = _it4705.u.l->items[_i4705];
            (void)(pn_list_push(pv_fns, pv_fnm));
          } }
          (void)(pn_print((PVal[]){({ PVal _l4706 = pn_str("vars: "); PVal _r4706 = pn_join(pv_names, pn_str(", ")); pn_add(_l4706, _r4706); })}, 1));
          (void)(pn_print((PVal[]){({ PVal _l4707 = pn_str("funcs: "); PVal _r4707 = pn_join(pv_fns, pn_str(", ")); pn_add(_l4707, _r4707); })}, 1));
          continue;
        }
      }
      pv_buf = ({ PVal _l4708 = ({ PVal _l4709 = pv_buf; PVal _r4709 = pv_line; pn_add(_l4709, _r4709); }); PVal _r4708 = pn_str("\n"); pn_add(_l4708, _r4708); });
      pv_depth = ({ PVal _l4710 = pv_depth; PVal _r4710 = pf_repl_brace_delta(pv_line); pn_add(_l4710, _r4710); });
      if (pn_truthy(({ PVal _l4711 = pv_depth; PVal _r4711 = pn_int(0LL); pn_bool(pn_cmp(_l4711, _r4711) < 0); }))) {
        pv_depth = pn_int(0LL);
      }
      if (pn_truthy(({ PVal _l4712 = pv_depth; PVal _r4712 = pn_int(0LL); pn_bool(pn_cmp(_l4712, _r4712) > 0); }))) {
        continue;
      }
      PVal pv_rctx = pf_m1_make_context(pn_str("<repl>"), pv_buf);
      PVal pv_rprog = pf_m4_parse(pv_rctx, pf_m2_tokenize(pv_rctx));
      pv_buf = pn_str("");
      if (pn_truthy(({ PVal _l4713 = pn_get(pv_rctx, pn_str("errors")); PVal _r4713 = pn_int(0LL); pn_bool(pn_cmp(_l4713, _r4713) > 0); }))) {
        (void)(pn_print((PVal[]){pf_m1_format_human(pv_rctx)}, 1));
        continue;
      }
      PVal pv_res = pf_m10_vm_eval_program(pv_rt, pv_rprog);
      if (pn_truthy(pn_bool(!pn_truthy(pn_get(pv_res, pn_str("ok")))))) {
        (void)(pn_print((PVal[]){({ PVal _l4714 = pn_str("error: "); PVal _r4714 = pn_to_str(pn_get(pv_res, pn_str("err"))); pn_add(_l4714, _r4714); })}, 1));
      } else {
        if (pn_truthy(({ PVal _l4715 = pn_get(pv_res, pn_str("value")); PVal _r4715 = pn_null(); pn_bool(!pn_eq(_l4715, _r4715)); }))) {
          (void)(pn_print((PVal[]){pn_to_str(pn_get(pv_res, pn_str("value")))}, 1));
        }
      }
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4716 = pv_cmd; PVal _r4716 = pn_str("test"); pn_bool(pn_eq(_l4716, _r4716)); }))) {
    if (pn_truthy(({ PVal _l4717 = pn_len(pv_argv); PVal _r4717 = pn_int(2LL); pn_bool(pn_cmp(_l4717, _r4717) < 0); }))) {
      (void)(pn_print((PVal[]){pn_str("usage: pano test <file|dir ...>")}, 1));
      (void)(pn_exit(pn_int(2LL)));
    }
    PVal pv_targets = pn_list_new();
    PVal pv_ai = pn_int(1LL);
    while (pn_truthy(({ PVal _l4718 = pv_ai; PVal _r4718 = pn_len(pv_argv); pn_bool(pn_cmp(_l4718, _r4718) < 0); }))) {
      PVal pv_argp = pn_get(pv_argv, pv_ai);
      if (pn_truthy(pn_fs_is_dir(pv_argp))) {
        PVal pv_entries = pn_list_dir(pv_argp);
        (void)(pf_sort_strings(pv_entries));
        PVal pv_ei = pn_int(0LL);
        while (pn_truthy(({ PVal _l4719 = pv_ei; PVal _r4719 = pn_len(pv_entries); pn_bool(pn_cmp(_l4719, _r4719) < 0); }))) {
          PVal pv_nm = pn_get(pv_entries, pv_ei);
          if (pn_truthy(({ PVal _a4720 = pn_starts_with(pv_nm, pn_str("test_")); pn_truthy(_a4720) ? (pn_ends_with(pv_nm, pn_str(".pn"))) : _a4720; }))) {
            if (pn_truthy(pn_ends_with(pv_argp, pn_str("/")))) {
              (void)(pn_list_push(pv_targets, ({ PVal _l4721 = pv_argp; PVal _r4721 = pv_nm; pn_add(_l4721, _r4721); })));
            } else {
              (void)(pn_list_push(pv_targets, ({ PVal _l4722 = ({ PVal _l4723 = pv_argp; PVal _r4723 = pn_str("/"); pn_add(_l4723, _r4723); }); PVal _r4722 = pv_nm; pn_add(_l4722, _r4722); })));
            }
          }
          pv_ei = ({ PVal _l4724 = pv_ei; PVal _r4724 = pn_int(1LL); pn_add(_l4724, _r4724); });
        }
      } else {
        (void)(pn_list_push(pv_targets, pv_argp));
      }
      pv_ai = ({ PVal _l4725 = pv_ai; PVal _r4725 = pn_int(1LL); pn_add(_l4725, _r4725); });
    }
    PVal pv_passed = pn_int(0LL);
    PVal pv_failed = pn_int(0LL);
    PVal pv_ti = pn_int(0LL);
    while (pn_truthy(({ PVal _l4726 = pv_ti; PVal _r4726 = pn_len(pv_targets); pn_bool(pn_cmp(_l4726, _r4726) < 0); }))) {
      PVal pv_tpath = pn_get(pv_targets, pv_ti);
      if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_tpath))))) {
        (void)(pn_print((PVal[]){({ PVal _l4727 = ({ PVal _l4728 = pn_str("FAIL  "); PVal _r4728 = pv_tpath; pn_add(_l4728, _r4728); }); PVal _r4727 = pn_str(": file not found"); pn_add(_l4727, _r4727); })}, 1));
        pv_failed = ({ PVal _l4729 = pv_failed; PVal _r4729 = pn_int(1LL); pn_add(_l4729, _r4729); });
        pv_ti = ({ PVal _l4730 = pv_ti; PVal _r4730 = pn_int(1LL); pn_add(_l4730, _r4730); });
        continue;
      }
      PVal pv_tctx = pf_m1_make_context(pv_tpath, pn_read_file(pv_tpath));
      PVal pv_tprog = pf_m4_parse(pv_tctx, pf_m2_tokenize(pv_tctx));
      (void)(pf_m6_check(pv_tctx, pv_tprog));
      if (pn_truthy(({ PVal _l4731 = pn_get(pv_tctx, pn_str("errors")); PVal _r4731 = pn_int(0LL); pn_bool(pn_cmp(_l4731, _r4731) > 0); }))) {
        (void)(pn_print((PVal[]){({ PVal _l4732 = ({ PVal _l4733 = ({ PVal _l4734 = pn_str("FAIL  "); PVal _r4734 = pv_tpath; pn_add(_l4734, _r4734); }); PVal _r4733 = pn_str(":\n"); pn_add(_l4733, _r4733); }); PVal _r4732 = pf_m1_format_human(pv_tctx); pn_add(_l4732, _r4732); })}, 1));
        pv_failed = ({ PVal _l4735 = pv_failed; PVal _r4735 = pn_int(1LL); pn_add(_l4735, _r4735); });
        pv_ti = ({ PVal _l4736 = pv_ti; PVal _r4736 = pn_int(1LL); pn_add(_l4736, _r4736); });
        continue;
      }
      PVal pv_tc = ({ PVal _l4737 = ({ PVal _l4738 = pn_str("/tmp/pano_cli_test_"); PVal _r4738 = pn_to_str(pn_getpid()); pn_add(_l4738, _r4738); }); PVal _r4737 = pn_str(".c"); pn_add(_l4737, _r4737); });
      PVal pv_tb = ({ PVal _l4739 = pn_str("/tmp/pano_cli_test_"); PVal _r4739 = pn_to_str(pn_getpid()); pn_add(_l4739, _r4739); });
      PVal pv_c_bundle = pn_str("");
      if (pn_truthy(pf_m7_can_emit_fast(pv_tprog))) {
        pv_c_bundle = pf_m7_emit_c(pv_tprog);
      } else {
        pv_c_bundle = pf_m8_emit_full_bundle(pv_tpath);
      }
      (void)(pn_write_file(pv_tc, pv_c_bundle));
      PVal pv_cr = pn_process_run(({ PVal _l4740 = ({ PVal _l4741 = ({ PVal _l4742 = ({ PVal _l4743 = pn_str("gcc -O0 -pipe "); PVal _r4743 = pv_tc; pn_add(_l4743, _r4743); }); PVal _r4742 = pn_str(" -lm -o "); pn_add(_l4742, _r4742); }); PVal _r4741 = pv_tb; pn_add(_l4741, _r4741); }); PVal _r4740 = pn_str(" 2>&1"); pn_add(_l4740, _r4740); }));
      if (pn_truthy(({ PVal _l4744 = pn_get(pv_cr, pn_str("code")); PVal _r4744 = pn_int(0LL); pn_bool(!pn_eq(_l4744, _r4744)); }))) {
        (void)(pn_print((PVal[]){({ PVal _l4745 = ({ PVal _l4746 = ({ PVal _l4747 = pn_str("FAIL  "); PVal _r4747 = pv_tpath; pn_add(_l4747, _r4747); }); PVal _r4746 = pn_str(": compile failed\n"); pn_add(_l4746, _r4746); }); PVal _r4745 = pn_get(pv_cr, pn_str("stdout")); pn_add(_l4745, _r4745); })}, 1));
        (void)(pn_fs_remove(pv_tc));
        pv_failed = ({ PVal _l4748 = pv_failed; PVal _r4748 = pn_int(1LL); pn_add(_l4748, _r4748); });
        pv_ti = ({ PVal _l4749 = pv_ti; PVal _r4749 = pn_int(1LL); pn_add(_l4749, _r4749); });
        continue;
      }
      PVal pv_rr = pn_process_run(({ PVal _l4750 = pv_tb; PVal _r4750 = pn_str(" 2>&1"); pn_add(_l4750, _r4750); }));
      (void)(pn_fs_remove(pv_tc));
      (void)(pn_fs_remove(pv_tb));
      if (pn_truthy(({ PVal _l4751 = pn_get(pv_rr, pn_str("code")); PVal _r4751 = pn_int(0LL); pn_bool(pn_eq(_l4751, _r4751)); }))) {
        (void)(pn_print((PVal[]){({ PVal _l4752 = pn_str("PASS  "); PVal _r4752 = pv_tpath; pn_add(_l4752, _r4752); })}, 1));
        pv_passed = ({ PVal _l4753 = pv_passed; PVal _r4753 = pn_int(1LL); pn_add(_l4753, _r4753); });
      } else {
        (void)(pn_print((PVal[]){({ PVal _l4754 = ({ PVal _l4755 = ({ PVal _l4756 = pn_str("FAIL  "); PVal _r4756 = pv_tpath; pn_add(_l4756, _r4756); }); PVal _r4755 = pn_str(":\n"); pn_add(_l4755, _r4755); }); PVal _r4754 = pn_get(pv_rr, pn_str("stdout")); pn_add(_l4754, _r4754); })}, 1));
        pv_failed = ({ PVal _l4757 = pv_failed; PVal _r4757 = pn_int(1LL); pn_add(_l4757, _r4757); });
      }
      pv_ti = ({ PVal _l4758 = pv_ti; PVal _r4758 = pn_int(1LL); pn_add(_l4758, _r4758); });
    }
    (void)(pn_print((PVal[]){({ PVal _l4759 = ({ PVal _l4760 = ({ PVal _l4761 = ({ PVal _l4762 = pn_str("test summary: "); PVal _r4762 = pn_to_str(pv_passed); pn_add(_l4762, _r4762); }); PVal _r4761 = pn_str(" passed, "); pn_add(_l4761, _r4761); }); PVal _r4760 = pn_to_str(pv_failed); pn_add(_l4760, _r4760); }); PVal _r4759 = pn_str(" failed"); pn_add(_l4759, _r4759); })}, 1));
    if (pn_truthy(({ PVal _l4763 = pv_failed; PVal _r4763 = pn_int(0LL); pn_bool(pn_cmp(_l4763, _r4763) > 0); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4764 = pv_cmd; PVal _r4764 = pn_str("syntax"); pn_bool(pn_eq(_l4764, _r4764)); }))) {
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
  if (pn_truthy(({ PVal _l4765 = pv_cmd; PVal _r4765 = pn_str("doctor"); pn_bool(pn_eq(_l4765, _r4765)); }))) {
    (void)(pn_print((PVal[]){({ PVal _l4766 = ({ PVal _l4767 = pn_str("pano "); PVal _r4767 = pv_VERSION; pn_add(_l4767, _r4767); }); PVal _r4766 = pn_str(" (Stage-2 self-hosted native binary)"); pn_add(_l4766, _r4766); })}, 1));
    (void)(pn_print((PVal[]){pn_str("  compiler: pure Pano (.pn) \xe2\x80\x94 zero Python runtime")}, 1));
    PVal pv_std_count = pn_int(0LL);
    if (pn_truthy(pn_fs_is_dir(pn_str("std")))) {
      PVal pv_entries = pn_list_dir(pn_str("std"));
      pv_std_count = pn_len(pv_entries);
    }
    (void)(pn_print((PVal[]){({ PVal _l4768 = pn_str("  std modules detected: "); PVal _r4768 = pn_to_str(pv_std_count); pn_add(_l4768, _r4768); })}, 1));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4769 = pn_len(pv_argv); PVal _r4769 = pn_int(2LL); pn_bool(pn_cmp(_l4769, _r4769) < 0); }))) {
    (void)(pn_print((PVal[]){pn_str("error: missing input file path")}, 1));
    (void)(pf_print_usage());
    (void)(pn_exit(pn_int(2LL)));
  }
  if (pn_truthy(({ PVal _a4770 = ({ PVal _l4771 = pv_cmd; PVal _r4771 = pn_str("check"); pn_bool(pn_eq(_l4771, _r4771)); }); pn_truthy(_a4770) ? (({ PVal _l4772 = pn_get(pv_argv, pn_int(1LL)); PVal _r4772 = pn_str("--batch"); pn_bool(pn_eq(_l4772, _r4772)); })) : _a4770; }))) {
    PVal pv_t_all = pn_now();
    PVal pv_total_errors = pn_int(0LL);
    PVal pv_total_warnings = pn_int(0LL);
    PVal pv_checked = pn_int(0LL);
    PVal pv_fi = pn_int(2LL);
    while (pn_truthy(({ PVal _l4773 = pv_fi; PVal _r4773 = pn_len(pv_argv); pn_bool(pn_cmp(_l4773, _r4773) < 0); }))) {
      PVal pv_fpath = pn_get(pv_argv, pv_fi);
      if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_fpath))))) {
        (void)(pn_print((PVal[]){({ PVal _l4774 = pn_str("error: file not found: "); PVal _r4774 = pv_fpath; pn_add(_l4774, _r4774); })}, 1));
        pv_total_errors = ({ PVal _l4775 = pv_total_errors; PVal _r4775 = pn_int(1LL); pn_add(_l4775, _r4775); });
        pv_fi = ({ PVal _l4776 = pv_fi; PVal _r4776 = pn_int(1LL); pn_add(_l4776, _r4776); });
        continue;
      }
      PVal pv_src = pn_read_file(pv_fpath);
      PVal pv_fctx = pf_m1_make_context(pv_fpath, pv_src);
      PVal pv_ftoks = pf_m2_tokenize(pv_fctx);
      PVal pv_fprog = pf_m4_parse(pv_fctx, pv_ftoks);
      (void)(pf_m6_check(pv_fctx, pv_fprog));
      if (pn_truthy(({ PVal _o4777 = ({ PVal _l4778 = pn_get(pv_fctx, pn_str("errors")); PVal _r4778 = pn_int(0LL); pn_bool(pn_cmp(_l4778, _r4778) > 0); }); pn_truthy(_o4777) ? _o4777 : (({ PVal _l4779 = pn_get(pv_fctx, pn_str("warnings")); PVal _r4779 = pn_int(0LL); pn_bool(pn_cmp(_l4779, _r4779) > 0); })); }))) {
        PVal pv_rep = pf_m1_format_human(pv_fctx);
        if (pn_truthy(({ PVal _l4780 = pn_len(pv_rep); PVal _r4780 = pn_int(0LL); pn_bool(pn_cmp(_l4780, _r4780) > 0); }))) {
          (void)(pn_print((PVal[]){pv_rep}, 1));
        }
      }
      pv_total_errors = ({ PVal _l4781 = pv_total_errors; PVal _r4781 = pn_get(pv_fctx, pn_str("errors")); pn_add(_l4781, _r4781); });
      pv_total_warnings = ({ PVal _l4782 = pv_total_warnings; PVal _r4782 = pn_get(pv_fctx, pn_str("warnings")); pn_add(_l4782, _r4782); });
      pv_checked = ({ PVal _l4783 = pv_checked; PVal _r4783 = pn_int(1LL); pn_add(_l4783, _r4783); });
      pv_fi = ({ PVal _l4784 = pv_fi; PVal _r4784 = pn_int(1LL); pn_add(_l4784, _r4784); });
    }
    PVal pv_dt_all = ({ PVal _l4785 = ({ PVal _l4786 = pn_now(); PVal _r4786 = pv_t_all; pn_sub(_l4786, _r4786); }); PVal _r4785 = pn_float(1000.0); pn_mul(_l4785, _r4785); });
    (void)(pn_print((PVal[]){({ PVal _l4787 = ({ PVal _l4788 = ({ PVal _l4789 = ({ PVal _l4790 = ({ PVal _l4791 = ({ PVal _l4792 = ({ PVal _l4793 = ({ PVal _l4794 = pn_str("checked "); PVal _r4794 = pn_to_str(pv_checked); pn_add(_l4794, _r4794); }); PVal _r4793 = pn_str(" file(s) in "); pn_add(_l4793, _r4793); }); PVal _r4792 = pn_to_str(pv_dt_all); pn_add(_l4792, _r4792); }); PVal _r4791 = pn_str(" ms \xe2\x80\x94 "); pn_add(_l4791, _r4791); }); PVal _r4790 = pn_to_str(pv_total_errors); pn_add(_l4790, _r4790); }); PVal _r4789 = pn_str(" error(s), "); pn_add(_l4789, _r4789); }); PVal _r4788 = pn_to_str(pv_total_warnings); pn_add(_l4788, _r4788); }); PVal _r4787 = pn_str(" warning(s)"); pn_add(_l4787, _r4787); })}, 1));
    if (pn_truthy(({ PVal _l4795 = pv_total_errors; PVal _r4795 = pn_int(0LL); pn_bool(pn_cmp(_l4795, _r4795) > 0); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_path = pn_get(pv_argv, pn_int(1LL));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_path))))) {
    (void)(pn_print((PVal[]){({ PVal _l4796 = pn_str("error: file not found: "); PVal _r4796 = pv_path; pn_add(_l4796, _r4796); })}, 1));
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
  while (pn_truthy(({ PVal _l4797 = pv_i; PVal _r4797 = pn_len(pv_argv); pn_bool(pn_cmp(_l4797, _r4797) < 0); }))) {
    if (pn_truthy(({ PVal _l4798 = pn_get(pv_argv, pv_i); PVal _r4798 = pn_str("--json"); pn_bool(pn_eq(_l4798, _r4798)); }))) {
      pv_as_json = pn_bool(1);
    } else {
      if (pn_truthy(({ PVal _l4799 = pn_get(pv_argv, pv_i); PVal _r4799 = pn_str("--strict"); pn_bool(pn_eq(_l4799, _r4799)); }))) {
        pv_strict = pn_bool(1);
      } else {
        if (pn_truthy(({ PVal _o4800 = ({ PVal _l4801 = pn_get(pv_argv, pv_i); PVal _r4801 = pn_str("--quiet"); pn_bool(pn_eq(_l4801, _r4801)); }); pn_truthy(_o4800) ? _o4800 : (({ PVal _l4802 = pn_get(pv_argv, pv_i); PVal _r4802 = pn_str("-q"); pn_bool(pn_eq(_l4802, _r4802)); })); }))) {
          pv_quiet = pn_bool(1);
        } else {
          if (pn_truthy(({ PVal _l4803 = pn_get(pv_argv, pv_i); PVal _r4803 = pn_str("--write"); pn_bool(pn_eq(_l4803, _r4803)); }))) {
            pv_write_fmt = pn_bool(1);
          } else {
            if (pn_truthy(({ PVal _o4804 = ({ PVal _l4805 = pn_get(pv_argv, pv_i); PVal _r4805 = pn_str("--release"); pn_bool(pn_eq(_l4805, _r4805)); }); pn_truthy(_o4804) ? _o4804 : (({ PVal _l4806 = pn_get(pv_argv, pv_i); PVal _r4806 = pn_str("-O"); pn_bool(pn_eq(_l4806, _r4806)); })); }))) {
              pv_release = pn_bool(1);
            } else {
              if (pn_truthy(({ PVal _a4807 = ({ PVal _l4808 = pn_get(pv_argv, pv_i); PVal _r4808 = pn_str("-o"); pn_bool(pn_eq(_l4808, _r4808)); }); pn_truthy(_a4807) ? (({ PVal _l4809 = ({ PVal _l4810 = pv_i; PVal _r4810 = pn_int(1LL); pn_add(_l4810, _r4810); }); PVal _r4809 = pn_len(pv_argv); pn_bool(pn_cmp(_l4809, _r4809) < 0); })) : _a4807; }))) {
                pv_out_path = pn_get(pv_argv, ({ PVal _l4811 = pv_i; PVal _r4811 = pn_int(1LL); pn_add(_l4811, _r4811); }));
                pv_i = ({ PVal _l4812 = pv_i; PVal _r4812 = pn_int(1LL); pn_add(_l4812, _r4812); });
              } else {
                if (pn_truthy(({ PVal _l4813 = pn_get(pv_argv, pv_i); PVal _r4813 = pn_str("--web"); pn_bool(pn_eq(_l4813, _r4813)); }))) {
                  pv_web_mode = pn_bool(1);
                } else {
                  if (pn_truthy(({ PVal _a4814 = ({ PVal _l4815 = pn_get(pv_argv, pv_i); PVal _r4815 = pn_str("--title"); pn_bool(pn_eq(_l4815, _r4815)); }); pn_truthy(_a4814) ? (({ PVal _l4816 = ({ PVal _l4817 = pv_i; PVal _r4817 = pn_int(1LL); pn_add(_l4817, _r4817); }); PVal _r4816 = pn_len(pv_argv); pn_bool(pn_cmp(_l4816, _r4816) < 0); })) : _a4814; }))) {
                    pv_web_title = pn_get(pv_argv, ({ PVal _l4818 = pv_i; PVal _r4818 = pn_int(1LL); pn_add(_l4818, _r4818); }));
                    pv_i = ({ PVal _l4819 = pv_i; PVal _r4819 = pn_int(1LL); pn_add(_l4819, _r4819); });
                  } else {
                    if (pn_truthy(({ PVal _a4820 = ({ PVal _l4821 = pn_get(pv_argv, pv_i); PVal _r4821 = pn_str("--width"); pn_bool(pn_eq(_l4821, _r4821)); }); pn_truthy(_a4820) ? (({ PVal _l4822 = ({ PVal _l4823 = pv_i; PVal _r4823 = pn_int(1LL); pn_add(_l4823, _r4823); }); PVal _r4822 = pn_len(pv_argv); pn_bool(pn_cmp(_l4822, _r4822) < 0); })) : _a4820; }))) {
                      pv_web_width = pn_to_int(pn_get(pv_argv, ({ PVal _l4824 = pv_i; PVal _r4824 = pn_int(1LL); pn_add(_l4824, _r4824); })));
                      pv_i = ({ PVal _l4825 = pv_i; PVal _r4825 = pn_int(1LL); pn_add(_l4825, _r4825); });
                    } else {
                      if (pn_truthy(({ PVal _a4826 = ({ PVal _l4827 = pn_get(pv_argv, pv_i); PVal _r4827 = pn_str("--height"); pn_bool(pn_eq(_l4827, _r4827)); }); pn_truthy(_a4826) ? (({ PVal _l4828 = ({ PVal _l4829 = pv_i; PVal _r4829 = pn_int(1LL); pn_add(_l4829, _r4829); }); PVal _r4828 = pn_len(pv_argv); pn_bool(pn_cmp(_l4828, _r4828) < 0); })) : _a4826; }))) {
                        pv_web_height = pn_to_int(pn_get(pv_argv, ({ PVal _l4830 = pv_i; PVal _r4830 = pn_int(1LL); pn_add(_l4830, _r4830); })));
                        pv_i = ({ PVal _l4831 = pv_i; PVal _r4831 = pn_int(1LL); pn_add(_l4831, _r4831); });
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
    pv_i = ({ PVal _l4832 = pv_i; PVal _r4832 = pn_int(1LL); pn_add(_l4832, _r4832); });
  }
  pv_source = pn_read_file(pv_path);
  if (pn_truthy(({ PVal _l4833 = pv_cmd; PVal _r4833 = pn_str("doc"); pn_bool(pn_eq(_l4833, _r4833)); }))) {
    PVal pv_lines = pn_split(pv_source, pn_str("\n"));
    (void)(pn_print((PVal[]){({ PVal _l4834 = pn_str("# "); PVal _r4834 = pv_path; pn_add(_l4834, _r4834); })}, 1));
    PVal pv_li = pn_int(0LL);
    while (pn_truthy(({ PVal _l4835 = pv_li; PVal _r4835 = pn_len(pv_lines); pn_bool(pn_cmp(_l4835, _r4835) < 0); }))) {
      PVal pv_tr = pn_trim(pn_get(pv_lines, pv_li));
      if (pn_truthy(({ PVal _o4836 = pn_starts_with(pv_tr, pn_str("export fn ")); pn_truthy(_o4836) ? _o4836 : (pn_starts_with(pv_tr, pn_str("export let "))); }))) {
        PVal pv_sig = pv_tr;
        PVal pv_brace = pn_index_of(pv_sig, pn_str("{"));
        if (pn_truthy(({ PVal _l4837 = pv_brace; PVal _r4837 = pn_int(0LL); pn_bool(pn_cmp(_l4837, _r4837) > 0); }))) {
          pv_sig = pn_trim(pn_substring(pv_sig, pn_int(0LL), pv_brace));
        }
        (void)(pn_print((PVal[]){({ PVal _l4838 = pn_str("  "); PVal _r4838 = pv_sig; pn_add(_l4838, _r4838); })}, 1));
      }
      pv_li = ({ PVal _l4839 = pv_li; PVal _r4839 = pn_int(1LL); pn_add(_l4839, _r4839); });
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4840 = pv_cmd; PVal _r4840 = pn_str("fmt"); pn_bool(pn_eq(_l4840, _r4840)); }))) {
    PVal pv_formatted = pf_m13_format_source(pv_source);
    if (pn_truthy(pv_write_fmt)) {
      (void)(pn_write_file(pv_path, pv_formatted));
    } else {
      (void)(pn_print((PVal[]){pv_formatted}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_t0 = pn_now();
  pv_ctx = pf_m1_make_context(pv_path, pv_source);
  pv_tokens = pf_m2_tokenize(pv_ctx);
  if (pn_truthy(({ PVal _l4841 = pv_cmd; PVal _r4841 = pn_str("lex"); pn_bool(pn_eq(_l4841, _r4841)); }))) {
    PVal pv_k = pn_int(0LL);
    while (pn_truthy(({ PVal _l4842 = pv_k; PVal _r4842 = pn_len(pv_tokens); pn_bool(pn_cmp(_l4842, _r4842) < 0); }))) {
      PVal pv_tk = pn_get(pv_tokens, pv_k);
      (void)(pn_print((PVal[]){({ PVal _l4843 = ({ PVal _l4844 = ({ PVal _l4845 = ({ PVal _l4846 = ({ PVal _l4847 = ({ PVal _l4848 = pn_to_str(pn_get(pv_tk, pn_str("line"))); PVal _r4848 = pn_str(":"); pn_add(_l4848, _r4848); }); PVal _r4847 = pn_to_str(pn_get(pv_tk, pn_str("col"))); pn_add(_l4847, _r4847); }); PVal _r4846 = pn_str(" "); pn_add(_l4846, _r4846); }); PVal _r4845 = pn_get(pv_tk, pn_str("kind")); pn_add(_l4845, _r4845); }); PVal _r4844 = pn_str(" "); pn_add(_l4844, _r4844); }); PVal _r4843 = pn_get(pv_tk, pn_str("value")); pn_add(_l4843, _r4843); })}, 1));
      pv_k = ({ PVal _l4849 = pv_k; PVal _r4849 = pn_int(1LL); pn_add(_l4849, _r4849); });
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_prog = pf_m4_parse(pv_ctx, pv_tokens);
  if (pn_truthy(({ PVal _l4850 = pv_cmd; PVal _r4850 = pn_str("ast"); pn_bool(pn_eq(_l4850, _r4850)); }))) {
    (void)(pn_print((PVal[]){pf_m5_summarize_program(pv_prog)}, 1));
    (void)(pn_exit(pn_int(0LL)));
  }
  (void)(pf_m6_check(pv_ctx, pv_prog));
  pv_elapsed_ms = ({ PVal _l4851 = ({ PVal _l4852 = pn_now(); PVal _r4852 = pv_t0; pn_sub(_l4852, _r4852); }); PVal _r4851 = pn_float(1000.0); pn_mul(_l4851, _r4851); });
  if (pn_truthy(({ PVal _o4853 = ({ PVal _o4854 = ({ PVal _l4855 = pv_cmd; PVal _r4855 = pn_str("check"); pn_bool(pn_eq(_l4855, _r4855)); }); pn_truthy(_o4854) ? _o4854 : (({ PVal _l4856 = pv_cmd; PVal _r4856 = pn_str("lint"); pn_bool(pn_eq(_l4856, _r4856)); })); }); pn_truthy(_o4853) ? _o4853 : (({ PVal _l4857 = pv_cmd; PVal _r4857 = pn_str("verify"); pn_bool(pn_eq(_l4857, _r4857)); })); }))) {
    if (pn_truthy(pv_as_json)) {
      (void)(pn_print((PVal[]){pf_m1_format_json(pv_ctx, pv_elapsed_ms)}, 1));
    } else {
      PVal pv_report = pf_m1_format_human(pv_ctx);
      if (pn_truthy(({ PVal _l4858 = pn_len(pv_report); PVal _r4858 = pn_int(0LL); pn_bool(pn_cmp(_l4858, _r4858) > 0); }))) {
        (void)(pn_print((PVal[]){pv_report}, 1));
      }
      if (pn_truthy(pn_bool(!pn_truthy(pv_quiet)))) {
        (void)(pn_print((PVal[]){({ PVal _l4859 = ({ PVal _l4860 = ({ PVal _l4861 = ({ PVal _l4862 = ({ PVal _l4863 = ({ PVal _l4864 = ({ PVal _l4865 = ({ PVal _l4866 = ({ PVal _l4867 = pv_cmd; PVal _r4867 = pn_str(" "); pn_add(_l4867, _r4867); }); PVal _r4866 = pv_path; pn_add(_l4866, _r4866); }); PVal _r4865 = pn_str(" in "); pn_add(_l4865, _r4865); }); PVal _r4864 = pn_to_str(pv_elapsed_ms); pn_add(_l4864, _r4864); }); PVal _r4863 = pn_str(" ms \xe2\x80\x94 "); pn_add(_l4863, _r4863); }); PVal _r4862 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l4862, _r4862); }); PVal _r4861 = pn_str(" error(s), "); pn_add(_l4861, _r4861); }); PVal _r4860 = pn_to_str(pn_get(pv_ctx, pn_str("warnings"))); pn_add(_l4860, _r4860); }); PVal _r4859 = pn_str(" warning(s)"); pn_add(_l4859, _r4859); })}, 1));
      }
    }
    PVal pv_fail_warn = ({ PVal _a4868 = ({ PVal _o4869 = pv_strict; pn_truthy(_o4869) ? _o4869 : (({ PVal _l4870 = pv_cmd; PVal _r4870 = pn_str("verify"); pn_bool(pn_eq(_l4870, _r4870)); })); }); pn_truthy(_a4868) ? (({ PVal _l4871 = pn_get(pv_ctx, pn_str("warnings")); PVal _r4871 = pn_int(0LL); pn_bool(pn_cmp(_l4871, _r4871) > 0); })) : _a4868; });
    if (pn_truthy(({ PVal _o4872 = ({ PVal _l4873 = pn_get(pv_ctx, pn_str("errors")); PVal _r4873 = pn_int(0LL); pn_bool(pn_cmp(_l4873, _r4873) > 0); }); pn_truthy(_o4872) ? _o4872 : (pv_fail_warn); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4874 = pv_cmd; PVal _r4874 = pn_str("explain"); pn_bool(pn_eq(_l4874, _r4874)); }))) {
    if (pn_truthy(pv_as_json)) {
      (void)(pn_print((PVal[]){pf_m1_format_json(pv_ctx, pv_elapsed_ms)}, 1));
    } else {
      (void)(pn_print((PVal[]){({ PVal _l4875 = pn_str("# Explain: "); PVal _r4875 = pv_path; pn_add(_l4875, _r4875); })}, 1));
      (void)(pn_print((PVal[]){pf_m5_summarize_program(pv_prog)}, 1));
      (void)(pn_print((PVal[]){({ PVal _l4876 = ({ PVal _l4877 = ({ PVal _l4878 = ({ PVal _l4879 = ({ PVal _l4880 = ({ PVal _l4881 = pn_str("diagnostics: "); PVal _r4881 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l4881, _r4881); }); PVal _r4880 = pn_str(" error(s), "); pn_add(_l4880, _r4880); }); PVal _r4879 = pn_to_str(pn_get(pv_ctx, pn_str("warnings"))); pn_add(_l4879, _r4879); }); PVal _r4878 = pn_str(" warning(s) ("); pn_add(_l4878, _r4878); }); PVal _r4877 = pn_to_str(pv_elapsed_ms); pn_add(_l4877, _r4877); }); PVal _r4876 = pn_str(" ms)"); pn_add(_l4876, _r4876); })}, 1));
      PVal pv_report = pf_m1_format_human(pv_ctx);
      if (pn_truthy(({ PVal _l4882 = pn_len(pv_report); PVal _r4882 = pn_int(0LL); pn_bool(pn_cmp(_l4882, _r4882) > 0); }))) {
        (void)(pn_print((PVal[]){pv_report}, 1));
      }
    }
    if (pn_truthy(({ PVal _l4883 = pn_get(pv_ctx, pn_str("errors")); PVal _r4883 = pn_int(0LL); pn_bool(pn_cmp(_l4883, _r4883) > 0); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4884 = pn_get(pv_ctx, pn_str("errors")); PVal _r4884 = pn_int(0LL); pn_bool(pn_cmp(_l4884, _r4884) > 0); }))) {
    PVal pv_report = pf_m1_format_human(pv_ctx);
    if (pn_truthy(({ PVal _l4885 = pn_len(pv_report); PVal _r4885 = pn_int(0LL); pn_bool(pn_cmp(_l4885, _r4885) > 0); }))) {
      (void)(pn_print((PVal[]){pv_report}, 1));
    }
    (void)(pn_print((PVal[]){({ PVal _l4886 = ({ PVal _l4887 = ({ PVal _l4888 = ({ PVal _l4889 = pn_str("aborted before compile \xe2\x80\x94 "); PVal _r4889 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l4889, _r4889); }); PVal _r4888 = pn_str(" error(s) caught in "); pn_add(_l4888, _r4888); }); PVal _r4887 = pn_to_str(pv_elapsed_ms); pn_add(_l4887, _r4887); }); PVal _r4886 = pn_str(" ms"); pn_add(_l4886, _r4886); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  if (pn_truthy(({ PVal _l4890 = pv_cmd; PVal _r4890 = pn_str("emit-js"); pn_bool(pn_eq(_l4890, _r4890)); }))) {
    PVal pv_js_src = pf_m11_emit_js_bundle(pv_path);
    if (pn_truthy(({ PVal _l4891 = pv_out_path; PVal _r4891 = pn_str(""); pn_bool(!pn_eq(_l4891, _r4891)); }))) {
      (void)(pn_write_file(pv_out_path, pv_js_src));
    } else {
      (void)(pn_print((PVal[]){pv_js_src}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _o4892 = ({ PVal _l4893 = pv_cmd; PVal _r4893 = pn_str("web"); pn_bool(pn_eq(_l4893, _r4893)); }); pn_truthy(_o4892) ? _o4892 : (({ PVal _a4894 = ({ PVal _l4895 = pv_cmd; PVal _r4895 = pn_str("build"); pn_bool(pn_eq(_l4895, _r4895)); }); pn_truthy(_a4894) ? (pv_web_mode) : _a4894; })); }))) {
    PVal pv_target_html = pv_out_path;
    if (pn_truthy(({ PVal _l4896 = pv_target_html; PVal _r4896 = pn_str(""); pn_bool(pn_eq(_l4896, _r4896)); }))) {
      if (pn_truthy(pn_ends_with(pv_path, pn_str(".pn")))) {
        pv_target_html = ({ PVal _l4897 = pn_substring(pv_path, pn_int(0LL), ({ PVal _l4898 = pn_len(pv_path); PVal _r4898 = pn_int(3LL); pn_sub(_l4898, _r4898); })); PVal _r4897 = pn_str(".html"); pn_add(_l4897, _r4897); });
      } else {
        pv_target_html = ({ PVal _l4899 = pv_path; PVal _r4899 = pn_str(".html"); pn_add(_l4899, _r4899); });
      }
    }
    PVal pv_html = pf_m11_emit_web_bundle(pv_path, pv_web_title, pv_web_width, pv_web_height);
    (void)(pn_write_file(pv_target_html, pv_html));
    if (pn_truthy(pn_bool(!pn_truthy(pv_quiet)))) {
      (void)(pn_print((PVal[]){({ PVal _l4900 = ({ PVal _l4901 = ({ PVal _l4902 = ({ PVal _l4903 = pn_str("built "); PVal _r4903 = pv_target_html; pn_add(_l4903, _r4903); }); PVal _r4902 = pn_str(" ("); pn_add(_l4902, _r4902); }); PVal _r4901 = pn_to_str(pn_fs_size(pv_target_html)); pn_add(_l4901, _r4901); }); PVal _r4900 = pn_str(" bytes, WebGL2)"); pn_add(_l4900, _r4900); })}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4904 = pv_cmd; PVal _r4904 = pn_str("emit-c"); pn_bool(pn_eq(_l4904, _r4904)); }))) {
    PVal pv_c_src = pf_m7_emit_c(pv_prog);
    if (pn_truthy(({ PVal _l4905 = pv_out_path; PVal _r4905 = pn_str(""); pn_bool(!pn_eq(_l4905, _r4905)); }))) {
      (void)(pn_write_file(pv_out_path, pv_c_src));
    } else {
      (void)(pn_print((PVal[]){pv_c_src}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4906 = pv_cmd; PVal _r4906 = pn_str("emit-full"); pn_bool(pn_eq(_l4906, _r4906)); }))) {
    PVal pv_full_c = pf_m8_emit_full_bundle(pv_path);
    if (pn_truthy(({ PVal _l4907 = pv_out_path; PVal _r4907 = pn_str(""); pn_bool(!pn_eq(_l4907, _r4907)); }))) {
      (void)(pn_write_file(pv_out_path, pv_full_c));
    } else {
      (void)(pn_print((PVal[]){pv_full_c}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4908 = pv_cmd; PVal _r4908 = pn_str("build"); pn_bool(pn_eq(_l4908, _r4908)); }))) {
    PVal pv_target_bin = pv_out_path;
    if (pn_truthy(({ PVal _l4909 = pv_target_bin; PVal _r4909 = pn_str(""); pn_bool(pn_eq(_l4909, _r4909)); }))) {
      if (pn_truthy(pn_ends_with(pv_path, pn_str(".pn")))) {
        pv_target_bin = pn_substring(pv_path, pn_int(0LL), ({ PVal _l4910 = pn_len(pv_path); PVal _r4910 = pn_int(3LL); pn_sub(_l4910, _r4910); }));
      } else {
        pv_target_bin = ({ PVal _l4911 = pv_path; PVal _r4911 = pn_str(".out"); pn_add(_l4911, _r4911); });
      }
    }
    PVal pv_tmp_c = ({ PVal _l4912 = ({ PVal _l4913 = pn_str("/tmp/pano_cli_build_"); PVal _r4913 = pn_to_str(pn_getpid()); pn_add(_l4913, _r4913); }); PVal _r4912 = pn_str(".c"); pn_add(_l4912, _r4912); });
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
    PVal pv_bres = pn_process_run(({ PVal _l4914 = ({ PVal _l4915 = ({ PVal _l4916 = ({ PVal _l4917 = ({ PVal _l4918 = ({ PVal _l4919 = pn_str("gcc "); PVal _r4919 = pv_flags; pn_add(_l4919, _r4919); }); PVal _r4918 = pn_str(" "); pn_add(_l4918, _r4918); }); PVal _r4917 = pv_tmp_c; pn_add(_l4917, _r4917); }); PVal _r4916 = pn_str(" -lm -o "); pn_add(_l4916, _r4916); }); PVal _r4915 = pv_target_bin; pn_add(_l4915, _r4915); }); PVal _r4914 = pn_str(" 2>&1"); pn_add(_l4914, _r4914); }));
    (void)(pn_fs_remove(pv_tmp_c));
    if (pn_truthy(({ PVal _l4920 = pn_get(pv_bres, pn_str("code")); PVal _r4920 = pn_int(0LL); pn_bool(!pn_eq(_l4920, _r4920)); }))) {
      (void)(pn_print((PVal[]){({ PVal _l4921 = pn_str("error: C compile failed:\n"); PVal _r4921 = pn_get(pv_bres, pn_str("stdout")); pn_add(_l4921, _r4921); })}, 1));
      (void)(pn_exit(pn_int(1LL)));
    }
    if (pn_truthy(pn_bool(!pn_truthy(pv_quiet)))) {
      (void)(pn_print((PVal[]){({ PVal _l4922 = ({ PVal _l4923 = ({ PVal _l4924 = ({ PVal _l4925 = pn_str("built "); PVal _r4925 = pv_target_bin; pn_add(_l4925, _r4925); }); PVal _r4924 = pn_str(" ("); pn_add(_l4924, _r4924); }); PVal _r4923 = pn_to_str(pn_fs_size(pv_target_bin)); pn_add(_l4923, _r4923); }); PVal _r4922 = pn_str(" bytes)"); pn_add(_l4922, _r4922); })}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l4926 = pv_cmd; PVal _r4926 = pn_str("run"); pn_bool(pn_eq(_l4926, _r4926)); }))) {
    if (pn_truthy(pf_m7_can_emit_fast(pv_prog))) {
      PVal pv_rtc = ({ PVal _l4927 = ({ PVal _l4928 = pn_str("/tmp/pano_cli_run_"); PVal _r4928 = pn_to_str(pn_getpid()); pn_add(_l4928, _r4928); }); PVal _r4927 = pn_str(".c"); pn_add(_l4927, _r4927); });
      PVal pv_rtb = ({ PVal _l4929 = pn_str("/tmp/pano_cli_run_"); PVal _r4929 = pn_to_str(pn_getpid()); pn_add(_l4929, _r4929); });
      (void)(pn_write_file(pv_rtc, pf_m7_emit_c(pv_prog)));
      PVal pv_rcr = pn_process_run(({ PVal _l4930 = ({ PVal _l4931 = ({ PVal _l4932 = ({ PVal _l4933 = pn_str("gcc -O0 -pipe "); PVal _r4933 = pv_rtc; pn_add(_l4933, _r4933); }); PVal _r4932 = pn_str(" -lm -o "); pn_add(_l4932, _r4932); }); PVal _r4931 = pv_rtb; pn_add(_l4931, _r4931); }); PVal _r4930 = pn_str(" 2>&1"); pn_add(_l4930, _r4930); }));
      (void)(pn_fs_remove(pv_rtc));
      if (pn_truthy(({ PVal _l4934 = pn_get(pv_rcr, pn_str("code")); PVal _r4934 = pn_int(0LL); pn_bool(pn_eq(_l4934, _r4934)); }))) {
        PVal pv_rrr = pn_process_run(({ PVal _l4935 = pv_rtb; PVal _r4935 = pn_str(" 2>&1"); pn_add(_l4935, _r4935); }));
        (void)(pn_fs_remove(pv_rtb));
        (void)(pn_stdout_raw(pn_get(pv_rrr, pn_str("stdout"))));
        if (pn_truthy(({ PVal _l4936 = pn_get(pv_rrr, pn_str("code")); PVal _r4936 = pn_int(0LL); pn_bool(!pn_eq(_l4936, _r4936)); }))) {
          (void)(pn_exit(pn_int(1LL)));
        }
        (void)(pn_exit(pn_int(0LL)));
      }
      (void)(pn_fs_remove(pv_rtb));
    }
    (void)(pf_m10_execute(pv_prog));
    (void)(pn_exit(pn_int(0LL)));
  }
  (void)(pn_print((PVal[]){({ PVal _l4937 = ({ PVal _l4938 = pn_str("error: unknown command '"); PVal _r4938 = pv_cmd; pn_add(_l4938, _r4938); }); PVal _r4937 = pn_str("'"); pn_add(_l4937, _r4937); })}, 1));
  (void)(pf_print_usage());
  (void)(pn_exit(pn_int(2LL)));
  return 0;
}
