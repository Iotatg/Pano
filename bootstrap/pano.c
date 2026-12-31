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

static int pn_argc = 0;
static char **pn_argv = NULL;

typedef enum { PN_NULL=0, PN_BOOL, PN_INT, PN_FLOAT, PN_STR, PN_LIST, PN_DICT } PTag;
typedef struct PVal PVal;
typedef struct PStr { char *data; size_t len; } PStr;
typedef struct PList { PVal *items; int64_t len; int64_t cap; } PList;
typedef struct PEntry { PVal *key; PVal *val; } PEntry;
typedef struct PDict { PVal *keys; PVal *vals; int64_t len; int64_t cap; } PDict;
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
static PVal pn_null(void) { PVal v; v.tag = PN_NULL; v.u.i = 0; return v; }
static PVal pn_bool(int b) { PVal v; v.tag = PN_BOOL; v.u.i = b ? 1 : 0; return v; }
static PVal pn_int(int64_t i) { PVal v; v.tag = PN_INT; v.u.i = i; return v; }
static PVal pn_float(double f) { PVal v; v.tag = PN_FLOAT; v.u.f = f; return v; }
static PVal pn_str_n(const char *data, size_t len) {
  PStr *ps = (PStr*)malloc(sizeof(PStr));
  ps->data = (char*)malloc(len + 1);
  if (len > 0) memcpy(ps->data, data, len);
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
  pd->len = 0; pd->cap = 8;
  pd->keys = (PVal*)malloc(sizeof(PVal) * 8);
  pd->vals = (PVal*)malloc(sizeof(PVal) * 8);
  PVal v; v.tag = PN_DICT; v.u.d = pd; return v;
}
static int pn_truthy(PVal v) {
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
static PVal pn_dict_set(PVal dv, PVal k, PVal v) {
  if (dv.tag != PN_DICT) pn_die("dict set expects dict");
  PDict *pd = dv.u.d;
  for (int64_t i = 0; i < pd->len; i++) if (pn_eq(pd->keys[i], k)) { pd->vals[i] = v; return v; }
  if (pd->len >= pd->cap) { pd->cap *= 2; pd->keys = (PVal*)realloc(pd->keys, sizeof(PVal) * (size_t)pd->cap); pd->vals = (PVal*)realloc(pd->vals, sizeof(PVal) * (size_t)pd->cap); }
  pd->keys[pd->len] = k; pd->vals[pd->len] = v; pd->len++; return v;
}
static PVal pn_dict_get(PVal dv, PVal k) {
  if (dv.tag != PN_DICT) pn_die("dict get expects dict");
  PDict *pd = dv.u.d;
  for (int64_t i = 0; i < pd->len; i++) if (pn_eq(pd->keys[i], k)) return pd->vals[i];
  return pn_null();
}
static PVal pn_dict_has(PVal dv, PVal k) {
  if (dv.tag != PN_DICT) return pn_bool(0);
  PDict *pd = dv.u.d;
  for (int64_t i = 0; i < pd->len; i++) if (pn_eq(pd->keys[i], k)) return pn_bool(1);
  return pn_bool(0);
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
  putchar('\n'); return pn_null();
}
static double pn_num(PVal v) { if (v.tag == PN_INT) return (double)v.u.i; if (v.tag == PN_FLOAT) return v.u.f; pn_die("expected number"); return 0.0; }
static PVal pn_add(PVal a, PVal b) {
  if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i + b.u.i);
  if (a.tag == PN_STR || b.tag == PN_STR) {
    PVal sa = pn_to_str(a), sb = pn_to_str(b);
    size_t nl = sa.u.s->len + sb.u.s->len;
    char *buf = (char*)malloc(nl + 1);
    memcpy(buf, sa.u.s->data, sa.u.s->len); memcpy(buf + sa.u.s->len, sb.u.s->data, sb.u.s->len); buf[nl] = '\0';
    PVal r = pn_str_n(buf, nl); free(buf); return r;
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
static PVal pn_chr(PVal c) { char ch = (char)(c.u.i & 0xFF); return pn_str_n(&ch, 1); }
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
  if (sub.u.s->len == 0) return pn_int(0);
  const char *p = strstr(s.u.s->data, sub.u.s->data);
  if (!p) return pn_int(-1);
  return pn_int((int64_t)pn_utf8_len(s.u.s->data, (size_t)(p - s.u.s->data)));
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

static PVal pv_VERSION;
static PVal pv_argv;
static PVal pv_cmd;
static PVal pv_path;
static PVal pv_as_json;
static PVal pv_strict;
static PVal pv_quiet;
static PVal pv_write_fmt;
static PVal pv_out_path;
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
static PVal pf_env_get(PVal pv_rt, PVal pv_name);
static PVal pf_env_set(PVal pv_rt, PVal pv_name, PVal pv_value);
static PVal pf_run_block(PVal pv_rt, PVal pv_stmts);
static PVal pf_run_stmt(PVal pv_rt, PVal pv_s);
static PVal pf_eval_expr(PVal pv_rt, PVal pv_e);
static PVal pf_execute(PVal pv_prog);
static PVal pf_format_source(PVal pv_source);
static PVal pf_print_usage(void);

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
  PVal pv_out = pn_str("");
  PVal pv_i = pv_start;
  while (pn_truthy(({ PVal _l178 = pv_i; PVal _r178 = pv_end; pn_bool(pn_cmp(_l178, _r178) < 0); }))) {
    pv_out = ({ PVal _l179 = pv_out; PVal _r179 = pn_chr(pn_get(pv_raw, pv_i)); pn_add(_l179, _r179); });
    pv_i = ({ PVal _l180 = pv_i; PVal _r180 = pn_int(1LL); pn_add(_l180, _r180); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_tokenize(PVal pv_ctx) {
  PVal pv_raw = pn_utf8_bytes(pn_get(pv_ctx, pn_str("source")));
  PVal pv_n = pn_len(pv_raw);
  PVal pv_tokens = pn_list_new();
  PVal pv_i = pn_int(0LL);
  PVal pv_line = pn_int(1LL);
  PVal pv_col = pn_int(1LL);
  while (pn_truthy(({ PVal _l181 = pv_i; PVal _r181 = pv_n; pn_bool(pn_cmp(_l181, _r181) < 0); }))) {
    PVal pv_c = pn_get(pv_raw, pv_i);
    if (pn_truthy(({ PVal _o182 = ({ PVal _o183 = ({ PVal _l184 = pv_c; PVal _r184 = pn_int(32LL); pn_bool(pn_eq(_l184, _r184)); }); pn_truthy(_o183) ? _o183 : (({ PVal _l185 = pv_c; PVal _r185 = pn_int(9LL); pn_bool(pn_eq(_l185, _r185)); })); }); pn_truthy(_o182) ? _o182 : (({ PVal _l186 = pv_c; PVal _r186 = pn_int(13LL); pn_bool(pn_eq(_l186, _r186)); })); }))) {
      pv_i = ({ PVal _l187 = pv_i; PVal _r187 = pn_int(1LL); pn_add(_l187, _r187); });
      pv_col = ({ PVal _l188 = pv_col; PVal _r188 = pn_int(1LL); pn_add(_l188, _r188); });
      continue;
    }
    if (pn_truthy(({ PVal _l189 = pv_c; PVal _r189 = pn_int(10LL); pn_bool(pn_eq(_l189, _r189)); }))) {
      (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("NEWLINE"), pn_str("\\n"), pv_line, pv_col)));
      pv_i = ({ PVal _l190 = pv_i; PVal _r190 = pn_int(1LL); pn_add(_l190, _r190); });
      pv_line = ({ PVal _l191 = pv_line; PVal _r191 = pn_int(1LL); pn_add(_l191, _r191); });
      pv_col = pn_int(1LL);
      continue;
    }
    if (pn_truthy(({ PVal _o192 = ({ PVal _a193 = ({ PVal _a194 = ({ PVal _l195 = pv_c; PVal _r195 = pn_int(47LL); pn_bool(pn_eq(_l195, _r195)); }); pn_truthy(_a194) ? (({ PVal _l196 = ({ PVal _l197 = pv_i; PVal _r197 = pn_int(1LL); pn_add(_l197, _r197); }); PVal _r196 = pv_n; pn_bool(pn_cmp(_l196, _r196) < 0); })) : _a194; }); pn_truthy(_a193) ? (({ PVal _l198 = pn_get(pv_raw, ({ PVal _l199 = pv_i; PVal _r199 = pn_int(1LL); pn_add(_l199, _r199); })); PVal _r198 = pn_int(47LL); pn_bool(pn_eq(_l198, _r198)); })) : _a193; }); pn_truthy(_o192) ? _o192 : (({ PVal _l200 = pv_c; PVal _r200 = pn_int(35LL); pn_bool(pn_eq(_l200, _r200)); })); }))) {
      while (pn_truthy(({ PVal _a201 = ({ PVal _l202 = pv_i; PVal _r202 = pv_n; pn_bool(pn_cmp(_l202, _r202) < 0); }); pn_truthy(_a201) ? (({ PVal _l203 = pn_get(pv_raw, pv_i); PVal _r203 = pn_int(10LL); pn_bool(!pn_eq(_l203, _r203)); })) : _a201; }))) {
        pv_i = ({ PVal _l204 = pv_i; PVal _r204 = pn_int(1LL); pn_add(_l204, _r204); });
      }
      continue;
    }
    if (pn_truthy(({ PVal _a205 = ({ PVal _a206 = ({ PVal _l207 = pv_c; PVal _r207 = pn_int(47LL); pn_bool(pn_eq(_l207, _r207)); }); pn_truthy(_a206) ? (({ PVal _l208 = ({ PVal _l209 = pv_i; PVal _r209 = pn_int(1LL); pn_add(_l209, _r209); }); PVal _r208 = pv_n; pn_bool(pn_cmp(_l208, _r208) < 0); })) : _a206; }); pn_truthy(_a205) ? (({ PVal _l210 = pn_get(pv_raw, ({ PVal _l211 = pv_i; PVal _r211 = pn_int(1LL); pn_add(_l211, _r211); })); PVal _r210 = pn_int(42LL); pn_bool(pn_eq(_l210, _r210)); })) : _a205; }))) {
      PVal pv_start_line = pv_line;
      PVal pv_start_col = pv_col;
      pv_i = ({ PVal _l212 = pv_i; PVal _r212 = pn_int(2LL); pn_add(_l212, _r212); });
      pv_col = ({ PVal _l213 = pv_col; PVal _r213 = pn_int(2LL); pn_add(_l213, _r213); });
      PVal pv_closed = pn_bool(0);
      while (pn_truthy(({ PVal _l214 = ({ PVal _l215 = pv_i; PVal _r215 = pn_int(1LL); pn_add(_l215, _r215); }); PVal _r214 = pv_n; pn_bool(pn_cmp(_l214, _r214) < 0); }))) {
        if (pn_truthy(({ PVal _a216 = ({ PVal _l217 = pn_get(pv_raw, pv_i); PVal _r217 = pn_int(42LL); pn_bool(pn_eq(_l217, _r217)); }); pn_truthy(_a216) ? (({ PVal _l218 = pn_get(pv_raw, ({ PVal _l219 = pv_i; PVal _r219 = pn_int(1LL); pn_add(_l219, _r219); })); PVal _r218 = pn_int(47LL); pn_bool(pn_eq(_l218, _r218)); })) : _a216; }))) {
          pv_i = ({ PVal _l220 = pv_i; PVal _r220 = pn_int(2LL); pn_add(_l220, _r220); });
          pv_col = ({ PVal _l221 = pv_col; PVal _r221 = pn_int(2LL); pn_add(_l221, _r221); });
          pv_closed = pn_bool(1);
          break;
        }
        if (pn_truthy(({ PVal _l222 = pn_get(pv_raw, pv_i); PVal _r222 = pn_int(10LL); pn_bool(pn_eq(_l222, _r222)); }))) {
          pv_line = ({ PVal _l223 = pv_line; PVal _r223 = pn_int(1LL); pn_add(_l223, _r223); });
          pv_col = pn_int(1LL);
        } else {
          pv_col = ({ PVal _l224 = pv_col; PVal _r224 = pn_int(1LL); pn_add(_l224, _r224); });
        }
        pv_i = ({ PVal _l225 = pv_i; PVal _r225 = pn_int(1LL); pn_add(_l225, _r225); });
      }
      if (pn_truthy(pn_bool(!pn_truthy(pv_closed)))) {
        (void)(pf_report_error(pv_ctx, pn_str("E102"), pn_str("unterminated block comment"), pv_start_line, pv_start_col, pn_str("add closing '*/'")));
      }
      continue;
    }
    if (pn_truthy(({ PVal _l226 = pv_c; PVal _r226 = pn_int(34LL); pn_bool(pn_eq(_l226, _r226)); }))) {
      PVal pv_start_line = pv_line;
      PVal pv_start_col = pv_col;
      pv_i = ({ PVal _l227 = pv_i; PVal _r227 = pn_int(1LL); pn_add(_l227, _r227); });
      pv_col = ({ PVal _l228 = pv_col; PVal _r228 = pn_int(1LL); pn_add(_l228, _r228); });
      PVal pv_buf = pn_list_new();
      PVal pv_closed = pn_bool(0);
      while (pn_truthy(({ PVal _l229 = pv_i; PVal _r229 = pv_n; pn_bool(pn_cmp(_l229, _r229) < 0); }))) {
        PVal pv_sc = pn_get(pv_raw, pv_i);
        if (pn_truthy(({ PVal _a230 = ({ PVal _l231 = pv_sc; PVal _r231 = pn_int(92LL); pn_bool(pn_eq(_l231, _r231)); }); pn_truthy(_a230) ? (({ PVal _l232 = ({ PVal _l233 = pv_i; PVal _r233 = pn_int(1LL); pn_add(_l233, _r233); }); PVal _r232 = pv_n; pn_bool(pn_cmp(_l232, _r232) < 0); })) : _a230; }))) {
          PVal pv_nx = pn_get(pv_raw, ({ PVal _l234 = pv_i; PVal _r234 = pn_int(1LL); pn_add(_l234, _r234); }));
          if (pn_truthy(({ PVal _l235 = pv_nx; PVal _r235 = pn_int(110LL); pn_bool(pn_eq(_l235, _r235)); }))) {
            (void)(pn_list_push(pv_buf, pn_int(10LL)));
          } else {
            if (pn_truthy(({ PVal _l236 = pv_nx; PVal _r236 = pn_int(116LL); pn_bool(pn_eq(_l236, _r236)); }))) {
              (void)(pn_list_push(pv_buf, pn_int(9LL)));
            } else {
              if (pn_truthy(({ PVal _l237 = pv_nx; PVal _r237 = pn_int(114LL); pn_bool(pn_eq(_l237, _r237)); }))) {
                (void)(pn_list_push(pv_buf, pn_int(13LL)));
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
      PVal pv_text = pf_slice_ascii(pv_raw, pv_start, pv_i);
      if (pn_truthy(pv_is_float)) {
        (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("FLOAT"), pv_text, pv_line, pv_start_col)));
      } else {
        (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("INT"), pv_text, pv_line, pv_start_col)));
      }
      continue;
    }
    if (pn_truthy(({ PVal _o278 = ({ PVal _o279 = ({ PVal _a280 = ({ PVal _l281 = pv_c; PVal _r281 = pn_int(65LL); pn_bool(pn_cmp(_l281, _r281) >= 0); }); pn_truthy(_a280) ? (({ PVal _l282 = pv_c; PVal _r282 = pn_int(90LL); pn_bool(pn_cmp(_l282, _r282) <= 0); })) : _a280; }); pn_truthy(_o279) ? _o279 : (({ PVal _a283 = ({ PVal _l284 = pv_c; PVal _r284 = pn_int(97LL); pn_bool(pn_cmp(_l284, _r284) >= 0); }); pn_truthy(_a283) ? (({ PVal _l285 = pv_c; PVal _r285 = pn_int(122LL); pn_bool(pn_cmp(_l285, _r285) <= 0); })) : _a283; })); }); pn_truthy(_o278) ? _o278 : (({ PVal _l286 = pv_c; PVal _r286 = pn_int(95LL); pn_bool(pn_eq(_l286, _r286)); })); }))) {
      PVal pv_start = pv_i;
      PVal pv_start_col = pv_col;
      while (pn_truthy(({ PVal _l287 = pv_i; PVal _r287 = pv_n; pn_bool(pn_cmp(_l287, _r287) < 0); }))) {
        PVal pv_nc = pn_get(pv_raw, pv_i);
        if (pn_truthy(({ PVal _o288 = ({ PVal _o289 = ({ PVal _o290 = ({ PVal _a291 = ({ PVal _l292 = pv_nc; PVal _r292 = pn_int(65LL); pn_bool(pn_cmp(_l292, _r292) >= 0); }); pn_truthy(_a291) ? (({ PVal _l293 = pv_nc; PVal _r293 = pn_int(90LL); pn_bool(pn_cmp(_l293, _r293) <= 0); })) : _a291; }); pn_truthy(_o290) ? _o290 : (({ PVal _a294 = ({ PVal _l295 = pv_nc; PVal _r295 = pn_int(97LL); pn_bool(pn_cmp(_l295, _r295) >= 0); }); pn_truthy(_a294) ? (({ PVal _l296 = pv_nc; PVal _r296 = pn_int(122LL); pn_bool(pn_cmp(_l296, _r296) <= 0); })) : _a294; })); }); pn_truthy(_o289) ? _o289 : (({ PVal _a297 = ({ PVal _l298 = pv_nc; PVal _r298 = pn_int(48LL); pn_bool(pn_cmp(_l298, _r298) >= 0); }); pn_truthy(_a297) ? (({ PVal _l299 = pv_nc; PVal _r299 = pn_int(57LL); pn_bool(pn_cmp(_l299, _r299) <= 0); })) : _a297; })); }); pn_truthy(_o288) ? _o288 : (({ PVal _l300 = pv_nc; PVal _r300 = pn_int(95LL); pn_bool(pn_eq(_l300, _r300)); })); }))) {
          pv_i = ({ PVal _l301 = pv_i; PVal _r301 = pn_int(1LL); pn_add(_l301, _r301); });
          pv_col = ({ PVal _l302 = pv_col; PVal _r302 = pn_int(1LL); pn_add(_l302, _r302); });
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
    if (pn_truthy(({ PVal _a303 = ({ PVal _l304 = ({ PVal _l305 = pv_i; PVal _r305 = pn_int(1LL); pn_add(_l305, _r305); }); PVal _r304 = pv_n; pn_bool(pn_cmp(_l304, _r304) < 0); }); pn_truthy(_a303) ? (({ PVal _o306 = ({ PVal _o307 = ({ PVal _o308 = ({ PVal _o309 = ({ PVal _o310 = ({ PVal _o311 = ({ PVal _o312 = ({ PVal _o313 = ({ PVal _o314 = ({ PVal _l315 = pv_c; PVal _r315 = pn_int(61LL); pn_bool(pn_eq(_l315, _r315)); }); pn_truthy(_o314) ? _o314 : (({ PVal _l316 = pv_c; PVal _r316 = pn_int(33LL); pn_bool(pn_eq(_l316, _r316)); })); }); pn_truthy(_o313) ? _o313 : (({ PVal _l317 = pv_c; PVal _r317 = pn_int(60LL); pn_bool(pn_eq(_l317, _r317)); })); }); pn_truthy(_o312) ? _o312 : (({ PVal _l318 = pv_c; PVal _r318 = pn_int(62LL); pn_bool(pn_eq(_l318, _r318)); })); }); pn_truthy(_o311) ? _o311 : (({ PVal _l319 = pv_c; PVal _r319 = pn_int(45LL); pn_bool(pn_eq(_l319, _r319)); })); }); pn_truthy(_o310) ? _o310 : (({ PVal _l320 = pv_c; PVal _r320 = pn_int(43LL); pn_bool(pn_eq(_l320, _r320)); })); }); pn_truthy(_o309) ? _o309 : (({ PVal _l321 = pv_c; PVal _r321 = pn_int(42LL); pn_bool(pn_eq(_l321, _r321)); })); }); pn_truthy(_o308) ? _o308 : (({ PVal _l322 = pv_c; PVal _r322 = pn_int(47LL); pn_bool(pn_eq(_l322, _r322)); })); }); pn_truthy(_o307) ? _o307 : (({ PVal _l323 = pv_c; PVal _r323 = pn_int(38LL); pn_bool(pn_eq(_l323, _r323)); })); }); pn_truthy(_o306) ? _o306 : (({ PVal _l324 = pv_c; PVal _r324 = pn_int(124LL); pn_bool(pn_eq(_l324, _r324)); })); })) : _a303; }))) {
      PVal pv_d = pn_get(pv_raw, ({ PVal _l325 = pv_i; PVal _r325 = pn_int(1LL); pn_add(_l325, _r325); }));
      if (pn_truthy(({ PVal _o326 = ({ PVal _o327 = ({ PVal _o328 = ({ PVal _o329 = ({ PVal _o330 = ({ PVal _o331 = ({ PVal _o332 = ({ PVal _o333 = ({ PVal _o334 = ({ PVal _o335 = ({ PVal _o336 = ({ PVal _o337 = ({ PVal _o338 = ({ PVal _a339 = ({ PVal _l340 = pv_c; PVal _r340 = pn_int(61LL); pn_bool(pn_eq(_l340, _r340)); }); pn_truthy(_a339) ? (({ PVal _l341 = pv_d; PVal _r341 = pn_int(61LL); pn_bool(pn_eq(_l341, _r341)); })) : _a339; }); pn_truthy(_o338) ? _o338 : (({ PVal _a342 = ({ PVal _l343 = pv_c; PVal _r343 = pn_int(33LL); pn_bool(pn_eq(_l343, _r343)); }); pn_truthy(_a342) ? (({ PVal _l344 = pv_d; PVal _r344 = pn_int(61LL); pn_bool(pn_eq(_l344, _r344)); })) : _a342; })); }); pn_truthy(_o337) ? _o337 : (({ PVal _a345 = ({ PVal _l346 = pv_c; PVal _r346 = pn_int(60LL); pn_bool(pn_eq(_l346, _r346)); }); pn_truthy(_a345) ? (({ PVal _l347 = pv_d; PVal _r347 = pn_int(61LL); pn_bool(pn_eq(_l347, _r347)); })) : _a345; })); }); pn_truthy(_o336) ? _o336 : (({ PVal _a348 = ({ PVal _l349 = pv_c; PVal _r349 = pn_int(62LL); pn_bool(pn_eq(_l349, _r349)); }); pn_truthy(_a348) ? (({ PVal _l350 = pv_d; PVal _r350 = pn_int(61LL); pn_bool(pn_eq(_l350, _r350)); })) : _a348; })); }); pn_truthy(_o335) ? _o335 : (({ PVal _a351 = ({ PVal _l352 = pv_c; PVal _r352 = pn_int(45LL); pn_bool(pn_eq(_l352, _r352)); }); pn_truthy(_a351) ? (({ PVal _l353 = pv_d; PVal _r353 = pn_int(62LL); pn_bool(pn_eq(_l353, _r353)); })) : _a351; })); }); pn_truthy(_o334) ? _o334 : (({ PVal _a354 = ({ PVal _l355 = pv_c; PVal _r355 = pn_int(61LL); pn_bool(pn_eq(_l355, _r355)); }); pn_truthy(_a354) ? (({ PVal _l356 = pv_d; PVal _r356 = pn_int(62LL); pn_bool(pn_eq(_l356, _r356)); })) : _a354; })); }); pn_truthy(_o333) ? _o333 : (({ PVal _a357 = ({ PVal _l358 = pv_c; PVal _r358 = pn_int(43LL); pn_bool(pn_eq(_l358, _r358)); }); pn_truthy(_a357) ? (({ PVal _l359 = pv_d; PVal _r359 = pn_int(61LL); pn_bool(pn_eq(_l359, _r359)); })) : _a357; })); }); pn_truthy(_o332) ? _o332 : (({ PVal _a360 = ({ PVal _l361 = pv_c; PVal _r361 = pn_int(45LL); pn_bool(pn_eq(_l361, _r361)); }); pn_truthy(_a360) ? (({ PVal _l362 = pv_d; PVal _r362 = pn_int(61LL); pn_bool(pn_eq(_l362, _r362)); })) : _a360; })); }); pn_truthy(_o331) ? _o331 : (({ PVal _a363 = ({ PVal _l364 = pv_c; PVal _r364 = pn_int(42LL); pn_bool(pn_eq(_l364, _r364)); }); pn_truthy(_a363) ? (({ PVal _l365 = pv_d; PVal _r365 = pn_int(61LL); pn_bool(pn_eq(_l365, _r365)); })) : _a363; })); }); pn_truthy(_o330) ? _o330 : (({ PVal _a366 = ({ PVal _l367 = pv_c; PVal _r367 = pn_int(47LL); pn_bool(pn_eq(_l367, _r367)); }); pn_truthy(_a366) ? (({ PVal _l368 = pv_d; PVal _r368 = pn_int(61LL); pn_bool(pn_eq(_l368, _r368)); })) : _a366; })); }); pn_truthy(_o329) ? _o329 : (({ PVal _a369 = ({ PVal _l370 = pv_c; PVal _r370 = pn_int(38LL); pn_bool(pn_eq(_l370, _r370)); }); pn_truthy(_a369) ? (({ PVal _l371 = pv_d; PVal _r371 = pn_int(38LL); pn_bool(pn_eq(_l371, _r371)); })) : _a369; })); }); pn_truthy(_o328) ? _o328 : (({ PVal _a372 = ({ PVal _l373 = pv_c; PVal _r373 = pn_int(124LL); pn_bool(pn_eq(_l373, _r373)); }); pn_truthy(_a372) ? (({ PVal _l374 = pv_d; PVal _r374 = pn_int(124LL); pn_bool(pn_eq(_l374, _r374)); })) : _a372; })); }); pn_truthy(_o327) ? _o327 : (({ PVal _a375 = ({ PVal _l376 = pv_c; PVal _r376 = pn_int(43LL); pn_bool(pn_eq(_l376, _r376)); }); pn_truthy(_a375) ? (({ PVal _l377 = pv_d; PVal _r377 = pn_int(43LL); pn_bool(pn_eq(_l377, _r377)); })) : _a375; })); }); pn_truthy(_o326) ? _o326 : (({ PVal _a378 = ({ PVal _l379 = pv_c; PVal _r379 = pn_int(45LL); pn_bool(pn_eq(_l379, _r379)); }); pn_truthy(_a378) ? (({ PVal _l380 = pv_d; PVal _r380 = pn_int(45LL); pn_bool(pn_eq(_l380, _r380)); })) : _a378; })); }))) {
        (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("OP"), ({ PVal _l381 = pn_chr(pv_c); PVal _r381 = pn_chr(pv_d); pn_add(_l381, _r381); }), pv_line, pv_col)));
        pv_i = ({ PVal _l382 = pv_i; PVal _r382 = pn_int(2LL); pn_add(_l382, _r382); });
        pv_col = ({ PVal _l383 = pv_col; PVal _r383 = pn_int(2LL); pn_add(_l383, _r383); });
        continue;
      }
    }
    if (pn_truthy(({ PVal _o384 = ({ PVal _o385 = ({ PVal _o386 = ({ PVal _o387 = ({ PVal _o388 = ({ PVal _o389 = ({ PVal _o390 = ({ PVal _o391 = ({ PVal _o392 = ({ PVal _o393 = ({ PVal _o394 = ({ PVal _o395 = ({ PVal _o396 = ({ PVal _o397 = ({ PVal _o398 = ({ PVal _o399 = ({ PVal _o400 = ({ PVal _o401 = ({ PVal _o402 = ({ PVal _l403 = pv_c; PVal _r403 = pn_int(43LL); pn_bool(pn_eq(_l403, _r403)); }); pn_truthy(_o402) ? _o402 : (({ PVal _l404 = pv_c; PVal _r404 = pn_int(45LL); pn_bool(pn_eq(_l404, _r404)); })); }); pn_truthy(_o401) ? _o401 : (({ PVal _l405 = pv_c; PVal _r405 = pn_int(42LL); pn_bool(pn_eq(_l405, _r405)); })); }); pn_truthy(_o400) ? _o400 : (({ PVal _l406 = pv_c; PVal _r406 = pn_int(47LL); pn_bool(pn_eq(_l406, _r406)); })); }); pn_truthy(_o399) ? _o399 : (({ PVal _l407 = pv_c; PVal _r407 = pn_int(37LL); pn_bool(pn_eq(_l407, _r407)); })); }); pn_truthy(_o398) ? _o398 : (({ PVal _l408 = pv_c; PVal _r408 = pn_int(61LL); pn_bool(pn_eq(_l408, _r408)); })); }); pn_truthy(_o397) ? _o397 : (({ PVal _l409 = pv_c; PVal _r409 = pn_int(60LL); pn_bool(pn_eq(_l409, _r409)); })); }); pn_truthy(_o396) ? _o396 : (({ PVal _l410 = pv_c; PVal _r410 = pn_int(62LL); pn_bool(pn_eq(_l410, _r410)); })); }); pn_truthy(_o395) ? _o395 : (({ PVal _l411 = pv_c; PVal _r411 = pn_int(33LL); pn_bool(pn_eq(_l411, _r411)); })); }); pn_truthy(_o394) ? _o394 : (({ PVal _l412 = pv_c; PVal _r412 = pn_int(63LL); pn_bool(pn_eq(_l412, _r412)); })); }); pn_truthy(_o393) ? _o393 : (({ PVal _l413 = pv_c; PVal _r413 = pn_int(40LL); pn_bool(pn_eq(_l413, _r413)); })); }); pn_truthy(_o392) ? _o392 : (({ PVal _l414 = pv_c; PVal _r414 = pn_int(41LL); pn_bool(pn_eq(_l414, _r414)); })); }); pn_truthy(_o391) ? _o391 : (({ PVal _l415 = pv_c; PVal _r415 = pn_int(123LL); pn_bool(pn_eq(_l415, _r415)); })); }); pn_truthy(_o390) ? _o390 : (({ PVal _l416 = pv_c; PVal _r416 = pn_int(125LL); pn_bool(pn_eq(_l416, _r416)); })); }); pn_truthy(_o389) ? _o389 : (({ PVal _l417 = pv_c; PVal _r417 = pn_int(91LL); pn_bool(pn_eq(_l417, _r417)); })); }); pn_truthy(_o388) ? _o388 : (({ PVal _l418 = pv_c; PVal _r418 = pn_int(93LL); pn_bool(pn_eq(_l418, _r418)); })); }); pn_truthy(_o387) ? _o387 : (({ PVal _l419 = pv_c; PVal _r419 = pn_int(44LL); pn_bool(pn_eq(_l419, _r419)); })); }); pn_truthy(_o386) ? _o386 : (({ PVal _l420 = pv_c; PVal _r420 = pn_int(58LL); pn_bool(pn_eq(_l420, _r420)); })); }); pn_truthy(_o385) ? _o385 : (({ PVal _l421 = pv_c; PVal _r421 = pn_int(59LL); pn_bool(pn_eq(_l421, _r421)); })); }); pn_truthy(_o384) ? _o384 : (({ PVal _l422 = pv_c; PVal _r422 = pn_int(46LL); pn_bool(pn_eq(_l422, _r422)); })); }))) {
      (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("OP"), pn_chr(pv_c), pv_line, pv_col)));
      pv_i = ({ PVal _l423 = pv_i; PVal _r423 = pn_int(1LL); pn_add(_l423, _r423); });
      pv_col = ({ PVal _l424 = pv_col; PVal _r424 = pn_int(1LL); pn_add(_l424, _r424); });
      continue;
    }
    if (pn_truthy(({ PVal _l425 = pv_c; PVal _r425 = pn_int(128LL); pn_bool(pn_cmp(_l425, _r425) >= 0); }))) {
      pv_i = ({ PVal _l426 = pv_i; PVal _r426 = pn_int(1LL); pn_add(_l426, _r426); });
      pv_col = ({ PVal _l427 = pv_col; PVal _r427 = pn_int(1LL); pn_add(_l427, _r427); });
      continue;
    }
    (void)(pf_report_error(pv_ctx, pn_str("E103"), ({ PVal _l428 = ({ PVal _l429 = pn_str("unexpected character '"); PVal _r429 = pn_chr(pv_c); pn_add(_l429, _r429); }); PVal _r428 = pn_str("'"); pn_add(_l428, _r428); }), pv_line, pv_col, pn_str("remove or replace this character")));
    pv_i = ({ PVal _l430 = pv_i; PVal _r430 = pn_int(1LL); pn_add(_l430, _r430); });
    pv_col = ({ PVal _l431 = pv_col; PVal _r431 = pn_int(1LL); pn_add(_l431, _r431); });
  }
  (void)(pn_list_push(pv_tokens, pf_make_token(pn_str("EOF"), pn_str(""), pv_line, pv_col)));
  { PVal _rv = pv_tokens; return _rv; }
  return pn_null();
}

static PVal pf_make_parser(PVal pv_ctx, PVal pv_tokens) {
  { PVal _rv = ({ PVal _d432 = pn_dict_new(); pn_dict_set(_d432, pn_str("ctx"), pv_ctx); pn_dict_set(_d432, pn_str("tokens"), pv_tokens); pn_dict_set(_d432, pn_str("pos"), pn_int(0LL)); _d432; }); return _rv; }
  return pn_null();
}

static PVal pf_peek(PVal pv_p) {
  PVal pv_tokens = pn_get(pv_p, pn_str("tokens"));
  PVal pv_pos = pn_get(pv_p, pn_str("pos"));
  if (pn_truthy(({ PVal _l433 = pv_pos; PVal _r433 = pn_len(pv_tokens); pn_bool(pn_cmp(_l433, _r433) >= 0); }))) {
    { PVal _rv = pn_get(pv_tokens, ({ PVal _l434 = pn_len(pv_tokens); PVal _r434 = pn_int(1LL); pn_sub(_l434, _r434); })); return _rv; }
  }
  { PVal _rv = pn_get(pv_tokens, pv_pos); return _rv; }
  return pn_null();
}

static PVal pf_peek_nonl(PVal pv_p) {
  PVal pv_tokens = pn_get(pv_p, pn_str("tokens"));
  PVal pv_pos = pn_get(pv_p, pn_str("pos"));
  while (pn_truthy(({ PVal _a435 = ({ PVal _l436 = pv_pos; PVal _r436 = pn_len(pv_tokens); pn_bool(pn_cmp(_l436, _r436) < 0); }); pn_truthy(_a435) ? (({ PVal _l437 = pn_get(pn_get(pv_tokens, pv_pos), pn_str("kind")); PVal _r437 = pn_str("NEWLINE"); pn_bool(pn_eq(_l437, _r437)); })) : _a435; }))) {
    pv_pos = ({ PVal _l438 = pv_pos; PVal _r438 = pn_int(1LL); pn_add(_l438, _r438); });
  }
  if (pn_truthy(({ PVal _l439 = pv_pos; PVal _r439 = pn_len(pv_tokens); pn_bool(pn_cmp(_l439, _r439) >= 0); }))) {
    { PVal _rv = pn_get(pv_tokens, ({ PVal _l440 = pn_len(pv_tokens); PVal _r440 = pn_int(1LL); pn_sub(_l440, _r440); })); return _rv; }
  }
  { PVal _rv = pn_get(pv_tokens, pv_pos); return _rv; }
  return pn_null();
}

static PVal pf_advance(PVal pv_p) {
  PVal pv_t = pf_peek(pv_p);
  if (pn_truthy(({ PVal _l441 = pn_get(pv_p, pn_str("pos")); PVal _r441 = ({ PVal _l442 = pn_len(pn_get(pv_p, pn_str("tokens"))); PVal _r442 = pn_int(1LL); pn_sub(_l442, _r442); }); pn_bool(pn_cmp(_l441, _r441) < 0); }))) {
    pn_set(pv_p, pn_str("pos"), ({ PVal _l443 = pn_get(pv_p, pn_str("pos")); PVal _r443 = pn_int(1LL); pn_add(_l443, _r443); }));
  }
  { PVal _rv = pv_t; return _rv; }
  return pn_null();
}

static PVal pf_skip_newlines(PVal pv_p) {
  while (pn_truthy(({ PVal _o444 = ({ PVal _l445 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r445 = pn_str("NEWLINE"); pn_bool(pn_eq(_l445, _r445)); }); pn_truthy(_o444) ? _o444 : (({ PVal _a446 = ({ PVal _l447 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r447 = pn_str("OP"); pn_bool(pn_eq(_l447, _r447)); }); pn_truthy(_a446) ? (({ PVal _l448 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r448 = pn_str(";"); pn_bool(pn_eq(_l448, _r448)); })) : _a446; })); }))) {
    (void)(pf_advance(pv_p));
  }
  return pn_null();
}

static PVal pf_match_op(PVal pv_p, PVal pv_op) {
  PVal pv_t = pf_peek(pv_p);
  if (pn_truthy(({ PVal _a449 = ({ PVal _l450 = pn_get(pv_t, pn_str("kind")); PVal _r450 = pn_str("OP"); pn_bool(pn_eq(_l450, _r450)); }); pn_truthy(_a449) ? (({ PVal _l451 = pn_get(pv_t, pn_str("value")); PVal _r451 = pv_op; pn_bool(pn_eq(_l451, _r451)); })) : _a449; }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = pn_bool(1); return _rv; }
  }
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_match_kw(PVal pv_p, PVal pv_kw) {
  PVal pv_t = pf_peek(pv_p);
  if (pn_truthy(({ PVal _a452 = ({ PVal _l453 = pn_get(pv_t, pn_str("kind")); PVal _r453 = pn_str("KW"); pn_bool(pn_eq(_l453, _r453)); }); pn_truthy(_a452) ? (({ PVal _l454 = pn_get(pv_t, pn_str("value")); PVal _r454 = pv_kw; pn_bool(pn_eq(_l454, _r454)); })) : _a452; }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = pn_bool(1); return _rv; }
  }
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_expect_op(PVal pv_p, PVal pv_op, PVal pv_code, PVal pv_help) {
  PVal pv_t = pf_peek(pv_p);
  if (pn_truthy(({ PVal _a455 = ({ PVal _l456 = pn_get(pv_t, pn_str("kind")); PVal _r456 = pn_str("OP"); pn_bool(pn_eq(_l456, _r456)); }); pn_truthy(_a455) ? (({ PVal _l457 = pn_get(pv_t, pn_str("value")); PVal _r457 = pv_op; pn_bool(pn_eq(_l457, _r457)); })) : _a455; }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = pn_bool(1); return _rv; }
  }
  (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pv_code, ({ PVal _l458 = ({ PVal _l459 = ({ PVal _l460 = ({ PVal _l461 = pn_str("expected '"); PVal _r461 = pv_op; pn_add(_l461, _r461); }); PVal _r460 = pn_str("', found '"); pn_add(_l460, _r460); }); PVal _r459 = pn_get(pv_t, pn_str("value")); pn_add(_l459, _r459); }); PVal _r458 = pn_str("'"); pn_add(_l458, _r458); }), pn_get(pv_t, pn_str("line")), pn_get(pv_t, pn_str("col")), pv_help));
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_parse_type(PVal pv_p) {
  PVal pv_t = pf_peek(pv_p);
  if (pn_truthy(({ PVal _o462 = ({ PVal _l463 = pn_get(pv_t, pn_str("kind")); PVal _r463 = pn_str("IDENT"); pn_bool(pn_eq(_l463, _r463)); }); pn_truthy(_o462) ? _o462 : (({ PVal _l464 = pn_get(pv_t, pn_str("kind")); PVal _r464 = pn_str("KW"); pn_bool(pn_eq(_l464, _r464)); })); }))) {
    (void)(pf_advance(pv_p));
    PVal pv_name = pn_get(pv_t, pn_str("value"));
    if (pn_truthy(pf_match_op(pv_p, pn_str("<")))) {
      PVal pv_depth = pn_int(1LL);
      while (pn_truthy(({ PVal _a465 = ({ PVal _l466 = pv_depth; PVal _r466 = pn_int(0LL); pn_bool(pn_cmp(_l466, _r466) > 0); }); pn_truthy(_a465) ? (({ PVal _l467 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r467 = pn_str("EOF"); pn_bool(!pn_eq(_l467, _r467)); })) : _a465; }))) {
        PVal pv_cur = pf_advance(pv_p);
        if (pn_truthy(({ PVal _a468 = ({ PVal _l469 = pn_get(pv_cur, pn_str("kind")); PVal _r469 = pn_str("OP"); pn_bool(pn_eq(_l469, _r469)); }); pn_truthy(_a468) ? (({ PVal _l470 = pn_get(pv_cur, pn_str("value")); PVal _r470 = pn_str("<"); pn_bool(pn_eq(_l470, _r470)); })) : _a468; }))) {
          pv_depth = ({ PVal _l471 = pv_depth; PVal _r471 = pn_int(1LL); pn_add(_l471, _r471); });
        } else {
          if (pn_truthy(({ PVal _a472 = ({ PVal _l473 = pn_get(pv_cur, pn_str("kind")); PVal _r473 = pn_str("OP"); pn_bool(pn_eq(_l473, _r473)); }); pn_truthy(_a472) ? (({ PVal _l474 = pn_get(pv_cur, pn_str("value")); PVal _r474 = pn_str(">"); pn_bool(pn_eq(_l474, _r474)); })) : _a472; }))) {
            pv_depth = ({ PVal _l475 = pv_depth; PVal _r475 = pn_int(1LL); pn_sub(_l475, _r475); });
          }
        }
      }
    }
    { PVal _rv = pv_name; return _rv; }
  }
  (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l476 = ({ PVal _l477 = pn_str("expected type name, found '"); PVal _r477 = pn_get(pv_t, pn_str("value")); pn_add(_l477, _r477); }); PVal _r476 = pn_str("'"); pn_add(_l476, _r476); }), pn_get(pv_t, pn_str("line")), pn_get(pv_t, pn_str("col")), pn_str("use int, float, string, bool, array, dict, or any")));
  { PVal _rv = pn_str("any"); return _rv; }
  return pn_null();
}

static PVal pf_parse(PVal pv_ctx, PVal pv_tokens) {
  PVal pv_p = pf_make_parser(pv_ctx, pv_tokens);
  PVal pv_stmts = pn_list_new();
  (void)(pf_skip_newlines(pv_p));
  while (pn_truthy(({ PVal _l478 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r478 = pn_str("EOF"); pn_bool(!pn_eq(_l478, _r478)); }))) {
    PVal pv_before = pn_get(pv_p, pn_str("pos"));
    PVal pv_stmt = pf_parse_stmt(pv_p);
    if (pn_truthy(({ PVal _l479 = pv_stmt; PVal _r479 = pn_null(); pn_bool(!pn_eq(_l479, _r479)); }))) {
      (void)(pn_list_push(pv_stmts, pv_stmt));
    }
    if (pn_truthy(({ PVal _l480 = pn_get(pv_p, pn_str("pos")); PVal _r480 = pv_before; pn_bool(pn_eq(_l480, _r480)); }))) {
      (void)(pf_advance(pv_p));
    }
    (void)(pf_skip_newlines(pv_p));
  }
  { PVal _rv = ({ PVal _d481 = pn_dict_new(); pn_dict_set(_d481, pn_str("k"), pn_str("Program")); pn_dict_set(_d481, pn_str("stmts"), pv_stmts); _d481; }); return _rv; }
  return pn_null();
}

static PVal pf_parse_block(PVal pv_p) {
  if (pn_truthy(pn_bool(!pn_truthy(pf_expect_op(pv_p, pn_str("{"), pn_str("E202"), pn_str("blocks start with '{'")))))) {
    { PVal _rv = pn_list_new(); return _rv; }
  }
  PVal pv_stmts = pn_list_new();
  (void)(pf_skip_newlines(pv_p));
  while (pn_truthy(({ PVal _a482 = ({ PVal _l483 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r483 = pn_str("EOF"); pn_bool(!pn_eq(_l483, _r483)); }); pn_truthy(_a482) ? (pn_bool(!pn_truthy(({ PVal _a484 = ({ PVal _l485 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r485 = pn_str("OP"); pn_bool(pn_eq(_l485, _r485)); }); pn_truthy(_a484) ? (({ PVal _l486 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r486 = pn_str("}"); pn_bool(pn_eq(_l486, _r486)); })) : _a484; })))) : _a482; }))) {
    PVal pv_before = pn_get(pv_p, pn_str("pos"));
    PVal pv_stmt = pf_parse_stmt(pv_p);
    if (pn_truthy(({ PVal _l487 = pv_stmt; PVal _r487 = pn_null(); pn_bool(!pn_eq(_l487, _r487)); }))) {
      (void)(pn_list_push(pv_stmts, pv_stmt));
    }
    if (pn_truthy(({ PVal _l488 = pn_get(pv_p, pn_str("pos")); PVal _r488 = pv_before; pn_bool(pn_eq(_l488, _r488)); }))) {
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
  if (pn_truthy(({ PVal _l489 = pn_get(pv_t, pn_str("kind")); PVal _r489 = pn_str("KW"); pn_bool(pn_eq(_l489, _r489)); }))) {
    if (pn_truthy(({ PVal _l490 = pn_get(pv_t, pn_str("value")); PVal _r490 = pn_str("export"); pn_bool(pn_eq(_l490, _r490)); }))) {
      (void)(pf_advance(pv_p));
      { PVal _rv = pf_parse_stmt(pv_p); return _rv; }
    }
    if (pn_truthy(({ PVal _o491 = ({ PVal _o492 = ({ PVal _l493 = pn_get(pv_t, pn_str("value")); PVal _r493 = pn_str("let"); pn_bool(pn_eq(_l493, _r493)); }); pn_truthy(_o492) ? _o492 : (({ PVal _l494 = pn_get(pv_t, pn_str("value")); PVal _r494 = pn_str("var"); pn_bool(pn_eq(_l494, _r494)); })); }); pn_truthy(_o491) ? _o491 : (({ PVal _l495 = pn_get(pv_t, pn_str("value")); PVal _r495 = pn_str("const"); pn_bool(pn_eq(_l495, _r495)); })); }))) {
      PVal pv_kw = pn_get(pf_advance(pv_p), pn_str("value"));
      PVal pv_nt = pf_peek(pv_p);
      if (pn_truthy(({ PVal _l496 = pn_get(pv_nt, pn_str("kind")); PVal _r496 = pn_str("IDENT"); pn_bool(!pn_eq(_l496, _r496)); }))) {
        (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l497 = ({ PVal _l498 = pn_str("expected variable name after '"); PVal _r498 = pv_kw; pn_add(_l498, _r498); }); PVal _r497 = pn_str("'"); pn_add(_l497, _r497); }), pn_get(pv_nt, pn_str("line")), pn_get(pv_nt, pn_str("col")), pn_str("provide an identifier")));
        { PVal _rv = pn_null(); return _rv; }
      }
      PVal pv_name = pn_get(pf_advance(pv_p), pn_str("value"));
      PVal pv_ty = pn_str("");
      if (pn_truthy(pf_match_op(pv_p, pn_str(":")))) {
        pv_ty = pf_parse_type(pv_p);
      }
      (void)(pf_expect_op(pv_p, pn_str("="), pn_str("E201"), pn_str("initialize variable with '= <expr>'")));
      PVal pv_val = pf_parse_expr(pv_p);
      { PVal _rv = ({ PVal _d499 = pn_dict_new(); pn_dict_set(_d499, pn_str("k"), pn_str("Let")); pn_dict_set(_d499, pn_str("mutable"), ({ PVal _l500 = pv_kw; PVal _r500 = pn_str("var"); pn_bool(pn_eq(_l500, _r500)); })); pn_dict_set(_d499, pn_str("name"), pv_name); pn_dict_set(_d499, pn_str("ty"), pv_ty); pn_dict_set(_d499, pn_str("val"), pv_val); pn_dict_set(_d499, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d499, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d499; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l501 = pn_get(pv_t, pn_str("value")); PVal _r501 = pn_str("fn"); pn_bool(pn_eq(_l501, _r501)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_nt = pf_peek(pv_p);
      if (pn_truthy(({ PVal _l502 = pn_get(pv_nt, pn_str("kind")); PVal _r502 = pn_str("IDENT"); pn_bool(!pn_eq(_l502, _r502)); }))) {
        (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected function name after 'fn'"), pn_get(pv_nt, pn_str("line")), pn_get(pv_nt, pn_str("col")), pn_str("give the function a name")));
        { PVal _rv = pn_null(); return _rv; }
      }
      PVal pv_name = pn_get(pf_advance(pv_p), pn_str("value"));
      (void)(pf_expect_op(pv_p, pn_str("("), pn_str("E202"), pn_str("add parameter list '(...)'")));
      PVal pv_params = pn_list_new();
      while (pn_truthy(({ PVal _a503 = ({ PVal _l504 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r504 = pn_str("EOF"); pn_bool(!pn_eq(_l504, _r504)); }); pn_truthy(_a503) ? (pn_bool(!pn_truthy(({ PVal _a505 = ({ PVal _l506 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r506 = pn_str("OP"); pn_bool(pn_eq(_l506, _r506)); }); pn_truthy(_a505) ? (({ PVal _l507 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r507 = pn_str(")"); pn_bool(pn_eq(_l507, _r507)); })) : _a505; })))) : _a503; }))) {
        PVal pv_pt = pf_peek(pv_p);
        if (pn_truthy(({ PVal _l508 = pn_get(pv_pt, pn_str("kind")); PVal _r508 = pn_str("IDENT"); pn_bool(!pn_eq(_l508, _r508)); }))) {
          (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l509 = ({ PVal _l510 = pn_str("expected parameter name, found '"); PVal _r510 = pn_get(pv_pt, pn_str("value")); pn_add(_l510, _r510); }); PVal _r509 = pn_str("'"); pn_add(_l509, _r509); }), pn_get(pv_pt, pn_str("line")), pn_get(pv_pt, pn_str("col")), pn_str("use an identifier")));
          (void)(pf_advance(pv_p));
          break;
        }
        PVal pv_pname = pn_get(pf_advance(pv_p), pn_str("value"));
        PVal pv_pty = pn_str("any");
        if (pn_truthy(pf_match_op(pv_p, pn_str(":")))) {
          pv_pty = pf_parse_type(pv_p);
        }
        (void)(pn_list_push(pv_params, ({ PVal _d511 = pn_dict_new(); pn_dict_set(_d511, pn_str("name"), pv_pname); pn_dict_set(_d511, pn_str("ty"), pv_pty); pn_dict_set(_d511, pn_str("line"), pn_get(pv_pt, pn_str("line"))); pn_dict_set(_d511, pn_str("col"), pn_get(pv_pt, pn_str("col"))); _d511; })));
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
      { PVal _rv = ({ PVal _d512 = pn_dict_new(); pn_dict_set(_d512, pn_str("k"), pn_str("Fn")); pn_dict_set(_d512, pn_str("name"), pv_name); pn_dict_set(_d512, pn_str("params"), pv_params); pn_dict_set(_d512, pn_str("ret"), pv_ret); pn_dict_set(_d512, pn_str("body"), pv_body); pn_dict_set(_d512, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d512, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d512; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l513 = pn_get(pv_t, pn_str("value")); PVal _r513 = pn_str("struct"); pn_bool(pn_eq(_l513, _r513)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_nt = pf_peek(pv_p);
      if (pn_truthy(({ PVal _l514 = pn_get(pv_nt, pn_str("kind")); PVal _r514 = pn_str("IDENT"); pn_bool(!pn_eq(_l514, _r514)); }))) {
        (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected struct name"), pn_get(pv_nt, pn_str("line")), pn_get(pv_nt, pn_str("col")), pn_str("give the struct a name")));
        { PVal _rv = pn_null(); return _rv; }
      }
      PVal pv_sname = pn_get(pf_advance(pv_p), pn_str("value"));
      (void)(pf_expect_op(pv_p, pn_str("{"), pn_str("E202"), pn_str("open struct body with '{'")));
      PVal pv_fields = pn_list_new();
      (void)(pf_skip_newlines(pv_p));
      while (pn_truthy(({ PVal _a515 = ({ PVal _l516 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r516 = pn_str("EOF"); pn_bool(!pn_eq(_l516, _r516)); }); pn_truthy(_a515) ? (pn_bool(!pn_truthy(({ PVal _a517 = ({ PVal _l518 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r518 = pn_str("OP"); pn_bool(pn_eq(_l518, _r518)); }); pn_truthy(_a517) ? (({ PVal _l519 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r519 = pn_str("}"); pn_bool(pn_eq(_l519, _r519)); })) : _a517; })))) : _a515; }))) {
        PVal pv_ft = pf_peek(pv_p);
        if (pn_truthy(({ PVal _l520 = pn_get(pv_ft, pn_str("kind")); PVal _r520 = pn_str("IDENT"); pn_bool(!pn_eq(_l520, _r520)); }))) {
          (void)(pf_advance(pv_p));
          (void)(pf_skip_newlines(pv_p));
          continue;
        }
        PVal pv_fname = pn_get(pf_advance(pv_p), pn_str("value"));
        PVal pv_fty = pn_str("any");
        if (pn_truthy(pf_match_op(pv_p, pn_str(":")))) {
          pv_fty = pf_parse_type(pv_p);
        }
        (void)(pn_list_push(pv_fields, ({ PVal _d521 = pn_dict_new(); pn_dict_set(_d521, pn_str("name"), pv_fname); pn_dict_set(_d521, pn_str("ty"), pv_fty); pn_dict_set(_d521, pn_str("line"), pn_get(pv_ft, pn_str("line"))); pn_dict_set(_d521, pn_str("col"), pn_get(pv_ft, pn_str("col"))); _d521; })));
        (void)(pf_match_op(pv_p, pn_str(",")));
        (void)(pf_skip_newlines(pv_p));
      }
      (void)(pf_expect_op(pv_p, pn_str("}"), pn_str("E202"), pn_str("close struct body with '}'")));
      { PVal _rv = ({ PVal _d522 = pn_dict_new(); pn_dict_set(_d522, pn_str("k"), pn_str("Struct")); pn_dict_set(_d522, pn_str("name"), pv_sname); pn_dict_set(_d522, pn_str("fields"), pv_fields); pn_dict_set(_d522, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d522, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d522; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l523 = pn_get(pv_t, pn_str("value")); PVal _r523 = pn_str("return"); pn_bool(pn_eq(_l523, _r523)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_nxt = pf_peek(pv_p);
      PVal pv_val = pn_null();
      if (pn_truthy(({ PVal _a524 = ({ PVal _a525 = ({ PVal _l526 = pn_get(pv_nxt, pn_str("kind")); PVal _r526 = pn_str("NEWLINE"); pn_bool(!pn_eq(_l526, _r526)); }); pn_truthy(_a525) ? (({ PVal _l527 = pn_get(pv_nxt, pn_str("kind")); PVal _r527 = pn_str("EOF"); pn_bool(!pn_eq(_l527, _r527)); })) : _a525; }); pn_truthy(_a524) ? (pn_bool(!pn_truthy(({ PVal _a528 = ({ PVal _l529 = pn_get(pv_nxt, pn_str("kind")); PVal _r529 = pn_str("OP"); pn_bool(pn_eq(_l529, _r529)); }); pn_truthy(_a528) ? (({ PVal _o530 = ({ PVal _l531 = pn_get(pv_nxt, pn_str("value")); PVal _r531 = pn_str("}"); pn_bool(pn_eq(_l531, _r531)); }); pn_truthy(_o530) ? _o530 : (({ PVal _l532 = pn_get(pv_nxt, pn_str("value")); PVal _r532 = pn_str(";"); pn_bool(pn_eq(_l532, _r532)); })); })) : _a528; })))) : _a524; }))) {
        pv_val = pf_parse_expr(pv_p);
      }
      { PVal _rv = ({ PVal _d533 = pn_dict_new(); pn_dict_set(_d533, pn_str("k"), pn_str("Return")); pn_dict_set(_d533, pn_str("val"), pv_val); pn_dict_set(_d533, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d533, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d533; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l534 = pn_get(pv_t, pn_str("value")); PVal _r534 = pn_str("break"); pn_bool(pn_eq(_l534, _r534)); }))) {
      (void)(pf_advance(pv_p));
      { PVal _rv = ({ PVal _d535 = pn_dict_new(); pn_dict_set(_d535, pn_str("k"), pn_str("Break")); pn_dict_set(_d535, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d535, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d535; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l536 = pn_get(pv_t, pn_str("value")); PVal _r536 = pn_str("continue"); pn_bool(pn_eq(_l536, _r536)); }))) {
      (void)(pf_advance(pv_p));
      { PVal _rv = ({ PVal _d537 = pn_dict_new(); pn_dict_set(_d537, pn_str("k"), pn_str("Continue")); pn_dict_set(_d537, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d537, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d537; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l538 = pn_get(pv_t, pn_str("value")); PVal _r538 = pn_str("if"); pn_bool(pn_eq(_l538, _r538)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_cond = pf_parse_expr(pv_p);
      PVal pv_then_body = pf_parse_block(pv_p);
      PVal pv_else_body = pn_list_new();
      (void)(pf_skip_newlines(pv_p));
      if (pn_truthy(pf_match_kw(pv_p, pn_str("else")))) {
        if (pn_truthy(({ PVal _a539 = ({ PVal _l540 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r540 = pn_str("KW"); pn_bool(pn_eq(_l540, _r540)); }); pn_truthy(_a539) ? (({ PVal _l541 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r541 = pn_str("if"); pn_bool(pn_eq(_l541, _r541)); })) : _a539; }))) {
          PVal pv_elif_stmt = pf_parse_stmt(pv_p);
          if (pn_truthy(({ PVal _l542 = pv_elif_stmt; PVal _r542 = pn_null(); pn_bool(!pn_eq(_l542, _r542)); }))) {
            (void)(pn_list_push(pv_else_body, pv_elif_stmt));
          }
        } else {
          pv_else_body = pf_parse_block(pv_p);
        }
      }
      { PVal _rv = ({ PVal _d543 = pn_dict_new(); pn_dict_set(_d543, pn_str("k"), pn_str("If")); pn_dict_set(_d543, pn_str("cond"), pv_cond); pn_dict_set(_d543, pn_str("then"), pv_then_body); pn_dict_set(_d543, pn_str("else"), pv_else_body); pn_dict_set(_d543, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d543, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d543; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l544 = pn_get(pv_t, pn_str("value")); PVal _r544 = pn_str("while"); pn_bool(pn_eq(_l544, _r544)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_cond = pf_parse_expr(pv_p);
      PVal pv_body = pf_parse_block(pv_p);
      { PVal _rv = ({ PVal _d545 = pn_dict_new(); pn_dict_set(_d545, pn_str("k"), pn_str("While")); pn_dict_set(_d545, pn_str("cond"), pv_cond); pn_dict_set(_d545, pn_str("body"), pv_body); pn_dict_set(_d545, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d545, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d545; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l546 = pn_get(pv_t, pn_str("value")); PVal _r546 = pn_str("for"); pn_bool(pn_eq(_l546, _r546)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_vt = pf_peek(pv_p);
      if (pn_truthy(({ PVal _l547 = pn_get(pv_vt, pn_str("kind")); PVal _r547 = pn_str("IDENT"); pn_bool(!pn_eq(_l547, _r547)); }))) {
        (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected loop variable name"), pn_get(pv_vt, pn_str("line")), pn_get(pv_vt, pn_str("col")), pn_str("use 'for item in items { ... }'")));
        { PVal _rv = pn_null(); return _rv; }
      }
      PVal pv_vname = pn_get(pf_advance(pv_p), pn_str("value"));
      if (pn_truthy(pn_bool(!pn_truthy(pf_match_kw(pv_p, pn_str("in")))))) {
        PVal pv_it = pf_peek(pv_p);
        (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected 'in' after loop variable"), pn_get(pv_it, pn_str("line")), pn_get(pv_it, pn_str("col")), ({ PVal _l548 = ({ PVal _l549 = pn_str("use 'for "); PVal _r549 = pv_vname; pn_add(_l549, _r549); }); PVal _r548 = pn_str(" in <iter> { ... }'"); pn_add(_l548, _r548); })));
      }
      PVal pv_iter_expr = pf_parse_expr(pv_p);
      PVal pv_body = pf_parse_block(pv_p);
      { PVal _rv = ({ PVal _d550 = pn_dict_new(); pn_dict_set(_d550, pn_str("k"), pn_str("For")); pn_dict_set(_d550, pn_str("var"), pv_vname); pn_dict_set(_d550, pn_str("iter"), pv_iter_expr); pn_dict_set(_d550, pn_str("body"), pv_body); pn_dict_set(_d550, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d550, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d550; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l551 = pn_get(pv_t, pn_str("value")); PVal _r551 = pn_str("import"); pn_bool(pn_eq(_l551, _r551)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_names = pn_list_new();
      if (pn_truthy(pf_match_op(pv_p, pn_str("{")))) {
        (void)(pf_skip_newlines(pv_p));
        while (pn_truthy(({ PVal _a552 = ({ PVal _l553 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r553 = pn_str("EOF"); pn_bool(!pn_eq(_l553, _r553)); }); pn_truthy(_a552) ? (pn_bool(!pn_truthy(({ PVal _a554 = ({ PVal _l555 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r555 = pn_str("OP"); pn_bool(pn_eq(_l555, _r555)); }); pn_truthy(_a554) ? (({ PVal _l556 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r556 = pn_str("}"); pn_bool(pn_eq(_l556, _r556)); })) : _a554; })))) : _a552; }))) {
          PVal pv_it = pf_peek(pv_p);
          if (pn_truthy(({ PVal _o557 = ({ PVal _l558 = pn_get(pv_it, pn_str("kind")); PVal _r558 = pn_str("IDENT"); pn_bool(pn_eq(_l558, _r558)); }); pn_truthy(_o557) ? _o557 : (({ PVal _l559 = pn_get(pv_it, pn_str("kind")); PVal _r559 = pn_str("KW"); pn_bool(pn_eq(_l559, _r559)); })); }))) {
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
      while (pn_truthy(({ PVal _a560 = ({ PVal _l561 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r561 = pn_str("NEWLINE"); pn_bool(!pn_eq(_l561, _r561)); }); pn_truthy(_a560) ? (({ PVal _l562 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r562 = pn_str("EOF"); pn_bool(!pn_eq(_l562, _r562)); })) : _a560; }))) {
        PVal pv_pt = pf_advance(pv_p);
        if (pn_truthy(({ PVal _a563 = ({ PVal _l564 = pn_get(pv_pt, pn_str("kind")); PVal _r564 = pn_str("STR"); pn_bool(pn_eq(_l564, _r564)); }); pn_truthy(_a563) ? (({ PVal _l565 = pv_imp_path; PVal _r565 = pn_str(""); pn_bool(pn_eq(_l565, _r565)); })) : _a563; }))) {
          pv_imp_path = pn_get(pv_pt, pn_str("value"));
        }
      }
      { PVal _rv = ({ PVal _d566 = pn_dict_new(); pn_dict_set(_d566, pn_str("k"), pn_str("Import")); pn_dict_set(_d566, pn_str("names"), pv_names); pn_dict_set(_d566, pn_str("path"), pv_imp_path); pn_dict_set(_d566, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d566, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d566; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l567 = pn_get(pv_t, pn_str("value")); PVal _r567 = pn_str("try"); pn_bool(pn_eq(_l567, _r567)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_try_body = pf_parse_block(pv_p);
      (void)(pf_skip_newlines(pv_p));
      PVal pv_err_name = pn_str("err");
      PVal pv_catch_body = pn_list_new();
      if (pn_truthy(pf_match_kw(pv_p, pn_str("catch")))) {
        if (pn_truthy(({ PVal _l568 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r568 = pn_str("IDENT"); pn_bool(pn_eq(_l568, _r568)); }))) {
          pv_err_name = pn_get(pf_advance(pv_p), pn_str("value"));
        }
        pv_catch_body = pf_parse_block(pv_p);
      }
      { PVal _rv = ({ PVal _d569 = pn_dict_new(); pn_dict_set(_d569, pn_str("k"), pn_str("Try")); pn_dict_set(_d569, pn_str("body"), pv_try_body); pn_dict_set(_d569, pn_str("err"), pv_err_name); pn_dict_set(_d569, pn_str("catch"), pv_catch_body); pn_dict_set(_d569, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d569, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d569; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l570 = pn_get(pv_t, pn_str("value")); PVal _r570 = pn_str("throw"); pn_bool(pn_eq(_l570, _r570)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_val = pf_parse_expr(pv_p);
      { PVal _rv = ({ PVal _d571 = pn_dict_new(); pn_dict_set(_d571, pn_str("k"), pn_str("Throw")); pn_dict_set(_d571, pn_str("val"), pv_val); pn_dict_set(_d571, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d571, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d571; }); return _rv; }
    }
    if (pn_truthy(({ PVal _l572 = pn_get(pv_t, pn_str("value")); PVal _r572 = pn_str("assert"); pn_bool(pn_eq(_l572, _r572)); }))) {
      (void)(pf_advance(pv_p));
      PVal pv_val = pf_parse_expr(pv_p);
      { PVal _rv = ({ PVal _d573 = pn_dict_new(); pn_dict_set(_d573, pn_str("k"), pn_str("Assert")); pn_dict_set(_d573, pn_str("val"), pv_val); pn_dict_set(_d573, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d573, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d573; }); return _rv; }
    }
  }
  PVal pv_expr = pf_parse_expr(pv_p);
  PVal pv_nt = pf_peek(pv_p);
  if (pn_truthy(({ PVal _a574 = ({ PVal _l575 = pn_get(pv_nt, pn_str("kind")); PVal _r575 = pn_str("OP"); pn_bool(pn_eq(_l575, _r575)); }); pn_truthy(_a574) ? (({ PVal _o576 = ({ PVal _l577 = pn_get(pv_nt, pn_str("value")); PVal _r577 = pn_str("++"); pn_bool(pn_eq(_l577, _r577)); }); pn_truthy(_o576) ? _o576 : (({ PVal _l578 = pn_get(pv_nt, pn_str("value")); PVal _r578 = pn_str("--"); pn_bool(pn_eq(_l578, _r578)); })); })) : _a574; }))) {
    PVal pv_inc_op = pn_get(pf_advance(pv_p), pn_str("value"));
    if (pn_truthy(({ PVal _a579 = ({ PVal _a580 = ({ PVal _l581 = pn_get(pv_expr, pn_str("k")); PVal _r581 = pn_str("Ident"); pn_bool(!pn_eq(_l581, _r581)); }); pn_truthy(_a580) ? (({ PVal _l582 = pn_get(pv_expr, pn_str("k")); PVal _r582 = pn_str("Index"); pn_bool(!pn_eq(_l582, _r582)); })) : _a580; }); pn_truthy(_a579) ? (({ PVal _l583 = pn_get(pv_expr, pn_str("k")); PVal _r583 = pn_str("Field"); pn_bool(!pn_eq(_l583, _r583)); })) : _a579; }))) {
      (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E203"), ({ PVal _l584 = ({ PVal _l585 = pn_str("invalid target for '"); PVal _r585 = pv_inc_op; pn_add(_l585, _r585); }); PVal _r584 = pn_str("'"); pn_add(_l584, _r584); }), pn_get(pv_expr, pn_str("line")), pn_get(pv_expr, pn_str("col")), pn_str("use on a variable, index, or field")));
      { PVal _rv = pn_null(); return _rv; }
    }
    PVal pv_aop = pn_str("+=");
    if (pn_truthy(({ PVal _l586 = pv_inc_op; PVal _r586 = pn_str("--"); pn_bool(pn_eq(_l586, _r586)); }))) {
      pv_aop = pn_str("-=");
    }
    { PVal _rv = ({ PVal _d587 = pn_dict_new(); pn_dict_set(_d587, pn_str("k"), pn_str("Assign")); pn_dict_set(_d587, pn_str("op"), pv_aop); pn_dict_set(_d587, pn_str("target"), pv_expr); pn_dict_set(_d587, pn_str("val"), ({ PVal _d588 = pn_dict_new(); pn_dict_set(_d588, pn_str("k"), pn_str("Int")); pn_dict_set(_d588, pn_str("v"), pn_int(1LL)); pn_dict_set(_d588, pn_str("line"), pn_get(pv_nt, pn_str("line"))); pn_dict_set(_d588, pn_str("col"), pn_get(pv_nt, pn_str("col"))); _d588; })); pn_dict_set(_d587, pn_str("line"), pn_get(pv_nt, pn_str("line"))); pn_dict_set(_d587, pn_str("col"), pn_get(pv_nt, pn_str("col"))); _d587; }); return _rv; }
  }
  if (pn_truthy(({ PVal _a589 = ({ PVal _l590 = pn_get(pv_nt, pn_str("kind")); PVal _r590 = pn_str("OP"); pn_bool(pn_eq(_l590, _r590)); }); pn_truthy(_a589) ? (({ PVal _o591 = ({ PVal _o592 = ({ PVal _o593 = ({ PVal _o594 = ({ PVal _l595 = pn_get(pv_nt, pn_str("value")); PVal _r595 = pn_str("="); pn_bool(pn_eq(_l595, _r595)); }); pn_truthy(_o594) ? _o594 : (({ PVal _l596 = pn_get(pv_nt, pn_str("value")); PVal _r596 = pn_str("+="); pn_bool(pn_eq(_l596, _r596)); })); }); pn_truthy(_o593) ? _o593 : (({ PVal _l597 = pn_get(pv_nt, pn_str("value")); PVal _r597 = pn_str("-="); pn_bool(pn_eq(_l597, _r597)); })); }); pn_truthy(_o592) ? _o592 : (({ PVal _l598 = pn_get(pv_nt, pn_str("value")); PVal _r598 = pn_str("*="); pn_bool(pn_eq(_l598, _r598)); })); }); pn_truthy(_o591) ? _o591 : (({ PVal _l599 = pn_get(pv_nt, pn_str("value")); PVal _r599 = pn_str("/="); pn_bool(pn_eq(_l599, _r599)); })); })) : _a589; }))) {
    PVal pv_op = pn_get(pf_advance(pv_p), pn_str("value"));
    PVal pv_rhs = pf_parse_expr(pv_p);
    if (pn_truthy(({ PVal _a600 = ({ PVal _a601 = ({ PVal _l602 = pn_get(pv_expr, pn_str("k")); PVal _r602 = pn_str("Ident"); pn_bool(!pn_eq(_l602, _r602)); }); pn_truthy(_a601) ? (({ PVal _l603 = pn_get(pv_expr, pn_str("k")); PVal _r603 = pn_str("Index"); pn_bool(!pn_eq(_l603, _r603)); })) : _a601; }); pn_truthy(_a600) ? (({ PVal _l604 = pn_get(pv_expr, pn_str("k")); PVal _r604 = pn_str("Field"); pn_bool(!pn_eq(_l604, _r604)); })) : _a600; }))) {
      (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E203"), pn_str("invalid assignment target"), pn_get(pv_expr, pn_str("line")), pn_get(pv_expr, pn_str("col")), pn_str("assign to a variable, index, or field")));
      { PVal _rv = pn_null(); return _rv; }
    }
    { PVal _rv = ({ PVal _d605 = pn_dict_new(); pn_dict_set(_d605, pn_str("k"), pn_str("Assign")); pn_dict_set(_d605, pn_str("op"), pv_op); pn_dict_set(_d605, pn_str("target"), pv_expr); pn_dict_set(_d605, pn_str("val"), pv_rhs); pn_dict_set(_d605, pn_str("line"), pn_get(pv_nt, pn_str("line"))); pn_dict_set(_d605, pn_str("col"), pn_get(pv_nt, pn_str("col"))); _d605; }); return _rv; }
  }
  { PVal _rv = ({ PVal _d606 = pn_dict_new(); pn_dict_set(_d606, pn_str("k"), pn_str("ExprStmt")); pn_dict_set(_d606, pn_str("expr"), pv_expr); pn_dict_set(_d606, pn_str("line"), pn_get(pv_expr, pn_str("line"))); pn_dict_set(_d606, pn_str("col"), pn_get(pv_expr, pn_str("col"))); _d606; }); return _rv; }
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
    if (pn_truthy(({ PVal _o607 = ({ PVal _a608 = ({ PVal _l609 = pn_get(pv_nxt, pn_str("kind")); PVal _r609 = pn_str("KW"); pn_bool(pn_eq(_l609, _r609)); }); pn_truthy(_a608) ? (({ PVal _l610 = pn_get(pv_nxt, pn_str("value")); PVal _r610 = pn_str("or"); pn_bool(pn_eq(_l610, _r610)); })) : _a608; }); pn_truthy(_o607) ? _o607 : (({ PVal _a611 = ({ PVal _l612 = pn_get(pv_nxt, pn_str("kind")); PVal _r612 = pn_str("OP"); pn_bool(pn_eq(_l612, _r612)); }); pn_truthy(_a611) ? (({ PVal _l613 = pn_get(pv_nxt, pn_str("value")); PVal _r613 = pn_str("||"); pn_bool(pn_eq(_l613, _r613)); })) : _a611; })); }))) {
      (void)(pf_skip_newlines(pv_p));
      PVal pv_op = pf_advance(pv_p);
      (void)(pf_skip_newlines(pv_p));
      PVal pv_right = pf_parse_and(pv_p);
      pv_left = ({ PVal _d614 = pn_dict_new(); pn_dict_set(_d614, pn_str("k"), pn_str("Bin")); pn_dict_set(_d614, pn_str("op"), pn_str("or")); pn_dict_set(_d614, pn_str("l"), pv_left); pn_dict_set(_d614, pn_str("r"), pv_right); pn_dict_set(_d614, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d614, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d614; });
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
    if (pn_truthy(({ PVal _o615 = ({ PVal _a616 = ({ PVal _l617 = pn_get(pv_nxt, pn_str("kind")); PVal _r617 = pn_str("KW"); pn_bool(pn_eq(_l617, _r617)); }); pn_truthy(_a616) ? (({ PVal _l618 = pn_get(pv_nxt, pn_str("value")); PVal _r618 = pn_str("and"); pn_bool(pn_eq(_l618, _r618)); })) : _a616; }); pn_truthy(_o615) ? _o615 : (({ PVal _a619 = ({ PVal _l620 = pn_get(pv_nxt, pn_str("kind")); PVal _r620 = pn_str("OP"); pn_bool(pn_eq(_l620, _r620)); }); pn_truthy(_a619) ? (({ PVal _l621 = pn_get(pv_nxt, pn_str("value")); PVal _r621 = pn_str("&&"); pn_bool(pn_eq(_l621, _r621)); })) : _a619; })); }))) {
      (void)(pf_skip_newlines(pv_p));
      PVal pv_op = pf_advance(pv_p);
      (void)(pf_skip_newlines(pv_p));
      PVal pv_right = pf_parse_eq(pv_p);
      pv_left = ({ PVal _d622 = pn_dict_new(); pn_dict_set(_d622, pn_str("k"), pn_str("Bin")); pn_dict_set(_d622, pn_str("op"), pn_str("and")); pn_dict_set(_d622, pn_str("l"), pv_left); pn_dict_set(_d622, pn_str("r"), pv_right); pn_dict_set(_d622, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d622, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d622; });
    } else {
      break;
    }
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_parse_eq(PVal pv_p) {
  PVal pv_left = pf_parse_cmp(pv_p);
  while (pn_truthy(({ PVal _a623 = ({ PVal _l624 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r624 = pn_str("OP"); pn_bool(pn_eq(_l624, _r624)); }); pn_truthy(_a623) ? (({ PVal _o625 = ({ PVal _l626 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r626 = pn_str("=="); pn_bool(pn_eq(_l626, _r626)); }); pn_truthy(_o625) ? _o625 : (({ PVal _l627 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r627 = pn_str("!="); pn_bool(pn_eq(_l627, _r627)); })); })) : _a623; }))) {
    PVal pv_op = pf_advance(pv_p);
    PVal pv_right = pf_parse_cmp(pv_p);
    pv_left = ({ PVal _d628 = pn_dict_new(); pn_dict_set(_d628, pn_str("k"), pn_str("Bin")); pn_dict_set(_d628, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d628, pn_str("l"), pv_left); pn_dict_set(_d628, pn_str("r"), pv_right); pn_dict_set(_d628, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d628, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d628; });
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_parse_cmp(PVal pv_p) {
  PVal pv_left = pf_parse_add(pv_p);
  while (pn_truthy(({ PVal _a629 = ({ PVal _l630 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r630 = pn_str("OP"); pn_bool(pn_eq(_l630, _r630)); }); pn_truthy(_a629) ? (({ PVal _o631 = ({ PVal _o632 = ({ PVal _o633 = ({ PVal _l634 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r634 = pn_str("<"); pn_bool(pn_eq(_l634, _r634)); }); pn_truthy(_o633) ? _o633 : (({ PVal _l635 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r635 = pn_str("<="); pn_bool(pn_eq(_l635, _r635)); })); }); pn_truthy(_o632) ? _o632 : (({ PVal _l636 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r636 = pn_str(">"); pn_bool(pn_eq(_l636, _r636)); })); }); pn_truthy(_o631) ? _o631 : (({ PVal _l637 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r637 = pn_str(">="); pn_bool(pn_eq(_l637, _r637)); })); })) : _a629; }))) {
    PVal pv_op = pf_advance(pv_p);
    PVal pv_right = pf_parse_add(pv_p);
    pv_left = ({ PVal _d638 = pn_dict_new(); pn_dict_set(_d638, pn_str("k"), pn_str("Bin")); pn_dict_set(_d638, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d638, pn_str("l"), pv_left); pn_dict_set(_d638, pn_str("r"), pv_right); pn_dict_set(_d638, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d638, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d638; });
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_parse_add(PVal pv_p) {
  PVal pv_left = pf_parse_mul(pv_p);
  while (pn_truthy(pn_bool(1))) {
    PVal pv_nxt = pf_peek_nonl(pv_p);
    if (pn_truthy(({ PVal _a639 = ({ PVal _l640 = pn_get(pv_nxt, pn_str("kind")); PVal _r640 = pn_str("OP"); pn_bool(pn_eq(_l640, _r640)); }); pn_truthy(_a639) ? (({ PVal _o641 = ({ PVal _l642 = pn_get(pv_nxt, pn_str("value")); PVal _r642 = pn_str("+"); pn_bool(pn_eq(_l642, _r642)); }); pn_truthy(_o641) ? _o641 : (({ PVal _l643 = pn_get(pv_nxt, pn_str("value")); PVal _r643 = pn_str("-"); pn_bool(pn_eq(_l643, _r643)); })); })) : _a639; }))) {
      if (pn_truthy(({ PVal _a644 = ({ PVal _l645 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r645 = pn_str("NEWLINE"); pn_bool(pn_eq(_l645, _r645)); }); pn_truthy(_a644) ? (({ PVal _l646 = pn_get(pv_nxt, pn_str("value")); PVal _r646 = pn_str("-"); pn_bool(pn_eq(_l646, _r646)); })) : _a644; }))) {
        break;
      }
      (void)(pf_skip_newlines(pv_p));
      PVal pv_op = pf_advance(pv_p);
      (void)(pf_skip_newlines(pv_p));
      PVal pv_right = pf_parse_mul(pv_p);
      pv_left = ({ PVal _d647 = pn_dict_new(); pn_dict_set(_d647, pn_str("k"), pn_str("Bin")); pn_dict_set(_d647, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d647, pn_str("l"), pv_left); pn_dict_set(_d647, pn_str("r"), pv_right); pn_dict_set(_d647, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d647, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d647; });
    } else {
      break;
    }
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_parse_mul(PVal pv_p) {
  PVal pv_left = pf_parse_unary(pv_p);
  while (pn_truthy(({ PVal _o648 = ({ PVal _a649 = ({ PVal _l650 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r650 = pn_str("OP"); pn_bool(pn_eq(_l650, _r650)); }); pn_truthy(_a649) ? (({ PVal _o651 = ({ PVal _o652 = ({ PVal _l653 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r653 = pn_str("*"); pn_bool(pn_eq(_l653, _r653)); }); pn_truthy(_o652) ? _o652 : (({ PVal _l654 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r654 = pn_str("/"); pn_bool(pn_eq(_l654, _r654)); })); }); pn_truthy(_o651) ? _o651 : (({ PVal _l655 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r655 = pn_str("%"); pn_bool(pn_eq(_l655, _r655)); })); })) : _a649; }); pn_truthy(_o648) ? _o648 : (({ PVal _a656 = ({ PVal _l657 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r657 = pn_str("KW"); pn_bool(pn_eq(_l657, _r657)); }); pn_truthy(_a656) ? (({ PVal _l658 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r658 = pn_str("div"); pn_bool(pn_eq(_l658, _r658)); })) : _a656; })); }))) {
    PVal pv_op = pf_advance(pv_p);
    PVal pv_right = pf_parse_unary(pv_p);
    pv_left = ({ PVal _d659 = pn_dict_new(); pn_dict_set(_d659, pn_str("k"), pn_str("Bin")); pn_dict_set(_d659, pn_str("op"), pn_get(pv_op, pn_str("value"))); pn_dict_set(_d659, pn_str("l"), pv_left); pn_dict_set(_d659, pn_str("r"), pv_right); pn_dict_set(_d659, pn_str("line"), pn_get(pv_op, pn_str("line"))); pn_dict_set(_d659, pn_str("col"), pn_get(pv_op, pn_str("col"))); _d659; });
  }
  { PVal _rv = pv_left; return _rv; }
  return pn_null();
}

static PVal pf_parse_unary(PVal pv_p) {
  PVal pv_t = pf_peek(pv_p);
  if (pn_truthy(({ PVal _o660 = ({ PVal _a661 = ({ PVal _l662 = pn_get(pv_t, pn_str("kind")); PVal _r662 = pn_str("OP"); pn_bool(pn_eq(_l662, _r662)); }); pn_truthy(_a661) ? (({ PVal _o663 = ({ PVal _l664 = pn_get(pv_t, pn_str("value")); PVal _r664 = pn_str("-"); pn_bool(pn_eq(_l664, _r664)); }); pn_truthy(_o663) ? _o663 : (({ PVal _l665 = pn_get(pv_t, pn_str("value")); PVal _r665 = pn_str("!"); pn_bool(pn_eq(_l665, _r665)); })); })) : _a661; }); pn_truthy(_o660) ? _o660 : (({ PVal _a666 = ({ PVal _l667 = pn_get(pv_t, pn_str("kind")); PVal _r667 = pn_str("KW"); pn_bool(pn_eq(_l667, _r667)); }); pn_truthy(_a666) ? (({ PVal _l668 = pn_get(pv_t, pn_str("value")); PVal _r668 = pn_str("not"); pn_bool(pn_eq(_l668, _r668)); })) : _a666; })); }))) {
    (void)(pf_advance(pv_p));
    PVal pv_inner = pf_parse_unary(pv_p);
    PVal pv_op = pn_get(pv_t, pn_str("value"));
    if (pn_truthy(({ PVal _l669 = pv_op; PVal _r669 = pn_str("!"); pn_bool(pn_eq(_l669, _r669)); }))) {
      pv_op = pn_str("not");
    }
    { PVal _rv = ({ PVal _d670 = pn_dict_new(); pn_dict_set(_d670, pn_str("k"), pn_str("Un")); pn_dict_set(_d670, pn_str("op"), pv_op); pn_dict_set(_d670, pn_str("e"), pv_inner); pn_dict_set(_d670, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d670, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d670; }); return _rv; }
  }
  { PVal _rv = pf_parse_postfix(pv_p); return _rv; }
  return pn_null();
}

static PVal pf_parse_postfix(PVal pv_p) {
  PVal pv_expr = pf_parse_primary(pv_p);
  while (pn_truthy(pn_bool(1))) {
    if (pn_truthy(pf_match_op(pv_p, pn_str("(")))) {
      PVal pv_call_args = pn_list_new();
      while (pn_truthy(({ PVal _a671 = ({ PVal _l672 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r672 = pn_str("EOF"); pn_bool(!pn_eq(_l672, _r672)); }); pn_truthy(_a671) ? (pn_bool(!pn_truthy(({ PVal _a673 = ({ PVal _l674 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r674 = pn_str("OP"); pn_bool(pn_eq(_l674, _r674)); }); pn_truthy(_a673) ? (({ PVal _l675 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r675 = pn_str(")"); pn_bool(pn_eq(_l675, _r675)); })) : _a673; })))) : _a671; }))) {
        (void)(pn_list_push(pv_call_args, pf_parse_expr(pv_p)));
        if (pn_truthy(pn_bool(!pn_truthy(pf_match_op(pv_p, pn_str(",")))))) {
          break;
        }
      }
      (void)(pf_expect_op(pv_p, pn_str(")"), pn_str("E202"), pn_str("close argument list with ')'")));
      pv_expr = ({ PVal _d676 = pn_dict_new(); pn_dict_set(_d676, pn_str("k"), pn_str("Call")); pn_dict_set(_d676, pn_str("callee"), pv_expr); pn_dict_set(_d676, pn_str("args"), pv_call_args); pn_dict_set(_d676, pn_str("line"), pn_get(pv_expr, pn_str("line"))); pn_dict_set(_d676, pn_str("col"), pn_get(pv_expr, pn_str("col"))); _d676; });
    } else {
      if (pn_truthy(pf_match_op(pv_p, pn_str("[")))) {
        PVal pv_idx = pf_parse_expr(pv_p);
        (void)(pf_expect_op(pv_p, pn_str("]"), pn_str("E202"), pn_str("close index with ']'")));
        pv_expr = ({ PVal _d677 = pn_dict_new(); pn_dict_set(_d677, pn_str("k"), pn_str("Index")); pn_dict_set(_d677, pn_str("obj"), pv_expr); pn_dict_set(_d677, pn_str("idx"), pv_idx); pn_dict_set(_d677, pn_str("line"), pn_get(pv_expr, pn_str("line"))); pn_dict_set(_d677, pn_str("col"), pn_get(pv_expr, pn_str("col"))); _d677; });
      } else {
        if (pn_truthy(pf_match_op(pv_p, pn_str(".")))) {
          PVal pv_mt = pf_peek(pv_p);
          if (pn_truthy(({ PVal _a678 = ({ PVal _l679 = pn_get(pv_mt, pn_str("kind")); PVal _r679 = pn_str("IDENT"); pn_bool(!pn_eq(_l679, _r679)); }); pn_truthy(_a678) ? (({ PVal _l680 = pn_get(pv_mt, pn_str("kind")); PVal _r680 = pn_str("KW"); pn_bool(!pn_eq(_l680, _r680)); })) : _a678; }))) {
            (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), pn_str("expected member name after '.'"), pn_get(pv_mt, pn_str("line")), pn_get(pv_mt, pn_str("col")), pn_str("provide a field or method name")));
            break;
          }
          PVal pv_mname = pn_get(pf_advance(pv_p), pn_str("value"));
          if (pn_truthy(pf_match_op(pv_p, pn_str("(")))) {
            PVal pv_margs = pn_list_new();
            while (pn_truthy(({ PVal _a681 = ({ PVal _l682 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r682 = pn_str("EOF"); pn_bool(!pn_eq(_l682, _r682)); }); pn_truthy(_a681) ? (pn_bool(!pn_truthy(({ PVal _a683 = ({ PVal _l684 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r684 = pn_str("OP"); pn_bool(pn_eq(_l684, _r684)); }); pn_truthy(_a683) ? (({ PVal _l685 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r685 = pn_str(")"); pn_bool(pn_eq(_l685, _r685)); })) : _a683; })))) : _a681; }))) {
              (void)(pn_list_push(pv_margs, pf_parse_expr(pv_p)));
              if (pn_truthy(pn_bool(!pn_truthy(pf_match_op(pv_p, pn_str(",")))))) {
                break;
              }
            }
            (void)(pf_expect_op(pv_p, pn_str(")"), pn_str("E202"), pn_str("close method arguments with ')'")));
            pv_expr = ({ PVal _d686 = pn_dict_new(); pn_dict_set(_d686, pn_str("k"), pn_str("Method")); pn_dict_set(_d686, pn_str("obj"), pv_expr); pn_dict_set(_d686, pn_str("name"), pv_mname); pn_dict_set(_d686, pn_str("args"), pv_margs); pn_dict_set(_d686, pn_str("line"), pn_get(pv_mt, pn_str("line"))); pn_dict_set(_d686, pn_str("col"), pn_get(pv_mt, pn_str("col"))); _d686; });
          } else {
            pv_expr = ({ PVal _d687 = pn_dict_new(); pn_dict_set(_d687, pn_str("k"), pn_str("Field")); pn_dict_set(_d687, pn_str("obj"), pv_expr); pn_dict_set(_d687, pn_str("name"), pv_mname); pn_dict_set(_d687, pn_str("line"), pn_get(pv_mt, pn_str("line"))); pn_dict_set(_d687, pn_str("col"), pn_get(pv_mt, pn_str("col"))); _d687; });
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
  if (pn_truthy(({ PVal _l688 = pn_get(pv_t, pn_str("kind")); PVal _r688 = pn_str("INT"); pn_bool(pn_eq(_l688, _r688)); }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = ({ PVal _d689 = pn_dict_new(); pn_dict_set(_d689, pn_str("k"), pn_str("Int")); pn_dict_set(_d689, pn_str("v"), pn_to_int(pn_get(pv_t, pn_str("value")))); pn_dict_set(_d689, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d689, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d689; }); return _rv; }
  }
  if (pn_truthy(({ PVal _l690 = pn_get(pv_t, pn_str("kind")); PVal _r690 = pn_str("FLOAT"); pn_bool(pn_eq(_l690, _r690)); }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = ({ PVal _d691 = pn_dict_new(); pn_dict_set(_d691, pn_str("k"), pn_str("Float")); pn_dict_set(_d691, pn_str("v"), pn_to_float(pn_get(pv_t, pn_str("value")))); pn_dict_set(_d691, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d691, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d691; }); return _rv; }
  }
  if (pn_truthy(({ PVal _l692 = pn_get(pv_t, pn_str("kind")); PVal _r692 = pn_str("STR"); pn_bool(pn_eq(_l692, _r692)); }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = ({ PVal _d693 = pn_dict_new(); pn_dict_set(_d693, pn_str("k"), pn_str("Str")); pn_dict_set(_d693, pn_str("v"), pn_get(pv_t, pn_str("value"))); pn_dict_set(_d693, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d693, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d693; }); return _rv; }
  }
  if (pn_truthy(({ PVal _a694 = ({ PVal _l695 = pn_get(pv_t, pn_str("kind")); PVal _r695 = pn_str("KW"); pn_bool(pn_eq(_l695, _r695)); }); pn_truthy(_a694) ? (({ PVal _l696 = pn_get(pv_t, pn_str("value")); PVal _r696 = pn_str("true"); pn_bool(pn_eq(_l696, _r696)); })) : _a694; }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = ({ PVal _d697 = pn_dict_new(); pn_dict_set(_d697, pn_str("k"), pn_str("Bool")); pn_dict_set(_d697, pn_str("v"), pn_bool(1)); pn_dict_set(_d697, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d697, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d697; }); return _rv; }
  }
  if (pn_truthy(({ PVal _a698 = ({ PVal _l699 = pn_get(pv_t, pn_str("kind")); PVal _r699 = pn_str("KW"); pn_bool(pn_eq(_l699, _r699)); }); pn_truthy(_a698) ? (({ PVal _l700 = pn_get(pv_t, pn_str("value")); PVal _r700 = pn_str("false"); pn_bool(pn_eq(_l700, _r700)); })) : _a698; }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = ({ PVal _d701 = pn_dict_new(); pn_dict_set(_d701, pn_str("k"), pn_str("Bool")); pn_dict_set(_d701, pn_str("v"), pn_bool(0)); pn_dict_set(_d701, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d701, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d701; }); return _rv; }
  }
  if (pn_truthy(({ PVal _a702 = ({ PVal _l703 = pn_get(pv_t, pn_str("kind")); PVal _r703 = pn_str("KW"); pn_bool(pn_eq(_l703, _r703)); }); pn_truthy(_a702) ? (({ PVal _l704 = pn_get(pv_t, pn_str("value")); PVal _r704 = pn_str("null"); pn_bool(pn_eq(_l704, _r704)); })) : _a702; }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = ({ PVal _d705 = pn_dict_new(); pn_dict_set(_d705, pn_str("k"), pn_str("Null")); pn_dict_set(_d705, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d705, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d705; }); return _rv; }
  }
  if (pn_truthy(({ PVal _l706 = pn_get(pv_t, pn_str("kind")); PVal _r706 = pn_str("IDENT"); pn_bool(pn_eq(_l706, _r706)); }))) {
    (void)(pf_advance(pv_p));
    { PVal _rv = ({ PVal _d707 = pn_dict_new(); pn_dict_set(_d707, pn_str("k"), pn_str("Ident")); pn_dict_set(_d707, pn_str("name"), pn_get(pv_t, pn_str("value"))); pn_dict_set(_d707, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d707, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d707; }); return _rv; }
  }
  if (pn_truthy(pf_match_op(pv_p, pn_str("(")))) {
    PVal pv_e = pf_parse_expr(pv_p);
    (void)(pf_expect_op(pv_p, pn_str(")"), pn_str("E202"), pn_str("add matching ')'")));
    { PVal _rv = pv_e; return _rv; }
  }
  if (pn_truthy(pf_match_op(pv_p, pn_str("[")))) {
    PVal pv_items = pn_list_new();
    (void)(pf_skip_newlines(pv_p));
    while (pn_truthy(({ PVal _a708 = ({ PVal _l709 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r709 = pn_str("EOF"); pn_bool(!pn_eq(_l709, _r709)); }); pn_truthy(_a708) ? (pn_bool(!pn_truthy(({ PVal _a710 = ({ PVal _l711 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r711 = pn_str("OP"); pn_bool(pn_eq(_l711, _r711)); }); pn_truthy(_a710) ? (({ PVal _l712 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r712 = pn_str("]"); pn_bool(pn_eq(_l712, _r712)); })) : _a710; })))) : _a708; }))) {
      (void)(pn_list_push(pv_items, pf_parse_expr(pv_p)));
      (void)(pf_skip_newlines(pv_p));
      if (pn_truthy(pn_bool(!pn_truthy(pf_match_op(pv_p, pn_str(",")))))) {
        break;
      }
      (void)(pf_skip_newlines(pv_p));
    }
    (void)(pf_expect_op(pv_p, pn_str("]"), pn_str("E202"), pn_str("add matching ']'")));
    { PVal _rv = ({ PVal _d713 = pn_dict_new(); pn_dict_set(_d713, pn_str("k"), pn_str("Array")); pn_dict_set(_d713, pn_str("items"), pv_items); pn_dict_set(_d713, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d713, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d713; }); return _rv; }
  }
  if (pn_truthy(pf_match_op(pv_p, pn_str("{")))) {
    PVal pv_entries = pn_list_new();
    (void)(pf_skip_newlines(pv_p));
    while (pn_truthy(({ PVal _a714 = ({ PVal _l715 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r715 = pn_str("EOF"); pn_bool(!pn_eq(_l715, _r715)); }); pn_truthy(_a714) ? (pn_bool(!pn_truthy(({ PVal _a716 = ({ PVal _l717 = pn_get(pf_peek(pv_p), pn_str("kind")); PVal _r717 = pn_str("OP"); pn_bool(pn_eq(_l717, _r717)); }); pn_truthy(_a716) ? (({ PVal _l718 = pn_get(pf_peek(pv_p), pn_str("value")); PVal _r718 = pn_str("}"); pn_bool(pn_eq(_l718, _r718)); })) : _a716; })))) : _a714; }))) {
      PVal pv_dk = pf_parse_expr(pv_p);
      (void)(pf_skip_newlines(pv_p));
      (void)(pf_expect_op(pv_p, pn_str(":"), pn_str("E201"), pn_str("separate dict key and value with ':'")));
      (void)(pf_skip_newlines(pv_p));
      PVal pv_dv = pf_parse_expr(pv_p);
      (void)(pn_list_push(pv_entries, ({ PVal _l719 = pn_list_new(); pn_list_push(_l719, pv_dk); pn_list_push(_l719, pv_dv); _l719; })));
      (void)(pf_skip_newlines(pv_p));
      if (pn_truthy(pn_bool(!pn_truthy(pf_match_op(pv_p, pn_str(",")))))) {
        break;
      }
      (void)(pf_skip_newlines(pv_p));
    }
    (void)(pf_expect_op(pv_p, pn_str("}"), pn_str("E202"), pn_str("add matching '}'")));
    { PVal _rv = ({ PVal _d720 = pn_dict_new(); pn_dict_set(_d720, pn_str("k"), pn_str("Dict")); pn_dict_set(_d720, pn_str("entries"), pv_entries); pn_dict_set(_d720, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d720, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d720; }); return _rv; }
  }
  (void)(pf_report_error(pn_get(pv_p, pn_str("ctx")), pn_str("E201"), ({ PVal _l721 = ({ PVal _l722 = pn_str("unexpected token '"); PVal _r722 = pn_get(pv_t, pn_str("value")); pn_add(_l722, _r722); }); PVal _r721 = pn_str("'"); pn_add(_l721, _r721); }), pn_get(pv_t, pn_str("line")), pn_get(pv_t, pn_str("col")), pn_str("expected an expression")));
  (void)(pf_advance(pv_p));
  { PVal _rv = ({ PVal _d723 = pn_dict_new(); pn_dict_set(_d723, pn_str("k"), pn_str("Null")); pn_dict_set(_d723, pn_str("line"), pn_get(pv_t, pn_str("line"))); pn_dict_set(_d723, pn_str("col"), pn_get(pv_t, pn_str("col"))); _d723; }); return _rv; }
  return pn_null();
}

static PVal pf_summarize_program(PVal pv_prog) {
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_lines = ({ PVal _l724 = pn_list_new(); pn_list_push(_l724, ({ PVal _l725 = ({ PVal _l726 = pn_str("Program("); PVal _r726 = pn_to_str(pn_len(pv_stmts)); pn_add(_l726, _r726); }); PVal _r725 = pn_str(" statements)"); pn_add(_l725, _r725); })); _l724; });
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l727 = pv_i; PVal _r727 = pn_len(pv_stmts); pn_bool(pn_cmp(_l727, _r727) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    PVal pv_kind = pn_get(pv_s, pn_str("k"));
    if (pn_truthy(({ PVal _l728 = pv_kind; PVal _r728 = pn_str("Fn"); pn_bool(pn_eq(_l728, _r728)); }))) {
      (void)(pn_list_push(pv_lines, ({ PVal _l729 = ({ PVal _l730 = ({ PVal _l731 = ({ PVal _l732 = ({ PVal _l733 = pn_str("  Fn "); PVal _r733 = pn_get(pv_s, pn_str("name")); pn_add(_l733, _r733); }); PVal _r732 = pn_str("("); pn_add(_l732, _r732); }); PVal _r731 = pn_to_str(pn_len(pn_get(pv_s, pn_str("params")))); pn_add(_l731, _r731); }); PVal _r730 = pn_str(" params) -> "); pn_add(_l730, _r730); }); PVal _r729 = pn_get(pv_s, pn_str("ret")); pn_add(_l729, _r729); })));
    } else {
      if (pn_truthy(({ PVal _l734 = pv_kind; PVal _r734 = pn_str("Let"); pn_bool(pn_eq(_l734, _r734)); }))) {
        PVal pv_kw = pn_str("let");
        if (pn_truthy(pn_get(pv_s, pn_str("mutable")))) {
          pv_kw = pn_str("var");
        }
        (void)(pn_list_push(pv_lines, ({ PVal _l735 = ({ PVal _l736 = ({ PVal _l737 = pn_str("  "); PVal _r737 = pv_kw; pn_add(_l737, _r737); }); PVal _r736 = pn_str(" "); pn_add(_l736, _r736); }); PVal _r735 = pn_get(pv_s, pn_str("name")); pn_add(_l735, _r735); })));
      } else {
        if (pn_truthy(({ PVal _l738 = pv_kind; PVal _r738 = pn_str("Struct"); pn_bool(pn_eq(_l738, _r738)); }))) {
          (void)(pn_list_push(pv_lines, ({ PVal _l739 = ({ PVal _l740 = ({ PVal _l741 = ({ PVal _l742 = pn_str("  Struct "); PVal _r742 = pn_get(pv_s, pn_str("name")); pn_add(_l742, _r742); }); PVal _r741 = pn_str("("); pn_add(_l741, _r741); }); PVal _r740 = pn_to_str(pn_len(pn_get(pv_s, pn_str("fields")))); pn_add(_l740, _r740); }); PVal _r739 = pn_str(" fields)"); pn_add(_l739, _r739); })));
        } else {
          (void)(pn_list_push(pv_lines, ({ PVal _l743 = pn_str("  "); PVal _r743 = pv_kind; pn_add(_l743, _r743); })));
        }
      }
    }
    pv_i = ({ PVal _l744 = pv_i; PVal _r744 = pn_int(1LL); pn_add(_l744, _r744); });
  }
  { PVal _rv = pn_join(pv_lines, pn_str("\n")); return _rv; }
  return pn_null();
}

static PVal pf_builtin_signatures(void) {
  { PVal _rv = ({ PVal _d745 = pn_dict_new(); pn_dict_set(_d745, pn_str("print"), ({ PVal _d746 = pn_dict_new(); pn_dict_set(_d746, pn_str("min"), pn_int(0LL)); pn_dict_set(_d746, pn_str("max"), pn_int(99LL)); pn_dict_set(_d746, pn_str("ret"), pn_str("null")); _d746; })); pn_dict_set(_d745, pn_str("len"), ({ PVal _d747 = pn_dict_new(); pn_dict_set(_d747, pn_str("min"), pn_int(1LL)); pn_dict_set(_d747, pn_str("max"), pn_int(1LL)); pn_dict_set(_d747, pn_str("ret"), pn_str("int")); _d747; })); pn_dict_set(_d745, pn_str("str"), ({ PVal _d748 = pn_dict_new(); pn_dict_set(_d748, pn_str("min"), pn_int(1LL)); pn_dict_set(_d748, pn_str("max"), pn_int(1LL)); pn_dict_set(_d748, pn_str("ret"), pn_str("string")); _d748; })); pn_dict_set(_d745, pn_str("int"), ({ PVal _d749 = pn_dict_new(); pn_dict_set(_d749, pn_str("min"), pn_int(1LL)); pn_dict_set(_d749, pn_str("max"), pn_int(2LL)); pn_dict_set(_d749, pn_str("ret"), pn_str("int")); _d749; })); pn_dict_set(_d745, pn_str("float"), ({ PVal _d750 = pn_dict_new(); pn_dict_set(_d750, pn_str("min"), pn_int(1LL)); pn_dict_set(_d750, pn_str("max"), pn_int(1LL)); pn_dict_set(_d750, pn_str("ret"), pn_str("float")); _d750; })); pn_dict_set(_d745, pn_str("bool"), ({ PVal _d751 = pn_dict_new(); pn_dict_set(_d751, pn_str("min"), pn_int(1LL)); pn_dict_set(_d751, pn_str("max"), pn_int(1LL)); pn_dict_set(_d751, pn_str("ret"), pn_str("bool")); _d751; })); pn_dict_set(_d745, pn_str("abs"), ({ PVal _d752 = pn_dict_new(); pn_dict_set(_d752, pn_str("min"), pn_int(1LL)); pn_dict_set(_d752, pn_str("max"), pn_int(1LL)); pn_dict_set(_d752, pn_str("ret"), pn_str("any")); _d752; })); pn_dict_set(_d745, pn_str("min"), ({ PVal _d753 = pn_dict_new(); pn_dict_set(_d753, pn_str("min"), pn_int(1LL)); pn_dict_set(_d753, pn_str("max"), pn_int(99LL)); pn_dict_set(_d753, pn_str("ret"), pn_str("any")); _d753; })); pn_dict_set(_d745, pn_str("max"), ({ PVal _d754 = pn_dict_new(); pn_dict_set(_d754, pn_str("min"), pn_int(1LL)); pn_dict_set(_d754, pn_str("max"), pn_int(99LL)); pn_dict_set(_d754, pn_str("ret"), pn_str("any")); _d754; })); pn_dict_set(_d745, pn_str("sum"), ({ PVal _d755 = pn_dict_new(); pn_dict_set(_d755, pn_str("min"), pn_int(1LL)); pn_dict_set(_d755, pn_str("max"), pn_int(1LL)); pn_dict_set(_d755, pn_str("ret"), pn_str("any")); _d755; })); pn_dict_set(_d745, pn_str("range"), ({ PVal _d756 = pn_dict_new(); pn_dict_set(_d756, pn_str("min"), pn_int(1LL)); pn_dict_set(_d756, pn_str("max"), pn_int(3LL)); pn_dict_set(_d756, pn_str("ret"), pn_str("array")); _d756; })); pn_dict_set(_d745, pn_str("type_of"), ({ PVal _d757 = pn_dict_new(); pn_dict_set(_d757, pn_str("min"), pn_int(1LL)); pn_dict_set(_d757, pn_str("max"), pn_int(1LL)); pn_dict_set(_d757, pn_str("ret"), pn_str("string")); _d757; })); pn_dict_set(_d745, pn_str("ord"), ({ PVal _d758 = pn_dict_new(); pn_dict_set(_d758, pn_str("min"), pn_int(1LL)); pn_dict_set(_d758, pn_str("max"), pn_int(1LL)); pn_dict_set(_d758, pn_str("ret"), pn_str("int")); _d758; })); pn_dict_set(_d745, pn_str("chr"), ({ PVal _d759 = pn_dict_new(); pn_dict_set(_d759, pn_str("min"), pn_int(1LL)); pn_dict_set(_d759, pn_str("max"), pn_int(1LL)); pn_dict_set(_d759, pn_str("ret"), pn_str("string")); _d759; })); pn_dict_set(_d745, pn_str("utf8_bytes"), ({ PVal _d760 = pn_dict_new(); pn_dict_set(_d760, pn_str("min"), pn_int(1LL)); pn_dict_set(_d760, pn_str("max"), pn_int(1LL)); pn_dict_set(_d760, pn_str("ret"), pn_str("array")); _d760; })); pn_dict_set(_d745, pn_str("utf8_string"), ({ PVal _d761 = pn_dict_new(); pn_dict_set(_d761, pn_str("min"), pn_int(1LL)); pn_dict_set(_d761, pn_str("max"), pn_int(1LL)); pn_dict_set(_d761, pn_str("ret"), pn_str("string")); _d761; })); pn_dict_set(_d745, pn_str("substring"), ({ PVal _d762 = pn_dict_new(); pn_dict_set(_d762, pn_str("min"), pn_int(3LL)); pn_dict_set(_d762, pn_str("max"), pn_int(3LL)); pn_dict_set(_d762, pn_str("ret"), pn_str("string")); _d762; })); pn_dict_set(_d745, pn_str("index_of"), ({ PVal _d763 = pn_dict_new(); pn_dict_set(_d763, pn_str("min"), pn_int(2LL)); pn_dict_set(_d763, pn_str("max"), pn_int(3LL)); pn_dict_set(_d763, pn_str("ret"), pn_str("int")); _d763; })); pn_dict_set(_d745, pn_str("starts_with"), ({ PVal _d764 = pn_dict_new(); pn_dict_set(_d764, pn_str("min"), pn_int(2LL)); pn_dict_set(_d764, pn_str("max"), pn_int(2LL)); pn_dict_set(_d764, pn_str("ret"), pn_str("bool")); _d764; })); pn_dict_set(_d745, pn_str("ends_with"), ({ PVal _d765 = pn_dict_new(); pn_dict_set(_d765, pn_str("min"), pn_int(2LL)); pn_dict_set(_d765, pn_str("max"), pn_int(2LL)); pn_dict_set(_d765, pn_str("ret"), pn_str("bool")); _d765; })); pn_dict_set(_d745, pn_str("trim"), ({ PVal _d766 = pn_dict_new(); pn_dict_set(_d766, pn_str("min"), pn_int(1LL)); pn_dict_set(_d766, pn_str("max"), pn_int(1LL)); pn_dict_set(_d766, pn_str("ret"), pn_str("string")); _d766; })); pn_dict_set(_d745, pn_str("lower"), ({ PVal _d767 = pn_dict_new(); pn_dict_set(_d767, pn_str("min"), pn_int(1LL)); pn_dict_set(_d767, pn_str("max"), pn_int(1LL)); pn_dict_set(_d767, pn_str("ret"), pn_str("string")); _d767; })); pn_dict_set(_d745, pn_str("upper"), ({ PVal _d768 = pn_dict_new(); pn_dict_set(_d768, pn_str("min"), pn_int(1LL)); pn_dict_set(_d768, pn_str("max"), pn_int(1LL)); pn_dict_set(_d768, pn_str("ret"), pn_str("string")); _d768; })); pn_dict_set(_d745, pn_str("replace"), ({ PVal _d769 = pn_dict_new(); pn_dict_set(_d769, pn_str("min"), pn_int(3LL)); pn_dict_set(_d769, pn_str("max"), pn_int(4LL)); pn_dict_set(_d769, pn_str("ret"), pn_str("string")); _d769; })); pn_dict_set(_d745, pn_str("split"), ({ PVal _d770 = pn_dict_new(); pn_dict_set(_d770, pn_str("min"), pn_int(1LL)); pn_dict_set(_d770, pn_str("max"), pn_int(2LL)); pn_dict_set(_d770, pn_str("ret"), pn_str("array")); _d770; })); pn_dict_set(_d745, pn_str("join"), ({ PVal _d771 = pn_dict_new(); pn_dict_set(_d771, pn_str("min"), pn_int(2LL)); pn_dict_set(_d771, pn_str("max"), pn_int(2LL)); pn_dict_set(_d771, pn_str("ret"), pn_str("string")); _d771; })); pn_dict_set(_d745, pn_str("read_file"), ({ PVal _d772 = pn_dict_new(); pn_dict_set(_d772, pn_str("min"), pn_int(1LL)); pn_dict_set(_d772, pn_str("max"), pn_int(1LL)); pn_dict_set(_d772, pn_str("ret"), pn_str("string")); _d772; })); pn_dict_set(_d745, pn_str("write_file"), ({ PVal _d773 = pn_dict_new(); pn_dict_set(_d773, pn_str("min"), pn_int(2LL)); pn_dict_set(_d773, pn_str("max"), pn_int(2LL)); pn_dict_set(_d773, pn_str("ret"), pn_str("null")); _d773; })); pn_dict_set(_d745, pn_str("append_file"), ({ PVal _d774 = pn_dict_new(); pn_dict_set(_d774, pn_str("min"), pn_int(2LL)); pn_dict_set(_d774, pn_str("max"), pn_int(2LL)); pn_dict_set(_d774, pn_str("ret"), pn_str("null")); _d774; })); pn_dict_set(_d745, pn_str("file_exists"), ({ PVal _d775 = pn_dict_new(); pn_dict_set(_d775, pn_str("min"), pn_int(1LL)); pn_dict_set(_d775, pn_str("max"), pn_int(1LL)); pn_dict_set(_d775, pn_str("ret"), pn_str("bool")); _d775; })); pn_dict_set(_d745, pn_str("read_bytes"), ({ PVal _d776 = pn_dict_new(); pn_dict_set(_d776, pn_str("min"), pn_int(1LL)); pn_dict_set(_d776, pn_str("max"), pn_int(1LL)); pn_dict_set(_d776, pn_str("ret"), pn_str("array")); _d776; })); pn_dict_set(_d745, pn_str("write_bytes"), ({ PVal _d777 = pn_dict_new(); pn_dict_set(_d777, pn_str("min"), pn_int(2LL)); pn_dict_set(_d777, pn_str("max"), pn_int(2LL)); pn_dict_set(_d777, pn_str("ret"), pn_str("int")); _d777; })); pn_dict_set(_d745, pn_str("list_dir"), ({ PVal _d778 = pn_dict_new(); pn_dict_set(_d778, pn_str("min"), pn_int(1LL)); pn_dict_set(_d778, pn_str("max"), pn_int(1LL)); pn_dict_set(_d778, pn_str("ret"), pn_str("array")); _d778; })); pn_dict_set(_d745, pn_str("make_dir"), ({ PVal _d779 = pn_dict_new(); pn_dict_set(_d779, pn_str("min"), pn_int(1LL)); pn_dict_set(_d779, pn_str("max"), pn_int(1LL)); pn_dict_set(_d779, pn_str("ret"), pn_str("null")); _d779; })); pn_dict_set(_d745, pn_str("getenv"), ({ PVal _d780 = pn_dict_new(); pn_dict_set(_d780, pn_str("min"), pn_int(1LL)); pn_dict_set(_d780, pn_str("max"), pn_int(1LL)); pn_dict_set(_d780, pn_str("ret"), pn_str("any")); _d780; })); pn_dict_set(_d745, pn_str("getenv_or"), ({ PVal _d781 = pn_dict_new(); pn_dict_set(_d781, pn_str("min"), pn_int(2LL)); pn_dict_set(_d781, pn_str("max"), pn_int(2LL)); pn_dict_set(_d781, pn_str("ret"), pn_str("string")); _d781; })); pn_dict_set(_d745, pn_str("bit_and"), ({ PVal _d782 = pn_dict_new(); pn_dict_set(_d782, pn_str("min"), pn_int(2LL)); pn_dict_set(_d782, pn_str("max"), pn_int(2LL)); pn_dict_set(_d782, pn_str("ret"), pn_str("int")); _d782; })); pn_dict_set(_d745, pn_str("bit_or"), ({ PVal _d783 = pn_dict_new(); pn_dict_set(_d783, pn_str("min"), pn_int(2LL)); pn_dict_set(_d783, pn_str("max"), pn_int(2LL)); pn_dict_set(_d783, pn_str("ret"), pn_str("int")); _d783; })); pn_dict_set(_d745, pn_str("bit_xor"), ({ PVal _d784 = pn_dict_new(); pn_dict_set(_d784, pn_str("min"), pn_int(2LL)); pn_dict_set(_d784, pn_str("max"), pn_int(2LL)); pn_dict_set(_d784, pn_str("ret"), pn_str("int")); _d784; })); pn_dict_set(_d745, pn_str("bit_not"), ({ PVal _d785 = pn_dict_new(); pn_dict_set(_d785, pn_str("min"), pn_int(1LL)); pn_dict_set(_d785, pn_str("max"), pn_int(1LL)); pn_dict_set(_d785, pn_str("ret"), pn_str("int")); _d785; })); pn_dict_set(_d745, pn_str("bit_shl"), ({ PVal _d786 = pn_dict_new(); pn_dict_set(_d786, pn_str("min"), pn_int(2LL)); pn_dict_set(_d786, pn_str("max"), pn_int(2LL)); pn_dict_set(_d786, pn_str("ret"), pn_str("int")); _d786; })); pn_dict_set(_d745, pn_str("bit_shr"), ({ PVal _d787 = pn_dict_new(); pn_dict_set(_d787, pn_str("min"), pn_int(2LL)); pn_dict_set(_d787, pn_str("max"), pn_int(2LL)); pn_dict_set(_d787, pn_str("ret"), pn_str("int")); _d787; })); pn_dict_set(_d745, pn_str("sqrt"), ({ PVal _d788 = pn_dict_new(); pn_dict_set(_d788, pn_str("min"), pn_int(1LL)); pn_dict_set(_d788, pn_str("max"), pn_int(1LL)); pn_dict_set(_d788, pn_str("ret"), pn_str("float")); _d788; })); pn_dict_set(_d745, pn_str("sin"), ({ PVal _d789 = pn_dict_new(); pn_dict_set(_d789, pn_str("min"), pn_int(1LL)); pn_dict_set(_d789, pn_str("max"), pn_int(1LL)); pn_dict_set(_d789, pn_str("ret"), pn_str("float")); _d789; })); pn_dict_set(_d745, pn_str("cos"), ({ PVal _d790 = pn_dict_new(); pn_dict_set(_d790, pn_str("min"), pn_int(1LL)); pn_dict_set(_d790, pn_str("max"), pn_int(1LL)); pn_dict_set(_d790, pn_str("ret"), pn_str("float")); _d790; })); pn_dict_set(_d745, pn_str("floor"), ({ PVal _d791 = pn_dict_new(); pn_dict_set(_d791, pn_str("min"), pn_int(1LL)); pn_dict_set(_d791, pn_str("max"), pn_int(1LL)); pn_dict_set(_d791, pn_str("ret"), pn_str("int")); _d791; })); pn_dict_set(_d745, pn_str("ceil"), ({ PVal _d792 = pn_dict_new(); pn_dict_set(_d792, pn_str("min"), pn_int(1LL)); pn_dict_set(_d792, pn_str("max"), pn_int(1LL)); pn_dict_set(_d792, pn_str("ret"), pn_str("int")); _d792; })); pn_dict_set(_d745, pn_str("exp"), ({ PVal _d793 = pn_dict_new(); pn_dict_set(_d793, pn_str("min"), pn_int(1LL)); pn_dict_set(_d793, pn_str("max"), pn_int(1LL)); pn_dict_set(_d793, pn_str("ret"), pn_str("float")); _d793; })); pn_dict_set(_d745, pn_str("log"), ({ PVal _d794 = pn_dict_new(); pn_dict_set(_d794, pn_str("min"), pn_int(1LL)); pn_dict_set(_d794, pn_str("max"), pn_int(1LL)); pn_dict_set(_d794, pn_str("ret"), pn_str("float")); _d794; })); pn_dict_set(_d745, pn_str("args"), ({ PVal _d795 = pn_dict_new(); pn_dict_set(_d795, pn_str("min"), pn_int(0LL)); pn_dict_set(_d795, pn_str("max"), pn_int(0LL)); pn_dict_set(_d795, pn_str("ret"), pn_str("array")); _d795; })); pn_dict_set(_d745, pn_str("now"), ({ PVal _d796 = pn_dict_new(); pn_dict_set(_d796, pn_str("min"), pn_int(0LL)); pn_dict_set(_d796, pn_str("max"), pn_int(0LL)); pn_dict_set(_d796, pn_str("ret"), pn_str("float")); _d796; })); pn_dict_set(_d745, pn_str("exit"), ({ PVal _d797 = pn_dict_new(); pn_dict_set(_d797, pn_str("min"), pn_int(0LL)); pn_dict_set(_d797, pn_str("max"), pn_int(1LL)); pn_dict_set(_d797, pn_str("ret"), pn_str("null")); _d797; })); _d745; }); return _rv; }
  return pn_null();
}

static PVal pf_types_compatible(PVal pv_expected, PVal pv_actual) {
  if (pn_truthy(({ PVal _o798 = ({ PVal _o799 = ({ PVal _o800 = ({ PVal _l801 = pv_expected; PVal _r801 = pn_str(""); pn_bool(pn_eq(_l801, _r801)); }); pn_truthy(_o800) ? _o800 : (({ PVal _l802 = pv_expected; PVal _r802 = pn_str("any"); pn_bool(pn_eq(_l802, _r802)); })); }); pn_truthy(_o799) ? _o799 : (({ PVal _l803 = pv_actual; PVal _r803 = pn_str(""); pn_bool(pn_eq(_l803, _r803)); })); }); pn_truthy(_o798) ? _o798 : (({ PVal _l804 = pv_actual; PVal _r804 = pn_str("any"); pn_bool(pn_eq(_l804, _r804)); })); }))) {
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _l805 = pv_expected; PVal _r805 = pv_actual; pn_bool(pn_eq(_l805, _r805)); }))) {
    { PVal _rv = pn_bool(1); return _rv; }
  }
  if (pn_truthy(({ PVal _a806 = ({ PVal _l807 = pv_expected; PVal _r807 = pn_str("float"); pn_bool(pn_eq(_l807, _r807)); }); pn_truthy(_a806) ? (({ PVal _l808 = pv_actual; PVal _r808 = pn_str("int"); pn_bool(pn_eq(_l808, _r808)); })) : _a806; }))) {
    { PVal _rv = pn_bool(1); return _rv; }
  }
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_make_checker(PVal pv_ctx) {
  { PVal _rv = ({ PVal _d809 = pn_dict_new(); pn_dict_set(_d809, pn_str("ctx"), pv_ctx); pn_dict_set(_d809, pn_str("scopes"), ({ PVal _l810 = pn_list_new(); pn_list_push(_l810, pn_dict_new()); _l810; })); pn_dict_set(_d809, pn_str("funcs"), pn_dict_new()); pn_dict_set(_d809, pn_str("structs"), pn_dict_new()); pn_dict_set(_d809, pn_str("builtins"), pf_builtin_signatures()); pn_dict_set(_d809, pn_str("ret_stack"), pn_list_new()); pn_dict_set(_d809, pn_str("loop_depth"), pn_int(0LL)); _d809; }); return _rv; }
  return pn_null();
}

static PVal pf_push_scope(PVal pv_c) {
  (void)(pn_list_push(pn_get(pv_c, pn_str("scopes")), pn_dict_new()));
  return pn_null();
}

static PVal pf_pop_scope(PVal pv_c) {
  PVal pv_sc = pn_list_pop(pn_get(pv_c, pn_str("scopes")));
  if (pn_truthy(({ PVal _l811 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r811 = pn_int(1LL); pn_bool(pn_cmp(_l811, _r811) >= 0); }))) {
    { PVal _it812 = pn_iter_keys(pv_sc); for (int64_t _i812 = 0; _i812 < _it812.u.l->len; _i812++) { PVal pv_name = _it812.u.l->items[_i812];
      PVal pv_info = pn_get(pv_sc, pv_name);
      if (pn_truthy(({ PVal _a813 = ({ PVal _a814 = pn_bool(!pn_truthy(pn_get(pv_info, pn_str("used")))); pn_truthy(_a814) ? (pn_bool(!pn_truthy(pn_starts_with(pv_name, pn_str("_"))))) : _a814; }); pn_truthy(_a813) ? (({ PVal _l815 = pn_get(pv_info, pn_str("kind")); PVal _r815 = pn_str("var"); pn_bool(pn_eq(_l815, _r815)); })) : _a813; }))) {
        (void)(pf_report_warning(pn_get(pv_c, pn_str("ctx")), pn_str("W402"), ({ PVal _l816 = ({ PVal _l817 = pn_str("unused variable '"); PVal _r817 = pv_name; pn_add(_l817, _r817); }); PVal _r816 = pn_str("'"); pn_add(_l816, _r816); }), pn_get(pv_info, pn_str("line")), pn_get(pv_info, pn_str("col")), pn_str("prefix with '_' if intentionally unused")));
      }
    } }
  }
  return pn_null();
}

static PVal pf_collect_names(PVal pv_c) {
  PVal pv_names = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l818 = pv_i; PVal _r818 = pn_len(pn_get(pv_c, pn_str("scopes"))); pn_bool(pn_cmp(_l818, _r818) < 0); }))) {
    PVal pv_sc = pn_get(pn_get(pv_c, pn_str("scopes")), pv_i);
    { PVal _it819 = pn_iter_keys(pv_sc); for (int64_t _i819 = 0; _i819 < _it819.u.l->len; _i819++) { PVal pv_k = _it819.u.l->items[_i819];
      (void)(pn_list_push(pv_names, pv_k));
    } }
    pv_i = ({ PVal _l820 = pv_i; PVal _r820 = pn_int(1LL); pn_add(_l820, _r820); });
  }
  { PVal _it821 = pn_iter_keys(pn_get(pv_c, pn_str("funcs"))); for (int64_t _i821 = 0; _i821 < _it821.u.l->len; _i821++) { PVal pv_fk = _it821.u.l->items[_i821];
    (void)(pn_list_push(pv_names, pv_fk));
  } }
  { PVal _it822 = pn_iter_keys(pn_get(pv_c, pn_str("builtins"))); for (int64_t _i822 = 0; _i822 < _it822.u.l->len; _i822++) { PVal pv_bk = _it822.u.l->items[_i822];
    (void)(pn_list_push(pv_names, pv_bk));
  } }
  { PVal _rv = pv_names; return _rv; }
  return pn_null();
}

static PVal pf_lookup_var(PVal pv_c, PVal pv_name) {
  PVal pv_i = ({ PVal _l823 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r823 = pn_int(1LL); pn_sub(_l823, _r823); });
  while (pn_truthy(({ PVal _l824 = pv_i; PVal _r824 = pn_int(0LL); pn_bool(pn_cmp(_l824, _r824) >= 0); }))) {
    PVal pv_sc = pn_get(pn_get(pv_c, pn_str("scopes")), pv_i);
    if (pn_truthy(pn_dict_has(pv_sc, pv_name))) {
      { PVal _rv = pn_get(pv_sc, pv_name); return _rv; }
    }
    pv_i = ({ PVal _l825 = pv_i; PVal _r825 = pn_int(1LL); pn_sub(_l825, _r825); });
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_define_var(PVal pv_c, PVal pv_name, PVal pv_ty, PVal pv_mutable, PVal pv_kind, PVal pv_line, PVal pv_col) {
  PVal pv_top = pn_get(pn_get(pv_c, pn_str("scopes")), ({ PVal _l826 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r826 = pn_int(1LL); pn_sub(_l826, _r826); }));
  if (pn_truthy(pn_dict_has(pv_top, pv_name))) {
    (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E302"), ({ PVal _l827 = ({ PVal _l828 = pn_str("duplicate declaration '"); PVal _r828 = pv_name; pn_add(_l828, _r828); }); PVal _r827 = pn_str("' in this scope"); pn_add(_l827, _r827); }), pv_line, pv_col, pn_str("choose a different variable name")));
    return pn_null();
  }
  if (pn_truthy(({ PVal _a829 = ({ PVal _l830 = pn_len(pn_get(pv_c, pn_str("scopes"))); PVal _r830 = pn_int(1LL); pn_bool(pn_cmp(_l830, _r830) > 0); }); pn_truthy(_a829) ? (({ PVal _l831 = pf_lookup_var(pv_c, pv_name); PVal _r831 = pn_null(); pn_bool(!pn_eq(_l831, _r831)); })) : _a829; }))) {
    (void)(pf_report_warning(pn_get(pv_c, pn_str("ctx")), pn_str("W403"), ({ PVal _l832 = ({ PVal _l833 = pn_str("variable '"); PVal _r833 = pv_name; pn_add(_l833, _r833); }); PVal _r832 = pn_str("' shadows an outer binding"); pn_add(_l832, _r832); }), pv_line, pv_col, pn_str("rename it to avoid confusion")));
  }
  pn_set(pv_top, pv_name, ({ PVal _d834 = pn_dict_new(); pn_dict_set(_d834, pn_str("ty"), pv_ty); pn_dict_set(_d834, pn_str("mutable"), pv_mutable); pn_dict_set(_d834, pn_str("used"), pn_bool(0)); pn_dict_set(_d834, pn_str("kind"), pv_kind); pn_dict_set(_d834, pn_str("line"), pv_line); pn_dict_set(_d834, pn_str("col"), pv_col); _d834; }));
  return pn_null();
}

static PVal pf_always_returns(PVal pv_stmts) {
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l835 = pv_i; PVal _r835 = pn_len(pv_stmts); pn_bool(pn_cmp(_l835, _r835) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _o836 = ({ PVal _l837 = pn_get(pv_s, pn_str("k")); PVal _r837 = pn_str("Return"); pn_bool(pn_eq(_l837, _r837)); }); pn_truthy(_o836) ? _o836 : (({ PVal _l838 = pn_get(pv_s, pn_str("k")); PVal _r838 = pn_str("Throw"); pn_bool(pn_eq(_l838, _r838)); })); }))) {
      { PVal _rv = pn_bool(1); return _rv; }
    }
    if (pn_truthy(({ PVal _a839 = ({ PVal _l840 = pn_get(pv_s, pn_str("k")); PVal _r840 = pn_str("If"); pn_bool(pn_eq(_l840, _r840)); }); pn_truthy(_a839) ? (({ PVal _l841 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r841 = pn_int(0LL); pn_bool(pn_cmp(_l841, _r841) > 0); })) : _a839; }))) {
      if (pn_truthy(({ PVal _a842 = pf_always_returns(pn_get(pv_s, pn_str("then"))); pn_truthy(_a842) ? (pf_always_returns(pn_get(pv_s, pn_str("else")))) : _a842; }))) {
        { PVal _rv = pn_bool(1); return _rv; }
      }
    }
    pv_i = ({ PVal _l843 = pv_i; PVal _r843 = pn_int(1LL); pn_add(_l843, _r843); });
  }
  { PVal _rv = pn_bool(0); return _rv; }
  return pn_null();
}

static PVal pf_check(PVal pv_ctx, PVal pv_prog) {
  PVal pv_c = pf_make_checker(pv_ctx);
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l844 = pv_i; PVal _r844 = pn_len(pv_stmts); pn_bool(pn_cmp(_l844, _r844) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l845 = pn_get(pv_s, pn_str("k")); PVal _r845 = pn_str("Fn"); pn_bool(pn_eq(_l845, _r845)); }))) {
      PVal pv_fname = pn_get(pv_s, pn_str("name"));
      if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("funcs")), pv_fname))) {
        (void)(pf_report_error(pv_ctx, pn_str("E302"), ({ PVal _l846 = ({ PVal _l847 = pn_str("duplicate function '"); PVal _r847 = pv_fname; pn_add(_l847, _r847); }); PVal _r846 = pn_str("'"); pn_add(_l846, _r846); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("rename one of the functions")));
      } else {
        PVal pv_ptypes = pn_list_new();
        PVal pv_j = pn_int(0LL);
        while (pn_truthy(({ PVal _l848 = pv_j; PVal _r848 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l848, _r848) < 0); }))) {
          (void)(pn_list_push(pv_ptypes, pn_get(pn_get(pn_get(pv_s, pn_str("params")), pv_j), pn_str("ty"))));
          pv_j = ({ PVal _l849 = pv_j; PVal _r849 = pn_int(1LL); pn_add(_l849, _r849); });
        }
        pn_set(pn_get(pv_c, pn_str("funcs")), pv_fname, ({ PVal _d850 = pn_dict_new(); pn_dict_set(_d850, pn_str("params"), pv_ptypes); pn_dict_set(_d850, pn_str("ret"), pn_get(pv_s, pn_str("ret"))); pn_dict_set(_d850, pn_str("line"), pn_get(pv_s, pn_str("line"))); pn_dict_set(_d850, pn_str("col"), pn_get(pv_s, pn_str("col"))); _d850; }));
      }
    } else {
      if (pn_truthy(({ PVal _l851 = pn_get(pv_s, pn_str("k")); PVal _r851 = pn_str("Struct"); pn_bool(pn_eq(_l851, _r851)); }))) {
        pn_set(pn_get(pv_c, pn_str("structs")), pn_get(pv_s, pn_str("name")), pn_get(pv_s, pn_str("fields")));
      } else {
        if (pn_truthy(({ PVal _l852 = pn_get(pv_s, pn_str("k")); PVal _r852 = pn_str("Import"); pn_bool(pn_eq(_l852, _r852)); }))) {
          PVal pv_ni = pn_int(0LL);
          while (pn_truthy(({ PVal _l853 = pv_ni; PVal _r853 = pn_len(pn_get(pv_s, pn_str("names"))); pn_bool(pn_cmp(_l853, _r853) < 0); }))) {
            (void)(pf_define_var(pv_c, pn_get(pn_get(pv_s, pn_str("names")), pv_ni), pn_str("any"), pn_bool(0), pn_str("import"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
            pv_ni = ({ PVal _l854 = pv_ni; PVal _r854 = pn_int(1LL); pn_add(_l854, _r854); });
          }
        }
      }
    }
    pv_i = ({ PVal _l855 = pv_i; PVal _r855 = pn_int(1LL); pn_add(_l855, _r855); });
  }
  (void)(pf_check_stmts(pv_c, pv_stmts));
  return pn_null();
}

static PVal pf_check_stmts(PVal pv_c, PVal pv_stmts) {
  PVal pv_terminated = pn_bool(0);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l856 = pv_i; PVal _r856 = pn_len(pv_stmts); pn_bool(pn_cmp(_l856, _r856) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(pv_terminated)) {
      (void)(pf_report_warning(pn_get(pv_c, pn_str("ctx")), pn_str("W401"), pn_str("unreachable code"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("remove dead statements after return/break/continue/throw")));
      break;
    }
    (void)(pf_check_stmt(pv_c, pv_s));
    if (pn_truthy(({ PVal _o857 = ({ PVal _o858 = ({ PVal _o859 = ({ PVal _l860 = pn_get(pv_s, pn_str("k")); PVal _r860 = pn_str("Return"); pn_bool(pn_eq(_l860, _r860)); }); pn_truthy(_o859) ? _o859 : (({ PVal _l861 = pn_get(pv_s, pn_str("k")); PVal _r861 = pn_str("Break"); pn_bool(pn_eq(_l861, _r861)); })); }); pn_truthy(_o858) ? _o858 : (({ PVal _l862 = pn_get(pv_s, pn_str("k")); PVal _r862 = pn_str("Continue"); pn_bool(pn_eq(_l862, _r862)); })); }); pn_truthy(_o857) ? _o857 : (({ PVal _l863 = pn_get(pv_s, pn_str("k")); PVal _r863 = pn_str("Throw"); pn_bool(pn_eq(_l863, _r863)); })); }))) {
      pv_terminated = pn_bool(1);
    }
    pv_i = ({ PVal _l864 = pv_i; PVal _r864 = pn_int(1LL); pn_add(_l864, _r864); });
  }
  return pn_null();
}

static PVal pf_check_stmt(PVal pv_c, PVal pv_s) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l865 = pv_k; PVal _r865 = pn_str("Let"); pn_bool(pn_eq(_l865, _r865)); }))) {
    PVal pv_vt = pf_check_expr(pv_c, pn_get(pv_s, pn_str("val")));
    PVal pv_declared = pn_get(pv_s, pn_str("ty"));
    if (pn_truthy(({ PVal _a866 = ({ PVal _l867 = pv_declared; PVal _r867 = pn_str(""); pn_bool(!pn_eq(_l867, _r867)); }); pn_truthy(_a866) ? (pn_bool(!pn_truthy(pf_types_compatible(pv_declared, pv_vt)))) : _a866; }))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l868 = ({ PVal _l869 = ({ PVal _l870 = ({ PVal _l871 = ({ PVal _l872 = pn_str("type mismatch for '"); PVal _r872 = pn_get(pv_s, pn_str("name")); pn_add(_l872, _r872); }); PVal _r871 = pn_str("': expected "); pn_add(_l871, _r871); }); PVal _r870 = pv_declared; pn_add(_l870, _r870); }); PVal _r869 = pn_str(", got "); pn_add(_l869, _r869); }); PVal _r868 = pv_vt; pn_add(_l868, _r868); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("change the value or type annotation")));
    }
    if (pn_truthy(({ PVal _l873 = pv_declared; PVal _r873 = pn_str(""); pn_bool(pn_eq(_l873, _r873)); }))) {
      pv_declared = pv_vt;
    }
    if (pn_truthy(({ PVal _l874 = pv_declared; PVal _r874 = pn_str(""); pn_bool(pn_eq(_l874, _r874)); }))) {
      pv_declared = pn_str("any");
    }
    (void)(pf_define_var(pv_c, pn_get(pv_s, pn_str("name")), pv_declared, pn_get(pv_s, pn_str("mutable")), pn_str("var"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l875 = pv_k; PVal _r875 = pn_str("Assign"); pn_bool(pn_eq(_l875, _r875)); }))) {
    PVal pv_rhs_ty = pf_check_expr(pv_c, pn_get(pv_s, pn_str("val")));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    if (pn_truthy(({ PVal _l876 = pn_get(pv_tgt, pn_str("k")); PVal _r876 = pn_str("Ident"); pn_bool(pn_eq(_l876, _r876)); }))) {
      PVal pv_info = pf_lookup_var(pv_c, pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l877 = pv_info; PVal _r877 = pn_null(); pn_bool(pn_eq(_l877, _r877)); }))) {
        PVal pv_hint = pf_suggest_identifier(pn_get(pv_tgt, pn_str("name")), pf_collect_names(pv_c));
        PVal pv_hmsg = ({ PVal _l878 = ({ PVal _l879 = ({ PVal _l880 = ({ PVal _l881 = pn_str("declare '"); PVal _r881 = pn_get(pv_tgt, pn_str("name")); pn_add(_l881, _r881); }); PVal _r880 = pn_str("' with 'var "); pn_add(_l880, _r880); }); PVal _r879 = pn_get(pv_tgt, pn_str("name")); pn_add(_l879, _r879); }); PVal _r878 = pn_str(" = ...'"); pn_add(_l878, _r878); });
        if (pn_truthy(({ PVal _l882 = pv_hint; PVal _r882 = pn_str(""); pn_bool(!pn_eq(_l882, _r882)); }))) {
          pv_hmsg = ({ PVal _l883 = ({ PVal _l884 = pn_str("did you mean '"); PVal _r884 = pv_hint; pn_add(_l884, _r884); }); PVal _r883 = pn_str("'?"); pn_add(_l883, _r883); });
        }
        (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E301"), ({ PVal _l885 = ({ PVal _l886 = pn_str("undefined variable '"); PVal _r886 = pn_get(pv_tgt, pn_str("name")); pn_add(_l886, _r886); }); PVal _r885 = pn_str("'"); pn_add(_l885, _r885); }), pn_get(pv_tgt, pn_str("line")), pn_get(pv_tgt, pn_str("col")), pv_hmsg));
        return pn_null();
      }
      pn_set(pv_info, pn_str("used"), pn_bool(1));
      if (pn_truthy(pn_bool(!pn_truthy(pn_get(pv_info, pn_str("mutable")))))) {
        (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E303"), ({ PVal _l887 = ({ PVal _l888 = pn_str("cannot assign to immutable variable '"); PVal _r888 = pn_get(pv_tgt, pn_str("name")); pn_add(_l888, _r888); }); PVal _r887 = pn_str("'"); pn_add(_l887, _r887); }), pn_get(pv_tgt, pn_str("line")), pn_get(pv_tgt, pn_str("col")), ({ PVal _l889 = ({ PVal _l890 = pn_str("declare it with 'var "); PVal _r890 = pn_get(pv_tgt, pn_str("name")); pn_add(_l890, _r890); }); PVal _r889 = pn_str(" = ...' to allow mutation"); pn_add(_l889, _r889); })));
      }
      if (pn_truthy(pn_bool(!pn_truthy(pf_types_compatible(pn_get(pv_info, pn_str("ty")), pv_rhs_ty))))) {
        (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l891 = ({ PVal _l892 = ({ PVal _l893 = ({ PVal _l894 = ({ PVal _l895 = pn_str("cannot assign "); PVal _r895 = pv_rhs_ty; pn_add(_l895, _r895); }); PVal _r894 = pn_str(" to '"); pn_add(_l894, _r894); }); PVal _r893 = pn_get(pv_tgt, pn_str("name")); pn_add(_l893, _r893); }); PVal _r892 = pn_str("' of type "); pn_add(_l892, _r892); }); PVal _r891 = pn_get(pv_info, pn_str("ty")); pn_add(_l891, _r891); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("ensure assigned value matches declared type")));
      }
    } else {
      if (pn_truthy(({ PVal _l896 = pn_get(pv_tgt, pn_str("k")); PVal _r896 = pn_str("Index"); pn_bool(pn_eq(_l896, _r896)); }))) {
        (void)(pf_check_expr(pv_c, pn_get(pv_tgt, pn_str("obj"))));
        (void)(pf_check_expr(pv_c, pn_get(pv_tgt, pn_str("idx"))));
      } else {
        if (pn_truthy(({ PVal _l897 = pn_get(pv_tgt, pn_str("k")); PVal _r897 = pn_str("Field"); pn_bool(pn_eq(_l897, _r897)); }))) {
          (void)(pf_check_expr(pv_c, pn_get(pv_tgt, pn_str("obj"))));
        }
      }
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l898 = pv_k; PVal _r898 = pn_str("Fn"); pn_bool(pn_eq(_l898, _r898)); }))) {
    (void)(pf_push_scope(pv_c));
    (void)(pn_list_push(pn_get(pv_c, pn_str("ret_stack")), pn_get(pv_s, pn_str("ret"))));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l899 = pv_i; PVal _r899 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l899, _r899) < 0); }))) {
      PVal pv_prm = pn_get(pn_get(pv_s, pn_str("params")), pv_i);
      (void)(pf_define_var(pv_c, pn_get(pv_prm, pn_str("name")), pn_get(pv_prm, pn_str("ty")), pn_bool(1), pn_str("param"), pn_get(pv_prm, pn_str("line")), pn_get(pv_prm, pn_str("col"))));
      pv_i = ({ PVal _l900 = pv_i; PVal _r900 = pn_int(1LL); pn_add(_l900, _r900); });
    }
    (void)(pf_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    if (pn_truthy(({ PVal _a901 = ({ PVal _a902 = ({ PVal _l903 = pn_get(pv_s, pn_str("ret")); PVal _r903 = pn_str("any"); pn_bool(!pn_eq(_l903, _r903)); }); pn_truthy(_a902) ? (({ PVal _l904 = pn_get(pv_s, pn_str("ret")); PVal _r904 = pn_str("null"); pn_bool(!pn_eq(_l904, _r904)); })) : _a902; }); pn_truthy(_a901) ? (pn_bool(!pn_truthy(pf_always_returns(pn_get(pv_s, pn_str("body")))))) : _a901; }))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E308"), ({ PVal _l905 = ({ PVal _l906 = ({ PVal _l907 = pn_str("function '"); PVal _r907 = pn_get(pv_s, pn_str("name")); pn_add(_l907, _r907); }); PVal _r906 = pn_str("' may exit without returning "); pn_add(_l906, _r906); }); PVal _r905 = pn_get(pv_s, pn_str("ret")); pn_add(_l905, _r905); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("add a 'return' statement on every path")));
    }
    (void)(pn_list_pop(pn_get(pv_c, pn_str("ret_stack"))));
    (void)(pf_pop_scope(pv_c));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l908 = pv_k; PVal _r908 = pn_str("Return"); pn_bool(pn_eq(_l908, _r908)); }))) {
    if (pn_truthy(({ PVal _l909 = pn_len(pn_get(pv_c, pn_str("ret_stack"))); PVal _r909 = pn_int(0LL); pn_bool(pn_eq(_l909, _r909)); }))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E310"), pn_str("'return' outside of function"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("only use 'return' inside an 'fn' body")));
      return pn_null();
    }
    PVal pv_expected = pn_get(pn_get(pv_c, pn_str("ret_stack")), ({ PVal _l910 = pn_len(pn_get(pv_c, pn_str("ret_stack"))); PVal _r910 = pn_int(1LL); pn_sub(_l910, _r910); }));
    PVal pv_actual = pn_str("null");
    if (pn_truthy(({ PVal _l911 = pn_get(pv_s, pn_str("val")); PVal _r911 = pn_null(); pn_bool(!pn_eq(_l911, _r911)); }))) {
      pv_actual = pf_check_expr(pv_c, pn_get(pv_s, pn_str("val")));
    }
    if (pn_truthy(pn_bool(!pn_truthy(pf_types_compatible(pv_expected, pv_actual))))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E307"), ({ PVal _l912 = ({ PVal _l913 = ({ PVal _l914 = pn_str("return type mismatch: expected "); PVal _r914 = pv_expected; pn_add(_l914, _r914); }); PVal _r913 = pn_str(", got "); pn_add(_l913, _r913); }); PVal _r912 = pv_actual; pn_add(_l912, _r912); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), ({ PVal _l915 = pn_str("return a value of type "); PVal _r915 = pv_expected; pn_add(_l915, _r915); })));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _o916 = ({ PVal _l917 = pv_k; PVal _r917 = pn_str("Break"); pn_bool(pn_eq(_l917, _r917)); }); pn_truthy(_o916) ? _o916 : (({ PVal _l918 = pv_k; PVal _r918 = pn_str("Continue"); pn_bool(pn_eq(_l918, _r918)); })); }))) {
    if (pn_truthy(({ PVal _l919 = pn_get(pv_c, pn_str("loop_depth")); PVal _r919 = pn_int(0LL); pn_bool(pn_eq(_l919, _r919)); }))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E310"), ({ PVal _l920 = ({ PVal _l921 = pn_str("'"); PVal _r921 = pn_lower(pv_k); pn_add(_l921, _r921); }); PVal _r920 = pn_str("' outside of loop"); pn_add(_l920, _r920); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("use inside 'while' or 'for'")));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l922 = pv_k; PVal _r922 = pn_str("If"); pn_bool(pn_eq(_l922, _r922)); }))) {
    PVal pv_ct = pf_check_expr(pv_c, pn_get(pv_s, pn_str("cond")));
    if (pn_truthy(({ PVal _a923 = ({ PVal _l924 = pv_ct; PVal _r924 = pn_str("any"); pn_bool(!pn_eq(_l924, _r924)); }); pn_truthy(_a923) ? (({ PVal _l925 = pv_ct; PVal _r925 = pn_str("bool"); pn_bool(!pn_eq(_l925, _r925)); })) : _a923; }))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l926 = pn_str("condition must be bool, got "); PVal _r926 = pv_ct; pn_add(_l926, _r926); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("use a boolean comparison")));
    }
    (void)(pf_push_scope(pv_c));
    (void)(pf_check_stmts(pv_c, pn_get(pv_s, pn_str("then"))));
    (void)(pf_pop_scope(pv_c));
    if (pn_truthy(({ PVal _l927 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r927 = pn_int(0LL); pn_bool(pn_cmp(_l927, _r927) > 0); }))) {
      (void)(pf_push_scope(pv_c));
      (void)(pf_check_stmts(pv_c, pn_get(pv_s, pn_str("else"))));
      (void)(pf_pop_scope(pv_c));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l928 = pv_k; PVal _r928 = pn_str("While"); pn_bool(pn_eq(_l928, _r928)); }))) {
    PVal pv_ct = pf_check_expr(pv_c, pn_get(pv_s, pn_str("cond")));
    if (pn_truthy(({ PVal _a929 = ({ PVal _l930 = pv_ct; PVal _r930 = pn_str("any"); pn_bool(!pn_eq(_l930, _r930)); }); pn_truthy(_a929) ? (({ PVal _l931 = pv_ct; PVal _r931 = pn_str("bool"); pn_bool(!pn_eq(_l931, _r931)); })) : _a929; }))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l932 = pn_str("while condition must be bool, got "); PVal _r932 = pv_ct; pn_add(_l932, _r932); }), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col")), pn_str("use a boolean expression")));
    }
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l933 = pn_get(pv_c, pn_str("loop_depth")); PVal _r933 = pn_int(1LL); pn_add(_l933, _r933); }));
    (void)(pf_push_scope(pv_c));
    (void)(pf_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    (void)(pf_pop_scope(pv_c));
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l934 = pn_get(pv_c, pn_str("loop_depth")); PVal _r934 = pn_int(1LL); pn_sub(_l934, _r934); }));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l935 = pv_k; PVal _r935 = pn_str("For"); pn_bool(pn_eq(_l935, _r935)); }))) {
    (void)(pf_check_expr(pv_c, pn_get(pv_s, pn_str("iter"))));
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l936 = pn_get(pv_c, pn_str("loop_depth")); PVal _r936 = pn_int(1LL); pn_add(_l936, _r936); }));
    (void)(pf_push_scope(pv_c));
    (void)(pf_define_var(pv_c, pn_get(pv_s, pn_str("var")), pn_str("any"), pn_bool(0), pn_str("loop"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
    (void)(pf_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    (void)(pf_pop_scope(pv_c));
    pn_set(pv_c, pn_str("loop_depth"), ({ PVal _l937 = pn_get(pv_c, pn_str("loop_depth")); PVal _r937 = pn_int(1LL); pn_sub(_l937, _r937); }));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l938 = pv_k; PVal _r938 = pn_str("Try"); pn_bool(pn_eq(_l938, _r938)); }))) {
    (void)(pf_push_scope(pv_c));
    (void)(pf_check_stmts(pv_c, pn_get(pv_s, pn_str("body"))));
    (void)(pf_pop_scope(pv_c));
    if (pn_truthy(({ PVal _l939 = pn_len(pn_get(pv_s, pn_str("catch"))); PVal _r939 = pn_int(0LL); pn_bool(pn_cmp(_l939, _r939) > 0); }))) {
      (void)(pf_push_scope(pv_c));
      (void)(pf_define_var(pv_c, pn_get(pv_s, pn_str("err")), pn_str("any"), pn_bool(0), pn_str("param"), pn_get(pv_s, pn_str("line")), pn_get(pv_s, pn_str("col"))));
      (void)(pf_check_stmts(pv_c, pn_get(pv_s, pn_str("catch"))));
      (void)(pf_pop_scope(pv_c));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _o940 = ({ PVal _l941 = pv_k; PVal _r941 = pn_str("Throw"); pn_bool(pn_eq(_l941, _r941)); }); pn_truthy(_o940) ? _o940 : (({ PVal _l942 = pv_k; PVal _r942 = pn_str("Assert"); pn_bool(pn_eq(_l942, _r942)); })); }))) {
    (void)(pf_check_expr(pv_c, pn_get(pv_s, pn_str("val"))));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l943 = pv_k; PVal _r943 = pn_str("ExprStmt"); pn_bool(pn_eq(_l943, _r943)); }))) {
    (void)(pf_check_expr(pv_c, pn_get(pv_s, pn_str("expr"))));
    return pn_null();
  }
  return pn_null();
}

static PVal pf_check_expr(PVal pv_c, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l944 = pv_k; PVal _r944 = pn_str("Int"); pn_bool(pn_eq(_l944, _r944)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l945 = pv_k; PVal _r945 = pn_str("Float"); pn_bool(pn_eq(_l945, _r945)); }))) {
    { PVal _rv = pn_str("float"); return _rv; }
  }
  if (pn_truthy(({ PVal _l946 = pv_k; PVal _r946 = pn_str("Str"); pn_bool(pn_eq(_l946, _r946)); }))) {
    { PVal _rv = pn_str("string"); return _rv; }
  }
  if (pn_truthy(({ PVal _l947 = pv_k; PVal _r947 = pn_str("Bool"); pn_bool(pn_eq(_l947, _r947)); }))) {
    { PVal _rv = pn_str("bool"); return _rv; }
  }
  if (pn_truthy(({ PVal _l948 = pv_k; PVal _r948 = pn_str("Null"); pn_bool(pn_eq(_l948, _r948)); }))) {
    { PVal _rv = pn_str("null"); return _rv; }
  }
  if (pn_truthy(({ PVal _l949 = pv_k; PVal _r949 = pn_str("Array"); pn_bool(pn_eq(_l949, _r949)); }))) {
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l950 = pv_i; PVal _r950 = pn_len(pn_get(pv_e, pn_str("items"))); pn_bool(pn_cmp(_l950, _r950) < 0); }))) {
      (void)(pf_check_expr(pv_c, pn_get(pn_get(pv_e, pn_str("items")), pv_i)));
      pv_i = ({ PVal _l951 = pv_i; PVal _r951 = pn_int(1LL); pn_add(_l951, _r951); });
    }
    { PVal _rv = pn_str("array"); return _rv; }
  }
  if (pn_truthy(({ PVal _l952 = pv_k; PVal _r952 = pn_str("Dict"); pn_bool(pn_eq(_l952, _r952)); }))) {
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l953 = pv_i; PVal _r953 = pn_len(pn_get(pv_e, pn_str("entries"))); pn_bool(pn_cmp(_l953, _r953) < 0); }))) {
      PVal pv_pair = pn_get(pn_get(pv_e, pn_str("entries")), pv_i);
      (void)(pf_check_expr(pv_c, pn_get(pv_pair, pn_int(0LL))));
      (void)(pf_check_expr(pv_c, pn_get(pv_pair, pn_int(1LL))));
      pv_i = ({ PVal _l954 = pv_i; PVal _r954 = pn_int(1LL); pn_add(_l954, _r954); });
    }
    { PVal _rv = pn_str("dict"); return _rv; }
  }
  if (pn_truthy(({ PVal _l955 = pv_k; PVal _r955 = pn_str("Ident"); pn_bool(pn_eq(_l955, _r955)); }))) {
    PVal pv_name = pn_get(pv_e, pn_str("name"));
    PVal pv_info = pf_lookup_var(pv_c, pv_name);
    if (pn_truthy(({ PVal _l956 = pv_info; PVal _r956 = pn_null(); pn_bool(!pn_eq(_l956, _r956)); }))) {
      pn_set(pv_info, pn_str("used"), pn_bool(1));
      { PVal _rv = pn_get(pv_info, pn_str("ty")); return _rv; }
    }
    if (pn_truthy(({ PVal _o957 = pn_dict_has(pn_get(pv_c, pn_str("funcs")), pv_name); pn_truthy(_o957) ? _o957 : (pn_dict_has(pn_get(pv_c, pn_str("builtins")), pv_name)); }))) {
      { PVal _rv = pn_str("fn"); return _rv; }
    }
    PVal pv_hint = pf_suggest_identifier(pv_name, pf_collect_names(pv_c));
    PVal pv_hmsg = ({ PVal _l958 = ({ PVal _l959 = pn_str("declare '"); PVal _r959 = pv_name; pn_add(_l959, _r959); }); PVal _r958 = pn_str("' before use"); pn_add(_l958, _r958); });
    if (pn_truthy(({ PVal _l960 = pv_hint; PVal _r960 = pn_str(""); pn_bool(!pn_eq(_l960, _r960)); }))) {
      pv_hmsg = ({ PVal _l961 = ({ PVal _l962 = pn_str("did you mean '"); PVal _r962 = pv_hint; pn_add(_l962, _r962); }); PVal _r961 = pn_str("'?"); pn_add(_l961, _r961); });
    }
    (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E301"), ({ PVal _l963 = ({ PVal _l964 = pn_str("undefined variable '"); PVal _r964 = pv_name; pn_add(_l964, _r964); }); PVal _r963 = pn_str("'"); pn_add(_l963, _r963); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pv_hmsg));
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l965 = pv_k; PVal _r965 = pn_str("Un"); pn_bool(pn_eq(_l965, _r965)); }))) {
    PVal pv_et = pf_check_expr(pv_c, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l966 = pn_get(pv_e, pn_str("op")); PVal _r966 = pn_str("not"); pn_bool(pn_eq(_l966, _r966)); }))) {
      { PVal _rv = pn_str("bool"); return _rv; }
    }
    if (pn_truthy(({ PVal _l967 = pn_get(pv_e, pn_str("op")); PVal _r967 = pn_str("-"); pn_bool(pn_eq(_l967, _r967)); }))) {
      if (pn_truthy(({ PVal _a968 = ({ PVal _a969 = ({ PVal _l970 = pv_et; PVal _r970 = pn_str("any"); pn_bool(!pn_eq(_l970, _r970)); }); pn_truthy(_a969) ? (({ PVal _l971 = pv_et; PVal _r971 = pn_str("int"); pn_bool(!pn_eq(_l971, _r971)); })) : _a969; }); pn_truthy(_a968) ? (({ PVal _l972 = pv_et; PVal _r972 = pn_str("float"); pn_bool(!pn_eq(_l972, _r972)); })) : _a968; }))) {
        (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l973 = pn_str("cannot negate "); PVal _r973 = pv_et; pn_add(_l973, _r973); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("unary '-' expects int or float")));
      }
      { PVal _rv = pv_et; return _rv; }
    }
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l974 = pv_k; PVal _r974 = pn_str("Bin"); pn_bool(pn_eq(_l974, _r974)); }))) {
    PVal pv_lt = pf_check_expr(pv_c, pn_get(pv_e, pn_str("l")));
    PVal pv_rt = pf_check_expr(pv_c, pn_get(pv_e, pn_str("r")));
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _a975 = ({ PVal _a976 = ({ PVal _o977 = ({ PVal _o978 = ({ PVal _l979 = pv_op; PVal _r979 = pn_str("/"); pn_bool(pn_eq(_l979, _r979)); }); pn_truthy(_o978) ? _o978 : (({ PVal _l980 = pv_op; PVal _r980 = pn_str("div"); pn_bool(pn_eq(_l980, _r980)); })); }); pn_truthy(_o977) ? _o977 : (({ PVal _l981 = pv_op; PVal _r981 = pn_str("%"); pn_bool(pn_eq(_l981, _r981)); })); }); pn_truthy(_a976) ? (({ PVal _l982 = pn_get(pn_get(pv_e, pn_str("r")), pn_str("k")); PVal _r982 = pn_str("Int"); pn_bool(pn_eq(_l982, _r982)); })) : _a976; }); pn_truthy(_a975) ? (({ PVal _l983 = pn_get(pn_get(pv_e, pn_str("r")), pn_str("v")); PVal _r983 = pn_int(0LL); pn_bool(pn_eq(_l983, _r983)); })) : _a975; }))) {
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E309"), pn_str("division by zero"), pn_get(pn_get(pv_e, pn_str("r")), pn_str("line")), pn_get(pn_get(pv_e, pn_str("r")), pn_str("col")), pn_str("divisor cannot be constant 0")));
    }
    if (pn_truthy(({ PVal _o984 = ({ PVal _o985 = ({ PVal _o986 = ({ PVal _o987 = ({ PVal _o988 = ({ PVal _o989 = ({ PVal _o990 = ({ PVal _l991 = pv_op; PVal _r991 = pn_str("=="); pn_bool(pn_eq(_l991, _r991)); }); pn_truthy(_o990) ? _o990 : (({ PVal _l992 = pv_op; PVal _r992 = pn_str("!="); pn_bool(pn_eq(_l992, _r992)); })); }); pn_truthy(_o989) ? _o989 : (({ PVal _l993 = pv_op; PVal _r993 = pn_str("<"); pn_bool(pn_eq(_l993, _r993)); })); }); pn_truthy(_o988) ? _o988 : (({ PVal _l994 = pv_op; PVal _r994 = pn_str("<="); pn_bool(pn_eq(_l994, _r994)); })); }); pn_truthy(_o987) ? _o987 : (({ PVal _l995 = pv_op; PVal _r995 = pn_str(">"); pn_bool(pn_eq(_l995, _r995)); })); }); pn_truthy(_o986) ? _o986 : (({ PVal _l996 = pv_op; PVal _r996 = pn_str(">="); pn_bool(pn_eq(_l996, _r996)); })); }); pn_truthy(_o985) ? _o985 : (({ PVal _l997 = pv_op; PVal _r997 = pn_str("and"); pn_bool(pn_eq(_l997, _r997)); })); }); pn_truthy(_o984) ? _o984 : (({ PVal _l998 = pv_op; PVal _r998 = pn_str("or"); pn_bool(pn_eq(_l998, _r998)); })); }))) {
      { PVal _rv = pn_str("bool"); return _rv; }
    }
    if (pn_truthy(({ PVal _l999 = pv_op; PVal _r999 = pn_str("+"); pn_bool(pn_eq(_l999, _r999)); }))) {
      if (pn_truthy(({ PVal _o1000 = ({ PVal _l1001 = pv_lt; PVal _r1001 = pn_str("string"); pn_bool(pn_eq(_l1001, _r1001)); }); pn_truthy(_o1000) ? _o1000 : (({ PVal _l1002 = pv_rt; PVal _r1002 = pn_str("string"); pn_bool(pn_eq(_l1002, _r1002)); })); }))) {
        { PVal _rv = pn_str("string"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1003 = ({ PVal _l1004 = pv_lt; PVal _r1004 = pn_str("int"); pn_bool(pn_eq(_l1004, _r1004)); }); pn_truthy(_a1003) ? (({ PVal _l1005 = pv_rt; PVal _r1005 = pn_str("int"); pn_bool(pn_eq(_l1005, _r1005)); })) : _a1003; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1006 = ({ PVal _o1007 = ({ PVal _l1008 = pv_lt; PVal _r1008 = pn_str("int"); pn_bool(pn_eq(_l1008, _r1008)); }); pn_truthy(_o1007) ? _o1007 : (({ PVal _l1009 = pv_lt; PVal _r1009 = pn_str("float"); pn_bool(pn_eq(_l1009, _r1009)); })); }); pn_truthy(_a1006) ? (({ PVal _o1010 = ({ PVal _l1011 = pv_rt; PVal _r1011 = pn_str("int"); pn_bool(pn_eq(_l1011, _r1011)); }); pn_truthy(_o1010) ? _o1010 : (({ PVal _l1012 = pv_rt; PVal _r1012 = pn_str("float"); pn_bool(pn_eq(_l1012, _r1012)); })); })) : _a1006; }))) {
        { PVal _rv = pn_str("float"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1013 = ({ PVal _l1014 = pv_lt; PVal _r1014 = pn_str("array"); pn_bool(pn_eq(_l1014, _r1014)); }); pn_truthy(_a1013) ? (({ PVal _l1015 = pv_rt; PVal _r1015 = pn_str("array"); pn_bool(pn_eq(_l1015, _r1015)); })) : _a1013; }))) {
        { PVal _rv = pn_str("array"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1016 = ({ PVal _l1017 = pv_lt; PVal _r1017 = pn_str("any"); pn_bool(!pn_eq(_l1017, _r1017)); }); pn_truthy(_a1016) ? (({ PVal _l1018 = pv_rt; PVal _r1018 = pn_str("any"); pn_bool(!pn_eq(_l1018, _r1018)); })) : _a1016; }))) {
        (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1019 = ({ PVal _l1020 = ({ PVal _l1021 = pn_str("invalid operands for '+': "); PVal _r1021 = pv_lt; pn_add(_l1021, _r1021); }); PVal _r1020 = pn_str(" and "); pn_add(_l1020, _r1020); }); PVal _r1019 = pv_rt; pn_add(_l1019, _r1019); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("convert with str(...) or match types")));
      }
      { PVal _rv = pn_str("any"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1022 = ({ PVal _o1023 = ({ PVal _o1024 = ({ PVal _o1025 = ({ PVal _l1026 = pv_op; PVal _r1026 = pn_str("-"); pn_bool(pn_eq(_l1026, _r1026)); }); pn_truthy(_o1025) ? _o1025 : (({ PVal _l1027 = pv_op; PVal _r1027 = pn_str("*"); pn_bool(pn_eq(_l1027, _r1027)); })); }); pn_truthy(_o1024) ? _o1024 : (({ PVal _l1028 = pv_op; PVal _r1028 = pn_str("/"); pn_bool(pn_eq(_l1028, _r1028)); })); }); pn_truthy(_o1023) ? _o1023 : (({ PVal _l1029 = pv_op; PVal _r1029 = pn_str("div"); pn_bool(pn_eq(_l1029, _r1029)); })); }); pn_truthy(_o1022) ? _o1022 : (({ PVal _l1030 = pv_op; PVal _r1030 = pn_str("%"); pn_bool(pn_eq(_l1030, _r1030)); })); }))) {
      if (pn_truthy(({ PVal _a1031 = ({ PVal _a1032 = ({ PVal _l1033 = pv_lt; PVal _r1033 = pn_str("any"); pn_bool(!pn_eq(_l1033, _r1033)); }); pn_truthy(_a1032) ? (({ PVal _l1034 = pv_lt; PVal _r1034 = pn_str("int"); pn_bool(!pn_eq(_l1034, _r1034)); })) : _a1032; }); pn_truthy(_a1031) ? (({ PVal _l1035 = pv_lt; PVal _r1035 = pn_str("float"); pn_bool(!pn_eq(_l1035, _r1035)); })) : _a1031; }))) {
        (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1036 = ({ PVal _l1037 = ({ PVal _l1038 = pn_str("operator '"); PVal _r1038 = pv_op; pn_add(_l1038, _r1038); }); PVal _r1037 = pn_str("' requires numeric left operand, got "); pn_add(_l1037, _r1037); }); PVal _r1036 = pv_lt; pn_add(_l1036, _r1036); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("use int or float")));
      }
      if (pn_truthy(({ PVal _a1039 = ({ PVal _a1040 = ({ PVal _l1041 = pv_rt; PVal _r1041 = pn_str("any"); pn_bool(!pn_eq(_l1041, _r1041)); }); pn_truthy(_a1040) ? (({ PVal _l1042 = pv_rt; PVal _r1042 = pn_str("int"); pn_bool(!pn_eq(_l1042, _r1042)); })) : _a1040; }); pn_truthy(_a1039) ? (({ PVal _l1043 = pv_rt; PVal _r1043 = pn_str("float"); pn_bool(!pn_eq(_l1043, _r1043)); })) : _a1039; }))) {
        (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E304"), ({ PVal _l1044 = ({ PVal _l1045 = ({ PVal _l1046 = pn_str("operator '"); PVal _r1046 = pv_op; pn_add(_l1046, _r1046); }); PVal _r1045 = pn_str("' requires numeric right operand, got "); pn_add(_l1045, _r1045); }); PVal _r1044 = pv_rt; pn_add(_l1044, _r1044); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("use int or float")));
      }
      if (pn_truthy(({ PVal _a1047 = ({ PVal _l1048 = pv_lt; PVal _r1048 = pn_str("int"); pn_bool(pn_eq(_l1048, _r1048)); }); pn_truthy(_a1047) ? (({ PVal _l1049 = pv_rt; PVal _r1049 = pn_str("int"); pn_bool(pn_eq(_l1049, _r1049)); })) : _a1047; }))) {
        { PVal _rv = pn_str("int"); return _rv; }
      }
      if (pn_truthy(({ PVal _a1050 = ({ PVal _o1051 = ({ PVal _l1052 = pv_lt; PVal _r1052 = pn_str("int"); pn_bool(pn_eq(_l1052, _r1052)); }); pn_truthy(_o1051) ? _o1051 : (({ PVal _l1053 = pv_lt; PVal _r1053 = pn_str("float"); pn_bool(pn_eq(_l1053, _r1053)); })); }); pn_truthy(_a1050) ? (({ PVal _o1054 = ({ PVal _l1055 = pv_rt; PVal _r1055 = pn_str("int"); pn_bool(pn_eq(_l1055, _r1055)); }); pn_truthy(_o1054) ? _o1054 : (({ PVal _l1056 = pv_rt; PVal _r1056 = pn_str("float"); pn_bool(pn_eq(_l1056, _r1056)); })); })) : _a1050; }))) {
        { PVal _rv = pn_str("float"); return _rv; }
      }
      { PVal _rv = pn_str("any"); return _rv; }
    }
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1057 = pv_k; PVal _r1057 = pn_str("Call"); pn_bool(pn_eq(_l1057, _r1057)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_arg_types = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1058 = pv_i; PVal _r1058 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l1058, _r1058) < 0); }))) {
      (void)(pn_list_push(pv_arg_types, pf_check_expr(pv_c, pn_get(pn_get(pv_e, pn_str("args")), pv_i))));
      pv_i = ({ PVal _l1059 = pv_i; PVal _r1059 = pn_int(1LL); pn_add(_l1059, _r1059); });
    }
    if (pn_truthy(({ PVal _l1060 = pn_get(pv_callee, pn_str("k")); PVal _r1060 = pn_str("Ident"); pn_bool(pn_eq(_l1060, _r1060)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("funcs")), pv_name))) {
        PVal pv_sig = pn_get(pn_get(pv_c, pn_str("funcs")), pv_name);
        PVal pv_expected_n = pn_len(pn_get(pv_sig, pn_str("params")));
        if (pn_truthy(({ PVal _l1061 = pn_len(pv_arg_types); PVal _r1061 = pv_expected_n; pn_bool(!pn_eq(_l1061, _r1061)); }))) {
          (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E305"), ({ PVal _l1062 = ({ PVal _l1063 = ({ PVal _l1064 = ({ PVal _l1065 = ({ PVal _l1066 = pn_str("function '"); PVal _r1066 = pv_name; pn_add(_l1066, _r1066); }); PVal _r1065 = pn_str("' expects "); pn_add(_l1065, _r1065); }); PVal _r1064 = pn_to_str(pv_expected_n); pn_add(_l1064, _r1064); }); PVal _r1063 = pn_str(" argument(s), got "); pn_add(_l1063, _r1063); }); PVal _r1062 = pn_to_str(pn_len(pv_arg_types)); pn_add(_l1062, _r1062); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), ({ PVal _l1067 = ({ PVal _l1068 = pn_str("pass exactly "); PVal _r1068 = pn_to_str(pv_expected_n); pn_add(_l1068, _r1068); }); PVal _r1067 = pn_str(" argument(s)"); pn_add(_l1067, _r1067); })));
        } else {
          PVal pv_j = pn_int(0LL);
          while (pn_truthy(({ PVal _l1069 = pv_j; PVal _r1069 = pv_expected_n; pn_bool(pn_cmp(_l1069, _r1069) < 0); }))) {
            if (pn_truthy(pn_bool(!pn_truthy(pf_types_compatible(pn_get(pn_get(pv_sig, pn_str("params")), pv_j), pn_get(pv_arg_types, pv_j)))))) {
              (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E306"), ({ PVal _l1070 = ({ PVal _l1071 = ({ PVal _l1072 = ({ PVal _l1073 = ({ PVal _l1074 = ({ PVal _l1075 = ({ PVal _l1076 = pn_str("argument "); PVal _r1076 = pn_to_str(({ PVal _l1077 = pv_j; PVal _r1077 = pn_int(1LL); pn_add(_l1077, _r1077); })); pn_add(_l1076, _r1076); }); PVal _r1075 = pn_str(" of '"); pn_add(_l1075, _r1075); }); PVal _r1074 = pv_name; pn_add(_l1074, _r1074); }); PVal _r1073 = pn_str("': expected "); pn_add(_l1073, _r1073); }); PVal _r1072 = pn_get(pn_get(pv_sig, pn_str("params")), pv_j); pn_add(_l1072, _r1072); }); PVal _r1071 = pn_str(", got "); pn_add(_l1071, _r1071); }); PVal _r1070 = pn_get(pv_arg_types, pv_j); pn_add(_l1070, _r1070); }), pn_get(pn_get(pn_get(pv_e, pn_str("args")), pv_j), pn_str("line")), pn_get(pn_get(pn_get(pv_e, pn_str("args")), pv_j), pn_str("col")), ({ PVal _l1078 = pn_str("pass a value of type "); PVal _r1078 = pn_get(pn_get(pv_sig, pn_str("params")), pv_j); pn_add(_l1078, _r1078); })));
            }
            pv_j = ({ PVal _l1079 = pv_j; PVal _r1079 = pn_int(1LL); pn_add(_l1079, _r1079); });
          }
        }
        { PVal _rv = pn_get(pv_sig, pn_str("ret")); return _rv; }
      }
      if (pn_truthy(pn_dict_has(pn_get(pv_c, pn_str("builtins")), pv_name))) {
        PVal pv_b = pn_get(pn_get(pv_c, pn_str("builtins")), pv_name);
        if (pn_truthy(({ PVal _o1080 = ({ PVal _l1081 = pn_len(pv_arg_types); PVal _r1081 = pn_get(pv_b, pn_str("min")); pn_bool(pn_cmp(_l1081, _r1081) < 0); }); pn_truthy(_o1080) ? _o1080 : (({ PVal _l1082 = pn_len(pv_arg_types); PVal _r1082 = pn_get(pv_b, pn_str("max")); pn_bool(pn_cmp(_l1082, _r1082) > 0); })); }))) {
          (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E305"), ({ PVal _l1083 = ({ PVal _l1084 = ({ PVal _l1085 = ({ PVal _l1086 = ({ PVal _l1087 = ({ PVal _l1088 = ({ PVal _l1089 = pn_str("builtin '"); PVal _r1089 = pv_name; pn_add(_l1089, _r1089); }); PVal _r1088 = pn_str("' expects "); pn_add(_l1088, _r1088); }); PVal _r1087 = pn_to_str(pn_get(pv_b, pn_str("min"))); pn_add(_l1087, _r1087); }); PVal _r1086 = pn_str(".."); pn_add(_l1086, _r1086); }); PVal _r1085 = pn_to_str(pn_get(pv_b, pn_str("max"))); pn_add(_l1085, _r1085); }); PVal _r1084 = pn_str(" arg(s), got "); pn_add(_l1084, _r1084); }); PVal _r1083 = pn_to_str(pn_len(pv_arg_types)); pn_add(_l1083, _r1083); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("fix argument count")));
        }
        { PVal _rv = pn_get(pv_b, pn_str("ret")); return _rv; }
      }
      PVal pv_info = pf_lookup_var(pv_c, pv_name);
      if (pn_truthy(({ PVal _l1090 = pv_info; PVal _r1090 = pn_null(); pn_bool(!pn_eq(_l1090, _r1090)); }))) {
        pn_set(pv_info, pn_str("used"), pn_bool(1));
        if (pn_truthy(({ PVal _a1091 = ({ PVal _l1092 = pn_get(pv_info, pn_str("ty")); PVal _r1092 = pn_str("any"); pn_bool(!pn_eq(_l1092, _r1092)); }); pn_truthy(_a1091) ? (({ PVal _l1093 = pn_get(pv_info, pn_str("ty")); PVal _r1093 = pn_str("fn"); pn_bool(!pn_eq(_l1093, _r1093)); })) : _a1091; }))) {
          (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E311"), ({ PVal _l1094 = ({ PVal _l1095 = ({ PVal _l1096 = ({ PVal _l1097 = pn_str("'"); PVal _r1097 = pv_name; pn_add(_l1097, _r1097); }); PVal _r1096 = pn_str("' of type "); pn_add(_l1096, _r1096); }); PVal _r1095 = pn_get(pv_info, pn_str("ty")); pn_add(_l1095, _r1095); }); PVal _r1094 = pn_str(" is not callable"); pn_add(_l1094, _r1094); }), pn_get(pv_e, pn_str("line")), pn_get(pv_e, pn_str("col")), pn_str("only functions can be called with '(...)'")));
        }
        { PVal _rv = pn_str("any"); return _rv; }
      }
      PVal pv_hint = pf_suggest_identifier(pv_name, pf_collect_names(pv_c));
      PVal pv_hmsg = ({ PVal _l1098 = ({ PVal _l1099 = pn_str("define 'fn "); PVal _r1099 = pv_name; pn_add(_l1099, _r1099); }); PVal _r1098 = pn_str("(...) { ... }' before calling it"); pn_add(_l1098, _r1098); });
      if (pn_truthy(({ PVal _l1100 = pv_hint; PVal _r1100 = pn_str(""); pn_bool(!pn_eq(_l1100, _r1100)); }))) {
        pv_hmsg = ({ PVal _l1101 = ({ PVal _l1102 = pn_str("did you mean '"); PVal _r1102 = pv_hint; pn_add(_l1102, _r1102); }); PVal _r1101 = pn_str("'?"); pn_add(_l1101, _r1101); });
      }
      (void)(pf_report_error(pn_get(pv_c, pn_str("ctx")), pn_str("E301"), ({ PVal _l1103 = ({ PVal _l1104 = pn_str("undefined function '"); PVal _r1104 = pv_name; pn_add(_l1104, _r1104); }); PVal _r1103 = pn_str("'"); pn_add(_l1103, _r1103); }), pn_get(pv_callee, pn_str("line")), pn_get(pv_callee, pn_str("col")), pv_hmsg));
      { PVal _rv = pn_str("any"); return _rv; }
    }
    (void)(pf_check_expr(pv_c, pv_callee));
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1105 = pv_k; PVal _r1105 = pn_str("Index"); pn_bool(pn_eq(_l1105, _r1105)); }))) {
    (void)(pf_check_expr(pv_c, pn_get(pv_e, pn_str("obj"))));
    (void)(pf_check_expr(pv_c, pn_get(pv_e, pn_str("idx"))));
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1106 = pv_k; PVal _r1106 = pn_str("Method"); pn_bool(pn_eq(_l1106, _r1106)); }))) {
    (void)(pf_check_expr(pv_c, pn_get(pv_e, pn_str("obj"))));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1107 = pv_i; PVal _r1107 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l1107, _r1107) < 0); }))) {
      (void)(pf_check_expr(pv_c, pn_get(pn_get(pv_e, pn_str("args")), pv_i)));
      pv_i = ({ PVal _l1108 = pv_i; PVal _r1108 = pn_int(1LL); pn_add(_l1108, _r1108); });
    }
    { PVal _rv = pn_str("any"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1109 = pv_k; PVal _r1109 = pn_str("Field"); pn_bool(pn_eq(_l1109, _r1109)); }))) {
    (void)(pf_check_expr(pv_c, pn_get(pv_e, pn_str("obj"))));
    { PVal _rv = pn_str("any"); return _rv; }
  }
  { PVal _rv = pn_str("any"); return _rv; }
  return pn_null();
}

static PVal pf_c_escape(PVal pv_text) {
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1110 = pv_i; PVal _r1110 = pn_len(pv_text); pn_bool(pn_cmp(_l1110, _r1110) < 0); }))) {
    PVal pv_ch = pn_get(pv_text, pv_i);
    if (pn_truthy(({ PVal _l1111 = pv_ch; PVal _r1111 = pn_str("\\"); pn_bool(pn_eq(_l1111, _r1111)); }))) {
      pv_out = ({ PVal _l1112 = pv_out; PVal _r1112 = pn_str("\\\\"); pn_add(_l1112, _r1112); });
    } else {
      if (pn_truthy(({ PVal _l1113 = pv_ch; PVal _r1113 = pn_str("\""); pn_bool(pn_eq(_l1113, _r1113)); }))) {
        pv_out = ({ PVal _l1114 = pv_out; PVal _r1114 = pn_str("\\\""); pn_add(_l1114, _r1114); });
      } else {
        if (pn_truthy(({ PVal _l1115 = pv_ch; PVal _r1115 = pn_str("\n"); pn_bool(pn_eq(_l1115, _r1115)); }))) {
          pv_out = ({ PVal _l1116 = pv_out; PVal _r1116 = pn_str("\\n"); pn_add(_l1116, _r1116); });
        } else {
          if (pn_truthy(({ PVal _l1117 = pv_ch; PVal _r1117 = pn_str("\r"); pn_bool(pn_eq(_l1117, _r1117)); }))) {
            pv_out = ({ PVal _l1118 = pv_out; PVal _r1118 = pn_str("\\r"); pn_add(_l1118, _r1118); });
          } else {
            if (pn_truthy(({ PVal _l1119 = pv_ch; PVal _r1119 = pn_str("\t"); pn_bool(pn_eq(_l1119, _r1119)); }))) {
              pv_out = ({ PVal _l1120 = pv_out; PVal _r1120 = pn_str("\\t"); pn_add(_l1120, _r1120); });
            } else {
              pv_out = ({ PVal _l1121 = pv_out; PVal _r1121 = pv_ch; pn_add(_l1121, _r1121); });
            }
          }
        }
      }
    }
    pv_i = ({ PVal _l1122 = pv_i; PVal _r1122 = pn_int(1LL); pn_add(_l1122, _r1122); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_c_type(PVal pv_ty) {
  if (pn_truthy(({ PVal _l1123 = pv_ty; PVal _r1123 = pn_str("int"); pn_bool(pn_eq(_l1123, _r1123)); }))) {
    { PVal _rv = pn_str("long long"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1124 = pv_ty; PVal _r1124 = pn_str("float"); pn_bool(pn_eq(_l1124, _r1124)); }))) {
    { PVal _rv = pn_str("double"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1125 = pv_ty; PVal _r1125 = pn_str("bool"); pn_bool(pn_eq(_l1125, _r1125)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1126 = pv_ty; PVal _r1126 = pn_str("string"); pn_bool(pn_eq(_l1126, _r1126)); }))) {
    { PVal _rv = pn_str("const char*"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1127 = pv_ty; PVal _r1127 = pn_str("array"); pn_bool(pn_eq(_l1127, _r1127)); }))) {
    { PVal _rv = pn_str("PanoArr"); return _rv; }
  }
  { PVal _rv = pn_str("long long"); return _rv; }
  return pn_null();
}

static PVal pf_infer_type(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1128 = pv_k; PVal _r1128 = pn_str("Int"); pn_bool(pn_eq(_l1128, _r1128)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1129 = pv_k; PVal _r1129 = pn_str("Float"); pn_bool(pn_eq(_l1129, _r1129)); }))) {
    { PVal _rv = pn_str("float"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1130 = pv_k; PVal _r1130 = pn_str("Bool"); pn_bool(pn_eq(_l1130, _r1130)); }))) {
    { PVal _rv = pn_str("bool"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1131 = pv_k; PVal _r1131 = pn_str("Str"); pn_bool(pn_eq(_l1131, _r1131)); }))) {
    { PVal _rv = pn_str("string"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1132 = pv_k; PVal _r1132 = pn_str("Array"); pn_bool(pn_eq(_l1132, _r1132)); }))) {
    { PVal _rv = pn_str("array"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1133 = pv_k; PVal _r1133 = pn_str("Ident"); pn_bool(pn_eq(_l1133, _r1133)); }))) {
    if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("vars")), pn_get(pv_e, pn_str("name"))))) {
      { PVal _rv = pn_get(pn_get(pv_state, pn_str("vars")), pn_get(pv_e, pn_str("name"))); return _rv; }
    }
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1134 = pv_k; PVal _r1134 = pn_str("Bin"); pn_bool(pn_eq(_l1134, _r1134)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _o1135 = ({ PVal _o1136 = ({ PVal _o1137 = ({ PVal _o1138 = ({ PVal _o1139 = ({ PVal _o1140 = ({ PVal _o1141 = ({ PVal _l1142 = pv_op; PVal _r1142 = pn_str("=="); pn_bool(pn_eq(_l1142, _r1142)); }); pn_truthy(_o1141) ? _o1141 : (({ PVal _l1143 = pv_op; PVal _r1143 = pn_str("!="); pn_bool(pn_eq(_l1143, _r1143)); })); }); pn_truthy(_o1140) ? _o1140 : (({ PVal _l1144 = pv_op; PVal _r1144 = pn_str("<"); pn_bool(pn_eq(_l1144, _r1144)); })); }); pn_truthy(_o1139) ? _o1139 : (({ PVal _l1145 = pv_op; PVal _r1145 = pn_str("<="); pn_bool(pn_eq(_l1145, _r1145)); })); }); pn_truthy(_o1138) ? _o1138 : (({ PVal _l1146 = pv_op; PVal _r1146 = pn_str(">"); pn_bool(pn_eq(_l1146, _r1146)); })); }); pn_truthy(_o1137) ? _o1137 : (({ PVal _l1147 = pv_op; PVal _r1147 = pn_str(">="); pn_bool(pn_eq(_l1147, _r1147)); })); }); pn_truthy(_o1136) ? _o1136 : (({ PVal _l1148 = pv_op; PVal _r1148 = pn_str("and"); pn_bool(pn_eq(_l1148, _r1148)); })); }); pn_truthy(_o1135) ? _o1135 : (({ PVal _l1149 = pv_op; PVal _r1149 = pn_str("or"); pn_bool(pn_eq(_l1149, _r1149)); })); }))) {
      { PVal _rv = pn_str("bool"); return _rv; }
    }
    PVal pv_lt = pf_infer_type(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rt = pf_infer_type(pv_state, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _a1150 = ({ PVal _l1151 = pv_op; PVal _r1151 = pn_str("+"); pn_bool(pn_eq(_l1151, _r1151)); }); pn_truthy(_a1150) ? (({ PVal _o1152 = ({ PVal _l1153 = pv_lt; PVal _r1153 = pn_str("string"); pn_bool(pn_eq(_l1153, _r1153)); }); pn_truthy(_o1152) ? _o1152 : (({ PVal _l1154 = pv_rt; PVal _r1154 = pn_str("string"); pn_bool(pn_eq(_l1154, _r1154)); })); })) : _a1150; }))) {
      { PVal _rv = pn_str("string"); return _rv; }
    }
    if (pn_truthy(({ PVal _o1155 = ({ PVal _l1156 = pv_lt; PVal _r1156 = pn_str("float"); pn_bool(pn_eq(_l1156, _r1156)); }); pn_truthy(_o1155) ? _o1155 : (({ PVal _l1157 = pv_rt; PVal _r1157 = pn_str("float"); pn_bool(pn_eq(_l1157, _r1157)); })); }))) {
      { PVal _rv = pn_str("float"); return _rv; }
    }
    { PVal _rv = pn_str("int"); return _rv; }
  }
  if (pn_truthy(({ PVal _a1158 = ({ PVal _l1159 = pv_k; PVal _r1159 = pn_str("Call"); pn_bool(pn_eq(_l1159, _r1159)); }); pn_truthy(_a1158) ? (({ PVal _l1160 = pn_get(pn_get(pv_e, pn_str("callee")), pn_str("k")); PVal _r1160 = pn_str("Ident"); pn_bool(pn_eq(_l1160, _r1160)); })) : _a1158; }))) {
    PVal pv_name = pn_get(pn_get(pv_e, pn_str("callee")), pn_str("name"));
    if (pn_truthy(({ PVal _o1161 = ({ PVal _l1162 = pv_name; PVal _r1162 = pn_str("len"); pn_bool(pn_eq(_l1162, _r1162)); }); pn_truthy(_o1161) ? _o1161 : (({ PVal _l1163 = pv_name; PVal _r1163 = pn_str("int"); pn_bool(pn_eq(_l1163, _r1163)); })); }))) {
      { PVal _rv = pn_str("int"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1164 = pv_name; PVal _r1164 = pn_str("float"); pn_bool(pn_eq(_l1164, _r1164)); }))) {
      { PVal _rv = pn_str("float"); return _rv; }
    }
    if (pn_truthy(({ PVal _l1165 = pv_name; PVal _r1165 = pn_str("str"); pn_bool(pn_eq(_l1165, _r1165)); }))) {
      { PVal _rv = pn_str("string"); return _rv; }
    }
    if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("fn_rets")), pv_name))) {
      { PVal _rv = pn_get(pn_get(pv_state, pn_str("fn_rets")), pv_name); return _rv; }
    }
  }
  if (pn_truthy(({ PVal _l1166 = pv_k; PVal _r1166 = pn_str("Index"); pn_bool(pn_eq(_l1166, _r1166)); }))) {
    { PVal _rv = pn_str("int"); return _rv; }
  }
  { PVal _rv = pn_str("int"); return _rv; }
  return pn_null();
}

static PVal pf_emit_print(PVal pv_state, PVal pv_args) {
  if (pn_truthy(({ PVal _l1167 = pn_len(pv_args); PVal _r1167 = pn_int(0LL); pn_bool(pn_eq(_l1167, _r1167)); }))) {
    pn_set(pv_state, pn_str("need_puts"), pn_bool(1));
    { PVal _rv = pn_str("puts(\"\")"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1168 = pn_len(pv_args); PVal _r1168 = pn_int(1LL); pn_bool(pn_eq(_l1168, _r1168)); }))) {
    PVal pv_a = pn_get(pv_args, pn_int(0LL));
    PVal pv_ty = pf_infer_type(pv_state, pv_a);
    PVal pv_code = pf_emit_expr(pv_state, pv_a);
    if (pn_truthy(({ PVal _l1169 = pv_ty; PVal _r1169 = pn_str("string"); pn_bool(pn_eq(_l1169, _r1169)); }))) {
      pn_set(pv_state, pn_str("need_puts"), pn_bool(1));
      { PVal _rv = ({ PVal _l1170 = ({ PVal _l1171 = pn_str("puts("); PVal _r1171 = pv_code; pn_add(_l1171, _r1171); }); PVal _r1170 = pn_str(")"); pn_add(_l1170, _r1170); }); return _rv; }
    }
    pn_set(pv_state, pn_str("need_printf"), pn_bool(1));
    if (pn_truthy(({ PVal _l1172 = pv_ty; PVal _r1172 = pn_str("float"); pn_bool(pn_eq(_l1172, _r1172)); }))) {
      { PVal _rv = ({ PVal _l1173 = ({ PVal _l1174 = pn_str("printf(\"%g\\n\", (double)("); PVal _r1174 = pv_code; pn_add(_l1174, _r1174); }); PVal _r1173 = pn_str("))"); pn_add(_l1173, _r1173); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l1175 = pv_ty; PVal _r1175 = pn_str("bool"); pn_bool(pn_eq(_l1175, _r1175)); }))) {
      { PVal _rv = ({ PVal _l1176 = ({ PVal _l1177 = pn_str("puts(("); PVal _r1177 = pv_code; pn_add(_l1177, _r1177); }); PVal _r1176 = pn_str(") ? \"true\" : \"false\")"); pn_add(_l1176, _r1176); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l1178 = ({ PVal _l1179 = pn_str("printf(\"%lld\\n\", (long long)("); PVal _r1179 = pv_code; pn_add(_l1179, _r1179); }); PVal _r1178 = pn_str("))"); pn_add(_l1178, _r1178); }); return _rv; }
  }
  pn_set(pv_state, pn_str("need_printf"), pn_bool(1));
  PVal pv_fmt = pn_str("");
  PVal pv_vals = pn_list_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1180 = pv_i; PVal _r1180 = pn_len(pv_args); pn_bool(pn_cmp(_l1180, _r1180) < 0); }))) {
    if (pn_truthy(({ PVal _l1181 = pv_i; PVal _r1181 = pn_int(0LL); pn_bool(pn_cmp(_l1181, _r1181) > 0); }))) {
      pv_fmt = ({ PVal _l1182 = pv_fmt; PVal _r1182 = pn_str(" "); pn_add(_l1182, _r1182); });
    }
    PVal pv_a = pn_get(pv_args, pv_i);
    PVal pv_ty = pf_infer_type(pv_state, pv_a);
    PVal pv_code = pf_emit_expr(pv_state, pv_a);
    if (pn_truthy(({ PVal _l1183 = pv_ty; PVal _r1183 = pn_str("string"); pn_bool(pn_eq(_l1183, _r1183)); }))) {
      pv_fmt = ({ PVal _l1184 = pv_fmt; PVal _r1184 = pn_str("%s"); pn_add(_l1184, _r1184); });
      (void)(pn_list_push(pv_vals, pv_code));
    } else {
      if (pn_truthy(({ PVal _l1185 = pv_ty; PVal _r1185 = pn_str("float"); pn_bool(pn_eq(_l1185, _r1185)); }))) {
        pv_fmt = ({ PVal _l1186 = pv_fmt; PVal _r1186 = pn_str("%g"); pn_add(_l1186, _r1186); });
        (void)(pn_list_push(pv_vals, ({ PVal _l1187 = ({ PVal _l1188 = pn_str("(double)("); PVal _r1188 = pv_code; pn_add(_l1188, _r1188); }); PVal _r1187 = pn_str(")"); pn_add(_l1187, _r1187); })));
      } else {
        if (pn_truthy(({ PVal _l1189 = pv_ty; PVal _r1189 = pn_str("bool"); pn_bool(pn_eq(_l1189, _r1189)); }))) {
          pv_fmt = ({ PVal _l1190 = pv_fmt; PVal _r1190 = pn_str("%s"); pn_add(_l1190, _r1190); });
          (void)(pn_list_push(pv_vals, ({ PVal _l1191 = ({ PVal _l1192 = pn_str("("); PVal _r1192 = pv_code; pn_add(_l1192, _r1192); }); PVal _r1191 = pn_str(") ? \"true\" : \"false\""); pn_add(_l1191, _r1191); })));
        } else {
          pv_fmt = ({ PVal _l1193 = pv_fmt; PVal _r1193 = pn_str("%lld"); pn_add(_l1193, _r1193); });
          (void)(pn_list_push(pv_vals, ({ PVal _l1194 = ({ PVal _l1195 = pn_str("(long long)("); PVal _r1195 = pv_code; pn_add(_l1195, _r1195); }); PVal _r1194 = pn_str(")"); pn_add(_l1194, _r1194); })));
        }
      }
    }
    pv_i = ({ PVal _l1196 = pv_i; PVal _r1196 = pn_int(1LL); pn_add(_l1196, _r1196); });
  }
  { PVal _rv = ({ PVal _l1197 = ({ PVal _l1198 = ({ PVal _l1199 = ({ PVal _l1200 = pn_str("printf(\""); PVal _r1200 = pv_fmt; pn_add(_l1200, _r1200); }); PVal _r1199 = pn_str("\\n\", "); pn_add(_l1199, _r1199); }); PVal _r1198 = pn_join(pv_vals, pn_str(", ")); pn_add(_l1198, _r1198); }); PVal _r1197 = pn_str(")"); pn_add(_l1197, _r1197); }); return _rv; }
  return pn_null();
}

static PVal pf_emit_expr(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1201 = pv_k; PVal _r1201 = pn_str("Int"); pn_bool(pn_eq(_l1201, _r1201)); }))) {
    { PVal _rv = ({ PVal _l1202 = pn_to_str(pn_get(pv_e, pn_str("v"))); PVal _r1202 = pn_str("LL"); pn_add(_l1202, _r1202); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1203 = pv_k; PVal _r1203 = pn_str("Float"); pn_bool(pn_eq(_l1203, _r1203)); }))) {
    { PVal _rv = pn_to_str(pn_get(pv_e, pn_str("v"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l1204 = pv_k; PVal _r1204 = pn_str("Bool"); pn_bool(pn_eq(_l1204, _r1204)); }))) {
    if (pn_truthy(pn_get(pv_e, pn_str("v")))) {
      { PVal _rv = pn_str("1"); return _rv; }
    }
    { PVal _rv = pn_str("0"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1205 = pv_k; PVal _r1205 = pn_str("Null"); pn_bool(pn_eq(_l1205, _r1205)); }))) {
    { PVal _rv = pn_str("0LL"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1206 = pv_k; PVal _r1206 = pn_str("Str"); pn_bool(pn_eq(_l1206, _r1206)); }))) {
    { PVal _rv = ({ PVal _l1207 = ({ PVal _l1208 = pn_str("\""); PVal _r1208 = pf_c_escape(pn_get(pv_e, pn_str("v"))); pn_add(_l1208, _r1208); }); PVal _r1207 = pn_str("\""); pn_add(_l1207, _r1207); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1209 = pv_k; PVal _r1209 = pn_str("Ident"); pn_bool(pn_eq(_l1209, _r1209)); }))) {
    { PVal _rv = pn_get(pv_e, pn_str("name")); return _rv; }
  }
  if (pn_truthy(({ PVal _l1210 = pv_k; PVal _r1210 = pn_str("Array"); pn_bool(pn_eq(_l1210, _r1210)); }))) {
    pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
    PVal pv_items = pn_get(pv_e, pn_str("items"));
    PVal pv_parts = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1211 = pv_i; PVal _r1211 = pn_len(pv_items); pn_bool(pn_cmp(_l1211, _r1211) < 0); }))) {
      (void)(pn_list_push(pv_parts, pf_emit_expr(pv_state, pn_get(pv_items, pv_i))));
      pv_i = ({ PVal _l1212 = pv_i; PVal _r1212 = pn_int(1LL); pn_add(_l1212, _r1212); });
    }
    if (pn_truthy(({ PVal _l1213 = pn_len(pv_parts); PVal _r1213 = pn_int(0LL); pn_bool(pn_eq(_l1213, _r1213)); }))) {
      { PVal _rv = pn_str("pano_arr_new(0)"); return _rv; }
    }
    { PVal _rv = ({ PVal _l1214 = ({ PVal _l1215 = ({ PVal _l1216 = ({ PVal _l1217 = pn_str("pano_arr_of("); PVal _r1217 = pn_to_str(pn_len(pv_parts)); pn_add(_l1217, _r1217); }); PVal _r1216 = pn_str(", (long long[]){"); pn_add(_l1216, _r1216); }); PVal _r1215 = pn_join(pv_parts, pn_str(", ")); pn_add(_l1215, _r1215); }); PVal _r1214 = pn_str("})"); pn_add(_l1214, _r1214); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1218 = pv_k; PVal _r1218 = pn_str("Index"); pn_bool(pn_eq(_l1218, _r1218)); }))) {
    pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
    { PVal _rv = ({ PVal _l1219 = ({ PVal _l1220 = ({ PVal _l1221 = ({ PVal _l1222 = pn_str("("); PVal _r1222 = pf_emit_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l1222, _r1222); }); PVal _r1221 = pn_str(".data["); pn_add(_l1221, _r1221); }); PVal _r1220 = pf_emit_expr(pv_state, pn_get(pv_e, pn_str("idx"))); pn_add(_l1220, _r1220); }); PVal _r1219 = pn_str("])"); pn_add(_l1219, _r1219); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1223 = pv_k; PVal _r1223 = pn_str("Un"); pn_bool(pn_eq(_l1223, _r1223)); }))) {
    if (pn_truthy(({ PVal _l1224 = pn_get(pv_e, pn_str("op")); PVal _r1224 = pn_str("not"); pn_bool(pn_eq(_l1224, _r1224)); }))) {
      { PVal _rv = ({ PVal _l1225 = ({ PVal _l1226 = pn_str("(!"); PVal _r1226 = pf_emit_expr(pv_state, pn_get(pv_e, pn_str("e"))); pn_add(_l1226, _r1226); }); PVal _r1225 = pn_str(")"); pn_add(_l1225, _r1225); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l1227 = ({ PVal _l1228 = pn_str("(-"); PVal _r1228 = pf_emit_expr(pv_state, pn_get(pv_e, pn_str("e"))); pn_add(_l1228, _r1228); }); PVal _r1227 = pn_str(")"); pn_add(_l1227, _r1227); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1229 = pv_k; PVal _r1229 = pn_str("Bin"); pn_bool(pn_eq(_l1229, _r1229)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    PVal pv_lt = pf_infer_type(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rt = pf_infer_type(pv_state, pn_get(pv_e, pn_str("r")));
    PVal pv_lc = pf_emit_expr(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rc = pf_emit_expr(pv_state, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _a1230 = ({ PVal _l1231 = pv_lt; PVal _r1231 = pn_str("string"); pn_bool(pn_eq(_l1231, _r1231)); }); pn_truthy(_a1230) ? (({ PVal _l1232 = pv_rt; PVal _r1232 = pn_str("string"); pn_bool(pn_eq(_l1232, _r1232)); })) : _a1230; }))) {
      if (pn_truthy(({ PVal _l1233 = pv_op; PVal _r1233 = pn_str("+"); pn_bool(pn_eq(_l1233, _r1233)); }))) {
        pn_set(pv_state, pn_str("need_strcat"), pn_bool(1));
        { PVal _rv = ({ PVal _l1234 = ({ PVal _l1235 = ({ PVal _l1236 = ({ PVal _l1237 = pn_str("pano_str_cat("); PVal _r1237 = pv_lc; pn_add(_l1237, _r1237); }); PVal _r1236 = pn_str(", "); pn_add(_l1236, _r1236); }); PVal _r1235 = pv_rc; pn_add(_l1235, _r1235); }); PVal _r1234 = pn_str(")"); pn_add(_l1234, _r1234); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1238 = pv_op; PVal _r1238 = pn_str("=="); pn_bool(pn_eq(_l1238, _r1238)); }))) {
        pn_set(pv_state, pn_str("need_strcmp"), pn_bool(1));
        { PVal _rv = ({ PVal _l1239 = ({ PVal _l1240 = ({ PVal _l1241 = ({ PVal _l1242 = pn_str("(strcmp("); PVal _r1242 = pv_lc; pn_add(_l1242, _r1242); }); PVal _r1241 = pn_str(", "); pn_add(_l1241, _r1241); }); PVal _r1240 = pv_rc; pn_add(_l1240, _r1240); }); PVal _r1239 = pn_str(") == 0)"); pn_add(_l1239, _r1239); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1243 = pv_op; PVal _r1243 = pn_str("!="); pn_bool(pn_eq(_l1243, _r1243)); }))) {
        pn_set(pv_state, pn_str("need_strcmp"), pn_bool(1));
        { PVal _rv = ({ PVal _l1244 = ({ PVal _l1245 = ({ PVal _l1246 = ({ PVal _l1247 = pn_str("(strcmp("); PVal _r1247 = pv_lc; pn_add(_l1247, _r1247); }); PVal _r1246 = pn_str(", "); pn_add(_l1246, _r1246); }); PVal _r1245 = pv_rc; pn_add(_l1245, _r1245); }); PVal _r1244 = pn_str(") != 0)"); pn_add(_l1244, _r1244); }); return _rv; }
      }
    }
    if (pn_truthy(({ PVal _l1248 = pv_op; PVal _r1248 = pn_str("div"); pn_bool(pn_eq(_l1248, _r1248)); }))) {
      pv_op = pn_str("/");
    } else {
      if (pn_truthy(({ PVal _l1249 = pv_op; PVal _r1249 = pn_str("and"); pn_bool(pn_eq(_l1249, _r1249)); }))) {
        pv_op = pn_str("&&");
      } else {
        if (pn_truthy(({ PVal _l1250 = pv_op; PVal _r1250 = pn_str("or"); pn_bool(pn_eq(_l1250, _r1250)); }))) {
          pv_op = pn_str("||");
        }
      }
    }
    { PVal _rv = ({ PVal _l1251 = ({ PVal _l1252 = ({ PVal _l1253 = ({ PVal _l1254 = ({ PVal _l1255 = ({ PVal _l1256 = pn_str("("); PVal _r1256 = pv_lc; pn_add(_l1256, _r1256); }); PVal _r1255 = pn_str(" "); pn_add(_l1255, _r1255); }); PVal _r1254 = pv_op; pn_add(_l1254, _r1254); }); PVal _r1253 = pn_str(" "); pn_add(_l1253, _r1253); }); PVal _r1252 = pv_rc; pn_add(_l1252, _r1252); }); PVal _r1251 = pn_str(")"); pn_add(_l1251, _r1251); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1257 = pv_k; PVal _r1257 = pn_str("Method"); pn_bool(pn_eq(_l1257, _r1257)); }))) {
    PVal pv_obj = pf_emit_expr(pv_state, pn_get(pv_e, pn_str("obj")));
    PVal pv_name = pn_get(pv_e, pn_str("name"));
    if (pn_truthy(({ PVal _l1258 = pv_name; PVal _r1258 = pn_str("push"); pn_bool(pn_eq(_l1258, _r1258)); }))) {
      pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
      { PVal _rv = ({ PVal _l1259 = ({ PVal _l1260 = ({ PVal _l1261 = ({ PVal _l1262 = pn_str("pano_arr_push(&"); PVal _r1262 = pv_obj; pn_add(_l1262, _r1262); }); PVal _r1261 = pn_str(", "); pn_add(_l1261, _r1261); }); PVal _r1260 = pf_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1260, _r1260); }); PVal _r1259 = pn_str(")"); pn_add(_l1259, _r1259); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l1263 = pv_name; PVal _r1263 = pn_str("pop"); pn_bool(pn_eq(_l1263, _r1263)); }))) {
      pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
      { PVal _rv = ({ PVal _l1264 = ({ PVal _l1265 = pn_str("pano_arr_pop(&"); PVal _r1265 = pv_obj; pn_add(_l1265, _r1265); }); PVal _r1264 = pn_str(")"); pn_add(_l1264, _r1264); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l1266 = pv_name; PVal _r1266 = pn_str("len"); pn_bool(pn_eq(_l1266, _r1266)); }))) {
      if (pn_truthy(({ PVal _l1267 = pf_infer_type(pv_state, pn_get(pv_e, pn_str("obj"))); PVal _r1267 = pn_str("string"); pn_bool(pn_eq(_l1267, _r1267)); }))) {
        pn_set(pv_state, pn_str("need_strlen"), pn_bool(1));
        { PVal _rv = ({ PVal _l1268 = ({ PVal _l1269 = pn_str("((long long)strlen("); PVal _r1269 = pv_obj; pn_add(_l1269, _r1269); }); PVal _r1268 = pn_str("))"); pn_add(_l1268, _r1268); }); return _rv; }
      }
      pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
      { PVal _rv = ({ PVal _l1270 = ({ PVal _l1271 = pn_str("("); PVal _r1271 = pv_obj; pn_add(_l1271, _r1271); }); PVal _r1270 = pn_str(".len)"); pn_add(_l1270, _r1270); }); return _rv; }
    }
  }
  if (pn_truthy(({ PVal _l1272 = pv_k; PVal _r1272 = pn_str("Call"); pn_bool(pn_eq(_l1272, _r1272)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    if (pn_truthy(({ PVal _l1273 = pn_get(pv_callee, pn_str("k")); PVal _r1273 = pn_str("Ident"); pn_bool(pn_eq(_l1273, _r1273)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(({ PVal _l1274 = pv_name; PVal _r1274 = pn_str("print"); pn_bool(pn_eq(_l1274, _r1274)); }))) {
        { PVal _rv = pf_emit_print(pv_state, pn_get(pv_e, pn_str("args"))); return _rv; }
      }
      if (pn_truthy(({ PVal _l1275 = pv_name; PVal _r1275 = pn_str("abs"); pn_bool(pn_eq(_l1275, _r1275)); }))) {
        pn_set(pv_state, pn_str("need_llabs"), pn_bool(1));
        { PVal _rv = ({ PVal _l1276 = ({ PVal _l1277 = pn_str("llabs("); PVal _r1277 = pf_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1277, _r1277); }); PVal _r1276 = pn_str(")"); pn_add(_l1276, _r1276); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1278 = pv_name; PVal _r1278 = pn_str("len"); pn_bool(pn_eq(_l1278, _r1278)); }))) {
        PVal pv_ty = pf_infer_type(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)));
        PVal pv_code = pf_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)));
        if (pn_truthy(({ PVal _l1279 = pv_ty; PVal _r1279 = pn_str("string"); pn_bool(pn_eq(_l1279, _r1279)); }))) {
          pn_set(pv_state, pn_str("need_strlen"), pn_bool(1));
          { PVal _rv = ({ PVal _l1280 = ({ PVal _l1281 = pn_str("((long long)strlen("); PVal _r1281 = pv_code; pn_add(_l1281, _r1281); }); PVal _r1280 = pn_str("))"); pn_add(_l1280, _r1280); }); return _rv; }
        }
        pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
        { PVal _rv = ({ PVal _l1282 = ({ PVal _l1283 = pn_str("("); PVal _r1283 = pv_code; pn_add(_l1283, _r1283); }); PVal _r1282 = pn_str(".len)"); pn_add(_l1282, _r1282); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1284 = pv_name; PVal _r1284 = pn_str("int"); pn_bool(pn_eq(_l1284, _r1284)); }))) {
        { PVal _rv = ({ PVal _l1285 = ({ PVal _l1286 = pn_str("((long long)("); PVal _r1286 = pf_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1286, _r1286); }); PVal _r1285 = pn_str("))"); pn_add(_l1285, _r1285); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l1287 = pv_name; PVal _r1287 = pn_str("float"); pn_bool(pn_eq(_l1287, _r1287)); }))) {
        { PVal _rv = ({ PVal _l1288 = ({ PVal _l1289 = pn_str("((double)("); PVal _r1289 = pf_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL))); pn_add(_l1289, _r1289); }); PVal _r1288 = pn_str("))"); pn_add(_l1288, _r1288); }); return _rv; }
      }
    }
    PVal pv_call_args = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1290 = pv_i; PVal _r1290 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l1290, _r1290) < 0); }))) {
      (void)(pn_list_push(pv_call_args, pf_emit_expr(pv_state, pn_get(pn_get(pv_e, pn_str("args")), pv_i))));
      pv_i = ({ PVal _l1291 = pv_i; PVal _r1291 = pn_int(1LL); pn_add(_l1291, _r1291); });
    }
    { PVal _rv = ({ PVal _l1292 = ({ PVal _l1293 = ({ PVal _l1294 = pf_emit_expr(pv_state, pv_callee); PVal _r1294 = pn_str("("); pn_add(_l1294, _r1294); }); PVal _r1293 = pn_join(pv_call_args, pn_str(", ")); pn_add(_l1293, _r1293); }); PVal _r1292 = pn_str(")"); pn_add(_l1292, _r1292); }); return _rv; }
  }
  { PVal _rv = pn_str("0LL"); return _rv; }
  return pn_null();
}

static PVal pf_emit_stmt(PVal pv_state, PVal pv_s, PVal pv_indent) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l1295 = pv_k; PVal _r1295 = pn_str("Let"); pn_bool(pn_eq(_l1295, _r1295)); }))) {
    PVal pv_ty = pn_get(pv_s, pn_str("ty"));
    if (pn_truthy(({ PVal _o1296 = ({ PVal _l1297 = pv_ty; PVal _r1297 = pn_str(""); pn_bool(pn_eq(_l1297, _r1297)); }); pn_truthy(_o1296) ? _o1296 : (({ PVal _l1298 = pv_ty; PVal _r1298 = pn_str("any"); pn_bool(pn_eq(_l1298, _r1298)); })); }))) {
      pv_ty = pf_infer_type(pv_state, pn_get(pv_s, pn_str("val")));
    }
    pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_s, pn_str("name")), pv_ty);
    { PVal _rv = ({ PVal _l1299 = ({ PVal _l1300 = ({ PVal _l1301 = ({ PVal _l1302 = ({ PVal _l1303 = ({ PVal _l1304 = pv_indent; PVal _r1304 = pf_c_type(pv_ty); pn_add(_l1304, _r1304); }); PVal _r1303 = pn_str(" "); pn_add(_l1303, _r1303); }); PVal _r1302 = pn_get(pv_s, pn_str("name")); pn_add(_l1302, _r1302); }); PVal _r1301 = pn_str(" = "); pn_add(_l1301, _r1301); }); PVal _r1300 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1300, _r1300); }); PVal _r1299 = pn_str(";\n"); pn_add(_l1299, _r1299); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1305 = pv_k; PVal _r1305 = pn_str("Assign"); pn_bool(pn_eq(_l1305, _r1305)); }))) {
    { PVal _rv = ({ PVal _l1306 = ({ PVal _l1307 = ({ PVal _l1308 = ({ PVal _l1309 = ({ PVal _l1310 = ({ PVal _l1311 = pv_indent; PVal _r1311 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("target"))); pn_add(_l1311, _r1311); }); PVal _r1310 = pn_str(" "); pn_add(_l1310, _r1310); }); PVal _r1309 = pn_get(pv_s, pn_str("op")); pn_add(_l1309, _r1309); }); PVal _r1308 = pn_str(" "); pn_add(_l1308, _r1308); }); PVal _r1307 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1307, _r1307); }); PVal _r1306 = pn_str(";\n"); pn_add(_l1306, _r1306); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1312 = pv_k; PVal _r1312 = pn_str("Return"); pn_bool(pn_eq(_l1312, _r1312)); }))) {
    if (pn_truthy(({ PVal _l1313 = pn_get(pv_s, pn_str("val")); PVal _r1313 = pn_null(); pn_bool(pn_eq(_l1313, _r1313)); }))) {
      { PVal _rv = ({ PVal _l1314 = pv_indent; PVal _r1314 = pn_str("return 0;\n"); pn_add(_l1314, _r1314); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l1315 = ({ PVal _l1316 = ({ PVal _l1317 = pv_indent; PVal _r1317 = pn_str("return "); pn_add(_l1317, _r1317); }); PVal _r1316 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1316, _r1316); }); PVal _r1315 = pn_str(";\n"); pn_add(_l1315, _r1315); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1318 = pv_k; PVal _r1318 = pn_str("Break"); pn_bool(pn_eq(_l1318, _r1318)); }))) {
    { PVal _rv = ({ PVal _l1319 = pv_indent; PVal _r1319 = pn_str("break;\n"); pn_add(_l1319, _r1319); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1320 = pv_k; PVal _r1320 = pn_str("Continue"); pn_bool(pn_eq(_l1320, _r1320)); }))) {
    { PVal _rv = ({ PVal _l1321 = pv_indent; PVal _r1321 = pn_str("continue;\n"); pn_add(_l1321, _r1321); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1322 = pv_k; PVal _r1322 = pn_str("Assert"); pn_bool(pn_eq(_l1322, _r1322)); }))) {
    pn_set(pv_state, pn_str("need_puts"), pn_bool(1));
    pn_set(pv_state, pn_str("need_exit"), pn_bool(1));
    { PVal _rv = ({ PVal _l1323 = ({ PVal _l1324 = ({ PVal _l1325 = pv_indent; PVal _r1325 = pn_str("if (!("); pn_add(_l1325, _r1325); }); PVal _r1324 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l1324, _r1324); }); PVal _r1323 = pn_str(")) { puts(\"assertion failed\"); exit(1); }\n"); pn_add(_l1323, _r1323); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1326 = pv_k; PVal _r1326 = pn_str("If"); pn_bool(pn_eq(_l1326, _r1326)); }))) {
    PVal pv_out = ({ PVal _l1327 = ({ PVal _l1328 = ({ PVal _l1329 = pv_indent; PVal _r1329 = pn_str("if ("); pn_add(_l1329, _r1329); }); PVal _r1328 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l1328, _r1328); }); PVal _r1327 = pn_str(") {\n"); pn_add(_l1327, _r1327); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1330 = pv_i; PVal _r1330 = pn_len(pn_get(pv_s, pn_str("then"))); pn_bool(pn_cmp(_l1330, _r1330) < 0); }))) {
      pv_out = ({ PVal _l1331 = pv_out; PVal _r1331 = pf_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("then")), pv_i), ({ PVal _l1332 = pv_indent; PVal _r1332 = pn_str("  "); pn_add(_l1332, _r1332); })); pn_add(_l1331, _r1331); });
      pv_i = ({ PVal _l1333 = pv_i; PVal _r1333 = pn_int(1LL); pn_add(_l1333, _r1333); });
    }
    pv_out = ({ PVal _l1334 = ({ PVal _l1335 = pv_out; PVal _r1335 = pv_indent; pn_add(_l1335, _r1335); }); PVal _r1334 = pn_str("}"); pn_add(_l1334, _r1334); });
    if (pn_truthy(({ PVal _l1336 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r1336 = pn_int(0LL); pn_bool(pn_cmp(_l1336, _r1336) > 0); }))) {
      pv_out = ({ PVal _l1337 = pv_out; PVal _r1337 = pn_str(" else {\n"); pn_add(_l1337, _r1337); });
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l1338 = pv_j; PVal _r1338 = pn_len(pn_get(pv_s, pn_str("else"))); pn_bool(pn_cmp(_l1338, _r1338) < 0); }))) {
        pv_out = ({ PVal _l1339 = pv_out; PVal _r1339 = pf_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("else")), pv_j), ({ PVal _l1340 = pv_indent; PVal _r1340 = pn_str("  "); pn_add(_l1340, _r1340); })); pn_add(_l1339, _r1339); });
        pv_j = ({ PVal _l1341 = pv_j; PVal _r1341 = pn_int(1LL); pn_add(_l1341, _r1341); });
      }
      pv_out = ({ PVal _l1342 = ({ PVal _l1343 = pv_out; PVal _r1343 = pv_indent; pn_add(_l1343, _r1343); }); PVal _r1342 = pn_str("}"); pn_add(_l1342, _r1342); });
    }
    { PVal _rv = ({ PVal _l1344 = pv_out; PVal _r1344 = pn_str("\n"); pn_add(_l1344, _r1344); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1345 = pv_k; PVal _r1345 = pn_str("While"); pn_bool(pn_eq(_l1345, _r1345)); }))) {
    PVal pv_out = ({ PVal _l1346 = ({ PVal _l1347 = ({ PVal _l1348 = pv_indent; PVal _r1348 = pn_str("while ("); pn_add(_l1348, _r1348); }); PVal _r1347 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l1347, _r1347); }); PVal _r1346 = pn_str(") {\n"); pn_add(_l1346, _r1346); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1349 = pv_i; PVal _r1349 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1349, _r1349) < 0); }))) {
      pv_out = ({ PVal _l1350 = pv_out; PVal _r1350 = pf_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l1351 = pv_indent; PVal _r1351 = pn_str("  "); pn_add(_l1351, _r1351); })); pn_add(_l1350, _r1350); });
      pv_i = ({ PVal _l1352 = pv_i; PVal _r1352 = pn_int(1LL); pn_add(_l1352, _r1352); });
    }
    { PVal _rv = ({ PVal _l1353 = ({ PVal _l1354 = pv_out; PVal _r1354 = pv_indent; pn_add(_l1354, _r1354); }); PVal _r1353 = pn_str("}\n"); pn_add(_l1353, _r1353); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1355 = pv_k; PVal _r1355 = pn_str("For"); pn_bool(pn_eq(_l1355, _r1355)); }))) {
    PVal pv_it = pn_get(pv_s, pn_str("iter"));
    if (pn_truthy(({ PVal _a1356 = ({ PVal _a1357 = ({ PVal _l1358 = pn_get(pv_it, pn_str("k")); PVal _r1358 = pn_str("Call"); pn_bool(pn_eq(_l1358, _r1358)); }); pn_truthy(_a1357) ? (({ PVal _l1359 = pn_get(pn_get(pv_it, pn_str("callee")), pn_str("k")); PVal _r1359 = pn_str("Ident"); pn_bool(pn_eq(_l1359, _r1359)); })) : _a1357; }); pn_truthy(_a1356) ? (({ PVal _l1360 = pn_get(pn_get(pv_it, pn_str("callee")), pn_str("name")); PVal _r1360 = pn_str("range"); pn_bool(pn_eq(_l1360, _r1360)); })) : _a1356; }))) {
      PVal pv_start = pn_str("0LL");
      PVal pv_stop = pn_str("0LL");
      if (pn_truthy(({ PVal _l1361 = pn_len(pn_get(pv_it, pn_str("args"))); PVal _r1361 = pn_int(1LL); pn_bool(pn_eq(_l1361, _r1361)); }))) {
        pv_stop = pf_emit_expr(pv_state, pn_get(pn_get(pv_it, pn_str("args")), pn_int(0LL)));
      } else {
        if (pn_truthy(({ PVal _l1362 = pn_len(pn_get(pv_it, pn_str("args"))); PVal _r1362 = pn_int(2LL); pn_bool(pn_cmp(_l1362, _r1362) >= 0); }))) {
          pv_start = pf_emit_expr(pv_state, pn_get(pn_get(pv_it, pn_str("args")), pn_int(0LL)));
          pv_stop = pf_emit_expr(pv_state, pn_get(pn_get(pv_it, pn_str("args")), pn_int(1LL)));
        }
      }
      pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_s, pn_str("var")), pn_str("int"));
      PVal pv_out = ({ PVal _l1363 = ({ PVal _l1364 = ({ PVal _l1365 = ({ PVal _l1366 = ({ PVal _l1367 = ({ PVal _l1368 = ({ PVal _l1369 = ({ PVal _l1370 = ({ PVal _l1371 = ({ PVal _l1372 = ({ PVal _l1373 = pv_indent; PVal _r1373 = pn_str("for (long long "); pn_add(_l1373, _r1373); }); PVal _r1372 = pn_get(pv_s, pn_str("var")); pn_add(_l1372, _r1372); }); PVal _r1371 = pn_str(" = "); pn_add(_l1371, _r1371); }); PVal _r1370 = pv_start; pn_add(_l1370, _r1370); }); PVal _r1369 = pn_str("; "); pn_add(_l1369, _r1369); }); PVal _r1368 = pn_get(pv_s, pn_str("var")); pn_add(_l1368, _r1368); }); PVal _r1367 = pn_str(" < "); pn_add(_l1367, _r1367); }); PVal _r1366 = pv_stop; pn_add(_l1366, _r1366); }); PVal _r1365 = pn_str("; "); pn_add(_l1365, _r1365); }); PVal _r1364 = pn_get(pv_s, pn_str("var")); pn_add(_l1364, _r1364); }); PVal _r1363 = pn_str("++) {\n"); pn_add(_l1363, _r1363); });
      PVal pv_i = pn_int(0LL);
      while (pn_truthy(({ PVal _l1374 = pv_i; PVal _r1374 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1374, _r1374) < 0); }))) {
        pv_out = ({ PVal _l1375 = pv_out; PVal _r1375 = pf_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l1376 = pv_indent; PVal _r1376 = pn_str("  "); pn_add(_l1376, _r1376); })); pn_add(_l1375, _r1375); });
        pv_i = ({ PVal _l1377 = pv_i; PVal _r1377 = pn_int(1LL); pn_add(_l1377, _r1377); });
      }
      { PVal _rv = ({ PVal _l1378 = ({ PVal _l1379 = pv_out; PVal _r1379 = pv_indent; pn_add(_l1379, _r1379); }); PVal _r1378 = pn_str("}\n"); pn_add(_l1378, _r1378); }); return _rv; }
    }
    pn_set(pv_state, pn_str("need_arr"), pn_bool(1));
    pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_s, pn_str("var")), pn_str("int"));
    PVal pv_arr_expr = pf_emit_expr(pv_state, pv_it);
    PVal pv_out = ({ PVal _l1380 = ({ PVal _l1381 = ({ PVal _l1382 = ({ PVal _l1383 = ({ PVal _l1384 = pv_indent; PVal _r1384 = pn_str("{ PanoArr _arr = "); pn_add(_l1384, _r1384); }); PVal _r1383 = pv_arr_expr; pn_add(_l1383, _r1383); }); PVal _r1382 = pn_str("; for (long long _i = 0; _i < _arr.len; _i++) { long long "); pn_add(_l1382, _r1382); }); PVal _r1381 = pn_get(pv_s, pn_str("var")); pn_add(_l1381, _r1381); }); PVal _r1380 = pn_str(" = _arr.data[_i];\n"); pn_add(_l1380, _r1380); });
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l1385 = pv_j; PVal _r1385 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1385, _r1385) < 0); }))) {
      pv_out = ({ PVal _l1386 = pv_out; PVal _r1386 = pf_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_j), ({ PVal _l1387 = pv_indent; PVal _r1387 = pn_str("  "); pn_add(_l1387, _r1387); })); pn_add(_l1386, _r1386); });
      pv_j = ({ PVal _l1388 = pv_j; PVal _r1388 = pn_int(1LL); pn_add(_l1388, _r1388); });
    }
    { PVal _rv = ({ PVal _l1389 = ({ PVal _l1390 = pv_out; PVal _r1390 = pv_indent; pn_add(_l1390, _r1390); }); PVal _r1389 = pn_str("} }\n"); pn_add(_l1389, _r1389); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1391 = pv_k; PVal _r1391 = pn_str("ExprStmt"); pn_bool(pn_eq(_l1391, _r1391)); }))) {
    { PVal _rv = ({ PVal _l1392 = ({ PVal _l1393 = pv_indent; PVal _r1393 = pf_emit_expr(pv_state, pn_get(pv_s, pn_str("expr"))); pn_add(_l1393, _r1393); }); PVal _r1392 = pn_str(";\n"); pn_add(_l1392, _r1392); }); return _rv; }
  }
  { PVal _rv = pn_str(""); return _rv; }
  return pn_null();
}

static PVal pf_emit_c(PVal pv_prog) {
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_fn_rets = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1394 = pv_i; PVal _r1394 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1394, _r1394) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1395 = pn_get(pv_s, pn_str("k")); PVal _r1395 = pn_str("Fn"); pn_bool(pn_eq(_l1395, _r1395)); }))) {
      PVal pv_ret = pn_get(pv_s, pn_str("ret"));
      if (pn_truthy(({ PVal _o1396 = ({ PVal _l1397 = pv_ret; PVal _r1397 = pn_str("any"); pn_bool(pn_eq(_l1397, _r1397)); }); pn_truthy(_o1396) ? _o1396 : (({ PVal _l1398 = pv_ret; PVal _r1398 = pn_str("null"); pn_bool(pn_eq(_l1398, _r1398)); })); }))) {
        pv_ret = pn_str("int");
      }
      pn_set(pv_fn_rets, pn_get(pv_s, pn_str("name")), pv_ret);
    }
    pv_i = ({ PVal _l1399 = pv_i; PVal _r1399 = pn_int(1LL); pn_add(_l1399, _r1399); });
  }
  PVal pv_state = ({ PVal _d1400 = pn_dict_new(); pn_dict_set(_d1400, pn_str("vars"), pn_dict_new()); pn_dict_set(_d1400, pn_str("fn_rets"), pv_fn_rets); pn_dict_set(_d1400, pn_str("need_puts"), pn_bool(0)); pn_dict_set(_d1400, pn_str("need_printf"), pn_bool(0)); pn_dict_set(_d1400, pn_str("need_llabs"), pn_bool(0)); pn_dict_set(_d1400, pn_str("need_strlen"), pn_bool(0)); pn_dict_set(_d1400, pn_str("need_strcmp"), pn_bool(0)); pn_dict_set(_d1400, pn_str("need_strcat"), pn_bool(0)); pn_dict_set(_d1400, pn_str("need_arr"), pn_bool(0)); pn_dict_set(_d1400, pn_str("need_exit"), pn_bool(0)); _d1400; });
  PVal pv_body = pn_str("");
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1401 = pv_i; PVal _r1401 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1401, _r1401) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1402 = pn_get(pv_s, pn_str("k")); PVal _r1402 = pn_str("Fn"); pn_bool(pn_eq(_l1402, _r1402)); }))) {
      pn_set(pv_state, pn_str("vars"), pn_dict_new());
      PVal pv_params = pn_list_new();
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l1403 = pv_j; PVal _r1403 = pn_len(pn_get(pv_s, pn_str("params"))); pn_bool(pn_cmp(_l1403, _r1403) < 0); }))) {
        PVal pv_prm = pn_get(pn_get(pv_s, pn_str("params")), pv_j);
        pn_set(pn_get(pv_state, pn_str("vars")), pn_get(pv_prm, pn_str("name")), pn_get(pv_prm, pn_str("ty")));
        (void)(pn_list_push(pv_params, ({ PVal _l1404 = ({ PVal _l1405 = pf_c_type(pn_get(pv_prm, pn_str("ty"))); PVal _r1405 = pn_str(" "); pn_add(_l1405, _r1405); }); PVal _r1404 = pn_get(pv_prm, pn_str("name")); pn_add(_l1404, _r1404); })));
        pv_j = ({ PVal _l1406 = pv_j; PVal _r1406 = pn_int(1LL); pn_add(_l1406, _r1406); });
      }
      PVal pv_ret = pn_get(pv_s, pn_str("ret"));
      if (pn_truthy(({ PVal _o1407 = ({ PVal _l1408 = pv_ret; PVal _r1408 = pn_str("any"); pn_bool(pn_eq(_l1408, _r1408)); }); pn_truthy(_o1407) ? _o1407 : (({ PVal _l1409 = pv_ret; PVal _r1409 = pn_str("null"); pn_bool(pn_eq(_l1409, _r1409)); })); }))) {
        pv_ret = pn_str("int");
      }
      pv_body = ({ PVal _l1410 = ({ PVal _l1411 = ({ PVal _l1412 = ({ PVal _l1413 = ({ PVal _l1414 = ({ PVal _l1415 = pv_body; PVal _r1415 = pf_c_type(pv_ret); pn_add(_l1415, _r1415); }); PVal _r1414 = pn_str(" "); pn_add(_l1414, _r1414); }); PVal _r1413 = pn_get(pv_s, pn_str("name")); pn_add(_l1413, _r1413); }); PVal _r1412 = pn_str("("); pn_add(_l1412, _r1412); }); PVal _r1411 = pn_join(pv_params, pn_str(", ")); pn_add(_l1411, _r1411); }); PVal _r1410 = pn_str(") {\n"); pn_add(_l1410, _r1410); });
      PVal pv_b = pn_int(0LL);
      while (pn_truthy(({ PVal _l1416 = pv_b; PVal _r1416 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l1416, _r1416) < 0); }))) {
        pv_body = ({ PVal _l1417 = pv_body; PVal _r1417 = pf_emit_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_b), pn_str("  ")); pn_add(_l1417, _r1417); });
        pv_b = ({ PVal _l1418 = pv_b; PVal _r1418 = pn_int(1LL); pn_add(_l1418, _r1418); });
      }
      pv_body = ({ PVal _l1419 = pv_body; PVal _r1419 = pn_str("}\n\n"); pn_add(_l1419, _r1419); });
    }
    pv_i = ({ PVal _l1420 = pv_i; PVal _r1420 = pn_int(1LL); pn_add(_l1420, _r1420); });
  }
  pn_set(pv_state, pn_str("vars"), pn_dict_new());
  pv_body = ({ PVal _l1421 = pv_body; PVal _r1421 = pn_str("int main(void) {\n"); pn_add(_l1421, _r1421); });
  PVal pv_m = pn_int(0LL);
  while (pn_truthy(({ PVal _l1422 = pv_m; PVal _r1422 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1422, _r1422) < 0); }))) {
    PVal pv_sm = pn_get(pv_stmts, pv_m);
    if (pn_truthy(({ PVal _a1423 = ({ PVal _a1424 = ({ PVal _l1425 = pn_get(pv_sm, pn_str("k")); PVal _r1425 = pn_str("Fn"); pn_bool(!pn_eq(_l1425, _r1425)); }); pn_truthy(_a1424) ? (({ PVal _l1426 = pn_get(pv_sm, pn_str("k")); PVal _r1426 = pn_str("Struct"); pn_bool(!pn_eq(_l1426, _r1426)); })) : _a1424; }); pn_truthy(_a1423) ? (({ PVal _l1427 = pn_get(pv_sm, pn_str("k")); PVal _r1427 = pn_str("Import"); pn_bool(!pn_eq(_l1427, _r1427)); })) : _a1423; }))) {
      pv_body = ({ PVal _l1428 = pv_body; PVal _r1428 = pf_emit_stmt(pv_state, pv_sm, pn_str("  ")); pn_add(_l1428, _r1428); });
    }
    pv_m = ({ PVal _l1429 = pv_m; PVal _r1429 = pn_int(1LL); pn_add(_l1429, _r1429); });
  }
  pv_body = ({ PVal _l1430 = pv_body; PVal _r1430 = pn_str("  return 0;\n}\n"); pn_add(_l1430, _r1430); });
  PVal pv_head = pn_str("");
  if (pn_truthy(pn_get(pv_state, pn_str("need_puts")))) {
    pv_head = ({ PVal _l1431 = pv_head; PVal _r1431 = pn_str("extern int puts(const char*);\n"); pn_add(_l1431, _r1431); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_printf")))) {
    pv_head = ({ PVal _l1432 = pv_head; PVal _r1432 = pn_str("extern int printf(const char*, ...);\n"); pn_add(_l1432, _r1432); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_llabs")))) {
    pv_head = ({ PVal _l1433 = pv_head; PVal _r1433 = pn_str("extern long long llabs(long long);\n"); pn_add(_l1433, _r1433); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_exit")))) {
    pv_head = ({ PVal _l1434 = pv_head; PVal _r1434 = pn_str("extern void exit(int);\n"); pn_add(_l1434, _r1434); });
  }
  if (pn_truthy(({ PVal _o1435 = pn_get(pv_state, pn_str("need_strlen")); pn_truthy(_o1435) ? _o1435 : (pn_get(pv_state, pn_str("need_strcat"))); }))) {
    pv_head = ({ PVal _l1436 = pv_head; PVal _r1436 = pn_str("extern unsigned long strlen(const char*);\n"); pn_add(_l1436, _r1436); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_strcmp")))) {
    pv_head = ({ PVal _l1437 = pv_head; PVal _r1437 = pn_str("extern int strcmp(const char*, const char*);\n"); pn_add(_l1437, _r1437); });
  }
  if (pn_truthy(({ PVal _o1438 = pn_get(pv_state, pn_str("need_strcat")); pn_truthy(_o1438) ? _o1438 : (pn_get(pv_state, pn_str("need_arr"))); }))) {
    pv_head = ({ PVal _l1439 = pv_head; PVal _r1439 = pn_str("extern void* malloc(unsigned long);\n"); pn_add(_l1439, _r1439); });
    pv_head = ({ PVal _l1440 = pv_head; PVal _r1440 = pn_str("extern void* memcpy(void*, const void*, unsigned long);\n"); pn_add(_l1440, _r1440); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_arr")))) {
    pv_head = ({ PVal _l1441 = pv_head; PVal _r1441 = pn_str("extern void* realloc(void*, unsigned long);\n"); pn_add(_l1441, _r1441); });
    pv_head = ({ PVal _l1442 = pv_head; PVal _r1442 = pn_str("typedef struct { long long *data; long long len; long long cap; } PanoArr;\n"); pn_add(_l1442, _r1442); });
    pv_head = ({ PVal _l1443 = pv_head; PVal _r1443 = pn_str("static PanoArr pano_arr_new(long long cap) { PanoArr a; a.len = 0; a.cap = cap > 0 ? cap : 8; a.data = (long long*)malloc((unsigned long)a.cap * 8UL); return a; }\n"); pn_add(_l1443, _r1443); });
    pv_head = ({ PVal _l1444 = pv_head; PVal _r1444 = pn_str("static PanoArr pano_arr_of(long long n, long long *vals) { PanoArr a = pano_arr_new(n); a.len = n; memcpy(a.data, vals, (unsigned long)n * 8UL); return a; }\n"); pn_add(_l1444, _r1444); });
    pv_head = ({ PVal _l1445 = pv_head; PVal _r1445 = pn_str("static void pano_arr_push(PanoArr *a, long long v) { if (a->len >= a->cap) { a->cap *= 2; a->data = (long long*)realloc(a->data, (unsigned long)a->cap * 8UL); } a->data[a->len++] = v; }\n"); pn_add(_l1445, _r1445); });
    pv_head = ({ PVal _l1446 = pv_head; PVal _r1446 = pn_str("static long long pano_arr_pop(PanoArr *a) { return a->len > 0 ? a->data[--a->len] : 0; }\n"); pn_add(_l1446, _r1446); });
  }
  if (pn_truthy(pn_get(pv_state, pn_str("need_strcat")))) {
    pv_head = ({ PVal _l1447 = pv_head; PVal _r1447 = pn_str("static const char* pano_str_cat(const char* a, const char* b) { unsigned long la = strlen(a), lb = strlen(b); char* out = (char*)malloc(la + lb + 1); memcpy(out, a, la); memcpy(out + la, b, lb + 1); return out; }\n"); pn_add(_l1447, _r1447); });
  }
  if (pn_truthy(({ PVal _l1448 = pn_len(pv_head); PVal _r1448 = pn_int(0LL); pn_bool(pn_cmp(_l1448, _r1448) > 0); }))) {
    pv_head = ({ PVal _l1449 = pv_head; PVal _r1449 = pn_str("\n"); pn_add(_l1449, _r1449); });
  }
  { PVal _rv = ({ PVal _l1450 = pv_head; PVal _r1450 = pv_body; pn_add(_l1450, _r1450); }); return _rv; }
  return pn_null();
}

static PVal pf_runtime_c_header(void) {
  PVal pv_s = pn_str("");
  pv_s = ({ PVal _l1451 = pv_s; PVal _r1451 = pn_str("#define _POSIX_C_SOURCE 200809L\n"); pn_add(_l1451, _r1451); });
  pv_s = ({ PVal _l1452 = pv_s; PVal _r1452 = pn_str("#include <stdio.h>\n"); pn_add(_l1452, _r1452); });
  pv_s = ({ PVal _l1453 = pv_s; PVal _r1453 = pn_str("#include <stdlib.h>\n"); pn_add(_l1453, _r1453); });
  pv_s = ({ PVal _l1454 = pv_s; PVal _r1454 = pn_str("#include <stdint.h>\n"); pn_add(_l1454, _r1454); });
  pv_s = ({ PVal _l1455 = pv_s; PVal _r1455 = pn_str("#include <string.h>\n"); pn_add(_l1455, _r1455); });
  pv_s = ({ PVal _l1456 = pv_s; PVal _r1456 = pn_str("#include <ctype.h>\n"); pn_add(_l1456, _r1456); });
  pv_s = ({ PVal _l1457 = pv_s; PVal _r1457 = pn_str("#include <math.h>\n"); pn_add(_l1457, _r1457); });
  pv_s = ({ PVal _l1458 = pv_s; PVal _r1458 = pn_str("#include <time.h>\n"); pn_add(_l1458, _r1458); });
  pv_s = ({ PVal _l1459 = pv_s; PVal _r1459 = pn_str("#include <errno.h>\n"); pn_add(_l1459, _r1459); });
  pv_s = ({ PVal _l1460 = pv_s; PVal _r1460 = pn_str("#include <setjmp.h>\n"); pn_add(_l1460, _r1460); });
  pv_s = ({ PVal _l1461 = pv_s; PVal _r1461 = pn_str("#include <dirent.h>\n"); pn_add(_l1461, _r1461); });
  pv_s = ({ PVal _l1462 = pv_s; PVal _r1462 = pn_str("#include <sys/stat.h>\n\n"); pn_add(_l1462, _r1462); });
  pv_s = ({ PVal _l1463 = pv_s; PVal _r1463 = pn_str("static int pn_argc = 0;\nstatic char **pn_argv = NULL;\n\n"); pn_add(_l1463, _r1463); });
  pv_s = ({ PVal _l1464 = pv_s; PVal _r1464 = pn_str("typedef enum { PN_NULL=0, PN_BOOL, PN_INT, PN_FLOAT, PN_STR, PN_LIST, PN_DICT } PTag;\n"); pn_add(_l1464, _r1464); });
  pv_s = ({ PVal _l1465 = pv_s; PVal _r1465 = pn_str("typedef struct PVal PVal;\n"); pn_add(_l1465, _r1465); });
  pv_s = ({ PVal _l1466 = pv_s; PVal _r1466 = pn_str("typedef struct PStr { char *data; size_t len; } PStr;\n"); pn_add(_l1466, _r1466); });
  pv_s = ({ PVal _l1467 = pv_s; PVal _r1467 = pn_str("typedef struct PList { PVal *items; int64_t len; int64_t cap; } PList;\n"); pn_add(_l1467, _r1467); });
  pv_s = ({ PVal _l1468 = pv_s; PVal _r1468 = pn_str("typedef struct PEntry { PVal *key; PVal *val; } PEntry;\n"); pn_add(_l1468, _r1468); });
  pv_s = ({ PVal _l1469 = pv_s; PVal _r1469 = pn_str("typedef struct PDict { PVal *keys; PVal *vals; int64_t len; int64_t cap; } PDict;\n"); pn_add(_l1469, _r1469); });
  pv_s = ({ PVal _l1470 = pv_s; PVal _r1470 = pn_str("struct PVal { PTag tag; union { int64_t i; double f; PStr *s; PList *l; PDict *d; } u; };\n\n"); pn_add(_l1470, _r1470); });
  pv_s = ({ PVal _l1471 = pv_s; PVal _r1471 = pn_str("static jmp_buf *pn_try_stack[128];\n"); pn_add(_l1471, _r1471); });
  pv_s = ({ PVal _l1472 = pv_s; PVal _r1472 = pn_str("static int pn_try_top = 0;\n"); pn_add(_l1472, _r1472); });
  pv_s = ({ PVal _l1473 = pv_s; PVal _r1473 = pn_str("static PVal pn_thrown_val;\n"); pn_add(_l1473, _r1473); });
  pv_s = ({ PVal _l1474 = pv_s; PVal _r1474 = pn_str("static const char *pn_thrown_msg = NULL;\n"); pn_add(_l1474, _r1474); });
  pv_s = ({ PVal _l1475 = pv_s; PVal _r1475 = pn_str("static void pn_throw_val(PVal v) {\n"); pn_add(_l1475, _r1475); });
  pv_s = ({ PVal _l1476 = pv_s; PVal _r1476 = pn_str("  pn_thrown_val = v; pn_thrown_msg = NULL;\n"); pn_add(_l1476, _r1476); });
  pv_s = ({ PVal _l1477 = pv_s; PVal _r1477 = pn_str("  if (pn_try_top > 0) longjmp(*pn_try_stack[--pn_try_top], 1);\n"); pn_add(_l1477, _r1477); });
  pv_s = ({ PVal _l1478 = pv_s; PVal _r1478 = pn_str("  fprintf(stderr, \"uncaught error\\n\"); exit(1);\n"); pn_add(_l1478, _r1478); });
  pv_s = ({ PVal _l1479 = pv_s; PVal _r1479 = pn_str("}\n"); pn_add(_l1479, _r1479); });
  pv_s = ({ PVal _l1480 = pv_s; PVal _r1480 = pn_str("static void pn_die(const char *msg) {\n"); pn_add(_l1480, _r1480); });
  pv_s = ({ PVal _l1481 = pv_s; PVal _r1481 = pn_str("  if (pn_try_top > 0) { pn_thrown_msg = msg; longjmp(*pn_try_stack[--pn_try_top], 1); }\n"); pn_add(_l1481, _r1481); });
  pv_s = ({ PVal _l1482 = pv_s; PVal _r1482 = pn_str("  fprintf(stderr, \"runtime error: %s\\n\", msg); exit(1);\n"); pn_add(_l1482, _r1482); });
  pv_s = ({ PVal _l1483 = pv_s; PVal _r1483 = pn_str("}\n"); pn_add(_l1483, _r1483); });
  pv_s = ({ PVal _l1484 = pv_s; PVal _r1484 = pn_str("static PVal pn_null(void) { PVal v; v.tag = PN_NULL; v.u.i = 0; return v; }\n"); pn_add(_l1484, _r1484); });
  pv_s = ({ PVal _l1485 = pv_s; PVal _r1485 = pn_str("static PVal pn_bool(int b) { PVal v; v.tag = PN_BOOL; v.u.i = b ? 1 : 0; return v; }\n"); pn_add(_l1485, _r1485); });
  pv_s = ({ PVal _l1486 = pv_s; PVal _r1486 = pn_str("static PVal pn_int(int64_t i) { PVal v; v.tag = PN_INT; v.u.i = i; return v; }\n"); pn_add(_l1486, _r1486); });
  pv_s = ({ PVal _l1487 = pv_s; PVal _r1487 = pn_str("static PVal pn_float(double f) { PVal v; v.tag = PN_FLOAT; v.u.f = f; return v; }\n"); pn_add(_l1487, _r1487); });
  pv_s = ({ PVal _l1488 = pv_s; PVal _r1488 = pn_str("static PVal pn_str_n(const char *data, size_t len) {\n"); pn_add(_l1488, _r1488); });
  pv_s = ({ PVal _l1489 = pv_s; PVal _r1489 = pn_str("  PStr *ps = (PStr*)malloc(sizeof(PStr));\n"); pn_add(_l1489, _r1489); });
  pv_s = ({ PVal _l1490 = pv_s; PVal _r1490 = pn_str("  ps->data = (char*)malloc(len + 1);\n"); pn_add(_l1490, _r1490); });
  pv_s = ({ PVal _l1491 = pv_s; PVal _r1491 = pn_str("  if (len > 0) memcpy(ps->data, data, len);\n"); pn_add(_l1491, _r1491); });
  pv_s = ({ PVal _l1492 = pv_s; PVal _r1492 = pn_str("  ps->data[len] = '\\0'; ps->len = len;\n"); pn_add(_l1492, _r1492); });
  pv_s = ({ PVal _l1493 = pv_s; PVal _r1493 = pn_str("  PVal v; v.tag = PN_STR; v.u.s = ps; return v;\n"); pn_add(_l1493, _r1493); });
  pv_s = ({ PVal _l1494 = pv_s; PVal _r1494 = pn_str("}\n"); pn_add(_l1494, _r1494); });
  pv_s = ({ PVal _l1495 = pv_s; PVal _r1495 = pn_str("static PVal pn_str(const char *c) { return pn_str_n(c ? c : \"\", c ? strlen(c) : 0); }\n"); pn_add(_l1495, _r1495); });
  pv_s = ({ PVal _l1496 = pv_s; PVal _r1496 = pn_str("static PVal pn_list_new(void) {\n"); pn_add(_l1496, _r1496); });
  pv_s = ({ PVal _l1497 = pv_s; PVal _r1497 = pn_str("  PList *pl = (PList*)malloc(sizeof(PList));\n"); pn_add(_l1497, _r1497); });
  pv_s = ({ PVal _l1498 = pv_s; PVal _r1498 = pn_str("  pl->len = 0; pl->cap = 8; pl->items = (PVal*)malloc(sizeof(PVal) * 8);\n"); pn_add(_l1498, _r1498); });
  pv_s = ({ PVal _l1499 = pv_s; PVal _r1499 = pn_str("  PVal v; v.tag = PN_LIST; v.u.l = pl; return v;\n"); pn_add(_l1499, _r1499); });
  pv_s = ({ PVal _l1500 = pv_s; PVal _r1500 = pn_str("}\n"); pn_add(_l1500, _r1500); });
  pv_s = ({ PVal _l1501 = pv_s; PVal _r1501 = pn_str("static PVal pn_list_push(PVal lv, PVal item) {\n"); pn_add(_l1501, _r1501); });
  pv_s = ({ PVal _l1502 = pv_s; PVal _r1502 = pn_str("  if (lv.tag != PN_LIST) pn_die(\"push expects array\");\n"); pn_add(_l1502, _r1502); });
  pv_s = ({ PVal _l1503 = pv_s; PVal _r1503 = pn_str("  PList *pl = lv.u.l;\n"); pn_add(_l1503, _r1503); });
  pv_s = ({ PVal _l1504 = pv_s; PVal _r1504 = pn_str("  if (pl->len >= pl->cap) { pl->cap *= 2; pl->items = (PVal*)realloc(pl->items, sizeof(PVal) * (size_t)pl->cap); }\n"); pn_add(_l1504, _r1504); });
  pv_s = ({ PVal _l1505 = pv_s; PVal _r1505 = pn_str("  pl->items[pl->len++] = item; return pn_null();\n"); pn_add(_l1505, _r1505); });
  pv_s = ({ PVal _l1506 = pv_s; PVal _r1506 = pn_str("}\n"); pn_add(_l1506, _r1506); });
  pv_s = ({ PVal _l1507 = pv_s; PVal _r1507 = pn_str("static PVal pn_list_pop(PVal lv) {\n"); pn_add(_l1507, _r1507); });
  pv_s = ({ PVal _l1508 = pv_s; PVal _r1508 = pn_str("  if (lv.tag != PN_LIST) pn_die(\"pop expects array\");\n"); pn_add(_l1508, _r1508); });
  pv_s = ({ PVal _l1509 = pv_s; PVal _r1509 = pn_str("  PList *pl = lv.u.l; if (pl->len <= 0) pn_die(\"pop from empty array\");\n"); pn_add(_l1509, _r1509); });
  pv_s = ({ PVal _l1510 = pv_s; PVal _r1510 = pn_str("  return pl->items[--pl->len];\n"); pn_add(_l1510, _r1510); });
  pv_s = ({ PVal _l1511 = pv_s; PVal _r1511 = pn_str("}\n"); pn_add(_l1511, _r1511); });
  pv_s = ({ PVal _l1512 = pv_s; PVal _r1512 = pn_str("static PVal pn_dict_new(void) {\n"); pn_add(_l1512, _r1512); });
  pv_s = ({ PVal _l1513 = pv_s; PVal _r1513 = pn_str("  PDict *pd = (PDict*)malloc(sizeof(PDict));\n"); pn_add(_l1513, _r1513); });
  pv_s = ({ PVal _l1514 = pv_s; PVal _r1514 = pn_str("  pd->len = 0; pd->cap = 8;\n"); pn_add(_l1514, _r1514); });
  pv_s = ({ PVal _l1515 = pv_s; PVal _r1515 = pn_str("  pd->keys = (PVal*)malloc(sizeof(PVal) * 8);\n"); pn_add(_l1515, _r1515); });
  pv_s = ({ PVal _l1516 = pv_s; PVal _r1516 = pn_str("  pd->vals = (PVal*)malloc(sizeof(PVal) * 8);\n"); pn_add(_l1516, _r1516); });
  pv_s = ({ PVal _l1517 = pv_s; PVal _r1517 = pn_str("  PVal v; v.tag = PN_DICT; v.u.d = pd; return v;\n"); pn_add(_l1517, _r1517); });
  pv_s = ({ PVal _l1518 = pv_s; PVal _r1518 = pn_str("}\n"); pn_add(_l1518, _r1518); });
  pv_s = ({ PVal _l1519 = pv_s; PVal _r1519 = pn_str("static int pn_truthy(PVal v) {\n"); pn_add(_l1519, _r1519); });
  pv_s = ({ PVal _l1520 = pv_s; PVal _r1520 = pn_str("  switch (v.tag) {\n"); pn_add(_l1520, _r1520); });
  pv_s = ({ PVal _l1521 = pv_s; PVal _r1521 = pn_str("    case PN_NULL: return 0;\n"); pn_add(_l1521, _r1521); });
  pv_s = ({ PVal _l1522 = pv_s; PVal _r1522 = pn_str("    case PN_BOOL: case PN_INT: return v.u.i != 0;\n"); pn_add(_l1522, _r1522); });
  pv_s = ({ PVal _l1523 = pv_s; PVal _r1523 = pn_str("    case PN_FLOAT: return v.u.f != 0.0;\n"); pn_add(_l1523, _r1523); });
  pv_s = ({ PVal _l1524 = pv_s; PVal _r1524 = pn_str("    case PN_STR: return v.u.s->len != 0;\n"); pn_add(_l1524, _r1524); });
  pv_s = ({ PVal _l1525 = pv_s; PVal _r1525 = pn_str("    case PN_LIST: return v.u.l->len != 0;\n"); pn_add(_l1525, _r1525); });
  pv_s = ({ PVal _l1526 = pv_s; PVal _r1526 = pn_str("    case PN_DICT: return 1;\n"); pn_add(_l1526, _r1526); });
  pv_s = ({ PVal _l1527 = pv_s; PVal _r1527 = pn_str("  } return 0;\n"); pn_add(_l1527, _r1527); });
  pv_s = ({ PVal _l1528 = pv_s; PVal _r1528 = pn_str("}\n"); pn_add(_l1528, _r1528); });
  pv_s = ({ PVal _l1529 = pv_s; PVal _r1529 = pn_str("static int pn_eq(PVal a, PVal b) {\n"); pn_add(_l1529, _r1529); });
  pv_s = ({ PVal _l1530 = pv_s; PVal _r1530 = pn_str("  if (a.tag == PN_NULL && b.tag == PN_NULL) return 1;\n"); pn_add(_l1530, _r1530); });
  pv_s = ({ PVal _l1531 = pv_s; PVal _r1531 = pn_str("  if (a.tag == PN_BOOL && b.tag == PN_BOOL) return a.u.i == b.u.i;\n"); pn_add(_l1531, _r1531); });
  pv_s = ({ PVal _l1532 = pv_s; PVal _r1532 = pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) return a.u.i == b.u.i;\n"); pn_add(_l1532, _r1532); });
  pv_s = ({ PVal _l1533 = pv_s; PVal _r1533 = pn_str("  if (a.tag == PN_FLOAT && b.tag == PN_FLOAT) return a.u.f == b.u.f;\n"); pn_add(_l1533, _r1533); });
  pv_s = ({ PVal _l1534 = pv_s; PVal _r1534 = pn_str("  if (a.tag == PN_INT && b.tag == PN_FLOAT) return (double)a.u.i == b.u.f;\n"); pn_add(_l1534, _r1534); });
  pv_s = ({ PVal _l1535 = pv_s; PVal _r1535 = pn_str("  if (a.tag == PN_FLOAT && b.tag == PN_INT) return a.u.f == (double)b.u.i;\n"); pn_add(_l1535, _r1535); });
  pv_s = ({ PVal _l1536 = pv_s; PVal _r1536 = pn_str("  if (a.tag == PN_STR && b.tag == PN_STR) return a.u.s->len == b.u.s->len && (a.u.s->len == 0 || memcmp(a.u.s->data, b.u.s->data, a.u.s->len) == 0);\n"); pn_add(_l1536, _r1536); });
  pv_s = ({ PVal _l1537 = pv_s; PVal _r1537 = pn_str("  if (a.tag == PN_LIST && b.tag == PN_LIST) {\n"); pn_add(_l1537, _r1537); });
  pv_s = ({ PVal _l1538 = pv_s; PVal _r1538 = pn_str("    if (a.u.l->len != b.u.l->len) return 0;\n"); pn_add(_l1538, _r1538); });
  pv_s = ({ PVal _l1539 = pv_s; PVal _r1539 = pn_str("    for (int64_t i = 0; i < a.u.l->len; i++) if (!pn_eq(a.u.l->items[i], b.u.l->items[i])) return 0;\n"); pn_add(_l1539, _r1539); });
  pv_s = ({ PVal _l1540 = pv_s; PVal _r1540 = pn_str("    return 1;\n"); pn_add(_l1540, _r1540); });
  pv_s = ({ PVal _l1541 = pv_s; PVal _r1541 = pn_str("  }\n"); pn_add(_l1541, _r1541); });
  pv_s = ({ PVal _l1542 = pv_s; PVal _r1542 = pn_str("  if (a.tag == PN_DICT && b.tag == PN_DICT) {\n"); pn_add(_l1542, _r1542); });
  pv_s = ({ PVal _l1543 = pv_s; PVal _r1543 = pn_str("    if (a.u.d->len != b.u.d->len) return 0;\n"); pn_add(_l1543, _r1543); });
  pv_s = ({ PVal _l1544 = pv_s; PVal _r1544 = pn_str("    for (int64_t i = 0; i < a.u.d->len; i++) {\n"); pn_add(_l1544, _r1544); });
  pv_s = ({ PVal _l1545 = pv_s; PVal _r1545 = pn_str("      int found = 0;\n"); pn_add(_l1545, _r1545); });
  pv_s = ({ PVal _l1546 = pv_s; PVal _r1546 = pn_str("      for (int64_t j = 0; j < b.u.d->len; j++) if (pn_eq(a.u.d->keys[i], b.u.d->keys[j])) { if (!pn_eq(a.u.d->vals[i], b.u.d->vals[j])) return 0; found = 1; break; }\n"); pn_add(_l1546, _r1546); });
  pv_s = ({ PVal _l1547 = pv_s; PVal _r1547 = pn_str("      if (!found) return 0;\n"); pn_add(_l1547, _r1547); });
  pv_s = ({ PVal _l1548 = pv_s; PVal _r1548 = pn_str("    } return 1;\n"); pn_add(_l1548, _r1548); });
  pv_s = ({ PVal _l1549 = pv_s; PVal _r1549 = pn_str("  }\n"); pn_add(_l1549, _r1549); });
  pv_s = ({ PVal _l1550 = pv_s; PVal _r1550 = pn_str("  return 0;\n"); pn_add(_l1550, _r1550); });
  pv_s = ({ PVal _l1551 = pv_s; PVal _r1551 = pn_str("}\n"); pn_add(_l1551, _r1551); });
  pv_s = ({ PVal _l1552 = pv_s; PVal _r1552 = pn_str("static PVal pn_dict_set(PVal dv, PVal k, PVal v) {\n"); pn_add(_l1552, _r1552); });
  pv_s = ({ PVal _l1553 = pv_s; PVal _r1553 = pn_str("  if (dv.tag != PN_DICT) pn_die(\"dict set expects dict\");\n"); pn_add(_l1553, _r1553); });
  pv_s = ({ PVal _l1554 = pv_s; PVal _r1554 = pn_str("  PDict *pd = dv.u.d;\n"); pn_add(_l1554, _r1554); });
  pv_s = ({ PVal _l1555 = pv_s; PVal _r1555 = pn_str("  for (int64_t i = 0; i < pd->len; i++) if (pn_eq(pd->keys[i], k)) { pd->vals[i] = v; return v; }\n"); pn_add(_l1555, _r1555); });
  pv_s = ({ PVal _l1556 = pv_s; PVal _r1556 = pn_str("  if (pd->len >= pd->cap) { pd->cap *= 2; pd->keys = (PVal*)realloc(pd->keys, sizeof(PVal) * (size_t)pd->cap); pd->vals = (PVal*)realloc(pd->vals, sizeof(PVal) * (size_t)pd->cap); }\n"); pn_add(_l1556, _r1556); });
  pv_s = ({ PVal _l1557 = pv_s; PVal _r1557 = pn_str("  pd->keys[pd->len] = k; pd->vals[pd->len] = v; pd->len++; return v;\n"); pn_add(_l1557, _r1557); });
  pv_s = ({ PVal _l1558 = pv_s; PVal _r1558 = pn_str("}\n"); pn_add(_l1558, _r1558); });
  pv_s = ({ PVal _l1559 = pv_s; PVal _r1559 = pn_str("static PVal pn_dict_get(PVal dv, PVal k) {\n"); pn_add(_l1559, _r1559); });
  pv_s = ({ PVal _l1560 = pv_s; PVal _r1560 = pn_str("  if (dv.tag != PN_DICT) pn_die(\"dict get expects dict\");\n"); pn_add(_l1560, _r1560); });
  pv_s = ({ PVal _l1561 = pv_s; PVal _r1561 = pn_str("  PDict *pd = dv.u.d;\n"); pn_add(_l1561, _r1561); });
  pv_s = ({ PVal _l1562 = pv_s; PVal _r1562 = pn_str("  for (int64_t i = 0; i < pd->len; i++) if (pn_eq(pd->keys[i], k)) return pd->vals[i];\n"); pn_add(_l1562, _r1562); });
  pv_s = ({ PVal _l1563 = pv_s; PVal _r1563 = pn_str("  return pn_null();\n"); pn_add(_l1563, _r1563); });
  pv_s = ({ PVal _l1564 = pv_s; PVal _r1564 = pn_str("}\n"); pn_add(_l1564, _r1564); });
  pv_s = ({ PVal _l1565 = pv_s; PVal _r1565 = pn_str("static PVal pn_dict_has(PVal dv, PVal k) {\n"); pn_add(_l1565, _r1565); });
  pv_s = ({ PVal _l1566 = pv_s; PVal _r1566 = pn_str("  if (dv.tag != PN_DICT) return pn_bool(0);\n"); pn_add(_l1566, _r1566); });
  pv_s = ({ PVal _l1567 = pv_s; PVal _r1567 = pn_str("  PDict *pd = dv.u.d;\n"); pn_add(_l1567, _r1567); });
  pv_s = ({ PVal _l1568 = pv_s; PVal _r1568 = pn_str("  for (int64_t i = 0; i < pd->len; i++) if (pn_eq(pd->keys[i], k)) return pn_bool(1);\n"); pn_add(_l1568, _r1568); });
  pv_s = ({ PVal _l1569 = pv_s; PVal _r1569 = pn_str("  return pn_bool(0);\n"); pn_add(_l1569, _r1569); });
  pv_s = ({ PVal _l1570 = pv_s; PVal _r1570 = pn_str("}\n"); pn_add(_l1570, _r1570); });
  pv_s = ({ PVal _l1571 = pv_s; PVal _r1571 = pn_str("typedef struct PBuf { char *data; size_t len; size_t cap; } PBuf;\n"); pn_add(_l1571, _r1571); });
  pv_s = ({ PVal _l1572 = pv_s; PVal _r1572 = pn_str("static void pb_add(PBuf *b, const char *s, size_t n) {\n"); pn_add(_l1572, _r1572); });
  pv_s = ({ PVal _l1573 = pv_s; PVal _r1573 = pn_str("  if (b->len + n + 1 > b->cap) { size_t nc = b->cap ? b->cap * 2 : 64; while (nc < b->len + n + 1) nc *= 2; b->data = (char*)realloc(b->data, nc); b->cap = nc; }\n"); pn_add(_l1573, _r1573); });
  pv_s = ({ PVal _l1574 = pv_s; PVal _r1574 = pn_str("  if (n > 0) memcpy(b->data + b->len, s, n); b->len += n; b->data[b->len] = '\\0';\n"); pn_add(_l1574, _r1574); });
  pv_s = ({ PVal _l1575 = pv_s; PVal _r1575 = pn_str("}\n"); pn_add(_l1575, _r1575); });
  pv_s = ({ PVal _l1576 = pv_s; PVal _r1576 = pn_str("static void pn_fmt(PBuf *b, PVal v) {\n"); pn_add(_l1576, _r1576); });
  pv_s = ({ PVal _l1577 = pv_s; PVal _r1577 = pn_str("  char tmp[128];\n"); pn_add(_l1577, _r1577); });
  pv_s = ({ PVal _l1578 = pv_s; PVal _r1578 = pn_str("  switch (v.tag) {\n"); pn_add(_l1578, _r1578); });
  pv_s = ({ PVal _l1579 = pv_s; PVal _r1579 = pn_str("    case PN_NULL: pb_add(b, \"null\", 4); break;\n"); pn_add(_l1579, _r1579); });
  pv_s = ({ PVal _l1580 = pv_s; PVal _r1580 = pn_str("    case PN_BOOL: if (v.u.i) pb_add(b, \"true\", 4); else pb_add(b, \"false\", 5); break;\n"); pn_add(_l1580, _r1580); });
  pv_s = ({ PVal _l1581 = pv_s; PVal _r1581 = pn_str("    case PN_INT: snprintf(tmp, sizeof(tmp), \"%lld\", (long long)v.u.i); pb_add(b, tmp, strlen(tmp)); break;\n"); pn_add(_l1581, _r1581); });
  pv_s = ({ PVal _l1582 = pv_s; PVal _r1582 = pn_str("    case PN_FLOAT: {\n"); pn_add(_l1582, _r1582); });
  pv_s = ({ PVal _l1583 = pv_s; PVal _r1583 = pn_str("      snprintf(tmp, sizeof(tmp), \"%.15g\", v.u.f);\n"); pn_add(_l1583, _r1583); });
  pv_s = ({ PVal _l1584 = pv_s; PVal _r1584 = pn_str("      if (!strchr(tmp, '.') && !strchr(tmp, 'e') && !strchr(tmp, 'E') && isfinite(v.u.f)) strcat(tmp, \".0\");\n"); pn_add(_l1584, _r1584); });
  pv_s = ({ PVal _l1585 = pv_s; PVal _r1585 = pn_str("      pb_add(b, tmp, strlen(tmp)); break;\n"); pn_add(_l1585, _r1585); });
  pv_s = ({ PVal _l1586 = pv_s; PVal _r1586 = pn_str("    }\n"); pn_add(_l1586, _r1586); });
  pv_s = ({ PVal _l1587 = pv_s; PVal _r1587 = pn_str("    case PN_STR: pb_add(b, v.u.s->data, v.u.s->len); break;\n"); pn_add(_l1587, _r1587); });
  pv_s = ({ PVal _l1588 = pv_s; PVal _r1588 = pn_str("    case PN_LIST: {\n"); pn_add(_l1588, _r1588); });
  pv_s = ({ PVal _l1589 = pv_s; PVal _r1589 = pn_str("      pb_add(b, \"[\", 1);\n"); pn_add(_l1589, _r1589); });
  pv_s = ({ PVal _l1590 = pv_s; PVal _r1590 = pn_str("      for (int64_t i = 0; i < v.u.l->len; i++) { if (i > 0) pb_add(b, \", \", 2); pn_fmt(b, v.u.l->items[i]); }\n"); pn_add(_l1590, _r1590); });
  pv_s = ({ PVal _l1591 = pv_s; PVal _r1591 = pn_str("      pb_add(b, \"]\", 1); break;\n"); pn_add(_l1591, _r1591); });
  pv_s = ({ PVal _l1592 = pv_s; PVal _r1592 = pn_str("    }\n"); pn_add(_l1592, _r1592); });
  pv_s = ({ PVal _l1593 = pv_s; PVal _r1593 = pn_str("    case PN_DICT: {\n"); pn_add(_l1593, _r1593); });
  pv_s = ({ PVal _l1594 = pv_s; PVal _r1594 = pn_str("      pb_add(b, \"{\", 1);\n"); pn_add(_l1594, _r1594); });
  pv_s = ({ PVal _l1595 = pv_s; PVal _r1595 = pn_str("      for (int64_t i = 0; i < v.u.d->len; i++) { if (i > 0) pb_add(b, \", \", 2); pn_fmt(b, v.u.d->keys[i]); pb_add(b, \": \", 2); pn_fmt(b, v.u.d->vals[i]); }\n"); pn_add(_l1595, _r1595); });
  pv_s = ({ PVal _l1596 = pv_s; PVal _r1596 = pn_str("      pb_add(b, \"}\", 1); break;\n"); pn_add(_l1596, _r1596); });
  pv_s = ({ PVal _l1597 = pv_s; PVal _r1597 = pn_str("    }\n"); pn_add(_l1597, _r1597); });
  pv_s = ({ PVal _l1598 = pv_s; PVal _r1598 = pn_str("  }\n"); pn_add(_l1598, _r1598); });
  pv_s = ({ PVal _l1599 = pv_s; PVal _r1599 = pn_str("}\n"); pn_add(_l1599, _r1599); });
  pv_s = ({ PVal _l1600 = pv_s; PVal _r1600 = pn_str("static PVal pn_to_str(PVal v) { if (v.tag == PN_STR) return v; PBuf b = {NULL,0,0}; pn_fmt(&b, v); PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r; }\n"); pn_add(_l1600, _r1600); });
  pv_s = ({ PVal _l1601 = pv_s; PVal _r1601 = pn_str("static PVal pn_print(PVal *args, int n) {\n"); pn_add(_l1601, _r1601); });
  pv_s = ({ PVal _l1602 = pv_s; PVal _r1602 = pn_str("  for (int i = 0; i < n; i++) { if (i > 0) putchar(' '); PVal s = pn_to_str(args[i]); fwrite(s.u.s->data, 1, s.u.s->len, stdout); }\n"); pn_add(_l1602, _r1602); });
  pv_s = ({ PVal _l1603 = pv_s; PVal _r1603 = pn_str("  putchar('\\n'); return pn_null();\n"); pn_add(_l1603, _r1603); });
  pv_s = ({ PVal _l1604 = pv_s; PVal _r1604 = pn_str("}\n"); pn_add(_l1604, _r1604); });
  pv_s = ({ PVal _l1605 = pv_s; PVal _r1605 = pn_str("static double pn_num(PVal v) { if (v.tag == PN_INT) return (double)v.u.i; if (v.tag == PN_FLOAT) return v.u.f; pn_die(\"expected number\"); return 0.0; }\n"); pn_add(_l1605, _r1605); });
  pv_s = ({ PVal _l1606 = pv_s; PVal _r1606 = pn_str("static PVal pn_add(PVal a, PVal b) {\n"); pn_add(_l1606, _r1606); });
  pv_s = ({ PVal _l1607 = pv_s; PVal _r1607 = pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i + b.u.i);\n"); pn_add(_l1607, _r1607); });
  pv_s = ({ PVal _l1608 = pv_s; PVal _r1608 = pn_str("  if (a.tag == PN_STR || b.tag == PN_STR) {\n"); pn_add(_l1608, _r1608); });
  pv_s = ({ PVal _l1609 = pv_s; PVal _r1609 = pn_str("    PVal sa = pn_to_str(a), sb = pn_to_str(b);\n"); pn_add(_l1609, _r1609); });
  pv_s = ({ PVal _l1610 = pv_s; PVal _r1610 = pn_str("    size_t nl = sa.u.s->len + sb.u.s->len;\n"); pn_add(_l1610, _r1610); });
  pv_s = ({ PVal _l1611 = pv_s; PVal _r1611 = pn_str("    char *buf = (char*)malloc(nl + 1);\n"); pn_add(_l1611, _r1611); });
  pv_s = ({ PVal _l1612 = pv_s; PVal _r1612 = pn_str("    memcpy(buf, sa.u.s->data, sa.u.s->len); memcpy(buf + sa.u.s->len, sb.u.s->data, sb.u.s->len); buf[nl] = '\\0';\n"); pn_add(_l1612, _r1612); });
  pv_s = ({ PVal _l1613 = pv_s; PVal _r1613 = pn_str("    PVal r = pn_str_n(buf, nl); free(buf); return r;\n"); pn_add(_l1613, _r1613); });
  pv_s = ({ PVal _l1614 = pv_s; PVal _r1614 = pn_str("  }\n"); pn_add(_l1614, _r1614); });
  pv_s = ({ PVal _l1615 = pv_s; PVal _r1615 = pn_str("  if (a.tag == PN_LIST && b.tag == PN_LIST) {\n"); pn_add(_l1615, _r1615); });
  pv_s = ({ PVal _l1616 = pv_s; PVal _r1616 = pn_str("    PVal r = pn_list_new();\n"); pn_add(_l1616, _r1616); });
  pv_s = ({ PVal _l1617 = pv_s; PVal _r1617 = pn_str("    for (int64_t i = 0; i < a.u.l->len; i++) pn_list_push(r, a.u.l->items[i]);\n"); pn_add(_l1617, _r1617); });
  pv_s = ({ PVal _l1618 = pv_s; PVal _r1618 = pn_str("    for (int64_t i = 0; i < b.u.l->len; i++) pn_list_push(r, b.u.l->items[i]);\n"); pn_add(_l1618, _r1618); });
  pv_s = ({ PVal _l1619 = pv_s; PVal _r1619 = pn_str("    return r;\n"); pn_add(_l1619, _r1619); });
  pv_s = ({ PVal _l1620 = pv_s; PVal _r1620 = pn_str("  }\n"); pn_add(_l1620, _r1620); });
  pv_s = ({ PVal _l1621 = pv_s; PVal _r1621 = pn_str("  return pn_float(pn_num(a) + pn_num(b));\n"); pn_add(_l1621, _r1621); });
  pv_s = ({ PVal _l1622 = pv_s; PVal _r1622 = pn_str("}\n"); pn_add(_l1622, _r1622); });
  pv_s = ({ PVal _l1623 = pv_s; PVal _r1623 = pn_str("static PVal pn_sub(PVal a, PVal b) { if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i - b.u.i); return pn_float(pn_num(a) - pn_num(b)); }\n"); pn_add(_l1623, _r1623); });
  pv_s = ({ PVal _l1624 = pv_s; PVal _r1624 = pn_str("static PVal pn_mul(PVal a, PVal b) { if (a.tag == PN_INT && b.tag == PN_INT) return pn_int(a.u.i * b.u.i); return pn_float(pn_num(a) * pn_num(b)); }\n"); pn_add(_l1624, _r1624); });
  pv_s = ({ PVal _l1625 = pv_s; PVal _r1625 = pn_str("static PVal pn_div(PVal a, PVal b) {\n"); pn_add(_l1625, _r1625); });
  pv_s = ({ PVal _l1626 = pv_s; PVal _r1626 = pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) {\n"); pn_add(_l1626, _r1626); });
  pv_s = ({ PVal _l1627 = pv_s; PVal _r1627 = pn_str("    if (b.u.i == 0) pn_die(\"division by zero\");\n"); pn_add(_l1627, _r1627); });
  pv_s = ({ PVal _l1628 = pv_s; PVal _r1628 = pn_str("    int64_t q = a.u.i / b.u.i, r = a.u.i % b.u.i;\n"); pn_add(_l1628, _r1628); });
  pv_s = ({ PVal _l1629 = pv_s; PVal _r1629 = pn_str("    if (r != 0 && ((r < 0) != (b.u.i < 0))) q--;\n"); pn_add(_l1629, _r1629); });
  pv_s = ({ PVal _l1630 = pv_s; PVal _r1630 = pn_str("    return pn_int(q);\n"); pn_add(_l1630, _r1630); });
  pv_s = ({ PVal _l1631 = pv_s; PVal _r1631 = pn_str("  }\n"); pn_add(_l1631, _r1631); });
  pv_s = ({ PVal _l1632 = pv_s; PVal _r1632 = pn_str("  double y = pn_num(b); if (y == 0.0) pn_die(\"division by zero\");\n"); pn_add(_l1632, _r1632); });
  pv_s = ({ PVal _l1633 = pv_s; PVal _r1633 = pn_str("  return pn_float(pn_num(a) / y);\n"); pn_add(_l1633, _r1633); });
  pv_s = ({ PVal _l1634 = pv_s; PVal _r1634 = pn_str("}\n"); pn_add(_l1634, _r1634); });
  pv_s = ({ PVal _l1635 = pv_s; PVal _r1635 = pn_str("static PVal pn_fdiv(PVal a, PVal b) {\n"); pn_add(_l1635, _r1635); });
  pv_s = ({ PVal _l1636 = pv_s; PVal _r1636 = pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) {\n"); pn_add(_l1636, _r1636); });
  pv_s = ({ PVal _l1637 = pv_s; PVal _r1637 = pn_str("    if (b.u.i == 0) pn_die(\"division by zero\");\n"); pn_add(_l1637, _r1637); });
  pv_s = ({ PVal _l1638 = pv_s; PVal _r1638 = pn_str("    int64_t q = a.u.i / b.u.i, r = a.u.i % b.u.i;\n"); pn_add(_l1638, _r1638); });
  pv_s = ({ PVal _l1639 = pv_s; PVal _r1639 = pn_str("    if (r != 0 && ((r < 0) != (b.u.i < 0))) q--;\n"); pn_add(_l1639, _r1639); });
  pv_s = ({ PVal _l1640 = pv_s; PVal _r1640 = pn_str("    return pn_int(q);\n"); pn_add(_l1640, _r1640); });
  pv_s = ({ PVal _l1641 = pv_s; PVal _r1641 = pn_str("  }\n"); pn_add(_l1641, _r1641); });
  pv_s = ({ PVal _l1642 = pv_s; PVal _r1642 = pn_str("  double y = pn_num(b); if (y == 0.0) pn_die(\"division by zero\");\n"); pn_add(_l1642, _r1642); });
  pv_s = ({ PVal _l1643 = pv_s; PVal _r1643 = pn_str("  return pn_float(floor(pn_num(a) / y));\n"); pn_add(_l1643, _r1643); });
  pv_s = ({ PVal _l1644 = pv_s; PVal _r1644 = pn_str("}\n"); pn_add(_l1644, _r1644); });
  pv_s = ({ PVal _l1645 = pv_s; PVal _r1645 = pn_str("static PVal pn_mod(PVal a, PVal b) {\n"); pn_add(_l1645, _r1645); });
  pv_s = ({ PVal _l1646 = pv_s; PVal _r1646 = pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) {\n"); pn_add(_l1646, _r1646); });
  pv_s = ({ PVal _l1647 = pv_s; PVal _r1647 = pn_str("    if (b.u.i == 0) pn_die(\"modulo by zero\");\n"); pn_add(_l1647, _r1647); });
  pv_s = ({ PVal _l1648 = pv_s; PVal _r1648 = pn_str("    int64_t r = a.u.i % b.u.i;\n"); pn_add(_l1648, _r1648); });
  pv_s = ({ PVal _l1649 = pv_s; PVal _r1649 = pn_str("    if (r != 0 && ((r < 0) != (b.u.i < 0))) r += b.u.i;\n"); pn_add(_l1649, _r1649); });
  pv_s = ({ PVal _l1650 = pv_s; PVal _r1650 = pn_str("    return pn_int(r);\n"); pn_add(_l1650, _r1650); });
  pv_s = ({ PVal _l1651 = pv_s; PVal _r1651 = pn_str("  }\n"); pn_add(_l1651, _r1651); });
  pv_s = ({ PVal _l1652 = pv_s; PVal _r1652 = pn_str("  double x = pn_num(a), y = pn_num(b); double r = fmod(x, y);\n"); pn_add(_l1652, _r1652); });
  pv_s = ({ PVal _l1653 = pv_s; PVal _r1653 = pn_str("  if (r != 0.0 && ((r < 0.0) != (y < 0.0))) r += y;\n"); pn_add(_l1653, _r1653); });
  pv_s = ({ PVal _l1654 = pv_s; PVal _r1654 = pn_str("  return pn_float(r);\n"); pn_add(_l1654, _r1654); });
  pv_s = ({ PVal _l1655 = pv_s; PVal _r1655 = pn_str("}\n"); pn_add(_l1655, _r1655); });
  pv_s = ({ PVal _l1656 = pv_s; PVal _r1656 = pn_str("static int pn_cmp(PVal a, PVal b) {\n"); pn_add(_l1656, _r1656); });
  pv_s = ({ PVal _l1657 = pv_s; PVal _r1657 = pn_str("  if (a.tag == PN_INT && b.tag == PN_INT) return a.u.i < b.u.i ? -1 : (a.u.i > b.u.i ? 1 : 0);\n"); pn_add(_l1657, _r1657); });
  pv_s = ({ PVal _l1658 = pv_s; PVal _r1658 = pn_str("  if (a.tag == PN_STR && b.tag == PN_STR) {\n"); pn_add(_l1658, _r1658); });
  pv_s = ({ PVal _l1659 = pv_s; PVal _r1659 = pn_str("    size_t m = a.u.s->len < b.u.s->len ? a.u.s->len : b.u.s->len;\n"); pn_add(_l1659, _r1659); });
  pv_s = ({ PVal _l1660 = pv_s; PVal _r1660 = pn_str("    int c = m ? memcmp(a.u.s->data, b.u.s->data, m) : 0;\n"); pn_add(_l1660, _r1660); });
  pv_s = ({ PVal _l1661 = pv_s; PVal _r1661 = pn_str("    return c != 0 ? c : (a.u.s->len < b.u.s->len ? -1 : (a.u.s->len > b.u.s->len ? 1 : 0));\n"); pn_add(_l1661, _r1661); });
  pv_s = ({ PVal _l1662 = pv_s; PVal _r1662 = pn_str("  }\n"); pn_add(_l1662, _r1662); });
  pv_s = ({ PVal _l1663 = pv_s; PVal _r1663 = pn_str("  double x = pn_num(a), y = pn_num(b); return x < y ? -1 : (x > y ? 1 : 0);\n"); pn_add(_l1663, _r1663); });
  pv_s = ({ PVal _l1664 = pv_s; PVal _r1664 = pn_str("}\n"); pn_add(_l1664, _r1664); });
  pv_s = ({ PVal _l1665 = pv_s; PVal _r1665 = pn_str("static PVal pn_neg(PVal a) { if (a.tag == PN_INT) return pn_int(-a.u.i); return pn_float(-pn_num(a)); }\n"); pn_add(_l1665, _r1665); });
  pv_s = ({ PVal _l1666 = pv_s; PVal _r1666 = pn_str("static size_t pn_utf8_len(const char *s, size_t n) { size_t c = 0; for (size_t i = 0; i < n; i++) if (((unsigned char)s[i] & 0xC0) != 0x80) c++; return c; }\n"); pn_add(_l1666, _r1666); });
  pv_s = ({ PVal _l1667 = pv_s; PVal _r1667 = pn_str("static size_t pn_utf8_byte_off(const char *s, size_t n, int64_t idx) {\n"); pn_add(_l1667, _r1667); });
  pv_s = ({ PVal _l1668 = pv_s; PVal _r1668 = pn_str("  if (idx <= 0) return 0; int64_t c = 0;\n"); pn_add(_l1668, _r1668); });
  pv_s = ({ PVal _l1669 = pv_s; PVal _r1669 = pn_str("  for (size_t i = 0; i < n; i++) { if (((unsigned char)s[i] & 0xC0) != 0x80) { if (c == idx) return i; c++; } }\n"); pn_add(_l1669, _r1669); });
  pv_s = ({ PVal _l1670 = pv_s; PVal _r1670 = pn_str("  return n;\n"); pn_add(_l1670, _r1670); });
  pv_s = ({ PVal _l1671 = pv_s; PVal _r1671 = pn_str("}\n"); pn_add(_l1671, _r1671); });
  pv_s = ({ PVal _l1672 = pv_s; PVal _r1672 = pn_str("static PVal pn_len(PVal v) {\n"); pn_add(_l1672, _r1672); });
  pv_s = ({ PVal _l1673 = pv_s; PVal _r1673 = pn_str("  if (v.tag == PN_STR) return pn_int((int64_t)pn_utf8_len(v.u.s->data, v.u.s->len));\n"); pn_add(_l1673, _r1673); });
  pv_s = ({ PVal _l1674 = pv_s; PVal _r1674 = pn_str("  if (v.tag == PN_LIST) return pn_int(v.u.l->len);\n"); pn_add(_l1674, _r1674); });
  pv_s = ({ PVal _l1675 = pv_s; PVal _r1675 = pn_str("  if (v.tag == PN_DICT) return pn_int(v.u.d->len);\n"); pn_add(_l1675, _r1675); });
  pv_s = ({ PVal _l1676 = pv_s; PVal _r1676 = pn_str("  pn_die(\"len() unsupported type\"); return pn_int(0);\n"); pn_add(_l1676, _r1676); });
  pv_s = ({ PVal _l1677 = pv_s; PVal _r1677 = pn_str("}\n"); pn_add(_l1677, _r1677); });
  pv_s = ({ PVal _l1678 = pv_s; PVal _r1678 = pn_str("static PVal pn_get(PVal obj, PVal idx) {\n"); pn_add(_l1678, _r1678); });
  pv_s = ({ PVal _l1679 = pv_s; PVal _r1679 = pn_str("  if (obj.tag == PN_LIST) { int64_t i = idx.u.i; if (i < 0 || i >= obj.u.l->len) pn_die(\"list index out of range\"); return obj.u.l->items[i]; }\n"); pn_add(_l1679, _r1679); });
  pv_s = ({ PVal _l1680 = pv_s; PVal _r1680 = pn_str("  if (obj.tag == PN_DICT) return pn_dict_get(obj, idx);\n"); pn_add(_l1680, _r1680); });
  pv_s = ({ PVal _l1681 = pv_s; PVal _r1681 = pn_str("  if (obj.tag == PN_STR) {\n"); pn_add(_l1681, _r1681); });
  pv_s = ({ PVal _l1682 = pv_s; PVal _r1682 = pn_str("    size_t b0 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, idx.u.i);\n"); pn_add(_l1682, _r1682); });
  pv_s = ({ PVal _l1683 = pv_s; PVal _r1683 = pn_str("    size_t b1 = pn_utf8_byte_off(obj.u.s->data, obj.u.s->len, idx.u.i + 1);\n"); pn_add(_l1683, _r1683); });
  pv_s = ({ PVal _l1684 = pv_s; PVal _r1684 = pn_str("    if (b0 >= obj.u.s->len) pn_die(\"string index out of range\");\n"); pn_add(_l1684, _r1684); });
  pv_s = ({ PVal _l1685 = pv_s; PVal _r1685 = pn_str("    return pn_str_n(obj.u.s->data + b0, b1 - b0);\n"); pn_add(_l1685, _r1685); });
  pv_s = ({ PVal _l1686 = pv_s; PVal _r1686 = pn_str("  }\n"); pn_add(_l1686, _r1686); });
  pv_s = ({ PVal _l1687 = pv_s; PVal _r1687 = pn_str("  pn_die(\"cannot index value\"); return pn_null();\n"); pn_add(_l1687, _r1687); });
  pv_s = ({ PVal _l1688 = pv_s; PVal _r1688 = pn_str("}\n"); pn_add(_l1688, _r1688); });
  pv_s = ({ PVal _l1689 = pv_s; PVal _r1689 = pn_str("static PVal pn_set(PVal obj, PVal idx, PVal val) {\n"); pn_add(_l1689, _r1689); });
  pv_s = ({ PVal _l1690 = pv_s; PVal _r1690 = pn_str("  if (obj.tag == PN_LIST) { int64_t i = idx.u.i; if (i < 0 || i >= obj.u.l->len) pn_die(\"list index out of range\"); obj.u.l->items[i] = val; return val; }\n"); pn_add(_l1690, _r1690); });
  pv_s = ({ PVal _l1691 = pv_s; PVal _r1691 = pn_str("  if (obj.tag == PN_DICT) return pn_dict_set(obj, idx, val);\n"); pn_add(_l1691, _r1691); });
  pv_s = ({ PVal _l1692 = pv_s; PVal _r1692 = pn_str("  pn_die(\"cannot assign index\"); return pn_null();\n"); pn_add(_l1692, _r1692); });
  pv_s = ({ PVal _l1693 = pv_s; PVal _r1693 = pn_str("}\n"); pn_add(_l1693, _r1693); });
  pv_s = ({ PVal _l1694 = pv_s; PVal _r1694 = pn_str("static PVal pn_to_int(PVal v) {\n"); pn_add(_l1694, _r1694); });
  pv_s = ({ PVal _l1695 = pv_s; PVal _r1695 = pn_str("  if (v.tag == PN_INT) return v;\n"); pn_add(_l1695, _r1695); });
  pv_s = ({ PVal _l1696 = pv_s; PVal _r1696 = pn_str("  if (v.tag == PN_FLOAT) return pn_int((int64_t)v.u.f);\n"); pn_add(_l1696, _r1696); });
  pv_s = ({ PVal _l1697 = pv_s; PVal _r1697 = pn_str("  if (v.tag == PN_BOOL) return pn_int(v.u.i);\n"); pn_add(_l1697, _r1697); });
  pv_s = ({ PVal _l1698 = pv_s; PVal _r1698 = pn_str("  if (v.tag == PN_STR) return pn_int(strtoll(v.u.s->data, NULL, 10));\n"); pn_add(_l1698, _r1698); });
  pv_s = ({ PVal _l1699 = pv_s; PVal _r1699 = pn_str("  pn_die(\"int() unsupported type\"); return pn_int(0);\n"); pn_add(_l1699, _r1699); });
  pv_s = ({ PVal _l1700 = pv_s; PVal _r1700 = pn_str("}\n"); pn_add(_l1700, _r1700); });
  pv_s = ({ PVal _l1701 = pv_s; PVal _r1701 = pn_str("static PVal pn_to_float(PVal v) {\n"); pn_add(_l1701, _r1701); });
  pv_s = ({ PVal _l1702 = pv_s; PVal _r1702 = pn_str("  if (v.tag == PN_FLOAT) return v;\n"); pn_add(_l1702, _r1702); });
  pv_s = ({ PVal _l1703 = pv_s; PVal _r1703 = pn_str("  if (v.tag == PN_INT || v.tag == PN_BOOL) return pn_float((double)v.u.i);\n"); pn_add(_l1703, _r1703); });
  pv_s = ({ PVal _l1704 = pv_s; PVal _r1704 = pn_str("  if (v.tag == PN_STR) return pn_float(strtod(v.u.s->data, NULL));\n"); pn_add(_l1704, _r1704); });
  pv_s = ({ PVal _l1705 = pv_s; PVal _r1705 = pn_str("  pn_die(\"float() unsupported type\"); return pn_float(0.0);\n"); pn_add(_l1705, _r1705); });
  pv_s = ({ PVal _l1706 = pv_s; PVal _r1706 = pn_str("}\n"); pn_add(_l1706, _r1706); });
  pv_s = ({ PVal _l1707 = pv_s; PVal _r1707 = pn_str("static PVal pn_abs(PVal v) { if (v.tag == PN_INT) return pn_int(v.u.i < 0 ? -v.u.i : v.u.i); return pn_float(fabs(pn_num(v))); }\n"); pn_add(_l1707, _r1707); });
  pv_s = ({ PVal _l1708 = pv_s; PVal _r1708 = pn_str("static PVal pn_min(PVal *args, int n) {\n"); pn_add(_l1708, _r1708); });
  pv_s = ({ PVal _l1709 = pv_s; PVal _r1709 = pn_str("  if (n == 1 && args[0].tag == PN_LIST) { PList *l = args[0].u.l; PVal m = l->items[0]; for (int64_t i = 1; i < l->len; i++) if (pn_cmp(l->items[i], m) < 0) m = l->items[i]; return m; }\n"); pn_add(_l1709, _r1709); });
  pv_s = ({ PVal _l1710 = pv_s; PVal _r1710 = pn_str("  PVal m = args[0]; for (int i = 1; i < n; i++) if (pn_cmp(args[i], m) < 0) m = args[i]; return m;\n"); pn_add(_l1710, _r1710); });
  pv_s = ({ PVal _l1711 = pv_s; PVal _r1711 = pn_str("}\n"); pn_add(_l1711, _r1711); });
  pv_s = ({ PVal _l1712 = pv_s; PVal _r1712 = pn_str("static PVal pn_max(PVal *args, int n) {\n"); pn_add(_l1712, _r1712); });
  pv_s = ({ PVal _l1713 = pv_s; PVal _r1713 = pn_str("  if (n == 1 && args[0].tag == PN_LIST) { PList *l = args[0].u.l; PVal m = l->items[0]; for (int64_t i = 1; i < l->len; i++) if (pn_cmp(l->items[i], m) > 0) m = l->items[i]; return m; }\n"); pn_add(_l1713, _r1713); });
  pv_s = ({ PVal _l1714 = pv_s; PVal _r1714 = pn_str("  PVal m = args[0]; for (int i = 1; i < n; i++) if (pn_cmp(args[i], m) > 0) m = args[i]; return m;\n"); pn_add(_l1714, _r1714); });
  pv_s = ({ PVal _l1715 = pv_s; PVal _r1715 = pn_str("}\n"); pn_add(_l1715, _r1715); });
  pv_s = ({ PVal _l1716 = pv_s; PVal _r1716 = pn_str("static PVal pn_sum(PVal lv) {\n"); pn_add(_l1716, _r1716); });
  pv_s = ({ PVal _l1717 = pv_s; PVal _r1717 = pn_str("  int64_t si = 0; double sf = 0.0; int flt = 0;\n"); pn_add(_l1717, _r1717); });
  pv_s = ({ PVal _l1718 = pv_s; PVal _r1718 = pn_str("  for (int64_t i = 0; i < lv.u.l->len; i++) { PVal x = lv.u.l->items[i]; if (x.tag == PN_FLOAT) { if (!flt) { sf = (double)si; flt = 1; } sf += x.u.f; } else if (flt) sf += (double)x.u.i; else si += x.u.i; }\n"); pn_add(_l1718, _r1718); });
  pv_s = ({ PVal _l1719 = pv_s; PVal _r1719 = pn_str("  return flt ? pn_float(sf) : pn_int(si);\n"); pn_add(_l1719, _r1719); });
  pv_s = ({ PVal _l1720 = pv_s; PVal _r1720 = pn_str("}\n"); pn_add(_l1720, _r1720); });
  pv_s = ({ PVal _l1721 = pv_s; PVal _r1721 = pn_str("static PVal pn_type_of(PVal v) {\n"); pn_add(_l1721, _r1721); });
  pv_s = ({ PVal _l1722 = pv_s; PVal _r1722 = pn_str("  switch (v.tag) {\n"); pn_add(_l1722, _r1722); });
  pv_s = ({ PVal _l1723 = pv_s; PVal _r1723 = pn_str("    case PN_NULL: return pn_str(\"null\"); case PN_BOOL: return pn_str(\"bool\");\n"); pn_add(_l1723, _r1723); });
  pv_s = ({ PVal _l1724 = pv_s; PVal _r1724 = pn_str("    case PN_INT: return pn_str(\"int\"); case PN_FLOAT: return pn_str(\"float\");\n"); pn_add(_l1724, _r1724); });
  pv_s = ({ PVal _l1725 = pv_s; PVal _r1725 = pn_str("    case PN_STR: return pn_str(\"string\"); case PN_LIST: return pn_str(\"array\");\n"); pn_add(_l1725, _r1725); });
  pv_s = ({ PVal _l1726 = pv_s; PVal _r1726 = pn_str("    case PN_DICT: return pn_str(\"dict\");\n"); pn_add(_l1726, _r1726); });
  pv_s = ({ PVal _l1727 = pv_s; PVal _r1727 = pn_str("  } return pn_str(\"any\");\n"); pn_add(_l1727, _r1727); });
  pv_s = ({ PVal _l1728 = pv_s; PVal _r1728 = pn_str("}\n"); pn_add(_l1728, _r1728); });
  pv_s = ({ PVal _l1729 = pv_s; PVal _r1729 = pn_str("static PVal pn_ord(PVal s) { return pn_int((unsigned char)s.u.s->data[0]); }\n"); pn_add(_l1729, _r1729); });
  pv_s = ({ PVal _l1730 = pv_s; PVal _r1730 = pn_str("static PVal pn_chr(PVal c) { char ch = (char)(c.u.i & 0xFF); return pn_str_n(&ch, 1); }\n"); pn_add(_l1730, _r1730); });
  pv_s = ({ PVal _l1731 = pv_s; PVal _r1731 = pn_str("static PVal pn_utf8_bytes(PVal s) {\n"); pn_add(_l1731, _r1731); });
  pv_s = ({ PVal _l1732 = pv_s; PVal _r1732 = pn_str("  PVal l = pn_list_new();\n"); pn_add(_l1732, _r1732); });
  pv_s = ({ PVal _l1733 = pv_s; PVal _r1733 = pn_str("  for (size_t i = 0; i < s.u.s->len; i++) pn_list_push(l, pn_int((unsigned char)s.u.s->data[i]));\n"); pn_add(_l1733, _r1733); });
  pv_s = ({ PVal _l1734 = pv_s; PVal _r1734 = pn_str("  return l;\n"); pn_add(_l1734, _r1734); });
  pv_s = ({ PVal _l1735 = pv_s; PVal _r1735 = pn_str("}\n"); pn_add(_l1735, _r1735); });
  pv_s = ({ PVal _l1736 = pv_s; PVal _r1736 = pn_str("static PVal pn_utf8_string(PVal l) {\n"); pn_add(_l1736, _r1736); });
  pv_s = ({ PVal _l1737 = pv_s; PVal _r1737 = pn_str("  size_t n = (size_t)l.u.l->len; char *buf = (char*)malloc(n + 1);\n"); pn_add(_l1737, _r1737); });
  pv_s = ({ PVal _l1738 = pv_s; PVal _r1738 = pn_str("  for (size_t i = 0; i < n; i++) buf[i] = (char)(l.u.l->items[i].u.i & 0xFF);\n"); pn_add(_l1738, _r1738); });
  pv_s = ({ PVal _l1739 = pv_s; PVal _r1739 = pn_str("  buf[n] = '\\0'; PVal r = pn_str_n(buf, n); free(buf); return r;\n"); pn_add(_l1739, _r1739); });
  pv_s = ({ PVal _l1740 = pv_s; PVal _r1740 = pn_str("}\n"); pn_add(_l1740, _r1740); });
  pv_s = ({ PVal _l1741 = pv_s; PVal _r1741 = pn_str("static PVal pn_substring(PVal s, PVal a, PVal b) {\n"); pn_add(_l1741, _r1741); });
  pv_s = ({ PVal _l1742 = pv_s; PVal _r1742 = pn_str("  size_t b0 = pn_utf8_byte_off(s.u.s->data, s.u.s->len, a.u.i);\n"); pn_add(_l1742, _r1742); });
  pv_s = ({ PVal _l1743 = pv_s; PVal _r1743 = pn_str("  size_t b1 = pn_utf8_byte_off(s.u.s->data, s.u.s->len, b.u.i);\n"); pn_add(_l1743, _r1743); });
  pv_s = ({ PVal _l1744 = pv_s; PVal _r1744 = pn_str("  if (b1 < b0) b1 = b0;\n"); pn_add(_l1744, _r1744); });
  pv_s = ({ PVal _l1745 = pv_s; PVal _r1745 = pn_str("  return pn_str_n(s.u.s->data + b0, b1 - b0);\n"); pn_add(_l1745, _r1745); });
  pv_s = ({ PVal _l1746 = pv_s; PVal _r1746 = pn_str("}\n"); pn_add(_l1746, _r1746); });
  pv_s = ({ PVal _l1747 = pv_s; PVal _r1747 = pn_str("static PVal pn_starts_with(PVal s, PVal p) {\n"); pn_add(_l1747, _r1747); });
  pv_s = ({ PVal _l1748 = pv_s; PVal _r1748 = pn_str("  if (p.u.s->len > s.u.s->len) return pn_bool(0);\n"); pn_add(_l1748, _r1748); });
  pv_s = ({ PVal _l1749 = pv_s; PVal _r1749 = pn_str("  return pn_bool(memcmp(s.u.s->data, p.u.s->data, p.u.s->len) == 0);\n"); pn_add(_l1749, _r1749); });
  pv_s = ({ PVal _l1750 = pv_s; PVal _r1750 = pn_str("}\n"); pn_add(_l1750, _r1750); });
  pv_s = ({ PVal _l1751 = pv_s; PVal _r1751 = pn_str("static PVal pn_ends_with(PVal s, PVal p) {\n"); pn_add(_l1751, _r1751); });
  pv_s = ({ PVal _l1752 = pv_s; PVal _r1752 = pn_str("  if (p.u.s->len > s.u.s->len) return pn_bool(0);\n"); pn_add(_l1752, _r1752); });
  pv_s = ({ PVal _l1753 = pv_s; PVal _r1753 = pn_str("  return pn_bool(memcmp(s.u.s->data + s.u.s->len - p.u.s->len, p.u.s->data, p.u.s->len) == 0);\n"); pn_add(_l1753, _r1753); });
  pv_s = ({ PVal _l1754 = pv_s; PVal _r1754 = pn_str("}\n"); pn_add(_l1754, _r1754); });
  pv_s = ({ PVal _l1755 = pv_s; PVal _r1755 = pn_str("static PVal pn_index_of(PVal s, PVal sub) {\n"); pn_add(_l1755, _r1755); });
  pv_s = ({ PVal _l1756 = pv_s; PVal _r1756 = pn_str("  if (sub.u.s->len == 0) return pn_int(0);\n"); pn_add(_l1756, _r1756); });
  pv_s = ({ PVal _l1757 = pv_s; PVal _r1757 = pn_str("  const char *p = strstr(s.u.s->data, sub.u.s->data);\n"); pn_add(_l1757, _r1757); });
  pv_s = ({ PVal _l1758 = pv_s; PVal _r1758 = pn_str("  if (!p) return pn_int(-1);\n"); pn_add(_l1758, _r1758); });
  pv_s = ({ PVal _l1759 = pv_s; PVal _r1759 = pn_str("  return pn_int((int64_t)pn_utf8_len(s.u.s->data, (size_t)(p - s.u.s->data)));\n"); pn_add(_l1759, _r1759); });
  pv_s = ({ PVal _l1760 = pv_s; PVal _r1760 = pn_str("}\n"); pn_add(_l1760, _r1760); });
  pv_s = ({ PVal _l1761 = pv_s; PVal _r1761 = pn_str("static PVal pn_trim(PVal s) {\n"); pn_add(_l1761, _r1761); });
  pv_s = ({ PVal _l1762 = pv_s; PVal _r1762 = pn_str("  size_t a = 0, b = s.u.s->len;\n"); pn_add(_l1762, _r1762); });
  pv_s = ({ PVal _l1763 = pv_s; PVal _r1763 = pn_str("  while (a < b && isspace((unsigned char)s.u.s->data[a])) a++;\n"); pn_add(_l1763, _r1763); });
  pv_s = ({ PVal _l1764 = pv_s; PVal _r1764 = pn_str("  while (b > a && isspace((unsigned char)s.u.s->data[b - 1])) b--;\n"); pn_add(_l1764, _r1764); });
  pv_s = ({ PVal _l1765 = pv_s; PVal _r1765 = pn_str("  return pn_str_n(s.u.s->data + a, b - a);\n"); pn_add(_l1765, _r1765); });
  pv_s = ({ PVal _l1766 = pv_s; PVal _r1766 = pn_str("}\n"); pn_add(_l1766, _r1766); });
  pv_s = ({ PVal _l1767 = pv_s; PVal _r1767 = pn_str("static PVal pn_lower(PVal s) {\n"); pn_add(_l1767, _r1767); });
  pv_s = ({ PVal _l1768 = pv_s; PVal _r1768 = pn_str("  size_t n = s.u.s->len; char *buf = (char*)malloc(n + 1);\n"); pn_add(_l1768, _r1768); });
  pv_s = ({ PVal _l1769 = pv_s; PVal _r1769 = pn_str("  for (size_t i = 0; i < n; i++) buf[i] = (char)tolower((unsigned char)s.u.s->data[i]);\n"); pn_add(_l1769, _r1769); });
  pv_s = ({ PVal _l1770 = pv_s; PVal _r1770 = pn_str("  buf[n] = '\\0'; PVal r = pn_str_n(buf, n); free(buf); return r;\n"); pn_add(_l1770, _r1770); });
  pv_s = ({ PVal _l1771 = pv_s; PVal _r1771 = pn_str("}\n"); pn_add(_l1771, _r1771); });
  pv_s = ({ PVal _l1772 = pv_s; PVal _r1772 = pn_str("static PVal pn_upper(PVal s) {\n"); pn_add(_l1772, _r1772); });
  pv_s = ({ PVal _l1773 = pv_s; PVal _r1773 = pn_str("  size_t n = s.u.s->len; char *buf = (char*)malloc(n + 1);\n"); pn_add(_l1773, _r1773); });
  pv_s = ({ PVal _l1774 = pv_s; PVal _r1774 = pn_str("  for (size_t i = 0; i < n; i++) buf[i] = (char)toupper((unsigned char)s.u.s->data[i]);\n"); pn_add(_l1774, _r1774); });
  pv_s = ({ PVal _l1775 = pv_s; PVal _r1775 = pn_str("  buf[n] = '\\0'; PVal r = pn_str_n(buf, n); free(buf); return r;\n"); pn_add(_l1775, _r1775); });
  pv_s = ({ PVal _l1776 = pv_s; PVal _r1776 = pn_str("}\n"); pn_add(_l1776, _r1776); });
  pv_s = ({ PVal _l1777 = pv_s; PVal _r1777 = pn_str("static PVal pn_split(PVal s, PVal sep) {\n"); pn_add(_l1777, _r1777); });
  pv_s = ({ PVal _l1778 = pv_s; PVal _r1778 = pn_str("  PVal out = pn_list_new(); const char *src = s.u.s->data; size_t sl = s.u.s->len;\n"); pn_add(_l1778, _r1778); });
  pv_s = ({ PVal _l1779 = pv_s; PVal _r1779 = pn_str("  const char *d = sep.u.s->data; size_t dl = sep.u.s->len;\n"); pn_add(_l1779, _r1779); });
  pv_s = ({ PVal _l1780 = pv_s; PVal _r1780 = pn_str("  if (dl == 0) { pn_list_push(out, s); return out; }\n"); pn_add(_l1780, _r1780); });
  pv_s = ({ PVal _l1781 = pv_s; PVal _r1781 = pn_str("  size_t start = 0;\n"); pn_add(_l1781, _r1781); });
  pv_s = ({ PVal _l1782 = pv_s; PVal _r1782 = pn_str("  for (size_t i = 0; i + dl <= sl; ) {\n"); pn_add(_l1782, _r1782); });
  pv_s = ({ PVal _l1783 = pv_s; PVal _r1783 = pn_str("    if (memcmp(src + i, d, dl) == 0) { pn_list_push(out, pn_str_n(src + start, i - start)); i += dl; start = i; }\n"); pn_add(_l1783, _r1783); });
  pv_s = ({ PVal _l1784 = pv_s; PVal _r1784 = pn_str("    else i++;\n"); pn_add(_l1784, _r1784); });
  pv_s = ({ PVal _l1785 = pv_s; PVal _r1785 = pn_str("  }\n"); pn_add(_l1785, _r1785); });
  pv_s = ({ PVal _l1786 = pv_s; PVal _r1786 = pn_str("  pn_list_push(out, pn_str_n(src + start, sl - start)); return out;\n"); pn_add(_l1786, _r1786); });
  pv_s = ({ PVal _l1787 = pv_s; PVal _r1787 = pn_str("}\n"); pn_add(_l1787, _r1787); });
  pv_s = ({ PVal _l1788 = pv_s; PVal _r1788 = pn_str("static PVal pn_join(PVal lv, PVal sep) {\n"); pn_add(_l1788, _r1788); });
  pv_s = ({ PVal _l1789 = pv_s; PVal _r1789 = pn_str("  PBuf b = {NULL,0,0};\n"); pn_add(_l1789, _r1789); });
  pv_s = ({ PVal _l1790 = pv_s; PVal _r1790 = pn_str("  for (int64_t i = 0; i < lv.u.l->len; i++) {\n"); pn_add(_l1790, _r1790); });
  pv_s = ({ PVal _l1791 = pv_s; PVal _r1791 = pn_str("    if (i > 0) pb_add(&b, sep.u.s->data, sep.u.s->len);\n"); pn_add(_l1791, _r1791); });
  pv_s = ({ PVal _l1792 = pv_s; PVal _r1792 = pn_str("    PVal s = pn_to_str(lv.u.l->items[i]); pb_add(&b, s.u.s->data, s.u.s->len);\n"); pn_add(_l1792, _r1792); });
  pv_s = ({ PVal _l1793 = pv_s; PVal _r1793 = pn_str("  }\n"); pn_add(_l1793, _r1793); });
  pv_s = ({ PVal _l1794 = pv_s; PVal _r1794 = pn_str("  PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r;\n"); pn_add(_l1794, _r1794); });
  pv_s = ({ PVal _l1795 = pv_s; PVal _r1795 = pn_str("}\n"); pn_add(_l1795, _r1795); });
  pv_s = ({ PVal _l1796 = pv_s; PVal _r1796 = pn_str("static PVal pn_replace(PVal s, PVal oldv, PVal newv) {\n"); pn_add(_l1796, _r1796); });
  pv_s = ({ PVal _l1797 = pv_s; PVal _r1797 = pn_str("  if (oldv.u.s->len == 0) return s;\n"); pn_add(_l1797, _r1797); });
  pv_s = ({ PVal _l1798 = pv_s; PVal _r1798 = pn_str("  PBuf b = {NULL,0,0}; const char *src = s.u.s->data; size_t sl = s.u.s->len, ol = oldv.u.s->len;\n"); pn_add(_l1798, _r1798); });
  pv_s = ({ PVal _l1799 = pv_s; PVal _r1799 = pn_str("  for (size_t i = 0; i < sl; ) {\n"); pn_add(_l1799, _r1799); });
  pv_s = ({ PVal _l1800 = pv_s; PVal _r1800 = pn_str("    if (i + ol <= sl && memcmp(src + i, oldv.u.s->data, ol) == 0) { pb_add(&b, newv.u.s->data, newv.u.s->len); i += ol; }\n"); pn_add(_l1800, _r1800); });
  pv_s = ({ PVal _l1801 = pv_s; PVal _r1801 = pn_str("    else { pb_add(&b, src + i, 1); i++; }\n"); pn_add(_l1801, _r1801); });
  pv_s = ({ PVal _l1802 = pv_s; PVal _r1802 = pn_str("  }\n"); pn_add(_l1802, _r1802); });
  pv_s = ({ PVal _l1803 = pv_s; PVal _r1803 = pn_str("  PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r;\n"); pn_add(_l1803, _r1803); });
  pv_s = ({ PVal _l1804 = pv_s; PVal _r1804 = pn_str("}\n"); pn_add(_l1804, _r1804); });
  pv_s = ({ PVal _l1805 = pv_s; PVal _r1805 = pn_str("static PVal pn_range(PVal *args, int n) {\n"); pn_add(_l1805, _r1805); });
  pv_s = ({ PVal _l1806 = pv_s; PVal _r1806 = pn_str("  int64_t start = 0, stop = 0, step = 1;\n"); pn_add(_l1806, _r1806); });
  pv_s = ({ PVal _l1807 = pv_s; PVal _r1807 = pn_str("  if (n == 1) stop = args[0].u.i;\n"); pn_add(_l1807, _r1807); });
  pv_s = ({ PVal _l1808 = pv_s; PVal _r1808 = pn_str("  else if (n == 2) { start = args[0].u.i; stop = args[1].u.i; }\n"); pn_add(_l1808, _r1808); });
  pv_s = ({ PVal _l1809 = pv_s; PVal _r1809 = pn_str("  else { start = args[0].u.i; stop = args[1].u.i; step = args[2].u.i; }\n"); pn_add(_l1809, _r1809); });
  pv_s = ({ PVal _l1810 = pv_s; PVal _r1810 = pn_str("  PVal out = pn_list_new();\n"); pn_add(_l1810, _r1810); });
  pv_s = ({ PVal _l1811 = pv_s; PVal _r1811 = pn_str("  if (step > 0) for (int64_t i = start; i < stop; i += step) pn_list_push(out, pn_int(i));\n"); pn_add(_l1811, _r1811); });
  pv_s = ({ PVal _l1812 = pv_s; PVal _r1812 = pn_str("  else if (step < 0) for (int64_t i = start; i > stop; i += step) pn_list_push(out, pn_int(i));\n"); pn_add(_l1812, _r1812); });
  pv_s = ({ PVal _l1813 = pv_s; PVal _r1813 = pn_str("  return out;\n"); pn_add(_l1813, _r1813); });
  pv_s = ({ PVal _l1814 = pv_s; PVal _r1814 = pn_str("}\n"); pn_add(_l1814, _r1814); });
  pv_s = ({ PVal _l1815 = pv_s; PVal _r1815 = pn_str("static PVal pn_file_exists(PVal p) { FILE *f = fopen(p.u.s->data, \"rb\"); if (f) { fclose(f); return pn_bool(1); } return pn_bool(0); }\n"); pn_add(_l1815, _r1815); });
  pv_s = ({ PVal _l1816 = pv_s; PVal _r1816 = pn_str("static PVal pn_read_file(PVal p) {\n"); pn_add(_l1816, _r1816); });
  pv_s = ({ PVal _l1817 = pv_s; PVal _r1817 = pn_str("  FILE *f = fopen(p.u.s->data, \"rb\"); if (!f) pn_die(\"cannot read file\");\n"); pn_add(_l1817, _r1817); });
  pv_s = ({ PVal _l1818 = pv_s; PVal _r1818 = pn_str("  PBuf b = {NULL,0,0}; char tmp[4096]; size_t g;\n"); pn_add(_l1818, _r1818); });
  pv_s = ({ PVal _l1819 = pv_s; PVal _r1819 = pn_str("  while ((g = fread(tmp, 1, sizeof(tmp), f)) > 0) pb_add(&b, tmp, g);\n"); pn_add(_l1819, _r1819); });
  pv_s = ({ PVal _l1820 = pv_s; PVal _r1820 = pn_str("  fclose(f); PVal r = pn_str_n(b.data ? b.data : \"\", b.len); free(b.data); return r;\n"); pn_add(_l1820, _r1820); });
  pv_s = ({ PVal _l1821 = pv_s; PVal _r1821 = pn_str("}\n"); pn_add(_l1821, _r1821); });
  pv_s = ({ PVal _l1822 = pv_s; PVal _r1822 = pn_str("static PVal pn_write_file(PVal p, PVal data) {\n"); pn_add(_l1822, _r1822); });
  pv_s = ({ PVal _l1823 = pv_s; PVal _r1823 = pn_str("  FILE *f = fopen(p.u.s->data, \"wb\"); if (!f) pn_die(\"cannot write file\");\n"); pn_add(_l1823, _r1823); });
  pv_s = ({ PVal _l1824 = pv_s; PVal _r1824 = pn_str("  if (data.u.s->len > 0) fwrite(data.u.s->data, 1, data.u.s->len, f);\n"); pn_add(_l1824, _r1824); });
  pv_s = ({ PVal _l1825 = pv_s; PVal _r1825 = pn_str("  fclose(f); return pn_null();\n"); pn_add(_l1825, _r1825); });
  pv_s = ({ PVal _l1826 = pv_s; PVal _r1826 = pn_str("}\n"); pn_add(_l1826, _r1826); });
  pv_s = ({ PVal _l1827 = pv_s; PVal _r1827 = pn_str("static PVal pn_append_file(PVal p, PVal data) {\n"); pn_add(_l1827, _r1827); });
  pv_s = ({ PVal _l1828 = pv_s; PVal _r1828 = pn_str("  FILE *f = fopen(p.u.s->data, \"ab\"); if (!f) pn_die(\"cannot append file\");\n"); pn_add(_l1828, _r1828); });
  pv_s = ({ PVal _l1829 = pv_s; PVal _r1829 = pn_str("  if (data.u.s->len > 0) fwrite(data.u.s->data, 1, data.u.s->len, f);\n"); pn_add(_l1829, _r1829); });
  pv_s = ({ PVal _l1830 = pv_s; PVal _r1830 = pn_str("  fclose(f); return pn_null();\n"); pn_add(_l1830, _r1830); });
  pv_s = ({ PVal _l1831 = pv_s; PVal _r1831 = pn_str("}\n"); pn_add(_l1831, _r1831); });
  pv_s = ({ PVal _l1832 = pv_s; PVal _r1832 = pn_str("static PVal pn_read_bytes(PVal p) {\n"); pn_add(_l1832, _r1832); });
  pv_s = ({ PVal _l1833 = pv_s; PVal _r1833 = pn_str("  FILE *f = fopen(p.u.s->data, \"rb\"); if (!f) pn_die(\"cannot read file\");\n"); pn_add(_l1833, _r1833); });
  pv_s = ({ PVal _l1834 = pv_s; PVal _r1834 = pn_str("  PVal out = pn_list_new(); unsigned char tmp[4096]; size_t g;\n"); pn_add(_l1834, _r1834); });
  pv_s = ({ PVal _l1835 = pv_s; PVal _r1835 = pn_str("  while ((g = fread(tmp, 1, sizeof(tmp), f)) > 0) for (size_t i = 0; i < g; i++) pn_list_push(out, pn_int((int64_t)tmp[i]));\n"); pn_add(_l1835, _r1835); });
  pv_s = ({ PVal _l1836 = pv_s; PVal _r1836 = pn_str("  fclose(f); return out;\n"); pn_add(_l1836, _r1836); });
  pv_s = ({ PVal _l1837 = pv_s; PVal _r1837 = pn_str("}\n"); pn_add(_l1837, _r1837); });
  pv_s = ({ PVal _l1838 = pv_s; PVal _r1838 = pn_str("static PVal pn_write_bytes(PVal p, PVal lv) {\n"); pn_add(_l1838, _r1838); });
  pv_s = ({ PVal _l1839 = pv_s; PVal _r1839 = pn_str("  FILE *f = fopen(p.u.s->data, \"wb\"); if (!f) pn_die(\"cannot write file\");\n"); pn_add(_l1839, _r1839); });
  pv_s = ({ PVal _l1840 = pv_s; PVal _r1840 = pn_str("  for (int64_t i = 0; i < lv.u.l->len; i++) { unsigned char b = (unsigned char)(lv.u.l->items[i].u.i & 0xFF); fwrite(&b, 1, 1, f); }\n"); pn_add(_l1840, _r1840); });
  pv_s = ({ PVal _l1841 = pv_s; PVal _r1841 = pn_str("  fclose(f); return pn_int(lv.u.l->len);\n"); pn_add(_l1841, _r1841); });
  pv_s = ({ PVal _l1842 = pv_s; PVal _r1842 = pn_str("}\n"); pn_add(_l1842, _r1842); });
  pv_s = ({ PVal _l1843 = pv_s; PVal _r1843 = pn_str("static PVal pn_list_dir(PVal p) {\n"); pn_add(_l1843, _r1843); });
  pv_s = ({ PVal _l1844 = pv_s; PVal _r1844 = pn_str("  DIR *d = opendir(p.u.s->data); if (!d) pn_die(\"cannot open directory\");\n"); pn_add(_l1844, _r1844); });
  pv_s = ({ PVal _l1845 = pv_s; PVal _r1845 = pn_str("  PVal out = pn_list_new(); struct dirent *ent;\n"); pn_add(_l1845, _r1845); });
  pv_s = ({ PVal _l1846 = pv_s; PVal _r1846 = pn_str("  while ((ent = readdir(d)) != NULL) { if (strcmp(ent->d_name, \".\") && strcmp(ent->d_name, \"..\")) pn_list_push(out, pn_str(ent->d_name)); }\n"); pn_add(_l1846, _r1846); });
  pv_s = ({ PVal _l1847 = pv_s; PVal _r1847 = pn_str("  closedir(d); return out;\n"); pn_add(_l1847, _r1847); });
  pv_s = ({ PVal _l1848 = pv_s; PVal _r1848 = pn_str("}\n"); pn_add(_l1848, _r1848); });
  pv_s = ({ PVal _l1849 = pv_s; PVal _r1849 = pn_str("static PVal pn_make_dir(PVal p) { mkdir(p.u.s->data, 0755); return pn_null(); }\n"); pn_add(_l1849, _r1849); });
  pv_s = ({ PVal _l1850 = pv_s; PVal _r1850 = pn_str("static PVal pn_getenv(PVal k) { const char *v = getenv(k.u.s->data); return v ? pn_str(v) : pn_null(); }\n"); pn_add(_l1850, _r1850); });
  pv_s = ({ PVal _l1851 = pv_s; PVal _r1851 = pn_str("static PVal pn_getenv_or(PVal k, PVal d) { const char *v = getenv(k.u.s->data); return v ? pn_str(v) : d; }\n"); pn_add(_l1851, _r1851); });
  pv_s = ({ PVal _l1852 = pv_s; PVal _r1852 = pn_str("static PVal pn_bit_and(PVal a, PVal b) { return pn_int(a.u.i & b.u.i); }\n"); pn_add(_l1852, _r1852); });
  pv_s = ({ PVal _l1853 = pv_s; PVal _r1853 = pn_str("static PVal pn_bit_or(PVal a, PVal b) { return pn_int(a.u.i | b.u.i); }\n"); pn_add(_l1853, _r1853); });
  pv_s = ({ PVal _l1854 = pv_s; PVal _r1854 = pn_str("static PVal pn_bit_xor(PVal a, PVal b) { return pn_int(a.u.i ^ b.u.i); }\n"); pn_add(_l1854, _r1854); });
  pv_s = ({ PVal _l1855 = pv_s; PVal _r1855 = pn_str("static PVal pn_bit_not(PVal a) { return pn_int(~a.u.i); }\n"); pn_add(_l1855, _r1855); });
  pv_s = ({ PVal _l1856 = pv_s; PVal _r1856 = pn_str("static PVal pn_bit_shl(PVal a, PVal b) { return pn_int((int64_t)((uint64_t)a.u.i << (b.u.i & 63))); }\n"); pn_add(_l1856, _r1856); });
  pv_s = ({ PVal _l1857 = pv_s; PVal _r1857 = pn_str("static PVal pn_bit_shr(PVal a, PVal b) { return pn_int((int64_t)((uint64_t)a.u.i >> (b.u.i & 63))); }\n"); pn_add(_l1857, _r1857); });
  pv_s = ({ PVal _l1858 = pv_s; PVal _r1858 = pn_str("static PVal pn_sqrt(PVal a) { return pn_float(sqrt(pn_num(a))); }\n"); pn_add(_l1858, _r1858); });
  pv_s = ({ PVal _l1859 = pv_s; PVal _r1859 = pn_str("static PVal pn_sin(PVal a) { return pn_float(sin(pn_num(a))); }\n"); pn_add(_l1859, _r1859); });
  pv_s = ({ PVal _l1860 = pv_s; PVal _r1860 = pn_str("static PVal pn_cos(PVal a) { return pn_float(cos(pn_num(a))); }\n"); pn_add(_l1860, _r1860); });
  pv_s = ({ PVal _l1861 = pv_s; PVal _r1861 = pn_str("static PVal pn_floor(PVal a) { return pn_int((int64_t)floor(pn_num(a))); }\n"); pn_add(_l1861, _r1861); });
  pv_s = ({ PVal _l1862 = pv_s; PVal _r1862 = pn_str("static PVal pn_ceil(PVal a) { return pn_int((int64_t)ceil(pn_num(a))); }\n"); pn_add(_l1862, _r1862); });
  pv_s = ({ PVal _l1863 = pv_s; PVal _r1863 = pn_str("static PVal pn_exp(PVal a) { return pn_float(exp(pn_num(a))); }\n"); pn_add(_l1863, _r1863); });
  pv_s = ({ PVal _l1864 = pv_s; PVal _r1864 = pn_str("static PVal pn_log(PVal a) { return pn_float(log(pn_num(a))); }\n"); pn_add(_l1864, _r1864); });
  pv_s = ({ PVal _l1865 = pv_s; PVal _r1865 = pn_str("static PVal pn_args(void) {\n"); pn_add(_l1865, _r1865); });
  pv_s = ({ PVal _l1866 = pv_s; PVal _r1866 = pn_str("  PVal out = pn_list_new();\n"); pn_add(_l1866, _r1866); });
  pv_s = ({ PVal _l1867 = pv_s; PVal _r1867 = pn_str("  for (int i = 1; i < pn_argc; i++) pn_list_push(out, pn_str(pn_argv[i]));\n"); pn_add(_l1867, _r1867); });
  pv_s = ({ PVal _l1868 = pv_s; PVal _r1868 = pn_str("  return out;\n"); pn_add(_l1868, _r1868); });
  pv_s = ({ PVal _l1869 = pv_s; PVal _r1869 = pn_str("}\n"); pn_add(_l1869, _r1869); });
  pv_s = ({ PVal _l1870 = pv_s; PVal _r1870 = pn_str("static PVal pn_now(void) {\n"); pn_add(_l1870, _r1870); });
  pv_s = ({ PVal _l1871 = pv_s; PVal _r1871 = pn_str("  struct timespec ts; clock_gettime(CLOCK_REALTIME, &ts);\n"); pn_add(_l1871, _r1871); });
  pv_s = ({ PVal _l1872 = pv_s; PVal _r1872 = pn_str("  return pn_float((double)ts.tv_sec + (double)ts.tv_nsec / 1e9);\n"); pn_add(_l1872, _r1872); });
  pv_s = ({ PVal _l1873 = pv_s; PVal _r1873 = pn_str("}\n"); pn_add(_l1873, _r1873); });
  pv_s = ({ PVal _l1874 = pv_s; PVal _r1874 = pn_str("static PVal pn_exit(PVal code) { fflush(stdout); fflush(stderr); exit((int)code.u.i); return pn_null(); }\n"); pn_add(_l1874, _r1874); });
  pv_s = ({ PVal _l1875 = pv_s; PVal _r1875 = pn_str("static PVal pn_iter_keys(PVal v) {\n"); pn_add(_l1875, _r1875); });
  pv_s = ({ PVal _l1876 = pv_s; PVal _r1876 = pn_str("  if (v.tag == PN_LIST) return v;\n"); pn_add(_l1876, _r1876); });
  pv_s = ({ PVal _l1877 = pv_s; PVal _r1877 = pn_str("  if (v.tag == PN_DICT) { PVal l = pn_list_new(); for (int64_t i = 0; i < v.u.d->len; i++) pn_list_push(l, v.u.d->keys[i]); return l; }\n"); pn_add(_l1877, _r1877); });
  pv_s = ({ PVal _l1878 = pv_s; PVal _r1878 = pn_str("  if (v.tag == PN_STR) { PVal l = pn_list_new(); int64_t n = (int64_t)pn_utf8_len(v.u.s->data, v.u.s->len); for (int64_t i = 0; i < n; i++) pn_list_push(l, pn_get(v, pn_int(i))); return l; }\n"); pn_add(_l1878, _r1878); });
  pv_s = ({ PVal _l1879 = pv_s; PVal _r1879 = pn_str("  pn_die(\"value is not iterable\"); return pn_list_new();\n"); pn_add(_l1879, _r1879); });
  pv_s = ({ PVal _l1880 = pv_s; PVal _r1880 = pn_str("}\n\n"); pn_add(_l1880, _r1880); });
  { PVal _rv = pv_s; return _rv; }
  return pn_null();
}

static PVal pf_c_str_escape(PVal pv_text) {
  PVal pv_raw = pn_utf8_bytes(pv_text);
  PVal pv_out = pn_str("");
  PVal pv_i = pn_int(0LL);
  PVal pv_n = pn_len(pv_raw);
  while (pn_truthy(({ PVal _l1881 = pv_i; PVal _r1881 = pv_n; pn_bool(pn_cmp(_l1881, _r1881) < 0); }))) {
    PVal pv_b = pn_get(pv_raw, pv_i);
    if (pn_truthy(({ PVal _l1882 = pv_b; PVal _r1882 = pn_int(92LL); pn_bool(pn_eq(_l1882, _r1882)); }))) {
      pv_out = ({ PVal _l1883 = pv_out; PVal _r1883 = pn_str("\\\\"); pn_add(_l1883, _r1883); });
    } else {
      if (pn_truthy(({ PVal _l1884 = pv_b; PVal _r1884 = pn_int(34LL); pn_bool(pn_eq(_l1884, _r1884)); }))) {
        pv_out = ({ PVal _l1885 = pv_out; PVal _r1885 = pn_str("\\\""); pn_add(_l1885, _r1885); });
      } else {
        if (pn_truthy(({ PVal _l1886 = pv_b; PVal _r1886 = pn_int(10LL); pn_bool(pn_eq(_l1886, _r1886)); }))) {
          pv_out = ({ PVal _l1887 = pv_out; PVal _r1887 = pn_str("\\n"); pn_add(_l1887, _r1887); });
        } else {
          if (pn_truthy(({ PVal _l1888 = pv_b; PVal _r1888 = pn_int(13LL); pn_bool(pn_eq(_l1888, _r1888)); }))) {
            pv_out = ({ PVal _l1889 = pv_out; PVal _r1889 = pn_str("\\r"); pn_add(_l1889, _r1889); });
          } else {
            if (pn_truthy(({ PVal _l1890 = pv_b; PVal _r1890 = pn_int(9LL); pn_bool(pn_eq(_l1890, _r1890)); }))) {
              pv_out = ({ PVal _l1891 = pv_out; PVal _r1891 = pn_str("\\t"); pn_add(_l1891, _r1891); });
            } else {
              if (pn_truthy(({ PVal _l1892 = pv_b; PVal _r1892 = pn_int(0LL); pn_bool(pn_eq(_l1892, _r1892)); }))) {
                pv_out = ({ PVal _l1893 = pv_out; PVal _r1893 = pn_str("\\0"); pn_add(_l1893, _r1893); });
              } else {
                if (pn_truthy(({ PVal _a1894 = ({ PVal _l1895 = pv_b; PVal _r1895 = pn_int(32LL); pn_bool(pn_cmp(_l1895, _r1895) >= 0); }); pn_truthy(_a1894) ? (({ PVal _l1896 = pv_b; PVal _r1896 = pn_int(126LL); pn_bool(pn_cmp(_l1896, _r1896) <= 0); })) : _a1894; }))) {
                  pv_out = ({ PVal _l1897 = pv_out; PVal _r1897 = pn_chr(pv_b); pn_add(_l1897, _r1897); });
                } else {
                  PVal pv_hex = pn_str("0123456789abcdef");
                  pv_out = ({ PVal _l1898 = ({ PVal _l1899 = ({ PVal _l1900 = pv_out; PVal _r1900 = pn_str("\\x"); pn_add(_l1900, _r1900); }); PVal _r1899 = pn_get(pv_hex, ({ PVal _l1901 = pv_b; PVal _r1901 = pn_int(16LL); pn_fdiv(_l1901, _r1901); })); pn_add(_l1899, _r1899); }); PVal _r1898 = pn_get(pv_hex, ({ PVal _l1902 = pv_b; PVal _r1902 = pn_int(16LL); pn_mod(_l1902, _r1902); })); pn_add(_l1898, _r1898); });
                }
              }
            }
          }
        }
      }
    }
    pv_i = ({ PVal _l1903 = pv_i; PVal _r1903 = pn_int(1LL); pn_add(_l1903, _r1903); });
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_c_var(PVal pv_name) {
  { PVal _rv = ({ PVal _l1904 = pn_str("pv_"); PVal _r1904 = pv_name; pn_add(_l1904, _r1904); }); return _rv; }
  return pn_null();
}

static PVal pf_c_fn(PVal pv_name) {
  { PVal _rv = ({ PVal _l1905 = pn_str("pf_"); PVal _r1905 = pv_name; pn_add(_l1905, _r1905); }); return _rv; }
  return pn_null();
}

static PVal pf_next_tmp(PVal pv_state) {
  PVal pv_id = pn_get(pv_state, pn_str("tmp"));
  pn_set(pv_state, pn_str("tmp"), ({ PVal _l1906 = pv_id; PVal _r1906 = pn_int(1LL); pn_add(_l1906, _r1906); }));
  { PVal _rv = pn_to_str(pv_id); return _rv; }
  return pn_null();
}

static PVal pf_dirname_simple(PVal pv_path) {
  PVal pv_parts = pn_split(pv_path, pn_str("/"));
  if (pn_truthy(({ PVal _l1907 = pn_len(pv_parts); PVal _r1907 = pn_int(1LL); pn_bool(pn_cmp(_l1907, _r1907) <= 0); }))) {
    { PVal _rv = pn_str("."); return _rv; }
  }
  (void)(pn_list_pop(pv_parts));
  PVal pv_joined = pn_join(pv_parts, pn_str("/"));
  if (pn_truthy(({ PVal _l1908 = pn_len(pv_joined); PVal _r1908 = pn_int(0LL); pn_bool(pn_eq(_l1908, _r1908)); }))) {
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
  while (pn_truthy(({ PVal _l1909 = pv_i; PVal _r1909 = pn_len(pv_parts); pn_bool(pn_cmp(_l1909, _r1909) < 0); }))) {
    PVal pv_p = pn_get(pv_parts, pv_i);
    if (pn_truthy(({ PVal _o1910 = ({ PVal _l1911 = pv_p; PVal _r1911 = pn_str(""); pn_bool(pn_eq(_l1911, _r1911)); }); pn_truthy(_o1910) ? _o1910 : (({ PVal _l1912 = pv_p; PVal _r1912 = pn_str("."); pn_bool(pn_eq(_l1912, _r1912)); })); }))) {
      pv_i = ({ PVal _l1913 = pv_i; PVal _r1913 = pn_int(1LL); pn_add(_l1913, _r1913); });
      continue;
    }
    if (pn_truthy(({ PVal _l1914 = pv_p; PVal _r1914 = pn_str(".."); pn_bool(pn_eq(_l1914, _r1914)); }))) {
      if (pn_truthy(({ PVal _a1915 = ({ PVal _l1916 = pn_len(pv_stack); PVal _r1916 = pn_int(0LL); pn_bool(pn_cmp(_l1916, _r1916) > 0); }); pn_truthy(_a1915) ? (({ PVal _l1917 = pn_get(pv_stack, ({ PVal _l1918 = pn_len(pv_stack); PVal _r1918 = pn_int(1LL); pn_sub(_l1918, _r1918); })); PVal _r1917 = pn_str(".."); pn_bool(!pn_eq(_l1917, _r1917)); })) : _a1915; }))) {
        (void)(pn_list_pop(pv_stack));
      } else {
        if (pn_truthy(pn_bool(!pn_truthy(pv_absolute)))) {
          (void)(pn_list_push(pv_stack, pn_str("..")));
        }
      }
    } else {
      (void)(pn_list_push(pv_stack, pv_p));
    }
    pv_i = ({ PVal _l1919 = pv_i; PVal _r1919 = pn_int(1LL); pn_add(_l1919, _r1919); });
  }
  PVal pv_out = pn_join(pv_stack, pn_str("/"));
  if (pn_truthy(pv_absolute)) {
    { PVal _rv = ({ PVal _l1920 = pn_str("/"); PVal _r1920 = pv_out; pn_add(_l1920, _r1920); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1921 = pn_len(pv_out); PVal _r1921 = pn_int(0LL); pn_bool(pn_eq(_l1921, _r1921)); }))) {
    { PVal _rv = pn_str("."); return _rv; }
  }
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_resolve_module(PVal pv_base_file, PVal pv_imp_path) {
  PVal pv_target = pv_imp_path;
  if (pn_truthy(pn_bool(!pn_truthy(pn_starts_with(pv_target, pn_str("/")))))) {
    pv_target = ({ PVal _l1922 = ({ PVal _l1923 = pf_dirname_simple(pv_base_file); PVal _r1923 = pn_str("/"); pn_add(_l1923, _r1923); }); PVal _r1922 = pv_target; pn_add(_l1922, _r1922); });
  }
  if (pn_truthy(pn_bool(!pn_truthy(pn_ends_with(pv_target, pn_str(".pn")))))) {
    pv_target = ({ PVal _l1924 = pv_target; PVal _r1924 = pn_str(".pn"); pn_add(_l1924, _r1924); });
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
    (void)(pn_print((PVal[]){({ PVal _l1925 = pn_str("error: imported module not found: "); PVal _r1925 = pv_norm; pn_add(_l1925, _r1925); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  PVal pv_src = pn_read_file(pv_norm);
  PVal pv_ctx = pf_make_context(pv_norm, pv_src);
  PVal pv_toks = pf_tokenize(pv_ctx);
  PVal pv_prog = pf_parse(pv_ctx, pv_toks);
  if (pn_truthy(({ PVal _l1926 = pn_get(pv_ctx, pn_str("errors")); PVal _r1926 = pn_int(0LL); pn_bool(pn_cmp(_l1926, _r1926) > 0); }))) {
    (void)(pn_print((PVal[]){pf_format_human(pv_ctx)}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  PVal pv_stmts = pn_get(pv_prog, pn_str("stmts"));
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1927 = pv_i; PVal _r1927 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1927, _r1927) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _a1928 = ({ PVal _a1929 = ({ PVal _l1930 = pn_get(pv_s, pn_str("k")); PVal _r1930 = pn_str("Import"); pn_bool(pn_eq(_l1930, _r1930)); }); pn_truthy(_a1929) ? (pn_dict_has(pv_s, pn_str("path"))) : _a1929; }); pn_truthy(_a1928) ? (({ PVal _l1931 = pn_len(pn_get(pv_s, pn_str("path"))); PVal _r1931 = pn_int(0LL); pn_bool(pn_cmp(_l1931, _r1931) > 0); })) : _a1928; }))) {
      PVal pv_dep = pf_resolve_module(pv_norm, pn_get(pv_s, pn_str("path")));
      (void)(pf_collect_modules(pv_dep, pv_visited, pv_fn_nodes, pv_main_stmts, pn_bool(0)));
    }
    pv_i = ({ PVal _l1932 = pv_i; PVal _r1932 = pn_int(1LL); pn_add(_l1932, _r1932); });
  }
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l1933 = pv_i; PVal _r1933 = pn_len(pv_stmts); pn_bool(pn_cmp(_l1933, _r1933) < 0); }))) {
    PVal pv_s = pn_get(pv_stmts, pv_i);
    if (pn_truthy(({ PVal _l1934 = pn_get(pv_s, pn_str("k")); PVal _r1934 = pn_str("Fn"); pn_bool(pn_eq(_l1934, _r1934)); }))) {
      (void)(pn_list_push(pv_fn_nodes, pv_s));
    } else {
      if (pn_truthy(({ PVal _a1935 = ({ PVal _a1936 = pv_is_entry; pn_truthy(_a1936) ? (({ PVal _l1937 = pn_get(pv_s, pn_str("k")); PVal _r1937 = pn_str("Import"); pn_bool(!pn_eq(_l1937, _r1937)); })) : _a1936; }); pn_truthy(_a1935) ? (({ PVal _l1938 = pn_get(pv_s, pn_str("k")); PVal _r1938 = pn_str("Struct"); pn_bool(!pn_eq(_l1938, _r1938)); })) : _a1935; }))) {
        (void)(pn_list_push(pv_main_stmts, pv_s));
      } else {
        if (pn_truthy(({ PVal _a1939 = pn_bool(!pn_truthy(pv_is_entry)); pn_truthy(_a1939) ? (({ PVal _l1940 = pn_get(pv_s, pn_str("k")); PVal _r1940 = pn_str("Let"); pn_bool(pn_eq(_l1940, _r1940)); })) : _a1939; }))) {
          (void)(pn_list_push(pv_main_stmts, pv_s));
        }
      }
    }
    pv_i = ({ PVal _l1941 = pv_i; PVal _r1941 = pn_int(1LL); pn_add(_l1941, _r1941); });
  }
  return pn_null();
}

static PVal pf_emit_full_expr(PVal pv_state, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _l1942 = pv_k; PVal _r1942 = pn_str("Null"); pn_bool(pn_eq(_l1942, _r1942)); }))) {
    { PVal _rv = pn_str("pn_null()"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1943 = pv_k; PVal _r1943 = pn_str("Bool"); pn_bool(pn_eq(_l1943, _r1943)); }))) {
    if (pn_truthy(pn_get(pv_e, pn_str("v")))) {
      { PVal _rv = pn_str("pn_bool(1)"); return _rv; }
    }
    { PVal _rv = pn_str("pn_bool(0)"); return _rv; }
  }
  if (pn_truthy(({ PVal _l1944 = pv_k; PVal _r1944 = pn_str("Int"); pn_bool(pn_eq(_l1944, _r1944)); }))) {
    { PVal _rv = ({ PVal _l1945 = ({ PVal _l1946 = pn_str("pn_int("); PVal _r1946 = pn_to_str(pn_get(pv_e, pn_str("v"))); pn_add(_l1946, _r1946); }); PVal _r1945 = pn_str("LL)"); pn_add(_l1945, _r1945); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1947 = pv_k; PVal _r1947 = pn_str("Float"); pn_bool(pn_eq(_l1947, _r1947)); }))) {
    { PVal _rv = ({ PVal _l1948 = ({ PVal _l1949 = pn_str("pn_float("); PVal _r1949 = pn_to_str(pn_get(pv_e, pn_str("v"))); pn_add(_l1949, _r1949); }); PVal _r1948 = pn_str(")"); pn_add(_l1948, _r1948); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1950 = pv_k; PVal _r1950 = pn_str("Str"); pn_bool(pn_eq(_l1950, _r1950)); }))) {
    { PVal _rv = ({ PVal _l1951 = ({ PVal _l1952 = pn_str("pn_str(\""); PVal _r1952 = pf_c_str_escape(pn_get(pv_e, pn_str("v"))); pn_add(_l1952, _r1952); }); PVal _r1951 = pn_str("\")"); pn_add(_l1951, _r1951); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1953 = pv_k; PVal _r1953 = pn_str("Ident"); pn_bool(pn_eq(_l1953, _r1953)); }))) {
    { PVal _rv = pf_c_var(pn_get(pv_e, pn_str("name"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l1954 = pv_k; PVal _r1954 = pn_str("Array"); pn_bool(pn_eq(_l1954, _r1954)); }))) {
    PVal pv_items = pn_get(pv_e, pn_str("items"));
    if (pn_truthy(({ PVal _l1955 = pn_len(pv_items); PVal _r1955 = pn_int(0LL); pn_bool(pn_eq(_l1955, _r1955)); }))) {
      { PVal _rv = pn_str("pn_list_new()"); return _rv; }
    }
    PVal pv_t = pf_next_tmp(pv_state);
    PVal pv_s = ({ PVal _l1956 = ({ PVal _l1957 = pn_str("({ PVal _l"); PVal _r1957 = pv_t; pn_add(_l1957, _r1957); }); PVal _r1956 = pn_str(" = pn_list_new(); "); pn_add(_l1956, _r1956); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1958 = pv_i; PVal _r1958 = pn_len(pv_items); pn_bool(pn_cmp(_l1958, _r1958) < 0); }))) {
      pv_s = ({ PVal _l1959 = ({ PVal _l1960 = ({ PVal _l1961 = ({ PVal _l1962 = ({ PVal _l1963 = pv_s; PVal _r1963 = pn_str("pn_list_push(_l"); pn_add(_l1963, _r1963); }); PVal _r1962 = pv_t; pn_add(_l1962, _r1962); }); PVal _r1961 = pn_str(", "); pn_add(_l1961, _r1961); }); PVal _r1960 = pf_emit_full_expr(pv_state, pn_get(pv_items, pv_i)); pn_add(_l1960, _r1960); }); PVal _r1959 = pn_str("); "); pn_add(_l1959, _r1959); });
      pv_i = ({ PVal _l1964 = pv_i; PVal _r1964 = pn_int(1LL); pn_add(_l1964, _r1964); });
    }
    { PVal _rv = ({ PVal _l1965 = ({ PVal _l1966 = ({ PVal _l1967 = pv_s; PVal _r1967 = pn_str("_l"); pn_add(_l1967, _r1967); }); PVal _r1966 = pv_t; pn_add(_l1966, _r1966); }); PVal _r1965 = pn_str("; })"); pn_add(_l1965, _r1965); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1968 = pv_k; PVal _r1968 = pn_str("Dict"); pn_bool(pn_eq(_l1968, _r1968)); }))) {
    PVal pv_entries = pn_get(pv_e, pn_str("entries"));
    if (pn_truthy(({ PVal _l1969 = pn_len(pv_entries); PVal _r1969 = pn_int(0LL); pn_bool(pn_eq(_l1969, _r1969)); }))) {
      { PVal _rv = pn_str("pn_dict_new()"); return _rv; }
    }
    PVal pv_t = pf_next_tmp(pv_state);
    PVal pv_s = ({ PVal _l1970 = ({ PVal _l1971 = pn_str("({ PVal _d"); PVal _r1971 = pv_t; pn_add(_l1971, _r1971); }); PVal _r1970 = pn_str(" = pn_dict_new(); "); pn_add(_l1970, _r1970); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l1972 = pv_i; PVal _r1972 = pn_len(pv_entries); pn_bool(pn_cmp(_l1972, _r1972) < 0); }))) {
      PVal pv_pair = pn_get(pv_entries, pv_i);
      pv_s = ({ PVal _l1973 = ({ PVal _l1974 = ({ PVal _l1975 = ({ PVal _l1976 = ({ PVal _l1977 = ({ PVal _l1978 = ({ PVal _l1979 = pv_s; PVal _r1979 = pn_str("pn_dict_set(_d"); pn_add(_l1979, _r1979); }); PVal _r1978 = pv_t; pn_add(_l1978, _r1978); }); PVal _r1977 = pn_str(", "); pn_add(_l1977, _r1977); }); PVal _r1976 = pf_emit_full_expr(pv_state, pn_get(pv_pair, pn_int(0LL))); pn_add(_l1976, _r1976); }); PVal _r1975 = pn_str(", "); pn_add(_l1975, _r1975); }); PVal _r1974 = pf_emit_full_expr(pv_state, pn_get(pv_pair, pn_int(1LL))); pn_add(_l1974, _r1974); }); PVal _r1973 = pn_str("); "); pn_add(_l1973, _r1973); });
      pv_i = ({ PVal _l1980 = pv_i; PVal _r1980 = pn_int(1LL); pn_add(_l1980, _r1980); });
    }
    { PVal _rv = ({ PVal _l1981 = ({ PVal _l1982 = ({ PVal _l1983 = pv_s; PVal _r1983 = pn_str("_d"); pn_add(_l1983, _r1983); }); PVal _r1982 = pv_t; pn_add(_l1982, _r1982); }); PVal _r1981 = pn_str("; })"); pn_add(_l1981, _r1981); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1984 = pv_k; PVal _r1984 = pn_str("Un"); pn_bool(pn_eq(_l1984, _r1984)); }))) {
    PVal pv_inner = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l1985 = pn_get(pv_e, pn_str("op")); PVal _r1985 = pn_str("not"); pn_bool(pn_eq(_l1985, _r1985)); }))) {
      { PVal _rv = ({ PVal _l1986 = ({ PVal _l1987 = pn_str("pn_bool(!pn_truthy("); PVal _r1987 = pv_inner; pn_add(_l1987, _r1987); }); PVal _r1986 = pn_str("))"); pn_add(_l1986, _r1986); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l1988 = ({ PVal _l1989 = pn_str("pn_neg("); PVal _r1989 = pv_inner; pn_add(_l1989, _r1989); }); PVal _r1988 = pn_str(")"); pn_add(_l1988, _r1988); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l1990 = pv_k; PVal _r1990 = pn_str("Bin"); pn_bool(pn_eq(_l1990, _r1990)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _l1991 = pv_op; PVal _r1991 = pn_str("and"); pn_bool(pn_eq(_l1991, _r1991)); }))) {
      PVal pv_t = pf_next_tmp(pv_state);
      PVal pv_lv = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("l")));
      PVal pv_rv = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("r")));
      { PVal _rv = ({ PVal _l1992 = ({ PVal _l1993 = ({ PVal _l1994 = ({ PVal _l1995 = ({ PVal _l1996 = ({ PVal _l1997 = ({ PVal _l1998 = ({ PVal _l1999 = ({ PVal _l2000 = ({ PVal _l2001 = pn_str("({ PVal _a"); PVal _r2001 = pv_t; pn_add(_l2001, _r2001); }); PVal _r2000 = pn_str(" = "); pn_add(_l2000, _r2000); }); PVal _r1999 = pv_lv; pn_add(_l1999, _r1999); }); PVal _r1998 = pn_str("; pn_truthy(_a"); pn_add(_l1998, _r1998); }); PVal _r1997 = pv_t; pn_add(_l1997, _r1997); }); PVal _r1996 = pn_str(") ? ("); pn_add(_l1996, _r1996); }); PVal _r1995 = pv_rv; pn_add(_l1995, _r1995); }); PVal _r1994 = pn_str(") : _a"); pn_add(_l1994, _r1994); }); PVal _r1993 = pv_t; pn_add(_l1993, _r1993); }); PVal _r1992 = pn_str("; })"); pn_add(_l1992, _r1992); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2002 = pv_op; PVal _r2002 = pn_str("or"); pn_bool(pn_eq(_l2002, _r2002)); }))) {
      PVal pv_t = pf_next_tmp(pv_state);
      PVal pv_lv = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("l")));
      PVal pv_rv = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("r")));
      { PVal _rv = ({ PVal _l2003 = ({ PVal _l2004 = ({ PVal _l2005 = ({ PVal _l2006 = ({ PVal _l2007 = ({ PVal _l2008 = ({ PVal _l2009 = ({ PVal _l2010 = ({ PVal _l2011 = ({ PVal _l2012 = pn_str("({ PVal _o"); PVal _r2012 = pv_t; pn_add(_l2012, _r2012); }); PVal _r2011 = pn_str(" = "); pn_add(_l2011, _r2011); }); PVal _r2010 = pv_lv; pn_add(_l2010, _r2010); }); PVal _r2009 = pn_str("; pn_truthy(_o"); pn_add(_l2009, _r2009); }); PVal _r2008 = pv_t; pn_add(_l2008, _r2008); }); PVal _r2007 = pn_str(") ? _o"); pn_add(_l2007, _r2007); }); PVal _r2006 = pv_t; pn_add(_l2006, _r2006); }); PVal _r2005 = pn_str(" : ("); pn_add(_l2005, _r2005); }); PVal _r2004 = pv_rv; pn_add(_l2004, _r2004); }); PVal _r2003 = pn_str("); })"); pn_add(_l2003, _r2003); }); return _rv; }
    }
    PVal pv_t = pf_next_tmp(pv_state);
    PVal pv_lc = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("l")));
    PVal pv_rc = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("r")));
    PVal pv_wrap = ({ PVal _l2013 = ({ PVal _l2014 = ({ PVal _l2015 = ({ PVal _l2016 = ({ PVal _l2017 = ({ PVal _l2018 = ({ PVal _l2019 = ({ PVal _l2020 = pn_str("({ PVal _l"); PVal _r2020 = pv_t; pn_add(_l2020, _r2020); }); PVal _r2019 = pn_str(" = "); pn_add(_l2019, _r2019); }); PVal _r2018 = pv_lc; pn_add(_l2018, _r2018); }); PVal _r2017 = pn_str("; PVal _r"); pn_add(_l2017, _r2017); }); PVal _r2016 = pv_t; pn_add(_l2016, _r2016); }); PVal _r2015 = pn_str(" = "); pn_add(_l2015, _r2015); }); PVal _r2014 = pv_rc; pn_add(_l2014, _r2014); }); PVal _r2013 = pn_str("; "); pn_add(_l2013, _r2013); });
    PVal pv_lv = ({ PVal _l2021 = pn_str("_l"); PVal _r2021 = pv_t; pn_add(_l2021, _r2021); });
    PVal pv_rv = ({ PVal _l2022 = pn_str("_r"); PVal _r2022 = pv_t; pn_add(_l2022, _r2022); });
    if (pn_truthy(({ PVal _l2023 = pv_op; PVal _r2023 = pn_str("+"); pn_bool(pn_eq(_l2023, _r2023)); }))) {
      { PVal _rv = ({ PVal _l2024 = ({ PVal _l2025 = ({ PVal _l2026 = ({ PVal _l2027 = ({ PVal _l2028 = pv_wrap; PVal _r2028 = pn_str("pn_add("); pn_add(_l2028, _r2028); }); PVal _r2027 = pv_lv; pn_add(_l2027, _r2027); }); PVal _r2026 = pn_str(", "); pn_add(_l2026, _r2026); }); PVal _r2025 = pv_rv; pn_add(_l2025, _r2025); }); PVal _r2024 = pn_str("); })"); pn_add(_l2024, _r2024); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2029 = pv_op; PVal _r2029 = pn_str("-"); pn_bool(pn_eq(_l2029, _r2029)); }))) {
      { PVal _rv = ({ PVal _l2030 = ({ PVal _l2031 = ({ PVal _l2032 = ({ PVal _l2033 = ({ PVal _l2034 = pv_wrap; PVal _r2034 = pn_str("pn_sub("); pn_add(_l2034, _r2034); }); PVal _r2033 = pv_lv; pn_add(_l2033, _r2033); }); PVal _r2032 = pn_str(", "); pn_add(_l2032, _r2032); }); PVal _r2031 = pv_rv; pn_add(_l2031, _r2031); }); PVal _r2030 = pn_str("); })"); pn_add(_l2030, _r2030); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2035 = pv_op; PVal _r2035 = pn_str("*"); pn_bool(pn_eq(_l2035, _r2035)); }))) {
      { PVal _rv = ({ PVal _l2036 = ({ PVal _l2037 = ({ PVal _l2038 = ({ PVal _l2039 = ({ PVal _l2040 = pv_wrap; PVal _r2040 = pn_str("pn_mul("); pn_add(_l2040, _r2040); }); PVal _r2039 = pv_lv; pn_add(_l2039, _r2039); }); PVal _r2038 = pn_str(", "); pn_add(_l2038, _r2038); }); PVal _r2037 = pv_rv; pn_add(_l2037, _r2037); }); PVal _r2036 = pn_str("); })"); pn_add(_l2036, _r2036); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2041 = pv_op; PVal _r2041 = pn_str("/"); pn_bool(pn_eq(_l2041, _r2041)); }))) {
      { PVal _rv = ({ PVal _l2042 = ({ PVal _l2043 = ({ PVal _l2044 = ({ PVal _l2045 = ({ PVal _l2046 = pv_wrap; PVal _r2046 = pn_str("pn_div("); pn_add(_l2046, _r2046); }); PVal _r2045 = pv_lv; pn_add(_l2045, _r2045); }); PVal _r2044 = pn_str(", "); pn_add(_l2044, _r2044); }); PVal _r2043 = pv_rv; pn_add(_l2043, _r2043); }); PVal _r2042 = pn_str("); })"); pn_add(_l2042, _r2042); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2047 = pv_op; PVal _r2047 = pn_str("div"); pn_bool(pn_eq(_l2047, _r2047)); }))) {
      { PVal _rv = ({ PVal _l2048 = ({ PVal _l2049 = ({ PVal _l2050 = ({ PVal _l2051 = ({ PVal _l2052 = pv_wrap; PVal _r2052 = pn_str("pn_fdiv("); pn_add(_l2052, _r2052); }); PVal _r2051 = pv_lv; pn_add(_l2051, _r2051); }); PVal _r2050 = pn_str(", "); pn_add(_l2050, _r2050); }); PVal _r2049 = pv_rv; pn_add(_l2049, _r2049); }); PVal _r2048 = pn_str("); })"); pn_add(_l2048, _r2048); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2053 = pv_op; PVal _r2053 = pn_str("%"); pn_bool(pn_eq(_l2053, _r2053)); }))) {
      { PVal _rv = ({ PVal _l2054 = ({ PVal _l2055 = ({ PVal _l2056 = ({ PVal _l2057 = ({ PVal _l2058 = pv_wrap; PVal _r2058 = pn_str("pn_mod("); pn_add(_l2058, _r2058); }); PVal _r2057 = pv_lv; pn_add(_l2057, _r2057); }); PVal _r2056 = pn_str(", "); pn_add(_l2056, _r2056); }); PVal _r2055 = pv_rv; pn_add(_l2055, _r2055); }); PVal _r2054 = pn_str("); })"); pn_add(_l2054, _r2054); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2059 = pv_op; PVal _r2059 = pn_str("=="); pn_bool(pn_eq(_l2059, _r2059)); }))) {
      { PVal _rv = ({ PVal _l2060 = ({ PVal _l2061 = ({ PVal _l2062 = ({ PVal _l2063 = ({ PVal _l2064 = pv_wrap; PVal _r2064 = pn_str("pn_bool(pn_eq("); pn_add(_l2064, _r2064); }); PVal _r2063 = pv_lv; pn_add(_l2063, _r2063); }); PVal _r2062 = pn_str(", "); pn_add(_l2062, _r2062); }); PVal _r2061 = pv_rv; pn_add(_l2061, _r2061); }); PVal _r2060 = pn_str(")); })"); pn_add(_l2060, _r2060); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2065 = pv_op; PVal _r2065 = pn_str("!="); pn_bool(pn_eq(_l2065, _r2065)); }))) {
      { PVal _rv = ({ PVal _l2066 = ({ PVal _l2067 = ({ PVal _l2068 = ({ PVal _l2069 = ({ PVal _l2070 = pv_wrap; PVal _r2070 = pn_str("pn_bool(!pn_eq("); pn_add(_l2070, _r2070); }); PVal _r2069 = pv_lv; pn_add(_l2069, _r2069); }); PVal _r2068 = pn_str(", "); pn_add(_l2068, _r2068); }); PVal _r2067 = pv_rv; pn_add(_l2067, _r2067); }); PVal _r2066 = pn_str(")); })"); pn_add(_l2066, _r2066); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2071 = pv_op; PVal _r2071 = pn_str("<"); pn_bool(pn_eq(_l2071, _r2071)); }))) {
      { PVal _rv = ({ PVal _l2072 = ({ PVal _l2073 = ({ PVal _l2074 = ({ PVal _l2075 = ({ PVal _l2076 = pv_wrap; PVal _r2076 = pn_str("pn_bool(pn_cmp("); pn_add(_l2076, _r2076); }); PVal _r2075 = pv_lv; pn_add(_l2075, _r2075); }); PVal _r2074 = pn_str(", "); pn_add(_l2074, _r2074); }); PVal _r2073 = pv_rv; pn_add(_l2073, _r2073); }); PVal _r2072 = pn_str(") < 0); })"); pn_add(_l2072, _r2072); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2077 = pv_op; PVal _r2077 = pn_str("<="); pn_bool(pn_eq(_l2077, _r2077)); }))) {
      { PVal _rv = ({ PVal _l2078 = ({ PVal _l2079 = ({ PVal _l2080 = ({ PVal _l2081 = ({ PVal _l2082 = pv_wrap; PVal _r2082 = pn_str("pn_bool(pn_cmp("); pn_add(_l2082, _r2082); }); PVal _r2081 = pv_lv; pn_add(_l2081, _r2081); }); PVal _r2080 = pn_str(", "); pn_add(_l2080, _r2080); }); PVal _r2079 = pv_rv; pn_add(_l2079, _r2079); }); PVal _r2078 = pn_str(") <= 0); })"); pn_add(_l2078, _r2078); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2083 = pv_op; PVal _r2083 = pn_str(">"); pn_bool(pn_eq(_l2083, _r2083)); }))) {
      { PVal _rv = ({ PVal _l2084 = ({ PVal _l2085 = ({ PVal _l2086 = ({ PVal _l2087 = ({ PVal _l2088 = pv_wrap; PVal _r2088 = pn_str("pn_bool(pn_cmp("); pn_add(_l2088, _r2088); }); PVal _r2087 = pv_lv; pn_add(_l2087, _r2087); }); PVal _r2086 = pn_str(", "); pn_add(_l2086, _r2086); }); PVal _r2085 = pv_rv; pn_add(_l2085, _r2085); }); PVal _r2084 = pn_str(") > 0); })"); pn_add(_l2084, _r2084); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2089 = pv_op; PVal _r2089 = pn_str(">="); pn_bool(pn_eq(_l2089, _r2089)); }))) {
      { PVal _rv = ({ PVal _l2090 = ({ PVal _l2091 = ({ PVal _l2092 = ({ PVal _l2093 = ({ PVal _l2094 = pv_wrap; PVal _r2094 = pn_str("pn_bool(pn_cmp("); pn_add(_l2094, _r2094); }); PVal _r2093 = pv_lv; pn_add(_l2093, _r2093); }); PVal _r2092 = pn_str(", "); pn_add(_l2092, _r2092); }); PVal _r2091 = pv_rv; pn_add(_l2091, _r2091); }); PVal _r2090 = pn_str(") >= 0); })"); pn_add(_l2090, _r2090); }); return _rv; }
    }
  }
  if (pn_truthy(({ PVal _l2095 = pv_k; PVal _r2095 = pn_str("Index"); pn_bool(pn_eq(_l2095, _r2095)); }))) {
    { PVal _rv = ({ PVal _l2096 = ({ PVal _l2097 = ({ PVal _l2098 = ({ PVal _l2099 = pn_str("pn_get("); PVal _r2099 = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l2099, _r2099); }); PVal _r2098 = pn_str(", "); pn_add(_l2098, _r2098); }); PVal _r2097 = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("idx"))); pn_add(_l2097, _r2097); }); PVal _r2096 = pn_str(")"); pn_add(_l2096, _r2096); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2100 = pv_k; PVal _r2100 = pn_str("Field"); pn_bool(pn_eq(_l2100, _r2100)); }))) {
    { PVal _rv = ({ PVal _l2101 = ({ PVal _l2102 = ({ PVal _l2103 = ({ PVal _l2104 = pn_str("pn_dict_get("); PVal _r2104 = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("obj"))); pn_add(_l2104, _r2104); }); PVal _r2103 = pn_str(", pn_str(\""); pn_add(_l2103, _r2103); }); PVal _r2102 = pf_c_str_escape(pn_get(pv_e, pn_str("name"))); pn_add(_l2102, _r2102); }); PVal _r2101 = pn_str("\"))"); pn_add(_l2101, _r2101); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2105 = pv_k; PVal _r2105 = pn_str("Method"); pn_bool(pn_eq(_l2105, _r2105)); }))) {
    PVal pv_obj = pf_emit_full_expr(pv_state, pn_get(pv_e, pn_str("obj")));
    PVal pv_name = pn_get(pv_e, pn_str("name"));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    if (pn_truthy(({ PVal _l2106 = pv_name; PVal _r2106 = pn_str("push"); pn_bool(pn_eq(_l2106, _r2106)); }))) {
      { PVal _rv = ({ PVal _l2107 = ({ PVal _l2108 = ({ PVal _l2109 = ({ PVal _l2110 = pn_str("pn_list_push("); PVal _r2110 = pv_obj; pn_add(_l2110, _r2110); }); PVal _r2109 = pn_str(", "); pn_add(_l2109, _r2109); }); PVal _r2108 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2108, _r2108); }); PVal _r2107 = pn_str(")"); pn_add(_l2107, _r2107); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2111 = pv_name; PVal _r2111 = pn_str("pop"); pn_bool(pn_eq(_l2111, _r2111)); }))) {
      { PVal _rv = ({ PVal _l2112 = ({ PVal _l2113 = pn_str("pn_list_pop("); PVal _r2113 = pv_obj; pn_add(_l2113, _r2113); }); PVal _r2112 = pn_str(")"); pn_add(_l2112, _r2112); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2114 = pv_name; PVal _r2114 = pn_str("len"); pn_bool(pn_eq(_l2114, _r2114)); }))) {
      { PVal _rv = ({ PVal _l2115 = ({ PVal _l2116 = pn_str("pn_len("); PVal _r2116 = pv_obj; pn_add(_l2116, _r2116); }); PVal _r2115 = pn_str(")"); pn_add(_l2115, _r2115); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2117 = pv_name; PVal _r2117 = pn_str("has"); pn_bool(pn_eq(_l2117, _r2117)); }))) {
      { PVal _rv = ({ PVal _l2118 = ({ PVal _l2119 = ({ PVal _l2120 = ({ PVal _l2121 = pn_str("pn_dict_has("); PVal _r2121 = pv_obj; pn_add(_l2121, _r2121); }); PVal _r2120 = pn_str(", "); pn_add(_l2120, _r2120); }); PVal _r2119 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2119, _r2119); }); PVal _r2118 = pn_str(")"); pn_add(_l2118, _r2118); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2122 = pv_name; PVal _r2122 = pn_str("split"); pn_bool(pn_eq(_l2122, _r2122)); }))) {
      { PVal _rv = ({ PVal _l2123 = ({ PVal _l2124 = ({ PVal _l2125 = ({ PVal _l2126 = pn_str("pn_split("); PVal _r2126 = pv_obj; pn_add(_l2126, _r2126); }); PVal _r2125 = pn_str(", "); pn_add(_l2125, _r2125); }); PVal _r2124 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2124, _r2124); }); PVal _r2123 = pn_str(")"); pn_add(_l2123, _r2123); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2127 = pv_name; PVal _r2127 = pn_str("join"); pn_bool(pn_eq(_l2127, _r2127)); }))) {
      { PVal _rv = ({ PVal _l2128 = ({ PVal _l2129 = ({ PVal _l2130 = ({ PVal _l2131 = pn_str("pn_join("); PVal _r2131 = pv_obj; pn_add(_l2131, _r2131); }); PVal _r2130 = pn_str(", "); pn_add(_l2130, _r2130); }); PVal _r2129 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2129, _r2129); }); PVal _r2128 = pn_str(")"); pn_add(_l2128, _r2128); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2132 = pv_name; PVal _r2132 = pn_str("trim"); pn_bool(pn_eq(_l2132, _r2132)); }))) {
      { PVal _rv = ({ PVal _l2133 = ({ PVal _l2134 = pn_str("pn_trim("); PVal _r2134 = pv_obj; pn_add(_l2134, _r2134); }); PVal _r2133 = pn_str(")"); pn_add(_l2133, _r2133); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2135 = pv_name; PVal _r2135 = pn_str("lower"); pn_bool(pn_eq(_l2135, _r2135)); }))) {
      { PVal _rv = ({ PVal _l2136 = ({ PVal _l2137 = pn_str("pn_lower("); PVal _r2137 = pv_obj; pn_add(_l2137, _r2137); }); PVal _r2136 = pn_str(")"); pn_add(_l2136, _r2136); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2138 = pv_name; PVal _r2138 = pn_str("upper"); pn_bool(pn_eq(_l2138, _r2138)); }))) {
      { PVal _rv = ({ PVal _l2139 = ({ PVal _l2140 = pn_str("pn_upper("); PVal _r2140 = pv_obj; pn_add(_l2140, _r2140); }); PVal _r2139 = pn_str(")"); pn_add(_l2139, _r2139); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2141 = pv_name; PVal _r2141 = pn_str("replace"); pn_bool(pn_eq(_l2141, _r2141)); }))) {
      { PVal _rv = ({ PVal _l2142 = ({ PVal _l2143 = ({ PVal _l2144 = ({ PVal _l2145 = ({ PVal _l2146 = ({ PVal _l2147 = pn_str("pn_replace("); PVal _r2147 = pv_obj; pn_add(_l2147, _r2147); }); PVal _r2146 = pn_str(", "); pn_add(_l2146, _r2146); }); PVal _r2145 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2145, _r2145); }); PVal _r2144 = pn_str(", "); pn_add(_l2144, _r2144); }); PVal _r2143 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(1LL))); pn_add(_l2143, _r2143); }); PVal _r2142 = pn_str(")"); pn_add(_l2142, _r2142); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2148 = pv_name; PVal _r2148 = pn_str("index_of"); pn_bool(pn_eq(_l2148, _r2148)); }))) {
      { PVal _rv = ({ PVal _l2149 = ({ PVal _l2150 = ({ PVal _l2151 = ({ PVal _l2152 = pn_str("pn_index_of("); PVal _r2152 = pv_obj; pn_add(_l2152, _r2152); }); PVal _r2151 = pn_str(", "); pn_add(_l2151, _r2151); }); PVal _r2150 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2150, _r2150); }); PVal _r2149 = pn_str(")"); pn_add(_l2149, _r2149); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2153 = pv_name; PVal _r2153 = pn_str("starts_with"); pn_bool(pn_eq(_l2153, _r2153)); }))) {
      { PVal _rv = ({ PVal _l2154 = ({ PVal _l2155 = ({ PVal _l2156 = ({ PVal _l2157 = pn_str("pn_starts_with("); PVal _r2157 = pv_obj; pn_add(_l2157, _r2157); }); PVal _r2156 = pn_str(", "); pn_add(_l2156, _r2156); }); PVal _r2155 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2155, _r2155); }); PVal _r2154 = pn_str(")"); pn_add(_l2154, _r2154); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2158 = pv_name; PVal _r2158 = pn_str("ends_with"); pn_bool(pn_eq(_l2158, _r2158)); }))) {
      { PVal _rv = ({ PVal _l2159 = ({ PVal _l2160 = ({ PVal _l2161 = ({ PVal _l2162 = pn_str("pn_ends_with("); PVal _r2162 = pv_obj; pn_add(_l2162, _r2162); }); PVal _r2161 = pn_str(", "); pn_add(_l2161, _r2161); }); PVal _r2160 = pf_emit_full_expr(pv_state, pn_get(pv_args, pn_int(0LL))); pn_add(_l2160, _r2160); }); PVal _r2159 = pn_str(")"); pn_add(_l2159, _r2159); }); return _rv; }
    }
    { PVal _rv = pn_str("pn_null()"); return _rv; }
  }
  if (pn_truthy(({ PVal _l2163 = pv_k; PVal _r2163 = pn_str("Call"); pn_bool(pn_eq(_l2163, _r2163)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_args = pn_get(pv_e, pn_str("args"));
    PVal pv_ac = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2164 = pv_i; PVal _r2164 = pn_len(pv_args); pn_bool(pn_cmp(_l2164, _r2164) < 0); }))) {
      (void)(pn_list_push(pv_ac, pf_emit_full_expr(pv_state, pn_get(pv_args, pv_i))));
      pv_i = ({ PVal _l2165 = pv_i; PVal _r2165 = pn_int(1LL); pn_add(_l2165, _r2165); });
    }
    if (pn_truthy(({ PVal _l2166 = pn_get(pv_callee, pn_str("k")); PVal _r2166 = pn_str("Ident"); pn_bool(pn_eq(_l2166, _r2166)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(({ PVal _l2167 = pv_name; PVal _r2167 = pn_str("print"); pn_bool(pn_eq(_l2167, _r2167)); }))) {
        if (pn_truthy(({ PVal _l2168 = pn_len(pv_ac); PVal _r2168 = pn_int(0LL); pn_bool(pn_eq(_l2168, _r2168)); }))) {
          { PVal _rv = pn_str("pn_print(NULL, 0)"); return _rv; }
        }
        { PVal _rv = ({ PVal _l2169 = ({ PVal _l2170 = ({ PVal _l2171 = ({ PVal _l2172 = pn_str("pn_print((PVal[]){"); PVal _r2172 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2172, _r2172); }); PVal _r2171 = pn_str("}, "); pn_add(_l2171, _r2171); }); PVal _r2170 = pn_to_str(pn_len(pv_ac)); pn_add(_l2170, _r2170); }); PVal _r2169 = pn_str(")"); pn_add(_l2169, _r2169); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2173 = pv_name; PVal _r2173 = pn_str("len"); pn_bool(pn_eq(_l2173, _r2173)); }))) {
        { PVal _rv = ({ PVal _l2174 = ({ PVal _l2175 = pn_str("pn_len("); PVal _r2175 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2175, _r2175); }); PVal _r2174 = pn_str(")"); pn_add(_l2174, _r2174); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2176 = pv_name; PVal _r2176 = pn_str("str"); pn_bool(pn_eq(_l2176, _r2176)); }))) {
        { PVal _rv = ({ PVal _l2177 = ({ PVal _l2178 = pn_str("pn_to_str("); PVal _r2178 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2178, _r2178); }); PVal _r2177 = pn_str(")"); pn_add(_l2177, _r2177); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2179 = pv_name; PVal _r2179 = pn_str("int"); pn_bool(pn_eq(_l2179, _r2179)); }))) {
        { PVal _rv = ({ PVal _l2180 = ({ PVal _l2181 = pn_str("pn_to_int("); PVal _r2181 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2181, _r2181); }); PVal _r2180 = pn_str(")"); pn_add(_l2180, _r2180); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2182 = pv_name; PVal _r2182 = pn_str("float"); pn_bool(pn_eq(_l2182, _r2182)); }))) {
        { PVal _rv = ({ PVal _l2183 = ({ PVal _l2184 = pn_str("pn_to_float("); PVal _r2184 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2184, _r2184); }); PVal _r2183 = pn_str(")"); pn_add(_l2183, _r2183); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2185 = pv_name; PVal _r2185 = pn_str("bool"); pn_bool(pn_eq(_l2185, _r2185)); }))) {
        { PVal _rv = ({ PVal _l2186 = ({ PVal _l2187 = pn_str("pn_bool(pn_truthy("); PVal _r2187 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2187, _r2187); }); PVal _r2186 = pn_str("))"); pn_add(_l2186, _r2186); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2188 = pv_name; PVal _r2188 = pn_str("abs"); pn_bool(pn_eq(_l2188, _r2188)); }))) {
        { PVal _rv = ({ PVal _l2189 = ({ PVal _l2190 = pn_str("pn_abs("); PVal _r2190 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2190, _r2190); }); PVal _r2189 = pn_str(")"); pn_add(_l2189, _r2189); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2191 = pv_name; PVal _r2191 = pn_str("min"); pn_bool(pn_eq(_l2191, _r2191)); }))) {
        { PVal _rv = ({ PVal _l2192 = ({ PVal _l2193 = ({ PVal _l2194 = ({ PVal _l2195 = pn_str("pn_min((PVal[]){"); PVal _r2195 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2195, _r2195); }); PVal _r2194 = pn_str("}, "); pn_add(_l2194, _r2194); }); PVal _r2193 = pn_to_str(pn_len(pv_ac)); pn_add(_l2193, _r2193); }); PVal _r2192 = pn_str(")"); pn_add(_l2192, _r2192); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2196 = pv_name; PVal _r2196 = pn_str("max"); pn_bool(pn_eq(_l2196, _r2196)); }))) {
        { PVal _rv = ({ PVal _l2197 = ({ PVal _l2198 = ({ PVal _l2199 = ({ PVal _l2200 = pn_str("pn_max((PVal[]){"); PVal _r2200 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2200, _r2200); }); PVal _r2199 = pn_str("}, "); pn_add(_l2199, _r2199); }); PVal _r2198 = pn_to_str(pn_len(pv_ac)); pn_add(_l2198, _r2198); }); PVal _r2197 = pn_str(")"); pn_add(_l2197, _r2197); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2201 = pv_name; PVal _r2201 = pn_str("sum"); pn_bool(pn_eq(_l2201, _r2201)); }))) {
        { PVal _rv = ({ PVal _l2202 = ({ PVal _l2203 = pn_str("pn_sum("); PVal _r2203 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2203, _r2203); }); PVal _r2202 = pn_str(")"); pn_add(_l2202, _r2202); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2204 = pv_name; PVal _r2204 = pn_str("type_of"); pn_bool(pn_eq(_l2204, _r2204)); }))) {
        { PVal _rv = ({ PVal _l2205 = ({ PVal _l2206 = pn_str("pn_type_of("); PVal _r2206 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2206, _r2206); }); PVal _r2205 = pn_str(")"); pn_add(_l2205, _r2205); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2207 = pv_name; PVal _r2207 = pn_str("ord"); pn_bool(pn_eq(_l2207, _r2207)); }))) {
        { PVal _rv = ({ PVal _l2208 = ({ PVal _l2209 = pn_str("pn_ord("); PVal _r2209 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2209, _r2209); }); PVal _r2208 = pn_str(")"); pn_add(_l2208, _r2208); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2210 = pv_name; PVal _r2210 = pn_str("chr"); pn_bool(pn_eq(_l2210, _r2210)); }))) {
        { PVal _rv = ({ PVal _l2211 = ({ PVal _l2212 = pn_str("pn_chr("); PVal _r2212 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2212, _r2212); }); PVal _r2211 = pn_str(")"); pn_add(_l2211, _r2211); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2213 = pv_name; PVal _r2213 = pn_str("utf8_bytes"); pn_bool(pn_eq(_l2213, _r2213)); }))) {
        { PVal _rv = ({ PVal _l2214 = ({ PVal _l2215 = pn_str("pn_utf8_bytes("); PVal _r2215 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2215, _r2215); }); PVal _r2214 = pn_str(")"); pn_add(_l2214, _r2214); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2216 = pv_name; PVal _r2216 = pn_str("utf8_string"); pn_bool(pn_eq(_l2216, _r2216)); }))) {
        { PVal _rv = ({ PVal _l2217 = ({ PVal _l2218 = pn_str("pn_utf8_string("); PVal _r2218 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2218, _r2218); }); PVal _r2217 = pn_str(")"); pn_add(_l2217, _r2217); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2219 = pv_name; PVal _r2219 = pn_str("substring"); pn_bool(pn_eq(_l2219, _r2219)); }))) {
        { PVal _rv = ({ PVal _l2220 = ({ PVal _l2221 = ({ PVal _l2222 = ({ PVal _l2223 = ({ PVal _l2224 = ({ PVal _l2225 = pn_str("pn_substring("); PVal _r2225 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2225, _r2225); }); PVal _r2224 = pn_str(", "); pn_add(_l2224, _r2224); }); PVal _r2223 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2223, _r2223); }); PVal _r2222 = pn_str(", "); pn_add(_l2222, _r2222); }); PVal _r2221 = pn_get(pv_ac, pn_int(2LL)); pn_add(_l2221, _r2221); }); PVal _r2220 = pn_str(")"); pn_add(_l2220, _r2220); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2226 = pv_name; PVal _r2226 = pn_str("starts_with"); pn_bool(pn_eq(_l2226, _r2226)); }))) {
        { PVal _rv = ({ PVal _l2227 = ({ PVal _l2228 = ({ PVal _l2229 = ({ PVal _l2230 = pn_str("pn_starts_with("); PVal _r2230 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2230, _r2230); }); PVal _r2229 = pn_str(", "); pn_add(_l2229, _r2229); }); PVal _r2228 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2228, _r2228); }); PVal _r2227 = pn_str(")"); pn_add(_l2227, _r2227); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2231 = pv_name; PVal _r2231 = pn_str("ends_with"); pn_bool(pn_eq(_l2231, _r2231)); }))) {
        { PVal _rv = ({ PVal _l2232 = ({ PVal _l2233 = ({ PVal _l2234 = ({ PVal _l2235 = pn_str("pn_ends_with("); PVal _r2235 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2235, _r2235); }); PVal _r2234 = pn_str(", "); pn_add(_l2234, _r2234); }); PVal _r2233 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2233, _r2233); }); PVal _r2232 = pn_str(")"); pn_add(_l2232, _r2232); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2236 = pv_name; PVal _r2236 = pn_str("index_of"); pn_bool(pn_eq(_l2236, _r2236)); }))) {
        { PVal _rv = ({ PVal _l2237 = ({ PVal _l2238 = ({ PVal _l2239 = ({ PVal _l2240 = pn_str("pn_index_of("); PVal _r2240 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2240, _r2240); }); PVal _r2239 = pn_str(", "); pn_add(_l2239, _r2239); }); PVal _r2238 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2238, _r2238); }); PVal _r2237 = pn_str(")"); pn_add(_l2237, _r2237); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2241 = pv_name; PVal _r2241 = pn_str("trim"); pn_bool(pn_eq(_l2241, _r2241)); }))) {
        { PVal _rv = ({ PVal _l2242 = ({ PVal _l2243 = pn_str("pn_trim("); PVal _r2243 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2243, _r2243); }); PVal _r2242 = pn_str(")"); pn_add(_l2242, _r2242); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2244 = pv_name; PVal _r2244 = pn_str("lower"); pn_bool(pn_eq(_l2244, _r2244)); }))) {
        { PVal _rv = ({ PVal _l2245 = ({ PVal _l2246 = pn_str("pn_lower("); PVal _r2246 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2246, _r2246); }); PVal _r2245 = pn_str(")"); pn_add(_l2245, _r2245); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2247 = pv_name; PVal _r2247 = pn_str("upper"); pn_bool(pn_eq(_l2247, _r2247)); }))) {
        { PVal _rv = ({ PVal _l2248 = ({ PVal _l2249 = pn_str("pn_upper("); PVal _r2249 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2249, _r2249); }); PVal _r2248 = pn_str(")"); pn_add(_l2248, _r2248); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2250 = pv_name; PVal _r2250 = pn_str("replace"); pn_bool(pn_eq(_l2250, _r2250)); }))) {
        { PVal _rv = ({ PVal _l2251 = ({ PVal _l2252 = ({ PVal _l2253 = ({ PVal _l2254 = ({ PVal _l2255 = ({ PVal _l2256 = pn_str("pn_replace("); PVal _r2256 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2256, _r2256); }); PVal _r2255 = pn_str(", "); pn_add(_l2255, _r2255); }); PVal _r2254 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2254, _r2254); }); PVal _r2253 = pn_str(", "); pn_add(_l2253, _r2253); }); PVal _r2252 = pn_get(pv_ac, pn_int(2LL)); pn_add(_l2252, _r2252); }); PVal _r2251 = pn_str(")"); pn_add(_l2251, _r2251); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2257 = pv_name; PVal _r2257 = pn_str("split"); pn_bool(pn_eq(_l2257, _r2257)); }))) {
        { PVal _rv = ({ PVal _l2258 = ({ PVal _l2259 = ({ PVal _l2260 = ({ PVal _l2261 = pn_str("pn_split("); PVal _r2261 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2261, _r2261); }); PVal _r2260 = pn_str(", "); pn_add(_l2260, _r2260); }); PVal _r2259 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2259, _r2259); }); PVal _r2258 = pn_str(")"); pn_add(_l2258, _r2258); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2262 = pv_name; PVal _r2262 = pn_str("join"); pn_bool(pn_eq(_l2262, _r2262)); }))) {
        { PVal _rv = ({ PVal _l2263 = ({ PVal _l2264 = ({ PVal _l2265 = ({ PVal _l2266 = pn_str("pn_join("); PVal _r2266 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2266, _r2266); }); PVal _r2265 = pn_str(", "); pn_add(_l2265, _r2265); }); PVal _r2264 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2264, _r2264); }); PVal _r2263 = pn_str(")"); pn_add(_l2263, _r2263); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2267 = pv_name; PVal _r2267 = pn_str("range"); pn_bool(pn_eq(_l2267, _r2267)); }))) {
        { PVal _rv = ({ PVal _l2268 = ({ PVal _l2269 = ({ PVal _l2270 = ({ PVal _l2271 = pn_str("pn_range((PVal[]){"); PVal _r2271 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2271, _r2271); }); PVal _r2270 = pn_str("}, "); pn_add(_l2270, _r2270); }); PVal _r2269 = pn_to_str(pn_len(pv_ac)); pn_add(_l2269, _r2269); }); PVal _r2268 = pn_str(")"); pn_add(_l2268, _r2268); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2272 = pv_name; PVal _r2272 = pn_str("read_file"); pn_bool(pn_eq(_l2272, _r2272)); }))) {
        { PVal _rv = ({ PVal _l2273 = ({ PVal _l2274 = pn_str("pn_read_file("); PVal _r2274 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2274, _r2274); }); PVal _r2273 = pn_str(")"); pn_add(_l2273, _r2273); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2275 = pv_name; PVal _r2275 = pn_str("write_file"); pn_bool(pn_eq(_l2275, _r2275)); }))) {
        { PVal _rv = ({ PVal _l2276 = ({ PVal _l2277 = ({ PVal _l2278 = ({ PVal _l2279 = pn_str("pn_write_file("); PVal _r2279 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2279, _r2279); }); PVal _r2278 = pn_str(", "); pn_add(_l2278, _r2278); }); PVal _r2277 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2277, _r2277); }); PVal _r2276 = pn_str(")"); pn_add(_l2276, _r2276); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2280 = pv_name; PVal _r2280 = pn_str("append_file"); pn_bool(pn_eq(_l2280, _r2280)); }))) {
        { PVal _rv = ({ PVal _l2281 = ({ PVal _l2282 = ({ PVal _l2283 = ({ PVal _l2284 = pn_str("pn_append_file("); PVal _r2284 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2284, _r2284); }); PVal _r2283 = pn_str(", "); pn_add(_l2283, _r2283); }); PVal _r2282 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2282, _r2282); }); PVal _r2281 = pn_str(")"); pn_add(_l2281, _r2281); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2285 = pv_name; PVal _r2285 = pn_str("read_bytes"); pn_bool(pn_eq(_l2285, _r2285)); }))) {
        { PVal _rv = ({ PVal _l2286 = ({ PVal _l2287 = pn_str("pn_read_bytes("); PVal _r2287 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2287, _r2287); }); PVal _r2286 = pn_str(")"); pn_add(_l2286, _r2286); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2288 = pv_name; PVal _r2288 = pn_str("write_bytes"); pn_bool(pn_eq(_l2288, _r2288)); }))) {
        { PVal _rv = ({ PVal _l2289 = ({ PVal _l2290 = ({ PVal _l2291 = ({ PVal _l2292 = pn_str("pn_write_bytes("); PVal _r2292 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2292, _r2292); }); PVal _r2291 = pn_str(", "); pn_add(_l2291, _r2291); }); PVal _r2290 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2290, _r2290); }); PVal _r2289 = pn_str(")"); pn_add(_l2289, _r2289); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2293 = pv_name; PVal _r2293 = pn_str("list_dir"); pn_bool(pn_eq(_l2293, _r2293)); }))) {
        { PVal _rv = ({ PVal _l2294 = ({ PVal _l2295 = pn_str("pn_list_dir("); PVal _r2295 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2295, _r2295); }); PVal _r2294 = pn_str(")"); pn_add(_l2294, _r2294); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2296 = pv_name; PVal _r2296 = pn_str("make_dir"); pn_bool(pn_eq(_l2296, _r2296)); }))) {
        { PVal _rv = ({ PVal _l2297 = ({ PVal _l2298 = pn_str("pn_make_dir("); PVal _r2298 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2298, _r2298); }); PVal _r2297 = pn_str(")"); pn_add(_l2297, _r2297); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2299 = pv_name; PVal _r2299 = pn_str("getenv"); pn_bool(pn_eq(_l2299, _r2299)); }))) {
        { PVal _rv = ({ PVal _l2300 = ({ PVal _l2301 = pn_str("pn_getenv("); PVal _r2301 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2301, _r2301); }); PVal _r2300 = pn_str(")"); pn_add(_l2300, _r2300); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2302 = pv_name; PVal _r2302 = pn_str("getenv_or"); pn_bool(pn_eq(_l2302, _r2302)); }))) {
        { PVal _rv = ({ PVal _l2303 = ({ PVal _l2304 = ({ PVal _l2305 = ({ PVal _l2306 = pn_str("pn_getenv_or("); PVal _r2306 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2306, _r2306); }); PVal _r2305 = pn_str(", "); pn_add(_l2305, _r2305); }); PVal _r2304 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2304, _r2304); }); PVal _r2303 = pn_str(")"); pn_add(_l2303, _r2303); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2307 = pv_name; PVal _r2307 = pn_str("bit_and"); pn_bool(pn_eq(_l2307, _r2307)); }))) {
        { PVal _rv = ({ PVal _l2308 = ({ PVal _l2309 = ({ PVal _l2310 = ({ PVal _l2311 = pn_str("pn_bit_and("); PVal _r2311 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2311, _r2311); }); PVal _r2310 = pn_str(", "); pn_add(_l2310, _r2310); }); PVal _r2309 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2309, _r2309); }); PVal _r2308 = pn_str(")"); pn_add(_l2308, _r2308); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2312 = pv_name; PVal _r2312 = pn_str("bit_or"); pn_bool(pn_eq(_l2312, _r2312)); }))) {
        { PVal _rv = ({ PVal _l2313 = ({ PVal _l2314 = ({ PVal _l2315 = ({ PVal _l2316 = pn_str("pn_bit_or("); PVal _r2316 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2316, _r2316); }); PVal _r2315 = pn_str(", "); pn_add(_l2315, _r2315); }); PVal _r2314 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2314, _r2314); }); PVal _r2313 = pn_str(")"); pn_add(_l2313, _r2313); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2317 = pv_name; PVal _r2317 = pn_str("bit_xor"); pn_bool(pn_eq(_l2317, _r2317)); }))) {
        { PVal _rv = ({ PVal _l2318 = ({ PVal _l2319 = ({ PVal _l2320 = ({ PVal _l2321 = pn_str("pn_bit_xor("); PVal _r2321 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2321, _r2321); }); PVal _r2320 = pn_str(", "); pn_add(_l2320, _r2320); }); PVal _r2319 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2319, _r2319); }); PVal _r2318 = pn_str(")"); pn_add(_l2318, _r2318); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2322 = pv_name; PVal _r2322 = pn_str("bit_not"); pn_bool(pn_eq(_l2322, _r2322)); }))) {
        { PVal _rv = ({ PVal _l2323 = ({ PVal _l2324 = pn_str("pn_bit_not("); PVal _r2324 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2324, _r2324); }); PVal _r2323 = pn_str(")"); pn_add(_l2323, _r2323); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2325 = pv_name; PVal _r2325 = pn_str("bit_shl"); pn_bool(pn_eq(_l2325, _r2325)); }))) {
        { PVal _rv = ({ PVal _l2326 = ({ PVal _l2327 = ({ PVal _l2328 = ({ PVal _l2329 = pn_str("pn_bit_shl("); PVal _r2329 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2329, _r2329); }); PVal _r2328 = pn_str(", "); pn_add(_l2328, _r2328); }); PVal _r2327 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2327, _r2327); }); PVal _r2326 = pn_str(")"); pn_add(_l2326, _r2326); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2330 = pv_name; PVal _r2330 = pn_str("bit_shr"); pn_bool(pn_eq(_l2330, _r2330)); }))) {
        { PVal _rv = ({ PVal _l2331 = ({ PVal _l2332 = ({ PVal _l2333 = ({ PVal _l2334 = pn_str("pn_bit_shr("); PVal _r2334 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2334, _r2334); }); PVal _r2333 = pn_str(", "); pn_add(_l2333, _r2333); }); PVal _r2332 = pn_get(pv_ac, pn_int(1LL)); pn_add(_l2332, _r2332); }); PVal _r2331 = pn_str(")"); pn_add(_l2331, _r2331); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2335 = pv_name; PVal _r2335 = pn_str("sqrt"); pn_bool(pn_eq(_l2335, _r2335)); }))) {
        { PVal _rv = ({ PVal _l2336 = ({ PVal _l2337 = pn_str("pn_sqrt("); PVal _r2337 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2337, _r2337); }); PVal _r2336 = pn_str(")"); pn_add(_l2336, _r2336); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2338 = pv_name; PVal _r2338 = pn_str("sin"); pn_bool(pn_eq(_l2338, _r2338)); }))) {
        { PVal _rv = ({ PVal _l2339 = ({ PVal _l2340 = pn_str("pn_sin("); PVal _r2340 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2340, _r2340); }); PVal _r2339 = pn_str(")"); pn_add(_l2339, _r2339); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2341 = pv_name; PVal _r2341 = pn_str("cos"); pn_bool(pn_eq(_l2341, _r2341)); }))) {
        { PVal _rv = ({ PVal _l2342 = ({ PVal _l2343 = pn_str("pn_cos("); PVal _r2343 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2343, _r2343); }); PVal _r2342 = pn_str(")"); pn_add(_l2342, _r2342); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2344 = pv_name; PVal _r2344 = pn_str("floor"); pn_bool(pn_eq(_l2344, _r2344)); }))) {
        { PVal _rv = ({ PVal _l2345 = ({ PVal _l2346 = pn_str("pn_floor("); PVal _r2346 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2346, _r2346); }); PVal _r2345 = pn_str(")"); pn_add(_l2345, _r2345); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2347 = pv_name; PVal _r2347 = pn_str("ceil"); pn_bool(pn_eq(_l2347, _r2347)); }))) {
        { PVal _rv = ({ PVal _l2348 = ({ PVal _l2349 = pn_str("pn_ceil("); PVal _r2349 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2349, _r2349); }); PVal _r2348 = pn_str(")"); pn_add(_l2348, _r2348); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2350 = pv_name; PVal _r2350 = pn_str("exp"); pn_bool(pn_eq(_l2350, _r2350)); }))) {
        { PVal _rv = ({ PVal _l2351 = ({ PVal _l2352 = pn_str("pn_exp("); PVal _r2352 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2352, _r2352); }); PVal _r2351 = pn_str(")"); pn_add(_l2351, _r2351); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2353 = pv_name; PVal _r2353 = pn_str("log"); pn_bool(pn_eq(_l2353, _r2353)); }))) {
        { PVal _rv = ({ PVal _l2354 = ({ PVal _l2355 = pn_str("pn_log("); PVal _r2355 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2355, _r2355); }); PVal _r2354 = pn_str(")"); pn_add(_l2354, _r2354); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2356 = pv_name; PVal _r2356 = pn_str("file_exists"); pn_bool(pn_eq(_l2356, _r2356)); }))) {
        { PVal _rv = ({ PVal _l2357 = ({ PVal _l2358 = pn_str("pn_file_exists("); PVal _r2358 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2358, _r2358); }); PVal _r2357 = pn_str(")"); pn_add(_l2357, _r2357); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2359 = pv_name; PVal _r2359 = pn_str("args"); pn_bool(pn_eq(_l2359, _r2359)); }))) {
        { PVal _rv = pn_str("pn_args()"); return _rv; }
      }
      if (pn_truthy(({ PVal _l2360 = pv_name; PVal _r2360 = pn_str("now"); pn_bool(pn_eq(_l2360, _r2360)); }))) {
        { PVal _rv = pn_str("pn_now()"); return _rv; }
      }
      if (pn_truthy(({ PVal _l2361 = pv_name; PVal _r2361 = pn_str("exit"); pn_bool(pn_eq(_l2361, _r2361)); }))) {
        if (pn_truthy(({ PVal _l2362 = pn_len(pv_ac); PVal _r2362 = pn_int(0LL); pn_bool(pn_eq(_l2362, _r2362)); }))) {
          { PVal _rv = pn_str("pn_exit(pn_int(0))"); return _rv; }
        }
        { PVal _rv = ({ PVal _l2363 = ({ PVal _l2364 = pn_str("pn_exit("); PVal _r2364 = pn_get(pv_ac, pn_int(0LL)); pn_add(_l2364, _r2364); }); PVal _r2363 = pn_str(")"); pn_add(_l2363, _r2363); }); return _rv; }
      }
      if (pn_truthy(pn_dict_has(pn_get(pv_state, pn_str("fn_names")), pv_name))) {
        { PVal _rv = ({ PVal _l2365 = ({ PVal _l2366 = ({ PVal _l2367 = pf_c_fn(pv_name); PVal _r2367 = pn_str("("); pn_add(_l2367, _r2367); }); PVal _r2366 = pn_join(pv_ac, pn_str(", ")); pn_add(_l2366, _r2366); }); PVal _r2365 = pn_str(")"); pn_add(_l2365, _r2365); }); return _rv; }
      }
    }
  }
  { PVal _rv = pn_str("pn_null()"); return _rv; }
  return pn_null();
}

static PVal pf_emit_full_stmt(PVal pv_state, PVal pv_s, PVal pv_indent, PVal pv_top_level) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l2368 = pv_k; PVal _r2368 = pn_str("Let"); pn_bool(pn_eq(_l2368, _r2368)); }))) {
    PVal pv_vexpr = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(pv_top_level)) {
      { PVal _rv = ({ PVal _l2369 = ({ PVal _l2370 = ({ PVal _l2371 = ({ PVal _l2372 = pv_indent; PVal _r2372 = pf_c_var(pn_get(pv_s, pn_str("name"))); pn_add(_l2372, _r2372); }); PVal _r2371 = pn_str(" = "); pn_add(_l2371, _r2371); }); PVal _r2370 = pv_vexpr; pn_add(_l2370, _r2370); }); PVal _r2369 = pn_str(";\n"); pn_add(_l2369, _r2369); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l2373 = ({ PVal _l2374 = ({ PVal _l2375 = ({ PVal _l2376 = ({ PVal _l2377 = pv_indent; PVal _r2377 = pn_str("PVal "); pn_add(_l2377, _r2377); }); PVal _r2376 = pf_c_var(pn_get(pv_s, pn_str("name"))); pn_add(_l2376, _r2376); }); PVal _r2375 = pn_str(" = "); pn_add(_l2375, _r2375); }); PVal _r2374 = pv_vexpr; pn_add(_l2374, _r2374); }); PVal _r2373 = pn_str(";\n"); pn_add(_l2373, _r2373); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2378 = pv_k; PVal _r2378 = pn_str("Assign"); pn_bool(pn_eq(_l2378, _r2378)); }))) {
    PVal pv_op = pn_get(pv_s, pn_str("op"));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    PVal pv_rhs = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val")));
    if (pn_truthy(({ PVal _l2379 = pn_get(pv_tgt, pn_str("k")); PVal _r2379 = pn_str("Ident"); pn_bool(pn_eq(_l2379, _r2379)); }))) {
      PVal pv_vn = pf_c_var(pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l2380 = pv_op; PVal _r2380 = pn_str("="); pn_bool(pn_eq(_l2380, _r2380)); }))) {
        { PVal _rv = ({ PVal _l2381 = ({ PVal _l2382 = ({ PVal _l2383 = ({ PVal _l2384 = pv_indent; PVal _r2384 = pv_vn; pn_add(_l2384, _r2384); }); PVal _r2383 = pn_str(" = "); pn_add(_l2383, _r2383); }); PVal _r2382 = pv_rhs; pn_add(_l2382, _r2382); }); PVal _r2381 = pn_str(";\n"); pn_add(_l2381, _r2381); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2385 = pv_op; PVal _r2385 = pn_str("+="); pn_bool(pn_eq(_l2385, _r2385)); }))) {
        { PVal _rv = ({ PVal _l2386 = ({ PVal _l2387 = ({ PVal _l2388 = ({ PVal _l2389 = ({ PVal _l2390 = ({ PVal _l2391 = pv_indent; PVal _r2391 = pv_vn; pn_add(_l2391, _r2391); }); PVal _r2390 = pn_str(" = pn_add("); pn_add(_l2390, _r2390); }); PVal _r2389 = pv_vn; pn_add(_l2389, _r2389); }); PVal _r2388 = pn_str(", "); pn_add(_l2388, _r2388); }); PVal _r2387 = pv_rhs; pn_add(_l2387, _r2387); }); PVal _r2386 = pn_str(");\n"); pn_add(_l2386, _r2386); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2392 = pv_op; PVal _r2392 = pn_str("-="); pn_bool(pn_eq(_l2392, _r2392)); }))) {
        { PVal _rv = ({ PVal _l2393 = ({ PVal _l2394 = ({ PVal _l2395 = ({ PVal _l2396 = ({ PVal _l2397 = ({ PVal _l2398 = pv_indent; PVal _r2398 = pv_vn; pn_add(_l2398, _r2398); }); PVal _r2397 = pn_str(" = pn_sub("); pn_add(_l2397, _r2397); }); PVal _r2396 = pv_vn; pn_add(_l2396, _r2396); }); PVal _r2395 = pn_str(", "); pn_add(_l2395, _r2395); }); PVal _r2394 = pv_rhs; pn_add(_l2394, _r2394); }); PVal _r2393 = pn_str(");\n"); pn_add(_l2393, _r2393); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2399 = pv_op; PVal _r2399 = pn_str("*="); pn_bool(pn_eq(_l2399, _r2399)); }))) {
        { PVal _rv = ({ PVal _l2400 = ({ PVal _l2401 = ({ PVal _l2402 = ({ PVal _l2403 = ({ PVal _l2404 = ({ PVal _l2405 = pv_indent; PVal _r2405 = pv_vn; pn_add(_l2405, _r2405); }); PVal _r2404 = pn_str(" = pn_mul("); pn_add(_l2404, _r2404); }); PVal _r2403 = pv_vn; pn_add(_l2403, _r2403); }); PVal _r2402 = pn_str(", "); pn_add(_l2402, _r2402); }); PVal _r2401 = pv_rhs; pn_add(_l2401, _r2401); }); PVal _r2400 = pn_str(");\n"); pn_add(_l2400, _r2400); }); return _rv; }
      }
      if (pn_truthy(({ PVal _l2406 = pv_op; PVal _r2406 = pn_str("/="); pn_bool(pn_eq(_l2406, _r2406)); }))) {
        { PVal _rv = ({ PVal _l2407 = ({ PVal _l2408 = ({ PVal _l2409 = ({ PVal _l2410 = ({ PVal _l2411 = ({ PVal _l2412 = pv_indent; PVal _r2412 = pv_vn; pn_add(_l2412, _r2412); }); PVal _r2411 = pn_str(" = pn_div("); pn_add(_l2411, _r2411); }); PVal _r2410 = pv_vn; pn_add(_l2410, _r2410); }); PVal _r2409 = pn_str(", "); pn_add(_l2409, _r2409); }); PVal _r2408 = pv_rhs; pn_add(_l2408, _r2408); }); PVal _r2407 = pn_str(");\n"); pn_add(_l2407, _r2407); }); return _rv; }
      }
    }
    if (pn_truthy(({ PVal _l2413 = pn_get(pv_tgt, pn_str("k")); PVal _r2413 = pn_str("Index"); pn_bool(pn_eq(_l2413, _r2413)); }))) {
      PVal pv_obj = pf_emit_full_expr(pv_state, pn_get(pv_tgt, pn_str("obj")));
      PVal pv_idx = pf_emit_full_expr(pv_state, pn_get(pv_tgt, pn_str("idx")));
      { PVal _rv = ({ PVal _l2414 = ({ PVal _l2415 = ({ PVal _l2416 = ({ PVal _l2417 = ({ PVal _l2418 = ({ PVal _l2419 = ({ PVal _l2420 = pv_indent; PVal _r2420 = pn_str("pn_set("); pn_add(_l2420, _r2420); }); PVal _r2419 = pv_obj; pn_add(_l2419, _r2419); }); PVal _r2418 = pn_str(", "); pn_add(_l2418, _r2418); }); PVal _r2417 = pv_idx; pn_add(_l2417, _r2417); }); PVal _r2416 = pn_str(", "); pn_add(_l2416, _r2416); }); PVal _r2415 = pv_rhs; pn_add(_l2415, _r2415); }); PVal _r2414 = pn_str(");\n"); pn_add(_l2414, _r2414); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2421 = pn_get(pv_tgt, pn_str("k")); PVal _r2421 = pn_str("Field"); pn_bool(pn_eq(_l2421, _r2421)); }))) {
      PVal pv_obj = pf_emit_full_expr(pv_state, pn_get(pv_tgt, pn_str("obj")));
      { PVal _rv = ({ PVal _l2422 = ({ PVal _l2423 = ({ PVal _l2424 = ({ PVal _l2425 = ({ PVal _l2426 = ({ PVal _l2427 = ({ PVal _l2428 = pv_indent; PVal _r2428 = pn_str("pn_dict_set("); pn_add(_l2428, _r2428); }); PVal _r2427 = pv_obj; pn_add(_l2427, _r2427); }); PVal _r2426 = pn_str(", pn_str(\""); pn_add(_l2426, _r2426); }); PVal _r2425 = pf_c_str_escape(pn_get(pv_tgt, pn_str("name"))); pn_add(_l2425, _r2425); }); PVal _r2424 = pn_str("\"), "); pn_add(_l2424, _r2424); }); PVal _r2423 = pv_rhs; pn_add(_l2423, _r2423); }); PVal _r2422 = pn_str(");\n"); pn_add(_l2422, _r2422); }); return _rv; }
    }
    { PVal _rv = pn_str(""); return _rv; }
  }
  if (pn_truthy(({ PVal _l2429 = pv_k; PVal _r2429 = pn_str("Return"); pn_bool(pn_eq(_l2429, _r2429)); }))) {
    PVal pv_pop = pn_str("");
    if (pn_truthy(({ PVal _l2430 = pn_get(pv_state, pn_str("try_depth")); PVal _r2430 = pn_int(0LL); pn_bool(pn_cmp(_l2430, _r2430) > 0); }))) {
      pv_pop = ({ PVal _l2431 = ({ PVal _l2432 = pn_str("pn_try_top -= "); PVal _r2432 = pn_to_str(pn_get(pv_state, pn_str("try_depth"))); pn_add(_l2432, _r2432); }); PVal _r2431 = pn_str("; "); pn_add(_l2431, _r2431); });
    }
    if (pn_truthy(({ PVal _l2433 = pn_get(pv_s, pn_str("val")); PVal _r2433 = pn_null(); pn_bool(pn_eq(_l2433, _r2433)); }))) {
      { PVal _rv = ({ PVal _l2434 = ({ PVal _l2435 = pv_indent; PVal _r2435 = pv_pop; pn_add(_l2435, _r2435); }); PVal _r2434 = pn_str("return pn_null();\n"); pn_add(_l2434, _r2434); }); return _rv; }
    }
    { PVal _rv = ({ PVal _l2436 = ({ PVal _l2437 = ({ PVal _l2438 = ({ PVal _l2439 = ({ PVal _l2440 = pv_indent; PVal _r2440 = pn_str("{ PVal _rv = "); pn_add(_l2440, _r2440); }); PVal _r2439 = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l2439, _r2439); }); PVal _r2438 = pn_str("; "); pn_add(_l2438, _r2438); }); PVal _r2437 = pv_pop; pn_add(_l2437, _r2437); }); PVal _r2436 = pn_str("return _rv; }\n"); pn_add(_l2436, _r2436); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2441 = pv_k; PVal _r2441 = pn_str("Break"); pn_bool(pn_eq(_l2441, _r2441)); }))) {
    { PVal _rv = ({ PVal _l2442 = pv_indent; PVal _r2442 = pn_str("break;\n"); pn_add(_l2442, _r2442); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2443 = pv_k; PVal _r2443 = pn_str("Continue"); pn_bool(pn_eq(_l2443, _r2443)); }))) {
    { PVal _rv = ({ PVal _l2444 = pv_indent; PVal _r2444 = pn_str("continue;\n"); pn_add(_l2444, _r2444); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2445 = pv_k; PVal _r2445 = pn_str("Throw"); pn_bool(pn_eq(_l2445, _r2445)); }))) {
    { PVal _rv = ({ PVal _l2446 = ({ PVal _l2447 = ({ PVal _l2448 = pv_indent; PVal _r2448 = pn_str("pn_throw_val("); pn_add(_l2448, _r2448); }); PVal _r2447 = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l2447, _r2447); }); PVal _r2446 = pn_str(");\n"); pn_add(_l2446, _r2446); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2449 = pv_k; PVal _r2449 = pn_str("Try"); pn_bool(pn_eq(_l2449, _r2449)); }))) {
    PVal pv_t = pf_next_tmp(pv_state);
    PVal pv_out = ({ PVal _l2450 = ({ PVal _l2451 = ({ PVal _l2452 = ({ PVal _l2453 = ({ PVal _l2454 = ({ PVal _l2455 = ({ PVal _l2456 = pv_indent; PVal _r2456 = pn_str("{ jmp_buf _jb"); pn_add(_l2456, _r2456); }); PVal _r2455 = pv_t; pn_add(_l2455, _r2455); }); PVal _r2454 = pn_str("; pn_try_stack[pn_try_top++] = &_jb"); pn_add(_l2454, _r2454); }); PVal _r2453 = pv_t; pn_add(_l2453, _r2453); }); PVal _r2452 = pn_str("; if (setjmp(_jb"); pn_add(_l2452, _r2452); }); PVal _r2451 = pv_t; pn_add(_l2451, _r2451); }); PVal _r2450 = pn_str(") == 0) {\n"); pn_add(_l2450, _r2450); });
    pn_set(pv_state, pn_str("try_depth"), ({ PVal _l2457 = pn_get(pv_state, pn_str("try_depth")); PVal _r2457 = pn_int(1LL); pn_add(_l2457, _r2457); }));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2458 = pv_i; PVal _r2458 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l2458, _r2458) < 0); }))) {
      pv_out = ({ PVal _l2459 = pv_out; PVal _r2459 = pf_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l2460 = pv_indent; PVal _r2460 = pn_str("  "); pn_add(_l2460, _r2460); }), pn_bool(0)); pn_add(_l2459, _r2459); });
      pv_i = ({ PVal _l2461 = pv_i; PVal _r2461 = pn_int(1LL); pn_add(_l2461, _r2461); });
    }
    pn_set(pv_state, pn_str("try_depth"), ({ PVal _l2462 = pn_get(pv_state, pn_str("try_depth")); PVal _r2462 = pn_int(1LL); pn_sub(_l2462, _r2462); }));
    pv_out = ({ PVal _l2463 = ({ PVal _l2464 = pv_out; PVal _r2464 = pv_indent; pn_add(_l2464, _r2464); }); PVal _r2463 = pn_str("  pn_try_top--;\n"); pn_add(_l2463, _r2463); });
    pv_out = ({ PVal _l2465 = ({ PVal _l2466 = pv_out; PVal _r2466 = pv_indent; pn_add(_l2466, _r2466); }); PVal _r2465 = pn_str("} else {\n"); pn_add(_l2465, _r2465); });
    pv_out = ({ PVal _l2467 = ({ PVal _l2468 = ({ PVal _l2469 = ({ PVal _l2470 = pv_out; PVal _r2470 = pv_indent; pn_add(_l2470, _r2470); }); PVal _r2469 = pn_str("  PVal "); pn_add(_l2469, _r2469); }); PVal _r2468 = pf_c_var(pn_get(pv_s, pn_str("err"))); pn_add(_l2468, _r2468); }); PVal _r2467 = pn_str(" = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;\n"); pn_add(_l2467, _r2467); });
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l2471 = pv_j; PVal _r2471 = pn_len(pn_get(pv_s, pn_str("catch"))); pn_bool(pn_cmp(_l2471, _r2471) < 0); }))) {
      pv_out = ({ PVal _l2472 = pv_out; PVal _r2472 = pf_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("catch")), pv_j), ({ PVal _l2473 = pv_indent; PVal _r2473 = pn_str("  "); pn_add(_l2473, _r2473); }), pn_bool(0)); pn_add(_l2472, _r2472); });
      pv_j = ({ PVal _l2474 = pv_j; PVal _r2474 = pn_int(1LL); pn_add(_l2474, _r2474); });
    }
    { PVal _rv = ({ PVal _l2475 = ({ PVal _l2476 = pv_out; PVal _r2476 = pv_indent; pn_add(_l2476, _r2476); }); PVal _r2475 = pn_str("} }\n"); pn_add(_l2475, _r2475); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2477 = pv_k; PVal _r2477 = pn_str("Assert"); pn_bool(pn_eq(_l2477, _r2477)); }))) {
    { PVal _rv = ({ PVal _l2478 = ({ PVal _l2479 = ({ PVal _l2480 = pv_indent; PVal _r2480 = pn_str("if (!pn_truthy("); pn_add(_l2480, _r2480); }); PVal _r2479 = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("val"))); pn_add(_l2479, _r2479); }); PVal _r2478 = pn_str(")) pn_die(\"assertion failed\");\n"); pn_add(_l2478, _r2478); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2481 = pv_k; PVal _r2481 = pn_str("If"); pn_bool(pn_eq(_l2481, _r2481)); }))) {
    PVal pv_out = ({ PVal _l2482 = ({ PVal _l2483 = ({ PVal _l2484 = pv_indent; PVal _r2484 = pn_str("if (pn_truthy("); pn_add(_l2484, _r2484); }); PVal _r2483 = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l2483, _r2483); }); PVal _r2482 = pn_str(")) {\n"); pn_add(_l2482, _r2482); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2485 = pv_i; PVal _r2485 = pn_len(pn_get(pv_s, pn_str("then"))); pn_bool(pn_cmp(_l2485, _r2485) < 0); }))) {
      pv_out = ({ PVal _l2486 = pv_out; PVal _r2486 = pf_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("then")), pv_i), ({ PVal _l2487 = pv_indent; PVal _r2487 = pn_str("  "); pn_add(_l2487, _r2487); }), pn_bool(0)); pn_add(_l2486, _r2486); });
      pv_i = ({ PVal _l2488 = pv_i; PVal _r2488 = pn_int(1LL); pn_add(_l2488, _r2488); });
    }
    pv_out = ({ PVal _l2489 = ({ PVal _l2490 = pv_out; PVal _r2490 = pv_indent; pn_add(_l2490, _r2490); }); PVal _r2489 = pn_str("}"); pn_add(_l2489, _r2489); });
    if (pn_truthy(({ PVal _l2491 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r2491 = pn_int(0LL); pn_bool(pn_cmp(_l2491, _r2491) > 0); }))) {
      pv_out = ({ PVal _l2492 = pv_out; PVal _r2492 = pn_str(" else {\n"); pn_add(_l2492, _r2492); });
      PVal pv_j = pn_int(0LL);
      while (pn_truthy(({ PVal _l2493 = pv_j; PVal _r2493 = pn_len(pn_get(pv_s, pn_str("else"))); pn_bool(pn_cmp(_l2493, _r2493) < 0); }))) {
        pv_out = ({ PVal _l2494 = pv_out; PVal _r2494 = pf_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("else")), pv_j), ({ PVal _l2495 = pv_indent; PVal _r2495 = pn_str("  "); pn_add(_l2495, _r2495); }), pn_bool(0)); pn_add(_l2494, _r2494); });
        pv_j = ({ PVal _l2496 = pv_j; PVal _r2496 = pn_int(1LL); pn_add(_l2496, _r2496); });
      }
      pv_out = ({ PVal _l2497 = ({ PVal _l2498 = pv_out; PVal _r2498 = pv_indent; pn_add(_l2498, _r2498); }); PVal _r2497 = pn_str("}"); pn_add(_l2497, _r2497); });
    }
    { PVal _rv = ({ PVal _l2499 = pv_out; PVal _r2499 = pn_str("\n"); pn_add(_l2499, _r2499); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2500 = pv_k; PVal _r2500 = pn_str("While"); pn_bool(pn_eq(_l2500, _r2500)); }))) {
    PVal pv_out = ({ PVal _l2501 = ({ PVal _l2502 = ({ PVal _l2503 = pv_indent; PVal _r2503 = pn_str("while (pn_truthy("); pn_add(_l2503, _r2503); }); PVal _r2502 = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("cond"))); pn_add(_l2502, _r2502); }); PVal _r2501 = pn_str(")) {\n"); pn_add(_l2501, _r2501); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2504 = pv_i; PVal _r2504 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l2504, _r2504) < 0); }))) {
      pv_out = ({ PVal _l2505 = pv_out; PVal _r2505 = pf_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l2506 = pv_indent; PVal _r2506 = pn_str("  "); pn_add(_l2506, _r2506); }), pn_bool(0)); pn_add(_l2505, _r2505); });
      pv_i = ({ PVal _l2507 = pv_i; PVal _r2507 = pn_int(1LL); pn_add(_l2507, _r2507); });
    }
    { PVal _rv = ({ PVal _l2508 = ({ PVal _l2509 = pv_out; PVal _r2509 = pv_indent; pn_add(_l2509, _r2509); }); PVal _r2508 = pn_str("}\n"); pn_add(_l2508, _r2508); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2510 = pv_k; PVal _r2510 = pn_str("For"); pn_bool(pn_eq(_l2510, _r2510)); }))) {
    PVal pv_t = pf_next_tmp(pv_state);
    PVal pv_it_expr = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("iter")));
    PVal pv_out = ({ PVal _l2511 = ({ PVal _l2512 = ({ PVal _l2513 = ({ PVal _l2514 = ({ PVal _l2515 = ({ PVal _l2516 = ({ PVal _l2517 = ({ PVal _l2518 = ({ PVal _l2519 = ({ PVal _l2520 = ({ PVal _l2521 = ({ PVal _l2522 = ({ PVal _l2523 = ({ PVal _l2524 = ({ PVal _l2525 = ({ PVal _l2526 = ({ PVal _l2527 = ({ PVal _l2528 = ({ PVal _l2529 = pv_indent; PVal _r2529 = pn_str("{ PVal _it"); pn_add(_l2529, _r2529); }); PVal _r2528 = pv_t; pn_add(_l2528, _r2528); }); PVal _r2527 = pn_str(" = pn_iter_keys("); pn_add(_l2527, _r2527); }); PVal _r2526 = pv_it_expr; pn_add(_l2526, _r2526); }); PVal _r2525 = pn_str("); for (int64_t _i"); pn_add(_l2525, _r2525); }); PVal _r2524 = pv_t; pn_add(_l2524, _r2524); }); PVal _r2523 = pn_str(" = 0; _i"); pn_add(_l2523, _r2523); }); PVal _r2522 = pv_t; pn_add(_l2522, _r2522); }); PVal _r2521 = pn_str(" < _it"); pn_add(_l2521, _r2521); }); PVal _r2520 = pv_t; pn_add(_l2520, _r2520); }); PVal _r2519 = pn_str(".u.l->len; _i"); pn_add(_l2519, _r2519); }); PVal _r2518 = pv_t; pn_add(_l2518, _r2518); }); PVal _r2517 = pn_str("++) { PVal "); pn_add(_l2517, _r2517); }); PVal _r2516 = pf_c_var(pn_get(pv_s, pn_str("var"))); pn_add(_l2516, _r2516); }); PVal _r2515 = pn_str(" = _it"); pn_add(_l2515, _r2515); }); PVal _r2514 = pv_t; pn_add(_l2514, _r2514); }); PVal _r2513 = pn_str(".u.l->items[_i"); pn_add(_l2513, _r2513); }); PVal _r2512 = pv_t; pn_add(_l2512, _r2512); }); PVal _r2511 = pn_str("];\n"); pn_add(_l2511, _r2511); });
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2530 = pv_i; PVal _r2530 = pn_len(pn_get(pv_s, pn_str("body"))); pn_bool(pn_cmp(_l2530, _r2530) < 0); }))) {
      pv_out = ({ PVal _l2531 = pv_out; PVal _r2531 = pf_emit_full_stmt(pv_state, pn_get(pn_get(pv_s, pn_str("body")), pv_i), ({ PVal _l2532 = pv_indent; PVal _r2532 = pn_str("  "); pn_add(_l2532, _r2532); }), pn_bool(0)); pn_add(_l2531, _r2531); });
      pv_i = ({ PVal _l2533 = pv_i; PVal _r2533 = pn_int(1LL); pn_add(_l2533, _r2533); });
    }
    { PVal _rv = ({ PVal _l2534 = ({ PVal _l2535 = pv_out; PVal _r2535 = pv_indent; pn_add(_l2535, _r2535); }); PVal _r2534 = pn_str("} }\n"); pn_add(_l2534, _r2534); }); return _rv; }
  }
  if (pn_truthy(({ PVal _l2536 = pv_k; PVal _r2536 = pn_str("ExprStmt"); pn_bool(pn_eq(_l2536, _r2536)); }))) {
    { PVal _rv = ({ PVal _l2537 = ({ PVal _l2538 = ({ PVal _l2539 = pv_indent; PVal _r2539 = pn_str("(void)("); pn_add(_l2539, _r2539); }); PVal _r2538 = pf_emit_full_expr(pv_state, pn_get(pv_s, pn_str("expr"))); pn_add(_l2538, _r2538); }); PVal _r2537 = pn_str(");\n"); pn_add(_l2537, _r2537); }); return _rv; }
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
  while (pn_truthy(({ PVal _l2540 = pv_i; PVal _r2540 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l2540, _r2540) < 0); }))) {
    pn_set(pv_fn_names, pn_get(pn_get(pv_fn_nodes, pv_i), pn_str("name")), pn_bool(1));
    pv_i = ({ PVal _l2541 = pv_i; PVal _r2541 = pn_int(1LL); pn_add(_l2541, _r2541); });
  }
  PVal pv_state = ({ PVal _d2542 = pn_dict_new(); pn_dict_set(_d2542, pn_str("fn_names"), pv_fn_names); pn_dict_set(_d2542, pn_str("tmp"), pn_int(0LL)); pn_dict_set(_d2542, pn_str("try_depth"), pn_int(0LL)); _d2542; });
  PVal pv_out = pf_runtime_c_header();
  PVal pv_seen_globals = pn_dict_new();
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2543 = pv_i; PVal _r2543 = pn_len(pv_main_stmts); pn_bool(pn_cmp(_l2543, _r2543) < 0); }))) {
    PVal pv_ms = pn_get(pv_main_stmts, pv_i);
    if (pn_truthy(({ PVal _a2544 = ({ PVal _l2545 = pn_get(pv_ms, pn_str("k")); PVal _r2545 = pn_str("Let"); pn_bool(pn_eq(_l2545, _r2545)); }); pn_truthy(_a2544) ? (pn_bool(!pn_truthy(pn_dict_has(pv_seen_globals, pn_get(pv_ms, pn_str("name")))))) : _a2544; }))) {
      pn_set(pv_seen_globals, pn_get(pv_ms, pn_str("name")), pn_bool(1));
      pv_out = ({ PVal _l2546 = ({ PVal _l2547 = ({ PVal _l2548 = pv_out; PVal _r2548 = pn_str("static PVal "); pn_add(_l2548, _r2548); }); PVal _r2547 = pf_c_var(pn_get(pv_ms, pn_str("name"))); pn_add(_l2547, _r2547); }); PVal _r2546 = pn_str(";\n"); pn_add(_l2546, _r2546); });
    }
    pv_i = ({ PVal _l2549 = pv_i; PVal _r2549 = pn_int(1LL); pn_add(_l2549, _r2549); });
  }
  pv_out = ({ PVal _l2550 = pv_out; PVal _r2550 = pn_str("\n"); pn_add(_l2550, _r2550); });
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2551 = pv_i; PVal _r2551 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l2551, _r2551) < 0); }))) {
    PVal pv_f = pn_get(pv_fn_nodes, pv_i);
    PVal pv_ps = pn_list_new();
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l2552 = pv_j; PVal _r2552 = pn_len(pn_get(pv_f, pn_str("params"))); pn_bool(pn_cmp(_l2552, _r2552) < 0); }))) {
      (void)(pn_list_push(pv_ps, ({ PVal _l2553 = pn_str("PVal "); PVal _r2553 = pf_c_var(pn_get(pn_get(pn_get(pv_f, pn_str("params")), pv_j), pn_str("name"))); pn_add(_l2553, _r2553); })));
      pv_j = ({ PVal _l2554 = pv_j; PVal _r2554 = pn_int(1LL); pn_add(_l2554, _r2554); });
    }
    PVal pv_sig = pn_str("void");
    if (pn_truthy(({ PVal _l2555 = pn_len(pv_ps); PVal _r2555 = pn_int(0LL); pn_bool(pn_cmp(_l2555, _r2555) > 0); }))) {
      pv_sig = pn_join(pv_ps, pn_str(", "));
    }
    pv_out = ({ PVal _l2556 = ({ PVal _l2557 = ({ PVal _l2558 = ({ PVal _l2559 = ({ PVal _l2560 = pv_out; PVal _r2560 = pn_str("static PVal "); pn_add(_l2560, _r2560); }); PVal _r2559 = pf_c_fn(pn_get(pv_f, pn_str("name"))); pn_add(_l2559, _r2559); }); PVal _r2558 = pn_str("("); pn_add(_l2558, _r2558); }); PVal _r2557 = pv_sig; pn_add(_l2557, _r2557); }); PVal _r2556 = pn_str(");\n"); pn_add(_l2556, _r2556); });
    pv_i = ({ PVal _l2561 = pv_i; PVal _r2561 = pn_int(1LL); pn_add(_l2561, _r2561); });
  }
  pv_out = ({ PVal _l2562 = pv_out; PVal _r2562 = pn_str("\n"); pn_add(_l2562, _r2562); });
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2563 = pv_i; PVal _r2563 = pn_len(pv_fn_nodes); pn_bool(pn_cmp(_l2563, _r2563) < 0); }))) {
    PVal pv_f = pn_get(pv_fn_nodes, pv_i);
    PVal pv_ps = pn_list_new();
    PVal pv_j = pn_int(0LL);
    while (pn_truthy(({ PVal _l2564 = pv_j; PVal _r2564 = pn_len(pn_get(pv_f, pn_str("params"))); pn_bool(pn_cmp(_l2564, _r2564) < 0); }))) {
      (void)(pn_list_push(pv_ps, ({ PVal _l2565 = pn_str("PVal "); PVal _r2565 = pf_c_var(pn_get(pn_get(pn_get(pv_f, pn_str("params")), pv_j), pn_str("name"))); pn_add(_l2565, _r2565); })));
      pv_j = ({ PVal _l2566 = pv_j; PVal _r2566 = pn_int(1LL); pn_add(_l2566, _r2566); });
    }
    PVal pv_sig = pn_str("void");
    if (pn_truthy(({ PVal _l2567 = pn_len(pv_ps); PVal _r2567 = pn_int(0LL); pn_bool(pn_cmp(_l2567, _r2567) > 0); }))) {
      pv_sig = pn_join(pv_ps, pn_str(", "));
    }
    pv_out = ({ PVal _l2568 = ({ PVal _l2569 = ({ PVal _l2570 = ({ PVal _l2571 = ({ PVal _l2572 = pv_out; PVal _r2572 = pn_str("static PVal "); pn_add(_l2572, _r2572); }); PVal _r2571 = pf_c_fn(pn_get(pv_f, pn_str("name"))); pn_add(_l2571, _r2571); }); PVal _r2570 = pn_str("("); pn_add(_l2570, _r2570); }); PVal _r2569 = pv_sig; pn_add(_l2569, _r2569); }); PVal _r2568 = pn_str(") {\n"); pn_add(_l2568, _r2568); });
    PVal pv_b = pn_int(0LL);
    while (pn_truthy(({ PVal _l2573 = pv_b; PVal _r2573 = pn_len(pn_get(pv_f, pn_str("body"))); pn_bool(pn_cmp(_l2573, _r2573) < 0); }))) {
      pv_out = ({ PVal _l2574 = pv_out; PVal _r2574 = pf_emit_full_stmt(pv_state, pn_get(pn_get(pv_f, pn_str("body")), pv_b), pn_str("  "), pn_bool(0)); pn_add(_l2574, _r2574); });
      pv_b = ({ PVal _l2575 = pv_b; PVal _r2575 = pn_int(1LL); pn_add(_l2575, _r2575); });
    }
    pv_out = ({ PVal _l2576 = pv_out; PVal _r2576 = pn_str("  return pn_null();\n}\n\n"); pn_add(_l2576, _r2576); });
    pv_i = ({ PVal _l2577 = pv_i; PVal _r2577 = pn_int(1LL); pn_add(_l2577, _r2577); });
  }
  pv_out = ({ PVal _l2578 = pv_out; PVal _r2578 = pn_str("int main(int argc, char **argv) {\n"); pn_add(_l2578, _r2578); });
  pv_out = ({ PVal _l2579 = pv_out; PVal _r2579 = pn_str("  pn_argc = argc;\n  pn_argv = argv;\n"); pn_add(_l2579, _r2579); });
  pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2580 = pv_i; PVal _r2580 = pn_len(pv_main_stmts); pn_bool(pn_cmp(_l2580, _r2580) < 0); }))) {
    pv_out = ({ PVal _l2581 = pv_out; PVal _r2581 = pf_emit_full_stmt(pv_state, pn_get(pv_main_stmts, pv_i), pn_str("  "), pn_bool(1)); pn_add(_l2581, _r2581); });
    pv_i = ({ PVal _l2582 = pv_i; PVal _r2582 = pn_int(1LL); pn_add(_l2582, _r2582); });
  }
  pv_out = ({ PVal _l2583 = pv_out; PVal _r2583 = pn_str("  return 0;\n}\n"); pn_add(_l2583, _r2583); });
  { PVal _rv = pv_out; return _rv; }
  return pn_null();
}

static PVal pf_make_runtime(PVal pv_prog) {
  PVal pv_funcs = pn_dict_new();
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2584 = pv_i; PVal _r2584 = pn_len(pn_get(pv_prog, pn_str("stmts"))); pn_bool(pn_cmp(_l2584, _r2584) < 0); }))) {
    PVal pv_s = pn_get(pn_get(pv_prog, pn_str("stmts")), pv_i);
    if (pn_truthy(({ PVal _l2585 = pn_get(pv_s, pn_str("k")); PVal _r2585 = pn_str("Fn"); pn_bool(pn_eq(_l2585, _r2585)); }))) {
      pn_set(pv_funcs, pn_get(pv_s, pn_str("name")), pv_s);
    }
    pv_i = ({ PVal _l2586 = pv_i; PVal _r2586 = pn_int(1LL); pn_add(_l2586, _r2586); });
  }
  { PVal _rv = ({ PVal _d2587 = pn_dict_new(); pn_dict_set(_d2587, pn_str("envs"), ({ PVal _l2588 = pn_list_new(); pn_list_push(_l2588, pn_dict_new()); _l2588; })); pn_dict_set(_d2587, pn_str("funcs"), pv_funcs); pn_dict_set(_d2587, pn_str("ret"), pn_bool(0)); pn_dict_set(_d2587, pn_str("ret_val"), pn_null()); pn_dict_set(_d2587, pn_str("brk"), pn_bool(0)); pn_dict_set(_d2587, pn_str("cont"), pn_bool(0)); _d2587; }); return _rv; }
  return pn_null();
}

static PVal pf_env_get(PVal pv_rt, PVal pv_name) {
  PVal pv_i = ({ PVal _l2589 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r2589 = pn_int(1LL); pn_sub(_l2589, _r2589); });
  while (pn_truthy(({ PVal _l2590 = pv_i; PVal _r2590 = pn_int(0LL); pn_bool(pn_cmp(_l2590, _r2590) >= 0); }))) {
    PVal pv_frame = pn_get(pn_get(pv_rt, pn_str("envs")), pv_i);
    if (pn_truthy(pn_dict_has(pv_frame, pv_name))) {
      { PVal _rv = pn_get(pv_frame, pv_name); return _rv; }
    }
    pv_i = ({ PVal _l2591 = pv_i; PVal _r2591 = pn_int(1LL); pn_sub(_l2591, _r2591); });
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_env_set(PVal pv_rt, PVal pv_name, PVal pv_value) {
  PVal pv_i = ({ PVal _l2592 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r2592 = pn_int(1LL); pn_sub(_l2592, _r2592); });
  while (pn_truthy(({ PVal _l2593 = pv_i; PVal _r2593 = pn_int(0LL); pn_bool(pn_cmp(_l2593, _r2593) >= 0); }))) {
    PVal pv_frame = pn_get(pn_get(pv_rt, pn_str("envs")), pv_i);
    if (pn_truthy(pn_dict_has(pv_frame, pv_name))) {
      pn_set(pv_frame, pv_name, pv_value);
      return pn_null();
    }
    pv_i = ({ PVal _l2594 = pv_i; PVal _r2594 = pn_int(1LL); pn_sub(_l2594, _r2594); });
  }
  pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l2595 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r2595 = pn_int(1LL); pn_sub(_l2595, _r2595); })), pv_name, pv_value);
  return pn_null();
}

static PVal pf_run_block(PVal pv_rt, PVal pv_stmts) {
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2596 = pv_i; PVal _r2596 = pn_len(pv_stmts); pn_bool(pn_cmp(_l2596, _r2596) < 0); }))) {
    (void)(pf_run_stmt(pv_rt, pn_get(pv_stmts, pv_i)));
    if (pn_truthy(({ PVal _o2597 = ({ PVal _o2598 = pn_get(pv_rt, pn_str("ret")); pn_truthy(_o2598) ? _o2598 : (pn_get(pv_rt, pn_str("brk"))); }); pn_truthy(_o2597) ? _o2597 : (pn_get(pv_rt, pn_str("cont"))); }))) {
      return pn_null();
    }
    pv_i = ({ PVal _l2599 = pv_i; PVal _r2599 = pn_int(1LL); pn_add(_l2599, _r2599); });
  }
  return pn_null();
}

static PVal pf_run_stmt(PVal pv_rt, PVal pv_s) {
  PVal pv_k = pn_get(pv_s, pn_str("k"));
  if (pn_truthy(({ PVal _l2600 = pv_k; PVal _r2600 = pn_str("Let"); pn_bool(pn_eq(_l2600, _r2600)); }))) {
    pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l2601 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r2601 = pn_int(1LL); pn_sub(_l2601, _r2601); })), pn_get(pv_s, pn_str("name")), pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l2602 = pv_k; PVal _r2602 = pn_str("Assign"); pn_bool(pn_eq(_l2602, _r2602)); }))) {
    PVal pv_val = pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("val")));
    PVal pv_tgt = pn_get(pv_s, pn_str("target"));
    if (pn_truthy(({ PVal _l2603 = pn_get(pv_tgt, pn_str("k")); PVal _r2603 = pn_str("Ident"); pn_bool(pn_eq(_l2603, _r2603)); }))) {
      PVal pv_cur = pf_env_get(pv_rt, pn_get(pv_tgt, pn_str("name")));
      if (pn_truthy(({ PVal _l2604 = pn_get(pv_s, pn_str("op")); PVal _r2604 = pn_str("="); pn_bool(pn_eq(_l2604, _r2604)); }))) {
        (void)(pf_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), pv_val));
      } else {
        if (pn_truthy(({ PVal _l2605 = pn_get(pv_s, pn_str("op")); PVal _r2605 = pn_str("+="); pn_bool(pn_eq(_l2605, _r2605)); }))) {
          (void)(pf_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l2606 = pv_cur; PVal _r2606 = pv_val; pn_add(_l2606, _r2606); })));
        } else {
          if (pn_truthy(({ PVal _l2607 = pn_get(pv_s, pn_str("op")); PVal _r2607 = pn_str("-="); pn_bool(pn_eq(_l2607, _r2607)); }))) {
            (void)(pf_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l2608 = pv_cur; PVal _r2608 = pv_val; pn_sub(_l2608, _r2608); })));
          } else {
            if (pn_truthy(({ PVal _l2609 = pn_get(pv_s, pn_str("op")); PVal _r2609 = pn_str("*="); pn_bool(pn_eq(_l2609, _r2609)); }))) {
              (void)(pf_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l2610 = pv_cur; PVal _r2610 = pv_val; pn_mul(_l2610, _r2610); })));
            } else {
              if (pn_truthy(({ PVal _l2611 = pn_get(pv_s, pn_str("op")); PVal _r2611 = pn_str("/="); pn_bool(pn_eq(_l2611, _r2611)); }))) {
                (void)(pf_env_set(pv_rt, pn_get(pv_tgt, pn_str("name")), ({ PVal _l2612 = pv_cur; PVal _r2612 = pv_val; pn_fdiv(_l2612, _r2612); })));
              }
            }
          }
        }
      }
    } else {
      if (pn_truthy(({ PVal _l2613 = pn_get(pv_tgt, pn_str("k")); PVal _r2613 = pn_str("Index"); pn_bool(pn_eq(_l2613, _r2613)); }))) {
        PVal pv_obj = pf_eval_expr(pv_rt, pn_get(pv_tgt, pn_str("obj")));
        PVal pv_idx = pf_eval_expr(pv_rt, pn_get(pv_tgt, pn_str("idx")));
        pn_set(pv_obj, pv_idx, pv_val);
      }
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l2614 = pv_k; PVal _r2614 = pn_str("Return"); pn_bool(pn_eq(_l2614, _r2614)); }))) {
    if (pn_truthy(({ PVal _l2615 = pn_get(pv_s, pn_str("val")); PVal _r2615 = pn_null(); pn_bool(!pn_eq(_l2615, _r2615)); }))) {
      pn_set(pv_rt, pn_str("ret_val"), pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))));
    } else {
      pn_set(pv_rt, pn_str("ret_val"), pn_null());
    }
    pn_set(pv_rt, pn_str("ret"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l2616 = pv_k; PVal _r2616 = pn_str("Break"); pn_bool(pn_eq(_l2616, _r2616)); }))) {
    pn_set(pv_rt, pn_str("brk"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l2617 = pv_k; PVal _r2617 = pn_str("Continue"); pn_bool(pn_eq(_l2617, _r2617)); }))) {
    pn_set(pv_rt, pn_str("cont"), pn_bool(1));
    return pn_null();
  }
  if (pn_truthy(({ PVal _l2618 = pv_k; PVal _r2618 = pn_str("If"); pn_bool(pn_eq(_l2618, _r2618)); }))) {
    if (pn_truthy(pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("cond"))))) {
      (void)(pf_run_block(pv_rt, pn_get(pv_s, pn_str("then"))));
    } else {
      if (pn_truthy(({ PVal _l2619 = pn_len(pn_get(pv_s, pn_str("else"))); PVal _r2619 = pn_int(0LL); pn_bool(pn_cmp(_l2619, _r2619) > 0); }))) {
        (void)(pf_run_block(pv_rt, pn_get(pv_s, pn_str("else"))));
      }
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l2620 = pv_k; PVal _r2620 = pn_str("While"); pn_bool(pn_eq(_l2620, _r2620)); }))) {
    while (pn_truthy(pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("cond"))))) {
      (void)(pf_run_block(pv_rt, pn_get(pv_s, pn_str("body"))));
      if (pn_truthy(pn_get(pv_rt, pn_str("ret")))) {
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
  if (pn_truthy(({ PVal _l2621 = pv_k; PVal _r2621 = pn_str("For"); pn_bool(pn_eq(_l2621, _r2621)); }))) {
    PVal pv_iter = pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("iter")));
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2622 = pv_i; PVal _r2622 = pn_len(pv_iter); pn_bool(pn_cmp(_l2622, _r2622) < 0); }))) {
      pn_set(pn_get(pn_get(pv_rt, pn_str("envs")), ({ PVal _l2623 = pn_len(pn_get(pv_rt, pn_str("envs"))); PVal _r2623 = pn_int(1LL); pn_sub(_l2623, _r2623); })), pn_get(pv_s, pn_str("var")), pn_get(pv_iter, pv_i));
      (void)(pf_run_block(pv_rt, pn_get(pv_s, pn_str("body"))));
      if (pn_truthy(pn_get(pv_rt, pn_str("ret")))) {
        return pn_null();
      }
      if (pn_truthy(pn_get(pv_rt, pn_str("brk")))) {
        pn_set(pv_rt, pn_str("brk"), pn_bool(0));
        break;
      }
      if (pn_truthy(pn_get(pv_rt, pn_str("cont")))) {
        pn_set(pv_rt, pn_str("cont"), pn_bool(0));
      }
      pv_i = ({ PVal _l2624 = pv_i; PVal _r2624 = pn_int(1LL); pn_add(_l2624, _r2624); });
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l2625 = pv_k; PVal _r2625 = pn_str("Assert"); pn_bool(pn_eq(_l2625, _r2625)); }))) {
    if (pn_truthy(pn_bool(!pn_truthy(pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("val"))))))) {
      (void)(pn_print((PVal[]){({ PVal _l2626 = pn_str("assertion failed at line "); PVal _r2626 = pn_to_str(pn_get(pv_s, pn_str("line"))); pn_add(_l2626, _r2626); })}, 1));
      (void)(pn_exit(pn_int(1LL)));
    }
    return pn_null();
  }
  if (pn_truthy(({ PVal _l2627 = pv_k; PVal _r2627 = pn_str("ExprStmt"); pn_bool(pn_eq(_l2627, _r2627)); }))) {
    (void)(pf_eval_expr(pv_rt, pn_get(pv_s, pn_str("expr"))));
    return pn_null();
  }
  return pn_null();
}

static PVal pf_eval_expr(PVal pv_rt, PVal pv_e) {
  PVal pv_k = pn_get(pv_e, pn_str("k"));
  if (pn_truthy(({ PVal _o2628 = ({ PVal _o2629 = ({ PVal _o2630 = ({ PVal _l2631 = pv_k; PVal _r2631 = pn_str("Int"); pn_bool(pn_eq(_l2631, _r2631)); }); pn_truthy(_o2630) ? _o2630 : (({ PVal _l2632 = pv_k; PVal _r2632 = pn_str("Float"); pn_bool(pn_eq(_l2632, _r2632)); })); }); pn_truthy(_o2629) ? _o2629 : (({ PVal _l2633 = pv_k; PVal _r2633 = pn_str("Str"); pn_bool(pn_eq(_l2633, _r2633)); })); }); pn_truthy(_o2628) ? _o2628 : (({ PVal _l2634 = pv_k; PVal _r2634 = pn_str("Bool"); pn_bool(pn_eq(_l2634, _r2634)); })); }))) {
    { PVal _rv = pn_get(pv_e, pn_str("v")); return _rv; }
  }
  if (pn_truthy(({ PVal _l2635 = pv_k; PVal _r2635 = pn_str("Null"); pn_bool(pn_eq(_l2635, _r2635)); }))) {
    { PVal _rv = pn_null(); return _rv; }
  }
  if (pn_truthy(({ PVal _l2636 = pv_k; PVal _r2636 = pn_str("Ident"); pn_bool(pn_eq(_l2636, _r2636)); }))) {
    { PVal _rv = pf_env_get(pv_rt, pn_get(pv_e, pn_str("name"))); return _rv; }
  }
  if (pn_truthy(({ PVal _l2637 = pv_k; PVal _r2637 = pn_str("Array"); pn_bool(pn_eq(_l2637, _r2637)); }))) {
    PVal pv_out = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2638 = pv_i; PVal _r2638 = pn_len(pn_get(pv_e, pn_str("items"))); pn_bool(pn_cmp(_l2638, _r2638) < 0); }))) {
      (void)(pn_list_push(pv_out, pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("items")), pv_i))));
      pv_i = ({ PVal _l2639 = pv_i; PVal _r2639 = pn_int(1LL); pn_add(_l2639, _r2639); });
    }
    { PVal _rv = pv_out; return _rv; }
  }
  if (pn_truthy(({ PVal _l2640 = pv_k; PVal _r2640 = pn_str("Dict"); pn_bool(pn_eq(_l2640, _r2640)); }))) {
    PVal pv_out = pn_dict_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2641 = pv_i; PVal _r2641 = pn_len(pn_get(pv_e, pn_str("entries"))); pn_bool(pn_cmp(_l2641, _r2641) < 0); }))) {
      PVal pv_pair = pn_get(pn_get(pv_e, pn_str("entries")), pv_i);
      pn_set(pv_out, pf_eval_expr(pv_rt, pn_get(pv_pair, pn_int(0LL))), pf_eval_expr(pv_rt, pn_get(pv_pair, pn_int(1LL))));
      pv_i = ({ PVal _l2642 = pv_i; PVal _r2642 = pn_int(1LL); pn_add(_l2642, _r2642); });
    }
    { PVal _rv = pv_out; return _rv; }
  }
  if (pn_truthy(({ PVal _l2643 = pv_k; PVal _r2643 = pn_str("Un"); pn_bool(pn_eq(_l2643, _r2643)); }))) {
    PVal pv_val = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("e")));
    if (pn_truthy(({ PVal _l2644 = pn_get(pv_e, pn_str("op")); PVal _r2644 = pn_str("not"); pn_bool(pn_eq(_l2644, _r2644)); }))) {
      { PVal _rv = pn_bool(!pn_truthy(pv_val)); return _rv; }
    }
    { PVal _rv = pn_neg(pv_val); return _rv; }
  }
  if (pn_truthy(({ PVal _l2645 = pv_k; PVal _r2645 = pn_str("Bin"); pn_bool(pn_eq(_l2645, _r2645)); }))) {
    PVal pv_op = pn_get(pv_e, pn_str("op"));
    if (pn_truthy(({ PVal _l2646 = pv_op; PVal _r2646 = pn_str("and"); pn_bool(pn_eq(_l2646, _r2646)); }))) {
      PVal pv_lv = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("l")));
      if (pn_truthy(pn_bool(!pn_truthy(pv_lv)))) {
        { PVal _rv = pn_bool(0); return _rv; }
      }
      { PVal _rv = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("r"))); return _rv; }
    }
    if (pn_truthy(({ PVal _l2647 = pv_op; PVal _r2647 = pn_str("or"); pn_bool(pn_eq(_l2647, _r2647)); }))) {
      PVal pv_lv = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("l")));
      if (pn_truthy(pv_lv)) {
        { PVal _rv = pn_bool(1); return _rv; }
      }
      { PVal _rv = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("r"))); return _rv; }
    }
    PVal pv_l = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("l")));
    PVal pv_r = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("r")));
    if (pn_truthy(({ PVal _l2648 = pv_op; PVal _r2648 = pn_str("+"); pn_bool(pn_eq(_l2648, _r2648)); }))) {
      { PVal _rv = ({ PVal _l2649 = pv_l; PVal _r2649 = pv_r; pn_add(_l2649, _r2649); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2650 = pv_op; PVal _r2650 = pn_str("-"); pn_bool(pn_eq(_l2650, _r2650)); }))) {
      { PVal _rv = ({ PVal _l2651 = pv_l; PVal _r2651 = pv_r; pn_sub(_l2651, _r2651); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2652 = pv_op; PVal _r2652 = pn_str("*"); pn_bool(pn_eq(_l2652, _r2652)); }))) {
      { PVal _rv = ({ PVal _l2653 = pv_l; PVal _r2653 = pv_r; pn_mul(_l2653, _r2653); }); return _rv; }
    }
    if (pn_truthy(({ PVal _o2654 = ({ PVal _l2655 = pv_op; PVal _r2655 = pn_str("/"); pn_bool(pn_eq(_l2655, _r2655)); }); pn_truthy(_o2654) ? _o2654 : (({ PVal _l2656 = pv_op; PVal _r2656 = pn_str("div"); pn_bool(pn_eq(_l2656, _r2656)); })); }))) {
      { PVal _rv = ({ PVal _l2657 = pv_l; PVal _r2657 = pv_r; pn_fdiv(_l2657, _r2657); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2658 = pv_op; PVal _r2658 = pn_str("%"); pn_bool(pn_eq(_l2658, _r2658)); }))) {
      { PVal _rv = ({ PVal _l2659 = pv_l; PVal _r2659 = pv_r; pn_mod(_l2659, _r2659); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2660 = pv_op; PVal _r2660 = pn_str("=="); pn_bool(pn_eq(_l2660, _r2660)); }))) {
      { PVal _rv = ({ PVal _l2661 = pv_l; PVal _r2661 = pv_r; pn_bool(pn_eq(_l2661, _r2661)); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2662 = pv_op; PVal _r2662 = pn_str("!="); pn_bool(pn_eq(_l2662, _r2662)); }))) {
      { PVal _rv = ({ PVal _l2663 = pv_l; PVal _r2663 = pv_r; pn_bool(!pn_eq(_l2663, _r2663)); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2664 = pv_op; PVal _r2664 = pn_str("<"); pn_bool(pn_eq(_l2664, _r2664)); }))) {
      { PVal _rv = ({ PVal _l2665 = pv_l; PVal _r2665 = pv_r; pn_bool(pn_cmp(_l2665, _r2665) < 0); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2666 = pv_op; PVal _r2666 = pn_str("<="); pn_bool(pn_eq(_l2666, _r2666)); }))) {
      { PVal _rv = ({ PVal _l2667 = pv_l; PVal _r2667 = pv_r; pn_bool(pn_cmp(_l2667, _r2667) <= 0); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2668 = pv_op; PVal _r2668 = pn_str(">"); pn_bool(pn_eq(_l2668, _r2668)); }))) {
      { PVal _rv = ({ PVal _l2669 = pv_l; PVal _r2669 = pv_r; pn_bool(pn_cmp(_l2669, _r2669) > 0); }); return _rv; }
    }
    if (pn_truthy(({ PVal _l2670 = pv_op; PVal _r2670 = pn_str(">="); pn_bool(pn_eq(_l2670, _r2670)); }))) {
      { PVal _rv = ({ PVal _l2671 = pv_l; PVal _r2671 = pv_r; pn_bool(pn_cmp(_l2671, _r2671) >= 0); }); return _rv; }
    }
  }
  if (pn_truthy(({ PVal _l2672 = pv_k; PVal _r2672 = pn_str("Index"); pn_bool(pn_eq(_l2672, _r2672)); }))) {
    { PVal _rv = pn_get(pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("obj"))), pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("idx")))); return _rv; }
  }
  if (pn_truthy(({ PVal _l2673 = pv_k; PVal _r2673 = pn_str("Call"); pn_bool(pn_eq(_l2673, _r2673)); }))) {
    PVal pv_callee = pn_get(pv_e, pn_str("callee"));
    PVal pv_vals = pn_list_new();
    PVal pv_i = pn_int(0LL);
    while (pn_truthy(({ PVal _l2674 = pv_i; PVal _r2674 = pn_len(pn_get(pv_e, pn_str("args"))); pn_bool(pn_cmp(_l2674, _r2674) < 0); }))) {
      (void)(pn_list_push(pv_vals, pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pv_i))));
      pv_i = ({ PVal _l2675 = pv_i; PVal _r2675 = pn_int(1LL); pn_add(_l2675, _r2675); });
    }
    if (pn_truthy(({ PVal _l2676 = pn_get(pv_callee, pn_str("k")); PVal _r2676 = pn_str("Ident"); pn_bool(pn_eq(_l2676, _r2676)); }))) {
      PVal pv_name = pn_get(pv_callee, pn_str("name"));
      if (pn_truthy(({ PVal _l2677 = pv_name; PVal _r2677 = pn_str("print"); pn_bool(pn_eq(_l2677, _r2677)); }))) {
        PVal pv_parts = pn_list_new();
        PVal pv_j = pn_int(0LL);
        while (pn_truthy(({ PVal _l2678 = pv_j; PVal _r2678 = pn_len(pv_vals); pn_bool(pn_cmp(_l2678, _r2678) < 0); }))) {
          (void)(pn_list_push(pv_parts, pn_to_str(pn_get(pv_vals, pv_j))));
          pv_j = ({ PVal _l2679 = pv_j; PVal _r2679 = pn_int(1LL); pn_add(_l2679, _r2679); });
        }
        (void)(pn_print((PVal[]){pn_join(pv_parts, pn_str(" "))}, 1));
        { PVal _rv = pn_null(); return _rv; }
      }
      if (pn_truthy(({ PVal _l2680 = pv_name; PVal _r2680 = pn_str("len"); pn_bool(pn_eq(_l2680, _r2680)); }))) {
        { PVal _rv = pn_len(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l2681 = pv_name; PVal _r2681 = pn_str("str"); pn_bool(pn_eq(_l2681, _r2681)); }))) {
        { PVal _rv = pn_to_str(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l2682 = pv_name; PVal _r2682 = pn_str("int"); pn_bool(pn_eq(_l2682, _r2682)); }))) {
        { PVal _rv = pn_to_int(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l2683 = pv_name; PVal _r2683 = pn_str("float"); pn_bool(pn_eq(_l2683, _r2683)); }))) {
        { PVal _rv = pn_to_float(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l2684 = pv_name; PVal _r2684 = pn_str("abs"); pn_bool(pn_eq(_l2684, _r2684)); }))) {
        { PVal _rv = pn_abs(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l2685 = pv_name; PVal _r2685 = pn_str("type_of"); pn_bool(pn_eq(_l2685, _r2685)); }))) {
        { PVal _rv = pn_type_of(pn_get(pv_vals, pn_int(0LL))); return _rv; }
      }
      if (pn_truthy(({ PVal _l2686 = pv_name; PVal _r2686 = pn_str("range"); pn_bool(pn_eq(_l2686, _r2686)); }))) {
        if (pn_truthy(({ PVal _l2687 = pn_len(pv_vals); PVal _r2687 = pn_int(1LL); pn_bool(pn_eq(_l2687, _r2687)); }))) {
          { PVal _rv = pn_range((PVal[]){pn_get(pv_vals, pn_int(0LL))}, 1); return _rv; }
        }
        if (pn_truthy(({ PVal _l2688 = pn_len(pv_vals); PVal _r2688 = pn_int(2LL); pn_bool(pn_eq(_l2688, _r2688)); }))) {
          { PVal _rv = pn_range((PVal[]){pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL))}, 2); return _rv; }
        }
        { PVal _rv = pn_range((PVal[]){pn_get(pv_vals, pn_int(0LL)), pn_get(pv_vals, pn_int(1LL)), pn_get(pv_vals, pn_int(2LL))}, 3); return _rv; }
      }
      if (pn_truthy(pn_dict_has(pn_get(pv_rt, pn_str("funcs")), pv_name))) {
        PVal pv_fn_node = pn_get(pn_get(pv_rt, pn_str("funcs")), pv_name);
        PVal pv_frame = pn_dict_new();
        PVal pv_p = pn_int(0LL);
        while (pn_truthy(({ PVal _l2689 = pv_p; PVal _r2689 = pn_len(pn_get(pv_fn_node, pn_str("params"))); pn_bool(pn_cmp(_l2689, _r2689) < 0); }))) {
          pn_set(pv_frame, pn_get(pn_get(pn_get(pv_fn_node, pn_str("params")), pv_p), pn_str("name")), pn_get(pv_vals, pv_p));
          pv_p = ({ PVal _l2690 = pv_p; PVal _r2690 = pn_int(1LL); pn_add(_l2690, _r2690); });
        }
        (void)(pn_list_push(pn_get(pv_rt, pn_str("envs")), pv_frame));
        (void)(pf_run_block(pv_rt, pn_get(pv_fn_node, pn_str("body"))));
        PVal pv_result = pn_get(pv_rt, pn_str("ret_val"));
        pn_set(pv_rt, pn_str("ret"), pn_bool(0));
        pn_set(pv_rt, pn_str("ret_val"), pn_null());
        (void)(pn_list_pop(pn_get(pv_rt, pn_str("envs"))));
        { PVal _rv = pv_result; return _rv; }
      }
    }
  }
  if (pn_truthy(({ PVal _l2691 = pv_k; PVal _r2691 = pn_str("Method"); pn_bool(pn_eq(_l2691, _r2691)); }))) {
    PVal pv_obj = pf_eval_expr(pv_rt, pn_get(pv_e, pn_str("obj")));
    if (pn_truthy(({ PVal _l2692 = pn_get(pv_e, pn_str("name")); PVal _r2692 = pn_str("push"); pn_bool(pn_eq(_l2692, _r2692)); }))) {
      (void)(pn_list_push(pv_obj, pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))));
      { PVal _rv = pn_null(); return _rv; }
    }
    if (pn_truthy(({ PVal _l2693 = pn_get(pv_e, pn_str("name")); PVal _r2693 = pn_str("pop"); pn_bool(pn_eq(_l2693, _r2693)); }))) {
      { PVal _rv = pn_list_pop(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l2694 = pn_get(pv_e, pn_str("name")); PVal _r2694 = pn_str("len"); pn_bool(pn_eq(_l2694, _r2694)); }))) {
      { PVal _rv = pn_len(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l2695 = pn_get(pv_e, pn_str("name")); PVal _r2695 = pn_str("has"); pn_bool(pn_eq(_l2695, _r2695)); }))) {
      { PVal _rv = pn_dict_has(pv_obj, pf_eval_expr(pv_rt, pn_get(pn_get(pv_e, pn_str("args")), pn_int(0LL)))); return _rv; }
    }
    if (pn_truthy(({ PVal _l2696 = pn_get(pv_e, pn_str("name")); PVal _r2696 = pn_str("upper"); pn_bool(pn_eq(_l2696, _r2696)); }))) {
      { PVal _rv = pn_upper(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l2697 = pn_get(pv_e, pn_str("name")); PVal _r2697 = pn_str("lower"); pn_bool(pn_eq(_l2697, _r2697)); }))) {
      { PVal _rv = pn_lower(pv_obj); return _rv; }
    }
    if (pn_truthy(({ PVal _l2698 = pn_get(pv_e, pn_str("name")); PVal _r2698 = pn_str("trim"); pn_bool(pn_eq(_l2698, _r2698)); }))) {
      { PVal _rv = pn_trim(pv_obj); return _rv; }
    }
  }
  { PVal _rv = pn_null(); return _rv; }
  return pn_null();
}

static PVal pf_execute(PVal pv_prog) {
  PVal pv_rt = pf_make_runtime(pv_prog);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2699 = pv_i; PVal _r2699 = pn_len(pn_get(pv_prog, pn_str("stmts"))); pn_bool(pn_cmp(_l2699, _r2699) < 0); }))) {
    PVal pv_s = pn_get(pn_get(pv_prog, pn_str("stmts")), pv_i);
    if (pn_truthy(({ PVal _a2700 = ({ PVal _a2701 = ({ PVal _l2702 = pn_get(pv_s, pn_str("k")); PVal _r2702 = pn_str("Fn"); pn_bool(!pn_eq(_l2702, _r2702)); }); pn_truthy(_a2701) ? (({ PVal _l2703 = pn_get(pv_s, pn_str("k")); PVal _r2703 = pn_str("Struct"); pn_bool(!pn_eq(_l2703, _r2703)); })) : _a2701; }); pn_truthy(_a2700) ? (({ PVal _l2704 = pn_get(pv_s, pn_str("k")); PVal _r2704 = pn_str("Import"); pn_bool(!pn_eq(_l2704, _r2704)); })) : _a2700; }))) {
      (void)(pf_run_stmt(pv_rt, pv_s));
      if (pn_truthy(pn_get(pv_rt, pn_str("ret")))) {
        break;
      }
    }
    pv_i = ({ PVal _l2705 = pv_i; PVal _r2705 = pn_int(1LL); pn_add(_l2705, _r2705); });
  }
  return pn_null();
}

static PVal pf_format_source(PVal pv_source) {
  PVal pv_lines = pn_split(pv_source, pn_str("\n"));
  PVal pv_out = pn_list_new();
  PVal pv_blank_run = pn_int(0LL);
  PVal pv_i = pn_int(0LL);
  while (pn_truthy(({ PVal _l2706 = pv_i; PVal _r2706 = pn_len(pv_lines); pn_bool(pn_cmp(_l2706, _r2706) < 0); }))) {
    PVal pv_line = pn_get(pv_lines, pv_i);
    PVal pv_end = pn_len(pv_line);
    while (pn_truthy(({ PVal _a2707 = ({ PVal _l2708 = pv_end; PVal _r2708 = pn_int(0LL); pn_bool(pn_cmp(_l2708, _r2708) > 0); }); pn_truthy(_a2707) ? (({ PVal _o2709 = ({ PVal _o2710 = ({ PVal _l2711 = pn_get(pv_line, ({ PVal _l2712 = pv_end; PVal _r2712 = pn_int(1LL); pn_sub(_l2712, _r2712); })); PVal _r2711 = pn_str(" "); pn_bool(pn_eq(_l2711, _r2711)); }); pn_truthy(_o2710) ? _o2710 : (({ PVal _l2713 = pn_get(pv_line, ({ PVal _l2714 = pv_end; PVal _r2714 = pn_int(1LL); pn_sub(_l2714, _r2714); })); PVal _r2713 = pn_str("\t"); pn_bool(pn_eq(_l2713, _r2713)); })); }); pn_truthy(_o2709) ? _o2709 : (({ PVal _l2715 = pn_get(pv_line, ({ PVal _l2716 = pv_end; PVal _r2716 = pn_int(1LL); pn_sub(_l2716, _r2716); })); PVal _r2715 = pn_str("\r"); pn_bool(pn_eq(_l2715, _r2715)); })); })) : _a2707; }))) {
      pv_end = ({ PVal _l2717 = pv_end; PVal _r2717 = pn_int(1LL); pn_sub(_l2717, _r2717); });
    }
    pv_line = pn_substring(pv_line, pn_int(0LL), pv_end);
    if (pn_truthy(({ PVal _l2718 = pn_len(pv_line); PVal _r2718 = pn_int(0LL); pn_bool(pn_eq(_l2718, _r2718)); }))) {
      pv_blank_run = ({ PVal _l2719 = pv_blank_run; PVal _r2719 = pn_int(1LL); pn_add(_l2719, _r2719); });
      if (pn_truthy(({ PVal _a2720 = ({ PVal _l2721 = pv_blank_run; PVal _r2721 = pn_int(1LL); pn_bool(pn_cmp(_l2721, _r2721) <= 0); }); pn_truthy(_a2720) ? (({ PVal _l2722 = pn_len(pv_out); PVal _r2722 = pn_int(0LL); pn_bool(pn_cmp(_l2722, _r2722) > 0); })) : _a2720; }))) {
        (void)(pn_list_push(pv_out, pn_str("")));
      }
    } else {
      pv_blank_run = pn_int(0LL);
      (void)(pn_list_push(pv_out, pv_line));
    }
    pv_i = ({ PVal _l2723 = pv_i; PVal _r2723 = pn_int(1LL); pn_add(_l2723, _r2723); });
  }
  while (pn_truthy(({ PVal _a2724 = ({ PVal _l2725 = pn_len(pv_out); PVal _r2725 = pn_int(0LL); pn_bool(pn_cmp(_l2725, _r2725) > 0); }); pn_truthy(_a2724) ? (({ PVal _l2726 = pn_get(pv_out, ({ PVal _l2727 = pn_len(pv_out); PVal _r2727 = pn_int(1LL); pn_sub(_l2727, _r2727); })); PVal _r2726 = pn_str(""); pn_bool(pn_eq(_l2726, _r2726)); })) : _a2724; }))) {
    (void)(pn_list_pop(pv_out));
  }
  { PVal _rv = ({ PVal _l2728 = pn_join(pv_out, pn_str("\n")); PVal _r2728 = pn_str("\n"); pn_add(_l2728, _r2728); }); return _rv; }
  return pn_null();
}

static PVal pf_print_usage(void) {
  (void)(pn_print((PVal[]){({ PVal _l2729 = ({ PVal _l2730 = pn_str("pano "); PVal _r2730 = pv_VERSION; pn_add(_l2730, _r2730); }); PVal _r2729 = pn_str(" \xe2\x80\x94 self-hosted Pano compiler"); pn_add(_l2729, _r2729); })}, 1));
  (void)(pn_print((PVal[]){pn_str("usage:")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano check <file.pn> [--json] [--strict] [--quiet]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano check --batch <file1.pn> <file2.pn> ...")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano lint <file.pn> [--json] [--strict]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano verify <file.pn>")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano explain <file.pn> [--json]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano run <file.pn>")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano emit-c <file.pn> [-o out.c]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano emit-full <file.pn> [-o out.c]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano ast <file.pn>")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano doc <file.pn>")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano fmt <file.pn> [--write]")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano lex <file.pn>")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano syntax")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano doctor")}, 1));
  (void)(pn_print((PVal[]){pn_str("  pano version")}, 1));
  return pn_null();
}

int main(int argc, char **argv) {
  pn_argc = argc;
  pn_argv = argv;
  pv_VERSION = pn_str("1.0.0");
  pv_argv = pn_args();
  if (pn_truthy(({ PVal _o2731 = ({ PVal _o2732 = ({ PVal _l2733 = pn_len(pv_argv); PVal _r2733 = pn_int(0LL); pn_bool(pn_eq(_l2733, _r2733)); }); pn_truthy(_o2732) ? _o2732 : (({ PVal _l2734 = pn_get(pv_argv, pn_int(0LL)); PVal _r2734 = pn_str("--help"); pn_bool(pn_eq(_l2734, _r2734)); })); }); pn_truthy(_o2731) ? _o2731 : (({ PVal _l2735 = pn_get(pv_argv, pn_int(0LL)); PVal _r2735 = pn_str("-h"); pn_bool(pn_eq(_l2735, _r2735)); })); }))) {
    (void)(pf_print_usage());
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_cmd = pn_get(pv_argv, pn_int(0LL));
  if (pn_truthy(({ PVal _l2736 = pv_cmd; PVal _r2736 = pn_str("version"); pn_bool(pn_eq(_l2736, _r2736)); }))) {
    (void)(pn_print((PVal[]){({ PVal _l2737 = pn_str("pano "); PVal _r2737 = pv_VERSION; pn_add(_l2737, _r2737); })}, 1));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l2738 = pv_cmd; PVal _r2738 = pn_str("syntax"); pn_bool(pn_eq(_l2738, _r2738)); }))) {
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
  if (pn_truthy(({ PVal _l2739 = pv_cmd; PVal _r2739 = pn_str("doctor"); pn_bool(pn_eq(_l2739, _r2739)); }))) {
    (void)(pn_print((PVal[]){({ PVal _l2740 = ({ PVal _l2741 = pn_str("pano "); PVal _r2741 = pv_VERSION; pn_add(_l2741, _r2741); }); PVal _r2740 = pn_str(" (Stage-2 self-hosted native binary)"); pn_add(_l2740, _r2740); })}, 1));
    (void)(pn_print((PVal[]){pn_str("  compiler: pure Pano (.pn) \xe2\x80\x94 zero Python runtime")}, 1));
    PVal pv_std_count = pn_int(0LL);
    if (pn_truthy(({ PVal _o2742 = pn_file_exists(pn_str("std")); pn_truthy(_o2742) ? _o2742 : (pn_bool(1)); }))) {
      { jmp_buf _jb2743; pn_try_stack[pn_try_top++] = &_jb2743; if (setjmp(_jb2743) == 0) {
        PVal pv_entries = pn_list_dir(pn_str("std"));
        pv_std_count = pn_len(pv_entries);
        pn_try_top--;
      } else {
        PVal pv_e = pn_thrown_msg ? pn_str(pn_thrown_msg) : pn_thrown_val;
        pv_std_count = pn_int(0LL);
      } }
    }
    (void)(pn_print((PVal[]){({ PVal _l2744 = pn_str("  std modules detected: "); PVal _r2744 = pn_to_str(pv_std_count); pn_add(_l2744, _r2744); })}, 1));
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l2745 = pn_len(pv_argv); PVal _r2745 = pn_int(2LL); pn_bool(pn_cmp(_l2745, _r2745) < 0); }))) {
    (void)(pn_print((PVal[]){pn_str("error: missing input file path")}, 1));
    (void)(pf_print_usage());
    (void)(pn_exit(pn_int(2LL)));
  }
  if (pn_truthy(({ PVal _a2746 = ({ PVal _l2747 = pv_cmd; PVal _r2747 = pn_str("check"); pn_bool(pn_eq(_l2747, _r2747)); }); pn_truthy(_a2746) ? (({ PVal _l2748 = pn_get(pv_argv, pn_int(1LL)); PVal _r2748 = pn_str("--batch"); pn_bool(pn_eq(_l2748, _r2748)); })) : _a2746; }))) {
    PVal pv_t_all = pn_now();
    PVal pv_total_errors = pn_int(0LL);
    PVal pv_total_warnings = pn_int(0LL);
    PVal pv_checked = pn_int(0LL);
    PVal pv_fi = pn_int(2LL);
    while (pn_truthy(({ PVal _l2749 = pv_fi; PVal _r2749 = pn_len(pv_argv); pn_bool(pn_cmp(_l2749, _r2749) < 0); }))) {
      PVal pv_fpath = pn_get(pv_argv, pv_fi);
      if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_fpath))))) {
        (void)(pn_print((PVal[]){({ PVal _l2750 = pn_str("error: file not found: "); PVal _r2750 = pv_fpath; pn_add(_l2750, _r2750); })}, 1));
        pv_total_errors = ({ PVal _l2751 = pv_total_errors; PVal _r2751 = pn_int(1LL); pn_add(_l2751, _r2751); });
        pv_fi = ({ PVal _l2752 = pv_fi; PVal _r2752 = pn_int(1LL); pn_add(_l2752, _r2752); });
        continue;
      }
      PVal pv_src = pn_read_file(pv_fpath);
      PVal pv_fctx = pf_make_context(pv_fpath, pv_src);
      PVal pv_ftoks = pf_tokenize(pv_fctx);
      PVal pv_fprog = pf_parse(pv_fctx, pv_ftoks);
      (void)(pf_check(pv_fctx, pv_fprog));
      if (pn_truthy(({ PVal _o2753 = ({ PVal _l2754 = pn_get(pv_fctx, pn_str("errors")); PVal _r2754 = pn_int(0LL); pn_bool(pn_cmp(_l2754, _r2754) > 0); }); pn_truthy(_o2753) ? _o2753 : (({ PVal _l2755 = pn_get(pv_fctx, pn_str("warnings")); PVal _r2755 = pn_int(0LL); pn_bool(pn_cmp(_l2755, _r2755) > 0); })); }))) {
        PVal pv_rep = pf_format_human(pv_fctx);
        if (pn_truthy(({ PVal _l2756 = pn_len(pv_rep); PVal _r2756 = pn_int(0LL); pn_bool(pn_cmp(_l2756, _r2756) > 0); }))) {
          (void)(pn_print((PVal[]){pv_rep}, 1));
        }
      }
      pv_total_errors = ({ PVal _l2757 = pv_total_errors; PVal _r2757 = pn_get(pv_fctx, pn_str("errors")); pn_add(_l2757, _r2757); });
      pv_total_warnings = ({ PVal _l2758 = pv_total_warnings; PVal _r2758 = pn_get(pv_fctx, pn_str("warnings")); pn_add(_l2758, _r2758); });
      pv_checked = ({ PVal _l2759 = pv_checked; PVal _r2759 = pn_int(1LL); pn_add(_l2759, _r2759); });
      pv_fi = ({ PVal _l2760 = pv_fi; PVal _r2760 = pn_int(1LL); pn_add(_l2760, _r2760); });
    }
    PVal pv_dt_all = ({ PVal _l2761 = ({ PVal _l2762 = pn_now(); PVal _r2762 = pv_t_all; pn_sub(_l2762, _r2762); }); PVal _r2761 = pn_float(1000.0); pn_mul(_l2761, _r2761); });
    (void)(pn_print((PVal[]){({ PVal _l2763 = ({ PVal _l2764 = ({ PVal _l2765 = ({ PVal _l2766 = ({ PVal _l2767 = ({ PVal _l2768 = ({ PVal _l2769 = ({ PVal _l2770 = pn_str("checked "); PVal _r2770 = pn_to_str(pv_checked); pn_add(_l2770, _r2770); }); PVal _r2769 = pn_str(" file(s) in "); pn_add(_l2769, _r2769); }); PVal _r2768 = pn_to_str(pv_dt_all); pn_add(_l2768, _r2768); }); PVal _r2767 = pn_str(" ms \xe2\x80\x94 "); pn_add(_l2767, _r2767); }); PVal _r2766 = pn_to_str(pv_total_errors); pn_add(_l2766, _r2766); }); PVal _r2765 = pn_str(" error(s), "); pn_add(_l2765, _r2765); }); PVal _r2764 = pn_to_str(pv_total_warnings); pn_add(_l2764, _r2764); }); PVal _r2763 = pn_str(" warning(s)"); pn_add(_l2763, _r2763); })}, 1));
    if (pn_truthy(({ PVal _l2771 = pv_total_errors; PVal _r2771 = pn_int(0LL); pn_bool(pn_cmp(_l2771, _r2771) > 0); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_path = pn_get(pv_argv, pn_int(1LL));
  if (pn_truthy(pn_bool(!pn_truthy(pn_file_exists(pv_path))))) {
    (void)(pn_print((PVal[]){({ PVal _l2772 = pn_str("error: file not found: "); PVal _r2772 = pv_path; pn_add(_l2772, _r2772); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  pv_as_json = pn_bool(0);
  pv_strict = pn_bool(0);
  pv_quiet = pn_bool(0);
  pv_write_fmt = pn_bool(0);
  pv_out_path = pn_str("");
  pv_i = pn_int(2LL);
  while (pn_truthy(({ PVal _l2773 = pv_i; PVal _r2773 = pn_len(pv_argv); pn_bool(pn_cmp(_l2773, _r2773) < 0); }))) {
    if (pn_truthy(({ PVal _l2774 = pn_get(pv_argv, pv_i); PVal _r2774 = pn_str("--json"); pn_bool(pn_eq(_l2774, _r2774)); }))) {
      pv_as_json = pn_bool(1);
    } else {
      if (pn_truthy(({ PVal _l2775 = pn_get(pv_argv, pv_i); PVal _r2775 = pn_str("--strict"); pn_bool(pn_eq(_l2775, _r2775)); }))) {
        pv_strict = pn_bool(1);
      } else {
        if (pn_truthy(({ PVal _o2776 = ({ PVal _l2777 = pn_get(pv_argv, pv_i); PVal _r2777 = pn_str("--quiet"); pn_bool(pn_eq(_l2777, _r2777)); }); pn_truthy(_o2776) ? _o2776 : (({ PVal _l2778 = pn_get(pv_argv, pv_i); PVal _r2778 = pn_str("-q"); pn_bool(pn_eq(_l2778, _r2778)); })); }))) {
          pv_quiet = pn_bool(1);
        } else {
          if (pn_truthy(({ PVal _l2779 = pn_get(pv_argv, pv_i); PVal _r2779 = pn_str("--write"); pn_bool(pn_eq(_l2779, _r2779)); }))) {
            pv_write_fmt = pn_bool(1);
          } else {
            if (pn_truthy(({ PVal _a2780 = ({ PVal _l2781 = pn_get(pv_argv, pv_i); PVal _r2781 = pn_str("-o"); pn_bool(pn_eq(_l2781, _r2781)); }); pn_truthy(_a2780) ? (({ PVal _l2782 = ({ PVal _l2783 = pv_i; PVal _r2783 = pn_int(1LL); pn_add(_l2783, _r2783); }); PVal _r2782 = pn_len(pv_argv); pn_bool(pn_cmp(_l2782, _r2782) < 0); })) : _a2780; }))) {
              pv_out_path = pn_get(pv_argv, ({ PVal _l2784 = pv_i; PVal _r2784 = pn_int(1LL); pn_add(_l2784, _r2784); }));
              pv_i = ({ PVal _l2785 = pv_i; PVal _r2785 = pn_int(1LL); pn_add(_l2785, _r2785); });
            }
          }
        }
      }
    }
    pv_i = ({ PVal _l2786 = pv_i; PVal _r2786 = pn_int(1LL); pn_add(_l2786, _r2786); });
  }
  pv_source = pn_read_file(pv_path);
  if (pn_truthy(({ PVal _l2787 = pv_cmd; PVal _r2787 = pn_str("doc"); pn_bool(pn_eq(_l2787, _r2787)); }))) {
    PVal pv_lines = pn_split(pv_source, pn_str("\n"));
    (void)(pn_print((PVal[]){({ PVal _l2788 = pn_str("# "); PVal _r2788 = pv_path; pn_add(_l2788, _r2788); })}, 1));
    PVal pv_li = pn_int(0LL);
    while (pn_truthy(({ PVal _l2789 = pv_li; PVal _r2789 = pn_len(pv_lines); pn_bool(pn_cmp(_l2789, _r2789) < 0); }))) {
      PVal pv_tr = pn_trim(pn_get(pv_lines, pv_li));
      if (pn_truthy(({ PVal _o2790 = pn_starts_with(pv_tr, pn_str("export fn ")); pn_truthy(_o2790) ? _o2790 : (pn_starts_with(pv_tr, pn_str("export let "))); }))) {
        PVal pv_sig = pv_tr;
        PVal pv_brace = pn_index_of(pv_sig, pn_str("{"));
        if (pn_truthy(({ PVal _l2791 = pv_brace; PVal _r2791 = pn_int(0LL); pn_bool(pn_cmp(_l2791, _r2791) > 0); }))) {
          pv_sig = pn_trim(pn_substring(pv_sig, pn_int(0LL), pv_brace));
        }
        (void)(pn_print((PVal[]){({ PVal _l2792 = pn_str("  "); PVal _r2792 = pv_sig; pn_add(_l2792, _r2792); })}, 1));
      }
      pv_li = ({ PVal _l2793 = pv_li; PVal _r2793 = pn_int(1LL); pn_add(_l2793, _r2793); });
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l2794 = pv_cmd; PVal _r2794 = pn_str("fmt"); pn_bool(pn_eq(_l2794, _r2794)); }))) {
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
  if (pn_truthy(({ PVal _l2795 = pv_cmd; PVal _r2795 = pn_str("lex"); pn_bool(pn_eq(_l2795, _r2795)); }))) {
    PVal pv_k = pn_int(0LL);
    while (pn_truthy(({ PVal _l2796 = pv_k; PVal _r2796 = pn_len(pv_tokens); pn_bool(pn_cmp(_l2796, _r2796) < 0); }))) {
      PVal pv_tk = pn_get(pv_tokens, pv_k);
      (void)(pn_print((PVal[]){({ PVal _l2797 = ({ PVal _l2798 = ({ PVal _l2799 = ({ PVal _l2800 = ({ PVal _l2801 = ({ PVal _l2802 = pn_to_str(pn_get(pv_tk, pn_str("line"))); PVal _r2802 = pn_str(":"); pn_add(_l2802, _r2802); }); PVal _r2801 = pn_to_str(pn_get(pv_tk, pn_str("col"))); pn_add(_l2801, _r2801); }); PVal _r2800 = pn_str(" "); pn_add(_l2800, _r2800); }); PVal _r2799 = pn_get(pv_tk, pn_str("kind")); pn_add(_l2799, _r2799); }); PVal _r2798 = pn_str(" "); pn_add(_l2798, _r2798); }); PVal _r2797 = pn_get(pv_tk, pn_str("value")); pn_add(_l2797, _r2797); })}, 1));
      pv_k = ({ PVal _l2803 = pv_k; PVal _r2803 = pn_int(1LL); pn_add(_l2803, _r2803); });
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  pv_prog = pf_parse(pv_ctx, pv_tokens);
  if (pn_truthy(({ PVal _l2804 = pv_cmd; PVal _r2804 = pn_str("ast"); pn_bool(pn_eq(_l2804, _r2804)); }))) {
    (void)(pn_print((PVal[]){pf_summarize_program(pv_prog)}, 1));
    (void)(pn_exit(pn_int(0LL)));
  }
  (void)(pf_check(pv_ctx, pv_prog));
  pv_elapsed_ms = ({ PVal _l2805 = ({ PVal _l2806 = pn_now(); PVal _r2806 = pv_t0; pn_sub(_l2806, _r2806); }); PVal _r2805 = pn_float(1000.0); pn_mul(_l2805, _r2805); });
  if (pn_truthy(({ PVal _o2807 = ({ PVal _o2808 = ({ PVal _l2809 = pv_cmd; PVal _r2809 = pn_str("check"); pn_bool(pn_eq(_l2809, _r2809)); }); pn_truthy(_o2808) ? _o2808 : (({ PVal _l2810 = pv_cmd; PVal _r2810 = pn_str("lint"); pn_bool(pn_eq(_l2810, _r2810)); })); }); pn_truthy(_o2807) ? _o2807 : (({ PVal _l2811 = pv_cmd; PVal _r2811 = pn_str("verify"); pn_bool(pn_eq(_l2811, _r2811)); })); }))) {
    if (pn_truthy(pv_as_json)) {
      (void)(pn_print((PVal[]){pf_format_json(pv_ctx, pv_elapsed_ms)}, 1));
    } else {
      PVal pv_report = pf_format_human(pv_ctx);
      if (pn_truthy(({ PVal _l2812 = pn_len(pv_report); PVal _r2812 = pn_int(0LL); pn_bool(pn_cmp(_l2812, _r2812) > 0); }))) {
        (void)(pn_print((PVal[]){pv_report}, 1));
      }
      if (pn_truthy(pn_bool(!pn_truthy(pv_quiet)))) {
        (void)(pn_print((PVal[]){({ PVal _l2813 = ({ PVal _l2814 = ({ PVal _l2815 = ({ PVal _l2816 = ({ PVal _l2817 = ({ PVal _l2818 = ({ PVal _l2819 = ({ PVal _l2820 = ({ PVal _l2821 = pv_cmd; PVal _r2821 = pn_str(" "); pn_add(_l2821, _r2821); }); PVal _r2820 = pv_path; pn_add(_l2820, _r2820); }); PVal _r2819 = pn_str(" in "); pn_add(_l2819, _r2819); }); PVal _r2818 = pn_to_str(pv_elapsed_ms); pn_add(_l2818, _r2818); }); PVal _r2817 = pn_str(" ms \xe2\x80\x94 "); pn_add(_l2817, _r2817); }); PVal _r2816 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l2816, _r2816); }); PVal _r2815 = pn_str(" error(s), "); pn_add(_l2815, _r2815); }); PVal _r2814 = pn_to_str(pn_get(pv_ctx, pn_str("warnings"))); pn_add(_l2814, _r2814); }); PVal _r2813 = pn_str(" warning(s)"); pn_add(_l2813, _r2813); })}, 1));
      }
    }
    PVal pv_fail_warn = ({ PVal _a2822 = ({ PVal _o2823 = pv_strict; pn_truthy(_o2823) ? _o2823 : (({ PVal _l2824 = pv_cmd; PVal _r2824 = pn_str("verify"); pn_bool(pn_eq(_l2824, _r2824)); })); }); pn_truthy(_a2822) ? (({ PVal _l2825 = pn_get(pv_ctx, pn_str("warnings")); PVal _r2825 = pn_int(0LL); pn_bool(pn_cmp(_l2825, _r2825) > 0); })) : _a2822; });
    if (pn_truthy(({ PVal _o2826 = ({ PVal _l2827 = pn_get(pv_ctx, pn_str("errors")); PVal _r2827 = pn_int(0LL); pn_bool(pn_cmp(_l2827, _r2827) > 0); }); pn_truthy(_o2826) ? _o2826 : (pv_fail_warn); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l2828 = pv_cmd; PVal _r2828 = pn_str("explain"); pn_bool(pn_eq(_l2828, _r2828)); }))) {
    if (pn_truthy(pv_as_json)) {
      (void)(pn_print((PVal[]){pf_format_json(pv_ctx, pv_elapsed_ms)}, 1));
    } else {
      (void)(pn_print((PVal[]){({ PVal _l2829 = pn_str("# Explain: "); PVal _r2829 = pv_path; pn_add(_l2829, _r2829); })}, 1));
      (void)(pn_print((PVal[]){pf_summarize_program(pv_prog)}, 1));
      (void)(pn_print((PVal[]){({ PVal _l2830 = ({ PVal _l2831 = ({ PVal _l2832 = ({ PVal _l2833 = ({ PVal _l2834 = ({ PVal _l2835 = pn_str("diagnostics: "); PVal _r2835 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l2835, _r2835); }); PVal _r2834 = pn_str(" error(s), "); pn_add(_l2834, _r2834); }); PVal _r2833 = pn_to_str(pn_get(pv_ctx, pn_str("warnings"))); pn_add(_l2833, _r2833); }); PVal _r2832 = pn_str(" warning(s) ("); pn_add(_l2832, _r2832); }); PVal _r2831 = pn_to_str(pv_elapsed_ms); pn_add(_l2831, _r2831); }); PVal _r2830 = pn_str(" ms)"); pn_add(_l2830, _r2830); })}, 1));
      PVal pv_report = pf_format_human(pv_ctx);
      if (pn_truthy(({ PVal _l2836 = pn_len(pv_report); PVal _r2836 = pn_int(0LL); pn_bool(pn_cmp(_l2836, _r2836) > 0); }))) {
        (void)(pn_print((PVal[]){pv_report}, 1));
      }
    }
    if (pn_truthy(({ PVal _l2837 = pn_get(pv_ctx, pn_str("errors")); PVal _r2837 = pn_int(0LL); pn_bool(pn_cmp(_l2837, _r2837) > 0); }))) {
      (void)(pn_exit(pn_int(1LL)));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l2838 = pn_get(pv_ctx, pn_str("errors")); PVal _r2838 = pn_int(0LL); pn_bool(pn_cmp(_l2838, _r2838) > 0); }))) {
    PVal pv_report = pf_format_human(pv_ctx);
    if (pn_truthy(({ PVal _l2839 = pn_len(pv_report); PVal _r2839 = pn_int(0LL); pn_bool(pn_cmp(_l2839, _r2839) > 0); }))) {
      (void)(pn_print((PVal[]){pv_report}, 1));
    }
    (void)(pn_print((PVal[]){({ PVal _l2840 = ({ PVal _l2841 = ({ PVal _l2842 = ({ PVal _l2843 = pn_str("aborted before compile \xe2\x80\x94 "); PVal _r2843 = pn_to_str(pn_get(pv_ctx, pn_str("errors"))); pn_add(_l2843, _r2843); }); PVal _r2842 = pn_str(" error(s) caught in "); pn_add(_l2842, _r2842); }); PVal _r2841 = pn_to_str(pv_elapsed_ms); pn_add(_l2841, _r2841); }); PVal _r2840 = pn_str(" ms"); pn_add(_l2840, _r2840); })}, 1));
    (void)(pn_exit(pn_int(1LL)));
  }
  if (pn_truthy(({ PVal _l2844 = pv_cmd; PVal _r2844 = pn_str("emit-c"); pn_bool(pn_eq(_l2844, _r2844)); }))) {
    PVal pv_c_src = pf_emit_c(pv_prog);
    if (pn_truthy(({ PVal _l2845 = pv_out_path; PVal _r2845 = pn_str(""); pn_bool(!pn_eq(_l2845, _r2845)); }))) {
      (void)(pn_write_file(pv_out_path, pv_c_src));
    } else {
      (void)(pn_print((PVal[]){pv_c_src}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l2846 = pv_cmd; PVal _r2846 = pn_str("emit-full"); pn_bool(pn_eq(_l2846, _r2846)); }))) {
    PVal pv_full_c = pf_emit_full_bundle(pv_path);
    if (pn_truthy(({ PVal _l2847 = pv_out_path; PVal _r2847 = pn_str(""); pn_bool(!pn_eq(_l2847, _r2847)); }))) {
      (void)(pn_write_file(pv_out_path, pv_full_c));
    } else {
      (void)(pn_print((PVal[]){pv_full_c}, 1));
    }
    (void)(pn_exit(pn_int(0LL)));
  }
  if (pn_truthy(({ PVal _l2848 = pv_cmd; PVal _r2848 = pn_str("run"); pn_bool(pn_eq(_l2848, _r2848)); }))) {
    (void)(pf_execute(pv_prog));
    (void)(pn_exit(pn_int(0LL)));
  }
  (void)(pn_print((PVal[]){({ PVal _l2849 = ({ PVal _l2850 = pn_str("error: unknown command '"); PVal _r2850 = pv_cmd; pn_add(_l2850, _r2850); }); PVal _r2849 = pn_str("'"); pn_add(_l2849, _r2849); })}, 1));
  (void)(pf_print_usage());
  (void)(pn_exit(pn_int(2LL)));
  return 0;
}
