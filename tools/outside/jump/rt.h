// Stand-in for lean.h: the C code that Lean makes from a step function is compiled against this file, so that the same
// code runs on ordinary states and on symbolic ones (jump.cpp). Objects keep Lean's layout; reference counts are not
// used (nothing is changed in place, memory is a bump arena with a copying collector).
#pragma once
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>

#define LEAN_EXPORT extern "C"
typedef struct { int m_rc; unsigned m_cs_sz : 16; unsigned m_other : 8; unsigned m_tag : 8; } lean_object;
typedef struct { lean_object m_header; lean_object* m_objs[]; } lean_ctor_object;
typedef struct { lean_object m_header; size_t m_size, m_capacity; lean_object* m_data[]; } lean_array_object;
typedef struct { lean_object m_header; void* m_fun; uint16_t m_arity, m_num_fixed; lean_object* m_objs[]; } lean_closure_object;
typedef struct { int state, lock; } lean_once_cell_t;
#define LEAN_ONCE_CELL_INITIALIZER {0, 0}
#define LEAN_SCALAR_PTR_LITERAL(b1, b2, b3, b4, b5, b6, b7, b8) (lean_object*)((uint64_t)b1 | ((uint64_t)b2 << 8) | ((uint64_t)b3 << 16) | ((uint64_t)b4 << 24) | ((uint64_t)b5 << 32) | ((uint64_t)b6 << 40) | ((uint64_t)b7 << 48) | ((uint64_t)b8 << 56))

typedef lean_object* O;
enum { T_CLOSURE = 245, T_ARRAY = 246, T_BIG = 250, T_LAZY = 251, T_RUN = 252, T_SYM = 253, T_FWD = 255 };

extern char *hp, *hlim;
O alloc_slow(size_t n);
static inline O alloc_raw(size_t n) {
  if (__builtin_expect((size_t)(hlim - hp) < n, 0)) return alloc_slow(n);
  O r = (O)hp; hp += n; return r;
}
static inline bool isbox(O o) { return (size_t)o & 1; }
static inline O* objs(O o) { return ((lean_ctor_object*)o)->m_objs; }

unsigned tag_slow(O o);
O get_slow(O o, unsigned i);
size_t unbox_slow(O o);
O add_slow(O a, O b); O sub_slow(O a, O b); O mul_slow(O a, O b); O div_slow(O a, O b); O mod_slow(O a, O b);
O shr_slow(O a, O b); O pow_slow(O a, O b);
bool eq_slow(O a, O b); bool le_slow(O a, O b);
O once_slow(O* loc, lean_once_cell_t* t, O (*init)(void));
[[noreturn]] void stuck(const char* why);

static inline O lean_box(size_t n) { return (O)((n << 1) | 1); }
static inline size_t lean_unbox(O o) { return isbox(o) ? (size_t)o >> 1 : unbox_slow(o); }
static inline unsigned lean_obj_tag(O o) {
  if (isbox(o)) return (size_t)o >> 1;
  return o->m_tag < T_CLOSURE ? o->m_tag : tag_slow(o);
}
static inline O lean_obj_tag_nat(O o) { return lean_box(lean_obj_tag(o)); }
static inline O lean_ctor_get(O o, unsigned i) { return o->m_tag < T_CLOSURE ? objs(o)[i] : get_slow(o, i); }
static inline O lean_alloc_ctor(unsigned tag, unsigned n, unsigned sz) {
  sz = (sz + 7) & ~7u;
  O r = alloc_raw(8 + 8 * n + sz);
  r->m_rc = 1; r->m_cs_sz = 8 + 8 * n + sz; r->m_other = n; r->m_tag = tag;
  if (sz) memset(objs(r) + n, 0, sz);
  return r;
}
static inline void lean_ctor_set(O o, unsigned i, O v) { objs(o)[i] = v; }
static inline uint8_t lean_ctor_get_uint8(O o, unsigned off) { return *((uint8_t*)objs(o) + off); }
static inline void lean_ctor_set_uint8(O o, unsigned off, uint8_t v) { *((uint8_t*)objs(o) + off) = v; }
static inline void lean_ctor_set_tag(O, uint8_t) { stuck("reuse of a shared object"); }
static inline bool lean_is_exclusive(O) { return false; }
static inline void lean_inc(O) {} static inline void lean_inc_n(O, size_t) {} static inline void lean_inc_ref(O) {}
static inline void lean_inc_ref_n(O, size_t) {} static inline void lean_dec(O) {} static inline void lean_dec_ref(O) {}
static inline void lean_dec_ref_known(O, unsigned) {} static inline void lean_del_object(O) {}
static inline void lean_mark_persistent(O) {}
static inline void lean_internal_panic_unreachable() { stuck("unreachable"); }
static inline O lean_unsigned_to_nat(unsigned n) { return lean_box(n); }
static inline O lean_obj_once(O* loc, lean_once_cell_t* t, O (*init)(void)) { return t->state == 1 ? *loc : once_slow(loc, t, init); }

#define BOTH(a, b) ((size_t)(a) & (size_t)(b) & 1)
static inline O lean_nat_add(O a, O b) {
  size_t r;
  if (BOTH(a, b) && !__builtin_add_overflow((size_t)a - 1, (size_t)b, &r)) return (O)r;
  return add_slow(a, b);
}
static inline O lean_nat_sub(O a, O b) {
  if (BOTH(a, b)) return (size_t)a < (size_t)b ? lean_box(0) : (O)(((size_t)a - (size_t)b) | 1);
  return sub_slow(a, b);
}
static inline O lean_nat_mul(O a, O b) { return mul_slow(a, b); }
static inline O lean_nat_div(O a, O b) {
  if (BOTH(a, b)) { size_t y = (size_t)b >> 1; return lean_box(y ? ((size_t)a >> 1) / y : 0); }
  return div_slow(a, b);
}
static inline O lean_nat_mod(O a, O b) {
  if (BOTH(a, b)) { size_t y = (size_t)b >> 1; return y ? lean_box(((size_t)a >> 1) % y) : a; }
  return mod_slow(a, b);
}
static inline O lean_nat_shiftr(O a, O b) {
  if (BOTH(a, b)) { size_t y = (size_t)b >> 1; return lean_box(y < 64 ? ((size_t)a >> 1) >> y : 0); }
  return shr_slow(a, b);
}
static inline O lean_nat_pow(O a, O b) { return pow_slow(a, b); }
static inline bool lean_nat_dec_eq(O a, O b) { return a == b || (!BOTH(a, b) && eq_slow(a, b)); }
static inline bool lean_nat_dec_le(O a, O b) { return BOTH(a, b) ? (size_t)a <= (size_t)b : le_slow(a, b); }
static inline bool lean_nat_dec_lt(O a, O b) { return BOTH(a, b) ? (size_t)a < (size_t)b : !le_slow(b, a); }

O lean_alloc_closure(void* f, unsigned arity, unsigned fixed);
static inline void lean_closure_set(O c, unsigned i, O v) { ((lean_closure_object*)c)->m_objs[i] = v; }
O lean_apply_n(O f, unsigned n, O* a);
static inline O lean_apply_1(O f, O a) { O x[] = {a}; return lean_apply_n(f, 1, x); }
static inline O lean_apply_2(O f, O a, O b) { O x[] = {a, b}; return lean_apply_n(f, 2, x); }
static inline O lean_apply_3(O f, O a, O b, O c) { O x[] = {a, b, c}; return lean_apply_n(f, 3, x); }
static inline O lean_apply_4(O f, O a, O b, O c, O d) { O x[] = {a, b, c, d}; return lean_apply_n(f, 4, x); }

O lean_mk_empty_array_with_capacity(O);
O lean_array_push(O, O);
O lean_array_to_list(O);
O lean_array_mk(O);
static inline O lean_array_get_size(O a) { return lean_box(((lean_array_object*)a)->m_size); }
static inline O lean_array_uget_borrowed(O a, size_t i) { return ((lean_array_object*)a)->m_data[i]; }
static inline size_t lean_usize_of_nat(O n) { return lean_unbox(n); }
static inline size_t lean_usize_sub(size_t a, size_t b) { return a - b; }
static inline bool lean_usize_dec_eq(size_t a, size_t b) { return a == b; }

// library functions that the step functions call; the list functions know about runs
extern "C" {
O l_List_appendTR___redArg(O, O);
O l_List_replicateTR___redArg(O, O);
O l_List_lengthTR___redArg(O);
O l_List_reverse___redArg(O);
O l_List_get_x21Internal___redArg(O, O, O);
O l_List_range(O);
O l_List_drop___redArg(O, O);
uint8_t l_List_isEmpty___redArg(O);
uint8_t l_List_instDecidableEqNil___redArg(O);
uint8_t l_instDecidableEqList___redArg(O, O, O);
O l_instDecidableEqNat___boxed(O, O);
uint8_t l_instDecidableEqProd___redArg(O, O, O, O);
O l_List_foldl___at___00Array_appendList_spec__0___redArg(O, O);
O l_Fin_succ___redArg(O);
uint8_t l_Nat_testBit(O, O);
O l_id___boxed(O, O);
}
extern const bool dm_root_list;                       // the state itself is a list (a type with one constructor around a list)
O dm_start(); O dm_step(O); void dm_init();
