/* gmpdecl.h: the GMP functions gmpmap.c uses, for machines that have libgmp.so.10 but no gmp.h (link with
   -l:libgmp.so.10).  Layout and names are GMP 6's ABI (__gmpz_*); gmp.h is used instead whenever it exists. */
#include <stddef.h>
#include <stdio.h>
typedef unsigned long mp_limb_t; typedef long mp_size_t; typedef unsigned long mp_bitcnt_t;
typedef struct { int _mp_alloc; int _mp_size; mp_limb_t *_mp_d; } __mpz_struct;
typedef __mpz_struct mpz_t[1]; typedef __mpz_struct *mpz_ptr; typedef const __mpz_struct *mpz_srcptr;
#define G(n) __gmpz_##n
void G(init)(mpz_ptr); void G(clear)(mpz_ptr);
void G(set)(mpz_ptr, mpz_srcptr); void G(set_ui)(mpz_ptr, unsigned long); void G(set_si)(mpz_ptr, long);
void G(set_d)(mpz_ptr, double); double G(get_d)(mpz_srcptr); long G(get_si)(mpz_srcptr); unsigned long G(get_ui)(mpz_srcptr);
int G(fits_slong_p)(mpz_srcptr); int G(fits_ulong_p)(mpz_srcptr);
void G(add)(mpz_ptr, mpz_srcptr, mpz_srcptr); void G(add_ui)(mpz_ptr, mpz_srcptr, unsigned long);
void G(sub)(mpz_ptr, mpz_srcptr, mpz_srcptr); void G(mul)(mpz_ptr, mpz_srcptr, mpz_srcptr);
void G(mul_ui)(mpz_ptr, mpz_srcptr, unsigned long); void G(mul_2exp)(mpz_ptr, mpz_srcptr, mp_bitcnt_t);
void G(addmul_ui)(mpz_ptr, mpz_srcptr, unsigned long); void G(submul_ui)(mpz_ptr, mpz_srcptr, unsigned long);
void G(fdiv_q)(mpz_ptr, mpz_srcptr, mpz_srcptr); void G(fdiv_r)(mpz_ptr, mpz_srcptr, mpz_srcptr);
void G(fdiv_qr)(mpz_ptr, mpz_ptr, mpz_srcptr, mpz_srcptr); unsigned long G(fdiv_q_ui)(mpz_ptr, mpz_srcptr, unsigned long);
unsigned long G(fdiv_ui)(mpz_srcptr, unsigned long); void G(fdiv_q_2exp)(mpz_ptr, mpz_srcptr, mp_bitcnt_t);
void G(neg)(mpz_ptr, mpz_srcptr); void G(abs)(mpz_ptr, mpz_srcptr);
void G(and)(mpz_ptr, mpz_srcptr, mpz_srcptr); void G(ior)(mpz_ptr, mpz_srcptr, mpz_srcptr); void G(xor)(mpz_ptr, mpz_srcptr, mpz_srcptr);
void G(pow_ui)(mpz_ptr, mpz_srcptr, unsigned long);
int G(cmp)(mpz_srcptr, mpz_srcptr); int G(cmp_si)(mpz_srcptr, long); int G(cmp_ui)(mpz_srcptr, unsigned long);
size_t G(sizeinbase)(mpz_srcptr, int); int G(set_str)(mpz_ptr, const char *, int); char *G(get_str)(char *, int, mpz_srcptr);
size_t G(out_str)(FILE *, int, mpz_srcptr);
#define mpz_init G(init)
#define mpz_clear G(clear)
#define mpz_set G(set)
#define mpz_set_ui G(set_ui)
#define mpz_set_si G(set_si)
#define mpz_set_d G(set_d)
#define mpz_get_d G(get_d)
#define mpz_get_si G(get_si)
#define mpz_get_ui G(get_ui)
#define mpz_fits_slong_p G(fits_slong_p)
#define mpz_fits_ulong_p G(fits_ulong_p)
#define mpz_add G(add)
#define mpz_add_ui G(add_ui)
#define mpz_sub G(sub)
#define mpz_mul G(mul)
#define mpz_mul_ui G(mul_ui)
#define mpz_mul_2exp G(mul_2exp)
#define mpz_addmul_ui G(addmul_ui)
#define mpz_submul_ui G(submul_ui)
#define mpz_fdiv_q G(fdiv_q)
#define mpz_fdiv_r G(fdiv_r)
#define mpz_fdiv_qr G(fdiv_qr)
#define mpz_fdiv_q_ui G(fdiv_q_ui)
#define mpz_fdiv_ui G(fdiv_ui)
#define mpz_fdiv_q_2exp G(fdiv_q_2exp)
#define mpz_neg G(neg)
#define mpz_abs G(abs)
#define mpz_and G(and)
#define mpz_ior G(ior)
#define mpz_xor G(xor)
#define mpz_pow_ui G(pow_ui)
#define mpz_cmp G(cmp)
#define mpz_cmp_si G(cmp_si)
#define mpz_cmp_ui G(cmp_ui)
#define mpz_sizeinbase G(sizeinbase)
#define mpz_set_str G(set_str)
#define mpz_get_str G(get_str)
#define mpz_out_str G(out_str)
#define mpz_sgn(z) ((z)->_mp_size < 0 ? -1 : (z)->_mp_size > 0)
