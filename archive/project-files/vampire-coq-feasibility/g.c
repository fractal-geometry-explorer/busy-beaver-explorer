#include <stdio.h>
#include <time.h>
#include "/home/user/busy-beaver-explorer/bb6-vampire-family/c/mini_gmp_decl.h"
int main(){ mpz_t a,b,c; mpz_init(a);mpz_init(b);mpz_init(c);
 mpz_ui_pow_ui(a,3,82000000); mpz_ui_pow_ui(b,3,82000001);
 clock_t t=clock(); mpz_mul(c,a,b); printf("%zu bits %.2f s\n", mpz_sizeinbase(c,2),(double)(clock()-t)/CLOCKS_PER_SEC); }
