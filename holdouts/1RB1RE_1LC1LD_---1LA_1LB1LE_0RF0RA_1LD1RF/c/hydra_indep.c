// Independent implementation: H(x)=floor(3x/2). f(x,k,w) = H^k(x) mod 2^w (x only mod 2^(k+w) used).
// Uses H^k(2^k q + r) = 3^k q + H^k(r)  and locality.  Written without looking at the Yeyito engine.
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
#define MAXP 200
static mpz_t P3[MAXP]; static uint64_t P3k[MAXP]; static int np=0;
static mpz_srcptr pow3(uint64_t k){ for(int i=0;i<np;i++) if(P3k[i]==k) return P3[i];
  mpz_init(P3[np]); mpz_ui_pow_ui(P3[np],3,k); P3k[np]=k; return P3[np++]; }
static u128 mpz_low128(mpz_srcptr x){ size_t n=mpz_size(x); u128 r=0;
  if(n>0) r=mpz_getlimbn(x,0); if(n>1) r|=((u128)mpz_getlimbn(x,1))<<64; return r; }
static void set128(mpz_t z,u128 v){ mpz_set_ui(z,(uint64_t)(v>>64)); mpz_mul_2exp(z,z,64); mpz_add_ui(z,z,(uint64_t)v); }
// out = H^k(x) mod 2^w ; x>=0
static void f(mpz_t out, mpz_srcptr x, uint64_t k, uint64_t w){
  if(k<=64){
    mpz_t q; mpz_init(q); mpz_tdiv_q_2exp(q,x,k);
    u128 r = mpz_low128(x) & ((((u128)1)<<k)-1);   // k<=64 so mask ok (k==64 handled since u128)
    for(uint64_t i=0;i<k;i++) r = r + (r>>1);       // exact, r < 2^(1.585k) < 2^128
    mpz_t h; mpz_init(h); set128(h,r);
    mpz_fdiv_r_2exp(q,q,w);
    mpz_mul(out,q,pow3(k));
    mpz_add(out,out,h); mpz_fdiv_r_2exp(out,out,w);
    mpz_clear(q); mpz_clear(h); return;
  }
  uint64_t k1 = (k/2+63)/64*64; if(k1>=k) k1=k-64; uint64_t k2=k-k1;
  mpz_t q,r,h,y; mpz_inits(q,r,h,y,NULL);
  mpz_fdiv_r_2exp(r,x,k1); mpz_tdiv_q_2exp(q,x,k1); mpz_fdiv_r_2exp(q,q,k2+w);
  f(h,r,k1,k2+w);                       // H^k1(r) mod 2^(k2+w)
  mpz_mul(y,q,pow3(k1)); mpz_add(y,y,h); mpz_fdiv_r_2exp(y,y,k2+w);
  mpz_clears(q,r,h,NULL);
  f(out,y,k2,w); mpz_clear(y);
}
int main(int argc,char**argv){
  uint64_t n=strtoull(argv[1],0,10); uint64_t x0 = argc>2? strtoull(argv[2],0,10):10; int naive = argc>3;
  mpz_t x,o; mpz_init_set_ui(x,x0); mpz_init(o);
  if(naive){ mpz_t t; mpz_init(t); for(uint64_t i=0;i<n;i++){ mpz_tdiv_q_2exp(t,x,1); mpz_add(x,x,t);} mpz_fdiv_r_2exp(o,x,64); }
  else f(o,x,n,64);
  printf("%llu %016lx\n",(unsigned long long)n, (unsigned long)mpz_get_ui(o)); return 0;
}
