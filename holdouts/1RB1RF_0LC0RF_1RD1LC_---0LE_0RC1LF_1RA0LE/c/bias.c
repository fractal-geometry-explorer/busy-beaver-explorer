/* bias.c: is the exact middle d = 0 hit less often than its neighbours, from random tapes?
 *
 *   ./bias STARTS RULES SEED BURNIN XMAX
 *
 * STARTS random tapes B(x, y) with 1000 <= x < 1000 + XMAX, y < 3 XMAX (xorshift64, SEED); each runs RULES rules of
 * the rule form (as c/rounds.c), stopping at a halt. Counts, after BURNIN rules, the landings with y odd and x >= 16 at
 * each even d = y - (2x + 1) in [-16, 16]; d = 0 is a halt, so its count is the number of orbits that halted there.
 * x grows by about one per rule, so x stays near XMAX/2 over the run: XMAX sets the scale being tested.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
static uint64_t s; static uint64_t rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
int main(int c,char**v){long starts=atol(v[1]),R=atol(v[2]),B=atol(v[4]);s=strtoull(v[3],0,10);uint64_t XM=strtoull(v[5],0,10);long cnt[33]={0},halts=0;
 for(long k=0;k<starts;k++){uint64_t x=1000+rnd()%XM,y=rnd()%(3*XM);
  for(long r=0;r<R;r++){uint64_t p=y&1,h=y>>1,nx,ny;
   if(!p){ if(x>=h){nx=2*h+2;ny=2*x-2*h;} else if(x+1<h){nx=2*x+2;ny=2*h-2*x-3;} else {nx=2*x+1;ny=0;} }
   else { if(x>h+1){nx=2*h+4;ny=2*x-2*h-4;} else if(x==h+1){nx=2;ny=4*x-2;} else if(x<h){nx=2*x+2;ny=2*h-2*x-2;} else {halts++;break;} }
   x=nx;y=ny; if(x>(1ull<<40)) break;
   if(r>=B&&(y&1)&&x>=16){long d=(long)y-(long)(2*x+1); if(d>=-16&&d<=16) cnt[d+16]++;}}}
 printf("halts %ld\n",halts);for(int i=0;i<33;i+=2)printf("%d:%ld ",i-16,cnt[i]);printf("\n");}
