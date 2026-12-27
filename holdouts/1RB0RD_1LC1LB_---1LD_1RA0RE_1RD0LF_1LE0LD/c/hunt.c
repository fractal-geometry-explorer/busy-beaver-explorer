/* hunt STEPS [FLIP]: run from blank tape in a 2^20-cell window (about 10^9 steps a second) and list the tape around every place where A
 * meets 1100, the first four cells of the halting word 110001 (lean/HaltWord.lean).  FLIP changes the cell that many cells behind the
 * right end at step 10^8, which gives another run of the same active zone.  "HALT" if the machine halts. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned char u8;
#define W (1u<<20)
#define M (W-1)
static u8 t[W];static int nk;
int main(int c,char**v){long S=atof(v[1]);long fl=c>2?atol(v[2]):0;unsigned long h=W/2,hi=h;long k=0;int s=0;long ev=0;static struct{unsigned l,r;long n,first;}K[100000];
#define T(x) t[(x)&M]
long flipat=100000000;
while(k<S){
 if(fl&&k>=flipat){T(hi-fl)^=1;fl=0;}
 long e=k+1000000;
 for(;k<e;){ 
  switch(s){
  case 0: if(T(h)){ if(T(h+1)&&!T(h+2)&&!T(h+3)){ev++;unsigned l=0,r=0;for(int q=12;q>=1;q--)l=l*2+T(h-q);for(int q=0;q<12;q++)r=r*2+T(h+q);int i;for(i=0;i<nk;i++)if(K[i].l==l&&K[i].r==r)break;if(i==nk&&nk<99999){K[i].l=l;K[i].r=r;K[i].first=k;nk++;}K[i].n++;}
     T(h)=0;h++;s=3;}else{T(h)=1;h++;s=1;}break;
  case 1: if(T(h)){h--;}else{T(h)=1;h--;s=2;}break;
  case 2: if(T(h)){h--;s=3;}else{printf("HALT at step %ld flip %s\n",k,c>2?v[2]:"-");goto out;}break;
  case 3: if(T(h)){T(h)=0;h++;s=4;}else{T(h)=1;h++;s=0;}break;
  case 4: if(T(h)){T(h)=0;h--;s=5;}else{T(h)=1;h++;s=3;}break;
  case 5: if(T(h)){T(h)=0;h--;s=3;}else{T(h)=1;h--;s=4;}break;}
  k++; if(h>hi){hi=h;for(int q=0;q<1;q++)T(hi+20)=0;}
  if(hi-h>W-100){puts("window");return 1;}
 }}
out:printf("steps %ld front %ld events %ld kinds %d\n",k,(long)(hi-W/2),ev,nk);
for(int i=0;i<nk;i++){for(int q=11;q>=0;q--)putchar('0'+(K[i].l>>q&1));printf(" [A] ");for(int q=11;q>=0;q--)putchar('0'+(K[i].r>>q&1));printf("  %ld first %ld\n",K[i].n,K[i].first);}}
