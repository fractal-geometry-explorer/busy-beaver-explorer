// Measure the true period of a slow translated cycler.
// Regenerates machine #s (N states, seed as in tmlate), runs it plainly to T steps,
// records every new-edge visit (head reaching a new leftmost or rightmost cell) after time
// TL, in the direction with more such events. Tokens = (state, steps since previous edge visit).
// The minimal period of the token sequence (prefix function) gives the cycle period; the
// start of periodicity is found by scanning back from the end.
// usage: period N s seed TL T
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
typedef struct { uint64_t *tok; long *t; long n, cap; } Seq;
static void push(Seq *q, uint64_t tok, long t){ if(q->n==q->cap){q->cap=q->cap?2*q->cap:1<<20; q->tok=realloc(q->tok,8*q->cap); q->t=realloc(q->t,8*q->cap);} q->tok[q->n]=tok; q->t[q->n]=t; q->n++; }
int main(int argc,char**argv){
  long N=atol(argv[1]), S=atol(argv[2]); rs=strtoull(argv[3],0,10)*0x2545F4914F6CDD1DULL+12345;
  long TL=atol(argv[4]), T=atol(argv[5]);
  uint8_t *wr=malloc(2*N),*mv=malloc(2*N); int32_t *nx=malloc(8*N);
  for(long s=0;s<=S;s++) for(long i=0;i<2*N;i++){ uint64_t r=below(4*(uint64_t)N); wr[i]=r&1; mv[i]=(r>>1)&1; nx[i]=(int32_t)(r>>2); }
  long HALF=600000000; uint8_t *tape=calloc(2*HALF+16,1); long ORG=HALF+8;
  long pos=0,lo=0,hi=0; int st=0; Seq R={0},L={0}; long lastR=TL,lastL=TL;
  for(long t=0;t<T;t++){
    if(pos>hi){hi=pos; if(t>=TL){push(&R,((uint64_t)st<<40)^(uint64_t)(t-lastR),t); lastR=t;}}
    if(pos<lo){lo=pos; if(t>=TL){push(&L,((uint64_t)st<<40)^(uint64_t)(t-lastL),t); lastL=t;}}
    int sym=tape[ORG+pos]; long i=2*st+sym; tape[ORG+pos]=wr[i]; pos+=mv[i]?1:-1; st=nx[i];
    if(pos<=-HALF+8||pos>=HALF-8){ printf("tape limit at t=%ld\n",t); return 0; }
  }
  Seq *q = R.n>L.n ? &R : &L;
  long n=q->n; printf("edge visits after TL: right %ld, left %ld; using %s\n",R.n,L.n,q==&R?"right":"left");
  if(n<10){ printf("too few\n"); return 0; }
  // minimal period of the second half via prefix function
  long a=n/2, m=n-a; long *pi=malloc(8*m); pi[0]=0;
  for(long k=1;k<m;k++){ long j=pi[k-1]; while(j>0 && q->tok[a+k]!=q->tok[a+j]) j=pi[j-1]; if(q->tok[a+k]==q->tok[a+j]) j++; pi[k]=j; }
  long lam=m-pi[m-1];
  if(lam>=m){ printf("no period found within second half (%ld edge visits)\n",m); return 0; }
  long i0=n-1-lam; while(i0>0 && q->tok[i0-1]==q->tok[i0-1+lam]) i0--;
  long per_steps=q->t[n-1]-q->t[n-1-lam];
  printf("period: %ld edge visits = %ld steps; drift %ld cells per period; periodic from step %ld; earliest possible detection ~ %ld\n",
         lam, per_steps, lam, q->t[i0], q->t[i0]+per_steps);
}
