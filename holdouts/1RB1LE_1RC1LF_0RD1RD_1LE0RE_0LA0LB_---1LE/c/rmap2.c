#include "../../../tools/c/tm.h"
/* build: gcc -O2 -o rmap2 rmap2.c  (used by py/listscan.py) */
/* rmap2 b0 b1 ... (cells): D on last cell of 1^b0 0 1^b1 ... ; run to next D-visit of the right end reading 1 (print list),
   HALT, or BOUNCER: an E-visit of lo reading 0 with tape exactly 0 (110)^n 1 (n>=1). MAXSTEPS env. */
static int isb(tm_tape*t){ long long p=t->lo+1; long long n=0; while(p+2<=t->hi && tm_get(t,p)==1&&tm_get(t,p+1)==1&&tm_get(t,p+2)==0){n++;p+=3;}
  return n>=1 && p==t->hi && tm_get(t,p)==1; }
int main(int argc,char**argv){ tm_machine m; tm_parse("1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE",&m); long long max=getenv("MAXSTEPS")?atoll(getenv("MAXSTEPS")):100000000000LL;
  tm_tape t; tm_tape_init(&t,1<<22); long long p=0;
  for(int i=1;i<argc;i++){ long long b=atoll(argv[i]); for(long long j=0;j<b;j++){ t.c[p+t.off]=1; p++; } if(i<argc-1){ p++; } }
  t.lo=0; t.hi=p-1; t.head=p-1; int st=3; long long k=0; int away=0;
  while(k<max){ k++; if(!tm_step(&m,&t,&st)){ printf("HALT %lld\n",k); return 0;}
    if(t.head<t.hi-2) away=1;
    if(st==4 && t.head==t.lo && tm_get(&t,t.head)==0 && isb(&t)){ printf("BOUNCER %lld\n",k); return 0; }
    if(away && st==3 && t.head==t.hi && tm_get(&t,t.head)==1){
      printf("%lld :",k); long long q=t.lo; while(q<=t.hi){ int v=tm_get(&t,q); long long r=q; while(r<=t.hi&&tm_get(&t,r)==v) r++; if(v) printf(" %lld",r-q); else if(r-q>1) printf(" 0^%lld",r-q); q=r;} printf("\n"); return 0; } }
  printf("MAX\n"); return 0; }
