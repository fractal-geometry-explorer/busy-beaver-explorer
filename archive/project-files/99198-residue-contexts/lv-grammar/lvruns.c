#include "/home/user/bbe/tools/c/tm.h"
/* from a D-form list (args: block cells) or from blank (no args), print the 1-run sequence at every L-visit (E at lo reading 0), every K-th visit */
int main(int argc,char**argv){ tm_machine m; tm_parse("1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE",&m); long long N=atoll(argv[1]); int K=atoi(argv[2]);
  tm_tape t; tm_tape_init(&t,1<<22); long long p=0; int st=0;
  if(argc>3){ for(int i=3;i<argc;i++){ long long b=atoll(argv[i]); for(long long j=0;j<b;j++){ t.c[p+t.off]=1; p++; } if(i<argc-1){ p++; } } t.lo=0;t.hi=p-1;t.head=p-1; st=3; }
  long long nv=0;
  for(long long k=0;k<N;k++){ if(!tm_step(&m,&t,&st)){ printf("HALT\n"); return 0; }
    if(st==4 && t.head==t.lo && tm_get(&t,t.head)==0){ if(nv++%K) continue; long long hi=t.hi; while(hi>t.lo&&!tm_get(&t,hi)) hi--; long long q=t.lo+1; printf("V");
      while(q<=hi){ if(!tm_get(&t,q)){ long long z=0; while(q<=hi&&!tm_get(&t,q)){z++;q++;} if(z>1) printf(" Z%lld",z); continue;} long long a=0; while(q<=hi&&tm_get(&t,q)){a++;q++;} printf(" %lld",a);} printf("\n"); } }
}
