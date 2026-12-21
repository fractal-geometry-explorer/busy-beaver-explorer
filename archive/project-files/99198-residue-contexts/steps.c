#include "/home/user/bbe/tools/c/tm.h"
int main(int argc,char**argv){ tm_machine m; tm_parse("1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE",&m); int S=argv[1][0]-'A'; long long N=atoll(argv[2]);
  tm_tape t; tm_tape_init(&t,1<<20); long long p=0;
  for(int i=3;i<argc;i++){ long long b=atoll(argv[i]); for(long long j=0;j<b;j++){ t.c[p+t.off]=1; p++; } if(i<argc-1){ p++; } }
  t.lo=0; t.hi=p-1; t.head=p-1; int st=S;
  for(long long k=0;k<N;k++){ printf("%5lld %c ",k,'A'+st); for(long long q=t.lo-2;q<=t.hi+2;q++){ if(q==t.head) printf("[%d]",tm_get(&t,q)); else printf("%d",tm_get(&t,q)); } printf("\n"); if(!tm_step(&m,&t,&st)){printf("HALT\n");return 0;} }
}
