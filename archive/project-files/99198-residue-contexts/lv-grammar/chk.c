#include "/home/user/bbe/tools/c/tm.h"
/* read run sequences (one per line, run lengths), tape 0 1^a1 0 1^a2..., E at lo; run N steps; print HALT or each L-visit run seq (first V visits) */
int main(int argc,char**argv){ tm_machine m; tm_parse("1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE",&m); long long N=atoll(argv[1]); int V=atoi(argv[2]);
 char line[100000]; static char buf[1000000];
 while(fgets(line,sizeof line,stdin)){ int L=0; buf[L++]=0; char*p=line; int first=1;
   while(*p){ while(*p==' ') p++; if(*p=='\n'||!*p) break; int a=strtol(p,&p,10); if(!first) buf[L++]=0; for(int j=0;j<a;j++) buf[L++]=1; first=0; }
   tm_tape t; tm_tape_init(&t,1<<21); for(int i=0;i<L;i++) t.c[t.off+i]=buf[i]; t.lo=0;t.hi=L-1;t.head=0; int st=4; int nv=0;
   printf("T"); { for(int i=0;i<L;i++) ; } printf("\n");
   for(long long k=0;k<N;k++){ if(!tm_step(&m,&t,&st)){ printf("HALT\n"); break; }
     if(st==4 && t.head==t.lo && tm_get(&t,t.head)==0 && k>0){ if(++nv>V) break; long long hi=t.hi; while(hi>t.lo&&!tm_get(&t,hi)) hi--; long long q=t.lo+1; printf("V");
      while(q<=hi){ if(!tm_get(&t,q)){ long long z=0; while(q<=hi&&!tm_get(&t,q)){z++;q++;} if(z>1) printf(" Z%lld",z); continue;} long long a=0; while(q<=hi&&tm_get(&t,q)){a++;q++;} printf(" %lld",a);} printf("\n"); } }
   tm_tape_free(&t); }
}
