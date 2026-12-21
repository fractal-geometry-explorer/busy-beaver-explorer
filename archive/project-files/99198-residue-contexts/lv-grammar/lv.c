#include "/home/user/bbe/tools/c/tm.h"
/* random counter tapes; print each L-visit tape (E at lo reading 0) as a 0/1 string, up to NV visits or N steps */
int main(int argc,char**argv){ tm_machine m; tm_parse("1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE",&m);
 long long T=atoll(argv[1]), N=atoll(argv[2]); int maxd=atoi(argv[3]), maxn=atoi(argv[4]); srand(atoi(argv[5])); int NV=atoi(argv[6]);
 const char* dg[4]={"10","1","101","11"}; char buf[100000];
 for(long long tr=0;tr<T;tr++){ int len=0; buf[len++]='0'; int nd=1+rand()%maxd;
   for(int i=0;i<nd;i++){ int n=rand()%(maxn+1); if(rand()%3==0) n=rand()%3; for(int j=0;j<n;j++){buf[len++]='1';buf[len++]='1';buf[len++]='0';} int d=rand()%4; for(const char*c=dg[d];*c;c++) buf[len++]=*c; }
   buf[len]=0; printf("T %s\n",buf);
   tm_tape t; tm_tape_init(&t,1<<20); for(int i=0;i<len;i++) t.c[t.off+i]=buf[i]-'0'; t.lo=0;t.hi=len-1;t.head=0; int st=4; int nv=0;
   for(long long k=0;k<N;k++){ if(!tm_step(&m,&t,&st)){ printf("HALT\n"); break;}
     if(st==4 && t.head==t.lo && tm_get(&t,t.head)==0){ if(++nv>NV) break; long long hi=t.hi; while(hi>t.lo && !tm_get(&t,hi)) hi--; if(hi-t.lo>20000) break; printf("V "); for(long long p=t.lo;p<=hi;p++) putchar('0'+tm_get(&t,p)); putchar('\n'); } }
   tm_tape_free(&t); }
}
