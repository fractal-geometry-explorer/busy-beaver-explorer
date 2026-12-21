#include "/home/user/bbe/tools/c/tm.h"
/* random counter tapes: 0 [ (110)^{n_i} d_i ]* , d in {10,1,101,11}, start E at lo on the 0; run N steps; report halts */
int main(int argc,char**argv){ tm_machine m; tm_parse("1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE",&m);
 long long T=atoll(argv[1]), N=atoll(argv[2]); int maxd=atoi(argv[3]), maxn=atoi(argv[4]); srand(atoi(argv[5]));
 const char* dg[4]={"10","1","101","11"}; long long halts=0;
 char buf[100000];
 for(long long tr=0;tr<T;tr++){ int len=0; buf[len++]='0'; int nd=1+rand()%maxd; char desc[2000]; int dl=0;
   for(int i=0;i<nd;i++){ int n=rand()%(maxn+1); if(rand()%3==0) n=rand()%3; for(int j=0;j<n;j++){buf[len++]='1';buf[len++]='1';buf[len++]='0';} int d=rand()%4; for(const char*c=dg[d];*c;c++) buf[len++]=*c; dl+=sprintf(desc+dl," %d:%s",n,dg[d]); }
   tm_tape t; tm_tape_init(&t,1<<16); for(int i=0;i<len;i++) t.c[t.off+i]=buf[i]-'0'; t.lo=0;t.hi=len-1;t.head=0; int st=4; long long k;
   for(k=0;k<N;k++){ if(!tm_step(&m,&t,&st)){ halts++; if(halts<=15) printf("HALT step %lld:%s\n",k,desc); break;} }
   tm_tape_free(&t);
 }
 printf("trials %lld halts %lld\n",T,halts); }
