#include "/home/user/bbe/tools/c/tm.h"
/* random words w with no "00", starting with 1; run from E at lo on "0 w"; count halts; also check L-visit tapes stay no-00 */
int main(int argc,char**argv){ tm_machine m; tm_parse("1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE",&m);
 long long T=atoll(argv[1]),N=atoll(argv[2]); int maxlen=atoi(argv[3]); srand(atoi(argv[4])); double p1=atof(argv[5]);
 long long halts=0, viol=0; char buf[10000];
 for(long long tr=0;tr<T;tr++){ int len=1+rand()%maxlen; buf[0]='0'; int prev=0; for(int i=1;i<=len;i++){ int b = (prev==0)?1: ((rand()/(double)RAND_MAX)<p1); if(i==1) b=1; buf[i]='0'+b; prev=b; } int L=len+1;
   tm_tape t; tm_tape_init(&t,1<<20); for(int i=0;i<L;i++) t.c[t.off+i]=buf[i]-'0'; t.lo=0;t.hi=L-1;t.head=0; int st=4;
   for(long long k=0;k<N;k++){ if(!tm_step(&m,&t,&st)){ halts++; if(halts<10){buf[L]=0; printf("HALT %lld from %s\n",k,buf);} break;}
     if(st==4 && t.head==t.lo && tm_get(&t,t.head)==0 && k>0){ long long hi=t.hi; while(hi>t.lo&&!tm_get(&t,hi)) hi--; for(long long p=t.lo+1;p<hi;p++) if(!tm_get(&t,p)&&!tm_get(&t,p+1)){viol++; if(viol<5){printf("VIOL at %lld\n",k);} k=N; break;} } }
   tm_tape_free(&t); }
 printf("trials %lld halts %lld violations %lld\n",T,halts,viol); }
