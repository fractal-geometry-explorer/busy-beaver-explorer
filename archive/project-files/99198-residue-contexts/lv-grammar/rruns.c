#include "/home/user/bbe/tools/c/tm.h"
/* random tapes 0 1^a1 0 1^a2 0 ... with a_i drawn from SET (string of digits); run from E at lo; count halts; check L-visit tapes keep all closed 1-runs in SET (the last run may be anything? report) */
int inset(const char*S,long long a){ for(const char*c=S;*c;c++) if(*c-'0'==a) return 1; return 0; }
int main(int argc,char**argv){ tm_machine m; tm_parse("1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE",&m);
 long long T=atoll(argv[1]),N=atoll(argv[2]); int maxr=atoi(argv[3]); srand(atoi(argv[4])); const char*S=argv[5]; int ns=strlen(S);
 long long halts=0, viol=0; static char buf[100000];
 for(long long tr=0;tr<T;tr++){ int nr=1+rand()%maxr; int L=0; buf[L++]='0'; for(int i=0;i<nr;i++){ int a=S[rand()%ns]-'0'; for(int j=0;j<a;j++) buf[L++]='1'; if(i<nr-1) buf[L++]='0'; }
   tm_tape t; tm_tape_init(&t,1<<21); for(int i=0;i<L;i++) t.c[t.off+i]=buf[i]-'0'; t.lo=0;t.hi=L-1;t.head=0; int st=4;
   for(long long k=0;k<N;k++){ if(!tm_step(&m,&t,&st)){ halts++; if(halts<6){buf[L]=0; printf("HALT %lld from %s\n",k,buf);} break;}
     if(st==4 && t.head==t.lo && tm_get(&t,t.head)==0 && k>0){ long long hi=t.hi; while(hi>t.lo&&!tm_get(&t,hi)) hi--; long long p=t.lo+1; int bad=0;
        while(p<=hi){ if(!tm_get(&t,p)){ if(p+1<=hi && !tm_get(&t,p+1)) bad=1; p++; continue;} long long a=0; while(p<=hi&&tm_get(&t,p)){a++;p++;} if(!inset(S,a)) {bad=2; if(viol<6){ printf("run %lld not in set at step %lld, cells to right end %lld: ",a,k,hi-p+1); for(long long q=t.lo;q<=hi;q++) putchar(48+tm_get(&t,q)); printf("  from %.*s\n",L,buf);} } }
        if(bad){viol++; break;} } }
   tm_tape_free(&t); }
 printf("set %s trials %lld halts %lld violations %lld\n",S,T,halts,viol); }
