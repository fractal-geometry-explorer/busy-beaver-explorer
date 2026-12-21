#include "/home/user/bbe/tools/c/tm.h"
/* random C tapes; sample configs every S steps: print state, left (lo..head-1), right (head..hi) */
int main(int argc,char**argv){ tm_machine m; tm_parse("1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE",&m);
 long long T=atoll(argv[1]), N=atoll(argv[2]); int maxd=atoi(argv[3]), maxn=atoi(argv[4]); srand(atoi(argv[5])); int S=atoi(argv[6]);
 const char* dg[4]={"10","1","101","11"}; char buf[100000];
 for(long long tr=0;tr<T;tr++){ int len=0; buf[len++]='0'; int nd=1+rand()%maxd;
   for(int i=0;i<nd;i++){ int n=rand()%(maxn+1); if(rand()%3==0) n=rand()%3; for(int j=0;j<n;j++){buf[len++]='1';buf[len++]='1';buf[len++]='0';} int d=rand()%4; for(const char*c=dg[d];*c;c++) buf[len++]=*c; }
   tm_tape t; tm_tape_init(&t,1<<20); for(int i=0;i<len;i++) t.c[t.off+i]=buf[i]-'0'; t.lo=0;t.hi=len-1;t.head=0; int st=4;
   for(long long k=0;k<N;k++){ 
     if(k%S==S-1){ long long lo=t.lo, hi=t.hi; while(lo<t.head && !tm_get(&t,lo)) lo++; while(hi>t.head && !tm_get(&t,hi)) hi--;
       if(hi-lo<3000){ printf("%c ",'A'+st); for(long long p=lo;p<t.head;p++) putchar('0'+tm_get(&t,p)); printf(" | "); for(long long p=t.head;p<=hi;p++) putchar('0'+tm_get(&t,p)); putchar('\n'); } }
     if(!tm_step(&m,&t,&st)){ printf("HALT\n"); break;} }
   tm_tape_free(&t); }
}
