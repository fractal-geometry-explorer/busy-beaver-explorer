#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]);
 tm_tape t; tm_tape_init(&t,1<<20); int st=0; long long i;
 for(i=0;i<N;i++){ if(!tm_step(&m,&t,&st)){printf("HALT %lld\n",i+1);return 0;} }
 long long lo=t.lo<t.head?t.lo:t.head, hi=t.hi>t.head?t.hi:t.head;
 printf("%lld %lld ",t.head-lo, (long long)st); for(long long x=lo;x<=hi;x++) putchar('0'+((x>=t.lo&&x<=t.hi)?t.c[x+t.off]:0)); printf("\n");}
