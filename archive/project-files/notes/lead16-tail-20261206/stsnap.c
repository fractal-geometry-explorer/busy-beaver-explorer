// stsnap MACHINE T0 T1: print "step state head lo tape" for each step in [T0,T1]
#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
int main(int argc,char**argv){ tm_machine m; tm_parse(argv[1],&m); long long T0=atoll(argv[2]),T1=atoll(argv[3]);
 tm_tape t; tm_tape_init(&t,1<<22); int st=0;
 for(long long k=0;k<=T1;k++){
   if(k>=T0){ printf("%lld %c %lld %lld ",k,'A'+st,t.head-t.lo,t.lo); for(long long p=t.lo;p<=t.hi;p++) putchar('0'+tm_get(&t,p)); putchar('\n'); }
   if(!tm_step(&m,&t,&st)){printf("HALT\n");return 0;}
 }
 return 0;}
