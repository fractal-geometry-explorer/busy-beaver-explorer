#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
/* win MACHINE MAX EVERY LEN: for windows [j*EVERY, j*EVERY+LEN], print every F entry: "step head lo tape(lo..hi)" ; window header "W j" */
int main(int c,char**v){tm_machine m;tm_parse(v[1],&m);long long N=atoll(v[2]),E=atoll(v[3]),L=atoll(v[4]);
tm_tape t;tm_tape_init(&t,1<<22);int st=0;long long ws=E,we=E+L;int inw=0;
for(long long k=1;k<=N;k++){if(!tm_step(&m,&t,&st)){printf("HALT %lld\n",k);return 0;}
 if(k==ws){printf("W %lld\n",k);inw=1;}
 if(inw&&st==5){printf("%lld %lld %lld ",k,t.head,t.lo);for(long long p=t.lo;p<=t.hi;p++)putchar('0'+tm_get(&t,p));putchar('\n');}
 if(k==we){inw=0;ws+=E;we+=E;fflush(stdout);}}}
