#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
/* dump MACHINE STEP: print "headindex tape" (tape from lo to hi) and state after STEP steps */
int main(int c,char**v){tm_machine m;tm_parse(v[1],&m);long long b=atoll(v[2]);
tm_tape t;tm_tape_init(&t,1<<22);int st=0;for(long long k=1;k<=b;k++){if(!tm_step(&m,&t,&st)){printf("HALT %lld\n",k);return 0;}}
printf("%c %lld ",'A'+st,t.head-t.lo);for(long long p=t.lo;p<=t.hi;p++)putchar('0'+tm_get(&t,p));putchar('\n');}
