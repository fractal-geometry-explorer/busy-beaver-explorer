#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
/* fr MACHINE FROM TO: at each F entry print step, head, left 8 cells, right side to hi */
int main(int c,char**v){tm_machine m;tm_parse(v[1],&m);long long a=atoll(v[2]),b=atoll(v[3]);
tm_tape t;tm_tape_init(&t,1<<22);int st=0;for(long long k=1;k<=b;k++){if(!tm_step(&m,&t,&st)){printf("HALT %lld\n",k);return 0;}
 if(st==5&&k>=a){printf("%lld %lld ",k,t.head);for(long long p=t.head-8;p<t.head;p++)putchar('0'+tm_get(&t,p));putchar(' ');for(long long p=t.head;p<=t.hi;p++)putchar('0'+tm_get(&t,p));putchar('\n');}}}
