#include "/home/user/wt/m06/tools/c/tm.h"
/* print hi changes, and for events in [a,b] print turning points of the head */
int main(int argc,char**argv){
  tm_machine m; tm_parse("1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD",&m); long long max=atoll(argv[1]); long long a=atoll(argv[2]),b=atoll(argv[3]);
  tm_tape t; tm_tape_init(&t,1<<22); int st=0; long long ev=0; long long hi=0; long long prevh=0; int dir=0; long long cnt=0;
  for(long long k=1;k<=max;k++){
    long long h0=t.head;
    if(!tm_step(&m,&t,&st)){printf("halted %lld\n",k);return 0;}
    int d=t.head>h0?1:-1;
    if(ev>=a&&ev<=b&&d!=dir){ if(cnt++<400) printf("  turn at %lld step %lld st %c\n",h0,k,'A'+st); }
    dir=d;
    if(t.hi!=hi){ printf("hi %lld at step %lld ev %lld\n",t.hi,k,ev); hi=t.hi;}
    if(st==5&&t.head==t.lo){ ev++; if(ev>b) return 0;}
  }
}
