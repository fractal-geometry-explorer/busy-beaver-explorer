#include "/home/user/wt/m06/tools/c/tm.h"
int main(int argc,char**argv){
  tm_machine m; tm_parse("1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD",&m); long long max=atoll(argv[1]); long long a=atoll(argv[2]); int thr=atoi(argv[3]); int lim=atoi(argv[4]);
  tm_tape t; tm_tape_init(&t,1<<22); int st=0; long long ev=0; int dir=0; long long last=0,cnt=0;
  for(long long k=1;k<=max;k++){
    long long h0=t.head;
    if(!tm_step(&m,&t,&st)){printf("halted %lld\n",k);return 0;}
    int d=t.head>h0?1:-1;
    if(ev==a&&d!=dir){ if(llabs(h0-last)>thr){ printf("%lld(%lld) ",h0,k); if(++cnt>lim) {printf("\n");return 0;} } last=h0; }
    dir=d;
    if(st==5&&t.head==t.lo){ ev++; if(ev>a){printf("\n");return 0;}}
  }
}
