#include "/home/user/wt/m06/tools/c/tm.h"
int main(int argc,char**argv){
  tm_machine m; tm_parse("1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD",&m); long long max=atoll(argv[1]); long long a=atoll(argv[2]),b=atoll(argv[3]); int W=atoi(argv[4]);
  tm_tape t; tm_tape_init(&t,1<<22); int st=0; long long ev=0;
  for(long long k=1;k<=max;k++){
    if(!tm_step(&m,&t,&st)){printf("halted %lld\n",k);return 0;}
    if(st==5&&t.head==t.lo){ ev++; if(ev<a) continue; if(ev>b) return 0;
      printf("%5lld %10lld lo=%lld hi=%lld: ",ev,k,t.lo,t.hi);
      for(long long p=t.hi-W+1;p<=t.hi;p++) putchar('0'+tm_get(&t,p)); printf("\n");
    }
  }
}
