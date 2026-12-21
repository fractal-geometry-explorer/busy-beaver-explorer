/* ks MAXSTEPS skip: at each F-at-left-end event print step and tape as runs: tokens r (run of 1s) separated by single 0s; multiple zeros printed as z<n> */
#include "/home/user/wt/m06/tools/c/tm.h"
int main(int argc,char**argv){
  tm_machine m; tm_parse("1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD",&m); long long max=atoll(argv[1]); long long skip=atoll(argv[2]);
  tm_tape t; tm_tape_init(&t,1<<22); int st=0; long long ev=0;
  for(long long k=1;k<=max;k++){
    if(!tm_step(&m,&t,&st)){printf("halted %lld\n",k);return 0;}
    if(st==5&&t.head==t.lo){ ev++; if(ev%skip) continue;
      printf("%lld %lld:",k,ev);
      long long p=t.lo; // head on 0 at lo
      long long run=0, zr=0;
      for(p=t.lo;p<=t.hi;p++){int c=tm_get(&t,p);
        if(c){ if(zr>1) printf(" z%lld",zr); else if(zr==1 && run==0 && p>t.lo+1) ; zr=0; run++; }
        else { if(run){printf(" %lld",run); run=0;} zr++; }
      }
      if(run)printf(" %lld",run); if(zr) printf(" |z%lld",zr);
      printf("\n");
    }
  }
}
