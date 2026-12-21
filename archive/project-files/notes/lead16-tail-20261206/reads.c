// reads MACHINE T0 T1: simulate; from T0 to T1 print each read start: step, pos, (pos - PREpos) and the leftmost cell index
#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
int main(int argc,char**argv){ tm_machine m; tm_parse(argv[1],&m); long long T0=atoll(argv[2]),T1=atoll(argv[3]);
 tm_tape t; tm_tape_init(&t,1<<22); int st=0;
 for(long long k=1;k<=T1;k++){
   if(k>T0 && st==3){ long long h=t.head;
     if(tm_get(&t,h-1)==0&&tm_get(&t,h-2)==1&&tm_get(&t,h-3)==0) printf("%lld %lld %lld\n",k,h-t.lo,t.lo);
   }
   if(!tm_step(&m,&t,&st)){printf("HALT\n");return 0;}
 }
 return 0;}
