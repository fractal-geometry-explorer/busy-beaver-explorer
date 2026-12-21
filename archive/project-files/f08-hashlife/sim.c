#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]); long long every=atoll(v[3]);
 tm_tape t; tm_tape_init(&t,1<<20); int st=0; long long minp=0;
 for(long long i=0;i<N;i++){ if(!tm_step(&m,&t,&st)){printf("HALT %lld\n",i);break;}
   if(t.head<minp){minp=t.head; if(every<0){printf("%lld L%lld ",i,t.head); tm_print(&m,&t,st,stdout);}}
   if(every>0 && i%every==0){printf("%lld ",i); tm_print(&m,&t,st,stdout);} }
}
