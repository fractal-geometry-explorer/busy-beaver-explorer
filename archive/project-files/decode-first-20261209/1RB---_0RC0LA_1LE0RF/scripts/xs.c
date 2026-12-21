/* xs UNITSTRING TAILCELLS MAXSTEPS: start F>0 then units (1=111,0=110), then raw tail cells; print at F-left events following a change of hi */
#include "/home/user/wt/m06/tools/c/tm.h"
void dump(tm_tape*t,long long ev,long long k){
  printf("ev %lld step %lld lo %lld hi %lld: ",ev,k,t->lo,t->hi);
  long long run=0; int z=0;
  for(long long p=t->lo+1;p<=t->hi;p++){int c=tm_get(t,p); if(c){run++;} else { if(run%3==2){for(int i=0;i<run/3;i++)putchar('1');putchar('0');} else printf("[%lld/0]",run); run=0;}}
  if(run) printf("[%lld]",run);
  printf("\n");
}
int main(int argc,char**argv){
  tm_machine m; tm_parse("1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD",&m);
  const char*u=argv[1]; const char*tl=argv[2]; long long max=atoll(argv[3]); int every=argc>4?atoi(argv[4]):0;
  tm_tape t; tm_tape_init(&t,1<<24); int st=5; long long p=1;
  for(const char*q=u;*q;q++){ t.c[t.off+p]=1;t.c[t.off+p+1]=1;t.c[t.off+p+2]=(*q=='1'); p+=3;}
  for(const char*q=tl;*q;q++){ t.c[t.off+p]=*q-'0'; p++;}
  t.hi=p-1; t.lo=0; t.head=0;
  long long ev=0,hi=t.hi; int flag=1;
  for(long long k=1;k<=max;k++){
    if(!tm_step(&m,&t,&st)){printf("HALT at step %lld ev %lld\n",k,ev); dump(&t,ev,k); return 0;}
    if(t.hi!=hi){hi=t.hi;flag=1;}
    if(st==5&&t.head==t.lo){ ev++; if(flag||(every&&ev%every==0)){dump(&t,ev,k);flag=0;} }
  }
  printf("end ev %lld\n",ev);
}
