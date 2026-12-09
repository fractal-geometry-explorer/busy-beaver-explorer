/* counter MAXSTEPS [FROMSWEEP]: direct run from blank tape; at each return of the head to the left end in state F,
   read the tape as 3-cell units P=111, Q=110 and check that it has the form of Counter.lean,
       F>0 Q (PQ)^n  lam  digits(up to 62, Manchester: QP=1, PQ=0, least significant first)  rest
   with lam cycling QQ -> PPQ -> QP -> PPP -> QQ as the rules S0..S3 say: n grows by one at S1 and S3, the 64-digit
   value grows by one at S3, and the rest of the tape is unchanged.  Prints the sweeps checked, the first and last
   (n, value), and every sweep where the form breaks (a phase change of the counter). */
#include "../../../tools/c/tm.h"
static unsigned long long hashrest(tm_tape*t,long long p){unsigned long long h=1469598103934665603ULL;for(;p<=t->hi;p++){h^=(unsigned)tm_get(t,p)+1;h*=1099511628211ULL;}return h;}
static int unit(tm_tape*t,long long p){int a=tm_get(t,p),b=tm_get(t,p+1),c=tm_get(t,p+2); if(a&&b) return c?1:0; return -1;}
int main(int argc,char**argv){
  tm_machine m; tm_parse("1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD",&m); long long max=atoll(argv[1]); long long from=argc>2?atoll(argv[2]):0;
  tm_tape t; tm_tape_init(&t,1<<22); int st=0; long long ev=0, ok=0, breaks=0;
  int plam=-1; long long pn=0; unsigned long long pv=0, ph=0; long long firstev=-1; long long fn=0; unsigned long long fv=0;
  for(long long k=1;k<=max;k++){
    if(!tm_step(&m,&t,&st)){printf("halted %lld\n",k);return 0;}
    if(st==5&&t.head==t.lo){ ev++; if(ev<from) continue;
      long long p=t.lo+1; int good=(tm_get(&t,t.lo)==0)&&unit(&t,p)==0; p+=3; long long n=0;
      while(good&&unit(&t,p)==1&&unit(&t,p+3)==0){n++;p+=6;}
      int lam=-1; /* 0:QQ 1:PPQ 2:QP 3:PPP */
      if(good){int u0=unit(&t,p),u1=unit(&t,p+3),u2=unit(&t,p+6);
        if(u0==0&&u1==0){lam=0;p+=6;} else if(u0==1&&u1==1&&u2==0){lam=1;p+=9;} else if(u0==0&&u1==1){lam=2;p+=6;} else if(u0==1&&u1==1&&u2==1){lam=3;p+=9;} }
      unsigned long long v=0; if(lam<0) good=0;
      int width=0;
      for(int i=0;i<62&&good;i++){int a=unit(&t,p),b=unit(&t,p+3); if(a==0&&b==1) v|=1ULL<<i; else if(!(a==1&&b==0)) break; p+=6; width++;}
      if(width<1) good=0;
      unsigned long long h=good?hashrest(&t,p):0;
      int follows=0;
      if(good&&plam>=0){
        if(lam==(plam+1)%4 && h==ph){
          long long en=pn+((plam==1||plam==3)?1:0); unsigned long long evv=pv+(plam==3?1:0);
          follows=(n==en&&v==evv);
        }
      }
      if(good&&(plam<0||follows)){ ok++; if(firstev<0){firstev=ev;fn=n;fv=v;} }
      else { breaks++; if(breaks<=20) printf("form starts/breaks at sweep %lld step %lld (good=%d lam=%d n=%lld)\n",ev,k,good,lam,n); }
      plam=good?lam:-1; pn=n; pv=v; ph=h;
    }
  }
  printf("sweeps %lld..%lld: %lld follow the rules S0-S3 (first checked sweep %lld: n=%lld value=%llu; last: n=%lld value=%llu), %lld breaks\n",from,ev,ok,firstev,fn,fv,pn,pv,breaks);
  return 0;
}
