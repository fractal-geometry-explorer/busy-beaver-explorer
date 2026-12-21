#include "tm.h"
// rnd11 MACHINE TRIALS STEPS NSMAX SEED: D-turn tape built right to left: last pair defect, bulk lattice (hi anchored),
// then up to NSMAX extra segments; boundary gap = 1 mod 3 and >= 7, or 2 mod 3 and >= 11; inside segments gaps multiple of 3
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); int T=atoi(v[2]); long long N=atoll(v[3]); int NS=atoi(v[4]); srand(atoi(v[5]));
 long long SZ=1<<23; unsigned char*t=malloc(SZ); int halts=0; int maxw=0; long long tv=0;
 for(int tr=0;tr<T;tr++){ memset(t,0,SZ); int np=60+rand()%400; long long lo=SZ/2; long long hi=lo+2*np-1;
  for(int i=0;i<np;i++){t[lo+2*i]=1;t[lo+2*i+1]=0;}
  int i=np-1; t[lo+2*i]=0; i-=3*(1+rand()%3);
  int ns=rand()%(NS+1); int cuts[8]; for(int k=0;k<ns;k++) cuts[k]=3+rand()%(np-6); 
  for(int a=0;a<ns;a++)for(int b=a+1;b<ns;b++) if(cuts[b]>cuts[a]){int x=cuts[a];cuts[a]=cuts[b];cuts[b]=x;}
  int ci=0; int dens=1+rand()%4;
  while(i>=3){ t[lo+2*i]=0; int g;
    if(ci<ns && i<=cuts[ci]){ ci++; if(rand()%2) g=7+3*(rand()%5); else g=11+3*(rand()%5); }
    else g=3*(1+rand()%dens);
    i-=g; }
  long long h=hi-1; int q=3; long long LO=lo, HI=hi; int worst=0, viol=0;
  for(long long s=0;s<N;s++){int y=t[h]; int nq=m.s[q][y]; if(nq<0){halts++; printf("halt trial %d\n",tr); break;} long long ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=nq; if(h<2||h>SZ-2) break; if(h<LO)LO=h; if(h>HI)HI=h; else if(ph==HI && h<ph && q==3 && (HI-LO+1)%2==0){ long long prev=-1; int segs=0; for(long long p=LO;p+1<=HI;p+=2) if(t[p]==0&&t[p+1]==0){ if(prev>=0){ long long g=(p-prev)/2; if(g%3){ segs++; if(p+1<HI-1 && ((g%3==1&&g<7)||(g%3==2&&g<11))) viol++; } } prev=p; } if(segs>worst) worst=segs; } }
 if(worst>maxw) maxw=worst; tv+=viol;
 }
 printf("NS %d halts %d / %d  max segs %d gap violations %lld\n",NS,halts,T,maxw,tv);}
