// resscan MACHINE STEPS: at new-extreme events, collect run lengths (excluding 2 outermost runs each end) of 0s and 1s;
// report residues mod 2..12 seen, and the max run, counts
#include "tm.h"
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]);
 long long SZ=1<<24; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0;
 unsigned seen[2][13]={{0}}; long long cnt[2]={0}, mx[2]={0}; long long nev=0; long long lastev=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("%s HALT %lld\n",v[1],i);return 0;}
  t[h]=m.w[q][y]; h+=m.d[q][y]; q=s; if(h<2||h>SZ-3){break;} int ev=0; if(h<lo){lo=h;ev=1;} if(h>hi){hi=h;ev=2;}
  if(ev && i-lastev > 1000){ lastev=i; nev++;
   // collect runs
   long long rs[4096]; int rb[4096]; int nr=0; long long p=lo; while(p<=hi && nr<4096){int b=t[p];long long r=p; while(r<=hi&&t[r]==b)r++; rs[nr]=r-p; rb[nr]=b; nr++; p=r;}
   if(nr>=4096) continue;
   for(int k=3;k<nr-3;k++){ int b=rb[k]; cnt[b]++; if(rs[k]>mx[b])mx[b]=rs[k]; for(int mm=2;mm<=12;mm++) seen[b][mm]|=1u<<(rs[k]%mm);} }}
 printf("%s ev=%lld",v[1],nev);
 for(int b=0;b<2;b++){printf(" | %d-runs n=%lld max=%lld",b,cnt[b],mx[b]); for(int mm=2;mm<=12;mm++){ if(seen[b][mm]!=(1u<<mm)-1){printf(" m%d:",mm); for(int r=0;r<mm;r++) if(seen[b][mm]>>r&1) printf("%d",r);} } }
 printf("\n");}
