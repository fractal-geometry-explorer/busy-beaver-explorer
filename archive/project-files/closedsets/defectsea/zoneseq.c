#include "tm.h"
// zoneseq MACHINE STEPS T0 T1: print signature of first 70 pairs at D-turns T0..T1 (X off-lattice, 1 on-lattice)
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]); long long T0=atoll(v[3]),T1=atoll(v[4]);
 long long SZ=1LL<<28; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0; long long turns=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
  long long ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s;
  if(h<lo)lo=h; if(h>hi)hi=h;
  else if(ph==hi && h<ph && q==3){ long long len=hi-lo+1; if(len%2) continue; turns++; if(turns<T0) continue; if(turns>T1) return 0; char sig[200];
     for(int k=0;k<70;k++){ long long p=lo+2*k; char ch='.'; if(t[p]==0&&t[p+1]==0) ch=((((p-hi-1)%6)+6)%6!=0)?'X':'1'; else if(!(t[p]==1&&t[p+1]==0)) ch='?'; sig[k]=ch;} sig[70]=0;
     printf("%6lld %s\n",turns,sig); } }
}
