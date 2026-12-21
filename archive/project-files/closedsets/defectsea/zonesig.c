#include "tm.h"
// zonesig MACHINE STEPS MINDEPTH: print X-signature (off-lattice defects) of the first 60 pairs at D-turns whose max X >= MINDEPTH, plus neighbours
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]); int MD=atoi(v[3]);
 long long SZ=1LL<<28; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0; long long turns=0; char prev[3][200]; int np=0; int after=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
  long long ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s;
  if(h<lo)lo=h; if(h>hi)hi=h;
  else if(ph==hi && h<ph && q==3){ turns++; long long len=hi-lo+1; if(len%2) continue; char sig[200]; int cur=-1;
     for(int k=0;k<120;k++){ long long p=lo+2*k; char ch='.'; if(t[p]==0&&t[p+1]==0) ch=((((p-hi-1)%6)+6)%6!=0)?'X':'1'; else if(!(t[p]==1&&t[p+1]==0)) ch='?'; sig[k]=ch; if(ch=='X'||ch=='?')cur=k;} sig[120]=0;
     if(cur>=MD && turns>200){ printf("--- turn %lld\n",turns); for(int a=0;a<3;a++) if(np>a) printf("   %s\n",prev[(np-1-a+3)%3]); printf(" * %s\n",sig); after=4; }
     else if(after>0){ printf("   %s\n",sig); after--; }
     strcpy(prev[np%3],sig); np++; } }
}
