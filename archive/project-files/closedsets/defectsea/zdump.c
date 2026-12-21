#include "tm.h"
// zdump MACHINE STEPS W: at each D-turn print: turn, len(pairs), first W pairs (0 sea,1 defect,? other), state of 4-state transducer (from right, start B) on arriving at pair W-1, and lattice class of hi relative to lo
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]); int W=atoi(v[3]);
 long long SZ=1LL<<28; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0; long long turns=0;
 // transducer: F0 B1 E2 D3 ; next[state][bit], out
 int nx[4][2]={{0,1},{2,2},{3,-1},{1,0}};
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
  long long ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s;
  if(h<lo)lo=h; if(h>hi)hi=h;
  else if(ph==hi && h<ph && q==3){ long long len=hi-lo+1; if(len%2) continue; turns++; long long np=len/2; if(np<W+10) continue;
     int st=1; long long k; for(k=np-1;k>=W;k--){ long long p=lo+2*k; int b=(t[p]==0&&t[p+1]==0); int n2=nx[st][b]; if(n2<0){st=9;break;} st=n2; }
     printf("%lld %lld %d %lld ",turns,np,st,((hi+1-lo)%6+6)%6);
     for(int j=0;j<W;j++){ long long p=lo+2*j; putchar(t[p]==0&&t[p+1]==0?'1':(t[p]==1&&t[p+1]==0?'0':'?')); } putchar('\n'); } }
}
