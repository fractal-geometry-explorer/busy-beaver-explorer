#include "tm.h"
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]);
 long long SZ=1LL<<28; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0; long long turns=0; long long hist[64]={0}; int mx=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
  long long ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s;
  if(h<lo)lo=h; if(h>hi)hi=h;
  else if(ph==hi && h<ph && q==3){ long long len=hi-lo+1; if(len%2) continue; turns++; long long prev=-1; int segs=0;
     for(long long p=lo;p+1<=hi;p+=2) if(t[p]==0&&t[p+1]==0){ if(prev>=0 && ((p-prev)/2)%3!=0) segs++; prev=p; }
     if(segs<64) hist[segs]++; if(segs>mx){mx=segs; printf("turn %lld step %lld segs %d\n",turns,i,segs); fflush(stdout);} } }
 for(int k=0;k<64;k++) if(hist[k]) printf("%d:%lld ",k,hist[k]); printf("\n");}
