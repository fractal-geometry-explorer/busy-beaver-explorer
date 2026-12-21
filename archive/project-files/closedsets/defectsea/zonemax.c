#include "tm.h"
// zonemax MACHINE STEPS: at each right-end left turn in state D, max pair index (from lo) of a defect off the hi-anchored lattice
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]);
 long long SZ=1LL<<28; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0; long long mx=-1, turns=0; long long hist[200]={0};
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
  long long ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s;
  if(h<lo)lo=h; if(h>hi)hi=h;
  else if(ph==hi && h<ph && q==3){ turns++; long long cur=-1; long long len=hi-lo+1; if(len%2==0){
     for(long long p=lo;p+1<hi-1;p+=2) if(t[p]==0&&t[p+1]==0){ if((((p-hi-1)%6)+6)%6!=0) cur=(p-lo)/2; }
     if(cur>=0 && cur<200) hist[cur]++; if(cur>mx){mx=cur; printf("step %lld turn %lld len %lld newmax %lld\n",i,turns,len/2,mx); fflush(stdout);} } }
 }
 printf("done turns %lld len %lld max %lld\n",turns,(hi-lo+1)/2,mx); for(int k=0;k<200;k++) if(hist[k]) printf("%d:%lld ",k,hist[k]); printf("\n");}
