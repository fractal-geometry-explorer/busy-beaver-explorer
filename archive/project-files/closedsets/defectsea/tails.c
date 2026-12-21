#include "tm.h"
// tails MACHINE STEPS W: count distinct left-end words of W cells (from lo), sampled each time the head leaves [lo, lo+W) to the right
int cmp(const void*a,const void*b){return memcmp(a,b,128);}
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]); int W=atoi(v[3]);
 long long SZ=1LL<<27; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0;
 int cap=2000000; char (*S)[128]=malloc((size_t)cap*128); int n=0; long long cnt=0; long long lastnew=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT\n");return 0;}
  long long ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s; if(h<lo)lo=h; if(h>hi)hi=h;
  if(ph==lo+W-1 && h==lo+W){ char buf[128]={0}; for(int k=0;k<W;k++) buf[k]='0'+t[lo+k]; cnt++;
    int found=0; for(int j=n-1;j>=0 && j>=n-5000;j--) if(!memcmp(S[j],buf,128)){found=1;break;}
    if(!found){ int f2=0; for(int j=0;j<n;j++) if(!memcmp(S[j],buf,128)){f2=1;break;} if(!f2 && n<cap){memcpy(S[n++],buf,128); lastnew=i;} } } }
 printf("W %d samples %lld distinct %d lastnew step %lld\n",W,cnt,n,lastnew);}
