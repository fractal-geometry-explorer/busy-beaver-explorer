#include "tm.h"
// anc MACHINE STEPS: at each even-length D-turn print turn#, npairs, list of right-indices of off-lattice defects within first 3000 pairs
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]);
 long long SZ=1LL<<27; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0; long long turns=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
  long long ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s;
  if(h<lo)lo=h; if(h>hi)hi=h;
  else if(ph==hi && h<ph && q==3){ turns++; long long len=hi-lo+1; if(len%2){printf("%lld odd\n",turns);continue;} long long P=len/2;
     printf("%lld %lld",turns,P); long long lim=P<3000?P:3000;
     for(long long j=0;j<lim;j++){ long long p=lo+2*j; if(t[p]==0&&t[p+1]==0){ long long r=P-1-j; if(r>0 && r%3!=2) printf(" %lld",r);} }
     putchar('\n'); } }
 fprintf(stderr,"done turns %lld len %lld\n",turns,hi-lo+1);
}
