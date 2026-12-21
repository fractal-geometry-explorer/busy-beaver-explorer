// run table from start state s0 (index) for N steps; output hash of normalized config at each step to stdout as binary u64
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
int main(int c,char**v){const char*t=v[1];int s=v[2][0]-'A';long N=atol(v[3]);int W=1<<22;unsigned char*tp=calloc(W,1);long p=W/2,lo=p,hi=p;
 int wr[6][2],mv[6][2],nx[6][2];
 for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*x=t+q*7+b*3;if(x[0]=='-'){nx[q][b]=-1;continue;}wr[q][b]=x[0]-'0';mv[q][b]=x[1]=='R'?1:-1;nx[q][b]=x[2]-'A';}
 // hash every K steps where K=1 : compute trimmed tape hash (O(width)) - only for small N
 for(long i=0;i<N;i++){int b=tp[p];if(nx[s][b]<0){fprintf(stderr,"HALT %ld\n",i);break;}
  // normalized config hash
  long a=lo,z=hi; while(a<p&&tp[a]==0)a++; while(z>p&&tp[z]==0)z--;
  uint64_t h=1469598103934665603ULL^(s*131+ (p-a)*7919);
  for(long k=a;k<=z;k++){h^=tp[k]+1;h*=1099511628211ULL;}
  h^=(uint64_t)(z-a)<<40;
  fwrite(&h,8,1,stdout);
  tp[p]=wr[s][b];p+=mv[s][b];s=nx[s][b];if(p<lo)lo=p;if(p>hi)hi=p;}
}
