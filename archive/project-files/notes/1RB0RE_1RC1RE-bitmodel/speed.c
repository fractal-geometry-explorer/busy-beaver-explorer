// Worst-case defect speed of the bit model: all words of L bits (w0=0) followed by a long block, T laps.
// Front = last index whose state is off the cycle (measured as last copy-mode state or last position differing from the expected block).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum{X,P,Y,Q};
static const unsigned char D[4][2]={{P,X},{X,Y},{X,Q},{Y,Y}}; static const unsigned char INV[4]={1,1,0,0};
int main(int c,char**v){ int L=atoi(v[1]), T=atoi(v[2]); int NB=4*T+64; static unsigned char w[1<<16]; long best[512]; for(int i=0;i<=T;i++)best[i]=-1000; unsigned long bw[512];
  for(unsigned long m=0;m<(1UL<<(L-1));m++){ for(int ph=0;ph<4;ph++){
    int n=L; w[0]=0; for(int i=1;i<L;i++) w[i]=(m>>(i-1))&1;
    for(int i=0;i<NB;i++) w[n++]=(((i+ph)&3)>=2);   // block 0011 at phase ph
    for(int t=1;t<=T;t++){ int s=X; int last=0;
      for(int j=1;j<n;j++){ int b=w[j]; w[j]=b^INV[s]; s=D[s][b]; if(s>=Y) last=j; }
      // last copy-mode state index; front advance relative to L
      if(last-L>best[t]){best[t]=last-L; bw[t]=m*4+ph;}
      if(last>n-12){ fprintf(stderr,"block too short\n"); return 1; } } } }
  for(int t=1;t<=T;t++) if(t<=8||t%8==0) printf("T=%d max advance=%ld bits (%.3f per lap) word=%lx\n",t,best[t],(double)best[t]/t,bw[t]);
  return 0; }
