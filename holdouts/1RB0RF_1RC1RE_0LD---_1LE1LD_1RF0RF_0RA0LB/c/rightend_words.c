// rightend_words MACHINE STEPS EVERY L G: print the last L cells before the trailing blank, at sampled moments when the
// head is more than L+G cells from the right end (the zone-word list for tools/c/oddruns_ctl.cpp).
#include <stdio.h>
#include <stdlib.h>
int NS[6][2],WR[6][2],MV[6][2];
int main(int c,char**v){const char*s=v[1];for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
 long long N=atoll(v[2]),E=atoll(v[3]);int L=atoi(v[4]);int G=atoi(v[5]);int SZ=1<<24;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0;
 for(long long i=0;i<N;i++){int y=t[h];int ns=NS[q][y];if(ns<0)return 0;t[h]=WR[q][y];h+=MV[q][y];q=ns;if(h<lo)lo=h;if(h>hi)hi=h;
  if(i%E==0&&h<hi-L-G){ long long r=hi; while(t[r]==0&&r>lo) r--; for(long long x=r-L+1;x<=r;x++) putchar('0'+t[x]); printf(" %lld\n",hi-r);} }}
