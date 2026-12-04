// endtail MACHINE STEPS EVERY G: at sampled moments with the head far from the right end, the shortest tail at the right end
// left of which every run (up to 260 cells) has odd length, as run lengths (a = 1s, b = 0s) after the trailing-0 count.
// at moments when the head is more than G cells from the right end, find the minimal tail s (ending at the last 1)
// such that every completed run left of s, up to 200 cells, is odd; print s and the parity of the run that straddles
#include <stdio.h>
#include <stdlib.h>
int NS[6][2],WR[6][2],MV[6][2];
int main(int c,char**v){const char*s=v[1];for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
 long long N=atoll(v[2]),E=atoll(v[3]);int G=atoi(v[4]);int SZ=1<<24;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0;
 for(long long i=0;i<N;i++){int y=t[h];int ns=NS[q][y];if(ns<0)return 0;t[h]=WR[q][y];h+=MV[q][y];q=ns;if(h<lo)lo=h;if(h>hi)hi=h;
  if(i%E==0&&h<hi-G-60&&hi-lo>300){ long long r=hi; while(t[r]==0)r--; long long tz=hi-r;
    // runs leftwards from r
    long long ends[400]; int n=0; long long x=r; while(n<399&&x>r-260){ long long e=x; int b=t[x]; while(t[x]==b)x--; ends[n++]=e-x; }
    // ends[k]: length of k-th run from the right (run 0 = last 1-run)
    int k0=n-2; // smallest k such that runs k+1..n-2 all odd
    for(int k=n-2;k>=0;k--){ if(ends[k]%2==0) break; k0=k-1; }
    // tail = runs 0..k0 (k0 may be -1 => none), straddle run = k0+1 complete odd ... print run lengths of tail
    printf("%lld:",tz); for(int k=k0;k>=0;k--) printf("%c%lld", (k%2==0)?'a':'b', ends[k]); printf("\n");
  } }}
