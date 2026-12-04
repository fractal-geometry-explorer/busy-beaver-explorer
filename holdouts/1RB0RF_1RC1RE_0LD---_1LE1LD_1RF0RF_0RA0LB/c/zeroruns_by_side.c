// zeroruns_by_side MACHINE STEPS EVERY W: sample the tape every EVERY steps (after STEPS/10); count 0-runs by length (1, 2, 3+)
// and by side of the head, per state, leaving out runs within W cells of the head, touching the visited ends, or
// ending within 30 cells of the right end.
#include <stdio.h>
#include <stdlib.h>
int NS[6][2],WR[6][2],MV[6][2];
int main(int c,char**v){const char*s=v[1];for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
 long long N=atoll(v[2]),E=atoll(v[3]);int W=atoi(v[4]);int SZ=1<<24;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0;
 long long cnt[6][2][3]={0}; long long samp[6]={0};
 for(long long i=0;i<N;i++){int y=t[h];int ns=NS[q][y];if(ns<0)return 0;t[h]=WR[q][y];h+=MV[q][y];q=ns;if(h<lo)lo=h;if(h>hi)hi=h;
  if(i%E==0&&i>N/10){ samp[q]++; long long x=lo; while(x<=hi){long long s0=x;int b=t[x];while(x<=hi&&t[x]==b)x++; long long L=x-s0;
     if(b!=0||s0==lo||x>hi) continue; if(s0<=h+W&&x-1>=h-W) continue; if(hi-x<30) continue; int side = x-1<h?0:1; cnt[q][side][L==1?0:(L==2?1:2)]++; } } }
 for(int q=0;q<6;q++) printf("%c samples %lld  left: 0-runs len1 %lld len2 %lld len3+ %lld | right: len1 %lld len2 %lld len3+ %lld\n",'A'+q,samp[q],cnt[q][0][0],cnt[q][0][1],cnt[q][0][2],cnt[q][1][0],cnt[q][1][1],cnt[q][1][2]);}
