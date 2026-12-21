#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int NS[6][2],WR[6][2],MV[6][2];
int main(int c,char**v){const char*s=v[1];for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
 long long N=atoll(v[2]);int SZ=1<<24;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0;long long turns=0;
 static long long bs[1<<20],bl[1<<20]; long long hist[64]={0},tot=0,dz=0; int lastd=0; long long first_pr=0;
 for(long long i=0;i<N;i++){int y=t[h];int ns=NS[q][y];if(ns<0){printf("HALT %lld\n",i);return 0;}
  int d=MV[q][y]; t[h]=WR[q][y];
  if(lastd==-1 && d==1 && h<=lo+2){ turns++; int nb=0; long long x=lo;
    while(x<=hi){ while(x<=hi&&t[x]==0)x++; long long s0=x; while(x<=hi&&t[x]==1)x++; if(x==s0)break; bs[nb]=s0; bl[nb]=x-s0; nb++; }
    int mx=0; for(int k=1;k<nb;k++) if(bl[k]>bl[mx]) mx=k;
    // also double zeros after big block
    for(int k=mx+1;k<nb;k++){ tot++; long long fr=hi-(bs[k]+bl[k]); if(bl[k]%2==0){int b=fr<63?fr:63; hist[b]++; if(fr>=63&&first_pr<3){first_pr++; printf("turn %lld step %lld even %lld at %lld from right\n",turns,i,bl[k],fr);}}
      if(k+1<nb && bs[k+1]-(bs[k]+bl[k])!=1 && hi-bs[k+1]>40) dz++; }
  }
  lastd=d; h+=d;q=ns;if(h<lo)lo=h;if(h>hi)hi=h;}
 printf("left-end turns %lld, garden blocks %lld, double-zero gaps deeper than 40 from right end %lld\n",turns,tot,dz); for(int b=0;b<64;b++) if(hist[b]) printf("  even block ending %d cells from right end: %lld\n",b,hist[b]);}
