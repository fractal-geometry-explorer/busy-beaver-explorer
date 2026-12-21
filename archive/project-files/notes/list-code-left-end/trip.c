#include <stdio.h>
#include <stdlib.h>
// D at p on any cell: classify triple (p,p+1,p+2) at each D entry
int NS[6][2],WR[6][2],MV[6][2];
int main(int c,char**v){const char*s=v[1];long long N=atoll(v[2]);int RS=v[3][0]-'A';
for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
int SZ=1<<25;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0,pq=-1;long long cnt[8][6]={0};
for(long long i=0;i<N;i++){
 if(q==RS){int tr=t[h]*4+t[h+1]*2+t[h+2]; cnt[tr][pq<0?5:pq]++;}
 int y=t[h];int ns=NS[q][y];if(ns<0){printf("HALT %lld\n",i);break;}t[h]=WR[q][y];h+=MV[q][y];pq=q;q=ns;if(h<lo)lo=h;if(h>hi)hi=h;}
for(int tr=0;tr<8;tr++){printf("%d%d%d:",tr>>2,(tr>>1)&1,tr&1);for(int k=0;k<6;k++)printf(" %c=%lld","ABCDEF?"[k],cnt[tr][k]);printf("\n");}
}
