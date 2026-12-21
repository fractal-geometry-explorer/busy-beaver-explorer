#include <stdio.h>
#include <stdlib.h>
// for D entries from B: phase of D pos relative to leftmost 1 and rightmost 1 (mod 3), split by triple
// for lone 1 at dist 3 on right: phase relative to anchors
int NS[6][2],WR[6][2],MV[6][2];
int main(int c,char**v){const char*s=v[1];long long N=atoll(v[2]);
for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
int SZ=1<<25;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0,pq=-1;
long long dl[8][3]={0},dr[8][3]={0},ll[3]={0},lr[3]={0},lone_tot[3][3]={0};
for(long long i=0;i<N;i++){
 if(q==3&&pq==1){int tr=t[h]*4+t[h+1]*2+t[h+2]; long long a=SZ/2*0+ (SZ/2) - 3000000; long long b=hi; while(!t[b])b--;
   dl[tr][((h-a)%3+3)%3]++; dr[tr][((b-h)%3+3)%3]++;}
 int y=t[h];int ns=NS[q][y];if(ns<0){printf("HALT %lld\n",i);break;}t[h]=WR[q][y];h+=MV[q][y];pq=q;q=ns;if(h<lo)lo=h;if(h>hi)hi=h;
 long long x=h+3; if(MV[pq][y]<0 && t[x]==1&&t[x-1]==0&&t[x+1]==0){long long a=SZ/2*0+ (SZ/2) - 3000000; long long b=hi; while(!t[b])b--; ll[((x-a)%3+3)%3]++; lr[((b-x)%3+3)%3]++; lone_tot[((x-a)%3+3)%3][((b-a)%3+3)%3]++;}
}
for(int tr=0;tr<8;tr++) printf("%d%d%d  fromL %lld %lld %lld   fromR %lld %lld %lld\n",tr>>2,(tr>>1)&1,tr&1,dl[tr][0],dl[tr][1],dl[tr][2],dr[tr][0],dr[tr][1],dr[tr][2]);
printf("lone1 dist3 fromL %lld %lld %lld fromR %lld %lld %lld\n",ll[0],ll[1],ll[2],lr[0],lr[1],lr[2]);
for(int a=0;a<3;a++)printf("lone phaseL=%d by tapelen%%3: %lld %lld %lld\n",a,lone_tot[a][0],lone_tot[a][1],lone_tot[a][2]);
}
