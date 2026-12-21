#include <stdio.h>
#include <stdlib.h>
// calls MACHINE N STARTSTATE: events = state RS (round-trip state) on 0 with 1 to its left.
int NS[6][2],WR[6][2],MV[6][2];
typedef struct {long long p; int t, g; long long step;} Ev;
static long long cnt[64][64][16];
int main(int c,char**v){const char*s=v[1];long long N=atoll(v[2]);int RS=v[3][0]-'A';
for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
int SZ=1<<25;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0;
static Ev st[1<<20]; int sp=0; long long other=0;
for(long long i=0;i<N;i++){
 if(q==RS && t[h]==0 && t[h-1]==1){
   int tl=0; while(t[h-1-tl]) tl++;
   int g=0; while(t[h+g]==0 && h+g<=hi) g++; if(h+g>hi) g=63;
   while(sp>0 && st[sp-1].p<h){ Ev e=st[--sp]; long long u=h-e.p; int tt=e.t%3; int gg=e.g>62?62:e.g; if(u<16) cnt[tt][gg][u]++; else other++; }
   st[sp].p=h; st[sp].t=tl; st[sp].g=g; st[sp].step=i; sp++;
 }
 int y=t[h];int ns=NS[q][y];if(ns<0){printf("HALT %lld\n",i);break;}t[h]=WR[q][y];h+=MV[q][y];q=ns;if(h<lo)lo=h;if(h>hi)hi=h;}
for(int a=0;a<3;a++)for(int g=0;g<63;g++)for(int u=0;u<16;u++) if(cnt[a][g][u]) printf("t%%3=%d g=%d u=%d : %lld\n",a,g,u,cnt[a][g][u]);
printf("other %lld\n",other);
}
