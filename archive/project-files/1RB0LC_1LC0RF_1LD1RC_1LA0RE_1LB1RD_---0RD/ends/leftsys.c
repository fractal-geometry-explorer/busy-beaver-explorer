// For each round trip: at the start of the leftward pass (head at right end), record nothing; during the leftward pass
// count states at new-min positions (mode: D-heavy=1, C/A-heavy=2); at the L event (within 6 of lo after being far) dump
// state, h-lo and the first W cells.  Output: mode lo state hoff prefix
#include <stdio.h>
#include <stdlib.h>
#define WW (1<<22)
static unsigned char t[WW];
int main(int c,char**v){char*tm=v[1];long long N=atoll(v[2]);int PW=atoi(v[3]);int ns[6][2],mv[6][2],wr[6][2];
for(int s=0;s<6;s++)for(int b=0;b<2;b++){char*p=tm+s*7+b*3;if(p[0]=='-'){ns[s][b]=-1;continue;}wr[s][b]=p[0]-'0';mv[s][b]=p[1]=='R'?1:-1;ns[s][b]=p[2]-'A';}
long h=WW/2,lo=h,hi=h,mn=h;int st=0,arm=0;long cnt[6]={0};int inleft=0;
for(long long i=0;i<N;i++){int b=t[h],n=ns[st][b];if(n<0){printf("HALT %lld\n",i);return 0;}t[h]=wr[st][b];h+=mv[st][b];st=n;if(h<lo)lo=h;if(h>hi)hi=h;
 if(h>=hi-2){ inleft=1; mn=h; for(int k=0;k<6;k++)cnt[k]=0; }
 if(inleft && h<mn){ mn=h; if(h>lo+60) cnt[st]++; }
 if(h-lo>40)arm=1;
 if(arm&&h<=lo+6){arm=0; int mode=cnt[3]>cnt[2]?1:2; if(cnt[3]+cnt[2]==0)mode=0;
   printf("%d %ld %c %ld ",mode,lo-WW/2,'A'+st,h-lo); for(int x=0;x<PW;x++)putchar('0'+t[lo+x]); putchar('\n'); inleft=0;}
}}
