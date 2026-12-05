/* cutvis M FROM N CUT A B DIR: after step FROM, each time the head crosses the boundary at lo+CUT (DIR 1: rightwards, 0: leftwards), print the step, the state and cells lo+A..lo+B (lo = leftmost cell visited so far). Shows how a stretch of tape changes per input. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1<<16)
int main(int c,char**v){char*M=v[1];long long FR=atoll(v[2]);int N=atoi(v[3]),CUT=atoi(v[4]),PA=atoi(v[5]),PB=atoi(v[6]),DIR=atoi(v[7]);int wr[8][2],dr[8][2],nx[8][2],ns=(strlen(M)+1)/7;
for(int s=0;s<ns;s++)for(int y=0;y<2;y++){const char*t=M+7*s+3*y;if(t[2]=='-'){nx[s][y]=-1;}else{wr[s][y]=t[0]-'0';dr[s][y]=t[1]=='R'?1:-1;nx[s][y]=t[2]-'A';}}
static unsigned char tp[W];long long h=W/2,lo=h;int st=0;int k=0;
for(long long i=0;;i++){int y=tp[h];int n=nx[st][y];if(n<0)return 1;tp[h]=wr[st][y];long long h2=h+dr[st][y];
 if(i>=FR&&((DIR==0&&h==lo+CUT&&h2==lo+CUT-1)||(DIR==1&&h==lo+CUT-1&&h2==lo+CUT))){printf("%lld %c ",i+1,'A'+n);for(long long q=lo+PA;q<=lo+PB;q++)putchar('0'+tp[q]);putchar('\n');if(++k>=N)return 0;}
 h=h2;st=n;if(h<lo)lo=h;}}
