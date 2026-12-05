/* crossprof M FROM TO: count right-moves out of each cell between steps FROM and TO; prints cell (relative to the start cell), the symbol there at FROM, and the count.
   Two machines on the same counter give the same profile where their tapes agree. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1<<16)
int main(int c,char**v){char*M=v[1];long long A=atoll(v[2]),B=atoll(v[3]);int wr[8][2],dr[8][2],nx[8][2],ns=(strlen(M)+1)/7;
for(int s=0;s<ns;s++)for(int y=0;y<2;y++){const char*t=M+7*s+3*y;if(t[2]=='-'){nx[s][y]=-1;}else{wr[s][y]=t[0]-'0';dr[s][y]=t[1]=='R'?1:-1;nx[s][y]=t[2]-'A';}}
static unsigned char tp[W],t0[W];static long long cr[W];long long h=W/2,lo=h,hi=h;int st=0;long long i;
for(i=0;i<B;i++){if(i==A){memcpy(t0,tp,W);}int y=tp[h];int n=nx[st][y];if(n<0){printf("HALT\n");return 0;}tp[h]=wr[st][y];if(i>=A&&dr[st][y]>0)cr[h]++;h+=dr[st][y];st=n;if(h<lo)lo=h;if(h>hi)hi=h;}
for(long long k=lo;k<=hi;k++)printf("%lld %d %lld\n",k-W/2,t0[k],cr[k]);}
