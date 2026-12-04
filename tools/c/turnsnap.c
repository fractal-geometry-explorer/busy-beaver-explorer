/* turnsnap M STEPS: at each record-alternation event print step, side (0 left, 1 right), left and right extents, state, and the tape lo..hi with [ at the head (input format of runfrom.c) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1<<16)
int main(int c,char**v){char*M=v[1];long long T=atoll(v[2]);int wr[8][2],dr[8][2],nx[8][2],ns=(strlen(M)+1)/7;
for(int s=0;s<ns;s++)for(int y=0;y<2;y++){const char*t=M+7*s+3*y;if(t[2]=='-'){nx[s][y]=-1;}else{wr[s][y]=t[0]-'0';dr[s][y]=t[1]=='R'?1:-1;nx[s][y]=t[2]-'A';}}
static unsigned char tp[W];long long h=W/2,lo=h,hi=h;int st=0,last=-1;long long i;
for(i=0;i<T;i++){int y=tp[h];int n=nx[st][y];if(n<0){printf("HALT %lld\n",i);break;}tp[h]=wr[st][y];h+=dr[st][y];st=n;
 int ev=-1; if(h<lo){lo=h;if(last!=0){last=0;ev=0;}} else if(h>hi){hi=h;if(last!=1){last=1;ev=1;}}
 if(ev>=0){printf("%lld %d %lld %lld %c ",i+1,ev,W/2-lo,hi-W/2,'A'+st);for(long long k=lo;k<=hi;k++)putchar(k==h?'[':'0'+tp[k]);putchar('\n');}}
}
