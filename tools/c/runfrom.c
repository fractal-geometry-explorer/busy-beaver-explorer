/* runfrom M STATE TAPE(with [ at head = 0 cell) STEPS NEV: run, print each alternating record event (step, side, extents relative to initial lo/hi), or halt */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1<<20)
int main(int c,char**v){char*M=v[1];int st=v[2][0]-'A';char*T=v[3];long long S=atoll(v[4]);int NE=atoi(v[5]);int wr[8][2],dr[8][2],nx[8][2],ns=(strlen(M)+1)/7;
for(int s=0;s<ns;s++)for(int y=0;y<2;y++){const char*t=M+7*s+3*y;if(t[2]=='-'){nx[s][y]=-1;}else{wr[s][y]=t[0]-'0';dr[s][y]=t[1]=='R'?1:-1;nx[s][y]=t[2]-'A';}}
static unsigned char tp[W];long long base=W/2,h=0;int L=strlen(T);for(int k=0;k<L;k++){if(T[k]=='['){tp[base+k]=0;h=base+k;}else tp[base+k]=T[k]-'0';}
long long lo=base,hi=base+L-1,lo0=lo,hi0=hi;int last=(h==lo)?0:1,ne=0;
for(long long i=0;i<S;i++){int y=tp[h];int n=nx[st][y];if(n<0){printf("HALT %lld\n",i);return 0;}tp[h]=wr[st][y];h+=dr[st][y];st=n;
 if(h<lo){lo=h;if(last!=0){last=0;printf("%lld 0 %lld %lld\n",i+1,lo0-lo,hi-hi0);if(++ne>=NE)return 0;}}else if(h>hi){hi=h;if(last!=1){last=1;printf("%lld 1 %lld %lld\n",i+1,lo0-lo,hi-hi0);if(++ne>=NE)return 0;}}}
printf("NOEV\n");}
