// wedge MACHINE MAXSTEPS : at every 16th new right extreme, length (in cells) of the trailing stretch of period 4;
// prints local maxima and minima of that length: record index, step, tape right end, wedge cells
#include <stdio.h>
#include <stdlib.h>
#define N (1L<<28)
static unsigned char tape[N];
int main(int argc,char**argv){
  char*m=argv[1]; long long maxs=atoll(argv[2]);
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){char*c=m+s*7+r*3;
    if(c[0]=='-'){nx[s][r]=-1;wr[s][r]=1;mv[s][r]=1;}else{wr[s][r]=c[0]-'0';mv[s][r]=c[1]=='R'?1:-1;nx[s][r]=c[2]-'A';}}
  long pos=N/2,lo=pos,hi=pos,k=0; int st=0; long long step=0; long prev=-1,dir=0,pk=0; long long ps=0; long ph=0;
  while(step<maxs){int r=tape[pos];int n=nx[st][r];if(n<0){printf("HALT %lld\n",step);return 0;}
    tape[pos]=wr[st][r];pos+=mv[st][r];st=n;step++;
    if(pos<lo)lo=pos;
    if(pos>hi){hi=pos;k++; if(k%16==0){long i=hi-1; while(i-4>=lo&&tape[i]==tape[i-4])i--; long w=hi-1-i;
        if(prev>=0){int d=w>prev?1:w<prev?-1:dir; if(dir&&d!=dir&&labs(w-prev)<64){printf("%s %ld %lld %ld %ld\n",dir>0?"max":"min",pk,ps,ph,prev);fflush(stdout);} dir=d;}
        prev=w;pk=k;ps=step;ph=hi-N/2;}}
  }
  printf("end %ld %lld %ld %ld\n",k,step,hi-N/2,prev);
}
