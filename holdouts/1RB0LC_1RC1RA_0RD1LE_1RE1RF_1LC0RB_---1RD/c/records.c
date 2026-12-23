// records MACHINE MAXSTEPS EVERY : direct simulation; prints "record step" at every EVERY-th new right end of the tape
#include <stdio.h>
#include <stdlib.h>
#define N (1L<<27)
static unsigned char tape[N];
int main(int argc,char**argv){
  char*m=argv[1]; long long maxs=atoll(argv[2]); long every=atol(argv[3]);
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){char*c=m+s*7+r*3;
    if(c[0]=='-'){nx[s][r]=-1;wr[s][r]=1;mv[s][r]=1;}else{wr[s][r]=c[0]-'0';mv[s][r]=c[1]=='R'?1:-1;nx[s][r]=c[2]-'A';}}
  long pos=N/2,hi=pos,k=0; int st=0; long long step=0;
  while(step<maxs){int r=tape[pos];int n=nx[st][r];if(n<0){printf("HALT %lld\n",step);return 0;}
    tape[pos]=wr[st][r];pos+=mv[st][r];st=n;step++;
    if(pos>hi){hi=pos;k++; if(k%every==0)printf("%ld %lld\n",k,step);}
  }
}
