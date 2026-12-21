// usage: sim MACHINE STEPS MODE  ; MODE L: print tape at each left-edge extension; R: right; X: every N steps
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<26)
static unsigned char tape[N];
int main(int c,char**v){
  const char*m=v[1]; long long steps=atoll(v[2]); char mode=v[3][0]; long long every = c>4?atoll(v[4]):1;
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[2]=='-'){nx[s][r]=-1;continue;} wr[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; nx[s][r]=p[2]-'A';}
  long long pos=N/2, lo=pos, hi=pos; int st=0; long long cnt=0;
  for(long long t=1;t<=steps;t++){
    int r=tape[pos]; if(nx[st][r]<0){printf("HALT %lld\n",t);return 0;}
    tape[pos]=wr[st][r]; pos+=mv[st][r]; st=nx[st][r];
    int ev=0;
    if(pos<lo){lo=pos; if(mode=='L')ev=1;}
    if(pos>hi){hi=pos; if(mode=='R')ev=1;}
    if(ev && (++cnt%every==0)){
      printf("%lld %c %lld ",t,'A'+st,pos-lo);
      for(long long i=lo;i<=hi;i++)putchar('0'+tape[i]);
      putchar('\n');
    }
  }
  return 0;
}
