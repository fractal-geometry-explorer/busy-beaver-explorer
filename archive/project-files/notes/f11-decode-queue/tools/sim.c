// sim MACHINE STEPS1 [STEPS2 ...] : prints for each checkpoint: "T step head state left right" then tape string
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<26)
static unsigned char tape[N];
int main(int argc,char**argv){
  char*m=argv[1]; int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){char*c=m+s*7+r*3;
    if(c[0]=='-'){nx[s][r]=-1;wr[s][r]=1;mv[s][r]=1;}else{wr[s][r]=c[0]-'0';mv[s][r]=c[1]=='R'?1:-1;nx[s][r]=c[2]-'A';}}
  long pos=N/2,lo=pos,hi=pos; int st=0; long long step=0;
  for(int a=2;a<argc;a++){long long tgt=atoll(argv[a]);
    while(step<tgt){int r=tape[pos];int n=nx[st][r];if(n<0){printf("HALT %lld\n",step);return 0;}
      tape[pos]=wr[st][r];pos+=mv[st][r];st=n;step++;
      if(pos<lo)lo=pos;if(pos>hi)hi=pos;if(pos<=0||pos>=N-1){printf("OOB %lld\n",step);return 0;}}
    printf("T %lld %ld %c %ld %ld\n",step,pos-lo,'A'+st,lo,hi);
    for(long i=lo;i<=hi;i++)putchar('0'+tape[i]);putchar('\n');fflush(stdout);}
}
