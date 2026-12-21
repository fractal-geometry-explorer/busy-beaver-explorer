// tally (x mod 4, state, read) for every step; print counts
#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
static unsigned char tape[N];
int main(int argc,char**argv){
  char*m=argv[1]; long long maxs=atoll(argv[2]); int M=atoi(argv[3]);
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){char*c=m+s*7+r*3;
    if(c[0]=='-'){nx[s][r]=-1;wr[s][r]=1;mv[s][r]=1;}else{wr[s][r]=c[0]-'0';mv[s][r]=c[1]=='R'?1:-1;nx[s][r]=c[2]-'A';}}
  static long long cnt[64][6][2]; long pos=N/2; int st=0;
  for(long long step=0;step<maxs;step++){int r=tape[pos];int n=nx[st][r];if(n<0){printf("HALT %lld\n",step);break;}
    cnt[((pos-N/2)%M+M)%M][st][r]++; tape[pos]=wr[st][r];pos+=mv[st][r];st=n;}
  for(int x=0;x<M;x++){printf("x%%%d=%d:",M,x);for(int s=0;s<6;s++)for(int r=0;r<2;r++)if(cnt[x][s][r])printf(" %c%d:%lld",'A'+s,r,cnt[x][s][r]);printf("\n");}
}
