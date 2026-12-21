#include <stdio.h>
#include <stdlib.h>
#define N (1<<24)
static unsigned char tape[N];
int main(int c,char**v){
  const char*m=v[1]; long long steps=atoll(v[2]);
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[2]=='-'){nx[s][r]=-1;continue;} wr[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; nx[s][r]=p[2]-'A';}
  long long pos=N/2; int st=0; long long cnt[6][2]={0};
  for(long long t=1;t<=steps;t++){
    int r=tape[pos]; cnt[st][r]++; if(nx[st][r]<0){printf("HALT %lld\n",t);break;}
    tape[pos]=wr[st][r]; pos+=mv[st][r]; st=nx[st][r];
  }
  for(int s=0;s<6;s++)printf("%c0=%lld %c1=%lld\n",'A'+s,cnt[s][0],'A'+s,cnt[s][1]);
}
