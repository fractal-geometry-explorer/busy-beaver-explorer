// count arrivals of the head at the left end of a run of exactly k zeros (k=3,4) followed by 1, by state
#include <stdio.h>
#include <stdlib.h>
#define N (1<<24)
static unsigned char tape[N];
int main(int c,char**v){
  const char*m=v[1]; long long steps=atoll(v[2]);
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[2]=='-'){nx[s][r]=-1;continue;} wr[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; nx[s][r]=p[2]-'A';}
  long long pos=N/2; int st=0; int prevd=0;
  long long cnt[6][6][2]={0}; // state, k, dir-arrival(0 from left moving right,1 from right moving left)
  for(long long t=1;t<=steps;t++){
    // arrival from left: head at x, previous move was right, tape[x-1]==1, tape[x..x+k-1]=0, tape[x+k]=1
    if(prevd==1 && tape[pos-1]==1){int k=0; while(k<6 && tape[pos+k]==0)k++; if(k<6 && k>=2 && tape[pos+k]==1) cnt[st][k][0]++;}
    if(prevd==-1 && tape[pos+1]==1){int k=0; while(k<6 && tape[pos-k]==0)k++; if(k<6 && k>=2 && tape[pos-k]==1) cnt[st][k][1]++;}
    int r=tape[pos]; if(nx[st][r]<0){printf("HALT %lld\n",t);break;}
    tape[pos]=wr[st][r]; prevd=mv[st][r]; pos+=prevd; st=nx[st][r];
  }
  for(int k=2;k<6;k++)for(int d=0;d<2;d++){printf("0^%d %s:",k,d?"from right":"from left"); for(int s=0;s<6;s++)printf(" %c=%lld",'A'+s,cnt[s][k][d]); printf("\n");}
}
