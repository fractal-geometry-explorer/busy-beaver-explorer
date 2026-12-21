// per left-record (A-state record after F) : max right offset reached since previous left record, and the segment index containing it
#include <stdio.h>
#include <stdlib.h>
#define N (1<<24)
static unsigned char tape[N];
int main(int c,char**v){
  const char*m=v[1]; long long steps=atoll(v[2]); long long from=atoll(v[3]);
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[2]=='-'){nx[s][r]=-1;continue;} wr[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; nx[s][r]=p[2]-'A';}
  long long pos=N/2, lo=pos, hi=pos, mx=pos; int st=0;
  for(long long t=1;t<=steps;t++){
    int r=tape[pos]; if(nx[st][r]<0){printf("HALT %lld\n",t);return 0;}
    tape[pos]=wr[st][r]; pos+=mv[st][r]; st=nx[st][r];
    if(pos>mx)mx=pos;
    if(pos>hi)hi=pos;
    if(pos<lo){lo=pos;
      if(t>=from){
       // segment index of mx
       int seg=0; for(long long i=lo;i<mx;i++) if(tape[i]==tape[i+1]) seg++;
       printf("%lld %c %lld %d %lld\n",t,'A'+st,mx-lo,seg,hi-lo);
      }
      mx=pos;
    }
  }
}
