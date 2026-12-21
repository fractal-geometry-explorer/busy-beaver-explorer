#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// machine 3: 1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---
// reads a list of steps on stdin; at each, prints step state head and the tape from head leftwards (until 40 zeros)
#define N (1<<22)
unsigned char tape[N];
int W[6][2],Dd[6][2],Q[6][2];
int main(int argc,char**argv){
  const char*m=argv[1];
  for(int s=0;s<6;s++)for(int y=0;y<2;y++){const char*c=m+7*s+3*y; if(c[2]=='-'){Q[s][y]=-1;continue;} W[s][y]=c[0]-'0';Dd[s][y]=c[1]=='R'?1:-1;Q[s][y]=c[2]-'A';}
  long long want; long long t=0; int p=N/2,q=0;
  while(scanf("%lld",&want)==1){
    while(t<want){int y=tape[p]; int nq=Q[q][y]; if(nq<0){printf("HALT %lld\n",t);return 0;} tape[p]=W[q][y]; p+=Dd[q][y]; q=nq; t++;}
    int hi=p; for(int i=p;i<N&&i<p+100000;i++) if(tape[i]) hi=i;
    printf("%lld %c %d right1s_beyond_head=%d L:",t,'A'+q,p-N/2,hi>p);
    int z=0; for(int i=p;i>0&&z<60;i--){putchar('0'+tape[i]); z=tape[i]?0:z+1;} putchar('\n');
  }
}
