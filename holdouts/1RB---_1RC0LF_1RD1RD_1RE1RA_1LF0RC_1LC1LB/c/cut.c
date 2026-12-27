// cut M START NCUT MAX : run to step START (head at right end), set cut = head - NCUT, log crossings until MAX
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define N (1<<22)
static unsigned char tape[N];
int main(int c,char**v){
  int W[6][2],D[6][2],S[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=v[1]+7*i+3*b; if(t[0]=='-'){S[i][b]=-1;continue;} W[i][b]=t[0]-'0';D[i][b]=t[1]=='R'?1:-1;S[i][b]=t[2]-'A';}
  long long start=atoll(v[2]),max=atoll(v[4]); int ncut=atoi(v[3]); int verbose=c>5?atoi(v[5]):1;
  long pos=N/2,lo=pos,hi=pos,cut=-1; int st=0; long long k=0;
  while(k<max){
    int b=tape[pos]; if(S[st][b]<0){printf("HALT %lld\n",k+1);return 0;}
    tape[pos]=W[st][b]; long np=pos+D[st][b]; int ns=S[st][b]; k++;
    if(k==start){cut=np-ncut; fprintf(stderr,"cut set; head st %c\n",'A'+ns);}
    if(cut>=0 && k>start){
      // cut lies between cell cut-1 and cut
      if((pos>=cut)!=(np>=cut)){
        if(verbose){
        printf("%lld %c %c ",k,np<cut?'L':'R','A'+ns);
        if(np<cut){ // entering left: print right part
          for(long i=cut;i<=hi;i++)putchar('0'+tape[i]);
        } else { for(long i=lo;i<cut;i++)putchar('0'+tape[i]); }
        putchar('\n');}
      }
    }
    pos=np; st=ns; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
  }
  return 0;
}
