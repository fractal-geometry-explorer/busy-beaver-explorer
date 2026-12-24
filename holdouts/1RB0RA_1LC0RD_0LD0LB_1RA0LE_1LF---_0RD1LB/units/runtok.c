#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// stdin: lines "bits..." as tokens (number = alternating run count, I3/O2 = runs). Head starts in state C on first cell. argv1 = max steps
#define SZ (1<<23)
static unsigned char tape[SZ];
int main(int argc,char**argv){
  const char*M="1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB";
  int W[6][2],D[6][2],S[6][2];
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=M+7*i+3*r; if(t[2]=='-'){S[i][r]=-1;continue;} W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long long N=atof(argv[1]); static char line[1<<20]; int ln=0;
  while(fgets(line,sizeof line,stdin)){
    memset(tape,0,SZ); int p0=SZ/2,q=p0; int cur=0; // first cell is 0 (blank at left record)
    // tokens: first alternating run starts with the bit at lo which is 0
    char*tok=strtok(line," \n"); int first=1;
    while(tok){ if(tok[0]=='I'||tok[0]=='O'){int b=tok[0]=='I';int l=atoi(tok+1);for(int i=0;i<l;i++)tape[q++]=b;cur=!b;}
      else{int k=atoi(tok);for(int i=0;i<k;i++){tape[q++]=cur;cur=!cur;}}
      tok=strtok(NULL," \n"); first=0;}
    int p=p0,s=2; long long n; int halted=0;
    for(n=0;n<N;n++){int r=tape[p]; if(S[s][r]<0){halted=1;break;} tape[p]=W[s][r];p+=D[s][r];s=S[s][r]; if(p<10||p>SZ-10)break;}
    printf("%d %s %lld\n",ln++,halted?"HALT":"run",n); fflush(stdout);
  }
}
