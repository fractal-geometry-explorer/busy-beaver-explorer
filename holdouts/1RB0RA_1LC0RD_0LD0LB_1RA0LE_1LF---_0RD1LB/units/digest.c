#include <stdio.h>
#include <stdlib.h>
#define SZ (1<<23)
static unsigned char tape[SZ];
int main(int argc,char**argv){ const char*M="1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB"; int W[6][2],D[6][2],S[6][2];
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=M+7*i+3*r; if(t[2]=='-'){S[i][r]=-1;continue;} W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long long N=atoll(argv[1]); int p=SZ/2,s=0; for(long long n=0;n<N;n++){int r=tape[p]; tape[p]=W[s][r];p+=D[s][r];s=S[s][r];}
  int lo=0,hi=SZ-1; while(!tape[lo])lo++; while(!tape[hi])hi--; FILE*f=fopen(argv[2],"wb"); fwrite(tape+lo,1,hi-lo+1,f); fclose(f); printf("%d %d %d\n",p-lo,s,hi-lo+1); }
