// Count D reading 0 with two 1s on its left, by the four cells on its right. The halting event of the stack
// reduction (README, "Halting reduces to one event") is 11 D>0 0110. usage: bumpwatch STEPS
#include <stdio.h>
#include <stdlib.h>
#define N (1<<27)
static unsigned char t[N];
int main(int argc,char**argv){ long long S=atoll(argv[1]);
 const char*m="1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA"; int W[6][2],D[6][2],X[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*c=m+7*s+3*r; if(c[0]=='-'){X[s][r]=-1;continue;} W[s][r]=c[0]-'0';D[s][r]=c[1]=='R'?1:-1;X[s][r]=c[2]-'A';}
 long p=N/2; int st=0; long long cnt[64]={0}; long long danger=0;
 for(long long i=0;i<S;i++){int r=t[p];
  if(st==3&&r==0){ int l2=t[p-1]&t[p-2]; if(l2){int ctx=t[p+1]*8+t[p+2]*4+t[p+3]*2+t[p+4]; cnt[ctx]++; if(ctx==6) danger++;}}
  int n=X[st][r]; if(n<0){printf("HALT %lld\n",i);return 0;} t[p]=W[st][r]; p+=D[st][r]; st=n;
  if(p<2||p>N-6){printf("edge\n");return 0;}}
 printf("D>0 with 11 on the left, right 4 cells:\n"); for(int c=0;c<16;c++) if(cnt[c]) printf("  %d%d%d%d %lld\n",c>>3&1,c>>2&1,c>>1&1,c&1,cnt[c]);
 printf("dangerous 11 D>0 0110: %lld\n",danger);}
