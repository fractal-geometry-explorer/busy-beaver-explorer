#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// usage: snap N  -> at each new left record (state C), print step and compressed tape
#define SZ (1<<22)
static unsigned char tape[SZ];
int main(int argc,char**argv){
  const char*M="1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB";
  int W[6][2],D[6][2],S[6][2];
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=M+7*i+3*r; if(t[2]=='-'){S[i][r]=-1;continue;} W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long long N=atof(argv[1]); long long from=argc>2?atof(argv[2]):0;
  int p=SZ-5000,s=0,lo=p,hi=p;
  for(long long n=0;n<N;n++){
    int r=tape[p]; if(S[s][r]<0){printf("HALT %lld\n",n);return 0;}
    tape[p]=W[s][r]; p+=D[s][r]; s=S[s][r];
    if(p>hi)hi=p;
    if(p<lo){lo=p; if(s==2 && n>=from){
      printf("%lld",n);
      int k=0; int i=lo;
      while(i<=hi){int j=i;while(j<=hi&&tape[j]==tape[i])j++; int l=j-i;
        if(l==1)k++; else { if(k){printf(" %d",k);k=0;} printf(" %c%d",tape[i]?'I':'O',l);} i=j;}
      if(k)printf(" %d",k);
      printf("\n");}}
  }
  return 0;
}
