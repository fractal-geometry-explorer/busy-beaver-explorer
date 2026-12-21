// For the halving-marker machine: from tape 00 (10)^(n-1) 1 with C at the left edge, run until the next time
// C is at the left edge with the tape again of the form 00 (10)^(m-1) 1; print n m steps (or HALT).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<22)
static unsigned char tape[N];
int main(int argc,char**argv){
  const char*m="1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---";
  int W[6][2],Mv[6][2],S[6][2];
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*t=m+7*q+3*b;
    if(t[0]=='-'){S[q][b]=-1;W[q][b]=1;Mv[q][b]=1;}else{W[q][b]=t[0]-'0';Mv[q][b]=t[1]=='R'?1:-1;S[q][b]=t[2]-'A';}}
  int n0=atoi(argv[1]),n1=atoi(argv[2]);
  for(int n=n0;n<=n1;n++){
    memset(tape,0,N); long base=N/4; long p=base,lo=p,hi;
    long i=base+2; for(int k=0;k<n-1;k++){tape[i]=1;i+=2;} tape[i]=1; hi=i;
    int q=2; unsigned long long t=0; int res=-1;
    while(t<4e10){
      int b=tape[p]; int nq=S[q][b]; if(nq<0){res=-2;break;}
      tape[p]=W[q][b]; p+=Mv[q][b]; q=nq; t++; if(p<lo)lo=p; if(p>hi)hi=p;
      if(p==lo && q==2 && getenv("V")){ long e=hi; while(!tape[e]) e--; long j=p; int z=0; while(!tape[j]){z++;j++;} printf("  t=%llu z%d",t,z); int pg=-9,c=0; while(j<=e){ long k=j+1; int g=0; while(k<=e&&!tape[k]){g++;k++;} if(k>e) g=-1; if(g==pg)c++; else {if(c)printf(" %d^%d",pg,c); pg=g;c=1;} j=k;} printf(" %d^%d\n",pg,c);}
      if(p==lo && q==2){
        // check form 00 (10)^* 1
        long e=hi; while(!tape[e]) e--;
        if(tape[p]==0&&tape[p+1]==0&&tape[p+2]==1){ int ok=1; long j=p+2; int cnt=0;
          while(j<e){ if(tape[j]!=1||tape[j+1]!=0){ok=0;break;} j+=2; cnt++; }
          if(ok && j==e){ res=cnt+1; break; } }
      }
    }
    if(res==-2) printf("%d HALT %llu\n",n,t); else printf("%d %d %llu\n",n,res,t);
    fflush(stdout);
  }}
