// soup.c M MAXSTEPS SIDE(L|R) PERIOD [PRINT]: at each round trip (first new extreme on SIDE after the head was in the other half), 
// find the soup = cells between that extreme and the first stretch of 6*PERIOD cells with period PERIOD; print step, soup length, hash, block length
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define N (1<<27)
static uint8_t *tape;
int main(int argc,char**argv){
  const char*m=argv[1]; uint64_t maxs=strtoull(argv[2],0,10); int side=argv[3][0]; int P=atoi(argv[4]); int pr=argc>5?atoi(argv[5]):0; int ss=argc>6?argv[6][0]:side;
  int W[6][2],D[6][2],S[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=m+s*7+b*3; if(p[0]=='-'){W[s][b]=1;D[s][b]=1;S[s][b]=6;}else{W[s][b]=p[0]-'0';D[s][b]=p[1]=='R'?1:-1;S[s][b]=p[2]-'A';}}
  tape=calloc(N,1); long pos=N/2,lo=pos,hi=pos; int st=0; uint64_t t=0; int armed=1; long nev=0;
  while(t<maxs){
    int b=tape[pos]; int ns=S[st][b]; if(ns==6){printf("HALT %llu\n",(unsigned long long)t);return 0;}
    tape[pos]=W[st][b]; pos+=D[st][b]; st=ns; t++;
    if(pos<lo||pos>hi){
      int left=pos<lo; if(left)lo=pos; else hi=pos;
      if(armed && ((left&&side=='L')||(!left&&side=='R'))){
        armed=0; nev++;
        long i; int run=0; uint64_t h=1469598103934665603ULL; long sl=0;
        if(ss==82){ for(i=hi;i-P>=lo;i--){ if(tape[i]==tape[i-P])run++; else run=0; if(run>=6*P)break; }
          long s0=i+run; // soup = s0..hi  (cells right of periodic stretch start)
          sl=hi-s0+1; for(long j=s0;j<=hi;j++){h^=tape[j];h*=1099511628211ULL;}
          long k=i; while(k-P>=lo && tape[k]==tape[k-P])k--; 
          printf("%llu %c %ld %016llx %ld %ld",(unsigned long long)t,'A'+st,sl,(unsigned long long)h,(i+run-k),(k-lo));
          if(pr){putchar(' ');for(long j=s0-P;j<=hi;j++)putchar('0'+tape[j]);} putchar('\n');
        } else { for(i=lo;i+P<=hi;i++){ if(tape[i]==tape[i+P])run++; else run=0; if(run>=6*P)break; }
          long s0=i-run; sl=s0-lo+1; for(long j=lo;j<=s0;j++){h^=tape[j];h*=1099511628211ULL;}
          long k=i; while(k+P<=hi && tape[k]==tape[k+P])k++;
          printf("%llu %c %ld %016llx %ld %ld",(unsigned long long)t,'A'+st,sl,(unsigned long long)h,(k-s0),(hi-k));
          if(pr){putchar(' ');for(long j=lo;j<=s0+P;j++)putchar('0'+tape[j]);} putchar('\n');
        }
      }
    } else if(!armed){ if(side=='R'? pos<(lo+hi)/2 : pos>(lo+hi)/2) armed=1; }
  }
}
