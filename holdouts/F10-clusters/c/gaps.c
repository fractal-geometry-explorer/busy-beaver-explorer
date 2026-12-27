// At every step where the head is at the left edge of the visited region in state ST, print the tape as the
// run-length coded list of gaps (number of 0s after each 1), starting from the head cell.
// usage: gaps MACHINE MAXSTEPS STATE(letter) OUT
#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
static unsigned char tape[N];
int main(int argc,char**argv){
  const char*m=argv[1]; double maxs=atof(argv[2]); int ST=argv[3][0]-'A'; FILE*o=fopen(argv[4],"w");
  int W[6][2],Mv[6][2],S[6][2];
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*t=m+7*q+3*b;
    if(t[0]=='-'){S[q][b]=-1;W[q][b]=1;Mv[q][b]=1;}else{W[q][b]=t[0]-'0';Mv[q][b]=t[1]=='R'?1:-1;S[q][b]=t[2]-'A';}}
  long p=N/2,lo=p,hi=p; int q=0; unsigned long long t=0;
  while(t<maxs){
    int b=tape[p]; int nq=S[q][b];
    if(nq<0){fprintf(o,"HALT %llu\n",t);break;}
    if(p==lo && q==ST){
      fprintf(o,"%llu |",t);
      long i=lo; int lead=0; while(i<=hi && !tape[i]){lead++;i++;} fprintf(o," z%d",lead);
      int prevg=-1; long cnt=0;
      while(i<=hi){ // tape[i]==1
        long j=i+1; int g=0; while(j<=hi && !tape[j]){g++;j++;}
        if(j>hi) g=-1; // trailing
        if(g==prevg) cnt++; else { if(prevg!=-1||cnt) if(cnt) fprintf(o," %d^%ld",prevg,cnt); prevg=g; cnt=1; }
        i=j;
      }
      if(cnt) fprintf(o," %d^%ld",prevg,cnt);
      fputc('\n',o);
    }
    tape[p]=W[q][b]; p+=Mv[q][b]; q=nq; t++;
    if(p<lo)lo=p; if(p>hi)hi=p;
  }
  fclose(o); return 0;}
