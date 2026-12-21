// Direct simulator that prints the tape, compressed by a period P, at each full sweep (head at the left edge after
// having touched the right edge, or vice versa). Tape token: maximal stretch with x[i]==x[i+P] and length>=8P is
// printed as word^count (word = its first P cells), the rest literally.  usage: rounds MACHINE MAXSTEPS P OUT
#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
static int MAXP=12;
static unsigned char tape[N];
int main(int argc,char**argv){
  const char*m=argv[1]; double maxs=atof(argv[2]); MAXP=atoi(argv[3]); FILE*o=fopen(argv[4],"w");
  int W[6][2],Mv[6][2],S[6][2];
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*t=m+7*q+3*b;
    if(t[0]=='-'){S[q][b]=-1;W[q][b]=1;Mv[q][b]=1;}else{W[q][b]=t[0]-'0';Mv[q][b]=t[1]=='R'?1:-1;S[q][b]=t[2]-'A';}}
  long p=N/2,lo=p,hi=p; int q=0; unsigned long long t=0; int last=0; // 1 = last touched left, 2 = right
  while(t<maxs){
    int b=tape[p]; int nq=S[q][b];
    if(nq<0){fprintf(o,"HALT %llu\n",t);break;}
    int side=(p==lo)?1:(p==hi)?2:0;
    if(side && side!=last){
      fprintf(o,"%llu %c%c ",t,side==1?'L':'R','A'+q);
      long i=lo;
      while(i<=hi){
        int bp=0; long blen=0;
        for(int P=1;P<=MAXP;P++){ long j=i; while(j+P<=hi && tape[j]==tape[j+P]) j++; long len=((j-i+P)/P)*P;
          if(len>=8*P && len>blen*1.1){bp=P;blen=len;} }
        if(bp){ for(int k=0;k<bp;k++)fputc('0'+tape[i+k],o); fprintf(o,"^%ld ",blen/bp); i+=blen; }
        else { fputc('0'+tape[i],o); i++; }
      }
      fputc('\n',o); last=side;
    }
    tape[p]=W[q][b]; p+=Mv[q][b]; q=nq; t++;
    if(p<lo)lo=p; if(p>hi)hi=p;
  }
  fclose(o); return 0;}
