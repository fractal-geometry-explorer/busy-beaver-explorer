// Direct simulator: writes tape snapshots at ~log-spaced times, each taken when the head next stands at
// the left or right edge of the visited region. usage: snap MACHINE MAXSTEPS NSNAP OUT
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define N (1<<26)
static unsigned char tape[N];
int main(int argc,char**argv){
  const char*m=argv[1]; double maxs=atof(argv[2]); int ns=atoi(argv[3]); FILE*o=fopen(argv[4],"w");
  int W[6][2],Mv[6][2],S[6][2];
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*t=m+7*q+3*b;
    if(t[0]=='-'){S[q][b]=-1;W[q][b]=1;Mv[q][b]=1;}else{W[q][b]=t[0]-'0';Mv[q][b]=t[1]=='R'?1:-1;S[q][b]=t[2]-'A';}}
  long p=N/2,lo=p,hi=p; int q=0; unsigned long long t=0; double next=1e4; int k=0;
  double fac=pow(maxs/1e4,1.0/(ns-1)); int armed=0;
  while(t<maxs){
    int b=tape[p]; int nq=S[q][b];
    if(nq<0){fprintf(o,"HALT %llu\n",t);fclose(o);return 0;}
    if(armed && (p==lo||p==hi)){
      fprintf(o,"T %llu %ld %d %c ",t,p-lo,q,p==lo?'L':'R');
      for(long i=lo;i<=hi;i++)fputc('0'+tape[i],o); fputc('\n',o);
      armed=0; k++; next*=fac;
    }
    tape[p]=W[q][b]; p+=Mv[q][b]; q=nq; t++;
    if(p<lo){lo=p; if(lo<1){fprintf(o,"OOB\n");break;}} if(p>hi){hi=p; if(hi>=N-1){fprintf(o,"OOB\n");break;}}
    if(!armed && t>=next) armed=1;
  }
  fclose(o); return 0;}
