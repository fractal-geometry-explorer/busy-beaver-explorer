// passloop MACHINE MAXSTEPS EVERYPASS < cells : run from cells (head right, state B), print cells at B-right moments
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static char buf[1<<22];
int main(int argc,char**argv){
  const char*M=argv[1]; long long maxs=atoll(argv[2]); int ev=atoi(argv[3]);
  int nw[6][2],mv[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+s*7+r*3; if(p[0]=='-'){ns[s][r]=-1;continue;} nw[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;ns[s][r]=p[2]-'A';}
  if(scanf("%s",buf)!=1) return 1;
  long long N=1<<24; unsigned char*t=calloc(N,1); long long base=N/2, L=strlen(buf);
  for(long long i=0;i<L;i++) t[base+i]=buf[i]-'0';
  long long pos=base+L, lo=base, hi=base+L; int s=1; long long k=0, np=0;
  while(k<maxs){
    int r=t[pos]; if(ns[s][r]<0){printf("HALT %lld\n",k);return 0;}
    t[pos]=nw[s][r]; pos+=mv[s][r]; s=ns[s][r]; k++;
    if(pos<lo) lo=pos;
    if(pos>hi){hi=pos; if(s==1){ np++; if(np%ev==0){ printf("%lld ",k); long long a=lo; while(a<pos&&!t[a])a++; for(long long i=a;i<pos;i++) putchar('0'+t[i]); printf(" B>0\n"); } } }
    if(pos<2||pos>N-2){printf("OOB\n");return 0;}
  }
  printf("RUN %lld\n",k);
}
