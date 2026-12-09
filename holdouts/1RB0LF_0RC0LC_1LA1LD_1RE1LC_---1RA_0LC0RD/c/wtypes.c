// at right records: list walls as type strings: (offset of left-run end rel. its phase) literal Δ ; print per record
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<24)
static unsigned char tp[N];
static int W[6][2]={{1,0},{0,0},{1,1},{1,1},{0,1},{0,0}};
static int D[6][2]={{1,-1},{1,-1},{-1,-1},{1,-1},{0,1},{-1,1}};
static int NX[6][2]={{1,5},{2,2},{0,3},{4,2},{-1,0},{2,3}};
static const int PAT[7]={0,1,0,1,1,1,1};
long P0=N/2;
int md(long a){return ((a%7)+7)%7;}
void seg(long lo,long hi){
  long i=lo; int lastph=-1; long lastend=0; char lit[64]; int nl=0; int first=1;
  while(i<=hi){
    long best=0; int bp=0;
    for(int ph=0;ph<7;ph++){ long j=i; while(j<=hi && tp[j]==PAT[md(j-P0-ph)]) j++; if(j-i>best){best=j-i;bp=ph;} }
    if(best>=14){
      if(lastph>=0){ lit[nl]=0; printf(" |%d%s%d@%ld|", md(lastend-P0-lastph), nl?lit:"", md(bp-lastph), lastend-P0); }
      else if(nl){ lit[nl]=0; printf(" <%s>",lit);} 
      printf(" %ld",best); lastph=bp; i+=best; lastend=i; nl=0; }
    else { if(nl<60) lit[nl++]='0'+tp[i]; i++; }
  }
  if(nl){lit[nl]=0;printf(" <%s>",lit);}
  putchar('\n');
}
int main(int argc,char**argv){
  long long T=atoll(argv[1]); long long from=argc>2?atoll(argv[2]):0; int every=argc>3?atoi(argv[3]):1;
  long p=P0,lo=p,hi=p,mn=p; int s=0; long long cnt=0;
  for(long long t=0;t<T;t++){
    int b=tp[p]; if(NX[s][b]<0){printf("HALT %lld\n",t);return 0;}
    tp[p]=W[s][b]; p+=D[s][b]; s=NX[s][b];
    if(p<mn) mn=p;
    if(p<lo){lo=p;}
    if(p>hi){hi=p; if(s==1){ if(t>=from && (cnt++%every)==0){printf("t=%lld d=%ld:",t+1,hi-mn);seg(lo,hi-1);} mn=p;}}
  }
}
