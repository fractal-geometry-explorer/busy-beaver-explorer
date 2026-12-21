// resume: read "STATE HEAD TAPE" from stdin (head = index in TAPE), run with given mode
// usage: resume MAXSTEPS every N   |  resume MAXSTEPS lmin (print at each new leftmost cell)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,1},{1,1},{1,1},{0,0},{1,0},{1,-1}};
static const int D[6][2]={{1,1},{-1,-1},{1,-1},{-1,-1},{-1,1},{-1,0}};
static const int S[6][2]={{1,0},{2,4},{0,3},{1,2},{5,4},{1,-1}};
#define SZ (1<<20)
unsigned char tape[SZ];
void pr(long long k,long long h,int st,long long lo,long long hi){
  printf("%lld h=%lld ",k,h-SZ/2);
  long long i=lo;
  while(i<=hi){ if(i==h){printf("%c>%d ",'A'+st,tape[i]);i++;continue;}
    int v=tape[i];long long j=i; while(j<=hi&&j!=h&&tape[j]==v)j++;
    if(j-i==1)printf("%d ",v);else printf("%d^%lld ",v,j-i); i=j;}
  printf("\n");
}
int main(int argc,char**argv){
  long long maxs=atoll(argv[1]); int mode=strcmp(argv[2],"every")==0?0:1; long long N=argc>3?atoll(argv[3]):1;
  char st_c; long long hidx; static char buf[SZ];
  if(scanf(" %c %lld %s",&st_c,&hidx,buf)!=3) return 1;
  int st=st_c-'A'; long long base=SZ/2; long long len=strlen(buf);
  for(long long i=0;i<len;i++) tape[base+i]=buf[i]-'0';
  long long h=base+hidx, lo=base, hi=base+len-1;
  for(long long k=1;k<=maxs;k++){
    int r=tape[h]; if(S[st][r]<0){printf("HALT %lld\n",k);pr(k,h,st,lo,hi);return 0;}
    int ns=S[st][r]; tape[h]=W[st][r]; h+=D[st][r]; st=ns;
    if(h<lo){lo=h; if(mode==1){pr(k,h,st,lo,hi);} }
    if(h>hi){hi=h;}
    if(mode==0 && k%N==0) pr(k,h,st,lo,hi);
  }
  pr(maxs,h,st,lo,hi);
}
