// passrun MACHINE MAXSTEPS : stdin lines "cells"; head on blank right of cells, state B.
// run until head is again at a new rightmost cell in state B; print "OK steps leftvisit cells" or HALT/BUDGET
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static char buf[1<<23], out[1<<23];
int main(int argc,char**argv){
  const char*M=argv[1]; long long maxs=atoll(argv[2]);
  int nw[6][2],mv[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+s*7+r*3; if(p[0]=='-'){ns[s][r]=-1;continue;} nw[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;ns[s][r]=p[2]-'A';}
  long long N=1<<23; unsigned char*t=malloc(N);
  while(scanf("%s",buf)==1){
    long long L=strlen(buf); memset(t,0,N); long long base=N/2;
    for(long long i=0;i<L;i++) t[base+i]=buf[i]-'0';
    long long pos=base+L, lo=base, hi=base+L; int s=1; long long k=0; int res=0, lv=0;
    // lo: leftmost written cell index observed
    while(1){
      if(k>=maxs){res=2;break;}
      int r=t[pos]; if(ns[s][r]<0){res=1;break;}
      t[pos]=nw[s][r]; pos+=mv[s][r]; s=ns[s][r]; k++;
      if(pos<lo){lo=pos;lv++;}
      if(pos>hi){hi=pos; if(s==1){res=0;break;}}
      if(pos<=1||pos>=N-2){res=3;break;}
    }
    if(res==0){ long long a=lo; while(a<pos && t[a]==0) a++; long long n=0; for(long long i=a;i<pos;i++) out[n++]='0'+t[i]; out[n]=0; printf("OK %lld %d %s\n",k,lv,n?out:"-"); }
    else printf("%s %lld\n",res==1?"HALT":res==2?"BUDGET":"OOB",k);
    fflush(stdout);
  }
}
