// Iterate DeepMind's map (accelerated) for 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA.
// usage: rounds NROUNDS [report_every]
// Prints near misses: rounds whose start (x=b,y=c,k=0) has |y-2x+2| <= 6, with d=y-2x+2 (halt iff d in {0,1}, special cases aside).
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef long long i64;
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10); u64 rep=argc>2?strtoull(argv[2],0,10):0;
  i64 b=4,k=0,c=11; u64 n=0, near[64]={0}, steps=0;
  for(;;){
    // at k==0 round start
    if(k==0){ n++; i64 d=c-2*b+2; if(d>=-30&&d<=30){ near[d+30]++; if(d>=-1&&d<=2) printf("near round %llu b=%lld c=%lld d=%lld S=%lld\n",n,b,c,d,b+c);} 
      if(rep && n%rep==0){printf("round %llu b=%lld c=%lld S=%lld\n",n,b,c,b+c);fflush(stdout);} if(n>=N)break; }
    if(b>=2&&c>=2){ i64 j1=b-1, j2=(c-2)/2+1, j=j1<j2?j1:j2; b-=j;k+=j;c-=2*j; }
    if(b==0){ b=3*k+3; k=0; c=c+2; }
    else if(b==1){
      if(c==0){ if(k==2){b=7;k=2;c=18;} else {printf("HALT round %llu k=%lld c=0\n",n,k);return 0;} }
      else if(c==1){ if(k==1){b=7;k=2;c=18;} else {printf("HALT round %llu k=%lld c=1\n",n,k);return 0;} }
      else { b=0;k=k+1;c-=2; }
    } else { // b>=2, c<2
      if(c==0){ b-=2; c=3*k+5; k=0; } else { b-=2; c=3*k+8; k=0; }
    }
  }
  printf("done %llu rounds b=%lld c=%lld S=%lld\nnear d=-30..30:",n,b,c,b+c); for(int i=0;i<61;i++)printf(" %llu",near[i]); printf("\n");
}
