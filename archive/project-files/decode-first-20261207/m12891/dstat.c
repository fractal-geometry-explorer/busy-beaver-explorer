// Per-value counts of d = c-2x+2 at round starts, over many random orbits (each stops at its halt).
// If d in {0,1} were reached at the same rate as its neighbours, the counts would be flat.
#include <stdio.h>
#include <stdlib.h>
typedef long long i64;
static int round1(i64 b,i64 c,i64*nb,i64*nc){
  i64 k=0;
  for(;;){
    if(b>=2&&c>=2){ i64 j1=b-1, j2=(c-2)/2+1, j=j1<j2?j1:j2; b-=j;k+=j;c-=2*j; }
    if(b==0){ *nb=3*k+3; *nc=c+2; return 0; }
    if(b==1){
      if(c==0){ if(k==2){b=7;k=2;c=18;continue;} return 1; }
      if(c==1){ if(k==1){b=7;k=2;c=18;continue;} return 1; }
      b=0;k++;c-=2; continue;
    }
    if(c==0){*nb=b-2;*nc=3*k+5;return 0;} *nb=b-2;*nc=3*k+8;return 0;
  }
}
static unsigned long long rs=88172645463325252ULL; static unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){
  i64 NO=atoll(argv[1]), R=atoll(argv[2]), S0=atoll(argv[3]); if(argc>4) rs=atoll(argv[4]);
  i64 cnt[41]={0}, halts=0, warm=100;
  for(i64 o=0;o<NO;o++){
    i64 S=S0+rnd()%S0, b=rnd()%(S+1), c=S-b;
    for(i64 n=0;n<R;n++){
      i64 d=c-2*b+2; if(n>=warm && d>=-20&&d<=20) cnt[d+20]++;
      i64 nb,nc; if(round1(b,c,&nb,&nc)){ if(n>=warm) halts++; break;} b=nb;c=nc;
    }
  }
  printf("orbits %lld rounds %lld S0 %lld: halts after warmup %lld\n",NO,R,S0,halts);
  for(int i=0;i<41;i++) printf("%d:%lld ",i-20,cnt[i]); printf("\n");
}
