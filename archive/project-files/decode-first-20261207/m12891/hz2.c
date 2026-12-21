// Halting-time distribution of the round map from many starts (x, c) with x+c = S0.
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
int main(int argc,char**argv){
  i64 S0=atoll(argv[1]), R=atoll(argv[2]); int step=argc>3?atoi(argv[3]):1;
  i64 hist[64]={0}; i64 surv=0, tot=0;
  for(i64 x=0;x<=S0;x+=step){ i64 b=x,c=S0-x; tot++; i64 n;
    for(n=1;n<=R;n++){ i64 nb,nc; if(round1(b,c,&nb,&nc)) break; b=nb;c=nc; }
    if(n>R){ surv++; printf("S %lld %lld\n",b,c);} else { int l=0; while((1LL<<(l+1))<=n) l++; hist[l]++; }
  }
  printf("S0=%lld starts=%lld rounds<=%lld survivors=%lld\n",S0,tot,R,surv);
  for(int l=0;l<64;l++) if(hist[l]) printf("halt rounds in [2^%d,2^%d): %lld\n",l,l+1,hist[l]);
}
