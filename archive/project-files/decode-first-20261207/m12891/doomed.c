// Backward analysis: for every round start (x zeros, c ones, k=0) with S=x+c<=N, decide whether the round map
// reaches a halt before S exceeds N.  usage: doomed N [mod]  -> prints per S-band the doomed fraction, and
// residue statistics of doomed vs all states.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long i64;
// returns 1 if halts in this round, else sets *nx,*nc to next round start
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
  i64 N=atoll(argv[1]);
  unsigned char **D=malloc((N+1)*sizeof(*D));
  for(i64 S=0;S<=N;S++){D[S]=calloc(S+1,1);}
  for(i64 S=N;S>=0;S--) for(i64 x=0;x<=S;x++){
    i64 nb,nc; if(round1(x,S-x,&nb,&nc)){D[S][x]=2;continue;}
    i64 S2=nb+nc; if(S2<=S){fprintf(stderr,"S not increasing at %lld %lld\n",x,S);exit(1);}
    if(S2<=N && D[S2][nb]) D[S][x]=1;
  }
  // doomed fraction per band
  for(i64 lo=1;lo<=N/2;lo*=2){ i64 hi=2*lo; double tot=0,dm=0,h=0; for(i64 S=lo;S<hi;S++) for(i64 x=0;x<=S;x++){tot++; if(D[S][x])dm++; if(D[S][x]==2)h++;}
    printf("S in [%lld,%lld): states %.0f halting-now %.0f doomed(within N) %.0f frac %.5f\n",lo,hi,tot,h,dm,dm/tot);}
  // write doomed list for small S
  FILE*f=fopen("doomed_list.txt","w"); for(i64 S=0;S<=N/4;S++)for(i64 x=0;x<=S;x++) if(D[S][x]) fprintf(f,"%lld %lld %d\n",x,S-x,D[S][x]); fclose(f);
  // orbit from start: which of its states are doomed?
  i64 b=4,c=11; int r=0; while(b+c<=N){ if(D[b+c][b]) printf("orbit state doomed: %lld %lld\n",b,c); i64 nb,nc; if(round1(b,c,&nb,&nc)){printf("halt\n");break;} b=nb;c=nc;r++;}
  printf("orbit rounds within N: %d\n",r);
}
