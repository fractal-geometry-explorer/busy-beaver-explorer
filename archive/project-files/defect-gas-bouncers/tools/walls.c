// at each new record on fast side, print domain walls (adjacent equal cells) as offset from slow end
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){
  char*m=argv[1]; long long N=atoll(argv[2]); int fastR=argv[3][0]=='R'; long long from=atoll(argv[4]); int every=argc>5?atoi(argv[5]):1;
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  int L=1<<22; unsigned char*tp=calloc(L,1); long p=L/2,lo=p,hi=p; int st=0; long long cnt=0;
  for(long long n=0;n<N;n++){int r=tp[p]; if(H[st][r]){printf("HALT %lld\n",n);return 0;}
    tp[p]=W[st][r];p+=D[st][r];st=S[st][r];
    static long mn=1L<<40,mx=-1; if(p<mn)mn=p; if(p>mx)mx=p; int rec=0; if(p<lo){lo=p;if(!fastR)rec=1;} if(p>hi){hi=p;if(fastR)rec=1;}
    if(rec&&n>=from&&(cnt++%every==0)){
      printf("%lld %ld %ld :",n,hi-lo,fastR?mn-lo:hi-mx); mn=1L<<40; mx=-1;
      if(fastR){ for(long i=lo;i<hi;i++) if(tp[i]==tp[i+1]) printf(" %ld%c",i-lo,tp[i]?'b':'z'); }
      else { for(long i=hi;i>lo;i--) if(tp[i]==tp[i-1]) printf(" %ld%c",hi-i,tp[i]?'b':'z'); }
      printf("\n");}
  }
}
