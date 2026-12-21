// dump: at sample steps print state, head offset, tape (lo..hi)
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  char*m=argv[1]; long long N=atoll(argv[2]); long long every=atoll(argv[3]); unsigned long long seed=atoll(argv[4]);
  int w[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){char*t=m+s*7+r*3; if(t[0]=='-'){nx[s][r]=-1;continue;} w[s][r]=t[0]-'0';mv[s][r]=t[1]=='R'?1:-1;nx[s][r]=t[2]-'A';}
  int L=1<<22; unsigned char*tp=calloc(L,1); long p=L/2; int s=0; long lo=p,hi=p;
  long long next=every/2+seed%every;
  for(long long i=0;i<N;i++){
    if(i==next){ printf("%lld %c %ld ",i,'A'+s,p-lo); for(long x=lo;x<=hi;x++)putchar('0'+tp[x]); putchar('\n'); seed=seed*6364136223846793005ULL+1442695040888963407ULL; next=i+every/2+(seed>>33)%every; }
    int r=tp[p]; if(nx[s][r]<0){printf("HALT\n");return 0;}
    tp[p]=w[s][r]; p+=mv[s][r]; s=nx[s][r]; if(p<lo)lo=p; if(p>hi)hi=p;
  }
}
