// generic 6-state 2-symbol TM sim; reads machine, initial tape string with head marker; prints right-turn events
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],Mv[6][2],Nx[6][2];
int main(int argc,char**argv){
  const char*m=argv[1]; // machine
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*g=m+7*s+3*b; if(g[2]=='-'){Nx[s][b]=-1;continue;} W[s][b]=g[0]-'0';Mv[s][b]=g[1]=='R'?1:-1;Nx[s][b]=g[2]-'A';}
  const char*tp=argv[2]; int st=argv[3][0]-'A'; long long maxs=atoll(argv[4]);
  long N=1<<26; unsigned char*t=calloc(N,1); long off=N/2; long p=off; long i=off;
  for(const char*c=tp;*c;c++){ if(*c=='>'){p=i;continue;} if(*c=='0'||*c=='1'){t[i++]=*c-'0';} }
  long long n=0;
  while(n<maxs){ int b=t[p]; if(Nx[st][b]<0){printf("HALT %lld\n",n);return 0;} t[p]=W[st][b]; p+=Mv[st][b]; st=Nx[st][b]; n++; if(p<2||p>N-3){printf("OOB\n");return 1;} }
  // dump tape
  long lo=0,hi=N-1; while(lo<N&&!t[lo])lo++; while(hi>0&&!t[hi])hi--; if(p<lo)lo=p; if(p>hi)hi=p;
  printf("RUN %lld\n",n); for(long k=lo;k<=hi;k++){ if(k==p)printf("%c>",'A'+st); putchar('0'+t[k]);} printf("\n");
}
