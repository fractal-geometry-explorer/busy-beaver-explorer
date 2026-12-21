// print the tape each time the head crosses absolute boundary B (relative to the start position) between T1 and T2
#include <stdio.h>
#include <stdlib.h>
#define N (1<<24)
int main(int argc,char**argv){
  char*m=argv[1]; long long T1=atoll(argv[2]),T2=atoll(argv[3]); long B=atol(argv[4]);
  int w[6][2],d[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){char*t=m+7*s+3*b; if(t[2]=='-'){ns[s][b]=-1;continue;} w[s][b]=t[0]-'0'; d[s][b]=t[1]=='R'?1:-1; ns[s][b]=t[2]-'A';}
  unsigned char*tp=calloc(N,1); long o=N/2,p=o,lo=p,hi=p; int st=0;
  for(long long t=0;t<T2;t++){
    int b=tp[p]; if(ns[st][b]<0){printf("HALT %lld\n",t);return 0;}
    long op=p; tp[p]=w[st][b]; p+=d[st][b]; st=ns[st][b];
    if(p<lo)lo=p; if(p>hi)hi=p;
    if(t>=T1 && ((op==o+B-1&&p==o+B)||(op==o+B&&p==o+B-1))){
      printf("%lld %c%c ",t+1,p>op?'>':'<','A'+st);
      for(long i=lo;i<=hi;i++){ if(i==p) putchar('['); putchar('0'+tp[i]); if(i==p) putchar(']');} putchar('\n');
    }
  }
  printf("lo %ld hi %ld\n",lo-o,hi-o);
}
