// snap TM N K : run TM from blank for N steps; at K geometric sample times, for each (state F, move dir d)
// output the half-tape starting at the head in direction d (head just moved in direction d, now in state F).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define SZ (1<<24)
unsigned char *tape; int nst[6][2], mv[6][2], wr[6][2];
int main(int c,char**v){
  char*tm=v[1]; long long N=atoll(v[2]); int K=atoi(v[3]);
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){char*t=tm+7*s+3*b; if(t[2]=='-'){nst[s][b]=-1;continue;}
    wr[s][b]=t[0]-'0'; mv[s][b]=t[1]=='R'?1:-1; nst[s][b]=t[2]-'A';}
  tape=calloc(SZ,1); long long p=SZ/2, lo=p, hi=p; int s=0; long long t=0;
  for(int k=1;k<=K;k++){
    long long T=(long long)(N*pow((double)k/K,2.0));
    while(t<T){int b=tape[p]; int ns=nst[s][b]; if(ns<0){printf("HALT %lld\n",t);return 0;}
      tape[p]=wr[s][b]; p+=mv[s][b]; s=ns; t++; if(p<lo)lo=p; if(p>hi)hi=p; if(p<1||p>=SZ-1){printf("EDGE\n");return 0;}}
    int seen[6][2]; memset(seen,0,sizeof seen); int need=12; long long extra=0;
    int lastd=0;
    while(need>0 && extra<2000000){
      int b=tape[p]; int ns=nst[s][b]; if(ns<0){printf("HALT %lld\n",t);return 0;}
      tape[p]=wr[s][b]; int d=mv[s][b]; p+=d; s=ns; t++; extra++; if(p<lo)lo=p; if(p>hi)hi=p;
      int di=d>0; if(!seen[s][di]){seen[s][di]=1; need--;
        printf("S %d %lld %c %c ",k,t,'A'+s,d>0?'R':'L');
        if(d>0){long long e=hi; while(e>p&&!tape[e])e--; for(long long i=p;i<=e;i++)putchar('0'+tape[i]);}
        else{long long e=lo; while(e<p&&!tape[e])e++; for(long long i=p;i>=e;i--)putchar('0'+tape[i]);}
        putchar('\n');}
    }
  }
  return 0;
}
