#include <stdio.h>
#include <stdlib.h>
int W[6][2]={{1,1},{1,0},{1,1},{0,1},{1,0},{-1,0}};
int M[6][2]={{1,-1},{1,-1},{-1,1},{-1,-1},{1,1},{0,-1}};
int S[6][2]={{1,3},{2,4},{0,4},{5,0},{1,1},{-1,1}};
#define SZ 4000000
unsigned char t[SZ];
// usage: dump maxsteps T1 T2 ... : print at turnaround counts listed
int main(int argc,char**argv){
  long long maxs=atoll(argv[1]); int nt=argc-2; long long T[100]; for(int i=0;i<nt;i++)T[i]=atoll(argv[i+2]);
  int p=SZ/2,s=0,mx=p,mn=p; long long tk=0; int ti=0;
  for(long long n=0;n<maxs&&ti<nt;n++){
    int r=t[p]; if(s==5&&r==0){printf("HALT %lld\n",n);return 0;}
    t[p]=W[s][r]; p+=M[s][r]; s=S[s][r]; if(p<mn)mn=p;
    if(p>mx){mx=p;}
    if(s==2&&t[p]==0&&p==mx&&t[p-1]==1){
      tk++;
      if(tk==T[ti]){
        int b=p-1; while(t[b])b--;
        printf("turn %lld steps %lld N %d b %d mn %d cells ",tk,n+1,p-1-b,b-SZ/2,mn-SZ/2);
        for(int i=mn;i<=b;i++)putchar('0'+t[i]); printf("\n"); ti++;
      }
    }
  }
}
