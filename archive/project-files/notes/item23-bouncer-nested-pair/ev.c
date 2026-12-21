#include <stdio.h>
#include <stdlib.h>
int W[6][2]={{1,-1},{1,0},{1,1},{1,1},{0,1},{1,0}};
int Mv[6][2]={{1,0},{-1,-1},{1,-1},{-1,1},{-1,-1},{-1,1}};
int Nx[6][2]={{1,-1},{2,2},{3,1},{4,3},{0,5},{3,5}};
#define N 4000000
unsigned char t[N];
int main(int argc,char**argv){
  long long steps=atoll(argv[1]); long long every=atoll(argv[2]); int shown=0;
  int p=N/2,q=0; int lo=p,hi=p;
  for(long long s=0;s<steps;s++){
    int c=t[p];
    if(s%every==0 && s>100000){
      int i=lo; while(t[i]==0)i++; int j=hi; while(t[j]==0)j--;
      int run=0,start=0;
      for(int x=i;x<=j;x++){ if(t[x]==0){ if(!run)start=x; run++;} else { if(run && run%2==0 && shown<40){shown++;
          printf("step %lld state %c head %d gap %d at %d..%d (rel %d)  ",s,'A'+q,p-lo,run,start-lo,x-1-lo,start-p);
          for(int y=start-12;y<x+12;y++) putchar(y==p?'[':'0'+t[y]); printf("\n");} run=0;} }
    }
    t[p]=W[q][c]; int nq=Nx[q][c]; p+=Mv[q][c]; q=nq; if(p<lo)lo=p; if(p>hi)hi=p;
  }
}
