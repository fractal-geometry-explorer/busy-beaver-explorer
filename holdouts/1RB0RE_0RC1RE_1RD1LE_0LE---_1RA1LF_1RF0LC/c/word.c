// dump tape at visits as word: a0 s1 a1 s2 a2 ... (tape = F>0 1 (10)^a0 s1 (10)^a1 ... then tail)
#include <stdio.h>
#include <stdlib.h>
int W[6][2]={{1,0},{0,1},{1,1},{0,-1},{1,1},{1,0}};
int D[6][2]={{1,1},{1,1},{1,-1},{-1,0},{1,-1},{1,-1}};
int N[6][2]={{1,4},{2,4},{3,4},{4,-1},{0,5},{5,2}};
#define SZ (1<<27)
unsigned char tp[SZ];
int main(int argc,char**argv){
  long long steps=atoll(argv[1]); long long v0=argc>2?atoll(argv[2]):0;
  long p=SZ/2,lo=p,hi=p; int q=0; long long ev=0;
  long long last=0;
  for(long long t=0;t<steps;t++){
    int s=tp[p];
    if(N[q][s]<0){printf("HALT %lld\n",t);return 0;}
    tp[p]=W[q][s]; long np=p+D[q][s]; q=N[q][s]; p=np;
    if(p<lo)lo=p; if(p>hi)hi=p;
    if(p==lo && q==5 && tp[p]==0){
      ev++;
      if(ev<v0) {last=t+1;continue;}
      printf("v%lld t%lld dt%lld:",ev,t+1,t+1-last); last=t+1;
      if(tp[lo+1]!=1){printf(" BADPREFIX\n");continue;}
      long i=lo+2; long a=0;
      // find last 1
      long zz=hi; while(zz>lo && tp[zz]==0) zz--;
      while(i<=zz){
        if(i+1<=zz+1 && tp[i]==1 && tp[i+1]==0){a++;i+=2;}
        else {printf(" %ld [%d]",a,tp[i]);a=0;i++;}
      }
      printf(" %ld | tail %ld\n",a,hi-zz);
    }
  }
}
