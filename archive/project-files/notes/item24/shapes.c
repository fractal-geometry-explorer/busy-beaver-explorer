#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,1},{0,-1},{1,0},{1,1}};
int M[6][2]={{1,1},{-1,1},{-1,-1},{-1,0},{-1,-1},{1,-1}};
int N[6][2]={{1,1},{2,0},{4,3},{4,-1},{5,2},{0,1}};
#define SZ (1<<22)
unsigned char t[SZ];
char buf[1<<20];
// print whole tape lo..hi with (10)^k k>=2 -> 'A', head marked
int main(int argc,char**argv){
  long long n=atoll(argv[1]); long p=SZ/2,lo=p,hi=p; int s=0; long long every=atoll(argv[2]);
  for(long long i=0;i<n;i++){
    int r=t[p];
    if(s==1&&r==0&&t[p-1]==1&&t[p-2]==0&&(t[p+1]==1||p==hi) && i>every){
      long q=lo; int b=0;
      while(q<=hi){
        if(q==p){buf[b++]='B';q++;continue;}
        long k=0; long z=q; while(z+1<=hi && z!=p && z+1!=p && t[z]==1&&t[z+1]==0){k++;z+=2;}
        if(k>=2){buf[b++]='A'; q=z; continue;}
        buf[b++]='0'+t[q]; q++;
      }
      buf[b]=0; puts(buf);
    }
    if(N[s][r]<0){printf("HALT %lld\n",i);return 0;}
    t[p]=W[s][r]; p+=M[s][r]; s=N[s][r]; if(p<lo)lo=p; if(p>hi)hi=p;
  }
}
