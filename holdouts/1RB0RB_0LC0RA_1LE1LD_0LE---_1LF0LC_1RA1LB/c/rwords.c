// Distinct left or right words of the run, (10)^k with k>=K written as A.  usage: rwords STEPS K SIDE(0 right incl. head, 1 left)
// distinct right-hand words (head cell .. right end), with (10)^k k>=K -> 'A', printed reversed? (no: tape order)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,1},{0,-1},{1,0},{1,1}};
int M[6][2]={{1,1},{-1,1},{-1,-1},{-1,0},{-1,-1},{1,-1}};
int N[6][2]={{1,1},{2,0},{4,3},{4,-1},{5,2},{0,1}};
#define SZ (1<<22)
unsigned char t[SZ];
char buf[1<<16];
int main(int argc,char**argv){
  long long n=atoll(argv[1]); int K=atoi(argv[2]); int side=atoi(argv[3]); long p=SZ/2,lo=p,hi=p; int s=0;
  for(long long i=0;i<n;i++){
    int r=t[p];
    int b=0;
    if(side==0){ // right word from p to hi
      long q=p;
      while(q<=hi){ long k=0,z=q; while(z+1<=hi && t[z]==1&&t[z+1]==0){k++;z+=2;}
        if(k>=K){buf[b++]='A';q=z;continue;} buf[b++]='0'+t[q];q++; if(b>1000)break;}
    } else { // left word from lo to p-1 , compress
      long q=lo;
      while(q<=p-1){ long k=0,z=q; while(z+1<=p-1 && t[z]==1&&t[z+1]==0){k++;z+=2;}
        if(k>=K){buf[b++]='A';q=z;continue;} buf[b++]='0'+t[q];q++; if(b>1000)break;}
    }
    buf[b]=0; if(b<=1000) puts(buf); else puts("LONG");
    if(N[s][r]<0){printf("HALT %lld\n",i);return 0;}
    t[p]=W[s][r]; p+=M[s][r]; s=N[s][r]; if(p<lo)lo=p; if(p>hi)hi=p;
  }
}
