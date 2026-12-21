#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB ; states A..F=0..5
int W[6][2]={{1,0},{0,0},{1,1},{0,-1},{1,0},{1,1}};
int M[6][2]={{1,1},{-1,1},{-1,-1},{-1,0},{-1,-1},{1,-1}};
int N[6][2]={{1,1},{2,0},{4,3},{4,-1},{5,2},{0,1}};
#define SZ (1<<22)
unsigned char t[SZ];
void prw(long lo,long hi){ // print with a^k compression
  long i=lo;
  while(i<=hi){ long k=0; while(i+1<=hi && t[i]==1&&t[i+1]==0){k++;i+=2;}
    if(k>=3) printf(" a^%ld ",k); else for(long j=0;j<k;j++) printf("10");
    if(i<=hi && !(k>0 && i+1<=hi && t[i]==1&&t[i+1]==0)){ if(k<3 || 1) {printf("%d",t[i]); i++;} }
  }
}
int main(int argc,char**argv){
  long long n=atoll(argv[1]); long p=SZ/2,lo=p,hi=p; int s=0; long lastx=-1;
  for(long long i=0;i<n;i++){
    int r=t[p];
    if(s==1&&r==0&&t[p-1]==1&&t[p-2]==0&&(t[p+1]==1||p==hi)){
      long q=p-1,x=0; while(t[q-1]==0&&t[q-2]==1){q-=2;x++;}  // left word ends before ...(10)^x 1
      // q-1 is last cell of word? word = lo..q-1 (cell q is the '1' of "10"? adjust)
      if(x>lastx){ printf("%lld x=%ld y=%ld |",i,x,(hi-p)/2); prw(lo,q-1); printf("|\n"); }
      lastx=x;
    }
    if(N[s][r]<0){printf("HALT %lld\n",i);return 0;}
    t[p]=W[s][r]; p+=M[s][r]; s=N[s][r]; if(p<lo)lo=p; if(p>hi)hi=p;
  }
}
