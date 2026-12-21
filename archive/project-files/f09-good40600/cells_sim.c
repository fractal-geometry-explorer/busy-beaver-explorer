// cell simulator of 32883 table from state given; at every step dump left-part run classes (far-left first) and right-part (far-right first), hashed counts
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{1,0},{0,0},{1,1},{1,0},{1,-1}};
int D[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{1,-1},{-1,0}};
int Q[6][2]={{1,0},{2,4},{3,1},{0,5},{0,5},{2,-1}};
#define N 2000000
unsigned char t[N];
int main(int argc,char**argv){
  long long steps=atoll(argv[1]); int q=atoi(argv[2]); long long every=atoll(argv[3]);
  long h=N/2,lo=h,hi=h;
  for(long long s=0;s<steps;s++){
    int b=t[h]; if(Q[q][b]<0){printf("HALT\n");return 0;}
    t[h]=W[q][b]; int d=D[q][b]; q=Q[q][b]; h+=d; if(h<lo)lo=h; if(h>hi)hi=h;
    if(s%every==0){
      // left part: cells lo..h-1 ; right part: h..hi (head cell included in right)
      long p=lo; while(p<h && !t[p]) p++;
      printf("%c ","ABCDEF"[q]);
      // runs of left part from p to h-1
      long i=p; while(i<h){ long j=i; while(j+1<h && t[j+1]!=t[j]) j++; printf("%ld%c ",j-i+1, t[i]?'+':'-'); i=j+1;}
      printf("| ");
      long e=hi; while(e>=h && !t[e]) e--;
      i=e; while(i>=h){ long j=i; while(j-1>=h && t[j-1]!=t[j]) j--; printf("%ld%c ",i-j+1,t[i]?'+':'-'); i=j-1;}
      printf("\n");
    }
  }
}
