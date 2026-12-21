#include <stdio.h>
#include <stdlib.h>
int W[6][2]={{1,1},{1,0},{1,1},{0,1},{1,0},{-1,0}};
int M[6][2]={{1,-1},{1,-1},{-1,1},{-1,-1},{1,1},{0,-1}};
int S[6][2]={{1,3},{2,4},{0,4},{5,0},{1,1},{-1,1}};
#define SZ 4000000
unsigned char t[SZ];
int main(int argc,char**argv){
  long long maxs=atoll(argv[1]);
  int p=SZ/2,s=0,mn=p;
  for(long long n=0;n<maxs;n++){
    int r=t[p];
    if(p<=mn+1){ printf("step %lld pos %d state %c reads %d | tape: ",n,p-SZ/2,"ABCDEF"[s],r); for(int i=mn-1;i<mn+14;i++){ if(i==p)printf("[%d]",t[i]); else printf("%d",t[i]);} printf("\n"); }
    if(s==5&&r==0){printf("HALT\n");return 0;}
    t[p]=W[s][r]; p+=M[s][r]; s=S[s][r]; if(p<mn)mn=p;
  }
}
