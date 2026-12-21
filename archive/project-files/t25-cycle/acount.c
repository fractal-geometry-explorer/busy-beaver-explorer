#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
static unsigned char t[N];
int W[6][2]={{1,0},{0,0},{1,0},{1,0},{1,1},{1,0}};
int M[6][2]={{1,0},{1,-1},{-1,1},{1,-1},{1,1},{-1,-1}};
int S[6][2]={{1,-1},{2,5},{3,4},{2,1},{3,0},{1,2}};
int main(int argc,char**argv){
  long long to=atoll(argv[1]); long long na=0; int h=N/2,s=0; long long first[8]; int nf=0;
  for(long long i=0;i<to;i++){int r=t[h]; if(s==0){na++; if(nf<8)first[nf++]=i; if(r){printf("HALT %lld\n",i);return 0;}}
    t[h]=W[s][r]; h+=M[s][r]; s=S[s][r];}
  printf("A visits %lld\n",na); for(int j=0;j<nf;j++)printf("%lld ",first[j]); printf("\n");
}
