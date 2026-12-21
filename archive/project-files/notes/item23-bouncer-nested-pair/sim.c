#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// machine 1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF
int W[6][2]={{1,-1},{1,0},{1,1},{1,1},{0,1},{1,0}};
int Mv[6][2]={{1,0},{-1,-1},{1,-1},{-1,1},{-1,-1},{-1,1}};
int Nx[6][2]={{1,-1},{2,2},{3,1},{4,3},{0,5},{3,5}};
#define N 4000000
unsigned char t[N];
int main(int argc,char**argv){
  long long steps=atoll(argv[1]); long long every=atoll(argv[2]);
  int p=N/2,q=0; int lo=p,hi=p;
  // histogram: internal zero-run lengths (capped 64) over snapshots, and run adjacent left of head per state
  static long long hist[65], adjL[6][2][65];
  for(long long s=0;s<steps;s++){
    int c=t[p];
    if(q==0&&c==1){printf("HALT %lld\n",s);return 0;}
    if(s>=1000000 ){ // record adjacency every step
      int k=0; while(k<64 && t[p-1-k]==0 && p-1-k>=lo) k++;
      adjL[q][c][k]++;
    }
    if(s%every==0 && s>1000000){
      int i=lo; while(i<=hi&&t[i]==0)i++;
      int j=hi; while(j>=lo&&t[j]==0)j--;
      int run=0; for(int x=i;x<=j;x++){ if(t[x]==0)run++; else { if(run){hist[run>64?64:run]++;} run=0;} }
    }
    t[p]=W[q][c]; int nq=Nx[q][c]; p+=Mv[q][c]; q=nq; if(p<lo)lo=p; if(p>hi)hi=p;
  }
  printf("internal zero runs:\n"); for(int i=1;i<=64;i++) if(hist[i]) printf(" %d:%lld",i,hist[i]); printf("\n");
  for(int a=0;a<6;a++)for(int b=0;b<2;b++){printf("%c%d:", 'A'+a,b); for(int i=0;i<=64;i++) if(adjL[a][b][i]) printf(" %d:%lld",i,adjL[a][b][i]); printf("\n");}
}
