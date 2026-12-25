/* Do crowded walls halt?  Runs the table of 1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD from records of the wall model
   (py/model.py) whose K walls stand close together: Lam w^A W w^g W ... w^g W w^Z 010111 B>, every gap g <= G.
   usage: crowds LAM K G T RUNS A Z [SEED]
     LAM 0, 1, 2 = left end 1101, 111111 (a birth starts), 111101111;  LAM -1 = no left end: a run stops when the
     head gets left of w^A, so it says something about the crowd alone
     T steps per run; RUNS = 0 tries every choice of digits and gaps, otherwise that many random ones
   Prints up to four halting records and, over all that halt, the largest sum of the gaps. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<16)
static unsigned char tp[N];
static const int W[6][2]={{1,0},{0,0},{1,1},{1,1},{0,1},{0,0}},D[6][2]={{1,-1},{1,-1},{-1,-1},{1,-1},{0,1},{-1,1}},
 NX[6][2]={{1,5},{2,2},{0,3},{4,2},{-1,0},{2,3}};
static const char*WL[10]={"01011","01111","0101101","11","01","1111","0101","011111","1","011"};
static const char*LM[3]={"1101","111111","111101111"};
static int p;
static void put(const char*s,int n){while(n--)for(const char*q=s;*q;q++)tp[p++]=*q-'0';}
int main(int c,char**v){
  if(c<8){fprintf(stderr,"usage: crowds LAM K G T RUNS A Z [SEED]\n");return 1;}
  int lam=atoi(v[1]),K=atoi(v[2]),G=atoi(v[3]),A=atoi(v[6]),Z=atoi(v[7]);
  long T=atol(v[4]),R=atol(v[5]),halts=0,edge=0,room=0,far=-1;
  if(K<1||K>64){fprintf(stderr,"K must be 1..64\n");return 1;}
  srand(c>8?atoi(v[8]):1);
  int every=R==0;
  if(every){R=10;for(int k=1;k<K;k++)R*=10*(G+1);}
  for(long r=0;r<R;r++){
    int s[64],g[64];long x=r,sum=0;
    s[0]=every?x%10:rand()%10;g[0]=A;x/=10;
    for(int k=1;k<K;k++){int y=every?x%(10*(G+1)):rand()%(10*(G+1));x/=10*(G+1);s[k]=y%10;g[k]=y/10;sum+=g[k];}
    memset(tp,0,N);p=N/4;int edge0=p;
    if(lam>=0)put(LM[lam],1);
    for(int k=0;k<K;k++){put("0101111",g[k]);put(WL[s[k]],1);}
    put("0101111",Z);put("010111",1);
    int q=1;
    for(long t=0;t<T;t++){
      int b=tp[p];
      if(NX[q][b]<0){
        if(halts++<4){printf("  halts after %ld steps: LAM %d ",t,lam);for(int k=0;k<K;k++)printf("%d:s%d ",g[k],s[k]);printf("%d\n",Z);}
        if(sum>far)far=sum;
        break;
      }
      tp[p]=W[q][b];p+=D[q][b];q=NX[q][b];
      if(lam<0&&p<=edge0){edge++;break;}
      if(p<2||p>N-3){room++;break;}
    }
  }
  printf("LAM %d, %d walls, gaps <= %d, A %d, Z %d: %ld of %ld halt within %ld steps",lam,K,G,A,Z,halts,R,T);
  if(halts)printf(" (largest sum of gaps %ld)",far);
  if(lam<0)printf("; %ld left the crowd",edge);
  if(room)printf("; %ld out of room",room);
  puts("");
}
