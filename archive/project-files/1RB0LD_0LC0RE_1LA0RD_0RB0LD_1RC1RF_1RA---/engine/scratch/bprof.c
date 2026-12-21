// bprof.c SNAPFILE line STEPS LO HI: for each boundary x in [B+LO,B+HI] (B = head at snapshot), the (entry,exit) pairs of
// excursions beyond x (right of x if x>B, left of x if x<B). Excursion beyond x>B: head moves from x to x+1 ... back to x.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 200000
#define OFF 80000
unsigned char tp[SZ];
static char s[100000], tstr[5000];
long long cnt[2000][6][6]; int ent[SZ]; 
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int idx=atoi(argv[2]); long long STEPS=atoll(argv[3]); int LO=atoi(argv[4]),HI=atoi(argv[5]);
  char T[4],st[4]; int lo,pos; long long e1;
  for(int li=0; fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)==7; li++){
    if(li<idx)continue;
    int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
    int q=st[0]-'A'; int p=OFF+pos; int B=p;
    for(int k=0;k<SZ;k++)ent[k]=-1;
    // right side: when head moves x->x+1 (x>=B), record entry state at boundary x: ent[x]=nq; when moves x+1->x, record pair.
    for(long long t=0;t<STEPS;t++){
      int c=tp[p]; if(q==5&&c){printf("HALT\n");return 0;}
      tp[p]=W[q][c]; int np=p+M[q][c]; int nq=N[q][c];
      int x;
      if(np>p){ x=p; if(x>=B+LO && x<=B+HI && x>=B) ent[x]=nq;  // entering right of x
                 x=p; if(x<B && x+1<=B+HI && x+1>=B+LO){ int y=x+1; if(ent[y]>=0){cnt[y-B-LO][ent[y]][nq]++; ent[y]=-1;} } }
      else { x=np; if(x>=B && x>=B+LO && x<=B+HI && ent[x]>=0){ cnt[x-B-LO][ent[x]][nq]++; ent[x]=-1;}
             x=p; if(x<=B && x>=B+LO && x<=B+HI) ent[x]=nq; }
      p=np;q=nq;
    }
    for(int k=0;k<=HI-LO;k++){ printf("%+4d %c:",k+LO,'0'+tp[B+k+LO]); for(int a=0;a<6;a++)for(int b=0;b<6;b++) if(cnt[k][a][b]) printf(" %c%c:%lld",'A'+a,'A'+b,cnt[k][a][b]); printf("\n"); }
    break;
  }
}
