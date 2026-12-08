// sig.c (README "The counting engine"): the call protocol at each boundary near the engine.  For each tape of
// `py/preov.py`: run PRE steps, take the busiest (cell, state C) of the next 500,000 steps as the engine B, then for
// MEAS steps record, for each boundary x in B-8..B+24, the (entry state, exit state) pairs of the excursions beyond x
// (left of x for x < B, right of x for x >= B).
// usage: gcc -O2 -o sig c/sig.c && ./sig preov.txt FIRST LAST PRE MEAS
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 200000
#define OFF 80000
#define LO (-8)
#define HI 24
unsigned char tp[SZ]; long long vis[SZ]; int ent[SZ];
static char s[100000], tstr[5000];
int q,p;
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int i0=atoi(argv[2]),i1=atoi(argv[3]); long long PRE=atoll(argv[4]),MEAS=atoll(argv[5]);
  char T[4],st[4]; int lo,pos; long long e1;
  for(int li=0; fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)==7; li++){
    if(li<i0)continue; if(li>=i1)break;
    memset(tp,0,sizeof tp); memset(vis,0,sizeof vis);
    int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
    q=st[0]-'A'; p=OFF+pos; int halted=0;
    for(long long t=0;t<PRE+500000;t++){ int c=tp[p]; if(q==5&&c){halted=1;break;} if(t>=PRE&&q==2)vis[p]++; tp[p]=W[q][c]; p+=M[q][c]; q=N[q][c]; }
    if(halted){printf("%d HALT\n",li);continue;}
    int B=0; for(int k=0;k<SZ;k++) if(vis[k]>vis[B])B=k;
    unsigned int set[HI-LO+1]; memset(set,0,sizeof set);
    for(int k=0;k<SZ;k++)ent[k]=-1;
    for(long long t=0;t<MEAS;t++){
      int c=tp[p]; if(q==5&&c){halted=1;break;}
      tp[p]=W[q][c]; int np=p+M[q][c]; int nq=N[q][c];
      if(np>p){ if(p>=B && p-B<=HI) ent[p]=nq;                          // entering right of boundary x=p
                if(p<B && np-B>=LO+1 && ent[np]>=0 && np<=B){ set[np-1-B-LO] |= 1u<<(ent[np]*6+nq); ent[np]=-1; } }  // returning from left of x=np-1... 
      else { if(np>=B && np-B<=HI && ent[np]>=0){ set[np-B-LO] |= 1u<<(ent[np]*6+nq); ent[np]=-1; }
             if(p<=B && p-1-B>=LO) ent[p]=nq; }  // left excursion from boundary cell p: into cells < p
      p=np;q=nq;
    }
    printf("%d e%d B=%d |",li,(int)strlen(tstr)-1,B-OFF);
    for(int k=LO;k<=HI;k++){ printf(" %d:",k); for(int a=0;a<6;a++)for(int b=0;b<6;b++) if((a*6+b)<32 && (set[k-LO]>>(a*6+b)&1)) printf("%c%c",'A'+a,'A'+b); }
    printf("\n");
  }
}
