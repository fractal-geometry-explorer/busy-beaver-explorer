// lp2.c FILE i0 i1 STEPS: for each preov tape, run STEPS; engine B = busiest C cell over last 1e6 steps of a pre-run? Simpler: B=cell of the
// first 'E at boundary' after LEFTEND... we use: B = position of head when it returns right past its start after overflow (first time head>=start+6 after LEFTEND)
// Here: record each long P2: dt after overflow return, a - B0 where B0 = start pos + 6 (empirically the engine), left 30 cells, right 30 cells
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 200000
#define OFF 80000
unsigned char tp[SZ]; long long vis[SZ];
static char s[100000], tstr[5000];
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int i0=atoi(argv[2]),i1=atoi(argv[3]); long long STEPS=atoll(argv[4]);
  char T[4],st[4]; int lo,pos; long long e1;
  for(int li=0; fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)==7; li++){
    if(li<i0)continue; if(li>=i1)break;
    memset(tp,0,sizeof tp); memset(vis,0,sizeof vis);
    int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
    int q=st[0]-'A'; int p=OFF+pos; int minp=OFF+lo; long long tov=-1, tret=-1; int nl=0;
    // first pass: find engine as busiest C cell in steps [STEPS-1e6, STEPS)
    unsigned char *save=malloc(SZ); memcpy(save,tp,SZ); int q0=q,p0=p;
    for(long long t=0;t<STEPS;t++){ if(t>=STEPS-1000000 && q==2) vis[p]++; int c=tp[p]; if(q==5&&c)break; tp[p]=W[q][c]; p+=M[q][c]; q=N[q][c]; }
    int B=0; for(int k=0;k<SZ;k++) if(vis[k]>vis[B])B=k;
    memcpy(tp,save,SZ); q=q0;p=p0; free(save);
    for(long long t=0;t<STEPS;t++){
      int c=tp[p];
      if(q==5&&c){printf("HALT li=%d t=%lld\n",li,t);break;}
      if(q==2&&c==0&&tp[p+1]&&tp[p+2]&&tp[p-1]&&!tp[p-2]&&tp[p-3]){
        printf("P2 t=%s a=%d lo=%d li=%d dt=%lld rel=%+d ctx=",tstr,p-minp,minp-OFF,li,t-tov,p-B);
        for(int k=minp;k<p;k++)putchar('0'+tp[k]); printf("|"); for(int k=p;k<p+8;k++)putchar('0'+tp[k]); printf("\n");
      }
      tp[p]=W[q][c]; p+=M[q][c]; q=N[q][c];
      if(p<minp){minp=p; tov=t;}
    }
  }
}
