// ev.c FILE idx PRE CNT K: after PRE steps (+1e6 for stats), find busiest (cell,state); print tape window at next K events
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 200000
#define OFF 80000
unsigned char tp[SZ]; long long vis[SZ][6];
static char s[100000], tstr[5000];
int q,p;
void step(){int c=tp[p]; tp[p]=W[q][c]; p+=M[q][c]; q=N[q][c];}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int idx=atoi(argv[2]); long long PRE=atoll(argv[3]); int K=atoi(argv[4]); int WL=argc>5?atoi(argv[5]):40, WR=argc>6?atoi(argv[6]):40;
  char T[4],st[4]; int lo,pos; long long e1;
  for(int li=0; fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)==7; li++){
    if(li<idx)continue;
    int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
    q=st[0]-'A'; p=OFF+pos;
    for(long long t=0;t<PRE;t++){ if(q==5&&tp[p]){printf("HALT\n");return 0;} step(); }
    for(long long t=0;t<1000000;t++){ vis[p][q]++; step(); }
    int bc=0,bs=0; for(int k=0;k<SZ;k++)for(int z=0;z<6;z++)if(vis[k][z]>vis[bc][bs]){bc=k;bs=z;}
    printf("t=%.6s..e%d busiest cell %d state %c visits %lld\n",tstr,(int)strlen(tstr)-1,bc-OFF,'A'+bs,vis[bc][bs]);
    int last=0; long long t=0;
    for(int e=0;e<K;){ step(); t++; if(p==bc&&q==bs){ printf("%8lld ",t-last); last=t;
        for(int k=bc-WL;k<bc;k++)putchar('0'+tp[k]); printf(" %c> ",'A'+q); for(int k=bc;k<bc+WR;k++)putchar('0'+tp[k]); printf("\n"); e++; } }
    break;
  }
}
