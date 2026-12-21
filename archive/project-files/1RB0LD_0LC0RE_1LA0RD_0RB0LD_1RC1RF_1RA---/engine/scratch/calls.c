// calls.c SNAPFILE line STEPS B: log excursions across boundary cell B (left: cells < B ; right: cells > B), sequence compressed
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
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int idx=atoi(argv[2]); long long STEPS=atoll(argv[3]); int db=atoi(argv[4]); int maxp=argc>5?atoi(argv[5]):300;
  char T[4],st[4]; int lo,pos; long long e1;
  for(int li=0; fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)==7; li++){
    if(li<idx)continue;
    int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
    int q=st[0]-'A'; int p=OFF+pos; int B=p+db;
    int side=0, ent=0, ext=0; long long tin=0; int printed=0;
    for(long long t=0;t<STEPS;t++){
      int c=tp[p]; if(q==5&&c){printf("HALT\n");return 0;}
      tp[p]=W[q][c]; int np=p+M[q][c]; int nq=N[q][c];
      if(side==0){ if(np<B){side=-1;ent=nq;tin=t;ext=np;} else if(np>B){side=1;ent=nq;tin=t;ext=np;} }
      else { if(side<0&&np<ext)ext=np; if(side>0&&np>ext)ext=np;
        if(np==B){ if(printed<maxp){printf("%lld:%c%c%c%d ",t,side<0?'L':'R','A'+ent,'A'+nq,abs(ext-B)); printed++;} side=0; } }
      p=np;q=nq;
    }
    printf("\n"); break;
  }
}
