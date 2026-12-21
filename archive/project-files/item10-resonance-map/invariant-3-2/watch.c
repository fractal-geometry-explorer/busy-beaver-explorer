// print compressed block notation at each sweep start with cycle in [C1,C2]: ./watch START C1 C2 MAXCELLS
#include <stdio.h>
#include <stdlib.h>
static const int W[6][2]={{1,0},{1,-1},{0,0},{1,1},{1,0},{1,1}};
static const int Mv[6][2]={{1,1},{-1,0},{1,-1},{-1,-1},{1,-1},{1,1}};
static const int Nx[6][2]={{1,4},{2,-1},{0,3},{2,3},{5,0},{2,4}};
#define N (1L<<26)
static unsigned char t[N];
int main(int argc,char**argv){ int s=atoi(argv[1]); long C1=atol(argv[2]),C2=atol(argv[3]),MC=atol(argv[4]); long p=N/2,lo=p,hi=p,cyc=0;
  for(long k=0;;k++){ int x=t[p]; int nx=Nx[s][x]; if(nx<0){printf("HALT %ld\n",k);return 0;} t[p]=W[s][x]; p+=Mv[s][x]; s=nx; if(p<lo)lo=p; if(p>hi)hi=p;
    if(s==5&&t[p-1]==1&&!t[p-2]&&!t[p-3]){ int ok=1; for(long i=lo-1;i<p-1;i++) if(t[i]){ok=0;break;} if(!ok) continue; cyc++;
      if(cyc<C1) continue; if(cyc>C2) return 0;
      printf("%ld ",cyc); long q=p-1; int run=0;
      while(q<p-1+MC && q<hi+2){ int b=0; while(t[q]){b++;q++;} q++; if(b==3){run++;continue;} if(run){ if(run==1)printf("."); else printf("(%d)",run); run=0;} printf("%d",b); }
      if(run){ if(run==1)printf("."); else printf("(%d)",run);} printf("\n"); } }
}
