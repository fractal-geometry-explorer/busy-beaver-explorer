// lockstep defect finder: H_src (src_tm from C) and O_src (flip O from A), src orientation.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<22)
typedef struct {int w,d,q;} Tr;
Tr TH[6][2],TO[6][2];
void parse(const char*s,Tr T[6][2],int fl){for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){T[i][b].q=-1;continue;} T[i][b].w=t[0]-'0';int d=t[1]=='R'?1:-1; T[i][b].d=fl?-d:d; T[i][b].q=t[2]-'A';}}
unsigned char *th,*to; long hh,ho; int qh,qo;
long ndiff=0; // count of differing cells
long lo_d,hi_d;
int stepT(Tr T[6][2],unsigned char*tp,unsigned char*other,long*h,int*q){Tr a=T[*q][tp[*h]]; if(a.q<0)return 0; int old=tp[*h]; if(old!=a.w){ if(old==other[*h]) ndiff++; else ndiff--; } tp[*h]=a.w; *h+=a.d; *q=a.q; return 1;}
int main(int argc,char**argv){
  long maxH=atol(argv[1]); int W=atoi(argv[2]);
  parse("1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LB---",TH,0);
  parse("1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE",TO,1);
  th=calloc(N,1);to=calloc(N,1); hh=ho=N/2; qh=2; qo=0;
  // diff positions: brute check window when needed
  long tH=0,tO=0; long matched=0,events=0; long lastO=0;
  for(;tH<maxH;tH++){
    if(!stepT(TH,th,to,&hh,&qh)){printf("H halted\n");break;}
    // event: CfgR: state A (0) and 0100 at hh
    if(qh==0 && th[hh]==0&&th[hh+1]==1&&th[hh+2]==0&&th[hh+3]==0){
      events++;
      // advance O until diffs all within [hh-W,hh+W] and |ho-hh|<=W ; budget
      long budget=tO+ 200000; int ok=0;
      while(tO<budget){
        if(ndiff<=2*W && ho>=hh-W && ho<=hh+W){
          // verify all diffs within window by scanning a band: approximate check using ndiff and window count
          long c=0; for(long i=hh-W;i<=hh+W;i++) c+= th[i]!=to[i];
          if(c==ndiff){ok=1;break;}
        }
        if(!stepT(TO,to,th,&ho,&qo)){printf("O halted at %ld\n",tO);return 0;}
        tO++;
      }
      if(!ok){printf("lost sync at H event %ld tH=%ld tO=%ld ndiff=%ld\n",events,tH,tO,ndiff);return 0;}
      matched++;
      if(events<=40 || events%100000==0){
        printf("ev %ld tH %ld tO %ld qO %c off %ld | ",events,tH,tO,'A'+qo,ho-hh);
        for(long i=hh-W;i<=hh+W;i++) putchar(th[i]!=to[i]? (to[i]?'1':'0') : '.');
        printf("\n");
      }
    }
  }
  printf("events %ld matched %ld tH %ld tO %ld\n",events,matched,tH,tO);
}
