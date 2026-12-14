// flip_halt MACHINE S0 S1 K SEED REG: K copies of the tape at S0 steps with one cell flipped, S1 steps each, halts counted.
// REG=0 anywhere in the visited span, REG>0 within REG cells of the right end. PAR=0/1: only cells before a 1 at that parity
// from the head (keeps the pair alphabet of 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC). V=1 prints each run.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
// hz MACHINE S0 S1 K seed REG : REG=0 flip anywhere in span; REG>0 flip within REG cells of right end; REG<0 within -REG of left end
static int W[6][2],D[6][2],N[6][2];
#define TS (1<<26)
static uint8_t base[TS],t[TS];
static int run(uint8_t*tp,long*pp,int*sp,long n,long*lo,long*hi,long*when){ long p=*pp;int s=*sp;
  for(long i=0;i<n;i++){int c=tp[p]; if(W[s][c]<0){*when=i;*pp=p;*sp=s;return 1;} tp[p]=W[s][c];p+=D[s][c];s=N[s][c]; if(p<*lo)*lo=p; if(p>*hi)*hi=p; if(p<8||p>TS-8){*when=i;return 3;}}
  *pp=p;*sp=s;return 0;}
int main(int argc,char**argv){const char*m=argv[1];long S0=atol(argv[2]),S1=atol(argv[3]);int K=atoi(argv[4]);srand(atoi(argv[5]));long REG=atol(argv[6]);
  for(int q=0;q<6;q++)for(int c=0;c<2;c++){const char*x=m+q*7+c*3; if(x[0]=='-')W[q][c]=-1; else {W[q][c]=x[0]-'0';D[q][c]=x[1]=='R'?1:-1;N[q][c]=x[2]-'A';}}
  long p=TS/2,lo=p,hi=p,when;int s=0; int r=run(base,&p,&s,S0,&lo,&hi,&when); printf("base r=%d span %ld head at %ld\n",r,hi-lo,p-lo); if(r)return 0;
  long res[4]={0}; long hs[10]={0};
  for(int k=0;k<K;k++){ memcpy(t,base,TS); long q=p;int st=s;long l2=lo,h2=hi;
    long a=lo,b=hi; if(REG>0)a=hi-REG; if(REG<0)b=lo-REG; long f; int PAR=getenv("PAR")?atoi(getenv("PAR")):-1; for(;;){ f=a+rand()%(b-a+1); if(PAR<0) break; if(((f-p)&1)==PAR && base[f+1]==1) break; } t[f]^=1; if(getenv("CTRL")) t[f]^=1;
    int rr=run(t,&q,&st,S1,&l2,&h2,&when); if(getenv("V")) printf("flip %ld rel head %ld -> r=%d when=%ld haltpos rel head %ld\n",f-lo,f-p,rr,when,q-p); res[rr]++; if(rr==1){int d=0; long w=when; while(w>=10&&d<9){w/=10;d++;} hs[d]++;}
    memcpy(base+0,base+0,0); for(long i=l2-2;i<=h2+2;i++) if(i<lo-4||i>hi+4) t[i]=0; }
  printf("summary ok=%ld halt=%ld edge=%ld ; halts by log10(step after flip):",res[0],res[1],res[3]); for(int d=0;d<10;d++)printf(" %ld",hs[d]); printf("\n");}
