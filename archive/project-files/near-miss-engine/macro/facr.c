#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<23)
static unsigned char t[N]; static unsigned char FL[1<<22],FR[1<<22];
int main(int argc,char**argv){
  const char*m="1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF"; int trials=atoi(argv[1]); long long T=atoll(argv[2]); long long every=atoll(argv[3]); int F=atoi(argv[4]); srand(atoi(argv[5])); long long dense=atoll(argv[6]);
  int W[6][2],Mv[6][2],Nx[6][2];
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=m+7*q+3*b; if(p[2]=='-'){Nx[q][b]=-1;continue;} W[q][b]=p[0]-'0';Mv[q][b]=p[1]=='R'?1:-1;Nx[q][b]=p[2]-'A';}
  unsigned mask=(1u<<F)-1;
  for(int tr=0;tr<=trials;tr++){
    memset(t,0,N); long long h=N/2; int q;
    if(tr==trials){ q=0; } else {
      int nl=rand()%40, nr=rand()%30; double pT=0.1,pE=0.1; int st=rand()%2;
      long p=h-1; for(int i=0;i<nl;i++){ if(rand()&1) t[p--]=1; else {t[p--]=1; t[p--]=0;} }
      p=h; if(st==1){t[p++]=1;} else {t[p++]=0;t[p++]=1;t[p++]=0;t[p++]=0;}
      for(int i=0;i<nr;i++){ double u=rand()/(double)RAND_MAX; int n=rand()%8; if(rand()%3==0) n=0;
        if(u<pT){t[p++]=1;t[p++]=0;} else if(u<pT+pE){ for(int j=0;j<2*n+2;j++) t[p++]=1; p+=2;} else { for(int j=0;j<2*n+1;j++) t[p++]=1; p+=2;} }
      q=st; if(st==0) {} }
    long long lo=h-100,hi=h+400;
    for(long long s=1;s<=T;s++){
      int b=t[h]; if(Nx[q][b]<0){fprintf(stderr,"HALT trial %d %lld\n",tr,s);break;}
      t[h]=W[q][b]; h+=Mv[q][b]; q=Nx[q][b]; if(h<lo)lo=h; if(h>hi)hi=h;
      if(h<2*F||h>N-2*F) break;
      if(s<dense || s%every==0){
        unsigned v=0; for(long long i=lo-F;i<h;i++){v=((v<<1)|t[i])&mask; if(i>=lo-1)FL[v]=1;}
        v=0; for(long long i=hi+F;i>h;i--){v=((v<<1)|t[i])&mask; if(i<=hi+1)FR[v]=1;}
      }
    }
  }
  int nl=0,nr=0; for(unsigned v=0;v<=mask;v++){nl+=FL[v];nr+=FR[v];}
  fprintf(stderr,"F=%d left %d right %d\n",F,nl,nr);
  for(unsigned v=0;v<=mask;v++) if(FL[v]) printf("L %u\n",v);
  for(unsigned v=0;v<=mask;v++) if(FR[v]) printf("R %u\n",v);
}
