#include <stdio.h>
#include <stdlib.h>
#define N (1<<24)
static unsigned char tp[N];
int main(int argc,char**argv){
 const char*m="1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA";
 long long T=atof(argv[1]); int W[6][2],D[6][2],NS[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*c=m+s*7+r*3; if(c[0]=='-'){NS[s][r]=-1;continue;} W[s][r]=c[0]-'0';D[s][r]=c[1]=='R'?1:-1;NS[s][r]=c[2]-'A';}
 long p=N/2; int s=0; long long cnt[2]={0,0}; long long ctx[64]={0};
 // track D reading 1: neighbors
 int prev=-1;
 for(long long t=0;t<T;t++){int r=tp[p];
  if(s==3&&r==1){ cnt[tp[p+1]]++; int k=(tp[p-2]<<4)|(tp[p-1]<<3)|(tp[p+1]<<2)|(tp[p+2]<<1)|tp[p+3]; ctx[k*2+ (prev)]++; }
  int ns=NS[s][r]; if(ns<0){printf("HALT %lld\n",t);return 0;}
  prev = (s==0)?0:1; // came from A(1LD) or C(0RD)
  tp[p]=W[s][r];p+=D[s][r];s=ns;}
 printf("D1 right0=%lld right1=%lld\n",cnt[0],cnt[1]);
 for(int k=0;k<64;k++) if(ctx[k]) printf("from %s  %d%d[1]%d%d%d : %lld\n",(k&1)?"C":"A",(k>>5)&1,(k>>4)&1,(k>>3)&1,(k>>2)&1,(k>>1)&1,ctx[k]);
}
