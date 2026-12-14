// Run 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE from given tapes, state C at the head (README "Planted scars").
// usage: gcc -O2 -o tmfrom c/tmfrom.c && ./tmfrom STEPLIMIT < tapes.txt    (lines: id head-index 0/1-string)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE ; start state C at head
int W[6][2]={{1,0},{1,1},{1,1},{1,-1},{0,1},{1,0}};
int Mv[6][2]={{1,-1},{1,1},{1,1},{-1,0},{1,-1},{1,-1}};
int Nx[6][2]={{1,0},{2,0},{3,4},{2,-1},{1,5},{0,4}};
int main(int argc,char**argv){
  char buf[1<<20]; long long lim=atoll(argv[1]); long id,h;
  while(scanf("%ld %ld %s",&id,&h,buf)==3){
    long N=1<<22, off=N/2; unsigned char*t=calloc(N,1); long n=strlen(buf);
    for(long i=0;i<n;i++) t[off+i]=buf[i]-'0';
    long p=off+h; int s=2; long long k=0;
    while(k<lim){ int r=t[p]; int ns=Nx[s][r]; if(ns<0){break;} t[p]=W[s][r]; p+=Mv[s][r]; s=ns; k++; if(p<1||p>=N-1){printf("edge\n");break;} }
    printf("%ld: %s after %lld steps\n",id,k<lim?"HALT":"no halt",k);
    free(t);
  }
}
