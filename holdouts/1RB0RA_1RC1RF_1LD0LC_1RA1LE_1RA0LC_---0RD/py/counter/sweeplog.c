// sweeplog.c: direct run from blank tape. One line per sweep (each time the head, in state D, first reaches a new
// cell on the right): step, tape left of the head (runs of 10 or more copies of a 4-cell word are written [word^copies.rest]),
// deepest block of the frozen block at which the head turned back left during the sweep (-1: none), number of such turns.
// Build: gcc -O3 -o sweeplog sweeplog.c ; run: ./sweeplog 100000000000 > sweeps.txt
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<25)
static unsigned char t[N];
int main(int c,char**v){
  const char*tm="1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD";
  long long max=atoll(v[1]);
  int w[6][2],d[6][2],n[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=tm+s*7+b*3; if(p[0]=='-'){n[s][b]=-1;continue;} w[s][b]=p[0]-'0';d[s][b]=p[1]=='R'?1:-1;n[s][b]=p[2]-'A';}
  int pos=N/2,lo=pos,hi=pos,st=0,ld=1; int fa=-1,fb=-1; int minturn=1<<30; int maxturn=-1; long long nturn=0;
  for(long long i=0;i<max;i++){
    int b=t[pos]; if(n[st][b]<0){printf("HALT %lld\n",i);return 0;}
    int dd=d[st][b];
    if(dd!=ld){ if(dd<0 && fa>=0 && pos>fa+8 && pos<=fb){ if(pos>maxturn)maxturn=pos; if(pos<minturn)minturn=pos; nturn++; } ld=dd; }
    t[pos]=w[st][b]; st=n[st][b]; pos+=dd;
    if(pos<lo)lo=pos;
    if(pos>hi){hi=pos;
      if(st==3){
      if(fa<0 && i>1000000){ int p=lo; while(p<hi){int q=p; while(q+4<hi&&t[q]==t[q+4])q++; if(q+4-p>=400){fa=p;fb=q+4;break;} p=q+1;} fprintf(stderr,"fa=%d fb=%d len=%d\n",fa-N/2,fb-N/2,fb-fa); }
      printf("%lld ",i+1);
      int p=lo;
      while(p<hi){
        int q=p; while(q+4<hi && t[q]==t[q+4]) q++;
        int len=q+4-p;
        if(len>=40){ printf("[%d%d%d%d^%d.%d]",t[p],t[p+1],t[p+2],t[p+3],len/4,len%4); p+=len; }
        else {putchar('0'+t[p]);p++;}
      }
      printf(" %d %lld\n", maxturn<0?-1:(maxturn-fa)/4, nturn); maxturn=-1; minturn=1<<30; nturn=0;}
    }
  }
  return 0;
}
