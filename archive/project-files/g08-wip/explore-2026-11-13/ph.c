// phase starts of 1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD: print RLE tape when head at left end in F and tape starts 000000 (1000)^3 10111
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<26)
static unsigned char *t;
static const char *M="1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD";
int W[6][2],D[6][2],S[6][2];
static void rle(long lo,long hi){ // print words of 4 cells run-length coded from lo
  long i=lo; 
  while(i<=hi){
    if(i+4<=hi+1){ long j=i; int k=0; while(j+4<=hi+1 && !memcmp(t+j,t+i,4)) {j+=4;k++;}
      if(k>=3){ printf(" (%d%d%d%d)^%d ",t[i],t[i+1],t[i+2],t[i+3],k); i=j; continue; } }
    printf("%d",t[i]); i++;
  }
  printf("\n");
}
int main(int c,char**v){ double mx=atof(v[1]); int all=c>2; t=calloc(N,1);
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*x=M+7*q+3*b; if(x[2]=='-'){S[q][b]=-1;continue;} W[q][b]=x[0]-'0';D[q][b]=x[1]=='R'?1:-1;S[q][b]=x[2]-'A';}
  long h=N/2,lo=h,hi=h; int s=0; long long k=0; const unsigned char pre[]={0,0,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,1,1,1};
  while(k<mx){ int b=t[h]; int ns=S[s][b]; if(ns<0){printf("HALT %lld\n",k);return 0;} t[h]=W[s][b]; h+=D[s][b]; s=ns; k++;
    if(h<lo){lo=h; if(s==5 && (all || !memcmp(t+lo,pre,sizeof pre))){ long e=hi; while(e>lo&&!t[e])e--; printf("%lld F> ",k); rle(lo,e); fflush(stdout);} }
    else if(h>hi)hi=h;
    if(h<8||h>N-8){printf("tape\n");return 1;}
  } return 0; }
