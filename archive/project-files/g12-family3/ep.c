// ep: run T from "F at cell 0 reading tape" until F is again at the left end of the visited tape (head<=lo), output steps and tape
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,1},{1,1},{1,0},{0,0},{-1,1},{0,1}};
static const int Dm[6][2]={{1,-1},{1,-1},{1,-1},{-1,1},{0,-1},{-1,-1}};
static const int Q[6][2]={{1,4},{2,3},{3,5},{0,3},{-1,1},{3,5}};
#define N (1<<22)
static unsigned char t[N];
int main(int argc,char**argv){
  // argv[1]: tape string, head at first char, state F; argv[2] max steps
  char*s=argv[1]; long long mx=atoll(argv[2]); int start=argc>3?atoi(argv[3]):5;
  int off=N/2; int L=strlen(s); for(int i=0;i<L;i++) t[off+i]=s[i]-'0';
  long h=off, lo=off, hi=off+L-1; int q=start; long long k=0;
  while(k<mx){
    int r=t[h]; if(q==4&&r==0){printf("HALT %lld\n",k+1);return 0;}
    t[h]=W[q][r]; int nq=Q[q][r]; h+=Dm[q][r]; q=nq; k++;
    if(h<lo){lo=h; if(q==5) break;}
    if(h>hi) hi=h;
    if(h<=1||h>=N-2){printf("OVF\n");return 1;}
  }
  if(k>=mx){printf("MAX %lld\n",k);return 0;}
  printf("EP %lld ",k); // print tape from lo to last 1
  long e=hi; while(e>lo&&!t[e]) e--;
  for(long i=lo;i<=e;i++) putchar('0'+t[i]); putchar('\n'); return 0;
}
