// start_halts.c: which transfer starts of 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE--- halt, when the tape below
// the left block's top gap is an arbitrary bit string?
//
// The tape, left to right, is  0^inf 1 00110 01 | L | (01)^c 0 (01)^n0 | movers rest | 00110 (01)^f  with the head at
// the right end in state E: the real left end (the bottom mover with a one-pair gap), every bit string L of n cells,
// then a transfer start (gap c in 0..3, run n0 in 2..4 on Q, fuel f in 0..4, right block rest: none, [1], [2], or gaps 3 and 1).
// Each of the 240 starts per L is run for at most MAXS steps; the ones that halt are printed.
//
// usage: gcc -O2 -o start_halts start_halts.c && ./start_halts N MAXS      (n = 12, 20000 steps: about a minute)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,0},{1,1},{1,0},{1,0},{1,0},{0,-1}}, R[6][2]={{1,0},{0,1},{0,0},{1,1},{0,1},{1,0}}, S[6][2]={{1,2},{0,5},{3,4},{4,0},{2,3},{4,-1}};
#define N 4000
static unsigned char tp[N];
int main(int argc,char**argv){
  int n=atoi(argv[1]); long maxs=atol(argv[2]);
  int restsets[4][3]={{0,0,0},{1,0,0},{2,0,0},{3,1,0}}; int restlen[4]={0,1,1,2};
  long total=0,halts=0;
  for(unsigned L=0;L<(1u<<n);L++) for(int c=0;c<4;c++) for(int n0=2;n0<5;n0++) for(int f=0;f<5;f++) for(int ri=0;ri<4;ri++){
    memset(tp,0,N); int p=N/2;
    // left to right: 1 00110 01 then L bits (bit n-1 first = deepest), then (01)^c, 0, (01)^n0, movers rest reversed..., fuel mover
    const char*base="10011001"; for(const char*b=base;*b;b++) tp[p++]=*b-'0';
    for(int i=n-1;i>=0;i--) tp[p++]=(L>>i)&1;
    for(int i=0;i<c;i++){tp[p++]=0;tp[p++]=1;}
    tp[p++]=0; for(int i=0;i<n0;i++){tp[p++]=0;tp[p++]=1;}
    for(int k=restlen[ri]-1;k>=0;k--){ const char*m="00110"; for(const char*b=m;*b;b++) tp[p++]=*b-'0'; for(int i=0;i<restsets[ri][k];i++){tp[p++]=0;tp[p++]=1;} }
    { const char*m="00110"; for(const char*b=m;*b;b++) tp[p++]=*b-'0'; for(int i=0;i<f;i++){tp[p++]=0;tp[p++]=1;} }
    int st=4; long s; int halted=0;
    for(s=0;s<maxs;s++){ if(p<2||p>N-2) break; int x=tp[p]; int ns=S[st][x]; if(ns<0){halted=1;break;} tp[p]=W[st][x]; p+=R[st][x]?1:-1; st=ns; }
    total++;
    if(halted){ halts++; for(int i=n-1;i>=0;i--) putchar('0'+((L>>i)&1)); printf(" c=%d n0=%d f=%d rest=%d steps=%ld\n",c,n0,f,ri,s); }
  }
  fprintf(stderr,"total %ld halts %ld\n",total,halts); return 0; }
