// Scan sweep-start tapes for halts (README, "Frozen-part forms").  Each input line is a tape in block notation:
// block values k >= 0 (1^k 0), negative numbers -n for n background blocks 1110; the first block is the gadget.
// The machine (1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE) starts in F on the second cell, as at a sweep start.
// Output per line: "H steps pos" if it halts within LIMIT steps, else "N lo hi" (the head's range).
//   gcc -O2 -o frozen_scan frozen_scan.c
//   python3 -c "
//   for w1 in [1,5]:
//    for w2 in [1,5]:
//     for d1 in range(1,13):
//      for d2 in range(1,13):
//       for e in range(1,5):
//        for f in range(1,17): print(4,-d1,w1,-d2,w2,-e,2,-f,2,0,-12)" | ./frozen_scan 600000 | grep -c H    # 47
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,0},{1,-1},{0,0},{1,1},{1,0},{1,1}};
static const int Mv[6][2]={{1,1},{-1,0},{1,-1},{-1,-1},{1,-1},{1,1}};
static const int Nx[6][2]={{1,4},{2,-1},{0,3},{2,3},{5,0},{2,4}};
#define N (1<<16)
unsigned char t[N];
int main(int argc,char**argv){ long lim=atol(argv[1]); char line[4096];
 while(fgets(line,sizeof line,stdin)){ memset(t,0,N); int p=N/4, q=p; char*s=line; char*e;
  while(1){ long v=strtol(s,&e,10); if(e==s) break; s=e; if(v<0){ for(long j=0;j<-v;j++){t[q++]=1;t[q++]=1;t[q++]=1;t[q++]=0;} } else { for(long j=0;j<v;j++) t[q++]=1; t[q++]=0; } }
  int pos=p+1, st=5; long k; int halted=0; int lo=pos,hi=q;
  for(k=0;k<lim;k++){ int x=t[pos]; int nx=Nx[st][x]; if(nx<0){halted=1;break;} t[pos]=W[st][x]; pos+=Mv[st][x]; st=nx; if(pos<lo)lo=pos; if(pos>hi)hi=pos; if(pos<8||pos>N-8) break; }
  if(halted) printf("H %ld %d\n",k,pos-p); else printf("N %d %d\n",lo-p,hi-p); fflush(stdout);
 }}
