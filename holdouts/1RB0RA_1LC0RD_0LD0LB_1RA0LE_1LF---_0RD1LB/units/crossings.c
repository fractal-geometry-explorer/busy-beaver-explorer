// Real run: how often the head crosses one place during one visit (from one new cell on the left to the next), the most in each visit.
// usage: crossings STEPS     build: gcc -O3 -o crossings crossings.c      (visits from step 10^6 on)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 4000000
static unsigned char t[N]; static int seen[N]; static unsigned short cnt[N]; static long hist[65536];
static const char *M="1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB";
int main(int c,char**v){ if(c<2) return 1; long n=(long)atof(v[1]),k,visits=0; int p=N/2,left=p,s=0,vis=1,best=0,W[12],D[12],S[12];
  for(int i=0;i<12;i++){ const char*x=M+(i/2)*7+(i%2)*3; W[i]=x[0]=='1'; D[i]=x[1]=='R'?1:-1; S[i]=x[2]=='-'?-1:x[2]-'A'; }
  for(k=0;k<n;k++){ int i=2*s+t[p]; if(S[i]<0){ printf("halt at %ld\n",k); return 0; }
    t[p]=W[i]; int e=D[i]>0?p+1:p; p+=D[i]; s=S[i]; if(p<1||p>N-2) return 1;
    if(seen[e]!=vis){ seen[e]=vis; cnt[e]=0; } if(++cnt[e]>best) best=cnt[e];
    if(p<left){ left=p; if(k>1000000){ hist[best]++; visits++; } vis++; best=0; } }
  printf("steps %ld, visits %ld; most crossings of one place in a visit: visits\n",n,visits);
  for(int i=0;i<65536;i++) if(hist[i]) printf("  %d: %ld\n",i,hist[i]); }
