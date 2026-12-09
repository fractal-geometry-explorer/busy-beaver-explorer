// Longest common prefix of the streams s_a and s_b (a < b <= K), first 4000 symbols. gcc -O2 -o lcp prefix_lcp.c && ./lcp 120
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static inline int step(unsigned char*s,int c){
  if(!*s){ if(c==2){*s=1;return 0;} if(c==1)return 2; return -1; }
  else { if(c==2){*s=0;return 2;} return c==0?1:0; } }
#define PL 4000
int main(int argc,char**argv){
  int K=atoi(argv[1]); size_t cap=(size_t)3e9;
  unsigned char*u=malloc(cap),*v=malloc(cap); size_t n=1; u[0]=2;
  static unsigned char pre[300][PL];
  for(int k=0;k<=K;k++){
    for(int i=0;i<PL;i++) pre[k][i]=u[i%n];
    size_t nf=0; for(size_t i=0;i<n;i++) nf+=(u[i]==2);
    int reps=(nf&1)?2:1; size_t o=0; unsigned char s=0;
    for(int r=0;r<reps;r++) for(size_t i=0;i<n;i++){int x=step(&s,u[i]); if(x>=0) v[o++]=x;}
    unsigned char*t=u;u=v;v=t;n=o;
  }
  int best=0;
  for(int a=0;a<=K;a++) for(int b=a+1;b<=K;b++){ int l=0; while(l<PL&&pre[a][l]==pre[b][l]) l++; if(l>12) printf("%d %d lcp %d\n",a,b,l); if(l>best)best=l;}
  printf("best %d\n",best);
}
