// Plain simulation: left edge, K colliding groups of MA units (gaps GMIN..GMAX inside, 300 to 500 between groups), then a
// group of MB units, then the head sent back from the right again and again.  Counts halts.
// usage: pairrows units.txt K MA MB GMIN GMAX RETURNS TAPES SEED      build: gcc -O3 -march=native -o pairrows pairrows.c
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,0},{1,0},{0,0},{1,0},{1,0},{0,1}},M[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{-1,0},{1,-1}},N[6][2]={{1,0},{2,3},{3,1},{0,4},{5,-1},{3,1}};
static unsigned long long x=88172645463325252ULL; static unsigned rnd(void){ x^=x<<13; x^=x>>7; x^=x<<17; return x>>33; }
int main(int c,char**v){ if(c<10) return 1; char u[64][64],b[64]; int n=0,sd; FILE*f=fopen(v[1],"r"); while(fscanf(f,"%63s %d",b,&sd)==2) if(sd==1) strcpy(u[n++],b);
  int K=atoi(v[2]),MA=atoi(v[3]),MB=atoi(v[4]),g0=atoi(v[5]),g1=atoi(v[6]),R=atoi(v[7]),T=atoi(v[8]); x^=atoll(v[9])*0x9E3779B97F4A7C15ULL; for(int i=0;i<20;i++) rnd();
  int S=1<<12; unsigned char*t=malloc(1<<20); long halts=0,ret=0,shown=0; long long steps=0; char desc[8192];
  for(int k=0;k<T;k++){ int p=S,d=0; memset(t,0,S); t[p++]=1; desc[0]=0;
    for(int i=0;i<=K;i++) for(int j=0;j<(i<K?MA:MB);j++){ char*w=u[rnd()%n]; int g=j?g0+rnd()%(g1-g0+1):300+rnd()%200; if((t[p-1]==w[0]-'0')!=(g&1)) g++; for(int q=0;q<g;q++){ t[p]=1-t[p-1]; p++; } for(char*z=w;*z;z++) t[p++]=*z-'0'; d+=sprintf(desc+d," %d %s",g,w); }
    for(int i=0;i<400;i++){ t[p]=1-t[p-1]; p++; }
    int X=p-1,q=X,s=t[q]?2:1,r=0; for(int y=X+1;y<X+60;y++) t[y]=y==X+1?t[X]:1-t[y-1];
    while(r<R){ int a=t[q]; if(q==X&&((s==0)||(s==1&&a)||(s==3&&!a))){ r++; t[q]=1-a; for(int y=X+1;y<X+60;y++) t[y]=y==X+1?t[X]:1-t[y-1]; s=t[q]?2:1; continue; }
      int y=N[s][a]; if(y<0){ halts++; if(shown++<3) printf("HALT after %d returns:%s\n",r,desc); break; } t[q]=W[s][a]; q+=M[s][a]; s=y; steps++; if(q>X+50||q<2) break; }
    ret+=r; }
  printf("%d groups of %d, then %d units, gaps %d..%d: %d tapes, %ld returns, %.3g steps, halts %ld\n",K,MA,MB,g0,g1,T,ret,(double)steps,halts); }
