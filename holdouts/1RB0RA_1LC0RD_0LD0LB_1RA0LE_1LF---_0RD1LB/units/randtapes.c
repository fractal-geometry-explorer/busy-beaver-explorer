// Random tapes: left edge "1", M units of the closed set with gaps GMIN..GMAX in alternating background, then a right
// end of the real run (list in ENDS), then blank.  The head starts left of the right end, moving left.  Plain simulation.  usage: randtapes units.txt M GMIN GMAX STEPS TAPES SEED ENDS
// build: gcc -O3 -march=native -o randtapes randtapes.c
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,0},{1,0},{0,0},{1,0},{1,0},{0,1}},M_[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{-1,0},{1,-1}},N[6][2]={{1,0},{2,3},{3,1},{0,4},{5,-1},{3,1}};
static unsigned long long x=88172645463325252ULL; static unsigned rnd(void){ x^=x<<13; x^=x>>7; x^=x<<17; return x>>33; }
int main(int c,char**v){ char u[64][64]; int s[64],n=0,k=0; FILE*f=fopen(v[1],"r"); char b[64]; int sd; while(fscanf(f,"%63s %d",b,&sd)==2) if(sd==1){ strcpy(u[n],b); s[n++]=1; }
  char en[64][64]; int ne=0; f=fopen(v[8],"r"); while(fscanf(f,"%63s",en[ne])==1) ne++;
  int m=atoi(v[2]),g0=atoi(v[3]),g1=atoi(v[4]); long long T=(long long)atof(v[5]); int R=atoi(v[6]); x^=atoll(v[7])*0x9E3779B97F4A7C15ULL; for(int i=0;i<20;i++) rnd();
  int S=1<<20; unsigned char*t=malloc(2*S); int halts=0; long long best=-1; char bt[4096]="";
  for(k=0;k<R;k++){ memset(t,0,2*S); int p=S; t[p++]=1; char desc[4096]; int d=sprintf(desc,"1");
    for(int i=0;i<m;i++){ char*w=u[rnd()%n]; int g=g0+rnd()%(g1-g0+1); if((t[p-1]==(w[0]-'0'))!=(g&1)) g++; for(int q=0;q<g;q++){ t[p]=1-t[p-1]; p++; } for(char*z=w;*z;z++) t[p++]=*z-'0'; d+=sprintf(desc+d," %d %s",g,w); }
    // a right end of the real run, at a gap like the others, then blank; the head starts just left of it, moving left.
    // It has not yet passed the gap, so the last cell of the gap equals the first cell of the right end
    char*w=en[rnd()%ne]; int g=g0+rnd()%(g1-g0+1); if((t[p-1]==(w[0]-'0'))==(g&1)) g++; for(int q=0;q<g;q++){ t[p]=1-t[p-1]; p++; } int q=p-1; for(char*z=w;*z;z++) t[p++]=*z-'0'; d+=sprintf(desc+d," %d %s",g,w);
    int st=t[q]?2:1;
    long long i; for(i=0;i<T;i++){ int a=t[q],y=N[st][a]; if(y<0) break; t[q]=W[st][a]; q+=M_[st][a]; st=y; if(q<2||q>2*S-3) { i=T; break; } }
    if(i<T){ halts++; if(best<0||i<best){ best=i; strcpy(bt,desc); } } }
  printf("M=%d gaps %d..%d: %d tapes, %.0e steps each, halts %d",m,g0,g1,R,(double)T,halts); if(halts) printf("; shortest %lld steps: %s",best,bt); printf("\n"); }
