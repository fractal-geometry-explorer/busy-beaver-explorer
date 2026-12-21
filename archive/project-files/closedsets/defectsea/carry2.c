// carry2 MACHINE STEPS W: leftward sweeps; per record: state, input pair, window W, and the pair's content at the next left turn
#include "tm.h"
typedef struct { long long h; char q; char in[3]; char win[16]; } Rec;
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]); int W=atoi(v[3]);
 long long SZ=1<<22; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0; int dir=-1; long long ext=h, anchor=0;
 Rec*R=malloc(sizeof(Rec)*2000000); long nr=0; long long trip=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
  t[h]=m.w[q][y]; h+=m.d[q][y]; q=s;
  if(h>hi){hi=h; if(dir!=0){dir=0; ext=h; anchor=lo; nr=0;} }
  if(h<lo){lo=h; if(dir!=1){ // left turn: flush
      trip++; printf("T %lld %c lo=%lld anchorgrow=%lld\n",trip,'A'+q,lo,anchor-lo);
      for(long k=0;k<nr;k++) printf("%c %s %s -> %d%d\n",R[k].q,R[k].in,R[k].win,t[R[k].h-1],t[R[k].h]);
      dir=1; ext=h; nr=0;} }
  if(dir==0 && h<ext){ ext=h; if(((h-anchor)&1)==1){ Rec*r=&R[nr++]; r->h=h; r->q='A'+q; r->in[0]='0'+t[h-1]; r->in[1]='0'+t[h]; r->in[2]=0; for(int k=1;k<=W;k++) r->win[k-1]='0'+t[h+k]; r->win[W]=0; } }
 }}
