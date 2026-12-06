// Exact era outcome g(R) for 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB:
// word = P (fixed top, 28 bits) above R zero bits, one F fed in per tick.
// The stream leaving k fresh zero bits is periodic: u_k repeated (period 2^m(k) ticks).
// usage: gR J RMAX CAP   (u_k computed up to k=J; R>J by a pipeline of R-J zero bits fed u_J)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char *Pmsb="aabbabbaabbbbaaaaaaaaaaaaaab";
// tau: state s (bit), input c (0=A,1=D,2=F) -> output (-1 none) ; F toggles
static inline int step(unsigned char*s,int c){
  if(!*s){ if(c==2){*s=1;return 0;} if(c==1)return 2; return -1; }
  else { if(c==2){*s=0;return 2;} return c==0?1:0; }
}
int main(int argc,char**argv){
  int J=atoi(argv[1]),RMAX=atoi(argv[2]); size_t cap=(size_t)atoll(argv[3]);
  unsigned char*u=malloc(cap),*v=malloc(cap); size_t n=1; u[0]=2; int m=0;
  int np=strlen(Pmsb);
  for(int R=0;R<=RMAX;R++){
    if(R>0 && R<=J){ size_t nf=0; for(size_t i=0;i<n;i++) nf+=(u[i]==2);
      int reps=(nf&1)?2:1; m+=reps-1; size_t o=0; unsigned char s=0;
      for(int r=0;r<reps;r++) for(size_t i=0;i<n;i++){ int x=step(&s,u[i]); if(x>=0){ if(o>=cap){printf("cap\n");return 1;} v[o++]=x; } }
      unsigned char*t=u;u=v;v=t;n=o; }
    int extra = R>J? R-J:0; int L=extra+np;
    unsigned char st[1024]; memset(st,0,sizeof st);
    for(int i=0;i<np;i++) st[extra+i] = Pmsb[np-1-i]=='b';
    long long consumed=0, intoP=0; int res=-1;
    while(res<0){
      for(size_t i=0;i<n && res<0;i++){ int c=u[i]; consumed++; int lvl=0;
        while(lvl<L){ if(lvl==extra) intoP++; c=step(&st[lvl],c); if(c<0)break; lvl++; }
        if(lvl==L){ res=c; }
      }
      if(consumed>(long long)4e11){printf("R %d gave up\n",R);break;}
    }
    printf("R %d m %d |u| %zu  %s (exit %c)  symbols into P %lld  level-%d symbols %lld\n",R,m,n,res==0?"ERA":"HALT","ADF"[res],intoP,R<J?R:J,consumed);
    fflush(stdout);
  }
}
