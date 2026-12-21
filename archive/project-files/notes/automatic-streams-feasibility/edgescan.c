// edgescan MACHINE STEPS : windows of d cells at the moving left/right extreme of the visited tape.
// For d in {4,8,...,64}: entries of the head into the window from outside, and distinct (window content) at entry.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define T 40000000
#define CAP (1<<21)
int Wr[6][2],Mv[6][2],Nx[6][2]; unsigned char tape[T];
typedef struct { uint64_t *h; long n, ent, lastnew; } Set;
void add(Set*s,uint64_t v){ s->ent++; if(s->n>=CAP) return; if(!s->h) s->h=calloc(2*CAP,8); v=v*2+1;
  uint64_t i=(v*0x9E3779B97F4A7C15ULL)>>20; i&=2*CAP-1; while(s->h[i]){ if(s->h[i]==v) return; i=(i+1)&(2*CAP-1);} s->h[i]=v; s->n++; s->lastnew=s->ent; }
int main(int argc,char**argv){
  char*s=argv[1]; long steps=atol(argv[2]);
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){char*p=s+q*7+b*3; if(p[0]=='-'){Nx[q][b]=-1;continue;} Wr[q][b]=p[0]-'0'; Mv[q][b]=p[1]=='R'?1:-1; Nx[q][b]=p[2]-'A';}
  static Set R[17],L[17]; long pos=T/2,o=pos,lo=pos,hi=pos,t; int q=0;
  for(t=0;t<steps;t++){
    int b=tape[pos]; int nq=Nx[q][b]; if(nq<0){printf("HALT %ld\n",t);break;}
    tape[pos]=Wr[q][b];
    if(Mv[q][b]>0){ pos++; long d=hi-pos+1; if(d>0&&d<=63&&d%4==0&&hi-lo>80){ uint64_t v=0; for(long y=pos;y<=hi;y++) v=v*2+tape[y]; add(&R[d/4],v*8+nq);} }
    else { pos--; long d=pos-lo+1; if(d>0&&d<=63&&d%4==0&&hi-lo>80){ uint64_t v=0; for(long y=pos;y>=lo;y--) v=v*2+tape[y]; add(&L[d/4],v*8+nq);} }
    q=nq; if(pos<lo)lo=pos; if(pos>hi)hi=pos; if(pos<2||pos>T-2){printf("OOB\n");break;}
  }
  printf("%s lo %ld hi %ld\n",s,lo-o,hi-o);
  for(int k=1;k<16;k++) printf("  d=%2d  L: entries %9ld distinct %8ld lastnew %9ld | R: entries %9ld distinct %8ld lastnew %9ld\n",4*k,L[k].ent,L[k].n,L[k].lastnew,R[k].ent,R[k].n,R[k].lastnew);
}
