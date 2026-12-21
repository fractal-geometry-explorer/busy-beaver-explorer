// cutscan MACHINE STEPS [W] : for every absolute cut c (between cells c-1 and c, |c|<=W from the start cell)
// count entries of the head into each side and the number of distinct contents of that side at entry time.
// Output per cut: c, R-side: entries, distinct (capped), index of the entry that brought the last new content,
// entry-state set, exit-state set; then the same for the L side.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define T 40000000
#define CAP 4096
int Wr[6][2],Mv[6][2],Nx[6][2];
unsigned char tape[T]; uint64_t *z;
typedef struct { uint64_t *h; long n, ent, lastnew; int in, out; } Set;
static uint64_t rs=88172645463325252ULL; uint64_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
void add(Set*s,uint64_t v){ s->ent++; if(s->n>=CAP) {return;} if(!s->h) s->h=calloc(2*CAP,8); if(!v)v=1;
  uint64_t i=(v*0x9E3779B97F4A7C15ULL)>>51; i&=2*CAP-1; while(s->h[i]){ if(s->h[i]==v) return; i=(i+1)&(2*CAP-1);} s->h[i]=v; s->n++; s->lastnew=s->ent; }
int main(int argc,char**argv){
  char*s=argv[1]; long steps=atol(argv[2]); long Wd=argc>3?atol(argv[3]):3000;
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){char*p=s+q*7+b*3; if(p[0]=='-'){Nx[q][b]=-1;continue;} Wr[q][b]=p[0]-'0'; Mv[q][b]=p[1]=='R'?1:-1; Nx[q][b]=p[2]-'A';}
  z=malloc(8L*T); for(long i=0;i<T;i++) z[i]=rnd();
  Set *R=calloc(2*Wd+2,sizeof(Set)), *L=calloc(2*Wd+2,sizeof(Set));
  long pos=T/2,o=T/2,lo=pos,hi=pos,t; int q=0; uint64_t tot=0, PL=0; // PL = hash of cells < pos
  for(t=0;t<steps;t++){
    int b=tape[pos]; int nq=Nx[q][b]; if(nq<0){printf("HALT %ld\n",t);break;}
    int w=Wr[q][b]; if(w!=b){ if(w) tot+=z[pos]; else tot-=z[pos]; } tape[pos]=w;
    if(Mv[q][b]>0){ if(w) PL+=z[pos]; pos++; long c=pos-o; // crossed cut c: entered R side of c, left L side of c
      if(c>=-Wd&&c<=Wd){ Set*r=&R[c+Wd]; add(r,tot-PL); r->in|=1<<nq; L[c+Wd].out|=1<<nq; } }
    else { pos--; if(tape[pos]) PL-=z[pos]; long c=pos+1-o; // entered L side of cut c (cells <c), left R side
      if(c>=-Wd&&c<=Wd){ Set*l=&L[c+Wd]; add(l,PL+(tape[pos]?z[pos]:0)); l->in|=1<<nq; R[c+Wd].out|=1<<nq; } }
    q=nq; if(pos<lo)lo=pos; if(pos>hi)hi=pos; if(pos<2||pos>T-2){printf("OOB\n");break;}
  }
  printf("# steps %ld lo %ld hi %ld\n",t,lo-o,hi-o);
  printf("# cut | R: entries distinct lastnew in out | L: entries distinct lastnew in out\n");
  for(long c=lo-o+1;c<=hi-o;c++){ if(c<-Wd||c>Wd)continue; Set*r=&R[c+Wd],*l=&L[c+Wd];
    char a[4][8]; int m[4]={r->in,r->out,l->in,l->out}; for(int k=0;k<4;k++){int j=0; for(int x=0;x<6;x++) if(m[k]>>x&1) a[k][j++]='A'+x; if(!j)a[k][j++]='-'; a[k][j]=0;}
    printf("%ld | %ld %ld%s %ld %s %s | %ld %ld%s %ld %s %s\n",c,r->ent,r->n,r->n>=CAP?"+":"",r->lastnew,a[0],a[1],l->ent,l->n,l->n>=CAP?"+":"",l->lastnew,a[2],a[3]); }
}
