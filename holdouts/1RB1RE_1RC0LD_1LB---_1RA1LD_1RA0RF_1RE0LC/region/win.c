// win.c: abstract search with a forgetful window, for the bounded fall of the block. A state is (last m known pairs of the region, words lost so far);
// below the window every bit is free again (sound over-approximation: every real run is a path here), bits chosen
// lazily, at most bpr fresh bits a round (NOT sound: rounds that read more are cut and counted).
// usage: win m bpr maxloss [maxstates]
#define main main0
#include "lazy.c"
#undef main
#include <stdint.h>
typedef struct { short ln; short loss; char L[130]; long par; } N;
static long curpar=-1; static N *tab; static long cap, cnt; static long *queue; static long qh,qt; static int bpr,base_bits,M,maxloss; static long cuts=0; static int worst=0;
static uint64_t hsh(const N*n){ uint64_t h=1469598103934665603ULL^(uint64_t)n->loss; for(int i=0;i<n->ln;i++){h^=(unsigned char)n->L[i];h*=1099511628211ULL;} h^=h>>29; return h; }
static void add(const char*L,int ln,int loss){ N n; memset(&n,0,sizeof n); int s=ln>M?ln-M:0; n.ln=ln-s; n.loss=loss; memcpy(n.L,L+s,n.ln);
  uint64_t h=hsh(&n)%cap; while(tab[h].loss){ if(tab[h].loss==n.loss&&tab[h].ln==n.ln&&!memcmp(tab[h].L,n.L,n.ln))return; h=(h+1)%cap; }
  n.par=curpar; tab[h]=n; cnt++; queue[qt++]=h; if(loss>worst){worst=loss; printf("loss %d reached (states %ld); path back:\n",loss,cnt); for(long p=h;p>=0;p=tab[p].par)printf("  %d %.*s\n",tab[p].loss,tab[p].ln,tab[p].L); fflush(stdout); } if(cnt>cap/2){printf("table full\n");exit(3);} }

static void dfs2(S*s){
  for(;;){ int r=runround(s);
    if(r==2){halts++;return;}
    if(r==1){ long loss=K0-s->k; if(loss>0&&loss<=maxloss) add(s->L,s->ln,(int)loss); else if(loss>maxloss){ if((int)loss>worst){worst=(int)loss;printf("loss %ld exceeds the limit\n",loss);} } return; }
    if(s->nfresh-base_bits>=bpr){cuts++;return;}
    S*t=malloc(sizeof(S));
    for(int b=0;b<2;b++){ *t=*s; memmove(t->L+1,t->L,t->ln); t->L[0]='0'+b; t->ln++; if(t->pos>=0)t->pos++; t->nfresh++; dfs2(t); }
    free(t); return; } }
int main(int argc,char**argv){ M=atoi(argv[1]); bpr=atoi(argv[2]); maxloss=atoi(argv[3]); cap=argc>4?atol(argv[4]):(1L<<25); tab=calloc(cap,sizeof(N)); queue=malloc(sizeof(long)*cap);
  S*s=malloc(sizeof(S)); memset(s,0,sizeof(S)); s->k=K0; s->pos=-1; base_bits=0; dfs2(s); // first round from nothing known
  while(qh<qt){ curpar=queue[qh]; N n=tab[queue[qh++]]; memset(s,0,sizeof(S)); s->k=K0-n.loss; s->pos=-1; s->ln=n.ln; memcpy(s->L,n.L,n.ln); base_bits=0; dfs2(s);
    if(qh%200000==0){printf("  done %ld of %ld states, cuts %ld, worst %d\n",qh,qt,cuts,worst);fflush(stdout);} }
  long h[16]={0}; for(long i=0;i<cap;i++) if(tab[i].loss) h[tab[i].loss<15?tab[i].loss:15]++;
  printf("m=%d bpr=%d: closed with %ld states, worst loss %d, cut rounds %ld, halts %ld; states by loss:",M,bpr,cnt,worst,cuts,halts); for(int i=1;i<10;i++)printf(" %ld",h[i]); printf("\n"); }
