// beam.c: adversarial beam search over all regions, round by round (bits chosen when first read, at most bitsPerRound new ones a round).
// keeps only excursions strictly below the starting block; usage: beam bitsPerRound beamWidth rounds [seedfile loss]   (seedfile: known end of the region, loss: words already lost)
#define main main0
#include "lazy.c"
#undef main
typedef struct { short ln; int loss; int bits; char L[1500]; } N;
static N *cur,*nxt; static long ncur,nnxt,capn; static int bpr; static int base_bits;
static long over=0;
static void emit(S*s){ if(s->ln>=1500){over++;return;} if(nnxt>=capn)return; N*n=&nxt[nnxt++]; n->ln=s->ln; n->loss=(int)(K0-s->k); n->bits=s->nfresh; memcpy(n->L,s->L,s->ln); }
static void dfs2(S*s){
  for(;;){ int r=runround(s);
    if(r==2){halts++;return;}
    if(r==1){ if(K0-s->k>0) emit(s); return; }
    if(s->nfresh-base_bits>=bpr){leaves_bud++;return;}
    S*t=malloc(sizeof(S));
    for(int b=0;b<2;b++){ *t=*s; memmove(t->L+1,t->L,t->ln); t->L[0]='0'+b; t->ln++; if(t->pos>=0)t->pos++; t->nfresh++; dfs2(t); }
    free(t); return; } }
static int cmp(const void*a,const void*b){ const N*x=a,*y=b; if(x->loss!=y->loss)return y->loss-x->loss; if(x->ln!=y->ln)return x->ln-y->ln; return memcmp(x->L,y->L,x->ln); }
int main(int argc,char**argv){ bpr=atoi(argv[1]); long M=atol(argv[2]); int R=atoi(argv[3]); capn=M*64; cur=malloc(sizeof(N)*(M+1)); nxt=malloc(sizeof(N)*capn);
  ncur=1; cur[0].ln=0; cur[0].loss=0; cur[0].bits=0; if(argc>5){FILE*f=fopen(argv[4],"r"); if(fscanf(f,"%1499s",cur[0].L)!=1)return 1; cur[0].ln=strlen(cur[0].L); cur[0].loss=atoi(argv[5]);}
  S*s=malloc(sizeof(S));
  for(int r=1;r<=R;r++){ nnxt=0; leaves_bud=0;
    for(long i=0;i<ncur;i++){ memset(s,0,sizeof(S)); s->k=K0-cur[i].loss; s->pos=-1; s->ln=cur[i].ln; memcpy(s->L,cur[i].L,s->ln); s->nfresh=cur[i].bits; base_bits=cur[i].bits; dfs2(s); }
    qsort(nxt,nnxt,sizeof(N),cmp);
    long u=0; for(long i=0;i<nnxt;i++) if(u==0||cmp(&nxt[i],&nxt[u-1])!=0||0) nxt[u++]=nxt[i]; // dedupe (same loss, same explicit L)
    long hist[12]={0}; for(long i=0;i<u;i++)hist[nxt[i].loss<11?nxt[i].loss:11]++;
    printf("round %d: %ld states (%ld before dedupe, %ld budget cuts, %ld too long, halts %ld); by loss:",r,u,nnxt,leaves_bud,over,halts); for(int j=1;j<12;j++)printf(" %ld",hist[j]); 
    if(u){printf("  top: loss %d L=%.*s",nxt[0].loss,nxt[0].ln,nxt[0].L);} printf("\n"); fflush(stdout);
    ncur=u<M?u:M; memcpy(cur,nxt,sizeof(N)*ncur); if(!ncur)break; }
}
