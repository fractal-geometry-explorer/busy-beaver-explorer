/* blockhunt TARGET FLIP...: halt hunt for 1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD, one thread per FLIP.
 * The tape is a ring of 2^WB blocks of B cells; a table gives, for (state, side entered from, block), the block, state and side after
 * the head leaves it, and the steps used.  FLIP 0 is the run from blank tape; FLIP d changes the cell d cells behind the right end at the first
 * block border after step 10^8 (a comparison run, not the machine's own).  A run stops with "window" if the head would go back
 * further than the ring holds.  Checkpoint: $LR_CKPT/state.bin, rewritten every minute.  `blockhunt test` checks the table
 * run against a cell-by-cell run. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <time.h>
#ifndef B
#define B 12
#endif
#define WB 17
#define NB (1u<<WB)
#define BM (NB-1)
typedef struct {uint16_t w; uint8_t s; int8_t d; uint32_t n;} Ent;   /* d = +1/-1, 0 = halt */
static Ent tab[(1<<B)*12];
static const char *M="1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";
static int nx[12],wr[12],mv[12];
typedef struct {uint64_t k,pos,hi,lo,maxdepth,flip; uint32_t s,left,status; uint32_t pad; uint16_t t[NB];} Run; /* status 0 run, 1 halt, 2 window */
static void init(void){for(int i=0;i<12;i++){const char*p=M+i/2*7+i%2*3;if(p[0]=='-'){nx[i]=-1;continue;}wr[i]=p[0]-'0';mv[i]=p[1]=='R'?1:-1;nx[i]=p[2]-'A';}
 for(int s=0;s<6;s++)for(int e=0;e<2;e++)for(int w=0;w<1<<B;w++){int x=w,h=e?B-1:0,q=s;uint32_t n=0;int d;  /* bit B-1-i of w = cell i */
  for(;;){int b=x>>(B-1-h)&1,i=q*2+b;if(nx[i]<0){d=0;break;}x=(x&~(1<<(B-1-h)))|wr[i]<<(B-1-h);h+=mv[i];q=nx[i];n++;if(h<0){d=-1;break;}if(h>=B){d=1;break;}if(n>1000000){fprintf(stderr,"loop\n");exit(1);}}
  tab[((s*2+e)<<B)|w]=(Ent){x,q,d,n};}}
static void go(Run*r,uint64_t until){uint64_t k=r->k,pos=r->pos,hi=r->hi,lo=r->lo;uint32_t se=r->s*2+r->left;uint64_t mind=pos;
 while(k<until){
  if(pos<mind){mind=pos;if(pos<lo){r->status=2;break;}}
  Ent*e=&tab[(se<<B)|r->t[pos&BM]];
  if(__builtin_expect(e->d==0,0)){r->t[pos&BM]=e->w;k+=e->n;r->status=1;break;}
  r->t[pos&BM]=e->w;k+=e->n;pos+=e->d;se=e->s*2+(e->d<0);
  if(__builtin_expect(pos>hi,0)){if(hi-mind>r->maxdepth)r->maxdepth=hi-mind;mind=pos;hi=pos;r->t[hi&BM]=0;if(hi-lo>=NB)lo=hi-NB+1;}
  if(__builtin_expect(r->flip&&k>=100000000,0)){uint64_t c=hi*B-r->flip;r->t[(c/B)&BM]^=1<<(B-1-c%B);r->flip=0;}
 }
 r->k=k;r->pos=pos;r->hi=hi;r->lo=lo;r->s=se/2;r->left=se&1;}
static void fresh(Run*r,uint64_t f){memset(r,0,sizeof*r);r->pos=r->hi=NB/2;r->flip=f;}
typedef struct{Run*r;uint64_t u;time_t end;}Arg;
static void*work(void*v){Arg*a=v;while(!a->r->status&&a->r->k<a->u&&time(0)<a->end){uint64_t t=a->r->k+500000000;go(a->r,t<a->u?t:a->u);}return 0;}
static uint64_t dig(Run*r){uint64_t x=1469598103934665603ull;for(uint32_t i=0;i<4096;i++){x=(x^r->t[(r->hi-i)&BM])*1099511628211ull;}return x^r->k;}
static int test(void){Run*r=malloc(sizeof*r);int bad=0;uint64_t ks[]={1000,1000000,30000000,99000000,400000000};
 uint8_t*t=calloc(1<<24,1);long h=1<<22;int s=0;uint64_t k=0;fresh(r,0);long off=(long)(1<<22)-(long)(NB/2)*B;
 for(int j=0;j<5;j++){go(r,ks[j]);while(k<r->k){int i=s*2+t[h];if(nx[i]<0)break;t[h]=wr[i];h+=mv[i];s=nx[i];k++;}
  long ph=(long)r->pos*B+(r->left?B-1:0)+off;int ok=ph==h&&s==(int)r->s;for(uint64_t b=r->lo;b<=r->hi&&ok;b++)for(int c=0;c<B;c++)if((r->t[b&BM]>>(B-1-c)&1)!=t[(long)b*B+c+off])ok=0;
  printf("step %llu head %ld state %d: %s\n",(unsigned long long)k,ph,s,ok?"same":"DIFFERENT");bad|=!ok;}
 /* a tape that halts: A on 110001 */
 fresh(r,0);r->t[(NB/2)&BM]=B==12?0xC40:0xC4;go(r,1000);printf("planted word: status %u after %llu steps\n",r->status,(unsigned long long)r->k);bad|=!(r->status==1&&r->k==10);
 return bad;}
int main(int c,char**v){init();if(c>1&&!strcmp(v[1],"test"))return test();
 uint64_t target=atof(v[1]);int n=c-2;Run*R=malloc(n*sizeof(Run));const char*dir=getenv("LR_CKPT");if(!dir)dir=".";char f[600],g[600];snprintf(f,600,"%s/state.bin",dir);
 FILE*o=fopen(f,"rb");if(o){if(fread(R,sizeof(Run),n,o)!=(size_t)n){fprintf(stderr,"short state\n");return 1;}fclose(o);}else for(int i=0;i<n;i++)fresh(R+i,atol(v[2+i]));
 for(;;){pthread_t th[16];Arg a[16];int busy=0;for(int i=0;i<n;i++){a[i]=(Arg){R+i,target,time(0)+60};pthread_create(th+i,0,work,a+i);}for(int i=0;i<n;i++)pthread_join(th[i],0);
  snprintf(g,600,"%s/state.tmp",dir);o=fopen(g,"wb");if(!o||fwrite(R,sizeof(Run),n,o)!=(size_t)n||fflush(o)){fprintf(stderr,"write failed\n");return 1;}fclose(o);rename(g,f);
  snprintf(g,600,"%s/PROGRESS.tmp",dir);o=fopen(g,"w");for(int i=0;i<n;i++){Run*r=R+i;busy|=!r->status&&r->k<target;
   fprintf(o,"[%s: %s step %llu front %llu depth<=%llu dig %016llx] ",v[2+i],r->status==0?"no halt":r->status==1?"HALT":"WINDOW",(unsigned long long)r->k,(unsigned long long)(r->hi-NB/2)*B,(unsigned long long)(r->maxdepth+1)*B,(unsigned long long)dig(r));}
  fprintf(o,"\n");fclose(o);snprintf(f,600,"%s/PROGRESS",dir);rename(g,f);snprintf(f,600,"%s/state.bin",dir);
  if(!busy)break;}
 return 0;}
