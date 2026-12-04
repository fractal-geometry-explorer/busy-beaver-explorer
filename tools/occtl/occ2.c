/* One-counter closed tape languages: abstract reachability screen.
 *
 * Abstract configuration: TM state s, head symbol h, and for each side a window of the k nearest cells (exact)
 * plus a "rest" summary (q, c): q is the state of a small deterministic automaton that reads the rest of that side
 * from the far end (blank) towards the head, c is a counter it updates (c += a[q][x]).  Blank rest = (q0, 0).
 *
 * Modes:
 *   T (threshold B): counter values 0..B exact, TOP = B+1 means "more than B".  Finite and sound: if no halting
 *     abstract configuration is reachable, the reachable set is a closed tape language (a certificate).
 *   X (exact, bound B): counters exact; a configuration whose counter would exceed B is dropped (and counted).
 *     If a halt is reachable here, the same path exists with unbounded exact counters, so no invariant over
 *     (control, cL, cR) can exist for this abstraction: the abstraction is hopeless.
 *
 * usage: occ MACHINE k ruleL ruleR mode B [maxstates]
 * prints one line: RESULT states maxdepth overflow
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef struct { int n, q0; int d[4][2]; int a[4][2]; const char *name; } rest_t;

/* rule menu */
static rest_t RULES[] = {
  /* 0 ones: count of 1 cells */
  {1, 0, {{0,0}}, {{0,1}}, "ones"},
  /* 1 len: length from the first 1 (far side) to the window */
  {2, 0, {{0,1},{1,1}}, {{0,1},{1,1}}, "len"},
  /* 2 zin: zeros after the first 1 */
  {2, 0, {{0,1},{1,1}}, {{0,0},{1,0}}, "zin"},
  /* 3 blocks: number of runs of 1s; states 0 blank, 1 last=1, 2 last=0 */
  {3, 0, {{0,1},{2,1},{2,1}}, {{0,1},{0,0},{0,1}}, "blocks"},
  /* 4 ones+last: count of 1s, remembers last cell read */
  {3, 0, {{0,1},{2,1},{2,1}}, {{0,1},{0,1},{0,1}}, "ones2"},
  /* 5 len+last */
  {3, 0, {{0,1},{2,1},{2,1}}, {{0,1},{1,1},{1,1}}, "len2"},
  /* 6 run: length of the run of 1s nearest the head is not expressible without reset; use zeros-count with last */
  {3, 0, {{0,1},{2,1},{2,1}}, {{0,0},{1,0},{1,0}}, "zin2"},
  /* 7 none: no counter (control) */
  {1, 0, {{0,0}}, {{0,0}}, "none"},
  /* 8 pairs10: count of "1 then 0" read far-to-near ... = blocks of 1 that are closed; with last */
  {3, 0, {{0,1},{2,1},{2,1}}, {{0,0},{1,0},{0,0}}, "ends"},
};
#define NRULES (int)(sizeof RULES / sizeof RULES[0])

static rest_t CUST[2];
static rest_t *getrule(const char *a, int side){
  if(!strchr(a,'/')) return &RULES[atoi(a)];
  rest_t *r=&CUST[side]; memset(r,0,sizeof *r); r->name="custom";
  r->n=a[0]-'0'; const char *p=strchr(a,'/')+1;
  for(int q=0;q<r->n;q++) for(int x=0;x<2;x++) r->d[q][x]=*p++-'0';
  p++; for(int q=0;q<r->n;q++) for(int x=0;x<2;x++) r->a[q][x]=*p++-'0';
  return r;
}
typedef struct { uint32_t parent; unsigned char dir, pq, px, ppq, ppx; short ppc; } edge_t;
static edge_t *edges;
static short wpar[2][4][300][3]; /* validity witness parent: q, c, x */
static int W[6][2], D[6][2], NX[6][2]; /* NX = -1 halt */
static int K, MODE_T, B, TOP;
static rest_t *RL, *RR;
static unsigned char validL[4][300], validR[4][300];

/* packing: s 3 | h 1 | Lw 8 | Lq 2 | Lc 9 | Rw 8 | Rq 2 | Rc 9 */
static inline uint64_t pack(int s,int h,int lw,int lq,int lc,int rw,int rq,int rc){
  return (uint64_t)s | ((uint64_t)h<<3) | ((uint64_t)lw<<4) | ((uint64_t)lq<<12) | ((uint64_t)lc<<14)
       | ((uint64_t)rw<<23) | ((uint64_t)rq<<31) | ((uint64_t)rc<<33);
}
#define US(x) ((int)((x)&7))
#define UH(x) ((int)(((x)>>3)&1))
#define ULW(x) ((int)(((x)>>4)&255))
#define ULQ(x) ((int)(((x)>>12)&3))
#define ULC(x) ((int)(((x)>>14)&511))
#define URW(x) ((int)(((x)>>23)&255))
#define URQ(x) ((int)(((x)>>31)&3))
#define URC(x) ((int)(((x)>>33)&511))

/* hash set */
static uint64_t *tab; static uint64_t tmask; static uint64_t nstates; static uint64_t maxstates;
static uint64_t *queue; static uint32_t *qdepth; static uint64_t qhead, qtail;
static uint64_t overflow;
static int found_halt; static uint32_t halt_depth; static uint64_t halt_state;
static uint32_t curdepth;

static int insert(uint64_t key){
  uint64_t k1 = key + 1; /* 0 = empty */
  uint64_t h = (k1 * 0x9E3779B97F4A7C15ULL) >> 20;
  for(;;){ h &= tmask; if(tab[h]==0){ tab[h]=k1; return 1;} if(tab[h]==k1) return 0; h++; }
}

static edge_t cur_edge; static uint64_t cur_idx;
static void add(uint64_t key){
  if(nstates >= maxstates) return;
  if(insert(key)){ nstates++; edges[qtail]=cur_edge; edges[qtail].parent=(uint32_t)cur_idx; queue[qtail]=key; qdepth[qtail]=curdepth+1; qtail++; }
}

/* push cell x into rest (q,c): returns 0 if dropped (exact overflow) */
static int rpush(rest_t *r, int q, int c, int x, int *nq, int *nc){
  *nq = r->d[q][x]; int a = r->a[q][x];
  if(MODE_T){ if(c==TOP) *nc=TOP; else { int v=c+a; *nc = v>B?TOP:v; } return 1; }
  int v=c+a; if(v>B){ overflow++; return 0;} *nc=v; return 1;
}

/* enumerate preimages of (q,c): (x, q', c') with push(q',c',x) = (q,c) */
typedef struct { int x,q,c; } pre_t;
static int rpre(rest_t *r, unsigned char valid[4][300], int q, int c, pre_t *out){
  int n=0;
  for(int qp=0;qp<r->n;qp++) for(int x=0;x<2;x++){
    if(r->d[qp][x]!=q) continue; int a=r->a[qp][x];
    if(MODE_T && c==TOP){
      if(valid[qp][TOP]) out[n++] = (pre_t){x,qp,TOP};
      if(a>0) for(int v=B+1-a; v<=B; v++) if(v>=0 && valid[qp][v]) out[n++]=(pre_t){x,qp,v};
    } else {
      int v=c-a; if(v<0) continue; if(!valid[qp][v]) continue; out[n++]=(pre_t){x,qp,v};
    }
  }
  return n;
}

static void compute_valid(rest_t *r, unsigned char valid[4][300], int side){
  memset(valid,0,4*300); valid[r->q0][0]=1; int ch=1; int lim = MODE_T?TOP:B;
  while(ch){ ch=0; for(int q=0;q<r->n;q++) for(int c=0;c<=lim;c++) if(valid[q][c]) for(int x=0;x<2;x++){
      int nq=r->d[q][x], a=r->a[q][x], nc;
      if(MODE_T){ nc = (c==TOP)?TOP:(c+a>B?TOP:c+a);} else { nc=c+a; if(nc>B) continue; }
      if(!valid[nq][nc]){ valid[nq][nc]=1; ch=1; wpar[side][nq][nc][0]=q; wpar[side][nq][nc][1]=c; wpar[side][nq][nc][2]=x; } } }
}

static int parse(const char *m){
  int s=0, i=0; int len=strlen(m);
  while(i<len && s<6){
    for(int sym=0;sym<2;sym++){
      if(m[i]=='-'){ NX[s][sym]=-1; W[s][sym]=0; D[s][sym]=0; }
      else { W[s][sym]=m[i]-'0'; D[s][sym]= m[i+1]=='R'; NX[s][sym]=m[i+2]-'A'; }
      i+=3;
    }
    s++; if(i<len && m[i]=='_') i++;
  }
  return s;
}

int main(int argc,char**argv){
  if(argc<7){ fprintf(stderr,"usage\n"); return 1; }
  parse(argv[1]); K=atoi(argv[2]); RL=getrule(argv[3],0); RR=getrule(argv[4],1);
  MODE_T = argv[5][0]=='T'; B=atoi(argv[6]); TOP=B+1; if(TOP>=300||B<0){fprintf(stderr,"B too big\n");return 1;}
  maxstates = argc>7 ? strtoull(argv[7],0,10) : 20000000ULL;
  compute_valid(RL, validL,0); compute_valid(RR, validR,1); edges=malloc(maxstates*sizeof(edge_t));
  uint64_t cap=1; while(cap < maxstates*2) cap<<=1; tmask=cap-1;
  tab=calloc(cap,8); queue=malloc(maxstates*8); qdepth=malloc(maxstates*4);
  if(!tab||!queue||!qdepth){fprintf(stderr,"oom\n");return 1;}
  int kmask=(1<<K)-1;
  curdepth=0; uint64_t start=pack(0,0,0,RL->q0,0,0,RR->q0,0); insert(start); nstates=1; queue[qtail]=start; qdepth[qtail++]=0;
  pre_t pre[64]; uint32_t maxd=0;
  while(qhead<qtail){
    uint64_t st=queue[qhead]; curdepth=qdepth[qhead]; cur_idx=qhead; qhead++; if(curdepth>maxd) maxd=curdepth;
    int s=US(st),h=UH(st),lw=ULW(st),lq=ULQ(st),lc=ULC(st),rw=URW(st),rq=URQ(st),rc=URC(st);
    if(NX[s][h]<0){ found_halt=1; halt_depth=curdepth; halt_state=st; break; }
    int w=W[s][h], ns=NX[s][h];
    if(D[s][h]){ /* move right: push w on left, pop from right */
      int nlw, nlq=lq, nlc=lc, out;
      if(K>0){ out=(lw>>(K-1))&1; nlw=((lw<<1)|w)&kmask; } else { out=w; nlw=0; }
      if(!rpush(RL,lq,lc,out,&nlq,&nlc)) continue;
      int n=rpre(RR,validR,rq,rc,pre);
      for(int i=0;i<n;i++){ cur_edge=(edge_t){0,1,lq,out,pre[i].q,pre[i].x,pre[i].c};
        int nh, nrw;
        if(K>0){ nh=rw&1; nrw=(rw>>1)|(pre[i].x<<(K-1)); } else { nh=pre[i].x; nrw=0; }
        add(pack(ns,nh,nlw,nlq,nlc,nrw,pre[i].q,pre[i].c));
      }
    } else {
      int nrw, nrq=rq, nrc=rc, out;
      if(K>0){ out=(rw>>(K-1))&1; nrw=((rw<<1)|w)&kmask; } else { out=w; nrw=0; }
      if(!rpush(RR,rq,rc,out,&nrq,&nrc)) continue;
      int n=rpre(RL,validL,lq,lc,pre);
      for(int i=0;i<n;i++){ cur_edge=(edge_t){0,0,rq,out,pre[i].q,pre[i].x,pre[i].c};
        int nh, nlw;
        if(K>0){ nh=lw&1; nlw=(lw>>1)|(pre[i].x<<(K-1)); } else { nh=pre[i].x; nlw=0; }
        add(pack(ns,nh,nlw,pre[i].q,pre[i].c,nrw,nrq,nrc));
      }
    }
    if(nstates>=maxstates) break;
  }
  const char *res;
  if(found_halt) res = MODE_T ? "HALT_T" : "HALT_X";
  else if(nstates>=maxstates) res="CAP";
  else if(MODE_T) res="PROVED";
  else res = overflow ? "OPEN_X" : "FIN_X";
  printf("%s states=%llu depth=%u ovf=%llu", res,(unsigned long long)nstates, found_halt?halt_depth:maxd,
         (unsigned long long)overflow);
  if(found_halt) printf(" haltcfg=s%d h%d L(%d,%d,%d) R(%d,%d,%d)", US(halt_state),UH(halt_state),ULW(halt_state),
     ULQ(halt_state),ULC(halt_state),URW(halt_state),URQ(halt_state),URC(halt_state));
  printf("\n");
  if(found_halt && argc>8){
    /* facts: side q x target / side q x add */
    uint64_t i=cur_idx; 
    while(i!=0){
      edge_t e=edges[i];
      int ps = e.dir?0:1, pp = e.dir?1:0; rest_t *R1 = ps?RR:RL, *R2 = pp?RR:RL;
      printf("F %d %d %d %d %d\n", ps, e.pq, e.px, R1->d[e.pq][e.px], R1->a[e.pq][e.px]);
      printf("F %d %d %d %d %d\n", pp, e.ppq, e.ppx, R2->d[e.ppq][e.ppx], R2->a[e.ppq][e.ppx]);
      int q=e.ppq, c=e.ppc;
      while(!(q==R2->q0 && c==0)){ int pq=wpar[pp][q][c][0], pc=wpar[pp][q][c][1], px=wpar[pp][q][c][2];
        printf("F %d %d %d %d %d\n", pp, pq, px, R2->d[pq][px], R2->a[pq][px]); q=pq; c=pc; }
      i=edges[i].parent;
    }
  }
  return 0;
}
