// blk: checkpointed deep runs of the three "unary blocks used up together" maps (Lean halts_iff maps):
//   m0 = 1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB   map GA (vsa.c, SIB=0)
//   m1 = 1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB   map GA (vsa.c, SIB=1)
//   m2 = 1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA   map G  (gs.c)
// The step code is vsa.c / gs.c verbatim (same arithmetic, same step counts), with growable lists, a 256-bit
// step counter, near-miss histograms, longrun checkpoints and time-slicing of the three machines on one core.
// usage: blk run T0 T1 T2      (targets in map applications; checkpoint in $LR_CKPT or ./ck)
//        blk check             (verify the checkpoint in $LR_CKPT: hashes and invariants)
//        blk plain M N         (no checkpoint: run machine M to N applications, print the vsa/gs progress lines)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <signal.h>
#include <unistd.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static const char *NAMES[3]={"1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB","1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB","1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA"};
#define NH 64
typedef struct {
  u64 magic, mid, n, low, halted, target;
  u128 vn, steps; u64 steps_hi;          // steps (machine steps) = steps_hi*2^128 + steps
  u64 n1, n2;                             // list lengths (m0/m1: ng, nb; m2: nf, nr)
  u64 b, mode, prevev;                    // m2 registers; prevev: previous application was a near-miss event
  u64 events;                             // near-miss events (m0/m1: lone left block against an empty block; m2: pass at right end)
  u64 hist[NH][NH];                       // [bitlen of the number][deficit]; deficit 0 = halt
  u64 best_def, best_n, best_x, best_bits;// closest call, normalised: smallest deficit among numbers with >= 16 bits
  u64 maxones;
  u64 lastx;                              // m0/m1: x of the last event (a chain stage x' with x'+3 = (x+3)/2 is not a new event)
  u64 hash;                               // FNV of the lists
} Hdr;
typedef struct { Hdr h; u64 *A,*B; u64 capA,capB; } M;
static M mm[3];
static u64 fnv(const u64*a,u64 n,u64 h){ for(u64 i=0;i<n;i++){ h^=a[i]; h*=1099511628211ULL; } return h; }
static int bitlen(u64 x){ return x?64-__builtin_clzll(x):0; }
// Lists are stored one word after the start of their allocation; that word is a 0 sentinel (list[-1] == 0) used by the
// branch-free steps. The lists themselves (list[0 .. n-1]) and the checkpoint format are unchanged.
static void grow_(u64 **p,u64 *cap,u64 need){ u64 c=*cap?*cap:1024; while(c<=need) c*=2; u64 *base=*p? *p-1 : NULL;
  base=realloc(base,(c+1)*8); if(!base){fprintf(stderr,"oom\n");exit(2);} base[0]=0; *p=base+1; *cap=c; }
#define grow(p,cap,need) do{ if((need)>=*(cap)) grow_(p,cap,need); }while(0)
static void addsteps(M*m,u128 d){ u128 s=m->h.steps+d; if(s<m->h.steps) m->h.steps_hi++; m->h.steps=s; }
static void p128(FILE*f,u128 x){ char b[50]; int i=49; b[i]=0; if(!x)b[--i]='0'; while(x){b[--i]='0'+(int)(x%10); x/=10;} fputs(b+i,f); }
static void event(M*m,u64 x,int def){ int bl=bitlen(x); if(def<0)def=0; if(def>=NH)def=NH-1; m->h.hist[bl][def]++; m->h.events++;
  if(bl>=16 && ((u64)def<m->h.best_def || ((u64)def==m->h.best_def && (u64)bl>m->h.best_bits))){ m->h.best_def=def; m->h.best_n=m->h.n; m->h.best_x=x; m->h.best_bits=bl; } }
// m0/m1: up to K applications of GA (stops early at the target or a halt). returns 1 on halt.
static int run_v(M*m,int sib,u64 K){
  u64 ng=m->h.n1, nb=m->h.n2, n=m->h.n, low=m->h.low, sh=m->h.steps_hi; u128 vn=m->h.vn, steps=m->h.steps; int prevev=(int)m->h.prevev;
  u64 *gs=m->A,*bs=m->B, end=n+K; if(end>m->h.target) end=m->h.target; int halted=0;
#define ADD(d) do{ u128 s_=steps+(u128)(d); if(s_<steps) sh++; steps=s_; }while(0)
  while(n<end){
    if(ng+4>=m->capA){ m->h.n1=ng; grow_(&m->A,&m->capA,ng+4); gs=m->A; }
    if(nb+4>=m->capB){ grow_(&m->B,&m->capB,nb+4); bs=m->B; }
    if(ng==0||gs[ng-1]==0){ halted=1; break; }
    u64 k=gs[--ng];
    if(k==3){ if(nb) bs[nb-1]++; else bs[nb++]=1; bs[nb++]=0; ADD(4); }
    else { u64 b= nb? bs[--nb]:0;
      if(k==1){ u64 g= ng? gs[--ng]:0;
        if(sib){ if(ng) gs[ng-1]+=1; else gs[ng++]=1; gs[ng++]=g+b+4; ADD(2*(u128)g+b+13); }
        else { if(ng) gs[ng-1]+=2; else gs[ng++]=2; gs[ng++]=g+b+3; ADD(4*(u128)g+b+13); } }
      else if(k==2){ u64 g= ng? gs[--ng]:0; if(ng) gs[ng-1]+=1; else gs[ng++]=1; gs[ng++]=g+2; gs[ng++]=b+2; ADD(2*(u128)g+b+11); }
      else if(b==0){ u64 f=2+(k&1), j=(k-f)/2;
        if(ng) gs[ng-1]+=j; else gs[ng++]=j; gs[ng++]=f;
        if(nb) bs[nb-1]+=j; else bs[nb++]=j; bs[nb++]=0;
        ADD((u128)2*k*j - (u128)2*j*(j-1) + (u128)15*j); vn += 2*j-1; }
      else { if(ng) gs[ng-1]+=1; else gs[ng++]=1; gs[ng++]=k-2; gs[ng++]=b+3; ADD(2*(u128)k+b+11); }
    }
    n++; vn++; if(ng<=1) low++;
    // near miss: a lone left block x against an empty block: the loop halves x+3 while x is odd and halts iff
    // x+3 = 3*2^m. deficit = bitlen(odd part of x+3) - 2 (0 iff the odd part is 3); 1 if the odd part is 1.
    int ev = (ng==1 && (nb==0 || bs[nb-1]==0));
    if(ev && !prevev){ u64 x=gs[0]; if(2*(x+3)!=m->h.lastx+3){ u64 y=x+3; y>>=__builtin_ctzll(y); int d = y==1? 1 : bitlen(y)-2; m->h.n=n; event(m,x,d); } m->h.lastx=x; }
    prevev=ev;
  }
  m->h.n1=ng; m->h.n2=nb; m->h.n=n; m->h.low=low; m->h.steps_hi=sh; m->h.vn=vn; m->h.steps=steps; m->h.prevev=prevev;
  if(halted) m->h.halted=1; return halted;
}
// ---- branch-free step of GA (m0/m1), same arithmetic as run_v. Lists carry a 0 sentinel at index -1
// (A[-1] = B[-1] = 0), so "top, or 0 if empty" is a plain load and "add to top, or push if empty" is a store.
#define SEL(c,a,b) ((((u64)0-(u64)(c))&(u64)(a)) | (((u64)(c)-1)&(u64)(b)))
static int run_v_bf(M*m,int sib,u64 K){
  u64 ng=m->h.n1, nb=m->h.n2, n=m->h.n, low=m->h.low, sh=m->h.steps_hi; u128 vn=m->h.vn, steps=m->h.steps; int prevev=(int)m->h.prevev;
  u64 *G=m->A,*B=m->B, end=n+K; if(end>m->h.target) end=m->h.target; int halted=0;
  const u64 a1 = sib?1:2, c1k = sib?4:3, s1 = sib?2:4;
  while(n<end){
    if(__builtin_expect(ng+4>=m->capA,0)){ m->h.n1=ng; grow_(&m->A,&m->capA,ng+4); G=m->A; }
    if(__builtin_expect(nb+4>=m->capB,0)){ grow_(&m->B,&m->capB,nb+4); B=m->B; }
    u64 k=G[ng-1];
    if(__builtin_expect(k==0,0)){ halted=1; break; }          // also ng==0 (sentinel)
    u64 ng1=ng-1, b=B[nb-1], g=G[ng1-1];                       // b, g: 0 if the list is empty
    u64 hasb=nb>0, hasg=ng1>0;
    u64 c3=k==3, c1=k==1, c2=k==2, big=k>=4, cz=big&(b==0), ce=big&(b!=0), c12=c1|c2;
    u64 f=2+(k&1), j=(k-f)>>1;
    // left list: pop g (c1, c2); add to top (all but c3); push q values
    u64 base = ng1 - (c12&hasg);
    u64 touch = 1-c3;
    u64 add = SEL(c3,0, SEL(c1,a1, SEL(c2,1, SEL(cz,j,1))));
    u64 empty = base==0, idx = base-1+empty;
    u64 topv = SEL(empty,0,G[idx]) + add;
    u64 len = base + (touch&empty);
    u64 p1 = SEL(c1, g+b+c1k, SEL(c2, g+2, SEL(cz, f, k-2)));
    u64 p2 = SEL(c2, b+2, b+3);
    u64 q = SEL(c3,0, SEL(c1|cz,1,2));
    G[idx]=topv; G[len]=p1; G[len+1]=p2; ng=len+q;
    // right list: c3: top += 1, push 0; cz: pop b, top += j, push 0; c1, c2, ce: pop b
    u64 rbase = SEL(c3, nb, nb-hasb);
    u64 rt = c3|cz, rempty = rbase==0, ridx = rbase-1+rempty;
    u64 radd = SEL(c3,1,SEL(cz,j,0));
    u64 rtop = SEL(rempty,0,B[ridx]) + radd;
    u64 rlen = rbase + (rt&rempty);
    B[ridx]=rtop; B[rlen]=0; nb=rlen+rt;
    // steps
    u64 x = SEL(c12, g, k), A2 = SEL(c1, s1, 2), C = SEL(c1, 13, SEL(c2, 11, 11));
    u128 lin = (u128)A2*x + b + C;
    u128 quad = (u128)2*k*j - (u128)2*j*(j-1) + (u128)15*j;
    u64 m3 = (u64)0-c3, mz = (u64)0-cz; u128 M3 = ((u128)m3<<64)|m3, MZ = ((u128)mz<<64)|mz;
    u128 d = ((u128)4 & M3) | (lin & ~M3);
    d = (quad & MZ) | (d & ~MZ);
    u128 s_=steps+d; sh += s_<steps; steps=s_;
    vn += 1 + (u128)(SEL(cz, 2*j-1, 0));
    n++; low += ng<=1;
    int ev = (ng==1) & (B[nb-1]==0);
    if(__builtin_expect(ev && !prevev,0)){ u64 x=G[0]; if(2*(x+3)!=m->h.lastx+3){ u64 y=x+3; y>>=__builtin_ctzll(y); int dd = y==1? 1 : bitlen(y)-2; m->h.n=n; event(m,x,dd); } m->h.lastx=x; }
    prevev=ev;
  }
  m->h.n1=ng; m->h.n2=nb; m->h.n=n; m->h.low=low; m->h.steps_hi=sh; m->h.vn=vn; m->h.steps=steps; m->h.prevev=prevev;
  if(halted) m->h.halted=1; return halted;
}
// m2: up to K applications of G. returns 1 on halt.
static int run_g(M*m,u64 K){
  u64 nf=m->h.n1, nr=m->h.n2, b=m->h.b, n=m->h.n, sh=m->h.steps_hi; u128 steps=m->h.steps; int mode=(int)m->h.mode, prevev=(int)m->h.prevev;
  u64 *fs=m->A,*rest=m->B, end=n+K; if(end>m->h.target) end=m->h.target; int halted=0;
  while(n<end){
    if(nf+4>=m->capA){ grow_(&m->A,&m->capA,nf+4); fs=m->A; }
    if(nr+4>=m->capB){ grow_(&m->B,&m->capB,nr+4); rest=m->B; }
    if(mode==0){
      if(b==0){ halted=1; break; }
      // near miss: a pass at the right end (no rest) halts iff b = 2^k - 1; deficit = bitlen(b) - trailing ones
      int ev=(nr==0);
      if(ev && !prevev){ int to=__builtin_ctzll(~b); m->h.n=n; event(m,b,bitlen(b)-to); }
      prevev=ev;
      u64 c= nr? rest[--nr]:0; u64 j=(b-1)>>1; u64 b0=b-2*j;
      ADD((u128)2*b0*j + (u128)2*j*(j+1) + (u128)3*j);
      if(nf) fs[nf-1]+=j; else fs[nf++]=j;
      if(b&1){ fs[nf++]=2; b=c+j; ADD(3); } else { mode=1; b=c+j+3; ADD(10); }
    } else {
      prevev=0;
      if(!nf){ fs[nf++]=1; b++; mode=0; ADD(2); }
      else { u64 f=fs[--nf];
        if(f>=2){ rest[nr++]=b+1; b=f-2; ADD(f+1); }
        else if(f==1){ u64 h= nf? fs[--nf]:0; b=h+b+3; ADD(h+7); }
        else { if(nf) fs[nf-1]++; else fs[nf++]=1; b++; mode=0; ADD(2); }
      }
    }
    n++;
  }
  m->h.n1=nf; m->h.n2=nr; m->h.b=b; m->h.mode=mode; m->h.n=n; m->h.steps=steps; m->h.steps_hi=sh; m->h.prevev=prevev;
  if(halted) m->h.halted=1; return halted;
}
static int old_engine=0;   // BLK_OLD=1: the original branchy steps (for difftests)
static int runm(M*m,u64 K){ return m->h.mid==2? run_g(m,K) : old_engine? run_v(m,(int)m->h.mid,K) : run_v_bf(m,(int)m->h.mid,K); }
static u64 ones(M*m){ u64 t=m->h.mid==2? m->h.b:0; for(u64 i=0;i<m->h.n1;i++)t+=m->A[i]; for(u64 i=0;i<m->h.n2;i++)t+=m->B[i]; return t; }
static void init(M*m,int mid,u64 target){ memset(m,0,sizeof *m); m->h.magic=0xB10C5EED; m->h.mid=mid; m->h.target=target; m->h.best_def=~0ULL;
  grow(&m->A,&m->capA,16); grow(&m->B,&m->capB,16);
  if(mid<2){ m->h.n1=1; m->A[0]=1; m->h.steps=1; } else { m->h.b=3; m->h.mode=1; m->h.steps=8; } }
static void progline(FILE*f,M*m){
  if(m->h.mid<2){ fprintf(f,"macro-steps=%llu V-steps=",(unsigned long long)m->h.n); p128(f,m->h.vn); fprintf(f," machine-steps="); p128(f,m->h.steps);
    fprintf(f," ones=%llu left-blocks=%llu right-blocks=%llu top=%llu low=%llu\n",(unsigned long long)ones(m),(unsigned long long)m->h.n1,(unsigned long long)m->h.n2,(unsigned long long)(m->h.n1?m->A[m->h.n1-1]:0),(unsigned long long)m->h.low); }
  else { fprintf(f,"G-steps=%llu machine-steps=",(unsigned long long)m->h.n); p128(f,m->h.steps);
    fprintf(f," ones=%llu blocks=%llu mode=%c nf=%llu b=%llu\n",(unsigned long long)ones(m),(unsigned long long)(m->h.n1+m->h.n2+1),m->h.mode?'s':'e',(unsigned long long)m->h.n1,(unsigned long long)m->h.b); }
}
static char ckdir[4096];
static void path(char*out,const char*name){ snprintf(out,4200,"%s/%s",ckdir,name); }
static void wfile(const char*name,const void*data,size_t len){ char p[4300],t[4300]; path(p,name); snprintf(t,4300,"%s.tmp",p);
  FILE*f=fopen(t,"wb"); if(!f){perror(t);exit(2);} if(len&&fwrite(data,1,len,f)!=len){perror("write");exit(2);} fflush(f); fsync(fileno(f)); fclose(f); if(rename(t,p)){perror("rename");exit(2);} }
static void save_all(void){
  char nm[64];
  for(int i=0;i<3;i++){ M*m=&mm[i]; m->h.hash=fnv(m->B,m->h.n2,fnv(m->A,m->h.n1,1469598103934665603ULL)); if(m->h.maxones<ones(m)) m->h.maxones=ones(m);
    size_t len=sizeof(Hdr)+8*(m->h.n1+m->h.n2); char*buf=malloc(len); memcpy(buf,&m->h,sizeof(Hdr)); memcpy(buf+sizeof(Hdr),m->A,8*m->h.n1); memcpy(buf+sizeof(Hdr)+8*m->h.n1,m->B,8*m->h.n2);
    snprintf(nm,64,"m%d.bin",i); wfile(nm,buf,len); free(buf); }
  // human-readable summary
  char *s=malloc(1<<20); size_t o=0;
  o+=sprintf(s+o,"{\n");
  for(int i=0;i<3;i++){ M*m=&mm[i]; char st[60]; FILE*mf=fmemopen(st,60,"w"); p128(mf,m->h.steps); fclose(mf);
    o+=sprintf(s+o," \"%s\": {\"applications\": %llu, \"target\": %llu, \"halted\": %llu, \"machine_steps\": \"%s\", \"steps_hi\": %llu, \"ones\": %llu, \"lists\": [%llu, %llu], \"events\": %llu, \"closest\": {\"deficit\": %lld, \"at\": %llu, \"x\": %llu, \"bits\": %llu}, \"hist\": [",
      NAMES[i],(unsigned long long)m->h.n,(unsigned long long)m->h.target,(unsigned long long)m->h.halted,st,(unsigned long long)m->h.steps_hi,(unsigned long long)ones(m),(unsigned long long)m->h.n1,(unsigned long long)m->h.n2,(unsigned long long)m->h.events,
      m->h.best_def==~0ULL?-1LL:(long long)m->h.best_def,(unsigned long long)m->h.best_n,(unsigned long long)m->h.best_x,(unsigned long long)m->h.best_bits);
    int first=1; for(int a=0;a<NH;a++)for(int d=0;d<NH;d++) if(m->h.hist[a][d]){ o+=sprintf(s+o,"%s[%d,%d,%llu]",first?"":",",a,d,(unsigned long long)m->h.hist[a][d]); first=0; }
    o+=sprintf(s+o,"]}%s\n",i<2?",":""); }
  o+=sprintf(s+o,"}\n"); wfile("summary.json",s,o);
  o=0; for(int i=0;i<3;i++){ o+=sprintf(s+o,"%sm%d n=%.3g/%.0e d*=%lld",i?" | ":"",i,(double)mm[i].h.n,(double)mm[i].h.target,mm[i].h.best_def==~0ULL?-1LL:(long long)mm[i].h.best_def); if(mm[i].h.halted) o+=sprintf(s+o," HALT"); }
  o+=sprintf(s+o," h=%016llx\n",(unsigned long long)(mm[0].h.hash^mm[1].h.hash*3^mm[2].h.hash*7)); wfile("PROGRESS",s,o); free(s);
  wfile("COMMIT","1\n",2);
}
static int load_one(int i){ char nm[64],p[4300]; snprintf(nm,64,"m%d.bin",i); path(p,nm); FILE*f=fopen(p,"rb"); if(!f) return 0; M*m=&mm[i];
  if(fread(&m->h,sizeof(Hdr),1,f)!=1){fprintf(stderr,"short header %s\n",p);exit(3);} if(m->h.magic!=0xB10C5EED||m->h.mid!=(u64)i){fprintf(stderr,"bad header %s\n",p);exit(3);}
  m->A=NULL;m->B=NULL;m->capA=m->capB=0; grow(&m->A,&m->capA,m->h.n1+16); grow(&m->B,&m->capB,m->h.n2+16);
  if(fread(m->A,8,m->h.n1,f)!=m->h.n1||fread(m->B,8,m->h.n2,f)!=m->h.n2){fprintf(stderr,"short lists %s\n",p);exit(3);} fclose(f);
  if(fnv(m->B,m->h.n2,fnv(m->A,m->h.n1,1469598103934665603ULL))!=m->h.hash){fprintf(stderr,"hash mismatch %s\n",p);exit(3);}
  // invariants: blocks left of the head are >= 1 (m0/m1: README "never empty"; m2: f >= 0 allowed), rest blocks >= 1 for m2
  if(i<2){ for(u64 k=0;k<m->h.n1;k++) if(m->A[k]==0){fprintf(stderr,"empty left block in %s\n",p);exit(3);} }
  else { for(u64 k=0;k<m->h.n2;k++) if(m->B[k]==0){fprintf(stderr,"empty right block in %s\n",p);exit(3);} }
  return 1; }
static volatile sig_atomic_t stop=0; static void onterm(int s){(void)s;stop=1;}
int main(int argc,char**argv){
  old_engine = getenv("BLK_OLD") && atoi(getenv("BLK_OLD"));
  if(argc>=4&&!strcmp(argv[1],"plain")){ int mid=atoi(argv[2]); double N=atof(argv[3]); M*m=&mm[0]; init(m,mid,(u64)N); m->h.mid=mid; u64 next=10; int ph=0;
    m->h.target=(u64)N; while(m->h.n<m->h.target){ if(runm(m,next-m->h.n)) break; if(m->h.n==next){ progline(stdout,m); next= ph==0? next*2 : ph==1? next/2*5 : next*2; ph=(ph+1)%3; } }
    if(m->h.halted) printf("HALT at %llu\n",(unsigned long long)m->h.n);
    printf("final n=%llu lists=%llu,%llu hash=%016llx events=%llu low=%llu lastx=%llu best=%llu/%llu/%llu b=%llu mode=%llu prevev=%llu steps_hi=%llu steps=",(unsigned long long)m->h.n,(unsigned long long)m->h.n1,(unsigned long long)m->h.n2,
      (unsigned long long)fnv(m->B,m->h.n2,fnv(m->A,m->h.n1,1469598103934665603ULL)),(unsigned long long)m->h.events,(unsigned long long)m->h.low,(unsigned long long)m->h.lastx,
      (unsigned long long)m->h.best_def,(unsigned long long)m->h.best_n,(unsigned long long)m->h.best_x,(unsigned long long)m->h.b,(unsigned long long)m->h.mode,(unsigned long long)m->h.prevev,(unsigned long long)m->h.steps_hi);
    p128(stdout,m->h.steps); printf(" vn="); p128(stdout,m->h.vn); printf(" hist=%016llx\n",(unsigned long long)fnv(&m->h.hist[0][0],NH*NH,1)); return 0; }
  const char*e=getenv("LR_CKPT"); snprintf(ckdir,sizeof ckdir,"%s",e?e:"ck");
  if(argc>=2&&!strcmp(argv[1],"check")){ int c=0; for(int i=0;i<3;i++) c+=load_one(i); for(int i=0;i<3&&c;i++){ fprintf(stderr,"m%d ok n=%llu ones=%llu\n",i,(unsigned long long)mm[i].h.n,(unsigned long long)ones(&mm[i])); } return 0; }
  if(argc<5||strcmp(argv[1],"run")){ fprintf(stderr,"usage\n"); return 1; }
  if(!e){ char cmd[4200]; snprintf(cmd,sizeof cmd,"mkdir -p %s",ckdir); if(system(cmd)){} }
  signal(SIGTERM,onterm); signal(SIGINT,onterm);
  for(int i=0;i<3;i++){ if(!load_one(i)) init(&mm[i],i,(u64)atof(argv[2+i])); mm[i].h.target=(u64)atof(argv[2+i]); }
  time_t last=time(NULL);
  for(;;){
    int alldone=1;
    for(int i=0;i<3&&!stop;i++){ M*m=&mm[i]; if(m->h.halted||m->h.n>=m->h.target) continue; alldone=0;
      time_t t0=time(NULL);
      while(!stop && time(NULL)-t0<30){ if(runm(m,20000000)) break; if(m->h.n>=m->h.target) break; }
      if(m->h.halted){ save_all(); fprintf(stderr,"HALT %s at %llu\n",NAMES[i],(unsigned long long)m->h.n); }
    }
    if(stop){ save_all(); return 3; }
    if(time(NULL)-last>=240){ save_all(); last=time(NULL); }
    if(alldone){ save_all(); return 0; }
  }
}
