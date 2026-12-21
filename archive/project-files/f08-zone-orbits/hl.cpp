// Hashlife-style memoized evaluation of the F08 event cascade (lean/Cascade.lean).
// usage: hl STATE MAXLOG2 [memoLog2]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <cmath>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64;

// events: 0 none, 1 F, 2 P0, 3 P1
static inline int cellf(int &x, int e){
  if(e==0) return 0;
  if(e==1){ x^=1; return 0; }
  if(e==2) return x?3:1;
  int o = x?3:2; x^=1; return o;
}
// ---- generic hash-consed binary nodes
struct Tab {
  vector<u32> lo, hi; vector<u32> meta; // meta: level or len
  vector<u32> ht; u64 mask;
  Tab(int lg){ ht.assign(1ull<<lg, 0xffffffffu); mask=(1ull<<lg)-1; }
  u32 base=0;
  static inline u64 h(u32 a,u32 b){ u64 x=((u64)a<<32)|b; x*=0x9E3779B97F4A7C15ull; x^=x>>29; x*=0xBF58476D1CE4E5B9ull; x^=x>>32; return x; }
  u32 get(u32 a,u32 b,u32 m){
    u64 i=h(a,b)&mask;
    while(true){ u32 v=ht[i]; if(v==0xffffffffu) break; if(lo[v-base]==a&&hi[v-base]==b) return v; i=(i+1)&mask; }
    u32 id=base+lo.size(); lo.push_back(a); hi.push_back(b); meta.push_back(m); ht[i]=id;
    if(lo.size()*2 > ht.size()){ fprintf(stderr,"node table full\n"); exit(3);} return id;
  }
};
// stream nodes: ids <64 leaves (3 slots). level stored in meta.
Tab *S, *C;
u32 semp[4096]; // empty stream node per level
static inline int slev(u32 s){ return s<64?0:S->meta[s-64]; }
static inline bool sempty(u32 s){ return s==semp[slev(s)]; }
u32 sjoin(u32 a,u32 b){ int l=slev(a); if(a==semp[l]&&b==semp[l]) return semp[l+1]; return S->get(a,b,l+1); }
// cell nodes: ids 0,1 leaves; meta = len
static inline u32 clen(u32 c){ return c<2?1:C->meta[c-2]; }
static inline int clev(u32 c){ u32 n=clen(c); int l=0; while((1u<<l)<n) l++; return l; }
u32 cjoin(u32 a,u32 b){ return C->get(a,b,clen(a)+clen(b)); }
// memo
vector<u64> mk, mv; u64 mmask; u64 mcount=0;
static inline u64 mh(u64 k){ k*=0x9E3779B97F4A7C15ull; k^=k>>31; k*=0xBF58476D1CE4E5B9ull; k^=k>>29; return k; }
u64 calls=0;
// returns (newcells<<32)|outstream
u64 G(u32 b, u32 s){
  if(sempty(s)) return ((u64)b<<32)|s;
  if(b<2 && s<64){
    int x=b, o=0; for(int i=0;i<3;i++){ int e=(s>>(2*i))&3; o|=cellf(x,e)<<(2*i);} return ((u64)x<<32)|o;
  }
  u64 key=((u64)b<<32)|s; u64 i=mh(key)&mmask;
  while(mk[i]!=~0ull){ if(mk[i]==key) return mv[i]; i=(i+1)&mmask; }
  calls++;
  u64 r;
  int ls=slev(s);
  if(b<2 || (ls>0 && ls>=clev(b))){
    u32 s1=S->lo[s-64], s2=S->hi[s-64];
    u64 r1=G(b,s1); u64 r2=G((u32)(r1>>32), s2);
    r=(r2&0xffffffff00000000ull) | sjoin((u32)r1,(u32)r2);
  } else {
    u32 b1=C->lo[b-2], b2=C->hi[b-2];
    u64 r1=G(b1,s); u64 r2=G(b2,(u32)r1);
    r=((u64)cjoin((u32)(r1>>32),(u32)(r2>>32))<<32) | (u32)r2;
  }
  // re-probe (table might have changed? no rehash, but slot may be taken by recursion)
  i=mh(key)&mmask; while(mk[i]!=~0ull){ i=(i+1)&mmask; }
  mk[i]=key; mv[i]=r; mcount++;
  if(mcount*10 > (mmask+1)*7){ fprintf(stderr,"memo full\n"); exit(3);} 
  return r;
}
vector<int> Zv;
u32 build(int i,int n){ if(n==1) return Zv[i]; int h=1; while(h*2<n) h*=2; return cjoin(build(i,h), build(i+h,n-h)); }
void flat(u32 c, vector<int>&out){ if(c<2){out.push_back(c);return;} flat(C->lo[c-2],out); flat(C->hi[c-2],out); }
// first nonempty slot index of stream s (slot units), -1 if empty
long double sfirst(u32 s, int *ev){ if(sempty(s)) return -1; if(s<64){ for(int i=0;i<3;i++){int e=(s>>(2*i))&3; if(e){*ev=e; return i;}} }
  int l=slev(s); u32 a=S->lo[s-64]; if(!sempty(a)) return sfirst(a,ev); long double r=sfirst(S->hi[s-64],ev); return r+ 3.0L*powl(2,l-1); }

int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); unsigned long long t,n; long rl; if(fscanf(f,"%llu %llu %ld ",&t,&n,&rl)!=3){fprintf(stderr,"bad\n");return 2;}
  int ch; while((ch=fgetc(f))=='0'||ch=='1') Zv.push_back(ch-'0');
  int maxlog=atoi(argv[2]); int ml=argc>3?atoi(argv[3]):27;
  S=new Tab(ml); S->base=64; C=new Tab(ml-2); C->base=2;
  mk.assign(1ull<<ml, ~0ull); mv.assign(1ull<<ml,0); mmask=(1ull<<ml)-1;
  semp[0]=0; for(int l=1;l<4096;l++) semp[l]=S->get(semp[l-1],semp[l-1],l);
  int L=Zv.size(); u32 W=build(0,L);
  printf("word %d cells, n=%llu (n mod 3 = %llu)\n",L,n,n%3);
  int p=n%3; u32 I[4096]; int code=0; for(int i=0;i<3;i++){ int pat=((p+i)%3)!=2; code|=(pat?3:2)<<(2*i);} I[0]=code;
  for(int l=1;l<4096;l++) I[l]=sjoin(I[l-1],I[l-1]);
  // time in sweeps as log: we advance by chunks 3*2^k with k increasing
  long double T=0; // sweeps done (approx for big)
  vector<int> init=Zv;
  for(int k=0;k<=maxlog;k++){
    u64 r=G(W,I[k]); u32 O=(u32)r;
    if(!sempty(O)){ int ev=0; long double fi=sfirst(O,&ev);
      // locate exactly by bisection
      u32 Wc=W; int kk=k; long double base=T;
      while(kk>0){ u64 r1=G(Wc,I[kk-1]); if(!sempty((u32)r1)) { kk--; } else { Wc=(u32)(r1>>32); base+=3.0L*powl(2,kk-1); kk--; } }
      printf("EXIT event %s at sweep offset ~ %.6Le (log2 %.3Lf) in chunk k=%d; slot %Lf\n", ev==1?"F (HALT)":(ev==2?"P0 (reset)":"P1 (reset)"), T+fi, log2l(T+fi+1), k, fi);
      vector<int> w; flat(Wc,w); printf("word before:\n"); for(int x:w) putchar('0'+x); putchar('\n');
      return 0; }
    W=(u32)(r>>32); T+=3.0L*powl(2,k);
    vector<int> w; flat(W,w); int d=0; while(d<L && w[L-1-d]==init[L-1-d]) d++; 
    int fd=0; while(fd<L && w[fd]==init[fd]) fd++;
    printf("k=%d sweeps=2^%.2Lf memo=%llu snodes=%zu cnodes=%zu unchanged-tail=%d firstdiff=%d\n",k,log2l(T),(unsigned long long)mcount,S->lo.size(),C->lo.size(),d,fd); fflush(stdout);
  }
}
