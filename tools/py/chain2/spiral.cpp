// spiral: two-sided nested-region (spiral hashlife) simulator, experiment.
// Used on 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC at 2.1848e525 (12 Dec 2026): exact, but no speed-up there.
// usage: spiral STATE.txt CENTRE(99999 = head) LEVELS verify|grow [PATTERN]   (STATE.txt in chain2x-state format)
// Region R_0 = centre cell c; R_n = R_{n-1} plus one cell x_n on side s_n (pattern string, repeated).
// oracle(node of R_n, entry side, state) = run until head leaves R_n; memoised.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cmath>
#include <vector>
#include <string>
#include <unordered_map>
#include <pthread.h>
#include <sys/time.h>
typedef uint64_t u64;
static int W[6][2]={{1,1},{1,1},{1,0},{1,0},{0,1},{0,0}}, Mv[6][2]={{1,-1},{-1,1},{-1,-1},{-1,1},{1,1},{0,1}}, Nq[6][2]={{1,2},{0,3},{0,0},{3,4},{5,1},{-1,2}};
// side: 0 = left, 1 = right; move -1 -> left (0), +1 -> right (1)
static std::string pat = "LRR";
static int side_of(long n){ return pat[(n-1)%pat.size()]=='R'; }   // n >= 1
static long xpos(long n, long c){ long cnt=0; for(long i=1;i<=n;i++) if(side_of(i)==side_of(n)) cnt++; return side_of(n)? c+cnt : c-cnt; }
struct Node { u64 sub; int n; int bit; };
static std::vector<Node> nodes; static std::unordered_map<u64,u64> nidx;   // key: sub*... hashed
static u64 mk(int n, u64 sub, int bit){ u64 key = (sub<<1|bit) ^ ((u64)n<<48); // n<32768, sub<2^47
  key = (sub<<16 | (u64)n)<<1 | bit;
  auto it=nidx.find(key); if(it!=nidx.end()) return it->second; u64 id=nodes.size(); nodes.push_back({sub,n,bit}); nidx.emplace(key,id); return id; }
struct Res { u64 node; double steps; int exit; int q; int halt; };
static std::unordered_map<u64,Res> memo;
static long ncalls=0, nmiss=0;
static double tot_steps=0;
static Res oracle(u64 node, int e, int q);
// run level-n loop starting either on x (onx=1) or in sub entering from e
static Res loop(int n, u64 sub, int bit, int onx, int e, int q){
  int s = side_of(n); double steps=0;
  for(;;){
    if(onx){ int r=bit; int nq=Nq[q][r]; if(nq<0) return {mk(n,sub,bit),steps,-1,q,1};
      bit=W[q][r]; int d=Mv[q][r]>0; q=nq; steps+=1;
      if(d==s) return {mk(n,sub,bit),steps,s,q,0};
      onx=0; e=s; }
    else { Res r = oracle(sub,e,q); steps+=r.steps; sub=r.node; q=r.q;
      if(r.halt) return {mk(n,sub,bit),steps,-1,q,1};
      if(r.exit==s) onx=1; else return {mk(n,sub,bit),steps,r.exit,q,0}; }
  }
}
static Res oracle(u64 node, int e, int q){
  ncalls++;
  Node N = nodes[node];
  if(N.n==0){ int r=N.bit; int nq=Nq[q][r]; if(nq<0) return {node,0,-1,q,1};
    return {mk(0,0,W[q][r]), 1, Mv[q][r]>0, nq, 0}; }
  u64 key = node<<4 | (u64)e<<3 | q;
  auto it=memo.find(key); if(it!=memo.end()) return it->second;
  nmiss++;
  int n=N.n; u64 sub=N.sub; int bit=N.bit;
  Res r = loop(n, sub, bit, e==side_of(n), e, q);
  memo.emplace(key,r); return r;
}
// start: head on centre cell inside R_n
static Res start(u64 node, int q){
  Node N=nodes[node];
  if(N.n==0) return oracle(node,0,q);
  Res r = start(N.sub,q); if(r.halt) return {mk(N.n,r.node,N.bit),r.steps,-1,r.q,1};
  int s=side_of(N.n);
  if(r.exit!=s) return {mk(N.n,r.node,N.bit),r.steps,r.exit,r.q,0};
  Res r2 = loop(N.n, r.node, N.bit, 1, s, r.q); r2.steps+=r.steps; return r2;
}
static double now(){ struct timeval tv; gettimeofday(&tv,0); return tv.tv_sec+tv.tv_usec*1e-6; }
static unsigned char* TP; static const long OFF=200000;
struct Args { int argc; char** argv; };
static void* mainf(void* p){
  Args* a=(Args*)p; int argc=a->argc; char** argv=a->argv;
  // usage: spiral state.txt c NLEV mode [pat]
  const char* sf=argv[1]; long c=atol(argv[2]); long NL=atol(argv[3]); const char* mode=argv[4]; if(argc>5) pat=argv[5];
  TP=(unsigned char*)calloc(2*OFF,1);
  FILE*f=fopen(sf,"r"); static char line[1<<22]; long h=0; int q=0;
  while(fgets(line,sizeof line,f)){
    if(!strncmp(line,"h ",2)) h=atol(line+2); else if(!strncmp(line,"q ",2)) q=atoi(line+2);
    else if(!strncmp(line,"tape ",5)){ char*p=line+5; long n=strtol(p,&p,10); for(long i=0;i<n;i++){long x=strtol(p,&p,10); TP[x+OFF]=1;} } }
  fclose(f);
  if(c==99999) c=h;
  if(h!=c){ fprintf(stderr,"head %ld != centre %ld\n",h,c); }
  // positions of x_n
  std::vector<long> X(NL+1); X[0]=c; long lc=0, rc=0;
  for(long n=1;n<=NL;n++){ if(side_of(n)) X[n]=c+(++rc); else X[n]=c-(++lc); }
  nodes.reserve(1<<20);
  u64 nd = mk(0,0,TP[c+OFF]);
  for(long n=1;n<=NL;n++) nd=mk(n,nd,TP[X[n]+OFF]);
  printf("region [%ld,%ld] levels %ld\n", c-lc, c+rc, NL); fflush(stdout);
  if(!strcmp(mode,"verify")){
    double t0=now(); Res r=start(nd,q);
    printf("spiral: steps=%.0f exit=%d q=%d halt=%d (%.2fs) memo=%zu nodes=%zu\n", r.steps, r.exit, r.q, r.halt, now()-t0, memo.size(), nodes.size());
    // decode tape
    std::vector<int> out(NL+1); u64 x=r.node; for(long n=NL;n>=0;n--){ out[n]=nodes[x].bit; x=nodes[x].sub; }
    // direct
    long hh=c; int qq=q; double st=0; long lo=c-lc, hi=c+rc; t0=now();
    while(hh>=lo && hh<=hi){ int rr=TP[hh+OFF]; int nq=Nq[qq][rr]; if(nq<0){printf("direct halt\n");break;} TP[hh+OFF]=W[qq][rr]; hh+=Mv[qq][rr]; qq=nq; st+=1; }
    int bad=0; for(long n=0;n<=NL;n++) if(out[n]!=TP[X[n]+OFF]) bad++;
    printf("direct: steps=%.0f exit=%d q=%d (%.2fs) cell mismatches=%d\n", st, hh>hi, qq, now()-t0, bad);
    return 0;
  }
  // grow mode: repeatedly run top level; when the head exits, add levels (blank cells) on that side
  double t0=now(); Res r=start(nd,q); double total=r.steps; long n=NL; long lastrep=0;
  printf("first exit after %.4e steps side %d (%.1fs) memo=%zu nodes=%zu\n", total, r.exit, now()-t0, memo.size(), nodes.size()); fflush(stdout);
  while(!r.halt){
    int s=r.exit; nd=r.node; q=r.q;
    // add levels until extra cell on side s
    do { n++; nd = mk(n, nd, 0); } while(side_of(n)!=s);
    Res r2 = loop(n, nodes[nd].sub, 0, 1, s, q); total += r2.steps; r=r2;
    if(now()-t0 > lastrep+10){ lastrep=(long)(now()-t0); printf("[%lds] levels=%ld log10(steps)=%.3f memo=%zu nodes=%zu calls=%ld miss=%ld\n", lastrep, n, log10(total), memo.size(), nodes.size(), ncalls, nmiss); fflush(stdout); }
    if(now()-t0 > atof(getenv("TLIM")?getenv("TLIM"):"60")) break;
    if(memo.size()>(size_t)atof(getenv("MEMCAP")?getenv("MEMCAP"):"5e7")) { printf("memcap\n"); break; }
  }
  printf("end: levels=%ld log10(steps)=%.3f halt=%d memo=%zu nodes=%zu\n", n, log10(total), r.halt, memo.size(), nodes.size());
  return 0;
}
int main(int argc,char**argv){ pthread_attr_t at; pthread_attr_init(&at); pthread_attr_setstacksize(&at,(size_t)4<<30);
  Args a{argc,argv}; pthread_t th; pthread_create(&th,&at,mainf,&a); pthread_join(th,0); }
