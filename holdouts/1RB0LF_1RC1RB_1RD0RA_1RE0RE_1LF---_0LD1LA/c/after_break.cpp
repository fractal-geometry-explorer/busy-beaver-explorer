// after_break.cpp: what 1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA does after the break at which its partner
// 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF ("P") halts.  Raw tapes, one byte a cell, no acceleration.
//   after_break CK PASSES [SAVEPREFIX]
// CK is P's failing list state (the checkpoint of list step 245,194,932 written by the partner's c/jump.cpp).  The
// program runs P from the tape of that state to its halt (D on a 1), and from there side by side
//   (1) this machine from the break configuration, and
//   (2) P in state E on the break tape with the two cells at the head changed from 1 0 to 0 1 (the configuration this
//       machine is tied to two steps after the break: lean/AfterBreak.lean, after_break_one),
// one pass at a time (a pass ends when A reads 0 within 6 cells of the left end), and compares the two
// configurations there.  P's right turns (A reading 1 1) are read as list states (T or T2); the first four are saved
// as SAVEPREFIX0.bin .. in the checkpoint format of the partner's c/jump.cpp (list step counter 0).
// Needs about 1 GB of memory.  Build: g++ -O3 -o after_break after_break.cpp
#include "../../1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/c/lit.h"
using namespace std;
static const char*P="1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF";
static const char*TW="1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA";
typedef vector<uint8_t> V;
struct Mach{ V t; size_t h,lo,hi; int s; long long n; };
static uint64_t hsh(const Mach&m){ uint64_t x=1469598103934665603ULL; for(size_t i=m.lo;i<=m.hi;i++){ x^=m.t[i]; x*=1099511628211ULL; } return x; }
static bool parseT(const Mach&m,lit::AS&a,std::string&why); static void save(const char*fn,const lit::AS&a); static const char*g_save=0; static int g_nsave=0;
struct Pass{ int halt=0; long nturn=0; long first=0,last=0; int st=0; };
// run one pass: until the direction changes from L to R more than 1e8 cells left of h0 (stops before that R move), or halt
static Pass runPass(Mach&m,const char*T,size_t h0,int&dir){ Pass p; for(;;){ int c=m.t[m.h]; const char*q=T+m.s*7+c*3; if(q[0]=='-'){ p.halt=1; p.st=m.s; return p; } int d=q[1]=='R'?1:-1;
    if(dir==1&&d==-1){ long hp=(long)m.h-(long)h0; if(!p.nturn) p.first=hp; p.last=hp; p.nturn++;
      if(getenv("SHOW")&&T[5]=='E'){ printf("   turn at %+5ld in %c: ",hp,'A'+m.s); for(long x=-170;x<=20;x++){ size_t i=h0+x; if(i==m.h) printf("[%d]",(int)m.t[i]); else printf("%d",(int)m.t[i]); } printf("\n"); }
      if(T[5]=='E'&&m.s==0&&c==1){ lit::AS b; std::string why; if(parseT(m,b,why)){ printf("   turn at %+ld after %lld steps is the list state %s: |w| %zu |O| %zu p %d |s| %zu r %d\n",hp,m.n,b.kind?"T2":"T",b.w.size(),b.O.size(),(int)b.p,b.s.size(),(int)b.r);
          if(g_save&&g_nsave<4){ char fn[300]; snprintf(fn,300,"%s%d.bin",g_save,g_nsave++); save(fn,b); printf("   saved %s\n",fn); } }
        else printf("   turn at %+ld after %lld steps: not T: %s\n",hp,m.n,why.c_str()); fflush(stdout); } }
    bool leftTurn = m.s==0&&c==0&&m.h<=m.lo+6;   // A reads 0 at the left end: the right sweep starts in B
    m.t[m.h]=q[0]-'0'; m.h+=d; m.s=q[2]-'A'; m.n++; dir=d; if(m.h<m.lo)m.lo=m.h; if(m.h>m.hi)m.hi=m.h; if(leftTurn) return p; } }
static bool parseT(const Mach&m,lit::AS&a,string&why){ a=lit::AS(); a.kind=0; size_t h=m.h; const V&t=m.t;
  size_t lo=m.lo; while(lo<h && !t[lo]) lo++;            // leftmost 1
  size_t j=h; lit::L*cur=&a.w;
  while(j>=lo+2){ if(!t[j-2]){ if(a.kind==0 && t[j-1]){ a.kind=1; cur=&a.O; j-=1; continue; }      // the lone 1 of a crossing
      char b[120]; snprintf(b,120,"second defect: letter %zu of the far part (%zu cells from the left end)",cur->size(),j-2-lo); why=b; return false; }
    cur->push_back(!t[j-1]); j-=2; }
  if(j==lo+1){ a.p=true; } else a.p=false;
  if(!(t[h]==1&&t[h+1]==1)){ why="no 1 1 at the head"; return false; }
  size_t hi=m.hi; while(hi>h && !t[hi]) hi--; size_t k=h+2; while(k+1<=hi){ if(!t[k+1]){ why="frozen letter with 0 far cell"; return false; } a.s.push_back(!t[k]); k+=2; }
  a.r=(k==hi); return true; }
static void save(const char*fn,const lit::AS&a){ FILE*f=fopen(fn,"wb"); long long c[9]={0}; int hd[4]={a.kind,a.p,a.r,0}; fwrite(c,8,9,f); fwrite(hd,4,4,f);
  auto wr=[&](const lit::L&v){ uint64_t n=v.size(); fwrite(&n,8,1,f); vector<uint64_t> w((n+63)/64,0); for(uint64_t i=0;i<n;i++) if(v[n-1-i]) w[i>>6]|=1ULL<<(i&63); if(!w.empty()) fwrite(w.data(),8,w.size(),f); };
  wr(a.w); wr(a.O); wr(a.s); fclose(f); }
int main(int argc,char**argv){ lit::AS a; long long ls; if(!lit::loadState(argv[1],a,ls)) return 2; int NT=atoi(argv[2]);
  lit::L Lt,Rt; lit::cfg(a,Lt,Rt); size_t ML=(size_t)1<<26, MR=(size_t)1<<26; size_t SZ=ML+Lt.size()+Rt.size()+MR; Mach m; m.t.assign(SZ,0); m.h=ML+Lt.size();
  for(size_t i=0;i<Lt.size();i++) m.t[m.h-1-i]=Lt[i]; for(size_t i=0;i<Rt.size();i++) m.t[m.h+i]=Rt[i]; m.lo=m.h-Lt.size(); m.hi=m.h+Rt.size(); m.s=0; m.n=0; size_t h0=m.h;
  { lit::L().swap(Lt); a=lit::AS(); }
  for(;;){ int c=m.t[m.h]; const char*q=P+m.s*7+c*3; if(q[0]=='-') break; m.t[m.h]=q[0]-'0'; if(q[1]=='R') m.h++; else m.h--; m.s=q[2]-'A'; m.n++; if(m.h<m.lo)m.lo=m.h; if(m.h>m.hi)m.hi=m.h; }
  printf("P halts after %lld steps, state %c, head %+ld\n",m.n,'A'+m.s,(long)m.h-(long)h0); fflush(stdout);
  Mach tw=m; tw.n=0; m.n=0;
  // the partner configuration the twin is tied to two steps after the break (Sim.same, F with E): the break tape with
  // the cell under the head 0 and the next cell 1 (it must be 0 before), P in state E on the first of them
  if(m.t[m.h+1]!=0){ puts("cell right of the break is 1: the twin halts at once"); return 0; }
  m.t[m.h]=0; m.t[m.h+1]=1; m.s=4; if(m.h+1>m.hi) m.hi=m.h+1;
  int d1=0,d2=0; if(argc>3) g_save=argv[3];
  for(int k=1;k<=NT;k++){ Pass a=runPass(m,P,h0,d1), b=runPass(tw,TW,h0,d2);
    bool same = m.h==tw.h && m.s==tw.s && m.lo==tw.lo && m.hi==tw.hi && hsh(m)==hsh(tw);
    printf("pass %d: P %s steps %lld right turns %ld (head %+ld .. %+ld) | twin %s steps %lld right turns %ld (head %+ld .. %+ld) | at the left turn: %s, left end %ld\n",k,
      a.halt?"HALT":"ok",m.n,a.nturn,a.first,a.last,b.halt?"HALT":"ok",tw.n,b.nturn,b.first,b.last,same?"IDENTICAL configuration":"differ",(long)m.lo-(long)h0);
    fflush(stdout); if(a.halt||b.halt) break; }
  return 0; }
