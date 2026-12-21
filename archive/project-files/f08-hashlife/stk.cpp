// Stack-of-slices memo engine (hashlife-like) for 2-symbol TMs.
// Tape = Left node | window W (S cells) | Right node. Node = (parent outward node, slice of S cells).
// rule(side,node,q): head enters node at its inner edge in state q; result = node', q' on exit inward.
#include <bits/stdc++.h>
using namespace std;
typedef long double ld;
int NS; int TW[8][2], TM_[8][2], TN[8][2];
int S = 16; uint64_t SMASK;
const uint32_t UNK=0xFFFFFFFF, HALT=0xFFFFFFFE, NORET=0xFFFFFFFD, STALL=0xFFFFFFFC, INPROG=0xFFFFFFFB;
struct H128{ size_t operator()(unsigned __int128 k) const { uint64_t a=(uint64_t)k, b=(uint64_t)(k>>64); uint64_t x=a*0x9E3779B97F4A7C15ULL ^ (b+0x632BE59BD9B4E019ULL)*0xC2B2AE3D27D4EB4FULL; x^=x>>29; x*=0xBF58476D1CE4E5B9ULL; x^=x>>32; return x;} };
struct Side {
  vector<uint32_t> par; vector<uint64_t> sl;
  unordered_map<unsigned __int128, uint32_t, H128> h;
  vector<uint32_t> rn; vector<uint8_t> rq; vector<ld> rs;
  Side(){ par.push_back(0); sl.push_back(0); rn.assign(8,UNK); rq.assign(8,0); rs.assign(8,0); h.reserve(1<<20);}
  uint32_t mk(uint32_t p, uint64_t s){
    if(p==0 && s==0) return 0;
    unsigned __int128 k = ((unsigned __int128)p<<64)|s;
    auto it=h.find(k); if(it!=h.end()) return it->second;
    uint32_t id=par.size(); par.push_back(p); sl.push_back(s); h[k]=id;
    for(int i=0;i<8;i++){rn.push_back(UNK); rq.push_back(0); rs.push_back(0);}
    return id;
  }
} SD[2];
long long iterCap = 2000000000LL; long long totalIters=0; long long ruleCalls=0, ruleMiss=0;
ld haltSteps; int maxDepth=0; int depth=0;
struct Res{uint32_t n; int q; ld st;};
Res rule(int side, uint32_t id, int q){
  Side &D=SD[side];
  uint32_t key=id*8+q; ruleCalls++;
  if(D.rn[key]!=UNK && D.rn[key]!=INPROG) return {D.rn[key], D.rq[key], D.rs[key]};
  if(D.rn[key]==INPROG) return {NORET,0,0};
  ruleMiss++;
  D.rn[key]=INPROG; depth++; if(depth>maxDepth) maxDepth=depth;
  uint32_t p=D.par[id]; uint64_t s=D.sl[id]; int pos=0, st=q; ld steps=0;
  int inw = side==0 ? 1 : -1; // move value meaning inward
  Res out;
  // Brent
  uint32_t bp=p; uint64_t bs=s; int bpos=pos, bst=st; long long lam=1, pw=1;
  while(true){
    int b=(s>>pos)&1; int nx=TN[st][b];
    if(nx<0){ out={HALT,st,steps}; break; }
    if(TW[st][b]) s|=(1ULL<<pos); else s&=~(1ULL<<pos);
    steps+=1; int mv=TM_[st][b]; st=nx;
    if(mv==inw){ pos--; if(pos<0){ out={D.mk(p,s),st,steps}; break; } }
    else { pos++; if(pos==S){ Res r=rule(side,p,st); 
        if(r.n>=STALL && r.n!=INPROG){ out={r.n,r.q,steps+r.st}; break; }
        p=r.n; st=r.q; steps+=r.st; pos=S-1; } }
    if(++totalIters > iterCap){ out={STALL,0,steps}; break; }
    if(p==bp && s==bs && pos==bpos && st==bst){ out={NORET,0,steps}; break; }
    if(lam==pw){ bp=p;bs=s;bpos=pos;bst=st; pw*=2; lam=0;} lam++;
  }
  depth--;
  if(out.n==STALL){ D.rn[key]=UNK; return out; }
  D.rn[key]=out.n; D.rq[key]=out.q; D.rs[key]=out.st;
  return out;
}
int main(int argc,char**argv){
  string m=argv[1]; if(argc>2) S=atoi(argv[2]); if(argc>3) iterCap=atoll(argv[3]);
  long long topCap = argc>4? atoll(argv[4]) : 1000000000LL;
  SMASK = S==64? ~0ULL : ((1ULL<<S)-1);
  NS=(m.size()+1)/7;
  for(int s=0;s<NS;s++)for(int y=0;y<2;y++){const char*t=m.c_str()+7*s+3*y;
    if(t[2]=='-'||t[2]-'A'>=NS){TN[s][y]=-1;TW[s][y]=1;TM_[s][y]=1;continue;}
    TW[s][y]=t[0]-'0'; TM_[s][y]= t[1]=='R'?1:-1; TN[s][y]=t[2]-'A';}
  uint32_t L=0,R=0; uint64_t W=0; int pos=S/2, st=0; ld steps=0; long long top=0;
  auto rev=[&](uint64_t w){uint64_t r=0; for(int i=0;i<S;i++) if(w>>i&1) r|=1ULL<<(S-1-i); return r;};
  string why="topcap";
  while(top++<topCap){
    int b=(W>>pos)&1; int nx=TN[st][b];
    if(nx<0){ why="HALT"; break; }
    if(TW[st][b]) W|=1ULL<<pos; else W&=~(1ULL<<pos);
    steps+=1; int mv=TM_[st][b]; st=nx; pos+=mv;
    Res r; bool call=false;
    if(pos==S){ if(R==0){ L=SD[0].mk(L,rev(W)); W=0; pos=0; } else { r=rule(1,R,st); call=true; if(r.n<STALL){R=r.n; st=r.q; steps+=r.st; pos=S-1;} } }
    else if(pos<0){ if(L==0){ R=SD[1].mk(R,W); W=0; pos=S-1;} else { r=rule(0,L,st); call=true; if(r.n<STALL){L=r.n; st=r.q; steps+=r.st; pos=0;} } }
    if(call && r.n>=STALL && r.n!=INPROG){ steps+=r.st; why= r.n==HALT?"HALT": r.n==NORET?"NORET":"STALL"; break; }
  }
  printf("%s %s S=%d steps=%.6Le log10=%.3Lf top=%lld nodesL=%zu nodesR=%zu ruleCalls=%lld miss=%lld iters=%lld maxDepth=%d\n",
    m.c_str(), why.c_str(), S, steps, steps>0?log10l(steps):0, top, SD[0].par.size(), SD[1].par.size(), ruleCalls, ruleMiss, totalIters, maxDepth);
}
