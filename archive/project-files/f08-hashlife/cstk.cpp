// cstk: slice-stack memo engine ("hashlife along the tape") with parametric crystal walls and content-defined slices.
// Tape = [Left stack] [window W] [Right stack]. Stack node: SLICE(parent, len<=64 bits; bit 0 = innermost cell),
// WALL(phase), or BLANK (node 0 = zeros forever). WALL phase (in,u,out): cells inner->outer are in . u^c . out . 0^inf,
// c abstract (kept at top level). rule(side,node,q): head enters node at its inner edge in state q and runs until it
// leaves inward: node', q', steps = A + B*c, c += D, valid for c_entry >= cmin.
#include <bits/stdc++.h>
#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
using namespace std;
typedef double ld;
int NS; int TW[8][2], TMV[8][2], TN[8][2];
const int NSM=6;
const uint32_t UNK=0xFFFFFFFF, HALT=0xFFFFFFFE, NORET=0xFFFFFFFD, STALL=0xFFFFFFFC, INPROG=0xFFFFFFFB, FAIL=0xFFFFFFFA;
struct Res{uint32_t n; uint8_t q; double A,B,D; long long cmin;};
struct WallPh{ string in,u,out; };
static inline uint64_t mix(uint64_t x){ x^=x>>31; x*=0x7fb5d329728ea185ULL; x^=x>>27; x*=0x81dadef4bc2dd44dULL; x^=x>>33; return x; }
struct Key{ uint32_t p; uint8_t len; uint64_t s; bool operator==(const Key&o)const{return p==o.p&&len==o.len&&s==o.s;} };
struct KH{ size_t operator()(const Key&k)const{ return mix(k.s ^ mix(((uint64_t)k.p<<8)|k.len)); } };
struct Side {
  vector<uint32_t> par; vector<uint64_t> sl; vector<uint8_t> kind, len;
  unordered_map<Key,uint32_t,KH> h;
  vector<Res> memo;
  vector<WallPh> walls; unordered_map<string,uint32_t> wh;
  bool blank=true;
  void reset(){ par.clear(); sl.clear(); kind.clear(); len.clear(); h.clear(); memo.clear(); walls.clear(); wh.clear();
    par.push_back(0); sl.push_back(0); kind.push_back(0); len.push_back(0); memo.resize(NSM, Res{UNK,0,0,0,0,0}); }
  Side(){ reset(); h.reserve(1<<16); }
  uint32_t newnode(uint32_t p, uint64_t s, int k, int l){ uint32_t id=par.size(); par.push_back(p); sl.push_back(s); kind.push_back(k); len.push_back(l); memo.resize(memo.size()+NSM, Res{UNK,0,0,0,0,0}); return id; }
  uint32_t mk(uint32_t p, uint64_t s, int l){
    if(blank && p==0 && s==0) return 0;   // zeros on blank: canonical
    Key k{p,(uint8_t)l,s}; auto it=h.find(k); if(it!=h.end()) return it->second;
    uint32_t id=newnode(p,s,0,l); h[k]=id; return id;
  }
  uint32_t mkwall(const string&in,const string&u,const string&out){
    string key=in+"|"+u+"|"+out; auto it=wh.find(key);
    if(it!=wh.end()) return it->second;
    uint32_t wid=walls.size(); walls.push_back({in,u,out});
    uint32_t id=newnode(0,wid,1,0); wh[key]=id; return id;
  }
} SD[2];
long long iterCap = 2000000000LL; long long totalIters=0, ruleCalls=0, ruleMiss=0, wallMiss=0;
int depth=0, maxDepth=0; string failWhy; int BLANKLEN=16;
int outwardMove(int side,int mv){ return side==0 ? (mv==-1) : (mv==1); }
int crossBlock(int side, string &u, int &s, long long &t, bool fromInner){
  int p=u.size(); int pos= fromInner?0:p-1; t=0;
  for(int it=0; it<100000; it++){
    int b=u[pos]-'0'; int nx=TN[s][b]; if(nx<0) return -1;
    u[pos]='0'+TW[s][b]; int mv=TMV[s][b]; s=nx; t++;
    if(outwardMove(side,mv)) pos++; else pos--;
    if(pos>=p) return fromInner?1:0;
    if(pos<0) return fromInner?0:1;
  }
  return -2;
}
Res wallRule(int side, uint32_t id, int q){
  Side &D=SD[side]; WallPh w=D.walls[D.sl[id]];
  wallMiss++;
  string in=w.in, u=w.u, out=w.out; long long cnt=0; long long cmin=0; ld A=0,B=0;
  int reg=0, pos=0, st=q; long long guard=0; int rots=0;
  while(true){
    if(++guard>10000000){ failWhy="wall guard"; return {STALL,0,0,0,0,0}; }
    if(reg==0){
      if(pos<0) break;
      if(pos>=(int)in.size()){
        string u2=u; int s2=st; long long t; int r=crossBlock(side,u2,s2,t,true); if(getenv("DBG")) fprintf(stderr,"in-cross u=%s st=%d r=%d u2=%s s2=%d in=%s out=%s\n",u.c_str(),st,r,u2.c_str(),s2,in.c_str(),out.c_str());
        if(r==1 && s2==st){ u=u2; A+=(ld)t*cnt; B+=t; reg=2; pos=0; continue; }
        if(r==-1||r==-2){ failWhy="halt/loop inside block"; return {STALL,0,0,0,0,0}; }
        if(++rots>4*(int)u.size()){ failWhy="rotations"; return {STALL,0,0,0,0,0}; }
        { char y=u[0]; string b=u.substr(1); in+=y; u=b+y; cnt--; cmin=max(cmin,-cnt); out=b+out; pos=in.size()-1; }
        continue;
      }
      int b=in[pos]-'0'; int nx=TN[st][b]; if(nx<0) return {HALT,(uint8_t)st,A+1,B,0,cmin};
      in[pos]='0'+TW[st][b]; int mv=TMV[st][b]; st=nx; A+=1;
      if(outwardMove(side,mv)) pos++; else pos--;
    } else {
      if(pos<0){
        string u2=u; int s2=st; long long t; int r=crossBlock(side,u2,s2,t,false); if(getenv("DBG")) fprintf(stderr,"out-cross u=%s st=%d r=%d u2=%s s2=%d in=%s out=%s\n",u.c_str(),st,r,u2.c_str(),s2,in.c_str(),out.c_str());
        if(r==1 && s2==st){ u=u2; A+=(ld)t*cnt; B+=t; reg=0; pos=in.size()-1; continue; }
        if(r==-1||r==-2){ failWhy="halt/loop inside block"; return {STALL,0,0,0,0,0}; }
        if(++rots>4*(int)u.size()){ failWhy="rotations"; return {STALL,0,0,0,0,0}; }
        { char x=u.back(); string a=u.substr(0,u.size()-1); in+=a; u=string(1,x)+a; cnt--; cmin=max(cmin,-cnt); out=string(1,x)+out; pos=0; }
        continue;
      }
      if(pos>=(int)out.size()) out+='0';
      if(out.size()>100000){ failWhy="wall out grows"; return {STALL,0,A,B,0,cmin}; }
      int b=out[pos]-'0'; int nx=TN[st][b]; if(nx<0) return {HALT,(uint8_t)st,A+1,B,0,cmin};
      out[pos]='0'+TW[st][b]; int mv=TMV[st][b]; st=nx; A+=1;
      if(outwardMove(side,mv)) pos++; else pos--;
    }
  }
  int p=u.size();
  while(true){
    while((int)in.size()>=p && in.compare(in.size()-p,p,u)==0){ in.resize(in.size()-p); cnt++; }
    if(!in.empty() && in.back()==u.back()){ char z=u.back(); out=string(1,z)+out; u=string(1,z)+u.substr(0,p-1); in.pop_back(); continue; }
    break;
  }
  while((int)out.size()>=p && out.compare(0,p,u)==0){ out=out.substr(p); cnt++; }
  while(!out.empty() && out.back()=='0') out.pop_back();
  uint32_t nid=D.mkwall(in,u,out);
  return {nid,(uint8_t)st,A,B,(ld)cnt,cmin};
}
Res rule(int side, uint32_t id, int q){
  Side &D=SD[side];
  size_t key=(size_t)id*NSM+q; ruleCalls++;
  if(D.memo[key].n==INPROG) return {NORET,0,0,0,0,0};
  if(D.memo[key].n!=UNK) return D.memo[key];
  ruleMiss++;
  Res out;
  if(D.kind[id]==1){ out=wallRule(side,id,q); if(out.n!=STALL) D.memo[key]=out; return out; }
  D.memo[key].n=INPROG; depth++; if(depth>maxDepth) maxDepth=depth;
  uint32_t p=D.par[id]; uint64_t s=D.sl[id]; int L= id==0? BLANKLEN : D.len[id]; int pos=0, st=q; ld A=0,B=0,Dc=0; long long cmin=0;
  int inw = side==0 ? 1 : -1;
  uint32_t bp=p; uint64_t bs=s; int bpos=pos, bst=st; ld bD=0; long long lam=1, pw=1;
  while(true){
    int b=(s>>pos)&1; int nx=TN[st][b];
    if(nx<0){ out={HALT,(uint8_t)st,A+1,B,Dc,cmin}; break; }
    if(TW[st][b]) s|=(1ULL<<pos); else s&=~(1ULL<<pos);
    A+=1; int mv=TMV[st][b]; st=nx;
    if(mv==inw){ pos--; if(pos<0){ out={D.mk(p,s,L),(uint8_t)st,A,B,Dc,cmin}; break; } }
    else { pos++; if(pos==L){ Res r=rule(side,p,st);
        if(r.n>=FAIL && r.n!=INPROG){ out=r; out.A=A+r.A+r.B*Dc; out.B=B+r.B; break; }
        cmin=max(cmin, r.cmin-(long long)Dc); A+=r.A+r.B*Dc; B+=r.B; Dc+=r.D;
        p=r.n; st=r.q; pos=L-1; } }
    if(++totalIters > iterCap){ out={STALL,0,A,B,Dc,cmin}; failWhy="iterCap"; break; }
    if(p==bp && s==bs && pos==bpos && st==bst){ if(Dc>=bD){ out={NORET,0,A,B,Dc,cmin}; } else { out={STALL,0,A,B,Dc,cmin}; failWhy="shrinking cycle"; } break; }
    if(lam==pw){ bp=p;bs=s;bpos=pos;bst=st;bD=Dc; pw*=2; lam=0;} lam++;
  }
  depth--;
  if(out.n==STALL){ D.memo[key].n=UNK; return out; }
  D.memo[key]=out;
  return out;
}
// ---------- chunking
string SEP=""; int MN=8, MX=32, FIX=16;   // SEP empty: fixed size FIX
// split absolute-order cells into chunks; if fromLeft, the leftover partial chunk is at the right end, else at the left
vector<string> chunk(const string& cells, bool fromLeft){
  vector<string> out; int n=cells.size();
  if(SEP.empty()){
    if(fromLeft){ for(int i=0;i<n;i+=FIX) out.push_back(cells.substr(i,min(FIX,n-i))); }
    else { int r=n%FIX; if(r) out.push_back(cells.substr(0,r)); for(int i=r;i<n;i+=FIX) out.push_back(cells.substr(i,FIX)); }
    return out;
  }
  vector<int> cuts; cuts.push_back(0);
  for(int i=SEP.size(); i<=n; i++) if(cells.compare(i-SEP.size(),SEP.size(),SEP)==0) cuts.push_back(i);
  cuts.push_back(n);
  vector<string> raw; for(size_t k=0;k+1<cuts.size();k++) if(cuts[k+1]>cuts[k]) raw.push_back(cells.substr(cuts[k],cuts[k+1]-cuts[k]));
  // merge short, split long
  string cur;
  for(auto &c: raw){ cur+=c; while((int)cur.size()>MX){ out.push_back(cur.substr(0,MX)); cur=cur.substr(MX);} if((int)cur.size()>=MN){ out.push_back(cur); cur.clear(); } }
  if(!cur.empty()){ if(!out.empty() && (int)(out.back().size()+cur.size())<=64) out.back()+=cur; else out.push_back(cur); }
  return out;
}
uint64_t packInner(const string& c, int side){ // bit0 = innermost; for left side innermost = rightmost cell
  uint64_t s=0; int n=c.size(); for(int j=0;j<n;j++){ int cellIdx = side==0 ? n-1-j : j; if(c[cellIdx]=='1') s|=1ULL<<j; } return s; }
string unpack(uint64_t s,int n,int side){ string c(n,'0'); for(int j=0;j<n;j++) if(s>>j&1){ int idx= side==0? n-1-j : j; c[idx]='1'; } return c; }
// build a stack over base from absolute cells region (for left side: cells left of window, base at far left)
uint32_t buildStack(int side, uint32_t base, const string& cells){
  vector<string> ch = chunk(cells, side==0); // for left side, chunk from the base (left)
  uint32_t cur=base;
  if(side==0){ for(size_t k=0;k<ch.size();k++) cur=SD[0].mk(cur,packInner(ch[k],0),ch[k].size()); }
  else { for(int k=(int)ch.size()-1;k>=0;k--) cur=SD[1].mk(cur,packInner(ch[k],1),ch[k].size()); }
  return cur;
}
// materialize stack cells (absolute order) down to the base; returns base id
string materialize(int side, uint32_t id, uint32_t &base){
  vector<string> parts; while(id!=0 && SD[side].kind[id]==0){ parts.push_back(unpack(SD[side].sl[id],SD[side].len[id],side)); id=SD[side].par[id]; }
  base=id; string out;
  if(side==0){ for(int k=parts.size()-1;k>=0;k--) out+=parts[k]; } else { for(auto&p:parts) out+=p; }
  return out;
}
int WMAX=64;
int main(int argc,char**argv){
  if(argc<2){fprintf(stderr,"usage: cstk TM T0 wallside(L/R/N) period sep(or fixN) mn mx iterCap topCap\n");return 1;}
  string m=argv[1]; long long T0= argc>2? atoll(argv[2]) : 0;
  char wside= argc>3? argv[3][0] : 'N';
  int per = argc>4? atoi(argv[4]) : 7;
  string sp = argc>5? argv[5] : "fix16";
  if(sp.rfind("fix",0)==0){ SEP=""; FIX=atoi(sp.c_str()+3); } else SEP=sp;
  if(argc>6) MN=atoi(argv[6]); if(argc>7) MX=atoi(argv[7]);
  if(argc>8) iterCap=atoll(argv[8]);
  long long topCap = argc>9? atoll(argv[9]) : 4000000000LL;
  int reslice = getenv("RESLICE")? atoi(getenv("RESLICE")) : 0;
  NS=(m.size()+1)/7;
  for(int s=0;s<NS;s++)for(int y=0;y<2;y++){const char*t=m.c_str()+7*s+3*y;
    if(t[2]=='-'||t[2]-'A'>=NS){TN[s][y]=-1;TW[s][y]=1;TMV[s][y]=1;continue;}
    TW[s][y]=t[0]-'0'; TMV[s][y]= t[1]=='R'?1:-1; TN[s][y]=t[2]-'A';}
  tm_machine tmm; tm_parse(m.c_str(),&tmm); tm_tape tp; tm_tape_init(&tp,1<<16); int st0=0;
  for(long long i=0;i<T0;i++){ if(!tm_step(&tmm,&tp,&st0)){ printf("%s HALT-raw steps=%lld\n",m.c_str(),i+1); return 0; } }
  long long extra=0;
  if(wside=='L'||wside=='R'){ while(true){ long long d = wside=='L' ? tp.hi-tp.head : tp.head-tp.lo; if(d<=4) break;
      if(!tm_step(&tmm,&tp,&st0)){ printf("%s HALT-raw\n",m.c_str()); return 0; } extra++; if(extra>2000000000LL){printf("%s no-approach\n",m.c_str());return 0;} } }
  T0+=extra;
  long long lo=min(tp.lo,tp.head), hi=max(tp.hi,tp.head), hd=tp.head;
  auto cell=[&](long long x)->int{ return (x>=tp.lo && x<=tp.hi)? tp.c[x+tp.off] : 0; };
  // window: for wall L, window = [hd-8, hi] ; wall R: [lo, hd+8]; none: [hd-8,hd+8]
  long long w0,w1; if(wside=='L'){ w0=hd-8; w1=hi; } else if(wside=='R'){ w0=lo; w1=hd+8; } else { w0=hd-8; w1=hd+8; }
  string W; for(long long x=w0;x<=w1;x++) W+=char('0'+cell(x));
  ld cWall[2]={0,0}; uint32_t LR[2]={0,0};
  for(int side=0; side<2; side++){
    bool wall = (side==0 && wside=='L') || (side==1 && wside=='R');
    string reg; if(side==0) for(long long x=min(lo,w0);x<w0;x++) reg+=char('0'+cell(x)); else for(long long x=w1+1;x<=max(hi,w1);x++) reg+=char('0'+cell(x));
    if(wall){
      SD[side].blank=false;
      string str=reg; if(side==0) reverse(str.begin(),str.end()); // inner->outer
      int n=str.size(); int best=-1,bs=0,bk=0;
      for(int e=n; e>=per; e--){ string u=str.substr(e-per,per); int k=1; while(e-per*(k+1)>=0 && str.compare(e-per*(k+1),per,u)==0) k++; if(k>best){best=k;bs=e;bk=k;} }
      int runStart=bs-per*bk; string out=str.substr(bs), u=str.substr(runStart,per); while(!out.empty()&&out.back()=='0') out.pop_back();
      uint32_t base=SD[side].mkwall("",u,out); cWall[side]=bk;
      string inner=str.substr(0,runStart); if(side==0) reverse(inner.begin(),inner.end()); // back to absolute
      fprintf(stderr,"side %d wall: u=%s c=%d out=%s inner=%zu cells\n",side,u.c_str(),bk,out.c_str(),inner.size());
      LR[side]=buildStack(side,base,inner);
    } else {
      // trim zeros at the outer end
      if(side==0){ size_t f=reg.find('1'); reg = f==string::npos? "" : reg.substr(f); } else { size_t f=reg.find_last_of('1'); reg = f==string::npos? "" : reg.substr(0,f+1); }
      LR[side]=buildStack(side,0,reg);
    }
  }
  int pos=hd-w0, st=st0; ld steps=T0; long long top=0; long long pushes=0;
  string why="topcap";
  auto t0=chrono::steady_clock::now();
  auto doReslice=[&](){
    for(int side=0;side<2;side++){ uint32_t base; string cells=materialize(side,LR[side],base);
      if(SD[side].kind[base]==1){ WallPh w=SD[side].walls[SD[side].sl[base]]; Side ns; SD[side].reset(); SD[side].blank=false; base=SD[side].mkwall(w.in,w.u,w.out); }
      else { SD[side].reset(); base=0; }
      LR[side]=buildStack(side,base,cells); }
  };
  long long gcN = getenv("GCN")? atoll(getenv("GCN")) : 0; int gcs=0;
  while(top++<topCap){
    if(gcN && SD[0].par.size()+SD[1].par.size() > (size_t)gcN){ doReslice(); gcs++; fprintf(stderr,"gc %d at steps=%.4e top=%lld\n",gcs,steps,top); }
    int b=W[pos]-'0'; int nx=TN[st][b];
    if(nx<0){ why="HALT"; steps+=1; break; }
    W[pos]='0'+TW[st][b]; steps+=1; int mv=TMV[st][b]; st=nx; pos+=mv;
    if(pos==(int)W.size()){
      uint32_t R=LR[1];
      if(SD[1].blank && R==0){ // frontier
        if((int)W.size()<WMAX){ W+='0'; continue; }
        vector<string> ch=chunk(W,true); string c0=ch[0]; if(ch.size()==1) c0=W.substr(0,W.size()/2);
        LR[0]=SD[0].mk(LR[0],packInner(c0,0),c0.size()); W=W.substr(c0.size()); pos-=c0.size(); W+='0'; pushes++;
        if(reslice && pushes%reslice==0) doReslice();
        continue; }
      if(SD[1].blank && SD[1].kind[R]==0 && SD[1].par[R]==0 && (int)W.size()+SD[1].len[R]<=WMAX){ W+=unpack(SD[1].sl[R],SD[1].len[R],1); LR[1]=0; continue; }
      Res r=rule(1,R,st);
      if(r.n>=FAIL && r.n!=INPROG){ steps+=r.A+r.B*cWall[1]; why= r.n==HALT?"HALT": r.n==NORET?"NORET":"STALL:"+failWhy; break; }
      if(cWall[1] < r.cmin){ why="cmin"; break; }
      steps+=r.A+r.B*cWall[1]; cWall[1]+=r.D; st=r.q; LR[1]=r.n; pos=W.size()-1;
    } else if(pos<0){
      uint32_t L=LR[0];
      if(SD[0].blank && L==0){
        if((int)W.size()<WMAX){ W='0'+W; pos=0; continue; }
        vector<string> ch=chunk(W,false); string c0=ch.back(); if(ch.size()==1) c0=W.substr(W.size()/2);
        LR[1]=SD[1].mk(LR[1],packInner(c0,1),c0.size()); W=W.substr(0,W.size()-c0.size()); W='0'+W; pos=0; pushes++;
        if(reslice && pushes%reslice==0) doReslice();
        continue; }
      if(SD[0].blank && SD[0].kind[L]==0 && SD[0].par[L]==0 && (int)W.size()+SD[0].len[L]<=WMAX){ string c=unpack(SD[0].sl[L],SD[0].len[L],0); W=c+W; pos=c.size()-1; LR[0]=0; continue; }
      Res r=rule(0,L,st);
      if(r.n>=FAIL && r.n!=INPROG){ steps+=r.A+r.B*cWall[0]; why= r.n==HALT?"HALT": r.n==NORET?"NORET":"STALL:"+failWhy; break; }
      if(cWall[0] < r.cmin){ why="cmin"; break; }
      steps+=r.A+r.B*cWall[0]; cWall[0]+=r.D; st=r.q; LR[0]=r.n; pos=0;
    }
  }
  if(getenv("DUMP")){ uint32_t b0,b1; string l=materialize(0,LR[0],b0), r=materialize(1,LR[1],b1);
    fprintf(stderr,"pushes=%lld\nL(%zu)=%s\nW=%s pos=%d st=%c\nR(%zu)=%s\n",pushes,l.size(),l.c_str(),W.c_str(),pos,'A'+st,r.size(),r.c_str());
    for(int sd=0;sd<2;sd++) if(SD[sd].kind[sd==0?b0:b1]==1){ WallPh w=SD[sd].walls[SD[sd].sl[sd==0?b0:b1]]; fprintf(stderr,"wall%d in=%s u=%s out=%s c=%g\n",sd,w.in.c_str(),w.u.c_str(),w.out.c_str(),cWall[sd]); } }
  if(getenv("HIST")) for(int sd=0;sd<2;sd++){ vector<int> dep(SD[sd].par.size(),0); map<int,long long> hc;
    for(size_t i=1;i<SD[sd].par.size();i++){ dep[i]= SD[sd].kind[i]==1?0: dep[SD[sd].par[i]]+1; hc[dep[i]]++; }
    fprintf(stderr,"side %d depth histogram:",sd); for(auto&kv:hc) fprintf(stderr," %d:%lld",kv.first,kv.second); fprintf(stderr,"\n"); }
  double secs=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  printf("%s %s sep=%s mn=%d mx=%d T0=%lld wall=%c steps=%.10e log10=%.4f top=%lld nodes=%zu/%zu walls=%zu/%zu c=%.4e/%.4e calls=%lld miss=%lld wallMiss=%lld iters=%lld depth=%d secs=%.1f\n",
    m.c_str(), why.c_str(), SEP.empty()?("fix"+to_string(FIX)).c_str():SEP.c_str(), MN, MX, T0, wside, steps, steps>0?log10(steps):0, top, SD[0].par.size(), SD[1].par.size(), SD[0].walls.size(), SD[1].walls.size(), cWall[0], cWall[1], ruleCalls, ruleMiss, wallMiss, totalIters, maxDepth, secs);
}
