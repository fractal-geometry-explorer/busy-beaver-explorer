// wstk: slice-stack memo engine with parametric crystal walls.
// Tape = [Left stack] [window W of S cells] [Right stack].
// A stack node is SLICE(parent, S bits; bit 0 = innermost cell) or WALL(phase) or BLANK (node 0, zeros forever).
// WALL phase = (in, u, out): cells inner->outer are  in . u^c . out . 0^inf, with c abstract (kept at top level).
// rule(side,node,q): head enters node at its inner edge in state q; result: node', q', steps = A + B*c, c += D,
// valid when c_entry >= cmin.
#include <bits/stdc++.h>
#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
using namespace std;
typedef double ld;
int NS; const int NSM=6; int TW[8][2], TMV[8][2], TN[8][2];
int S = 16;
const uint32_t UNK=0xFFFFFFFF, HALT=0xFFFFFFFE, NORET=0xFFFFFFFD, STALL=0xFFFFFFFC, INPROG=0xFFFFFFFB, FAIL=0xFFFFFFFA;
struct H128{ size_t operator()(unsigned __int128 k) const { uint64_t a=(uint64_t)k, b=(uint64_t)(k>>64); uint64_t x=a*0x9E3779B97F4A7C15ULL ^ (b+0x632BE59BD9B4E019ULL)*0xC2B2AE3D27D4EB4FULL; x^=x>>29; x*=0xBF58476D1CE4E5B9ULL; x^=x>>32; return x;} };
struct Res{uint32_t n; uint8_t q; double A,B,D; long long cmin;};
struct WallPh{ string in,u,out; };
struct Side {
  vector<uint32_t> par; vector<uint64_t> sl; vector<uint8_t> kind; // kind 0 slice/blank, 1 wall (sl = wall id)
  unordered_map<unsigned __int128, uint32_t, H128> h;
  vector<Res> memo; // 8 per node
  vector<WallPh> walls; unordered_map<string,uint32_t> wh;
  Side(){ par.push_back(0); sl.push_back(0); kind.push_back(0); memo.resize(NSM, Res{UNK,0,0,0,0,0}); h.reserve(1<<20);}
  uint32_t newnode(uint32_t p, uint64_t s, int k){ uint32_t id=par.size(); par.push_back(p); sl.push_back(s); kind.push_back(k); memo.resize(memo.size()+NSM, Res{UNK,0,0,0,0,0}); return id; }
  uint32_t mk(uint32_t p, uint64_t s){
    if(p==0 && s==0 && kind[0]==0) return 0;
    unsigned __int128 k = ((unsigned __int128)p<<64)|s;
    auto it=h.find(k); if(it!=h.end()) return it->second;
    uint32_t id=newnode(p,s,0); h[k]=id; return id;
  }
  uint32_t mkwall(const string&in,const string&u,const string&out){
    string key=in+"|"+u+"|"+out; auto it=wh.find(key);
    if(it!=wh.end()) return it->second;
    uint32_t wid=walls.size(); walls.push_back({in,u,out});
    uint32_t id=newnode(0,wid,1); wh[key]=id; return id;
  }
} SD[2];
long long iterCap = 2000000000LL; long long totalIters=0, ruleCalls=0, ruleMiss=0, wallMiss=0;
int depth=0, maxDepth=0; string failWhy;
// cross one block u (inner->outer listing) from the inner edge (fromInner) or outer edge in state s, on side 'side'.
// returns: 1 if exits on the far side; sets s (exit state), t steps, u modified. 0 if exits back. -1 halt. -2 loop.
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
  string in=w.in, u=w.u, out=w.out; long long cnt=0; // run count = c + cnt
  long long cmin=0; ld A=0,B=0;
  // position: region 0 = in, 1 = run (boundary), 2 = out
  int reg=0, pos=0, st=q; long long guard=0; int rots=0;
  while(true){
    if(++guard>10000000){ failWhy="wall guard"; return {STALL,0,0,0,0,0}; }
    if(reg==0){
      if(pos<0){ break; } // exit inward
      if(pos>=(int)in.size()){ // enter run from inner edge
        string u2=u; int s2=st; long long t;
        int r=crossBlock(side,u2,s2,t,true); if(getenv("DBG")) fprintf(stderr,"cross-in u=%s st=%d -> r=%d u2=%s s2=%d t=%lld\n",u.c_str(),st,r,u2.c_str(),s2,t);
        if(r==1 && s2==st){ u=u2; A+=(ld)t*cnt; B+=t; reg=2; pos=0; continue; }
        if(r==-1||r==-2){ failWhy="halt/loop inside block"; return {STALL,0,0,0,0,0}; }
        // rotate: u = y b ; u^c = y (b y)^(c-1) b
        if(++rots>4*(int)u.size()){ failWhy="rotations"; return {STALL,0,0,0,0,0}; }
        { char y=u[0]; string b=u.substr(1); in+=y; u=b+y; cnt--; cmin=max(cmin,-cnt); out=b+out; pos=in.size()-1; }
        continue;
      }
      int b=in[pos]-'0'; int nx=TN[st][b]; if(nx<0) return {HALT,st,A+1,B,0,cmin};
      in[pos]='0'+TW[st][b]; int mv=TMV[st][b]; st=nx; A+=1;
      if(outwardMove(side,mv)) pos++; else pos--;
    } else {
      if(pos<0){ // enter run from outer edge
        string u2=u; int s2=st; long long t;
        int r=crossBlock(side,u2,s2,t,false); if(getenv("DBG")) fprintf(stderr,"cross-out u=%s st=%d -> r=%d u2=%s s2=%d t=%lld out=%s\n",u.c_str(),st,r,u2.c_str(),s2,t,out.c_str());
        if(r==1 && s2==st){ u=u2; A+=(ld)t*cnt; B+=t; reg=0; pos=in.size()-1; continue; }
        if(r==-1||r==-2){ failWhy="halt/loop inside block"; return {STALL,0,0,0,0,0}; }
        // rotate: u = a x ; u^c = a (x a)^(c-1) x
        if(++rots>4*(int)u.size()){ failWhy="rotations"; return {STALL,0,0,0,0,0}; }
        { char x=u.back(); string a=u.substr(0,u.size()-1); in+=a; u=string(1,x)+a; cnt--; cmin=max(cmin,-cnt); out=string(1,x)+out; pos=0; }
        continue;
      }
      if(pos>=(int)out.size()) out+='0';
      if(out.size()>100000){ failWhy="wall out grows"; return {STALL,0,A,B,0,cmin}; }
      int b=out[pos]-'0'; int nx=TN[st][b]; if(nx<0) return {HALT,st,A+1,B,0,cmin};
      out[pos]='0'+TW[st][b]; int mv=TMV[st][b]; st=nx; A+=1;
      if(outwardMove(side,mv)) pos++; else pos--;
    }
  }
  // normalize: absorb u copies
  int p=u.size();
  while(true){
    while((int)in.size()>=p && in.compare(in.size()-p,p,u)==0){ in.resize(in.size()-p); cnt++; }
    if(!in.empty() && in.back()==u.back()){ char z=u.back(); out=string(1,z)+out; u=string(1,z)+u.substr(0,p-1); in.pop_back(); continue; }
    break;
  }
  while((int)out.size()>=p && out.compare(0,p,u)==0){ out=out.substr(p); cnt++; }
  while(!out.empty() && out.back()=='0') out.pop_back();
  uint32_t nid=D.mkwall(in,u,out);
  return {nid,st,A,B,(ld)cnt,cmin};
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
  uint32_t p=D.par[id]; uint64_t s=D.sl[id]; int pos=0, st=q; ld A=0,B=0,Dc=0; long long cmin=0;
  int inw = side==0 ? 1 : -1;
  uint32_t bp=p; uint64_t bs=s; int bpos=pos, bst=st; ld bD=0; long long lam=1, pw=1;
  while(true){
    int b=(s>>pos)&1; int nx=TN[st][b];
    if(nx<0){ out={HALT,st,A+1,B,Dc,cmin}; break; }
    if(TW[st][b]) s|=(1ULL<<pos); else s&=~(1ULL<<pos);
    A+=1; int mv=TMV[st][b]; st=nx;
    if(mv==inw){ pos--; if(pos<0){ out={D.mk(p,s),st,A,B,Dc,cmin}; break; } }
    else { pos++; if(pos==S){ Res r=rule(side,p,st);
        if(r.n>=FAIL && r.n!=INPROG){ out=r; out.A=A+r.A+r.B*Dc; out.B=B+r.B; break; }
        cmin=max(cmin, r.cmin-(long long)Dc); A+=r.A+r.B*Dc; B+=r.B; Dc+=r.D;
        p=r.n; st=r.q; pos=S-1; } }
    if(++totalIters > iterCap){ out={STALL,0,A,B,Dc,cmin}; failWhy="iterCap"; break; }
    if(p==bp && s==bs && pos==bpos && st==bst){ if(Dc>=bD){ out={NORET,0,A,B,Dc,cmin}; } else { out={STALL,0,A,B,Dc,cmin}; failWhy="shrinking cycle"; } break; }
    if(lam==pw){ bp=p;bs=s;bpos=pos;bst=st;bD=Dc; pw*=2; lam=0;} lam++;
  }
  depth--;
  if(out.n==STALL){ D.memo[key].n=UNK; return out; }
  D.memo[key]=out;
  return out;
}
// ---- setup from raw simulation
int main(int argc,char**argv){
  if(argc<2){fprintf(stderr,"usage: wstk TM [S] [T0] [wallside L/R/N] [period p] [iterCap] [topCap]\n");return 1;}
  string m=argv[1]; if(argc>2) S=atoi(argv[2]);
  long long T0= argc>3? atoll(argv[3]) : 0;
  char wside= argc>4? argv[4][0] : 'N';
  int per = argc>5? atoi(argv[5]) : 7;
  if(argc>6) iterCap=atoll(argv[6]);
  long long topCap = argc>7? atoll(argv[7]) : 2000000000LL;
  NS=(m.size()+1)/7;
  for(int s=0;s<NS;s++)for(int y=0;y<2;y++){const char*t=m.c_str()+7*s+3*y;
    if(t[2]=='-'||t[2]-'A'>=NS){TN[s][y]=-1;TW[s][y]=1;TMV[s][y]=1;continue;}
    TW[s][y]=t[0]-'0'; TMV[s][y]= t[1]=='R'?1:-1; TN[s][y]=t[2]-'A';}
  tm_machine tmm; tm_parse(m.c_str(),&tmm); tm_tape tp; tm_tape_init(&tp,1<<16); int st0=0;
  for(long long i=0;i<T0;i++){ if(!tm_step(&tmm,&tp,&st0)){ printf("%s HALT-raw steps=%lld\n",m.c_str(),i+1); return 0; } }
  long long extra=0;
  if(wside=='L'||wside=='R'){ // continue until the head is near the far end from the wall
    while(true){ long long d = wside=='L' ? tp.hi-tp.head : tp.head-tp.lo; if(d<=S/2) break;
      if(!tm_step(&tmm,&tp,&st0)){ printf("%s HALT-raw\n",m.c_str()); return 0; } extra++; if(extra>2000000000LL){printf("no approach\n");return 0;} }
  }
  T0+=extra;
  // cells lo..hi, head
  long long lo=tp.lo, hi=tp.hi, hd=tp.head; if(hd<lo) lo=hd; if(hd>hi) hi=hd;
  auto cell=[&](long long x)->int{ return (x>=tp.lo && x<=tp.hi)? tp.c[x+tp.off] : 0; };
  // window: [w0, w0+S) containing head
  long long w0=hd-S/2;
  ld cWall[2]={0,0};
  uint32_t L=0,R=0;
  // left side cells (w0-1 down to lo) ; right side cells (w0+S .. hi)
  for(int side=0; side<2; side++){
    bool wall = (side==0 && wside=='L') || (side==1 && wside=='R');
    // list cells inner->outer
    vector<int> cells;
    if(side==0) for(long long x=w0-1; x>=lo; x--) cells.push_back(cell(x));
    else for(long long x=w0+S; x<=hi; x++) cells.push_back(cell(x));
    size_t used=0; uint32_t base=0;
    vector<int> rest; // inner part to chunk into slices
    if(wall){
      // find from the outer end: out (short), then a run of period per
      int n=cells.size(); string str; for(int x: cells) str+=char('0'+x);
      // strip outer zeros already (cells end at lo/hi). Find best run: scan for maximal periodic stretch ending near outer end
      int best=-1,bs=0,bk=0;
      for(int e=n; e>=per; e--){ string u=str.substr(e-per,per); int k=1; while(e-per*(k+1)>=0 && str.compare(e-per*(k+1),per,u)==0) k++;
          if(k>best){best=k;bs=e;bk=k;} }
      int runStart=bs-per*bk; // inner index of run
      string out=str.substr(bs); string u=str.substr(runStart,per);
      // inner part cells [0,runStart): slices of S from the wall inward -> 'in' gets the remainder
      int innerLen=runStart; int rem=innerLen % S; 
      string in=str.substr(innerLen-rem, rem);
      while(!out.empty()&&out.back()=='0') out.pop_back();
      base=SD[side].mkwall(in,u,out); cWall[side]=bk;
      SD[side].kind[0]=1; // mark: blank base not used on this side (0 is never pushed)
      fprintf(stderr,"side %d wall: in=%s u=%s c=%d out=%s innerSlices=%d\n",side,in.c_str(),u.c_str(),bk,out.c_str(),innerLen/S);
      // slices from the wall inward
      uint32_t cur=base;
      for(int k=innerLen/S-1; k>=0; k--){ uint64_t s=0; for(int j=0;j<S;j++) if(str[k*S+j]=='1') s|=1ULL<<j; cur=SD[side].mk(cur,s); }
      if(side==0) L=cur; else R=cur;
    } else {
      int n=cells.size(); int ns=(n+S-1)/S; uint32_t cur=0;
      for(int k=ns-1;k>=0;k--){ uint64_t s=0; for(int j=0;j<S;j++){ int idx=k*S+j; if(idx<n && cells[idx]) s|=1ULL<<j; } cur=SD[side].mk(cur,s); }
      if(side==0) L=cur; else R=cur;
    }
  }
  uint64_t W=0; for(int j=0;j<S;j++) if(cell(w0+j)) W|=1ULL<<j;
  int pos=hd-w0, st=st0; ld steps=T0; long long top=0;
  auto rev=[&](uint64_t w){uint64_t r=0; for(int i=0;i<S;i++) if(w>>i&1) r|=1ULL<<(S-1-i); return r;};
  string why="topcap";
  bool blankL = SD[0].kind[0]==0, blankR = SD[1].kind[0]==0;
  auto t0=chrono::steady_clock::now();
  while(top++<topCap){
    int b=(W>>pos)&1; int nx=TN[st][b];
    if(nx<0){ why="HALT"; steps+=1; break; }
    if(TW[st][b]) W|=1ULL<<pos; else W&=~(1ULL<<pos);
    steps+=1; int mv=TMV[st][b]; st=nx; pos+=mv;
    Res r; int side=-1;
    if(pos==S && blankR && R!=0 && SD[1].kind[R]==0 && SD[1].par[R]==0){ L=SD[0].mk(L,rev(W)); W=SD[1].sl[R]; R=0; pos=0; continue; }
    if(pos<0 && blankL && L!=0 && SD[0].kind[L]==0 && SD[0].par[L]==0){ R=SD[1].mk(R,W); W=rev(SD[0].sl[L]); L=0; pos=S-1; continue; }
    if(pos==S){ if(blankR && R==0){ L=SD[0].mk(L,rev(W)); if(getenv("PUSH")) fprintf(stderr,"push top=%lld steps=%.4e c=%.4e nodesL=%zu W=%llx\n",top,steps,cWall[0],SD[0].par.size(),(unsigned long long)W); W=0; pos=0; } else { r=rule(1,R,st); side=1; } }
    else if(pos<0){ if(blankL && L==0){ R=SD[1].mk(R,W); if(getenv("PUSH")){ string t; uint32_t x=R; while(SD[1].kind[x]==0 && x){ for(int j=0;j<S;j++) t+= (SD[1].sl[x]>>j&1)?'1':'0'; t+='|'; x=SD[1].par[x]; } fprintf(stderr,"pushR top=%lld steps=%.4e c=%.4e %s\n",top,steps,cWall[1],t.c_str()); } W=0; pos=S-1;} else { r=rule(0,L,st); side=0; } }
    if(side>=0){
      if(r.n>=FAIL && r.n!=INPROG){ steps+=r.A+r.B*cWall[side]; why= r.n==HALT?"HALT": r.n==NORET?"NORET":"STALL:"+failWhy; break; }
      if(cWall[side] < r.cmin){ why="cmin"; fprintf(stderr,"cmin fail n=%u q=%d A=%g B=%g D=%g cmin=%lld c=%g\n",r.n,r.q,r.A,r.B,r.D,r.cmin,(double)cWall[side]); break; }
      steps+=r.A+r.B*cWall[side]; cWall[side]+=r.D; st=r.q;
      if(side==1){ R=r.n; pos=S-1; } else { L=r.n; pos=0; }
    }
  }
  if(getenv("HIST")) for(int sd=0;sd<2;sd++){ vector<int> dep(SD[sd].par.size(),0); map<int,long long> hcount;
    for(size_t i=1;i<SD[sd].par.size();i++){ dep[i]= SD[sd].kind[i]==1?0: dep[SD[sd].par[i]]+1; hcount[dep[i]]++; }
    fprintf(stderr,"side %d depth histogram:",sd); for(auto&kv:hcount) fprintf(stderr," %d:%lld",kv.first,kv.second); fprintf(stderr,"\n"); }
  double secs=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  printf("%s %s S=%d T0=%lld wall=%c steps=%.10e log10=%.4f top=%lld nodes=%zu/%zu walls=%zu/%zu c=%.4e/%.4e calls=%lld miss=%lld wallMiss=%lld iters=%lld depth=%d secs=%.1f\n",
    m.c_str(), why.c_str(), S, T0, wside, steps, steps>0?log10(steps):0, top, SD[0].par.size(), SD[1].par.size(), SD[0].walls.size(), SD[1].walls.size(), cWall[0], cWall[1], ruleCalls, ruleMiss, wallMiss, totalIters, maxDepth, secs);
}
