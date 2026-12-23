// jump.cpp: the Pascal list machine (astep of holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/lean/End.lean) with
// exact block jumps over plain turns (T states).
//
// Why it works.  Store the zone far-first, Z[0] at the far end.  One plain bounce maps Z to Z' with
//   Z'[0] = 0,  Z'[i] = XOR_{k<i} t[k],  t[k] = 1 ^ P ^ XOR_{i<k} Z[i]   (P = parity of Z),
// stopping at the first k with acc = 1 and t[k] = 0, then going on into the tail 1 :: s.  As power series over GF(2)
// that is Z' = x^2 Z/(1+x^2) + (1^P) x/(1+x^2): the even and odd positions never mix, the even class gets no
// constant, and a stop at position k < a needs Z'[k] = Z'[k+1] = 1.  So if the even class is zero below a (an even
// cut), it stays zero below a for ever, no bounce can stop below a, and the odd class U[q] = Z[2q+1] (q < m = a/2)
// just runs U' = b/(1+y) + y U/(1+y) with b = 1^P.  The part at and above a (the window, a few thousand letters)
// needs from below only S_j = parity of U_j, which is
//   S_j = XOR_{e subset of Q-1-j} V[e]  ^  XOR_{i<j, (j-i) subset of m} b_i,   V[e] = XOR_t U_0[m-Q+e-tQ]
// (Lucas; Q = B a power of 2 >= every j < B).  So a block of up to B bounces costs one pass over the zone to get V,
// a subset-sum transform of size Q, B window bounces, and one pass to rebuild U_J = y^J U_0/(1+y)^J + periodic part.
// A block stops early (and the exact bounce takes over) at any bounce that is not plain -> plain.
//
//   g++ -O3 -march=native -fopenmp -o jump jump.cpp        (needs startlist.cpp next to it; BMI2 for pext/pdep)
//   START=X LB=9 MARGIN=512 ./jump test K MIN   exact and jumping runs side by side from start X (A, C, D, E as in
//                                             startlist.cpp), full state compared after every block, K list steps
//   START=X LB=12 ./jump run K [ck] [resume]  run to list step K (checkpoint format of startlist.cpp / bitlist.cpp)
//   START=X LB=12 ./jump lr K                 longrun job (notes/long-runs.md): $LR_CKPT/state.bin, EVENTS, RESULT
//   ./jump tm H state.bin                     rebuild the tape of a saved list state and run the Pascal table
//   HINT=file with `run`: also write one bit per list step done, the parity of the far list (w, or O in an even
//                                             crossing bounce) swept in that step, 0 if none: the hints c/pv.cpp checks
//   Checked (21 Dec 2026): state for state against startlist.cpp for 10^6 list steps from A, D and E; identical
//   full state to the exact run at start D list step 65,124,403 and after 20,000 exact steps from the jump state at
//   start E list steps 1.5*10^8 (crossing) and 2.32*10^8 (plain phase); runs with LB 10, 12, 13 and different
//   margins reach the same failing state of start E.
//   22 Dec 2026: crossing blocks also take blank-end turns (r = 0).  Checked again 10^6 steps from A, D, E state for
//   state; a 2*10^7-step run from D gives a byte-identical checkpoint, counters and events to the r = 1-only build;
//   2,000 steps from the start D checkpoint at list step 1,954,240,794 byte-identical to single stepping.
#define main startlist_main   // reuse the bit-parallel list machine of startlist.cpp as is
#include "startlist.cpp"
#undef main
#include <immintrin.h>
typedef vector<u64> W64;
static inline int gb(const W64&v,size_t i){ return (v[i>>6]>>(i&63))&1; }
static inline void sbit(W64&v,size_t i,int b){ if(b) v[i>>6]|=1ULL<<(i&63); else v[i>>6]&=~(1ULL<<(i&63)); }
// bits [lo, lo+64) of v (zero outside [0, nbits))
static inline u64 g64(const W64&v,long long lo,size_t nbits){ if(lo>=(long long)nbits||lo<=-64) return 0;
  if(lo<0){ u64 x=g64(v,0,nbits); return x<<(-lo); }
  size_t w=lo>>6; int o=lo&63; u64 x=v[w]>>o; if(o&&w+1<v.size()) x|=v[w+1]<<(64-o); size_t rem=nbits-lo; if(rem<64) x&=msk(rem); return x; }
// v <<= sh within nbits (bit i moves to i+sh, truncated)
static void shl(W64&v,size_t nbits,size_t sh){ if(!sh) return; size_t nw=v.size(); size_t ws=sh>>6; int bs=sh&63;
  for(size_t i=nw;i-->0;){ u64 x=0; if(i>=ws){ x=v[i-ws]<<bs; if(bs&&i>=ws+1) x|=v[i-ws-1]>>(64-bs); } v[i]=x; }
  if(nbits&63) v[nw-1]&=msk(nbits&63); }
static const u64 EV=0x5555555555555555ULL, OD=0xAAAAAAAAAAAAAAAAULL;
static vector<u64> HB; static size_t HN=0; static inline void emit(int b){ if((HN&63)==0) HB.push_back(0); if(b) HB.back()|=1ULL<<(HN&63); HN++; }
long long jumps=0, jumped=0, aborts=0, badclass=0, jumps2=0, jumped2=0;
static size_t MARGIN=1024;
// The part of a zone below an even cut a (a multiple of 64) whose even class is zero: its odd class U evolves by
// U -> b/(1+y) + y U/(1+y) at each application, and S() is the parity of U now.
struct Bulk { size_t a,m,Q,mw,qw; int LB; W64 U; vector<uint8_t> F; vector<size_t> subs; vector<uint8_t> b;
  bool init(const BV&Z,size_t a_,int LB_){ a=a_; m=a/2; LB=LB_; Q=(size_t)1<<LB; if(m<2*Q) return false; mw=(m+63)/64; qw=Q/64; U.assign(mw,0);
    for(size_t i=0;i<a/64;i++){ u64 x=Z.get64(i*64); if(x&EV){ badclass++; return false; } u64 u=_pext_u64(x,OD); U[i>>1]|=u<<(32*(i&1)); }
    W64 V(qw,0); for(long long lo=(long long)m-(long long)Q; lo>-(long long)Q; lo-=Q) for(size_t w=0;w<qw;w++) V[w]^=g64(U,lo+64*(long long)w,m);
    F.assign(Q,0); for(size_t e=0;e<Q;e++) F[e]=gb(V,e);
    for(int t=0;t<LB;t++){ size_t bit=(size_t)1<<t; for(size_t r=0;r<Q;r++) if(r&bit) F[r]^=F[r^bit]; }
    size_t ml=m&(Q-1); subs.clear(); for(size_t d=ml;d;d=(d-1)&ml) subs.push_back(d); reverse(subs.begin(),subs.end()); b.clear(); return true; }
  bool full()const{ return b.size()>=Q; }
  int S()const{ long long J=b.size(); int s=F[Q-1-J]; for(size_t d:subs){ if((long long)d>J) break; s^=b[J-d]; } return s; }
  void rebuild(BV&Z,const vector<uint8_t>&Wd){ size_t J=b.size();
    if(J){ size_t ex=Q-J; for(int t=0;t<LB;t++) if((ex>>t)&1){ W64 T=U; shl(T,m,(size_t)1<<t); for(size_t w=0;w<mw;w++) U[w]^=T[w]; }
      shl(U,m,J); for(size_t w=qw;w<mw;w++) U[w]^=U[w-qw]; if(m&63) U[mw-1]&=msk(m&63);
      W64 C(qw,0); for(size_t i=0;i<J;i++){ u64 bm=b[i]?~0ULL:0, cy=0; for(size_t w=0;w<qw;w++){ u64 x=C[w]; u64 y=pfx(x)^cy; u64 exl=(y<<1)|(cy&1); cy=(y>>63)?~0ULL:0; C[w]=exl^bm; } }
      for(size_t w=0;w<mw;w++) U[w]^=C[w%qw]; if(m&63) U[mw-1]&=msk(m&63); }
    BV N; for(size_t i=0;i<a/64;i++){ u64 u=(U[i>>1]>>(32*(i&1)))&0xFFFFFFFFULL; N.append64(_pdep_u64(u,OD),64); }
    for(uint8_t x:Wd) N.push_back(x); swap(Z,N); }
};
static void bvFromBytes(BV&o,const vector<uint8_t>&v){ o.clear(); for(uint8_t x:v) o.push_back(x); }
// Block of plain bounces (T -> T).  The window (positions >= a) runs the exact bit-parallel sweep: inside it
// t[k] = 1 ^ P ^ pre_k = 1 ^ parity(window) ^ (prefix inside the window), so S only enters P.
static BV WIN, WO, WN;
static long long blockT(BS&st,int LB,long long Jmax,Ctr&c){
  if(st.k!=0) return 0; size_t n=st.w.n; if(n<MARGIN+256) return 0;
  Bulk B; if(!B.init(st.w,(n-MARGIN)&~(size_t)63,LB)) return 0; size_t a=B.a;
  WIN.clear(); WIN.appendRange(st.w,a,n);
  int p=st.p; long long J=0; size_t zmax=c.zmax;
  while(J<Jmax&&!B.full()){
    int S=B.S(); startOut(NW,true); size_t where=0; int pw,e=0; int cls=scanW(WIN,1,NW,true,st.s,where,pw,e);
    if(!cls){ aborts++; break; }
    applyRest(st,cls,where,true); swap(WIN,NW); int P=S^pw; p^=1^P; B.b.push_back(1^P); J++; emit(P); zmax=max(zmax,a+WIN.n);
  }
  if(J==0) return 0;
  vector<uint8_t> Wd(WIN.n); for(size_t i=0;i<WIN.n;i++) Wd[i]=WIN.get(i);
  B.rebuild(st.w,Wd); st.p=p; c.kinds[0]+=J; c.zmax=zmax; jumps++; jumped+=J; return J;
}
// Block of crossing bounces (T2 -> T2, near end 1 or blank): the far part O is the bulk, its near end (positions >= a) and the
// near part N run the exact bit-parallel bounce.
// With r = 0 (blank end) every turn of the block is a blank-end crossing turn: the block counts them and checks the
// witness after each one as the exact loop does (no-witness events go to NWEV as {turn index in block, c.k, |s|}).
static vector<array<long long,3>> NWEV;
static long long blockT2(BS&st,int LB,long long Jmax,Ctr&c){
  NWEV.clear(); if(st.k!=1) return 0; Ctr c0=c; size_t n=st.O.n;
  size_t M2=max(MARGIN,(size_t)((getenv("W2")?atof(getenv("W2")):6.0)*((size_t)1<<LB))); if(n<M2+256) return 0;
  Bulk B; if(!B.init(st.O,(n-M2)&~(size_t)63,LB)) return 0; size_t a=B.a;
  WO.clear(); WO.appendRange(st.O,a,n); WN.clear(); WN.appendRange(st.w,0,st.w.n);
  int p=st.p; long long J=0; size_t zmax=c.zmax; bool emptied=false;
  while(J<Jmax&&!B.full()){
    int q=1^WN.parity(); int S=0, po=0;
    if(q){ if(WO.n==0||!WO.back()){ aborts++; break; } }
    else { S=B.S(); startOut(NO,true); size_t wh; int e1=0; int c1=scanW(WO,0,NO,false,st.s,wh,po,e1); if(c1||e1){ aborts++; break; } }
    startOut(NW,false); size_t where=0; int pw,e=0; int cls=scanW(WN,1,NW,true,st.s,where,pw,e);
    if(!cls){ aborts++; break; }
    if(q){ WO.set(WO.n-1,0); emit(0); } else { swap(WO,NO); int P=S^po; p^=P; B.b.push_back(P); emit(P); }
    applyRest(st,cls,where,true); swap(WN,NW); J++; c.kinds[1]++;
    size_t z=tz_back(WO); for(size_t j=0;j<z;j++) WN.push_front(0); WO.pop_back(z);
    zmax=max(zmax,a+WO.n+WN.n);
    if(WO.n==0){ emptied=true; break; }
    if(!st.r){ if(c.k>=0) c.k++; c.tot++; if(!witnessTop(st.s)){ c.nw++; NWEV.push_back({J-1,c.k,(long long)st.s.n}); } }
  }
  if(J==0){ c=c0; NWEV.clear(); return 0; }
  vector<uint8_t> Wd(WO.n); for(size_t i=0;i<WO.n;i++) Wd[i]=WO.get(i);
  B.rebuild(st.O,Wd); swap(st.w,WN); st.p=p; canon(st);
  if(emptied&&st.k==1&&!st.r){ if(c.k>=0) c.k++; c.tot++; if(!witnessTop(st.s)){ c.nw++; NWEV.push_back({J-1,c.k,(long long)st.s.n}); } }
  c.zmax=zmax; jumps2++; jumped2+=J; return J;
}

int main(int argc,char**argv){
  string mode=argv[1]; BS st; byt::St b; char X; startState(st,b,X);
  int LB=getenv("LB")?atoi(getenv("LB")):13; if(getenv("MARGIN")) MARGIN=atol(getenv("MARGIN"));
  if(mode=="test"){ long long K=atoll(argv[2]); size_t MIN=argc>3?atol(argv[3]):4096; Ctr c;
    BS ex=st; long long i=0; long long cmp=0;
    while(i<K){ long long J=0; if(st.w.n>=MIN&&st.k==0) J=blockT(st,LB,K-i,c); else if(st.k==1&&st.O.n>=MIN&&!getenv("NOT2")) J=blockT2(st,LB,K-i,c);
      if(J>0){ for(long long r=0;r<J;r++){ if(!step1(ex)){ printf("exact fails inside block at %lld\n",i+r); return 1; } }
        i+=J; cmp++; if(!sameSt(toByte(st),toByte(ex))){ printf("MISMATCH after block ending at list step %lld (J=%lld)\n",i,J); return 1; } }
      else { if(!step1(st)){ puts("fail"); return 1; } step1(ex); i++; } }
    printf("test ok: %lld list steps, %lld blocks compared, %lld bounces jumped (%lld in crossings), %lld aborts, %lld bad-class refusals\n",K,cmp,jumped+jumped2,jumped2,aborts,badclass); return 0; }
  if(mode=="lr"){ // longrun checkpoint contract (notes/long-runs.md): $LR_CKPT/state.bin (same format as startlist), EVENTS, PROGRESS, RESULT
    long long K=atoll(argv[2]); string d=getenv("LR_CKPT")?getenv("LR_CKPT"):"."; string ckf=d+"/state.bin"; Ctr c;
    { FILE*tf=fopen(ckf.c_str(),"rb"); if(tf){ fclose(tf); load(ckf.c_str(),st,c); } }
    size_t MIN=getenv("MIN")?atol(getenv("MIN")):20000; string evs; { FILE*f=fopen((d+"/EVENTS").c_str(),"r"); if(f){ char bb[512]; while(fgets(bb,512,f)) evs+=bb; fclose(f);} }
    auto wr=[&](const string&nm,const string&txt){ string t=d+"/"+nm+".tmp"; FILE*f=fopen(t.c_str(),"w"); fputs(txt.c_str(),f); fclose(f); rename(t.c_str(),(d+"/"+nm).c_str()); };
    auto prog=[&](const char*extra){ char bb[512]; snprintf(bb,512,"start %c list step %lld T %lld T2 %lld EO %lld zone %zu |O| %zu |s| %zu blank-end crossing turns %lld no-witness %lld %s\n",X,c.i,c.kinds[0],c.kinds[1],c.kinds[2],c.zmax,st.O.n,st.s.n,c.tot,c.nw,extra); wr("PROGRESS",bb); };
    auto ckpt=[&](){ save(ckf.c_str(),st,c); wr("EVENTS",evs); prog(""); };
    auto tl=chrono::steady_clock::now();
    while(c.i<K){
      if(st.k==2){ c.eo++; c.k=0; string pf; for(size_t j=0;j<16&&j<st.w.n;j++) pf+=char(48+st.w.get(st.w.n-1-j)); char bb[300];
        snprintf(bb,300,"list step %lld: E reads the last 1, %s, zone %zu letters, p %d, near %s\n",c.i,st.zk?"during a crossing":"no crossing",st.w.n,st.p,pf.c_str()); evs+=bb; }
      long long J=0; if(st.k==0&&st.w.n>=MIN) J=blockT(st,LB,K-c.i,c); else if(st.k==1&&st.O.n>=MIN) J=blockT2(st,LB,K-c.i,c);
      if(J>0){ for(auto&e:NWEV){ char bb[200]; snprintf(bb,200,"  no witness: list step %lld, bounce %lld after it, |s| = %lld\n",c.i+e[0],e[1],e[2]); evs+=bb; } c.i+=J; }
      else { if(!step1(st)){ save((d+"/fail.bin").c_str(),st,c); char bb[256]; snprintf(bb,256,"DANGER at list step %lld: %s\n",c.i,dmsg.c_str()); evs+=bb; wr("RESULT",evs); ckpt(); prog("FAILED"); return 0; }
        c.kinds[st.k]++; c.zmax=max(c.zmax,st.w.n+st.O.n);
        if(st.k==1&&!st.r){ if(c.k>=0) c.k++; c.tot++; if(!witnessTop(st.s)){ c.nw++; char bb[200]; snprintf(bb,200,"  no witness: list step %lld, bounce %lld after it, |s| = %zu\n",c.i,c.k,st.s.n); evs+=bb; } }
        c.i++; }
      if(chrono::duration<double>(chrono::steady_clock::now()-tl).count()>240){ ckpt(); tl=chrono::steady_clock::now(); }
    }
    ckpt(); char bb[128]; snprintf(bb,128,"no failure of astep in %lld list steps\n",K); wr("RESULT",evs+bb); prog("DONE"); return 0; }
  if(mode=="ckload"){ string d=getenv("LR_CKPT")?getenv("LR_CKPT"):"."; string ckf=d+"/state.bin"; FILE*tf=fopen(ckf.c_str(),"rb"); if(!tf) return 0; fclose(tf);
    Ctr c; load(ckf.c_str(),st,c); bool ok=st.k>=0&&st.k<=2&&(st.p|st.r|st.zk)<=1&&c.i>=0&&c.kinds[0]+c.kinds[1]+c.kinds[2]==c.i&&c.zmax>=st.w.n+st.O.n;
    printf("checkpoint list step %lld: %s\n",c.i,ok?"ok":"BAD"); return ok?0:1; }
  if(mode=="tm"){ long long H=atoll(argv[2]); Ctr c0; load(argv[3],st,c0); byt::St bb=toByte(st); long long r=byt::runTM(bb,H);
    printf("list step %lld, state k=%d, |w| %zu |O| %zu |s| %zu: %s %lld\n",c0.i,st.k,st.w.n,st.O.n,st.s.n,r>=0?"the machine halts after":(r==-2?"tape overflow after":"no halt within"),r>=0?r:H); return 0; }
  if(mode=="run"){ long long K=atoll(argv[2]); const char*ck=argc>3?argv[3]:nullptr; Ctr c; if(argc>4) load(argv[4],st,c);
    long long HS=c.i; auto wh=[&](){ if(!getenv("HINT")) return; FILE*f=fopen(getenv("HINT"),"wb"); long long hd[2]={HS,(long long)HN}; fwrite(hd,8,2,f); fwrite(HB.data(),8,HB.size(),f); fclose(f); };
    size_t MIN=getenv("MIN")?atol(getenv("MIN")):200000; auto t0=chrono::steady_clock::now(), tl=t0; long long nextp=(c.i/1000000+1)*1000000;
    while(c.i<K){
      if(st.k==2){ c.eo++; c.k=0; string pf; for(size_t j=0;j<16&&j<st.w.n;j++) pf+=char(48+st.w.get(st.w.n-1-j));
        printf("list step %lld: E reads the last 1, %s, zone %zu letters, p %d, near %s\n",c.i,st.zk?"during a crossing":"no crossing",st.w.n,st.p,pf.c_str()); fflush(stdout); }
      long long J=0; if(st.k==0&&st.w.n>=MIN) J=blockT(st,LB,K-c.i,c); else if(st.k==1&&st.O.n>=MIN) J=blockT2(st,LB,K-c.i,c);
      if(J>0){ for(auto&e:NWEV) printf("  no witness: step %lld, bounce %lld after it, |s| = %lld\n",c.i+e[0],e[1],e[2]); c.i+=J; }
      else { if(!step1(st)){ printf("DANGER at %lld: %s\n",c.i,dmsg.c_str()); fflush(stdout); if(ck) save((string(ck)+".fail").c_str(),st,c); wh(); return 1; }
        emit(g_hint); c.kinds[st.k]++; c.zmax=max(c.zmax,st.w.n+st.O.n);
        if(st.k==1&&!st.r){ if(c.k>=0) c.k++; c.tot++; if(!witnessTop(st.s)){ c.nw++; printf("  no witness: step %lld, bounce %lld after it, |s| = %zu\n",c.i,c.k,st.s.n); } }
        c.i++; }
      if(c.i>=nextp||c.i>=K){ nextp+=1000000; double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
        printf("%lld steps: T %lld, T2 %lld, EO %lld; largest zone %zu; zone %zu |O| %zu |s| %zu; blank-end crossing turns %lld, no witness %lld; jumped %lld in %lld blocks, %lld in %lld crossing blocks (%lld aborts, %lld refusals); %.0f s\n",
          c.i,c.kinds[0],c.kinds[1],c.kinds[2],c.zmax,st.w.n,st.O.n,st.s.n,c.tot,c.nw,jumped,jumps,jumped2,jumps2,aborts,badclass,el); fflush(stdout); }
      if(ck&&chrono::duration<double>(chrono::steady_clock::now()-tl).count()>600){ save(ck,st,c); tl=chrono::steady_clock::now(); }
    }
    if(ck) save(ck,st,c); wh(); return 0; }
}
