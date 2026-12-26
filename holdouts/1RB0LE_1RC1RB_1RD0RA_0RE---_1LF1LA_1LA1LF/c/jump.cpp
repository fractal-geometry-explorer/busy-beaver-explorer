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
//   LB2=n                                     block size exponent for crossing blocks (default LB)
//   START=X LB=12 ./jump lr K                 longrun job (notes/long-runs.md): $LR_CKPT/state.bin.000 ..., state.bin.idx,
//                                             EVENTS, PROGRESS, COMMIT, RESULT, on a failure fail.bin.000 ...
//   START=X ./jump ckload 0 [out.bin [name]]  check a longrun checkpoint, and write it as one file
//   ./jump tm H state.bin                     rebuild the tape of a saved list state and run the Pascal table
//   LBM=n LBI=n                               block size exponents of the middle and inner blocks (default 15, 12; 0 = none)
//   HINT=file with `run`: also write one bit per list step done, the parity of the far list (w, or O in an even
//                                             crossing bounce) swept in that step, 0 if none: the hints c/pv.cpp checks
//   Checked (21 Dec 2026): state for state against startlist.cpp for 10^6 list steps from A, D and E; identical
//   full state to the exact run at start D list step 65,124,403 and after 20,000 exact steps from the jump state at
//   start E list steps 1.5*10^8 (crossing) and 2.32*10^8 (plain phase); runs with LB 10, 12, 13 and different
//   margins reach the same failing state of start E.
//   22 Dec 2026: crossing blocks also take blank-end turns (r = 0).  Checked again 10^6 steps from A, D, E state for
//   state; a 2*10^7-step run from D gives a byte-identical checkpoint, counters and events to the r = 1-only build;
//   2,000 steps from the start D checkpoint at list step 1,954,240,794 byte-identical to single stepping.
//   24 Dec 2026: the packed far part is kept from block to block (struct Bulk: sync, drop), its passes use all OpenMP
//   threads, and the window scans go eight words at a time (startlist.cpp, AVX-512 when the compiler has it).  About 8
//   times the pace at a zone of 3*10^9 letters.  Checked: 10^6 steps from A, D, E state for state (also with DROP=3,
//   which forgets the packed form every third block); from the start E crossing state at list step 3,889,599,896 of the
//   run after the break (1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA) 2*10^6 steps give a byte-identical checkpoint to
//   the build before this change.
//   Later that day: the periodic part and V by transforms (no longer quadratic in the block size), cuts at multiples
//   of 4096 for LB >= 13, LB2 for crossing blocks.  Checked as before, and from the first list state after that
//   machine's break 2*10^8 steps (a whole crossing, a plain phase, three E events) give the byte-identical checkpoint
//   with the old build (LB=14) and with both new ones.
//   Checkpoints of `lr` in parts: 4*10^6 plain steps at list step 5,656,931,256 of that run give the same state as
//   `run`, also with a stop, a resume and another part size in between; a truncated part is refused.
//   25 Dec 2026: inner blocks (LBI), the same jump once more inside the window; about 3 times the pace at a zone of
//   9*10^9 letters (LB2=18 LBI=10).  Checked: `test` 4*10^5 steps from A, D, E with LBI 8 and 9; the 2*10^8-step run
//   again (LB=17 LB2=16 LBI=11), and 3*10^6 steps from list step 13,914,306,040 with LBI 11, 12 and off: identical.
//   Later that day: advance() works in place (no second copy of the list, which cost more than the work itself at
//   LB=19) and divides by 1 + y^Q in all threads: 2.1 times the pace in the plain phase at a zone of 1.7*10^10 letters.
//   Checked: `test` 6*10^4 steps from A, D, E; 1.6*10^7 steps from list step 34,472,267,709 (LB=19, 18, 17) and the
//   2*10^8-step run again (LB=15 LBI=10): identical.
//   Memory: large lists grow by 1/16, unused buffers are given back (startlist.cpp: ensure, clear, tighten), and the
//   packed form is freed before an exact bounce.  Peak 9.2 GB at a zone of 2.9*10^10 letters (3.6 GB); before, the
//   run was killed there with 15 GB.  The `test` runs and the 2*10^8-step run again: identical.
//   Later that day: advance() works in place (no second copy of the list, which cost more than the work itself at
//   LB=19) and divides by 1 + y^Q in all threads: 2.1 times the pace in the plain phase at a zone of 1.7*10^10 letters.
//   Checked: `test` 6*10^4 steps from A, D, E; 1.6*10^7 steps from list step 34,472,267,709 (LB=19, 18, 17) and the
//   2*10^8-step run again (LB=15 LBI=10): identical.
//   Memory: large lists grow by 1/16, unused buffers are given back (startlist.cpp: ensure, clear, tighten), and the
//   packed form is freed before an exact bounce.  Peak 9.2 GB at a zone of 2.9*10^10 letters (3.6 GB); before, the
//   run was killed there with 15 GB.  The `test` runs and the 2*10^8-step run again: identical.
//   For the tenth epoch: nested blocks also in crossings with a blank near end (r = 0; every turn is counted and checked
//   for its witness as before), a third level (struct Nest, LBM), large lists that grow in place in reserved address
//   space (startlist.cpp: grow, relax), no hint bits unless HINT is set, and scans of small lists outside any parallel
//   region (startlist.cpp: part1, part2).  About 270 million crossing turns a minute at a far part of 2.6*10^10 letters
//   (LB2=22 LBM=16 LBI=10), 5 to 8 times the two-level pace.  Checked: `test` 6*10^4 steps from A, D, E (LB=11 LBM=9
//   LBI=7); the 2*10^8-step run (LB=16 LBM=13 LBI=9), whose first crossing has 8*10^7 turns with a blank near end; 1.6*10^7
//   steps from list step 39,900,203,400 against the two-level build; hint files of 3*10^6 steps: identical.
//   Lists too short for the block size get a smaller one.  Checked: `test` 6*10^4 steps from A, D, E (LB=13, MIN=3000), and
//   the 2*10^8-step run with LB=22 LBM=14 LBI=9: identical.  Peak about 13 GB at a zone of 5.1*10^10 letters (6.4 GB).
#define main startlist_main   // reuse the bit-parallel list machine of startlist.cpp as is
#include "startlist.cpp"
#undef main
#include <immintrin.h>
#include <omp.h>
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
static vector<u64> HB; static size_t HN=0; static const bool HINTS=getenv("HINT")!=nullptr; static inline void emit(int b){ if(!HINTS) return; if((HN&63)==0) HB.push_back(0); if(b) HB.back()|=1ULL<<(HN&63); HN++; }
long long jumps=0, jumped=0, aborts=0, badclass=0, jumps2=0, jumped2=0;
static size_t MARGIN=1024;
// The part of a zone below an even cut a (a multiple of 64) whose even class is zero: its odd class U evolves by
// U -> b/(1+y) + y U/(1+y) at each application, and S() is the parity of U now.
// The packed form is kept from one block to the next (24 Dec 2026): while `valid`, the list Z it stands for (w in a
// plain phase, k = 0; O in a crossing, k = 1) has the right length and the right letters from a on, and its letters
// below a are whatever they were: they are U.  sync() writes them back (before a save or a comparison), drop() also
// forgets the packed form (before anything else touches the list).  The passes over U use all OpenMP threads.
struct Bulk { size_t a=0,m=0,Q=0,mw=0,qw=0; int LB=0, k=-1; bool valid=false; W64 U; vector<uint8_t> F; vector<size_t> subs; vector<uint8_t> b;
  bool big()const{ return U.size()>16384; }   // small lists (the inner windows) are not worth a thread team
  inline u64 X(size_t i)const{ return _pdep_u64((U[i>>1]>>(32*(i&1)))&0xFFFFFFFFULL,OD); }
  // letters [lo, hi) of Z from U (lo, hi multiples of 64)
  void put(BV&Z,size_t lo,size_t hi)const{ if(hi<=lo) return; size_t i0=lo/64, cnt=(hi-lo)/64, g=Z.base+lo, w0=g>>6; int o=g&63; u64*za=Z.a.data();
    if(!o){
      #pragma omp parallel for schedule(static) if(big())
      for(size_t j=0;j<cnt;j++) za[w0+j]=X(i0+j);
    } else { za[w0]=(za[w0]&msk(o))|(X(i0)<<o);
      #pragma omp parallel for schedule(static) if(big())
      for(size_t j=1;j<cnt;j++) za[w0+j]=(X(i0+j-1)>>(64-o))|(X(i0+j)<<o);
      za[w0+cnt]=(za[w0+cnt]&~msk(o))|(X(i0+cnt-1)>>(64-o)); } }
  bool open(BV&Z,int k_,size_t a_,int LB_){ size_t Q_=(size_t)1<<LB_, m_=a_/2; if(m_<2*Q_) return false;
    if(valid&&k!=k_){ fprintf(stderr,"packed form of the other list still open\n"); abort(); }
    if(valid&&a_<=a){ put(Z,a_,a); }
    else { size_t i0=valid?a/64:0, i1=a_/64; long bad=0;
      #pragma omp parallel for schedule(static) reduction(+:bad) if(big())
      for(size_t i=i0;i<i1;i++) if(Z.get64(i*64)&EV) bad++;
      if(bad){ badclass++; return false; }
      size_t w0=i0/2; size_t un=(m_+63)/64; if(un>U.capacity()&&un>BV::BIGW) U.reserve(un+un/16); U.resize(un); if(i0&1){ U[w0]|=_pext_u64(Z.get64(i0*64),OD)<<32; w0++; }
      #pragma omp parallel for schedule(static) if(big())
      for(size_t w=w0;w<(i1+1)/2;w++){ u64 u=_pext_u64(Z.get64(2*w*64),OD); if(2*w+1<i1) u|=_pext_u64(Z.get64((2*w+1)*64),OD)<<32; U[w]=u; } }
    a=a_; m=m_; mw=(m+63)/64; U.resize(mw); if(m&63) U[mw-1]&=msk(m&63); valid=true; k=k_; LB=LB_; Q=Q_; qw=Q/64;
    // V[e] = XOR_t U[m-Q+e-tQ]: fold U with period Q (whole words, Q is a multiple of 64), then turn by m mod Q
    W64 V(qw,0); size_t nb=(mw+qw-1)/qw;
    #pragma omp parallel if(big())
    { W64 Vl(qw,0);
      #pragma omp for schedule(static) nowait
      for(size_t bq=0;bq<nb;bq++){ size_t w0=bq*qw, len=min(qw,mw-w0); const u64*up=&U[w0]; u64*vp=Vl.data(); for(size_t x=0;x<len;x++) vp[x]^=up[x]; }
      #pragma omp critical
      for(size_t w=0;w<qw;w++) V[w]^=Vl[w]; }
    F.assign(Q,0); for(size_t e=0;e<Q;e++) F[e]=gb(V,(m+e)&(Q-1));
    for(int t=0;t<LB;t++){ size_t bit=(size_t)1<<t; for(size_t r=0;r<Q;r++) if(r&bit) F[r]^=F[r^bit]; }
    size_t ml=m&(Q-1); subs.clear(); for(size_t d=ml;d;d=(d-1)&ml) subs.push_back(d); reverse(subs.begin(),subs.end()); b.clear(); return true; }
  bool full()const{ return b.size()>=Q; }
  int S()const{ long long J=b.size(); int s=F[Q-1-J]; for(size_t d:subs){ if((long long)d>J) break; s^=b[J-d]; } return s; }
  // U after the J bounces of b: y^J (1+y)^(Q-J) U / (1+y^Q) + the periodic part
  void advance(){ size_t J=b.size(); if(!J) return; size_t ex=Q-J;
    { // y^J (1+y)^ex U in place: every thread goes through its own range from the top down in chunks, so the H words a chunk
      // reads below itself are still the old ones; only the H words below each range are copied first
      const size_t H=2*qw+2, CH=max<size_t>(16384,8*qw); size_t jw=J>>6; int jb=J&63; int T=big()?omp_get_max_threads():1;
      vector<size_t> R(T+1); vector<W64> HL(T); for(int t=0;t<=T;t++) R[t]=mw/T*t+(t==T?mw%T:0);
      for(int t=0;t<T;t++){ HL[t].assign(H,0); size_t r=R[t]; for(size_t h=0;h<H;h++) if(r+h>=H) HL[t][h]=U[r+h-H]; }
      #pragma omp parallel for schedule(static,1) num_threads(T) if(T>1)
      for(int th=0;th<T;th++){ size_t r0=R[th]; W64 buf(H+min(CH,R[th+1]-r0));
        for(size_t hi=R[th+1];hi>r0;){ size_t s0=hi-r0>CH?hi-CH:r0, len=hi-s0, tot=H+len; hi=s0;
          // buf[i] = old U[s0-H+i]
          size_t fromHL = s0-r0>=H ? 0 : H-(s0-r0);      // that many words come from below the range
          if(fromHL) memcpy(&buf[0],&HL[th][H-fromHL],fromHL*8);
          memcpy(&buf[fromHL],&U[s0+fromHL-H],(tot-fromHL)*8);
          for(int t=0;t<LB;t++) if((ex>>t)&1){ size_t sh=(size_t)1<<t, ws=sh>>6; int bs=sh&63;
            if(bs){ for(size_t i=tot;i-->0;){ u64 x=buf[i]<<bs; if(i>=1) x|=buf[i-1]>>(64-bs); buf[i]^=x; } }
            else { for(size_t i=tot;i-->ws;) buf[i]^=buf[i-ws]; } }
          if(jb){ for(size_t i=0;i<len;i++) U[s0+i]=(buf[H+i-jw]<<jb)|(buf[H+i-jw-1]>>(64-jb)); }
          else { for(size_t i=0;i<len;i++) U[s0+i]=buf[H+i-jw]; } } } }
    // the periodic part C = sum_i b_i (y/(1+y))^(J-1-i) / (1+y) mod y^Q: its coefficient at n is the XOR of the
    // c_k = b_(J-1-k) with k a submask of n (Lucas), the same subset-sum transform as for F, here on packed words
    W64 C(qw,0); for(size_t k=0;k<J;k++) if(b[J-1-k]) C[k>>6]|=1ULL<<(k&63);
    { static const u64 MK[6]={0x5555555555555555ULL,0x3333333333333333ULL,0x0F0F0F0F0F0F0F0FULL,0x00FF00FF00FF00FFULL,0x0000FFFF0000FFFFULL,0x00000000FFFFFFFFULL};
      for(int t=0;t<6&&t<LB;t++) for(size_t w=0;w<qw;w++) C[w]^=(C[w]&MK[t])<<(1<<t);
      for(int t=6;t<LB;t++){ size_t bw=(size_t)1<<(t-6); for(size_t w=0;w<qw;w++) if(w&bw) C[w]^=C[w^bw]; } }
    for(size_t w=0;w<qw&&w<mw;w++) U[w]^=C[w];
    // division by 1 + y^Q: the qw word columns do not depend on each other
    if(!big()||qw<64){ for(size_t w=qw;w<mw;w++) U[w]^=U[w-qw]; }
    else {
      #pragma omp parallel
      { size_t T=omp_get_num_threads(), t=omp_get_thread_num(), x0=qw/8*t/T*8, x1=t+1==T?qw:qw/8*(t+1)/T*8;
        for(size_t r=qw;r<mw;r+=qw){ size_t e=min(r+x1,mw); for(size_t w=r+x0;w<e;w++) U[w]^=U[w-qw]; } } }
    if(m&63) U[mw-1]&=msk(m&63); }
  // the list's letters from a on become Wd
  void top(BV&Z,const BV&Wd)const{ Z.pop_back(Z.n-a); Z.appendRange(Wd,0,Wd.n); }
  void sync(BS&st)const{ if(valid) put(k==1?st.O:st.w,0,a); }
  void drop(BS&st){ sync(st); valid=false; if(U.size()>BV::BIGW) W64().swap(U); }   // an exact bounce needs the room
};
static Bulk CB;
// the cut is a multiple of 4096 for the larger blocks, so that S() has few terms (m mod Q is a multiple of Q/16 for LB >= 15)
static inline size_t cutMask(int LB){ size_t q=((size_t)1<<LB)/8; return max<size_t>(q?q-1:0,LB>=13?4095:63); }
static void bvFromBytes(BV&o,const vector<uint8_t>&v){ o.clear(); for(uint8_t x:v) o.push_back(x); }
// Block of plain bounces (T -> T).  The window (positions >= a) runs the exact bit-parallel sweep: inside it
// t[k] = 1 ^ P ^ pre_k = 1 ^ parity(window) ^ (prefix inside the window), so S only enters P.
static vector<array<long long,3>> NWEV;
static BV WN;
// The same trick again inside the window (25 Dec 2026).  The window of a block is itself a zone: its next value depends on
// the window alone (S only enters P), so it can be split at an inner even cut, with an inner bulk and a smaller window that
// the scans run over; and that window once more.  Level 0 is the list itself: bulk LV[0] = CB with block size 2^LB, window
// WS[0]; level 1 splits WS[0] (2^LBM, only if LB > LBM > LBI), the last level has block size 2^LBI.  Per bounce the scan
// gives the parity of the last window, each level adds S() of its bulk and records the bit, and level 0 gives P.  A bounce
// that a level cannot do is left to the plain scan of the window above it.  LBI=0 turns all of this off, LBM=0 the middle.
static int LBI=getenv("LBI")?atoi(getenv("LBI")):12, LBM=getenv("LBM")?atoi(getenv("LBM")):15;
static Bulk CI1, CI2; static Bulk*const LV[3]={&CB,&CI1,&CI2}; static BV WS[3];
struct Nest { int lb[3]; int top; bool far; BS&st; Ctr&c; long long Jmax, J=0, retry[3]={0,0,0}; int p; size_t zmax; bool emptied=false; size_t off=0;
  Nest(BS&st_,Ctr&c_,int LB,long long Jm,bool far_):far(far_),st(st_),c(c_),Jmax(Jm),p(st_.p),zmax(c_.zmax){ lb[0]=LB; top=0; if(LBM&&LBI&&LB>LBM&&LBM>LBI) lb[++top]=LBM; if(LBI&&lb[top]>LBI) lb[++top]=LBI; CI1.valid=CI2.valid=false; }
  bool can(int d)const{ if(J>=Jmax) return false; for(int i=0;i<=d;i++) if(LV[i]->full()) return false; return true; }
  void close(int d){ if(LV[d]->valid){ LV[d]->put(WS[d-1],0,LV[d]->a); LV[d]->valid=false; } }
  bool open(int d){ BV&W=WS[d-1]; int L=lb[d]; size_t margin=far?(size_t)6<<L:MARGIN; if(J<retry[d]||W.n<margin+((size_t)4<<L)+cutMask(L)+64) return false;
    if(!LV[d]->open(W,far?1:0,(W.n-margin)&~cutMask(L),L)) return false; WS[d].clear(); WS[d].appendRange(W,LV[d]->a,W.n); return true; }
  // with a blank end (r = 0): count the turn and look for its witness, once the zeros at the near end are gone
  void turn(){ if(!st.r){ if(c.k>=0) c.k++; c.tot++; if(!witnessTop(st.s)){ c.nw++; NWEV.push_back({J-1,c.k,(long long)st.s.n}); } } }
  size_t base(int d)const{ size_t x=0; for(int i=0;i<=d;i++) x+=LV[i]->a; return x; }
  void strip(BV&W){ size_t z=tz_back(W); for(size_t j=0;j<z;j++) WN.push_front(0); W.pop_back(z); }
  // one bounce with the scan over the window of level d; false: not plain -> plain (or crossing -> crossing) there
  bool bounce(int d){ BV&W=WS[d]; size_t where=0; int pw,e=0;
    if(!far){ startOut(NW,true); int cls=scanW(W,1,NW,true,st.s,where,pw,e); if(!cls) return false;
      applyRest(st,cls,where,true); swap(W,NW); int pin=pw; for(int i=d;i>=0;i--){ pin^=LV[i]->S(); LV[i]->b.push_back(1^pin); }
      p^=1^pin; J++; emit(pin); zmax=max(zmax,base(d)+W.n); return true; }
    int q=1^WN.parity(), po=0;
    if(q){ if(W.n==0||!W.back()) return false; } else { startOut(NO,true); size_t wh; int e1=0; int c1=scanW(W,0,NO,false,st.s,wh,po,e1); if(c1||e1) return false; }
    startOut(NW,false); int cls=scanW(WN,1,NW,true,st.s,where,pw,e); if(!cls) return false;
    if(q){ W.set(W.n-1,0); emit(0); } else { swap(W,NO); int pin=po; for(int i=d;i>=0;i--){ pin^=LV[i]->S(); LV[i]->b.push_back(pin); } p^=pin; emit(pin); }
    applyRest(st,cls,where,true); swap(WN,NW); J++; c.kinds[1]++; strip(W); zmax=max(zmax,base(d)+W.n+WN.n);
    if(W.n) turn(); else if(d==0) emptied=true; return true; }
  // bounces with the scans over the window of level d or deeper, until a block above is full, the window is used up or a
  // bounce cannot be done; the bulks below level d are closed again at the end
  void run(int d){
    while(can(d)&&!emptied&&(!far||WS[d].n>=(d?128:1))){
      if(d<top&&open(d+1)){ long long J0=J; run(d+1);
        if(J>J0){ LV[d+1]->advance(); LV[d+1]->top(WS[d],WS[d+1]);
          if(far&&WS[d+1].n==0){ close(d+1); strip(WS[d]); if(WS[d].n) turn(); else if(d==0) emptied=true; }   // the zeros at the near end may go on below the inner cut
          continue; }
        retry[d+1]=J+((long long)1<<(lb[d+1]>12?lb[d+1]-5:8)); }
      if(d<top) close(d+1);
      if(!bounce(d)){ if(d==0) aborts++; break; } }
    if(d<top) close(d+1); }
};
static long long blockT(BS&st,int LB,long long Jmax,Ctr&c){
  if(st.k!=0) return 0; size_t n=st.w.n; if(n<MARGIN+256) return 0;
  while(LB>9&&n<MARGIN+((size_t)5<<LB)) LB--;   // a list too short for this block size gets a smaller one
  Bulk&B=CB; relax(); if(!B.open(st.w,0,(n-MARGIN)&~cutMask(LB),LB)) return 0; size_t a=B.a;
  WS[0].clear(); WS[0].appendRange(st.w,a,n);
  Nest N(st,c,LB,Jmax,false); N.run(0); long long J=N.J; if(J==0) return 0;
  B.advance(); B.top(st.w,WS[0]); st.s.tighten(); st.p=N.p; c.kinds[0]+=J; c.zmax=N.zmax; jumps++; jumped+=J; return J;
}
// Block of crossing bounces (T2 -> T2, near end 1 or blank): the far part O is the bulk, its near end (positions >= a) and the
// near part N run the exact bit-parallel bounce.
// With r = 0 (blank end) every turn of the block is a blank-end crossing turn: the block counts them and checks the
// witness after each one as the exact loop does (no-witness events go to NWEV as {turn index in block, c.k, |s|}).
static long long blockT2(BS&st,int LB,long long Jmax,Ctr&c){
  NWEV.clear(); if(st.k!=1) return 0; Ctr c0=c; size_t n=st.O.n;
  while(LB>9&&n<((size_t)12<<LB)) LB--;
  size_t M2=max(MARGIN,(size_t)((getenv("W2")?atof(getenv("W2")):6.0)*((size_t)1<<LB))); if(n<M2+256) return 0;
  Bulk&B=CB; relax(); if(!B.open(st.O,1,(n-M2)&~cutMask(LB),LB)) return 0; size_t a=B.a;
  WS[0].clear(); WS[0].appendRange(st.O,a,n); WN.clear(); WN.appendRange(st.w,0,st.w.n);
  Nest N(st,c,LB,Jmax,true); N.run(0); long long J=N.J; bool emptied=N.emptied; if(J==0){ c=c0; NWEV.clear(); return 0; }
  B.advance(); B.top(st.O,WS[0]); st.O.tighten(); swap(st.w,WN); st.p=N.p; if(emptied||WS[0].n<64) B.drop(st); canon(st);
  if(emptied&&st.k==1&&!st.r){ if(c.k>=0) c.k++; c.tot++; if(!witnessTop(st.s)){ c.nw++; NWEV.push_back({J-1,c.k,(long long)st.s.n}); } }
  c.zmax=N.zmax; jumps2++; jumped2+=J; return J;
}

// A longrun checkpoint in parts (24 Dec 2026: project storage takes no file over 512 MB).  The state file `pre` of
// save() is cut into pre.000, pre.001, ... of PARTMB megabytes (default 384), and pre.idx names their number, the
// total size and a checksum; an old single file `pre` is still read.
static u64 cksum(u64 h,const unsigned char*p,size_t n){ for(size_t i=0;i<n;i++){ h^=p[i]; h*=0x100000001b3ULL; } return h; }
static string partName(const string&d,const string&pre,int k){ char bb[16]; snprintf(bb,16,".%03d",k); return d+"/"+pre+bb; }
static void saveParts(const string&d,const string&pre,const BS&st,const Ctr&c){
  size_t PART=(size_t)(getenv("PARTMB")?atol(getenv("PARTMB")):384)<<20; string full=d+"/"+pre+".full.tmp"; save(full.c_str(),st,c);
  FILE*in=fopen(full.c_str(),"rb"); if(!in){ perror("saveParts"); exit(6); } vector<unsigned char> buf(8<<20); u64 h=0xcbf29ce484222325ULL; size_t tot=0; int k=0; FILE*out=nullptr; size_t inpart=0;
  for(;;){ size_t want=min(buf.size(),PART-inpart); size_t got=fread(buf.data(),1,want,in); if(!got) break;
    if(!out){ out=fopen((partName(d,pre,k)+".tmp").c_str(),"wb"); if(!out){ perror("saveParts"); exit(6); } }
    if(fwrite(buf.data(),1,got,out)!=got){ perror("saveParts"); exit(6); } h=cksum(h,buf.data(),got); tot+=got; inpart+=got;
    if(inpart==PART){ fclose(out); out=nullptr; rename((partName(d,pre,k)+".tmp").c_str(),partName(d,pre,k).c_str()); k++; inpart=0; } }
  if(out){ fclose(out); rename((partName(d,pre,k)+".tmp").c_str(),partName(d,pre,k).c_str()); k++; }
  fclose(in); for(int j=k;;j++){ if(remove(partName(d,pre,j).c_str())!=0) break; } remove((d+"/"+pre).c_str());
  FILE*f=fopen((d+"/"+pre+".idx.tmp").c_str(),"w"); fprintf(f,"parts %d bytes %zu sum %llu\n",k,tot,(unsigned long long)h); fclose(f); rename((d+"/"+pre+".idx.tmp").c_str(),(d+"/"+pre+".idx").c_str());
  remove(full.c_str()); }
// 1 loaded, 0 nothing there, -1 parts that do not fit their index
static int loadParts(const string&d,const string&pre,BS&st,Ctr&c){
  FILE*f=fopen((d+"/"+pre+".idx").c_str(),"r");
  if(!f){ FILE*t=fopen((d+"/"+pre).c_str(),"rb"); if(!t) return 0; fclose(t); load((d+"/"+pre).c_str(),st,c); return 1; }
  int k=0; size_t tot=0; unsigned long long hs=0; int ok=fscanf(f,"parts %d bytes %zu sum %llu",&k,&tot,&hs); fclose(f); if(ok!=3) return -1;
  string full=d+"/"+pre+".full.tmp"; FILE*out=fopen(full.c_str(),"wb"); if(!out) return -1; vector<unsigned char> buf(8<<20); u64 h=0xcbf29ce484222325ULL; size_t got_tot=0;
  for(int j=0;j<k;j++){ FILE*in=fopen(partName(d,pre,j).c_str(),"rb"); if(!in){ fclose(out); remove(full.c_str()); return -1; }
    size_t got; while((got=fread(buf.data(),1,buf.size(),in))>0){ fwrite(buf.data(),1,got,out); h=cksum(h,buf.data(),got); got_tot+=got; } fclose(in); }
  fclose(out); if(got_tot!=tot||h!=(u64)hs){ remove(full.c_str()); return -1; }
  load(full.c_str(),st,c); remove(full.c_str()); return 1; }
int main(int argc,char**argv){
  string mode=argv[1]; BS st; byt::St b; char X; startState(st,b,X);
  int LB=getenv("LB")?atoi(getenv("LB")):13; int LB2=getenv("LB2")?atoi(getenv("LB2")):LB;   // block size exponent for crossing blocks if(getenv("MARGIN")) MARGIN=atol(getenv("MARGIN"));
  if(mode=="test"){ long long K=atoll(argv[2]); size_t MIN=argc>3?atol(argv[3]):4096; Ctr c;
    BS ex=st; long long i=0; long long cmp=0;
    while(i<K){ long long J=0; if(st.w.n>=MIN&&st.k==0) J=blockT(st,LB,K-i,c); else if(st.k==1&&st.O.n>=MIN&&!getenv("NOT2")) J=blockT2(st,LB2,K-i,c);
      if(J>0){ for(long long r=0;r<J;r++){ if(!step1(ex)){ printf("exact fails inside block at %lld\n",i+r); return 1; } }
        i+=J; cmp++; CB.sync(st); if(getenv("DROP")&&cmp%atoi(getenv("DROP"))==0) CB.drop(st); if(!sameSt(toByte(st),toByte(ex))){ printf("MISMATCH after block ending at list step %lld (J=%lld)\n",i,J); return 1; } }
      else { CB.drop(st); if(!step1(st)){ puts("fail"); return 1; } step1(ex); i++; } }
    printf("test ok: %lld list steps, %lld blocks compared, %lld bounces jumped (%lld in crossings), %lld aborts, %lld bad-class refusals\n",K,cmp,jumped+jumped2,jumped2,aborts,badclass); return 0; }
  if(mode=="lr"){ // longrun checkpoint contract (notes/long-runs.md): $LR_CKPT/state.bin (same format as startlist), EVENTS, PROGRESS, RESULT
    long long K=atoll(argv[2]); string d=getenv("LR_CKPT")?getenv("LR_CKPT"):"."; string ckf=d+"/state.bin"; Ctr c;
    if(loadParts(d,"state.bin",st,c)<0){ fprintf(stderr,"checkpoint parts do not fit their index\n"); return 5; }
    size_t MIN=getenv("MIN")?atol(getenv("MIN")):20000; string evs; { FILE*f=fopen((d+"/EVENTS").c_str(),"r"); if(f){ char bb[512]; while(fgets(bb,512,f)) evs+=bb; fclose(f);} }
    auto wr=[&](const string&nm,const string&txt){ string t=d+"/"+nm+".tmp"; FILE*f=fopen(t.c_str(),"w"); fputs(txt.c_str(),f); fclose(f); rename(t.c_str(),(d+"/"+nm).c_str()); };
    auto prog=[&](const char*extra){ char bb[512]; snprintf(bb,512,"start %c list step %lld T %lld T2 %lld EO %lld zone %zu |O| %zu |s| %zu blank-end crossing turns %lld no-witness %lld %s\n",X,c.i,c.kinds[0],c.kinds[1],c.kinds[2],c.zmax,st.O.n,st.s.n,c.tot,c.nw,extra); wr("PROGRESS",bb); };
    auto ckpt=[&](){ CB.sync(st); saveParts(d,"state.bin",st,c); wr("EVENTS",evs); prog(""); char cb[64]; snprintf(cb,64,"%lld\n",c.i); wr("COMMIT",cb); };   // COMMIT last: the parts belong together
    auto tl=chrono::steady_clock::now();
    while(c.i<K){
      if(st.k==2){ c.eo++; c.k=0; string pf; for(size_t j=0;j<16&&j<st.w.n;j++) pf+=char(48+st.w.get(st.w.n-1-j)); char bb[300];
        snprintf(bb,300,"list step %lld: E reads the last 1, %s, zone %zu letters, p %d, near %s\n",c.i,st.zk?"during a crossing":"no crossing",st.w.n,st.p,pf.c_str()); evs+=bb; }
      long long J=0; if(st.k==0&&st.w.n>=MIN) J=blockT(st,LB,K-c.i,c); else if(st.k==1&&st.O.n>=MIN) J=blockT2(st,LB2,K-c.i,c);
      if(J>0){ for(auto&e:NWEV){ char bb[200]; snprintf(bb,200,"  no witness: list step %lld, bounce %lld after it, |s| = %lld\n",c.i+e[0],e[1],e[2]); evs+=bb; } c.i+=J; }
      else { CB.drop(st); if(!step1(st)){ saveParts(d,"fail.bin",st,c); char bb[256]; snprintf(bb,256,"DANGER at list step %lld: %s\n",c.i,dmsg.c_str()); evs+=bb; wr("RESULT",evs); ckpt(); prog("FAILED"); return 0; }
        c.kinds[st.k]++; c.zmax=max(c.zmax,st.w.n+st.O.n);
        if(st.k==1&&!st.r){ if(c.k>=0) c.k++; c.tot++; if(!witnessTop(st.s)){ c.nw++; char bb[200]; snprintf(bb,200,"  no witness: list step %lld, bounce %lld after it, |s| = %zu\n",c.i,c.k,st.s.n); evs+=bb; } }
        c.i++; }
      if(chrono::duration<double>(chrono::steady_clock::now()-tl).count()>240){ ckpt(); tl=chrono::steady_clock::now(); }
    }
    ckpt(); char bb[128]; snprintf(bb,128,"no failure of astep in %lld list steps\n",K); wr("RESULT",evs+bb); prog("DONE"); return 0; }
  if(mode=="ckload"){ string d=getenv("LR_CKPT")?getenv("LR_CKPT"):"."; Ctr c; int r=loadParts(d,argc>4?argv[4]:"state.bin",st,c); if(r==0) return 0;
    if(r<0){ puts("checkpoint parts do not fit their index: BAD"); return 1; }
    bool ok=st.k>=0&&st.k<=2&&(st.p|st.r|st.zk)<=1&&c.i>=0&&c.kinds[0]+c.kinds[1]+c.kinds[2]==c.i&&c.zmax>=st.w.n+st.O.n;
    printf("checkpoint list step %lld: %s\n",c.i,ok?"ok":"BAD"); if(ok&&argc>3&&string(argv[3])!="-") save(argv[3],st,c);   // ckload 0 out.bin [name]: also write it as one file
    return ok?0:1; }
  if(mode=="tm"){ long long H=atoll(argv[2]); Ctr c0; load(argv[3],st,c0); byt::St bb=toByte(st); long long r=byt::runTM(bb,H);
    printf("list step %lld, state k=%d, |w| %zu |O| %zu |s| %zu: %s %lld\n",c0.i,st.k,st.w.n,st.O.n,st.s.n,r>=0?"the machine halts after":(r==-2?"tape overflow after":"no halt within"),r>=0?r:H); return 0; }
  if(mode=="run"){ long long K=atoll(argv[2]); const char*ck=argc>3?argv[3]:nullptr; Ctr c; if(argc>4) load(argv[4],st,c);
    long long HS=c.i; auto wh=[&](){ if(!getenv("HINT")) return; FILE*f=fopen(getenv("HINT"),"wb"); long long hd[2]={HS,(long long)HN}; fwrite(hd,8,2,f); fwrite(HB.data(),8,HB.size(),f); fclose(f); };
    size_t MIN=getenv("MIN")?atol(getenv("MIN")):200000; auto t0=chrono::steady_clock::now(), tl=t0; long long nextp=(c.i/1000000+1)*1000000;
    while(c.i<K){
      if(st.k==2){ c.eo++; c.k=0; string pf; for(size_t j=0;j<16&&j<st.w.n;j++) pf+=char(48+st.w.get(st.w.n-1-j));
        printf("list step %lld: E reads the last 1, %s, zone %zu letters, p %d, near %s\n",c.i,st.zk?"during a crossing":"no crossing",st.w.n,st.p,pf.c_str()); fflush(stdout); }
      long long J=0; if(st.k==0&&st.w.n>=MIN) J=blockT(st,LB,K-c.i,c); else if(st.k==1&&st.O.n>=MIN) J=blockT2(st,LB2,K-c.i,c);
      if(J>0){ for(auto&e:NWEV) printf("  no witness: step %lld, bounce %lld after it, |s| = %lld\n",c.i+e[0],e[1],e[2]); c.i+=J; }
      else { CB.drop(st); if(!step1(st)){ printf("DANGER at %lld: %s\n",c.i,dmsg.c_str()); fflush(stdout); if(ck) save((string(ck)+".fail").c_str(),st,c); wh(); return 1; }
        emit(g_hint); c.kinds[st.k]++; c.zmax=max(c.zmax,st.w.n+st.O.n);
        if(st.k==1&&!st.r){ if(c.k>=0) c.k++; c.tot++; if(!witnessTop(st.s)){ c.nw++; printf("  no witness: step %lld, bounce %lld after it, |s| = %zu\n",c.i,c.k,st.s.n); } }
        c.i++; }
      if(c.i>=nextp||c.i>=K){ nextp+=1000000; double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
        printf("%lld steps: T %lld, T2 %lld, EO %lld; largest zone %zu; zone %zu |O| %zu |s| %zu; blank-end crossing turns %lld, no witness %lld; jumped %lld in %lld blocks, %lld in %lld crossing blocks (%lld aborts, %lld refusals); %.0f s\n",
          c.i,c.kinds[0],c.kinds[1],c.kinds[2],c.zmax,st.w.n,st.O.n,st.s.n,c.tot,c.nw,jumped,jumps,jumped2,jumps2,aborts,badclass,el); fflush(stdout); }
      if(ck&&chrono::duration<double>(chrono::steady_clock::now()-tl).count()>600){ CB.sync(st); save(ck,st,c); tl=chrono::steady_clock::now(); }
    }
    CB.sync(st); if(ck) save(ck,st,c); wh(); return 0; }
}
