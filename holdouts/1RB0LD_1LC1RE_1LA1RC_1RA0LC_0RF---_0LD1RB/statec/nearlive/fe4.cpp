// fe.cpp: fast exact simulator for DeepMind's table 1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RF---_0LD1RA (mirrored, "qi" in
// cryptids), started in state C. Three kinds of move, all exact:
//   raw   : one Turing machine step;
//   shift : crossing a run w^n by a translation-invariant period found by local simulation (Marxen-Buntrock style
//           shift rule, checked on the actual cells: same state and same window behind the head at two consecutive
//           copy boundaries, and the head never goes below the window in between);
//   batch : DeepMind's side-call batch .b (qC_many with one segment), using their counter rules qF/qZ_open, which are
//           proved in cryptids (BusyBeaver/BB6/NonHalt/M_1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RFHHH_0LD1RA.lean).
// Tape: two stacks of runs (word, count); words are stored left to right; stack tops are next to the head.
#include <gmpxx.h>
#include <bits/stdc++.h>
using namespace std;
#include "rz.h"
typedef vector<uint8_t> Wd;

// ---------------- words
static vector<Wd> WORDS; static map<Wd,int> WID;
int wid(const Wd& w){ auto it=WID.find(w); if(it!=WID.end()) return it->second; int i=WORDS.size(); WORDS.push_back(w); WID[w]=i; return i; }
static int C0,C1,WW;
static Wd Wdm={1,0,1,1,1,1,1,1,1};
static Wd Ucells={1,0,0,1,0,1,0,1,0,1,0};

// ---------------- machine (qi): QI[q][b] = (q2, write, moveRight) ; q2=-1 halt
struct Tr{int q2,w,mr;};
static Tr QI[6][2]={{{1,1,0},{4,1,0}},{{2,1,1},{1,1,0}},{{0,1,0},{3,0,1}},{{2,1,0},{1,0,1}},{{5,0,0},{-1,0,0}},{{3,0,1},{0,1,0}}};

struct Item{int w; Z n;};
// stack with pooled entries (popping does not free the big-number storage)
struct Stk{
    vector<Item> v; size_t n=0;
    size_t size() const { return n; } bool empty() const { return n==0; }
    Item& back(){ return v[n-1]; } const Item& back() const { return v[n-1]; }
    Item& operator[](size_t i){ return v[i]; } const Item& operator[](size_t i) const { return v[i]; }
    void pop_back(){ n--; }
    void push_back(const Item& x){ if(n<v.size()){ v[n].w=x.w; v[n].n=x.n; } else v.push_back(x); n++; }
    void push_back(Item&& x){ if(n<v.size()){ v[n].w=x.w; zswap(v[n].n,x.n); } else v.push_back(std::move(x)); n++; }
    void pushWN(int w,const Z& z){ if(n<v.size()){ v[n].w=w; v[n].n=z; } else v.push_back(Item{w,z}); n++; }
    void pushWsi(int w,long z){ if(n<v.size()){ v[n].w=w; v[n].n=Z(z); } else v.push_back(Item{w,Z(z)}); n++; }
    void resize(size_t k){ if(k<=n) n=k; else { while(n<k) pushWsi(0,0); } }
    void clear(){ n=0; }
    Item* begin(){ return v.data(); } Item* end(){ return v.data()+n; }
    const Item* begin() const { return v.data(); } const Item* end() const { return v.data()+n; }
    void eraseAt(size_t k){ for(size_t i=k;i+1<n;i++){ swap(v[i].w,v[i+1].w); zswap(v[i].n,v[i+1].n); } n--; }
};
struct Tape{ Stk L,R; int q; bool dR; };

// statistics
static unsigned long long nraw=0,nshift=0,nbatch=0,nterms=0,nfold=0;
static Z steps=0; static bool steps_known=true;

// ---------------- stack primitives. side 0 = L, side 1 = R.
// For R the top item is leftmost, its cells read left-to-right going away from head.
// For L the top item is rightmost, its cells read right-to-left going away from head.
static inline Stk& S(Tape&t,int side){ return side?t.R:t.L; }
// cell of item word nearest to head, k-th away (0-based)
static inline uint8_t cellAway(const Wd&w,int side,int k){ return side? w[k] : w[w.size()-1-k]; }

// absorb single cells adjacent to the topmost run into that run (both from above and from below)
static inline bool isCellItem(const Item& it){ return WORDS[it.w].size()==1; }
// remove 'cnt' cells from the single-cell items in index range going from 'from' in direction dir (+1 up / -1 down)
static void removeCells(Stk& st,int from,int dir,int cnt){
    int i=from;
    vector<int> kill;
    while(cnt>0){ long c=st[i].n.get_si(); long take= c<cnt? c: cnt; st[i].n-=take; cnt-=take; if(st[i].n==0) kill.push_back(i); i+=dir; }
    sort(kill.rbegin(),kill.rend()); for(int k:kill) st.eraseAt(k);
}
void fold(Stk& st,int side){
    for(int guard=0;guard<64;guard++){
        int top=(int)st.size()-1; int i=top; long S_=0;
        while(i>=0 && isCellItem(st[i])){ if(st[i].n>256) return; S_+=st[i].n.get_si(); if(S_>256) return; i--; }
        if(i<0) return;
        const Wd& v=WORDS[st[i].w]; int L=v.size();
        bool did=false;
        // (a) from above: region cells r_0..r_{S-1} (r_{S-1} adjacent to run); need r_{S-L+k}==cellAway(v,side,k)
        if(S_>=L){
            // cells adjacent to the run, walking up from i+1
            static Wd adj; adj.clear(); for(int j=i+1;j<=top && (int)adj.size()<L;j++){ long c=st[j].n.get_si(); for(long r=0;r<c && (int)adj.size()<L;r++) adj.push_back(WORDS[st[j].w][0]); }
            // adj[0] = r_{S-1}, adj[k]=r_{S-1-k}; r_{S-L+k} = adj[L-1-k]
            bool ok=true; for(int k=0;k<L&&ok;k++) if(adj[L-1-k]!=cellAway(v,side,k)) ok=false;
            if(ok){ st[i].n+=1; removeCells(st,i+1,+1,L); nfold++; did=true; }
        }
        if(!did){
            // (b) from below: b_0 adjacent (index i-1 downward); need b_k==cellAway(v,side,k)
            static Wd bel; bel.clear(); int j=i-1; while(j>=0 && isCellItem(st[j]) && (int)bel.size()<L){ long c= st[j].n>L? L: st[j].n.get_si(); for(long r=0;r<c && (int)bel.size()<L;r++) bel.push_back(WORDS[st[j].w][0]); j--; }
            if((int)bel.size()==L){ bool ok=true; for(int k=0;k<L&&ok;k++) if(bel[k]!=cellAway(v,side,k)) ok=false;
                if(ok){ st[i].n+=1; removeCells(st,i-1,-1,L); nfold++; did=true; } }
        }
        if(!did) return;
    }
}
void pushItem(Stk& st,int side,int w,const Z& n){
    if(n==0) return;
    if(st.empty() && WORDS[w].size()==1 && WORDS[w][0]==0) return; // blank beyond the end
    if(!st.empty() && st.back().w==w){ st.back().n+=n; }
    else st.pushWN(w,n);
    if(WORDS[w].size()>1) fold(st,side);
}
static inline void pushCell(Stk& st,int side,uint8_t b){ pushItem(st,side,b?C1:C0,1); }
static void pushCells(Stk& st,int side,const Wd& cs){ size_t i=0; while(i<cs.size()){ size_t j=i; while(j<cs.size()&&cs[j]==cs[i]) j++; pushItem(st,side,cs[i]?C1:C0,Z((long)(j-i))); i=j; } }
uint8_t popCell(Stk& st,int side){
    if(st.empty()) return 0;
    Item& it=st.back(); int w=it.w; const Wd ww=WORDS[w];
    if(it.n==1) st.pop_back(); else it.n-=1;
    if(ww.size()==1) return ww[0];
    // push remaining cells of this copy, farthest first
    int L=ww.size();
    for(int k=L-1;k>=1;k--){ uint8_t c=cellAway(ww,side,k); if(!st.empty()&&st.back().w==(c?C1:C0)) st.back().n+=1; else st.push_back(Item{c?C1:C0,1}); }
    return cellAway(ww,side,0);
}
// read first m cells away from head without modifying
void peekCells(const Stk& st,int side,int m,Wd& out){
    out.clear();
    for(int i=(int)st.size()-1;i>=0 && (int)out.size()<m;i--){
        const Wd& w=WORDS[st[i].w]; Z n=st[i].n;
        long reps = (n > m) ? m : n.get_si();
        for(long r=0;r<reps && (int)out.size()<m;r++) for(size_t k=0;k<w.size() && (int)out.size()<m;k++) out.push_back(cellAway(w,side,k));
    }
    while((int)out.size()<m) out.push_back(0);
}

// ---------------- raw step. returns false on halt.
bool rawStep(Tape& t){
    int side = t.dR?1:0;
    uint8_t b=popCell(S(t,side),side);
    Tr tr=QI[t.q][b];
    if(tr.q2<0){ pushCell(S(t,side),side,b); return false; }
    if(tr.mr){ pushCell(t.L,0,tr.w); t.dR=true; } else { pushCell(t.R,1,tr.w); t.dR=false; }
    t.q=tr.q2; nraw++; if(steps_known) steps+=1; fold(t.L,0); fold(t.R,1); return true;
}

// ---------------- watches (crossings of chosen long runs)
static bool WON=false; static Z WLO[2],WHI[2]; static int WCNT[2][2]; static bool WACT[2];
static inline void whook(int A,const Z& n){ for(int w=0;w<2;w++) if(WACT[w] && n>=WLO[w] && n<=WHI[w]) WCNT[w][A]++; }
// ---------------- shift rule
static int NMIN=12, KC=8, CTX=48, CTXS=24, RMAX=128;
static inline bool bigItem(const Item& it){ int L=WORDS[it.w].size(); int K=KC; if(K*L<16) K=(16+L-1)/L; int th= NMIN>K+2? NMIN: K+2; return it.n>=th; }
struct LRes{ bool ok; int q; int dpop; Wd pre; bool run; int vw; int j; Wd sig; long st0; long per; };
static unordered_map<string,LRes> SCACHE, RCACHE;
static unsigned long long nregion=0, chit=0, cmiss=0, rf_nobig=0, rf_big=0, rf_sim=0, rf_shiftfail=0;
static bool lSmall(Tape& t,int A,int lim){
    if(A!=1) return false; long tot=0;
    for(auto&it:t.L){ if(it.n>lim) return false; tot+=WORDS[it.w].size()*it.n.get_si(); if(tot>lim) return false; }
    return true;
}
// .b-point test inside a local simulation: cells left of head hx are U then blanks (only when all of L is in the context)
static inline bool bpoint(const vector<uint8_t>& tp,int off,int lo,int hx){
    if(hx-11<lo) return false;
    for(int k=0;k<11;k++) if(tp[hx-11+k+off]!=Ucells[k]) return false;
    for(int y=lo;y<hx-11;y++) if(tp[y+off]) return false;
    return true;
}
// local simulation for a run crossing (shift) ; wl = one copy in away order
static LRes simShift(int q0,int A,const Wd& wl,const Wd& ctx,bool Ls){
    LRes R; R.ok=false; int L=wl.size(); int K=KC; if(K*L<16) K=(16+L-1)/L;
    int N=CTX+K*L; vector<uint8_t> tp(N);
    for(int x=-CTX;x<0;x++) tp[x+CTX]=ctx[-x-1];
    for(int c=0;c<K;c++) for(int k=0;k<L;k++) tp[CTX+c*L+k]=wl[k];
    int q=q0,x=0; long st=0; int maxx=0, minx=0;
    vector<long> ti(K+1,-1); vector<int> qs(K+1,-1); vector<int> minafter(K+1,INT_MAX); vector<vector<uint8_t>> snap(K+1);
    int curmin=INT_MAX;
    while(st<200000){
        if(x<-CTX || x>=N-CTX) return R;
        uint8_t b=tp[x+CTX]; Tr tr=QI[q][b]; if(tr.q2<0) return R;
        tp[x+CTX]=tr.w; int mv = (tr.mr==1) == (A==1) ? +1 : -1;
        x+=mv; q=tr.q2; st++;
        if(x<minx) minx=x;
        if(q==3 && Ls && A==1 && (bpoint(tp,CTX,-CTX,x)||bpoint(tp,CTX,-CTX,x-1))) return R;
        if(x<curmin) curmin=x;
        if(x>maxx){ maxx=x; if(x%L==0){ int i=x/L; ti[i]=st; qs[i]=q; snap[i]=tp; if(i>=1) minafter[i-1]=curmin; curmin=x;
                if(i>=2){ int j=i-1;
                    if(qs[j]==qs[i]){
                        int P=j*L-minafter[j]; if(P<0) P=0;
                        bool ok = (j*L-P>=-CTX);
                        for(int y=0;y<P && ok;y++) if(snap[j][j*L-P+y+CTX]!=snap[i][i*L-P+y+CTX]) ok=false;
                        if(ok){
                            R.ok=true; R.q=qs[i]; R.j=j; R.run=true;
                            R.dpop = minx<0? -minx: 0;
                            for(int y=-R.dpop;y<j*L-P;y++) R.pre.push_back(snap[j][y+CTX]);
                            Wd v(L); for(int y=0;y<L;y++) v[y]=snap[i][j*L-P+y+CTX];
                            Wd va(L); for(int y=0;y<L;y++) va[y]= (A==1)? v[y] : v[L-1-y]; // B side absolute orientation
                            R.vw=wid(va);
                            for(int y=0;y<P;y++) R.sig.push_back(snap[j][j*L-P+y+CTX]);
                            R.st0=ti[j]; R.per=ti[i]-ti[j];
                            return R;
                        }
                    }
                }
                if(i>=K-1) return R;
            } }
    }
    return R;
}
static void applyLRes(Tape& t,int A,const LRes& r,const Z* n){
    int B=1-A; Stk& SA=S(t,A); Stk& SB=S(t,B);
    for(int y=0;y<r.dpop;y++) popCell(SB,B);
    pushCells(SB,B,r.pre);
    if(r.run){ Z m=*n-r.j; pushItem(SB,B,r.vw,m); if(steps_known){ steps+=r.st0; steps+=Z(r.per)*m; } }
    else if(steps_known) steps+=r.st0;
    pushCells(SB,B,r.sig);
    t.q=r.q; fold(SA,A); fold(SB,B);
}
bool tryShift(Tape& t){
    int A = t.dR?1:0, B=1-A;
    Stk& SA=S(t,A); Stk& SB=S(t,B);
    if(SA.empty()) return false;
    if(SA.back().n<NMIN) return false;
    int w=SA.back().w; const Wd w0=WORDS[w]; int L=w0.size();
    int K=KC; if(K*L<16) K=(16+L-1)/L;
    if(SA.back().n < K+2) return false;
    static Wd ctx; peekCells(SB,B,CTX,ctx);
    bool Ls=lSmall(t,A,CTX);
    string key; key.reserve(64); key.push_back((char)t.q); key.push_back((char)A); key.push_back((char)Ls);
    key.append((const char*)&w,sizeof(int)); for(uint8_t c:ctx) key.push_back((char)c);
    auto itc=SCACHE.find(key); LRes r;
    if(itc!=SCACHE.end()){ r=itc->second; chit++; }
    else { Wd wl(L); for(int k=0;k<L;k++) wl[k]=cellAway(w0,A,k); r=simShift(t.q,A,wl,ctx,Ls); SCACHE[key]=r; cmiss++; }
    if(!r.ok){ rf_shiftfail++; return false; }
    Z n=SA.back().n; SA.pop_back();
    if(WON) whook(A,n);
    applyLRes(t,A,r,&n); nshift++;
    return true;
}
// region macro: small items on the A side up to the next big run (or to the end of the tape, plus blanks).
// The head may leave the window on the A side (arrives at the big run) or on the B side (turns around).
struct RRes{ bool ok; int q; bool exitA; int dpop; Wd cells; long st; };
static unordered_map<string,RRes> RCACHE2;
static int REXTRA=40;
bool tryRegion(Tape& t){
    int A = t.dR?1:0, B=1-A;
    Stk& SA=S(t,A); Stk& SB=S(t,B);
    static Wd reg; reg.clear(); int nitems=0; bool found=false;
    for(int i=(int)SA.size()-1;i>=0;i--){
        if(bigItem(SA[i])){ found=true; break; }
        const Wd& w=WORDS[SA[i].w]; if(SA[i].n>RMAX){ rf_big++; return false; } long c=SA[i].n.get_si();
        if((long)reg.size()+c*(long)w.size()>RMAX){ rf_big++; return false; }
        for(long r=0;r<c;r++) for(size_t k=0;k<w.size();k++) reg.push_back(cellAway(w,A,k));
        nitems++;
    }
    if(found && reg.empty()){ rf_nobig++; return false; }
    static Wd ctx; peekCells(SB,B,CTXS,ctx);
    bool Ls=lSmall(t,A,CTXS);
    string key; key.reserve(CTXS+reg.size()+8); key.push_back((char)t.q); key.push_back((char)A); key.push_back((char)Ls); key.push_back((char)found);
    for(uint8_t c:ctx) key.push_back((char)c); key.push_back('|'); for(uint8_t c:reg) key.push_back((char)c);
    auto itc=RCACHE2.find(key); RRes r;
    if(itc!=RCACHE2.end()){ r=itc->second; chit++; }
    else {
        cmiss++; r.ok=false;
        int S_=reg.size(); int E= found? S_ : S_+REXTRA; int N=CTXS+E; vector<uint8_t> tp(N,0);
        for(int x=-CTXS;x<0;x++) tp[x+CTXS]=ctx[-x-1];
        for(int x=0;x<S_;x++) tp[x+CTXS]=reg[x];
        int q=t.q,x=0,minx=0; long st=0; int ex=0;
        while(st<100000){
            if(found && x==S_){ ex=1; break; }
            if(x<-CTXS){ ex=2; break; }
            if(x>=E){ ex=0; break; }
            uint8_t b=tp[x+CTXS]; Tr tr=QI[q][b]; if(tr.q2<0) break;
            tp[x+CTXS]=tr.w; int mv = (tr.mr==1) == (A==1) ? +1 : -1; x+=mv; q=tr.q2; st++;
            if(x<minx) minx=x;
            if(q==3 && Ls && A==1 && x>=-CTXS && (bpoint(tp,CTXS,-CTXS,x)||bpoint(tp,CTXS,-CTXS,x-1))){ ex=0; break; }
            if(q==3 && !found && A==0 && x>=-CTXS && x+11<E){ // left part (A side, higher x) = U then blanks?
                bool ok=true; for(int k=0;k<11&&ok;k++) if(tp[x+1+k+CTXS]!=Ucells[10-k]) ok=false;
                for(int y=x+12;y<E&&ok;y++) if(tp[y+CTXS]) ok=false;
                if(ok){ ex=0; break; } }
        }
        if(ex==1){ r.ok=true; r.exitA=true; r.q=q; r.dpop= minx<0? -minx:0; for(int y=-r.dpop;y<S_;y++) r.cells.push_back(tp[y+CTXS]); r.st=st; }
        else if(ex==2){ r.ok=true; r.exitA=false; r.q=q; r.dpop=CTXS;
            // cells for the A side, pushed farthest first: x from E-1 down to -CTXS ; trailing blanks at the far end are dropped by pushItem only if the stack is empty
            int hi=E-1; if(!found){ while(hi>=0 && tp[hi+CTXS]==0) hi--; } // nothing beyond the last nonblank when at the tape end
            if(found) hi=S_-1;
            for(int y=hi;y>=-CTXS;y--) r.cells.push_back(tp[y+CTXS]); r.st=st; }
        RCACHE2[key]=r;
    }
    if(!r.ok){ rf_sim++; return false; }
    for(int i=0;i<nitems;i++) SA.pop_back();
    for(int y=0;y<r.dpop;y++) popCell(SB,B);
    if(r.exitA){ pushCells(SB,B,r.cells); }
    else { pushCells(SA,A,r.cells); t.dR=!t.dR; }
    if(steps_known) steps+=r.st;
    fold(SA,A); fold(SB,B);
    t.q=r.q; nregion++;
    return true;
}

// ---------------- DeepMind's counter digits
static Wd Q0[22]; static int DIGORD[22]={2,4,0,3,5,1,10,20,8,11,12,14,18,21,9,13,15,16,19,7,6,17};
static inline int grp(int p){ return p<6?0:(p>=18?2:1); }
static int QQn(int p){ if(p<6) return (p+1)%6; if(p<18) return 6+(p-6+1)%12; return 18+(p-18+1)%4; }
static int takeF(int p){ return (p==1||p==6||p==7||p==9||p==19)?1:0; }
static int qYF(int p){ return p%2==0?1:0; }
static int qoF(int p){ return (p==11||p==15||p==17||p==21)?1:0; }
static const int qDv[3]={6,12,4}, qMv[3]={1,3,1}, qUv[3]={3,6,2}, qyv[3]={0,3,1};
struct Tab{ int per,M,U,Y; int ph[12],u[12],g[12],s[12]; };
static Tab TAB[22];
void initTabs(){
    for(int p=0;p<22;p++){ Tab&T=TAB[p]; int G=grp(p); T.per=qDv[G];T.M=qMv[G];T.U=qUv[G];T.Y=qyv[G];
        int ph=p,u=0,g=0,s=0; for(int r=0;r<T.per;r++){ T.ph[r]=ph;T.u[r]=u;T.g[r]=g;T.s[r]=s; u+=takeF(ph);g+=qYF(ph);s+=qoF(ph);ph=QQn(ph);} }
}
struct Dig{int p; Z n;};
// max t with f(t)<=X where f(t)=floor(t/per)*M+tab[t mod per]; tab nondecreasing, tab[0]=0, tab[r]<=M
static Z maxInv(const int* tab,int per,int M,const Z& X, bool& inf){
    inf=false;
    if(M==0){ // f is constant tab-only within period... tab[r] all 0 when M==0 (group 0 s)
        inf=true; return 0; }
    Z q,r; zfdiv_qr_ui(q,r,X,M);
    long rem=r.get_si(); int rm=0; for(int k=0;k<per;k++) if(tab[k]<=rem) rm=k;
    return q*per+rm;
}
// Tmax over digits xs[0..]: max t into digit 0 such that no digit runs out and nothing leaks past the end.
Z tmax(const vector<Dig>& xs){
    Z T=0; bool Tinf=false; // beyond last digit: 0 calls allowed
    for(int j=(int)xs.size()-1;j>=0;j--){
        const Tab& tb=TAB[xs[j].p]; bool i1,i2;
        Z a=maxInv(tb.u,tb.per,tb.M,xs[j].n,i1);
        Z b; if(Tinf){ i2=true; } else { b=maxInv(tb.s,tb.per,tb.Y,T,i2); }
        if(i1&&i2){ Tinf=true; }
        else if(i1){ T=b; Tinf=false; } else if(i2){ T=a; Tinf=false; } else { T = a<b? a:b; Tinf=false; }
    }
    return Tinf? Z(-1) : T;
}
// qZ_open with t calls, in place. returns e (calls returned to the front); false if fails or leaks.
bool qZopen(Z t, vector<Dig>& xs, Z& e){
    vector<Z> gs; size_t i=0;
    vector<int> nph; vector<Z> nn;
    while(i<xs.size() && t!=0){
        const Tab& tb=TAB[xs[i].p]; Z k,r; zfdiv_qr_ui(k,r,t,tb.per); int rr=r.get_si();
        Z u=k*tb.M+tb.u[rr], g=k*tb.U+tb.g[rr], s=k*tb.Y+tb.s[rr];
        if(u>xs[i].n) return false;
        nph.push_back(tb.ph[rr]); nn.push_back(xs[i].n-u); gs.push_back(g); t=s; i++;
    }
    if(i==xs.size() && t!=0) return false; // leak
    Z ee=0;
    for(int j=(int)i-1;j>=0;j--){ xs[j].p=nph[j]; xs[j].n=nn[j]+ee; ee=gs[j]; }
    e=(i? ee: Z(0));
    return true;
}


// ---- one-shot batch: T* = number of calls before the first call that some digit cannot serve (or that would leak)
// C_j = first a such that u_j(a+1) > n_j + g_{j+1}(s_j(a))   (call a+1 into digit j fails)
struct FF{ int Q; long Delta; vector<long> f; vector<long> bestoff; };
static FF FFT[22][23]; static bool FFinit[22][23];
static const FF& ffTab(int pj,int pn,bool hasNext){
    int key2= hasNext? pn: 22;
    FF& F=FFT[pj][key2]; if(FFinit[pj][key2]) return F; FFinit[pj][key2]=true;
    const Tab& A=TAB[pj]; int perA=A.per; int perB= hasNext? TAB[pn].per:1; int Q=perA*perB; F.Q=Q; F.f.resize(Q);
    for(int r=0;r<Q;r++){
        long u1; { long t=r+1; long k=t/perA, rr=t%perA; u1=k*A.M+A.u[rr]; }
        long g=0; if(hasNext){ long k=r/perA, rr=r%perA; long sv=k*A.Y+A.s[rr]; const Tab& Bt=TAB[pn]; long k2=sv/Bt.per, r2=sv%Bt.per; g=k2*Bt.U+Bt.g[r2]; }
        F.f[r]=u1-g;
    }
    F.Delta = hasNext? (long)perB*A.M - (long)A.Y*TAB[pn].U : (long)A.M;
    if(F.Delta<=0){ fprintf(stderr,"Delta<=0\n"); exit(6); }
    F.bestoff.resize(F.Delta);
    for(long rho=0;rho<F.Delta;rho++){ long best=LONG_MAX; for(int r=0;r<Q;r++){ long num=rho-F.f[r]; long fl= num>=0? num/F.Delta : -((-num+F.Delta-1)/F.Delta); long off=(long)Q*(fl+1)+r; if(off<best) best=off; } F.bestoff[rho]=best; }
    return F;
}
static Z firstFail(int pj,int pn,bool hasNext,const Z& n){
    const FF& F=ffTab(pj,pn,hasNext);
    if(n < 1000000000L){
        long nn=n.get_si(); long best=LONG_MAX;
        for(int r=0;r<F.Q;r++){ long k; if(F.f[r]>nn) k=0; else k=(nn-F.f[r])/F.Delta+1; long a=(long)F.Q*k+r; if(a<best) best=a; }
        return Z(best);
    }
    Z Bq; unsigned long rho=zfdiv_q_ui(Bq,n,F.Delta);
    Bq*=F.Q; Bq+=F.bestoff[rho]; return Bq;
}
static Z sinv(const Tab& tb,const Z& X,bool& inf){ return maxInv(tb.s,tb.per,tb.Y,X,inf); }
Z tstar(const vector<Dig>& xs, bool leakFree=false){
    Z T=0; bool Tinf=leakFree;
    for(int j=(int)xs.size()-1;j>=0;j--){
        bool hasNext = j+1<(int)xs.size();
        Z C=firstFail(xs[j].p, hasNext? xs[j+1].p:0, hasNext, xs[j].n);
        Z b; bool binf;
        if(Tinf) binf=true; else b=sinv(TAB[xs[j].p],T,binf);
        if(binf){ T=C; } else { T= C<b? C:b; }
        Tinf=false;
    }
    return T;
}
// tstar(xs,false) and tstar(xs,true) in one pass: true when they are equal (then Ts is that value).
// Once both values agree at some digit they agree at every nearer digit, so the second value is dropped there.
static bool tstarBoth(const vector<Dig>& xs, Z& Ts){
    Z T=0, U; bool Uinf=true, same=false;   // T: beyond the last digit 0 calls allowed; U: leak-free
    for(int j=(int)xs.size()-1;j>=0;j--){
        bool hasNext = j+1<(int)xs.size();
        bool binf; Z b=sinv(TAB[xs[j].p],T,binf);
        // a count 2^48 times the allowances from below cannot bind (C >= n/2^10 - 2^20, sinv(X) <= 12X+12):
        // its first-failure division is skipped (it matters when the count is a long irregular number)
        if(!binf && !(Uinf && !same) && zruns(xs[j].n)>64){ size_t nb=zbits(xs[j].n);
            if(nb>=zbits(T)+48 && (same || nb>=zbits(U)+48)){
                if(!same){ bool uinf; Z u=sinv(TAB[xs[j].p],U,uinf); if(uinf){ fprintf(stderr,"tstarBoth: sinv\n"); exit(13); } U=u; }
                T=b; if(!same && T==U) same=true; continue; } }
        Z C=firstFail(xs[j].p, hasNext? xs[j+1].p:0, hasNext, xs[j].n);
        if(!same){
            if(Uinf){ U=C; Uinf=false; }
            else { bool uinf; Z u=sinv(TAB[xs[j].p],U,uinf); if(uinf) U=C; else U= C<u? C:u; }
        }
        if(binf){ T=C; } else { T= C<b? C:b; }
        if(!same && T==U) same=true;
    }
    if(xs.empty()) return false;
    Ts=T; return same;
}
// apply T calls with refills (closed form, valid for T<=tstar)
void applyCalls(Z T, vector<Dig>& xs, Z& e){
    vector<int> nph; vector<Z> us,gs; size_t i=0;
    while(i<xs.size() && T!=0){
        const Tab& tb=TAB[xs[i].p]; Z k,r; zfdiv_qr_ui(k,r,T,tb.per); int rr=r.get_si();
        nph.push_back(tb.ph[rr]); us.push_back(k*tb.M+tb.u[rr]); gs.push_back(k*tb.U+tb.g[rr]); T=k*tb.Y+tb.s[rr]; i++;
    }
    if(T!=0){ fprintf(stderr,"applyCalls leak\n"); exit(4); }
    for(size_t j=0;j<i;j++){ Z gnext = (j+1<i)? gs[j+1]: Z(0); xs[j].n = xs[j].n - us[j] + gnext; xs[j].p=nph[j]; if(xs[j].n<0){ fprintf(stderr,"applyCalls negative\n"); exit(5);} }
    e = i? gs[0]: Z(0);
}

// lazy token stream over the R stack (canonical W alignment), items tokenized from the top on demand
struct Tok{ bool run; uint8_t c; Z n; };
struct TS{
    const Stk* R; int nextItem; vector<Tok> tk; vector<int> tkItem; bool bad=false;
    void init(const Stk& r){ R=&r; nextItem=(int)r.size()-1; tk.clear(); tkItem.clear(); bad=false; }
    bool more(){
        if(nextItem<0) return false;
        const Item& it=(*R)[nextItem]; const Wd& w=WORDS[it.w]; const Z& n=it.n; int idx=nextItem; nextItem--;
        if(it.w==WW){ tk.push_back(Tok{true,0,n}); tkItem.push_back(idx); return true; }
        int rot=-1;
        if(w.size()==9 && n>=2){ for(int j=0;j<9 && rot<0;j++){ bool ok=true; for(int k=0;k<9;k++) if(w[k]!=Wdm[(j+k)%9]){ok=false;break;} if(ok) rot=j; } }
        if(rot>0){ for(int k=rot;k<9;k++){ tk.push_back(Tok{false,Wdm[k],0}); tkItem.push_back(idx);} tk.push_back(Tok{true,0,n-1}); tkItem.push_back(idx); for(int k=0;k<rot;k++){ tk.push_back(Tok{false,Wdm[k],0}); tkItem.push_back(idx);} return true; }
        if(n > (long)(4096/w.size())){ bad=true; nextItem=-1; return false; }   // n*size > 4096
        long reps=n.get_si(); for(long r=0;r<reps;r++) for(uint8_t c:w){ tk.push_back(Tok{false,c,0}); tkItem.push_back(idx);} 
        return true;
    }
    bool has(size_t i){ while(i>=tk.size()){ if(!more()) return false; } return true; }
};
struct Cur{ size_t i; Z off; };
static uint8_t cellAt(TS& ts, const Cur& c){
    if(!ts.has(c.i)) return 0;
    const Tok& t=ts.tk[c.i]; if(!t.run) return t.c;
    long o=zfdiv_ui(c.off,9); return Wdm[o];
}
static void adv(TS& ts, Cur& c){
    if(!ts.has(c.i)){ c.i++; return; }
    const Tok& t=ts.tk[c.i];
    if(!t.run){ c.i++; c.off=0; return; }
    c.off+=1; if(zbits(c.off)>=zbits(t.n) && c.off==t.n*9){ c.i++; c.off=0; }
}
static bool matchWord(TS& ts, Cur& c, const Wd& w){
    Cur d=c; for(uint8_t x:w){ uint8_t b=cellAt(ts,d); if(b!=x) return false; adv(ts,d);} c=d; return true;
}
static Z countW(TS& ts, Cur& c){
    Z k=0;
    while(true){
        if(!ts.has(c.i)) return k;
        const Tok& t=ts.tk[c.i];
        if(t.run){
            if(c.off==0){ k+=t.n; c.i++; continue; }
            if(zfdiv_ui(c.off,9)==0){ Z rem=t.n - c.off/9; k+=rem; c.i++; c.off=0; continue; }
        }
        Cur d=c; if(matchWord(ts,d,Wdm)){ c=d; k+=1; continue; }
        return k;
    }
}
static Z BLAST_E=0; static size_t BLAST_TERMS=0, BLAST_DIG=0;
static unsigned long long nbatchDeep=0;
static bool parseOne(TS& ts, Cur& c, vector<Dig>& xs){
    static unordered_map<string,pair<int,int>> SEPMAP;
    static bool slowonly = getenv("SLOWPARSE")!=nullptr;
    if(!slowonly && c.off==0 && ts.has(c.i)){
        size_t i2=c.i; string sg; while(ts.has(i2) && !ts.tk[i2].run && sg.size()<80){ sg.push_back('0'+ts.tk[i2].c); i2++; }
        if(ts.has(i2) && ts.tk[i2].run && ts.tk[i2].n>=2 && !sg.empty()){
            auto itm=SEPMAP.find(sg); pair<int,int> pc;
            if(itm==SEPMAP.end()){
                int bp=-1,bc2=-1; size_t bl=0;
                for(int di=0;di<22;di++){ int p=DIGORD[di]; const Wd& qw=Q0[p]; if(qw.size()>sg.size()) continue; bool ok=true;
                    for(size_t k=0;k<qw.size()&&ok;k++) if(sg[k]-'0'!=qw[k]) ok=false; if(!ok) continue;
                    size_t rem=sg.size()-qw.size(); if(rem%9) continue; int cc=rem/9; for(size_t k=0;k<rem&&ok;k++) if(sg[qw.size()+k]-'0'!=Wdm[k%9]) ok=false; if(!ok) continue;
                    if(bp<0 || cc>bc2 || (cc==bc2 && qw.size()>bl)){ bp=p; bc2=cc; bl=qw.size(); } }
                pc={bp,bc2}; SEPMAP[sg]=pc;
            } else pc=itm->second;
            if(pc.first>=0){ Cur d{i2,0}; Z nn=countW(ts,d); xs.push_back(Dig{pc.first, nn + pc.second}); c=d; return true; }
        }
    }
    int best=-1; Z bn=-1; size_t blen=0; Cur bc;
    for(int di=0;di<22;di++){ int p=DIGORD[di]; Cur d=c; if(!matchWord(ts,d,Q0[p])) continue; Z n=countW(ts,d);
        if(best<0 || n>bn || (n==bn && Q0[p].size()>blen)){ best=p; bn=n; blen=Q0[p].size(); bc=d; } }
    if(best<0) return false;
    xs.push_back(Dig{best,bn}); c=bc; return true;
}
bool tryBatch(Tape& t){
    if(t.q!=3) return false;
    if(t.L.size()>40) return false;
    { long tot=0; for(auto&it:t.L){ if(it.n>64) return false; tot+=WORDS[it.w].size()*it.n.get_si(); } if(tot>256) return false; }
    bool moved=false;
    if(!t.dR){ uint8_t b=popCell(t.L,0); pushCell(t.R,1,b); t.dR=true; moved=true; }
    auto undo=[&](){ if(moved){ uint8_t b=popCell(t.R,1); pushCell(t.L,0,b); t.dR=false; } };
    { long need=0; for(auto&it:t.L){ need += (long)WORDS[it.w].size()*it.n.get_si(); }
      static Wd all; peekCells(t.L,0,need,all); if(need<11){ undo(); return false; }
      for(int k=0;k<11;k++) if(all[k]!=Ucells[10-k]){ undo(); return false; }
      for(long k=11;k<need;k++) if(all[k]){ undo(); return false; } }
    static TS ts; ts.init(t.R);
    Cur c{0,0};
    Z k=countW(ts,c);
    vector<Dig> xs; bool exhausted=false; size_t D=8; Z Ts;
    while(true){
        while(xs.size()<D){ if(!parseOne(ts,c,xs)){ exhausted=true; break; } }
        if(ts.bad){ undo(); return false; }
        Ts=tstar(xs,false);
        if(exhausted) break;
        Z Tf=tstar(xs,true);
        if(Tf==Ts) break;
        D*=4; nbatchDeep++;
    }
    { static long hist[8]={0}; static long cnt=0; int b=0; size_t dd=xs.size(); while(dd>8&&b<7){dd/=4;b++;} hist[b]++; if(Ts==0) hist[7]++; if(++cnt%20000==0 && getenv("DHIST")){ fprintf(stderr,"DHIST"); for(int i=0;i<8;i++) fprintf(stderr," %ld",hist[i]); fprintf(stderr,"\n"); } }
    if(Ts==0){ undo(); return false; }
    vector<Dig> cur=xs; Z etot;
    applyCalls(Ts,cur,etot);
    // rebuild: keep untokenized items R[0..nextItem], then tokens from cursor c, then digits, then W^(k+e)
    Stk& R=t.R;
    vector<Tok> restTok; // in away order
    {
        Cur d=c;
        if(ts.has(d.i) && ts.tk[d.i].run && d.off!=0){
            long o=zfdiv_ui(d.off,9); Z copies=(d.off-o)/9; Z remcopies=ts.tk[d.i].n-copies;
            for(int k2=o;k2<9;k2++) restTok.push_back(Tok{false,Wdm[k2],0});
            if(remcopies-1>0) restTok.push_back(Tok{true,0,remcopies-1});
            d.i++;
        }
        for(size_t i=d.i;i<ts.tk.size();i++) restTok.push_back(ts.tk[i]);
    }
    R.resize(ts.nextItem+1);
    for(int i=(int)restTok.size()-1;i>=0;i--){ if(restTok[i].run) pushItem(R,1,WW,restTok[i].n); else pushItem(R,1,restTok[i].c?C1:C0,1); }
    for(int j=(int)cur.size()-1;j>=0;j--){ pushItem(R,1,WW,cur[j].n); const Wd& qw=Q0[cur[j].p]; Wd rev(qw.rbegin(),qw.rend()); pushCells(R,1,rev); }
    pushItem(R,1,WW,k+etot);
    fold(R,1);
    if(getenv("BLOG")) fprintf(stderr,"BATCH ndig %zu k~e%zu e~e%zu\n",xs.size(),k.get_str().size(),etot.get_str().size());
    nbatch++; nterms+=1; steps_known=false; BLAST_E=etot; BLAST_DIG=xs.size();
    { static const char* dd=getenv("DUMPB"); static long lim= getenv("DUMPN")? atol(getenv("DUMPN")):0; if(dd && (long)nbatch<=lim){ char fn[512]; snprintf(fn,512,"%s/b%05llu.ck",dd,nbatch); void save(const Tape&,const char*,const string&); save(t,fn,""); } }
    { static const char* sl=getenv("SLOG"); if(sl){ static int depth=atoi(sl); static FILE* sf=fopen(getenv("SLOGF"),"a"); static string last;
        string fp; int nb=0; for(size_t i=0;i<t.R.size();i++){ const Item& it=t.R[i]; string ws; for(uint8_t c:WORDS[it.w]) ws+=char('0'+c);
            if(it.n>50){ fp+="|"+ws+"^"+it.n.get_str(); if(++nb>=depth) break; } else { for(long r=0;r<it.n.get_si();r++) fp+=ws; } }
        if(fp!=last){ fprintf(sf,"%llu %s\n",nbatch,fp.c_str()); fflush(sf); last=fp; } } }
    return true;
}

bool glider(Tape& t){
    if(t.q!=0) return false;
    if(t.R.size()>24) return false;
    { long tot=0; for(auto&it:t.R){ if(it.n>64) return false; tot+=WORDS[it.w].size()*it.n.get_si(); } if(tot>200) return false; }
    Wd l,r;
    // normalize facing L: if dR, cell from R moves to L
    if(t.dR){ Wd rr; peekCells(t.R,1,1,rr); Wd ll; peekCells(t.L,0,3,ll); l.push_back(rr[0]); for(auto x:ll) l.push_back(x); peekCells(t.R,1,1+18+64,r); r.erase(r.begin()); }
    else { peekCells(t.L,0,4,l); peekCells(t.R,1,18+64,r); }
    static const uint8_t a[4]={0,0,1,0}; static const uint8_t bb[18]={1,0,1,1,0,1,1,1,1,1,0,1,1,1,1,1,1,0};
    for(int k=0;k<4;k++) if(l[k]!=a[k]) return false;
    for(int k=0;k<18;k++) if(r[k]!=bb[k]) return false;
    // zeros after: R must contain only zeros beyond
    long cells=0; for(auto&it:t.R) { if(it.n>1000) return false; cells+=WORDS[it.w].size()*it.n.get_si(); }
    Wd all; peekCells(t.R,1,cells+1,all); int skip=t.dR?1:0; for(long k=18+skip;k<(long)all.size();k++) if(all[k]) return false;
    return true;
}

// ---------------- IO
void save(const Tape& t,const char* fn, const string& extra){
    string tmp=string(fn)+".tmp"; FILE* f=fopen(tmp.c_str(),"w");
    fprintf(f,"q %d %d\n",t.q,t.dR?1:0);
    fprintf(f,"stats %llu %llu %llu %llu\n",nraw,nshift,nbatch,nterms);
    fprintf(f,"extra %s\n",extra.c_str());
    for(int side=0;side<2;side++){ const Stk& st= side? t.R: t.L; fprintf(f,"%s %zu\n",side?"R":"L",st.size());
        for(auto& it:st){ for(uint8_t c:WORDS[it.w]) fputc('0'+c,f); fprintf(f," %s\n",(zbits(it.n)>4096? zput(it.n) : it.n.get_str(16)).c_str()); } }   // long counts as run tokens
    fclose(f); rename(tmp.c_str(),fn);
}
bool load(Tape& t,const char* fn, string& extra){
    ifstream in(fn); if(!in) return false; string tag; int dr;
    in>>tag>>t.q>>dr; t.dR=dr; in>>tag>>nraw>>nshift>>nbatch>>nterms; in>>tag; getline(in,extra); if(!extra.empty()&&extra[0]==' ') extra=extra.substr(1);
    for(int side=0;side<2;side++){ size_t m; in>>tag>>m; Stk& st= side? t.R: t.L; st.clear();
        for(size_t i=0;i<m;i++){ string ws,ns; in>>ws>>ns; Wd w; for(char ch:ws) w.push_back(ch-'0'); Z n; zget(n,ns); st.push_back(Item{wid(w),n}); } }
    return true;
}
string brief(const Stk& st,int side,int m){
    string s; int cnt=0;
    for(int i=(int)st.size()-1;i>=0 && cnt<m;i--,cnt++){ string ws; for(uint8_t c:WORDS[st[i].w]) ws+=char('0'+c); string ns=st[i].n.get_str(); if(ns.size()>8) ns="e"+to_string(ns.size()-1); s+=ws+"^"+ns+" "; }
    return s;
}
string far(const Stk& st,int m){ // bottom items
    string s; for(int i=min((int)st.size(),m)-1;i>=0;i--){ string ws; for(uint8_t c:WORDS[st[i].w]) ws+=char('0'+c); string ns=st[i].n.get_str(); if(ns.size()>12) ns="e"+to_string(ns.size()-1); s+=ws+"^"+ns+" "; } return s; }

void init(){
    C0=wid({0}); C1=wid({1}); WW=wid(Wdm); initTabs();
    const char* q0s[22]={"101111101111101111111111111111111111","111111101111111111111111111111","101111101111111101111101111101111111111111","111111111101111101111101111111111111","101111101111111111101111101111111111111","111111111111101111101111111111111","101111","111111111","101111101111111111111","111111111111111","101111101111101111111111111","111111101111111111111","101111101111111101111","111111111101111","101111101111111111","111111111111","101111101111","111111","101111101111101111","111111101111","101111101111111111111111","111111111111111111"};
    for(int p=0;p<22;p++){ for(const char*c=q0s[p];*c;c++) Q0[p].push_back(*c-'0'); }
}

// ---------------- item-level macro cache: the same shift/region macros, applied to items instead of cells.
// Key: state, direction, the B-side items covering the context (a long run marked BIG), the A-side items up to and
// including the next long run (marked BIG). The result is computed by running tryShift/tryRegion on two
// instantiations of the key with different BIG counts; result counts must be a*VB + b*VA + c (a,b in {0,1}).
struct Lin{ int a,b; long c; };
struct IRes{ bool ok; int q; bool flip; int popB,popA; vector<pair<int,Lin>> pushB,pushA; mutable unsigned long long uses=0; };
static unordered_map<string,IRes> ICACHE;
static unsigned long long nimac=0, imiss=0, ifail=0;
static const int CTXMAX=48;
static bool bigB(const Item& it){ long L=WORDS[it.w].size(); return it.n >= (CTXMAX+L+1+L-1)/L; }   // n*L >= CTXMAX+L+1
static bool buildIKey(Tape& t,string& key,int& nB,int& nA,int& bigBidx,int& bigAidx){
    int A=t.dR?1:0, B=1-A; Stk& SA=S(t,A); Stk& SB=S(t,B);
    key.clear(); key.push_back((char)t.q); key.push_back((char)A);
    // A side
    nA=0; bigAidx=-1; long cells=0;
    for(int i=(int)SA.size()-1;i>=0;i--){
        const Item& it=SA[i]; nA++;
        if(bigItem(it)){ bigAidx=nA-1; key.append((const char*)&it.w,4); key.push_back('B'); break; }
        if(it.n>RMAX) return false; long c=it.n.get_si(); cells+=c*WORDS[it.w].size(); if(cells>RMAX) return false;
        key.append((const char*)&it.w,4); key.push_back((char)c);
    }
    key.push_back(bigAidx>=0? '|':'E');
    // B side
    nB=0; bigBidx=-1; cells=0;
    for(int i=(int)SB.size()-1;i>=0;i--){
        const Item& it=SB[i]; nB++;
        if(bigB(it)){ bigBidx=nB-1; key.append((const char*)&it.w,4); key.push_back('B'); break; }
        long c=it.n.get_si(); key.append((const char*)&it.w,4); key.push_back((char)c); key.push_back((char)(c>>8));
        cells+=c*WORDS[it.w].size(); if(cells>=CTXMAX+64) break;
    }
    if(bigBidx<0 && nB==(int)SB.size()) key.push_back('E');
    return true;
}
static bool instantiate(Tape& t,int nB,int nA,int bigBidx,int bigAidx,const Z& VB,const Z& VA,Tape& out,int& kind){
    int A=t.dR?1:0, B=1-A; Stk& SA=S(t,A); Stk& SB=S(t,B);
    Tape tmp; tmp.q=t.q; tmp.dR=t.dR;
    Stk& TA=S(tmp,A); Stk& TB=S(tmp,B);
    for(int k=nA-1;k>=0;k--){ Item it=SA[SA.size()-1-k]; if(k==bigAidx) it.n=VA; TA.push_back(it); }
    for(int k=nB-1;k>=0;k--){ Item it=SB[SB.size()-1-k]; if(k==bigBidx) it.n=VB; TB.push_back(it); }
    bool sk=steps_known; steps_known=false;
    if(tryShift(tmp)) kind=1; else if(tryRegion(tmp)) kind=2; else { steps_known=sk; return false; }
    steps_known=sk; out=tmp; return true;
}
bool tryItemMacro(Tape& t){
    static string key; int nB,nA,bB,bA;
    if(!buildIKey(t,key,nB,nA,bB,bA)) return false;
    auto it=ICACHE.find(key); 
    if(it==ICACHE.end()){
        imiss++;
        IRes r; r.ok=false;
        Z VB1=1000003, VA1=2000029, VB2=1700021, VA2=2900047;
        Tape o1,o2; int k1,k2;
        bool ok1=instantiate(t,nB,nA,bB,bA,VB1,VA1,o1,k1), ok2= ok1 && instantiate(t,nB,nA,bB,bA,VB2,VA2,o2,k2);
        if(ok1&&ok2&&k1==k2&&o1.q==o2.q&&o1.dR==o2.dR&&o1.L.size()==o2.L.size()&&o1.R.size()==o2.R.size()){
            int A=t.dR?1:0, B=1-A;
            r.ok=true; r.q=o1.q; r.flip=(o1.dR!=t.dR); r.popB=nB; r.popA=nA;
            for(int side=0;side<2&&r.ok;side++){
                Stk& s1=S(o1,side); Stk& s2=S(o2,side); vector<pair<int,Lin>>& dst= (side==B)? r.pushB: r.pushA;
                for(size_t i=0;i<s1.size()&&r.ok;i++){
                    if(s1[i].w!=s2[i].w){ r.ok=false; break; }
                    bool found=false;
                    for(int a=0;a<=1&&!found;a++) for(int b=0;b<=1&&!found;b++){
                        Z c1=s1[i].n-a*VB1-b*VA1, c2=s2[i].n-a*VB2-b*VA2;
                        if(c1==c2 && abs(c1)<100000){ dst.push_back({s1[i].w,Lin{a,b,c1.get_si()}}); found=true; }
                    }
                    if(!found) r.ok=false;
                }
            }
        }
        if(!r.ok) ifail++;
        it=ICACHE.emplace(key,r).first;
    }
    const IRes& r=it->second;
    r.uses++;
    if(!r.ok) return false;
    int A=t.dR?1:0, B=1-A; Stk& SA=S(t,A); Stk& SB=S(t,B);
    // sources: B's BIG item and A's BIG item (their storage is reused)
    static Z VB, VA; static Z tmp;
    if(bB>=0) zswap(VB,SB[SB.size()-1-bB].n); else VB=0;
    if(bA>=0) zswap(VA,SA[SA.size()-1-bA].n); else VA=0;
    // check positivity first
    { bool bigV= (bB<0 || zbitsgt(VB,40)) && (bA<0 || zbitsgt(VA,40)) && VB>=0 && VA>=0;   // then a*VB+b*VA+c >= 1 whenever a or b is set (|c| < 100000)
    for(auto& pr:r.pushB){ const Lin& l=pr.second; if(l.a||l.b){ if(bigV) continue; tmp=l.c; if(l.a) tmp+=VB; if(l.b) tmp+=VA; if(tmp<1) goto bad; } else if(l.c<1) goto bad; }
    for(auto& pr:r.pushA){ const Lin& l=pr.second; if(l.a||l.b){ if(bigV) continue; tmp=l.c; if(l.a) tmp+=VB; if(l.b) tmp+=VA; if(tmp<1) goto bad; } else if(l.c<1) goto bad; } }
    if(WON && bA>=0){ bool cr=false; for(auto& pr:r.pushB) if(pr.second.b) cr=true; if(cr) whook(A,VA); }
    {
    SB.resize(SB.size()-r.popB); SA.resize(SA.size()-r.popA);
    auto put=[&](Stk& st,const pair<int,Lin>& pr){
        const Lin& l=pr.second; int w=pr.first;
        bool merge = !st.empty() && st.back().w==w;
        if(!merge && st.empty() && WORDS[w].size()==1 && WORDS[w][0]==0) return;
        if(!merge){ st.pushWsi(w,0); }
        Z& z=st.back().n;
        if(l.a) z+=VB; if(l.b) z+=VA;
        z+=(long)l.c;
    };
    for(auto& pr:r.pushB) put(SB,pr);
    for(auto& pr:r.pushA) put(SA,pr);
    }
    t.q=r.q; if(r.flip) t.dR=!t.dR;
    nimac++;
    return true;
bad:
    if(bB>=0) zswap(VB,SB[SB.size()-1-bB].n);
    if(bA>=0) zswap(VA,SA[SA.size()-1-bA].n);
    return false;
}

// ---------------- driver
static bool DOBATCH=true; static bool USEIMAC= getenv("NOIMAC")==nullptr;
// returns 0 running (budget exhausted), 1 halt, 2 glider
int run(Tape& t, double seconds, unsigned long long maxIter, const Z* stopSteps=nullptr){
    auto t0=chrono::steady_clock::now(); unsigned long long it=0;
    while(true){
        if(++it>maxIter) return 0;
        static bool stopAtB=getenv("STOPATB")!=nullptr; static bool timeUp=false;
        if((it&0xffff)==0){ double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>seconds){ if(!stopAtB) return 0; timeUp=true; } }
        if(stopSteps && steps_known && steps>=*stopSteps) return 0;
        if(t.q==0 && glider(t)) return 2;
        if(DOBATCH && t.q==3 && tryBatch(t)){ if(timeUp) return 0; continue; }
        if(USEIMAC && tryItemMacro(t)) continue;
        if(tryShift(t)) continue;
        if(tryRegion(t)) continue;
        if(!rawStep(t)) return 1;
    }
}

string wstr(int w){ string s; for(auto c:WORDS[w]) s+=char('0'+c); return s; }
void dumpICache(){
    vector<pair<unsigned long long,const string*>> v; for(auto& kv:ICACHE) v.push_back({kv.second.uses,&kv.first});
    sort(v.rbegin(),v.rend());
    for(size_t i=0;i<v.size()&&i<40;i++){ const string& k=*v[i].second; const IRes& r=ICACHE[k];
        string d="q"+to_string((int)k[0])+(k[1]?" R ":" L ")+" A:";
        size_t p=2; while(p<k.size() && k[p]!='|' && k[p]!='E'){ int w; memcpy(&w,&k[p],4); p+=4; char c=k[p++]; d+=wstr(w)+"^"+(c=='B'?string("BIG"):to_string((int)(unsigned char)c))+" "; }
        d+= string(1,k[p]) + " B:"; p++;
        while(p+4<=k.size()){ int w; memcpy(&w,&k[p],4); p+=4; if(p<k.size() && k[p]=='B'){ d+=wstr(w)+"^BIG "; p++; break;} int c=(unsigned char)k[p]+256*(unsigned char)k[p+1]; p+=2; d+=wstr(w)+"^"+to_string(c)+" "; }
        printf("%10llu %s -> q%d %s\n",v[i].first,d.c_str(),r.q,r.flip?"flip":""); }
}
