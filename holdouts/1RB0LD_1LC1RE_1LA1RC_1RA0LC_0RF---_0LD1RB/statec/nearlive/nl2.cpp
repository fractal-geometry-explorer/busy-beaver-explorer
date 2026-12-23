// nl2.cpp: lazy digit-list simulator for DeepMind's table started in state C (near-end liveness, brainstorm-50 item 2).
//
// Same model as nl.cpp (v1): the tape at a U-point is  U | W^k | digits ... | far tail, a digit is Q0[p] W^n,
// calls are served in closed form (DeepMind's digit rules) and the one failing call is simulated physically on a
// short tape.  New here: the digit list is cut into NODES, near to far:
//   ND[0]      F, explicit and always current (the front digits, where most failing calls are handled)
//   lazy node  a stretch of group-1/2 digits kept as (phase, count) AT ITS ORIGIN plus nothing else; the number of
//              calls it has received since then determines everything (phases, counts, calls passed on)
//   explicit   a zone of explicit entries kept at its origin (the far end Z; zones around a digit that ran out)
// For every node the number of calls it may still receive before the failing call (thr) is known exactly:
//   thr = min(own first failure, lift of the allowance of the node below).
// A batch touches only F and one counter.  A failing call below F touches the zone that handles it; the nodes in
// between only relay it (they are not even visited).  Lifting an allowance through a lazy node is done on base-4
// digits (4 calls in, about 1 call out per digit), so it costs O(levels) small operations instead of O(levels^2).
#include "fe3.cpp"
struct Ent{ bool dig; int p; int w; Z n; bool ix=false; double lg=0; };
// lazy level. ix: the count is not kept; lg = log2 of a lower bound of it (the digit provably cannot run out)
struct Lev{ uint8_t p; bool ix=false; double lg=0; Z n; };
// levels of a lazy node, addressed top (near) -> bottom (far), stored bottom first so that the top is cheap to cut
struct LVec{ vector<Lev> v;
    size_t size() const { return v.size(); } bool empty() const { return v.empty(); }
    Lev& operator[](size_t l){ return v[v.size()-1-l]; } const Lev& operator[](size_t l) const { return v[v.size()-1-l]; } };
static Ent entOf(Lev& L){ Ent e; e.dig=true; e.w=-1; e.p=L.p; e.ix=L.ix; e.lg=L.lg; mpz_swap(e.n.get_mpz_t(),L.n.get_mpz_t()); return e; }
static Lev levOf(Ent& e){ Lev L; L.p=e.p; L.ix=e.ix; L.lg=e.lg; mpz_swap(L.n.get_mpz_t(),e.n.get_mpz_t()); return L; }
struct Node{
    bool lazy=false;
    LVec lv;                 // lazy: top (near) -> bottom (far), origin phases and counts
    vector<Ent> en;          // explicit: far -> near, origin state
    Z off;                   // calls received since origin = (calls passed by the node above since ITS origin) - off
    Z thr; bool own=false; long bl=-1;   // allowance since origin; own: the failing call is handled in this node; bl: lazy level
    int q=-1; Z yin,yref;    // the digit below the bottom: its phase at the epoch start, yields booked before the epoch,
                             // and the number of calls this node had passed when the epoch started
};
static vector<Node> ND;
static Z KF;
static unsigned long long nb_=0,nfail_=0,nelide_=0,nretryE=0,nretryW=0,nfullfb=0,nlocalit=0;
static unsigned long long nFev=0,nZev=0,nMev=0,nNorm=0,nExact=0,nPull=0,nExt=0,nMat=0;
static int BIGBITS=64;
static size_t FKEEP=192,FMAX=320,FMIN=48,ZKEEP=40,NDMAX=14,BUF=256; static bool IXON=false; static double SLACK=64; static size_t IXM=8; static unsigned long long nConv=0;
static int HALTED=0;
static bool DBG=false;
static inline bool isBig(const Z& n){ return mpz_sizeinbase(n.get_mpz_t(),2)>(size_t)BIGBITS; }
[[noreturn]] static void die(const char* s){ fprintf(stderr,"nl2: %s\n",s); fflush(stderr); exit(13); }

// ---------------------------------------------------------------- physical part (as in nl.cpp)
static bool uPoint(Tape& t){
    if(t.q!=3) return false;
    if(t.L.size()>40) return false;
    long tot=0; for(auto&it:t.L){ if(it.n>64) return false; tot+=WORDS[it.w].size()*it.n.get_si(); } if(tot>256) return false;
    bool moved=false;
    if(!t.dR){ uint8_t b=popCell(t.L,0); pushCell(t.R,1,b); t.dR=true; moved=true; }
    auto undo=[&](){ if(moved){ uint8_t b=popCell(t.R,1); pushCell(t.L,0,b); t.dR=false; } };
    long need=0; for(auto&it:t.L) need+=(long)WORDS[it.w].size()*it.n.get_si();
    static Wd all; peekCells(t.L,0,need,all); if(need<11){ undo(); return false; }
    for(int k=0;k<11;k++) if(all[k]!=Ucells[10-k]){ undo(); return false; }
    for(long k=11;k<need;k++) if(all[k]){ undo(); return false; }
    return true;
}
static void pushEnt(Stk& R,const Ent& e){
    if(e.dig){ pushItem(R,1,WW,e.n); const Wd& qw=Q0[e.p]; Wd rev(qw.rbegin(),qw.rend()); pushCells(R,1,rev); }
    else pushItem(R,1,e.w,e.n);
}
static bool parseTape(Tape& t,Z& k,vector<Dig>& qs,vector<Ent>& rest){
    static TS ts; ts.init(t.R); Cur c{0,0}; k=countW(ts,c); qs.clear(); rest.clear();
    while(parseOne(ts,c,qs)){}
    if(ts.bad) return false;
    vector<Tok> rt; Cur d=c;
    if(ts.has(d.i) && ts.tk[d.i].run && d.off!=0){
        long o=mpz_fdiv_ui(d.off.get_mpz_t(),9); Z copies=(d.off-o)/9; Z rem=ts.tk[d.i].n-copies;
        for(int k2=o;k2<9;k2++) rt.push_back(Tok{false,Wdm[k2],0});
        if(rem-1>0) rt.push_back(Tok{true,0,rem-1});
        d.i++;
    }
    while(ts.has(d.i)){ rt.push_back(ts.tk[d.i]); d.i++; }
    if(ts.bad) return false;
    for(int i=(int)rt.size()-1;i>=0;i--){
        Ent e; e.dig=false; e.p=-1;
        if(rt[i].run){ e.w=WW; e.n=rt[i].n; } else { e.w= rt[i].c?C1:C0; e.n=1; }
        if(!rest.empty() && !rest.back().dig && rest.back().w==e.w) rest.back().n+=e.n; else rest.push_back(e);
    }
    return true;
}
static int localRun(Tape& t,long maxIter){
    for(long it=0;it<maxIter;it++){
        if(it>0 && uPoint(t)){
            static TS tq; tq.init(t.R); Cur cq{0,0}; Z kq=countW(tq,cq); static vector<Dig> dq; dq.clear();
            if(kq>0 || parseOne(tq,cq,dq)) return 0; }
        if(t.q==0 && glider(t)) return 2;
        nlocalit++;
        if(tryItemMacro(t)) continue;
        if(tryShift(t)) continue;
        if(tryRegion(t)) continue;
        if(!rawStep(t)) return 1;
    }
    return 3;
}
// One failing call on the explicit list EV (far -> near).
//   tailHere: EV's far end is the end of the tape.
//   forceLo >= 0: EV is  zone ++ (the nearest forceLo+1 entries of F); everything between is elided (it only relays).
// codes: 0 done (EV replaced; nearCnt = entries on the near side of the forced gap), 1 stop (HALTED set),
//        2 the window ran out at the far side, 3 the handler is the zone's top digit (a kept digit is needed above it),
//        4 the forced gap was not crossed exactly once each way, 5 halt/glider seen on a partial tape, 6 bad lo
static int simCore(vector<Ent>& EV,bool tailHere,long forceLo,size_t& nearCnt){
    auto EAt=[&](size_t i)->Ent&{ return EV[EV.size()-1-i]; };
    size_t m=0; while(m<EV.size() && EAt(m).dig) m++;
    size_t j=0; while(j<m && qoF(EAt(j).p)) j++;
    bool forced=forceLo>=0; long lo=-1,hi=-1; bool elide=false;
    if(forced){
        if((long)j<=forceLo) die("handler inside the kept front part");
        if((long)j==forceLo+1) return 3;
        lo=forceLo; hi=forceLo+1; elide=true; if(!isBig(EAt(lo).n)) return 6;
    } else {
        long bl=-1,best=0; for(size_t i=0;i<=j;i++){ bool ok= i<j && isBig(EAt(i).n); if(ok){ if(bl<0) bl=i; } else { if(bl>=0 && (long)i-bl>best){ best=i-bl; lo=bl; hi=i-1; } bl=-1; } }
        if(best<6){ lo=hi=-1; } elide= lo>=0;
    }
    if(j>=EV.size()) return tailHere? (die("call runs off the tail"),0) : 2;
    size_t wend=j; bool toEnd=false,ranOut=false;
    auto nextEnd=[&](size_t from){ size_t i=from; while(true){ if(i>=EV.size()){ if(tailHere) toEnd=true; else ranOut=true; return EV.size()-1; } if(i>j && EAt(i).dig && isBig(EAt(i).n)) return i; i++; } };
    wend=nextEnd(j+1); if(ranOut) return 2;
    int wstep=1;
    for(int attempt=0;attempt<200;attempt++){
        static Tape t2; t2.L.clear(); t2.R.clear(); t2.q=3; t2.dR=true; t2.L.push_back(Item{wid(Ucells),Z(1)});
        for(size_t i=wend+1;i-->0;){ if(!forced && elide && (long)i>lo && (long)i<hi) continue; pushEnt(t2.R,EAt(i)); }
        pushItem(t2.R,1,WW,KF); fold(t2.R,1);
        WON=true; WACT[0]=WACT[1]=false; memset(WCNT,0,sizeof(WCNT));
        Z nlo;
        if(elide){ nlo=EAt(lo).n; Z r=Z(1)<<40; WLO[0]=nlo-r; WHI[0]=nlo+r; WACT[0]=true;
            bool uniq=true; Z r2=Z(1)<<42; if(abs(KF-nlo)<r2) uniq=false;
            for(size_t i=0;i<=wend && uniq;i++){ if((long)i==lo) continue; if(!forced && (long)i>lo && (long)i<hi) continue; if(abs(EAt(i).n-nlo)<r2) uniq=false; }
            if(!uniq){ WON=false; if(forced) return 6; elide=false; nretryE++; continue; } }
        if(!toEnd){ const Z& ne=EAt(wend).n; Z r=Z(1)<<40; WLO[1]=ne-r; WHI[1]=ne+r; WACT[1]=true;
            if(elide && abs(ne-nlo)<(Z(1)<<42)){ WON=false; if(forced) return 6; elide=false; nretryE++; continue; } }
        int r=localRun(t2,50000000L);
        WON=false;
        if(r==3){ fprintf(stderr,"local run hit the iteration limit\n"); HALTED=3; return 1; }
        if(r==1||r==2){
            if(forced || !tailHere) return 5;
            if(elide || !toEnd){ elide=false; if(!toEnd){ wend=EV.size()-1; toEnd=true; } nfullfb++; continue; }
            HALTED=r; save(t2,"nl_final.ck", r==1?"halt":"glider");
            return 1;
        }
        if(WACT[1] && (WCNT[1][0]||WCNT[1][1])){ nretryW++; size_t w0=wend; for(int s_=0;s_<wstep && !toEnd && !ranOut;s_++) wend=nextEnd(wend+1); wstep*=2;
            if(ranOut){ size_t last=EV.size()-1; if(w0<last && EAt(last).dig && isBig(EAt(last).n)){ wend=last; ranOut=false; } else return 2; }
            continue; }
        if(elide && !(WCNT[0][1]==1 && WCNT[0][0]==1)){ if(forced) return 4; nretryE++; elide=false; continue; }
        Z k2; static vector<Dig> qs; static vector<Ent> rest;
        if(!parseTape(t2,k2,qs,rest)){ fprintf(stderr,"parse failed\n"); HALTED=4; return 1; }
        long cp=-1;
        if(elide){ int cnt=0; for(size_t i=0;i<qs.size();i++) if(qs[i].n>=WLO[0] && qs[i].n<=WHI[0]){ cp=i; cnt++; }
            if(cnt!=1 || cp+1>=(long)qs.size()){ if(forced) return 4; nretryE++; elide=false; continue; } }
        static vector<Ent> el; el.clear();
        if(elide && !forced){ for(long i=hi-1;i>lo;i--){ Ent e; e.dig=true; e.w=-1; e.p=QQn(EAt(i).p); mpz_swap(e.n.get_mpz_t(),EAt(i).n.get_mpz_t()); el.push_back(std::move(e)); } }
        if(elide) nelide_++;
        EV.resize(EV.size()-(wend+1));
        for(auto& e:rest) EV.push_back(e);
        for(long i=(long)qs.size()-1;i>=0;i--){
            if(elide && !forced && i==cp){ for(auto& e:el) EV.push_back(e); }
            Ent e; e.dig=true; e.w=-1; e.p=qs[i].p; e.n=qs[i].n; EV.push_back(std::move(e));
        }
        KF=k2; nearCnt= forced? (size_t)(cp+1) : 0;
        return 0;
    }
    fprintf(stderr,"too many attempts\n"); HALTED=5; return 1;
}

// ---------------------------------------------------------------- closed forms
static inline int phaseAfter(int p,const Z& t){ const Tab& tb=TAB[p]; return tb.ph[mpz_fdiv_ui(t.get_mpz_t(),tb.per)]; }
static inline Z yieldsOf(int p,const Z& t){ const Tab& tb=TAB[p]; Z k; unsigned long r=mpz_fdiv_q_ui(k.get_mpz_t(),t.get_mpz_t(),tb.per); return k*tb.U+tb.g[r]; }
// allowance of a list of digits xs (near -> far) when the node below allows R more calls and its top is in phase pn
// (pn<0: nothing may be passed).  own: an own digit binds.
static Z tstarR(const vector<Dig>& xs,const Z& R,int pn,bool& own){
    Z T; bool first=true; own=false;
    if(pn<0){ own=true; return tstar(xs,false); }
    T=R;
    for(int j=(int)xs.size()-1;j>=0;j--){
        int pnext = first? pn : xs[j+1].p; first=false;
        Z C=firstFail(xs[j].p,pnext,true,xs[j].n);
        bool binf; Z b=sinv(TAB[xs[j].p],T,binf);
        if(binf || C<=b){ T=C; own=true; } else T=b;
    }
    return T;
}
// apply T calls to xs (near -> far); the calls that leave at the far side are returned in P; the last digit gets
// yields from the digit below (phase pn at the start) for those P calls plus yExtra. e = yields to the front.
static void applyR(Z T,vector<Dig>& xs,Z& e,Z& P,int pn,const Z* yBottom){
    static vector<int> nph; static vector<Z> us,gs; nph.clear(); us.clear(); gs.clear(); size_t i=0;
    while(i<xs.size() && T!=0){
        const Tab& tb=TAB[xs[i].p]; Z k,r; mpz_fdiv_qr_ui(k.get_mpz_t(),r.get_mpz_t(),T.get_mpz_t(),tb.per); int rr=r.get_si();
        nph.push_back(tb.ph[rr]); us.push_back(k*tb.M+tb.u[rr]); gs.push_back(k*tb.U+tb.g[rr]); T=k*tb.Y+tb.s[rr]; i++;
    }
    P=T;
    if(P!=0 && pn<0) die("applyR: calls leak past the end");
    for(size_t j=0;j<i;j++){
        Z gnext;
        if(j+1<i) gnext=gs[j+1];
        else if(j+1==xs.size() && yBottom) gnext=*yBottom;
        xs[j].n = xs[j].n - us[j] + gnext; xs[j].p=nph[j];
        if(xs[j].n<0) die("applyR: negative count (a failure was missed)");
    }
    if(yBottom && i<xs.size()) xs.back().n+=*yBottom;      // booked yields, bottom digit not reached by these calls
    e = i? gs[0]: Z(0);
}
// base-4 assembly: out = X*4^n + sum d[i]*4^i  (d small, signed)
static void asm4(const int8_t* d,size_t n,const Z& X,Z& out){
    static vector<mp_limb_t> lp,ln; size_t nl=n/32+2; lp.assign(nl,0); ln.assign(nl,0);
    for(size_t i=0;i<n;i++){ int v=d[i]; if(!v) continue; size_t li=i/32; int sh=2*(i%32);
        if(v>0){ unsigned __int128 a=((unsigned __int128)(unsigned)v)<<sh; unsigned __int128 s=(unsigned __int128)lp[li]+(uint64_t)a; lp[li]=(mp_limb_t)s; unsigned __int128 c=(s>>64)+(a>>64); size_t k=li+1; while(c){ unsigned __int128 s2=(unsigned __int128)lp[k]+(uint64_t)c; lp[k]=(mp_limb_t)s2; c=(s2>>64); k++; } }
        else { unsigned __int128 a=((unsigned __int128)(unsigned)(-v))<<sh; unsigned __int128 s=(unsigned __int128)ln[li]+(uint64_t)a; ln[li]=(mp_limb_t)s; unsigned __int128 c=(s>>64)+(a>>64); size_t k=li+1; while(c){ unsigned __int128 s2=(unsigned __int128)ln[k]+(uint64_t)c; ln[k]=(mp_limb_t)s2; c=(s2>>64); k++; } } }
    Z a,b; mpz_import(a.get_mpz_t(),nl,-1,sizeof(mp_limb_t),0,0,lp.data()); mpz_import(b.get_mpz_t(),nl,-1,sizeof(mp_limb_t),0,0,ln.data());
    mpz_mul_2exp(out.get_mpz_t(),X.get_mpz_t(),2*n); out+=a; out-=b;
}
static int8_t DLT[22][3]; static bool DLinit=false;
static void initDL(){ if(DLinit) return; DLinit=true;
    for(int p=6;p<22;p++){ const Tab& tb=TAB[p]; for(int rem=0;rem<3;rem++){ int rr= tb.Y==3? rem:0; int rm=0; for(int k=0;k<tb.per;k++) if(tb.s[k]<=rr) rm=k; DLT[p][rem]= tb.Y==3? rm-4*rem : rm; } } }

static bool needNorm=false; static void normalizeAll(); static bool fixThr(size_t lowest,bool allowNorm);
// allowance of a lazy node when the node below allows R more passes
static void lazyLift(Node& nd,const Z& R){
    initDL(); size_t len=nd.lv.size(); static vector<int8_t> dl; dl.assign(len,0);
    Z X=R; size_t b=len; int xm=mpz_fdiv_ui(X.get_mpz_t(),3); size_t xbits=mpz_sizeinbase(Z(X+5).get_mpz_t(),2);
    for(size_t l=len;l-->0;){
        const Lev& L=nd.lv[l];
        if(L.ix){ if(L.lg < (double)(xbits+2*(b-l))+1) die("an inexact digit is close to its deadline"); }
        else if(mpz_sizeinbase(L.n.get_mpz_t(),2) <= xbits+2*(b-l)){
            nExact++;
            int pn; if(l+1<len) pn=nd.lv[l+1].p; else { if(nd.yin!=0||nd.yref!=0){ if(getenv("GZDBG")) fprintf(stderr,"growZ: len %zu nbits %zu xbits %zu b-l %zu Rbits %zu yref bits %zu\n",len,mpz_sizeinbase(L.n.get_mpz_t(),2),xbits,b-l,mpz_sizeinbase(R.get_mpz_t(),2),mpz_sizeinbase(nd.yref.get_mpz_t(),2)); needNorm=true; return; } pn=nd.q; if(pn<0) die("lazy bottom without a digit below"); }
            Z ownC=firstFail(L.p,pn,true,L.n);
            Z t1; asm4(dl.data()+l+1,b-l-1,X,t1);
            Z lifted=4*t1+DLT[L.p][mpz_fdiv_ui(t1.get_mpz_t(),3)];
            if(ownC<=lifted){ X=ownC; b=l; xm=mpz_fdiv_ui(X.get_mpz_t(),3); xbits=mpz_sizeinbase(Z(X+5).get_mpz_t(),2); continue; }
        }
        int d=DLT[L.p][xm]; dl[l]=d; xm=((xm+d)%3+3)%3;
    }
    asm4(dl.data(),b,X,nd.thr); nd.own= b<len; nd.bl= b<len? (long)b : -1;
}
// allowance of an explicit zone
static void explLift(Node& nd,bool isLast,const Z& R){
    static vector<Dig> xs; xs.clear(); size_t i=nd.en.size(); bool raw=false;
    while(i-->0){ const Ent& e=nd.en[i]; if(!e.dig){ raw=true; break; } xs.push_back(Dig{e.p,e.n}); }
    if(raw || isLast){ nd.thr=tstar(xs,false); nd.own=true; }
    else { if(nd.yin!=0||nd.yref!=0) die("explicit zone with an open epoch"); nd.thr=tstarR(xs,R,nd.q,nd.own); }
    nd.bl=-1;
}
static unsigned long long nGrowZ=0;
static size_t dirty=0;   // thr of nodes 1..dirty must be recomputed
static bool fixThr(size_t lowest=1,bool allowNorm=true){
    if(dirty<lowest) return true;
    for(size_t j=min(dirty,ND.size()-1);j>=lowest;j--){
        Node& nd=ND[j]; bool last= j+1==ND.size(); Z R; if(!last) R=ND[j+1].thr+ND[j+1].off;
        if(!last && R<0) die("negative allowance");
        if(nd.lazy){ if(last) die("lazy node at the far end"); lazyLift(nd,R);
            if(needNorm){ needNorm=false; if(!allowNorm) return false; if(j+2==ND.size()){ ZKEEP+=8; nGrowZ++; } normalizeAll(); return fixThr(); } }
        else explLift(nd,last,R);
    }
    dirty=lowest-1; return true;
}
static int topPhase(const Node& nd){ if(nd.lazy) return nd.lv[0].p; if(nd.en.empty()||!nd.en.back().dig) return -1; return nd.en.back().p; }

// bring node j to the present, given the number of calls it has received since its origin, and make now its origin
static void reorigin(size_t j,const Z& cin){
    Node& nd=ND[j]; Z O;
    if(cin<0) die("reorigin: negative call count");
    if(nd.lazy){
        size_t len=nd.lv.size();
        if(cin!=0){
            static vector<uint8_t> h,hm; h.assign(len+1,0); hm.assign(len+2,0);
            { size_t nl=mpz_size(cin.get_mpz_t()); for(size_t l=0;l<len;l++){ size_t li=l/32; h[l]= li<nl? (mpz_getlimbn(cin.get_mpz_t(),li)>>(2*(l%32)))&3 : 0; }
              Z top; mpz_tdiv_q_2exp(top.get_mpz_t(),cin.get_mpz_t(),2*len); hm[len]=mpz_fdiv_ui(top.get_mpz_t(),3);
              for(size_t l=len;l-->0;) hm[l]=(hm[l+1]+h[l])%3; }
            int e=0; Z Bl,t; size_t cbits=mpz_sizeinbase(cin.get_mpz_t(),2);
            for(size_t l=0;l<len;l++){
                Lev& L=nd.lv[l]; const Tab& tb=TAB[L.p]; int x=h[l]+e; int c= x>=0? x/4 : -((-x+3)/4); int b=x-4*c;
                int am=((hm[l+1]+c)%3+3)%3; int r,sub; if(tb.per==12){ r=4*am+b; sub=am; } else if(tb.per==4){ r=b; sub=0; } else die("group-0 digit in a lazy node");
                bool needB= !L.ix || (l>0 && !nd.lv[l-1].ix) || l+1==len;
                if(needB){ mpz_tdiv_q_2exp(Bl.get_mpz_t(),cin.get_mpz_t(),2*(l+1)); Bl+=c-sub; }
                // u = B + u[r], g = 2B + g[r], s = B + s[r]
                if(!L.ix){ L.n-=Bl; L.n-=tb.u[r]; }
                else { // calls into this level <= (cin >> 2l) + 4
                    double cb= (cbits>2*l? (double)(cbits-2*l) : 0.0); if(cb<2) cb=2; cb+=1;
                    if(cb > L.lg-1) die("an inexact digit may have run out");
                    double xx=exp2(cb-L.lg); L.lg+= (xx>1e-15? log2(1-xx) : 0.0) - 1e-12; }
                if(l>0 && !nd.lv[l-1].ix){ t=Bl*2; t+=tb.g[r]; nd.lv[l-1].n+=t; if(nd.lv[l-1].n<0) die("reorigin: negative count in a lazy node"); }
                e=c-sub+tb.s[r]; L.p=tb.ph[r];
                if(l+1==len){ O=Bl+tb.s[r]; }
            }
        }
        // bottom: yields of the digit below
        if(nd.q>=0){ Z d=O-nd.yref; if(d<0) die("reorigin: epoch"); if(!nd.lv[len-1].ix){ Z y=nd.yin+yieldsOf(nd.q,d); nd.lv[len-1].n+=y; } nd.q=phaseAfter(nd.q,d); }
        if(!nd.lv[len-1].ix && nd.lv[len-1].n<0) die("reorigin: negative count at a lazy bottom");
        nd.yin=0; nd.yref=0;
    } else {
        static vector<Dig> xs; xs.clear(); size_t i=nd.en.size(); bool raw=false;
        while(i-->0){ Ent& e=nd.en[i]; if(!e.dig){ raw=true; break; } xs.push_back(Dig{e.p,Z()}); mpz_swap(xs.back().n.get_mpz_t(),e.n.get_mpz_t()); }
        bool below= !raw && nd.q>=0; Z e;
        // two passes for the bottom yields: first find P
        { Z T=cin; size_t k=0; while(k<xs.size() && T!=0){ const Tab& tb=TAB[xs[k].p]; Z kk; unsigned long r=mpz_fdiv_q_ui(kk.get_mpz_t(),T.get_mpz_t(),tb.per); T=kk*tb.Y+tb.s[r]; k++; } O=T; if(O!=0 && !below) die("reorigin: calls leak out of an explicit zone"); }
        Z yb; if(below){ Z d=O-nd.yref; if(d<0) die("reorigin: epoch (explicit)"); yb=nd.yin+yieldsOf(nd.q,d); nd.q=phaseAfter(nd.q,d); }
        Z P; applyR(cin,xs,e,P,below?0:-1,below?&yb:nullptr);
        nd.yin=0; nd.yref=0;
        size_t k=0; i=nd.en.size(); while(i-->0){ Ent& en=nd.en[i]; if(!en.dig) break; en.p=xs[k].p; mpz_swap(en.n.get_mpz_t(),xs[k].n.get_mpz_t()); k++; }
        (void)e;   // yields to the node above are booked through its epoch
    }
    nd.off+=cin;
    if(j+1<ND.size()) ND[j+1].off-=O;
    if(dirty<j) dirty=j;
}

// ---------------------------------------------------------------- structure changes
static void eraseNode(size_t j){ ND.erase(ND.begin()+j); }
static bool anyInexact(){ for(auto& nd:ND) if(nd.lazy) for(auto& L:nd.lv.v) if(L.ix) return true; return false; }
// everything explicit, in F
static void materializeAll(){
    nMat++;
    for(size_t j=1;j<ND.size();j++){ Z cin=-ND[j].off; reorigin(j,cin); }
    vector<Ent> all;
    for(size_t j=ND.size();j-->1;){
        Node& nd=ND[j];
        if(nd.lazy){ for(auto& L:nd.lv.v) all.push_back(entOf(L)); }
        else for(auto& e:nd.en) all.push_back(std::move(e));
    }
    for(auto& e:ND[0].en) all.push_back(std::move(e));
    ND.resize(1); ND[0].en.swap(all); ND[0].lazy=false; dirty=0;
}
static bool lazifiable(const Ent& e){ return e.dig && e.p>=6 && (e.ix || isBig(e.n)); }
// F (nearest FKEEP entries) | lazy stretches and explicit zones | Z (the far ZKEEP digits and the tail)
static void normalizeAll(){
    nNorm++;
    materializeAll();
    vector<Ent> all; all.swap(ND[0].en); size_t n=all.size();
    if(IXON){ // digits far from the front whose count is far beyond anything they can be asked for: keep a lower bound only
        vector<char> cand(n,0); for(size_t x=0;x<n;x++){ Ent& e=all[x]; size_t d=n-1-x;
            cand[x]= lazifiable(e) && d>=FKEEP+BUF && (e.ix || (double)mpz_sizeinbase(e.n.get_mpz_t(),2)-2.0*(double)x>=SLACK); }
        vector<size_t> below(n,0),above(n,0); for(size_t x=1;x<n;x++) below[x]= cand[x-1]? below[x-1]+1 : 0; for(size_t x=n-1;x-->0;) above[x]= cand[x+1]? above[x+1]+1 : 0;
        for(size_t x=0;x<n;x++){ Ent& e=all[x]; if(cand[x] && !e.ix && below[x]>=IXM && above[x]>=IXM){ e.ix=true; e.lg=(double)mpz_sizeinbase(e.n.get_mpz_t(),2)-1; e.n=0; nConv++; } } }
    size_t zEnd=0; { size_t digs=0; while(zEnd<n && (digs<ZKEEP || !all[zEnd].dig)){ if(all[zEnd].dig) digs++; zEnd++; } }
    // every raw entry of the far part belongs to Z
    { size_t lastRaw=0; bool any=false; for(size_t i=0;i<n && i<zEnd+64;i++) if(!all[i].dig){ lastRaw=i; any=true; } if(any && lastRaw>=zEnd) zEnd=lastRaw+1; }
    size_t fBeg= n>FKEEP? n-FKEEP : 0; if(fBeg<zEnd) fBeg=zEnd;
    while(fBeg>zEnd && !lazifiable(all[fBeg-1])) fBeg--;          // F takes the non-lazy entries next to it
    while(zEnd<fBeg && !lazifiable(all[zEnd])) zEnd++;            // and so does Z
    vector<Node> nn; nn.emplace_back();                            // F
    // middle, built far -> near, then reversed into near -> far order
    vector<Node> mid; size_t i=zEnd;
    while(i<fBeg){
        bool lz=lazifiable(all[i]); size_t k=i; while(k<fBeg && lazifiable(all[k])==lz) k++;
        Node nd; nd.lazy=lz;
        if(lz){ for(size_t x=i;x<k;x++) nd.lv.v.push_back(levOf(all[x])); }
        else for(size_t x=i;x<k;x++) nd.en.push_back(std::move(all[x]));
        mid.push_back(std::move(nd)); i=k;
    }
    for(size_t x=mid.size();x-->0;) nn.push_back(std::move(mid[x]));
    if(zEnd>0){ Node z; z.lazy=false; for(size_t x=0;x<zEnd;x++) z.en.push_back(std::move(all[x])); nn.push_back(std::move(z)); }
    for(size_t x=fBeg;x<n;x++){ if(all[x].ix) die("an inexact digit reached the front"); nn[0].en.push_back(std::move(all[x])); }
    for(size_t x=0;x<zEnd;x++) if(nn.back().en[x].ix) die("an inexact digit reached the far zone");
    ND.swap(nn);
    for(size_t j=0;j<ND.size();j++){ Node& nd=ND[j]; nd.off=0; nd.yin=0; nd.yref=0; nd.q= j+1<ND.size()? topPhase(ND[j+1]) : -1; }
    dirty=ND.size()-1;
}
// merge the explicit node j+1 into the explicit node j (both current, j+1's origin is now)
static void mergeBelow(size_t j){
    Node& a=ND[j]; Node& b=ND[j+1]; if(a.lazy||b.lazy) die("mergeBelow");
    vector<Ent> v; for(auto& e:b.en) v.push_back(std::move(e)); for(auto& e:a.en) v.push_back(std::move(e)); a.en.swap(v);
    a.q=b.q; a.yin=b.yin; a.yref=b.yref; eraseNode(j+1); if(dirty<j) dirty=j; if(dirty>=ND.size()) dirty=ND.size()-1;
}
// the explicit node kz (current, origin now) needs more entries at its far side
static void extendDown(size_t kz){
    nExt++;
    if(kz+1>=ND.size()) die("extendDown at the tail");
    { Z cin=-ND[kz+1].off; reorigin(kz+1,cin); }
    Node& z=ND[kz]; Node& b=ND[kz+1];
    if(!b.lazy){ mergeBelow(kz); return; }
    size_t c=min<size_t>(4,b.lv.size());
    vector<Ent> add; for(size_t l=c;l-->0;){ if(b.lv[l].ix) die("extendDown into inexact digits"); add.push_back(entOf(b.lv[l])); }
    z.en.insert(z.en.begin(),make_move_iterator(add.begin()),make_move_iterator(add.end()));
    b.lv.v.resize(b.lv.v.size()-c);
    if(b.lv.empty()){ z.q=b.q; z.yin=b.yin; z.yref=b.yref; eraseNode(kz+1); if(kz+1<ND.size() && !ND[kz+1].lazy && kz+1<ND.size()){ Z cin=-ND[kz+1].off; reorigin(kz+1,cin); mergeBelow(kz); } }
    else { z.q=b.lv[0].p; z.yin=0; z.yref=0; }
    if(dirty<kz+1) dirty=min(kz+1,ND.size()-1);
}

// ---------------------------------------------------------------- stepping
static inline Ent& FA(size_t i){ return ND[0].en[ND[0].en.size()-1-i]; }
// closed-form batch from the front. returns true if at least one call was applied
static bool batchF(){
    fixThr();
    vector<Ent>& F=ND[0].en;
    static vector<Dig> xs; xs.clear(); size_t D=8; Z Ts; size_t m=0; bool exhausted=false; bool viaBelow=false; int pn=-1; bool own;
    while(true){
        while(xs.size()<D){ if(m<F.size() && FA(m).dig){ xs.push_back(Dig{FA(m).p,FA(m).n}); m++; } else { exhausted=true; break; } }
        if(exhausted){
            bool raw= m<F.size();
            if(raw || ND.size()==1){ Ts=tstar(xs,false); }
            else { Node& n1=ND[1]; Z cin=-n1.off; pn=topPhase(n1); if(pn>=0) pn=phaseAfter(pn,cin); Z R=n1.thr-cin; if(R<0) die("node 1 over its allowance"); Ts=tstarR(xs,R,pn,own); viaBelow=true; }
            break;
        }
        Ts=tstar(xs,false);
        Z Tf=tstar(xs,true);
        if(Tf==Ts) break;
        D*=4;
    }
    if(Ts==0) return false;
    Z e,P;
    if(viaBelow){
        // two passes: P first (for the yields into the last digit of F)
        Z T=Ts; size_t k=0; while(k<xs.size() && T!=0){ const Tab& tb=TAB[xs[k].p]; Z kk; unsigned long r=mpz_fdiv_q_ui(kk.get_mpz_t(),T.get_mpz_t(),tb.per); T=kk*tb.Y+tb.s[r]; k++; }
        Z yb; if(T!=0){ if(pn<0) die("batchF: leak"); yb=yieldsOf(pn,T); }
        applyR(Ts,xs,e,P,pn,&yb);
        if(P!=0) ND[1].off-=P;
    } else { applyR(Ts,xs,e,P,-1,nullptr); }
    for(size_t i=0;i<xs.size();i++){ FA(i).p=xs[i].p; mpz_swap(FA(i).n.get_mpz_t(),xs[i].n.get_mpz_t()); }
    KF+=e; nb_++;
    return true;
}
// explicit nodes right above the zone kz are merged into it; a zone right below F becomes part of F. returns the zone's index
static size_t settle(size_t kz){
    while(kz>=1){
        if(kz==1){ vector<Ent> v; for(auto& e:ND[1].en) v.push_back(std::move(e)); for(auto& e:ND[0].en) v.push_back(std::move(e)); ND[0].en.swap(v);
            eraseNode(1); if(dirty>=ND.size()) dirty=ND.size()-1; return 0; }
        if(!ND[kz-1].lazy){ Z t=ND[kz-1].thr; reorigin(kz-1,t); mergeBelow(kz-1); kz--; continue; }
        break;
    }
    return kz;
}
// the zone's top digit handles the call: bring the bottom digit of the lazy node above into the zone
static size_t pullAbove(size_t kz){
    nPull++;
    { Z t=ND[kz-1].thr; if(kz-1==1 && -ND[1].off!=t) die("pullAbove: node 1 not at its allowance"); reorigin(kz-1,t); }
    Node& A=ND[kz-1]; Node& z=ND[kz];
    if(A.lv.v.front().ix) die("pullAbove from an inexact digit"); Ent e=entOf(A.lv.v.front()); A.lv.v.erase(A.lv.v.begin());
    z.en.push_back(std::move(e)); A.q=z.en.back().p; A.yin=0; A.yref=0;
    if(A.lv.empty()){ z.off=A.off; eraseNode(kz-1); kz--; if(dirty>=ND.size()) dirty=ND.size()-1; return settle(kz); }
    return kz;
}
static void digestLine(); static void pdigestLine();
static FILE* DGF=nullptr; static FILE* PDG=nullptr;
static void materializeExact(){ if(anyInexact()) die("the whole tape is needed but some digits are inexact"); materializeAll(); }
// where does one more (non-failing) call into node kb stop? pstar: phase of the digit that handles it
static bool findStop(size_t kb,const Z& cin,int& pstar,bool& atTop){
    Node& nd=ND[kb];
    if(!nd.lazy){ if(nd.en.empty()||!nd.en.back().dig) return false; int ph=phaseAfter(nd.en.back().p,cin); if(qoF(ph)) return false; pstar=ph; atTop=true; return true; }
    size_t len=nd.lv.size(); size_t nl=mpz_size(cin.get_mpz_t()); int hmv=mpz_fdiv_ui(cin.get_mpz_t(),3); int e=0;
    for(size_t l=0;l<len;l++){
        const Lev& L=nd.lv[l]; const Tab& tb=TAB[L.p]; size_t li=l/32; int h= li<nl? (mpz_getlimbn(cin.get_mpz_t(),li)>>(2*(l%32)))&3 : 0;
        int x=h+e; int c= x>=0? x/4 : -((-x+3)/4); int b=x-4*c; int hn=((hmv-h)%3+3)%3;   // (cin>>2(l+1)) mod 3
        int am=((hn+c)%3+3)%3; int r,sub; if(tb.per==12){ r=4*am+b; sub=am; } else { r=b; sub=0; }
        int ph=tb.ph[r]; if(!qoF(ph)){ pstar=ph; atTop= l==0; return true; }
        e=c-sub+tb.s[r]; hmv=hn;
    }
    return false;
}
static unsigned long long nStand=0,nStandFail=0;
// the failing call on EV with a stand-in digit for everything below (node kb): allowed when one more call into kb is
// served normally. The stand-in has the phase of the digit that will handle that call and a long count.
// returns simCore's code, or 9 when the stand-in does not apply (EV and KF are then unchanged).
static int simWithStandIn(vector<Ent>& EV,long forceLo,size_t& nc,size_t kb,bool& called){
    called=false;
    if(!fixThr(kb,false)) return 9;
    Node& b=ND[kb]; Z cin=-b.off; if(cin>=b.thr) return 9;
    int pstar; bool atTop; if(!findStop(kb,cin,pstar,atTop)) return 9;
    { static int m=getenv("SMODE")?atoi(getenv("SMODE")):0; if((m&1) && qYF(pstar) && !atTop) return 9; if((m&2) && atTop) return 9; if((m&4) && qYF(pstar)) return 9; if((m&8) && takeF(pstar)) return 9; if((m&16) && forceLo>=0) return 9; if((m&32) && forceLo<0) return 9; }
    if(EV.empty() || !EV[0].dig || !isBig(EV[0].n) || !qoF(EV[0].p)) return 9;   // the digit next to the stand-in must be a long passing digit
    size_t mb=mpz_sizeinbase(KF.get_mpz_t(),2); for(auto& e:EV){ size_t x=mpz_sizeinbase(e.n.get_mpz_t(),2); if(x>mb) mb=x; }
    Z P=Z(1)<<(mb+80);
    static vector<Ent> bak; bak=EV; Z kbak=KF;
    { Ent si; si.dig=true; si.w=-1; si.p=pstar; si.n=P; EV.insert(EV.begin(),si); }
    int r=simCore(EV,false,forceLo,nc);
    if(r!=0){ if(getenv("SDBG")) fprintf(stderr,"standin fail#%llu code %d pstar %d atTop %d forced %ld\n",nfail_,r,pstar,(int)atTop,forceLo); EV.swap(bak); KF=kbak; nStandFail++; return r==2? 9 : r; }
    Ent& s0=EV[0]; bool ok=false;
    if(s0.dig && abs(s0.n-P)<(Z(1)<<40) && EV.size()>=2){
        Z d=s0.n-P; int y= qYF(pstar)?1:0;
        // exactly one normal call: the stand-in advanced once, the digit next to it relayed once (and got the yield)
        if(s0.p==QQn(pstar) && d==-takeF(pstar) && EV[1].dig && EV[1].p==QQn(bak[0].p) && EV[1].n==bak[0].n+y){ ok=true; called=true; if(y && !atTop) EV[1].n-=1; }
    }
    if(getenv("SDBG")){ fprintf(stderr,"standin fail#%llu pstar %d forced %ld ok %d | before far:",nfail_,pstar,forceLo,(int)ok);
        for(size_t i=0;i<5 && i<bak.size();i++) fprintf(stderr," %d:%zu",bak[i].dig?bak[i].p:-1,mpz_sizeinbase(bak[i].n.get_mpz_t(),2));
        fprintf(stderr," | after far:"); for(size_t i=0;i<6 && i<EV.size();i++){ fprintf(stderr," %d:",EV[i].dig?EV[i].p:-1); bool f=false; for(size_t q=0;q<6&&q<bak.size();q++){ Z d=EV[i].n-bak[q].n; if(abs(d)<1000){ fprintf(stderr,"b%zu%+ld",q,d.get_si()); f=true; break; } } if(!f){ Z d=EV[i].n-P; if(abs(d)<1000) fprintf(stderr,"P%+ld",d.get_si()); else fprintf(stderr,"?%zu",mpz_sizeinbase(EV[i].n.get_mpz_t(),2)); } }
        fprintf(stderr," sizes %zu -> %zu\n",bak.size(),EV.size()); }
    if(!ok){ EV.swap(bak); KF=kbak; nStandFail++; return 9; }
    EV.erase(EV.begin()); nStand++;
    return 0;
}
// the failing call. returns false to stop (HALTED set)
static bool failingCall(){
    nfail_++;
    if(DGF) digestLine();
    if(PDG) pdigestLine();
    fixThr();
    vector<Ent>* F=&ND[0].en;
    // where is the handler?
    size_t m=0; while(m<F->size() && FA(m).dig) m++;
    size_t j=0; while(j<m && qoF(FA(j).p)) j++;
    size_t kz=0;
    if(j==F->size() && ND.size()>1){
        // the call leaves F: walk down to the node that handles it
        kz=1;
        if(-ND[1].off!=ND[1].thr) die("failing call below F but node 1 is not at its allowance");
        while(!ND[kz].own){ kz++; if(kz>=ND.size()) die("no handler"); }
        Node& nd=ND[kz];
        if(nd.lazy){
            nMev++;
            long i=nd.bl; Z t=nd.thr; reorigin(kz,t);
            size_t len=ND[kz].lv.size(); size_t a= i>0? i-1:0, b=min<size_t>(i+2,len);
            Node A,E,B; A.lazy=true; B.lazy=true; E.lazy=false;
            { vector<Lev>& v=ND[kz].lv.v; // stored bottom first: [0,len-b) is B, [len-b,len-a) the window, [len-a,len) is A
              for(size_t x=len-a;x<len;x++) A.lv.v.push_back(std::move(v[x]));
              for(size_t x=len-b;x<len-a;x++){ if(v[x].ix) (fprintf(stderr,"lazy event: node %zu of %zu, level %ld of %zu, window %zu..%zu\n",kz,ND.size(),i,len,a,b),die("a digit next to a failing one is inexact")); E.en.push_back(entOf(v[x])); }
              v.resize(len-b); B.lv.v.swap(v); }
            A.off=ND[kz].off; A.q=E.en.back().p; 
            B.q=ND[kz].q; B.off=0; E.off=0;
            if(B.lv.empty()){ E.q=ND[kz].q; } else E.q=B.lv[0].p;
            vector<Node> rep; if(!A.lv.empty()) rep.push_back(std::move(A)); else E.off=ND[kz].off;
            size_t ei=rep.size(); rep.push_back(std::move(E)); if(!B.lv.empty()) rep.push_back(std::move(B));
            ND.erase(ND.begin()+kz); ND.insert(ND.begin()+kz,make_move_iterator(rep.begin()),make_move_iterator(rep.end()));
            kz+=ei; if(dirty<kz+1) dirty=min(kz+1,ND.size()-1);
            // an explicit node right below? merge it
            if(kz+1<ND.size() && !ND[kz+1].lazy){ Z cin=-ND[kz+1].off; reorigin(kz+1,cin); mergeBelow(kz); }
        } else { nZev++; Z t=nd.thr; reorigin(kz,t); }
        kz=settle(kz);
    }
    long lo=15;
    while(true){
        if(kz==0){
            nFev++;
            while(true){
                size_t nc; int r=simCore(ND[0].en,ND.size()==1,-1,nc);
                if(r==0) break;
                if(r==1) return false;
                if(r==2){ bool called=false; int r2= ND.size()>1? simWithStandIn(ND[0].en,-1,nc,1,called) : 9;
                    if(r2==0){ if(called) ND[1].off-=1; break; }
                    if(r2==1) return false;
                    if(r2==5){ materializeExact(); continue; }
                    extendDown(0); continue; }
                if(r==5){ materializeExact(); continue; }
                die("unexpected code from simCore (front)");
            }
            return true;
        }
        // zone below lazy nodes: tape = zone ++ the nearest lo+1 entries of F
        vector<Ent>& Fv=ND[0].en;
        bool okF=!Fv.empty(); for(auto& e:Fv) if(!e.dig||!qoF(e.p)){ okF=false; break; }
        if(!okF) die("F is not all passing digits for a call handled below it");
        if(lo>(long)Fv.size()-1) lo=(long)Fv.size()-1;
        static vector<Ent> EV; EV.clear();
        for(auto& e:ND[kz].en) EV.push_back(e);
        for(size_t i=Fv.size()-(lo+1);i<Fv.size();i++) EV.push_back(Fv[i]);
        size_t nc=0;
        int r=simCore(EV,kz+1==ND.size(),lo,nc);
        bool subCalled=false;
        if(r==2){ int r2= kz+1<ND.size()? simWithStandIn(EV,lo,nc,kz+1,subCalled) : 9; if(r2==9){ extendDown(kz); continue; } r=r2; }
        if(r==1) return false;
        if(r==2) die("zone: unexpected code 2");
        if(r==3){ kz=pullAbove(kz); continue; }
        if(r==4||r==6){ if(lo+1>=(long)Fv.size()){ materializeExact(); kz=0; } else lo= r==6? lo+1 : min<long>(2*lo+1,(long)Fv.size()-1); continue; }
        if(r==5){ materializeExact(); kz=0; continue; }
        if(r!=0) die("unexpected code from simCore (zone)");
        // commit
        Fv.resize(Fv.size()-(lo+1)); for(auto& e:Fv) e.p=QQn(e.p);
        for(size_t i=EV.size()-nc;i<EV.size();i++) Fv.push_back(std::move(EV[i]));
        EV.resize(EV.size()-nc); ND[kz].en.swap(EV);
        Node& z=ND[kz]; Node& A=ND[kz-1];
        { Z d=z.off-A.yref; if(d<0) die("epoch above the zone"); if(A.q>=0) A.yin+=yieldsOf(A.q,d); A.q=topPhase(z); if(A.q<0) die("zone top is not a digit"); }
        z.off+=1; A.yref=z.off;
        ND[1].off-=1;
        if(subCalled) ND[kz+1].off-=1;
        if(kz+1<ND.size()){ Node& b=ND[kz+1]; Z cin=-b.off; int tp=topPhase(b); z.q= tp>=0? phaseAfter(tp,cin) : -1; } else z.q=-1;
        z.yin=0; z.yref=0;
        if(dirty<kz) dirty=kz;
        return true;
    }
}

// ---------------------------------------------------------------- output
static void fullList(vector<Ent>& out){
    vector<Node> keep=ND; size_t d=dirty; unsigned long long m=nMat; materializeAll(); out.swap(ND[0].en); ND.swap(keep); dirty=d; nMat=m;
}
static void pdigestLine(){
    uint64_t h=1469598103934665603ULL; auto mix=[&](uint64_t x){ h^=x; h*=1099511628211ULL; }; auto mixz=[&](const Z& z){ size_t nl=mpz_size(z.get_mpz_t()); mix(nl); for(size_t q=0;q<nl;q++) mix(mpz_getlimbn(z.get_mpz_t(),q)); };
    mixz(KF); vector<Ent>& F=ND[0].en; for(size_t i=0;i<2 && i<F.size();i++){ Ent& e=F[F.size()-1-i]; mix(e.dig? e.p : 100+e.w); mixz(e.n); }
    fprintf(PDG,"%llu %016llx\n",nfail_,(unsigned long long)h);
}
static void digestLine(){
    static vector<Ent> EN; fullList(EN);
    static Tape tv; tv.L.clear(); tv.R.clear(); tv.q=3; tv.dR=true; for(auto& e:EN) pushEnt(tv.R,e); pushItem(tv.R,1,WW,KF); fold(tv.R,1);
    static TS ts3; ts3.init(tv.R); Cur c3{0,0}; Z k3=countW(ts3,c3); vector<Dig> ys; while(parseOne(ts3,c3,ys)){}
    uint64_t h=1469598103934665603ULL; auto mix=[&](uint64_t x){ h^=x; h*=1099511628211ULL; }; auto mixz=[&](const Z& z){ size_t nl=mpz_size(z.get_mpz_t()); mix(nl); for(size_t q=0;q<nl;q++) mix(mpz_getlimbn(z.get_mpz_t(),q)); };
    mixz(k3); for(auto&d:ys){ mix(d.p); mixz(d.n); } fprintf(DGF,"%zu %016llx\n",ys.size(),(unsigned long long)h);
}
static string farStr(int m){ const vector<Ent>& EN=ND.back().en; string s; int c=0; for(size_t i=0;i<EN.size()&&c<m;i++){ if(EN[i].dig){ string ns=EN[i].n.get_str(); if(ns.size()>14) ns="e"+to_string(ns.size()-1); s+=to_string(EN[i].p)+":"+ns+" "; c++; } else { s+="[raw] "; c++; } } return s; }
static size_t nDigits(){ size_t n=0; for(auto& nd:ND){ if(nd.lazy) n+=nd.lv.size(); else for(auto& e:nd.en) n+=e.dig; } return n; }
static size_t nInexact(){ size_t n=0; for(auto& nd:ND) if(nd.lazy) for(auto& L:nd.lv.v) n+=L.ix; return n; }
static void saveState(const char* fn){
    vector<Ent> EN; fullList(EN);
    string tmp=string(fn)+".tmp"; FILE* f=fopen(tmp.c_str(),"w");
    fprintf(f,"nl2 %zu %llu %llu\nk %s\n",EN.size(),nb_,nfail_,KF.get_str(16).c_str());
    for(auto& e:EN){ if(e.dig && e.ix) fprintf(f,"I %d %.17g\n",e.p,e.lg); else if(e.dig) fprintf(f,"D %d %s\n",e.p,e.n.get_str(16).c_str()); else { fputs("R ",f); for(uint8_t c:WORDS[e.w]) fputc('0'+c,f); fprintf(f," %s\n",e.n.get_str(16).c_str()); } }
    fclose(f); rename(tmp.c_str(),fn);
}
static bool loadState(const char* fn){
    ND.clear(); ND.emplace_back(); vector<Ent>& EN=ND[0].en;
    ifstream in(fn); if(!in) return false; string tag; in>>tag;
    if(tag=="nl1"||tag=="nl2"){ size_t n; in>>n>>nb_>>nfail_; string ks; in>>tag>>ks; KF.set_str(ks,16);
        for(size_t i=0;i<n;i++){ string a,b,c; in>>a>>b>>c; Ent e; if(a=="I"){ e.dig=true; e.w=-1; e.p=atoi(b.c_str()); e.ix=true; e.lg=atof(c.c_str()); EN.push_back(e); continue; } if(a=="D"){ e.dig=true; e.w=-1; e.p=atoi(b.c_str()); } else { e.dig=false; e.p=-1; Wd w; for(char ch:b) w.push_back(ch-'0'); e.w=wid(w); } e.n.set_str(c,16); EN.push_back(e); }
        return true; }
    in.close();
    Tape t; string extra; if(!load(t,fn,extra)) return false;
    if(!uPoint(t)){ fprintf(stderr,"checkpoint is not at a U-point\n"); return false; }
    vector<Dig> qs; vector<Ent> rest; if(!parseTape(t,KF,qs,rest)) return false;
    EN=rest; for(long i=(long)qs.size()-1;i>=0;i--){ Ent e; e.dig=true; e.w=-1; e.p=qs[i].p; e.n=qs[i].n; EN.push_back(e); }
    return true;
}
int main(int argc,char**argv){
    init(); steps_known=false;
    if(argc<4){ fprintf(stderr,"nl2 in out seconds [digestfile]\n"); return 1; }
    if(!loadState(argv[1])){ fprintf(stderr,"cannot load\n"); return 1; }
    double secs=atof(argv[3]); if(argc>4) DGF=fopen(argv[4],"w");
    if(getenv("BIGBITS")) BIGBITS=atoi(getenv("BIGBITS"));
    if(getenv("FKEEP")) FKEEP=atoi(getenv("FKEEP")); if(getenv("FMAX")) FMAX=atoi(getenv("FMAX")); if(getenv("FMIN")) FMIN=atoi(getenv("FMIN"));
    if(getenv("ZKEEP")) ZKEEP=atoi(getenv("ZKEEP")); if(getenv("NDMAX")) NDMAX=atoi(getenv("NDMAX"));
    DBG=getenv("DBG")!=nullptr; if(getenv("BUF")) BUF=atoi(getenv("BUF")); if(getenv("IX")) IXON=atoi(getenv("IX"))!=0; if(getenv("SLACK")) SLACK=atof(getenv("SLACK")); if(getenv("IXM")) IXM=atoi(getenv("IXM"));
    if(getenv("PDG")) PDG=fopen(getenv("PDG"),"w");
    normalizeAll(); size_t nF=ND[0].en.size(), nN=ND.size();
    auto t0=chrono::steady_clock::now(); unsigned long long it=0; double nextRep=0; double rep=getenv("REP")?atof(getenv("REP")):0;
    unsigned long long maxFail= getenv("MAXFAIL")? strtoull(getenv("MAXFAIL"),0,10) : ~0ULL;
    while(true){
        if((++it&0xff)==0){ double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>secs) break;
            if(rep>0 && el>nextRep){ nextRep=el+rep; fprintf(stderr,"t %.0f batches %llu fails %llu digits %zu nodes %zu F %zu far: %s\n",el,nb_,nfail_,nDigits(),ND.size(),ND[0].en.size(),farStr(5).c_str()); } }
        if(nfail_>=maxFail) break;
        if(batchF()) continue;
        if(!failingCall()) break;
        if((ND[0].en.size()>FMAX || ND.size()>NDMAX || (ND[0].en.size()<FMIN && ND.size()>1)) && !(ND[0].en.size()==nF && ND.size()==nN)){ normalizeAll(); nF=ND[0].en.size(); nN=ND.size(); }
    }
    printf("result %d batches %llu fails %llu elided %llu retryE %llu retryW %llu fullfb %llu localit %llu digits %zu nodes %zu\n",HALTED,nb_,nfail_,nelide_,nretryE,nretryW,nfullfb,nlocalit,nDigits(),ND.size());
    printf("events front %llu far/zone %llu lazy %llu | normalize %llu exactcmp %llu pull %llu extend %llu materialize %llu growZ %llu zkeep %zu inexact %zu standin %llu/%llu\nfar: %s\n",nFev,nZev,nMev,nNorm,nExact,nPull,nExt,nMat,nGrowZ,ZKEEP,nInexact(),nStand,nStandFail,farStr(6).c_str());
    saveState(argv[2]);
    return HALTED==1?10:(HALTED==2?11:(HALTED?12:0));
}
