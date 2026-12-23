// nl.cpp: digit-list simulator for DeepMind's table started in state C (near-end liveness, brainstorm-50 item 2).
// The tape at a U-point is  U | W^k | entries...  where an entry is a canonical digit (Q0[p] W^n) or a raw item.
// Steps: (a) DeepMind's closed-form batch on the canonical prefix (same code as fe.cpp);
//        (b) when the next call fails, that one call is simulated physically (fe.cpp machinery, no batch) on a short
//            tape: the digits in front, the digits around the one that handles the call, and nothing in between.
//            The long passing digits in between are elided; they only relay the call (phase p -> QQn(p), count kept).
//            Guards: the long block left of the elided stretch must be crossed exactly once each way, and the last
//            block of the window must not be crossed; otherwise the call is redone with a larger tape.
#include "fe3.cpp"
struct Ent{ bool dig; int p; int w; Z n; };
static vector<Ent> EN;   // far -> near; back() is next to the front block
static Z KF;
static unsigned long long nb_=0,nfail_=0,nelide_=0,nretryE=0,nretryW=0,nfullfb=0,nlocalit=0;
static int BIGBITS=64;
static inline bool isBig(const Z& n){ return mpz_sizeinbase(n.get_mpz_t(),2)>(size_t)BIGBITS; }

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
// parse a tape at a U-point into front count, canonical digits, and the rest (far -> near)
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
    while(ts.has(d.i)){ rt.push_back(ts.tk[d.i]); d.i++; }   // tokenizes everything that is left
    if(ts.bad) return false;
    for(int i=(int)rt.size()-1;i>=0;i--){
        Ent e; e.dig=false; e.p=-1;
        if(rt[i].run){ e.w=WW; e.n=rt[i].n; } else { e.w= rt[i].c?C1:C0; e.n=1; }
        if(!rest.empty() && !rest.back().dig && rest.back().w==e.w) rest.back().n+=e.n; else rest.push_back(e);
    }
    return true;
}
// returns 0 = next U-point, 1 = halt, 2 = glider, 3 = iteration limit
static int localRun(Tape& t,long maxIter){
    for(long it=0;it<maxIter;it++){
        if(it>0 && uPoint(t)){ // stop only where the front is canonical: a W block or a digit right after U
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
static inline Ent& EA(size_t i){ return EN[EN.size()-1-i]; }   // i-th entry from the near end
static size_t prefixLen(size_t cap){ size_t m=0; while(m<EN.size() && m<cap && EA(m).dig) m++; return m; }

static uint64_t digestOf(size_t& m){
    m=prefixLen(SIZE_MAX); uint64_t h=1469598103934665603ULL;
    auto mix=[&](uint64_t x){ h^=x; h*=1099511628211ULL; };
    auto mixz=[&](const Z& z){ size_t nl=mpz_size(z.get_mpz_t()); mix(nl); for(size_t i=0;i<nl;i++) mix(mpz_getlimbn(z.get_mpz_t(),i)); };
    mixz(KF); for(size_t i=0;i<m;i++){ mix(EA(i).p); mixz(EA(i).n); }
    return h;
}
static FILE* DGF=nullptr;
static int HALTED=0;
static string farStr(int m){ string s; int c=0; for(size_t i=0;i<EN.size()&&c<m;i++){ if(EN[i].dig){ string ns=EN[i].n.get_str(); if(ns.size()>14) ns="e"+to_string(ns.size()-1); s+=to_string(EN[i].p)+":"+ns+" "; c++; } else { s+="[raw] "; c++; } } return s; }

// one failing call. returns false if the machine halted / glider / stuck (HALTED set)
static bool failingCall(){
    nfail_++;
    size_t m=prefixLen(SIZE_MAX);
    if(DGF){ static Tape tv; tv.L.clear(); tv.R.clear(); tv.q=3; tv.dR=true; for(size_t i=EN.size();i-->0;) pushEnt(tv.R,EA(i)); pushItem(tv.R,1,WW,KF); fold(tv.R,1);
        static TS ts3; ts3.init(tv.R); Cur c3{0,0}; Z k3=countW(ts3,c3); vector<Dig> ys; while(parseOne(ts3,c3,ys)){}
        uint64_t h=1469598103934665603ULL; auto mix=[&](uint64_t x){ h^=x; h*=1099511628211ULL; }; auto mixz=[&](const Z& z){ size_t nl=mpz_size(z.get_mpz_t()); mix(nl); for(size_t q=0;q<nl;q++) mix(mpz_getlimbn(z.get_mpz_t(),q)); };
        mixz(k3); for(auto&d:ys){ mix(d.p); mixz(d.n); } fprintf(DGF,"%zu %016llx\n",ys.size(),(unsigned long long)h); }
    size_t j=0; while(j<m && qoF(EA(j).p)) j++;
    // elision candidate: longest stretch of long passing digits in [0, j)
    long lo=-1,hi=-1; { long bl=-1,best=0; for(size_t i=0;i<=j;i++){ bool ok= i<j && isBig(EA(i).n); if(ok){ if(bl<0) bl=i; } else { if(bl>=0 && (long)i-bl>best){ best=i-bl; lo=bl; hi=i-1; } bl=-1; } } if(best<6){ lo=hi=-1; } }
    bool elide = lo>=0;
    // window end: first long digit strictly after j (index from the near end), or the far end
    size_t wend=j; bool toEnd=false;
    auto nextEnd=[&](size_t from){ size_t i=from; while(true){ if(i>=EN.size()){ toEnd=true; return EN.size()-1; } if(i>j && EA(i).dig && isBig(EA(i).n)) return i; i++; } };
    wend=nextEnd(j+1);
    int wstep=1;
    for(int attempt=0;attempt<64;attempt++){
        static Tape t2; t2.L.clear(); t2.R.clear(); t2.q=3; t2.dR=true; t2.L.push_back(Item{wid(Ucells),Z(1)});
        if(EN.empty()) toEnd=true;
        if(!EN.empty()){
            for(size_t i=wend+1;i-->0;){ if(elide && (long)i>lo && (long)i<hi) continue; pushEnt(t2.R,EA(i)); }
        }
        pushItem(t2.R,1,WW,KF); fold(t2.R,1);
        WON=true; WACT[0]=WACT[1]=false; memset(WCNT,0,sizeof(WCNT));
        Z nlo;
        if(elide){ nlo=EA(lo).n; Z r=Z(1)<<40; WLO[0]=nlo-r; WHI[0]=nlo+r; WACT[0]=true;
            // uniqueness among the kept counts
            bool uniq=true; Z r2=Z(1)<<42; if(abs(KF-nlo)<r2) uniq=false;
            for(size_t i=0;i<=wend && uniq;i++){ if((long)i==lo) continue; if(elide && (long)i>lo && (long)i<hi) continue; if(abs(EA(i).n-nlo)<r2) uniq=false; }
            if(!uniq){ elide=false; nretryE++; WON=false; continue; } }
        if(!toEnd){ const Z& ne=EA(wend).n; Z r=Z(1)<<40; WLO[1]=ne-r; WHI[1]=ne+r; WACT[1]=true;
            if(elide && abs(ne-nlo)<(Z(1)<<42)){ elide=false; nretryE++; WON=false; continue; } }
        int r=localRun(t2,50000000L);
        WON=false;
        if(r==1||r==2||r==3){
            if(r!=3 && !toEnd){ /* cannot happen without touching the far end; treat as window too small */ }
            if(r==3){ fprintf(stderr,"local run hit the iteration limit\n"); HALTED=3; return false; }
            if(elide || !toEnd){ // confirm on the full tape before reporting
                elide=false; if(!toEnd){ wend=EN.size()-1; toEnd=true; } nfullfb++; continue; }
            HALTED=r; { void save(const Tape&,const char*,const string&); save(t2,"nl_final.ck", r==1?"halt":"glider"); }
            return false;
        }
        if(WACT[1] && (WCNT[1][0]||WCNT[1][1])){ nretryW++; for(int s_=0;s_<wstep && !toEnd;s_++) wend=nextEnd(wend+1); wstep*=2; continue; }
        if(elide && !(WCNT[0][1]==1 && WCNT[0][0]==1)){ nretryE++; elide=false; continue; }
        Z k2; static vector<Dig> qs; static vector<Ent> rest;
        if(!parseTape(t2,k2,qs,rest)){ fprintf(stderr,"parse failed\n"); HALTED=4; return false; }
        long cp=-1;
        if(elide){ int cnt=0; for(size_t i=0;i<qs.size();i++) if(qs[i].n>=WLO[0] && qs[i].n<=WHI[0]){ cp=i; cnt++; }
            if(cnt!=1 || cp+1>=(long)qs.size()){ nretryE++; elide=false; continue; } }
        // write back
        static vector<Ent> el; el.clear();
        if(elide){ for(long i=hi-1;i>lo;i--){ Ent e; e.dig=true; e.w=-1; e.p=QQn(EA(i).p); mpz_swap(e.n.get_mpz_t(),EA(i).n.get_mpz_t()); el.push_back(std::move(e)); } nelide_++; }
        EN.resize(EN.size()-(wend+1));
        for(auto& e:rest) EN.push_back(e);
        for(long i=(long)qs.size()-1;i>=0;i--){
            if(elide && i==cp){ for(auto& e:el) EN.push_back(e); }
            Ent e; e.dig=true; e.w=-1; e.p=qs[i].p; e.n=qs[i].n; EN.push_back(std::move(e));
        }
        KF=k2;
        return true;
    }
    fprintf(stderr,"too many attempts\n"); HALTED=5; return false;
}
// closed-form batch on the canonical prefix. returns true if at least one call was applied
static bool batchStep(){
    static vector<Dig> xs; xs.clear(); size_t D=8; Z Ts; bool exhausted=false; size_t m=0;
    while(true){
        while(xs.size()<D){ if(m<EN.size() && EA(m).dig){ xs.push_back(Dig{EA(m).p,EA(m).n}); m++; } else { exhausted=true; break; } }
        Ts=tstar(xs,false);
        if(exhausted) break;
        Z Tf=tstar(xs,true);
        if(Tf==Ts) break;
        D*=4;
    }
    if(Ts==0) return false;
    Z e; applyCalls(Ts,xs,e);
    for(size_t i=0;i<xs.size();i++){ EA(i).p=xs[i].p; mpz_swap(EA(i).n.get_mpz_t(),xs[i].n.get_mpz_t()); }
    KF+=e; nb_++;
    return true;
}
static void saveState(const char* fn){
    string tmp=string(fn)+".tmp"; FILE* f=fopen(tmp.c_str(),"w");
    fprintf(f,"nl1 %zu %llu %llu\nk %s\n",EN.size(),nb_,nfail_,KF.get_str(16).c_str());
    for(auto& e:EN){ if(e.dig) fprintf(f,"D %d %s\n",e.p,e.n.get_str(16).c_str()); else { fputs("R ",f); for(uint8_t c:WORDS[e.w]) fputc('0'+c,f); fprintf(f," %s\n",e.n.get_str(16).c_str()); } }
    fclose(f); rename(tmp.c_str(),fn);
}
static bool loadState(const char* fn){
    ifstream in(fn); if(!in) return false; string tag; in>>tag;
    if(tag=="nl1"){ size_t n; in>>n>>nb_>>nfail_; string ks; in>>tag>>ks; KF.set_str(ks,16); EN.clear();
        for(size_t i=0;i<n;i++){ string a,b,c; in>>a>>b>>c; Ent e; if(a=="D"){ e.dig=true; e.w=-1; e.p=atoi(b.c_str()); } else { e.dig=false; e.p=-1; Wd w; for(char ch:b) w.push_back(ch-'0'); e.w=wid(w); } e.n.set_str(c,16); EN.push_back(e); }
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
    if(argc<4){ fprintf(stderr,"nl in out seconds [digestfile]\n"); return 1; }
    if(!loadState(argv[1])){ fprintf(stderr,"cannot load\n"); return 1; }
    double secs=atof(argv[3]); if(argc>4) DGF=fopen(argv[4],"w");
    if(getenv("BIGBITS")) BIGBITS=atoi(getenv("BIGBITS"));
    bool noel=getenv("NOELIDE")!=nullptr; (void)noel;
    auto t0=chrono::steady_clock::now(); unsigned long long it=0; double nextRep=0; double rep=getenv("REP")?atof(getenv("REP")):0;
    while(true){
        if((++it&0xff)==0){ double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>secs) break;
            if(rep>0 && el>nextRep){ nextRep=el+rep; size_t nd=0; for(auto&e:EN) nd+=e.dig; fprintf(stderr,"t %.0f batches %llu fails %llu digits %zu far: %s\n",el,nb_,nfail_,nd,farStr(4).c_str()); } }
        if(batchStep()) continue;
        if(!failingCall()) break;
    }
    size_t nd=0; for(auto&e:EN) nd+=e.dig;
    printf("result %d batches %llu fails %llu elided %llu retryE %llu retryW %llu fullfb %llu localit %llu entries %zu digits %zu\nfar: %s\n",HALTED,nb_,nfail_,nelide_,nretryE,nretryW,nfullfb,nlocalit,EN.size(),nd,farStr(6).c_str());
    saveState(argv[2]);
    return HALTED==1?10:(HALTED==2?11:(HALTED?12:0));
}
