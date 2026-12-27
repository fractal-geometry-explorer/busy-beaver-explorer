#include "fe2.cpp"
// plain simulator for validation (no batches): dense tape
struct Plain{ vector<uint8_t> tp; long h; int q; Z steps; };
// compare engine tape with plain tape: flatten engine (head reads R top if dR else L top)
bool flatEq(Tape& t, Plain& p, long& diffpos){
    // engine: cells left of the head position. define head cell = the cell the head will read.
    // build flat arrays
    Wd l,r; long nl=0,nr=0;
    for(auto&it:t.L){ if(it.n>10000000) return false; nl+=WORDS[it.w].size()*it.n.get_si(); }
    for(auto&it:t.R){ if(it.n>10000000) return false; nr+=WORDS[it.w].size()*it.n.get_si(); }
    peekCells(t.L,0,nl,l); peekCells(t.R,1,nr,r);
    // plain: head at p.h reading tp[h]. If engine dR: head cell = r[0], left cells l[0]=h-1...
    long base = t.dR? p.h : p.h+1; // position of r[0]
    if(t.q!=p.q){ diffpos=-999; return false; }
    for(long k=0;k<(long)r.size();k++){ long pos=base+k; uint8_t pc= (pos>=0&&pos<(long)p.tp.size())? p.tp[pos]:0; if(pc!=r[k]){diffpos=pos;return false;} }
    for(long k=0;k<(long)l.size();k++){ long pos=base-1-k; uint8_t pc= (pos>=0&&pos<(long)p.tp.size())? p.tp[pos]:0; if(pc!=l[k]){diffpos=pos;return false;} }
    // rest of plain tape must be zero
    for(long pos=0;pos<(long)p.tp.size();pos++){ if(pos>=base-(long)l.size() && pos<base+(long)r.size()) continue; if(p.tp[pos]){diffpos=pos;return false;} }
    return true;
}
int main1(int argc,char**argv);
int main2(int argc,char**argv);
int main3(int argc,char**argv);
int main(int argc,char**argv){ if(string(argv[1])=="trace") return main2(argc,argv); if(string(argv[1])=="iter") return main3(argc,argv); return main1(argc,argv);}
int main1(int argc,char**argv){
    init();
    string mode=argv[1];
    if(mode=="rawcheck"){ // engine without batches vs plain sim from blank, state C (2)
        long maxs=atol(argv[2]); DOBATCH=false;
        Tape t; t.q=2; t.dR=true;
        Plain p; p.tp.assign(2*maxs/50+4000000,0); p.h=p.tp.size()/2; p.q=2; p.steps=0;
        if(argc>3){ string ex; load(t,argv[3],ex); nraw=nshift=nbatch=nterms=0; steps=0; steps_known=true; p.q=t.q;
            Wd l,r; long nl=0,nr=0; for(auto&it:t.L) nl+=WORDS[it.w].size()*it.n.get_si(); for(auto&it:t.R) nr+=WORDS[it.w].size()*it.n.get_si();
            peekCells(t.L,0,nl,l); peekCells(t.R,1,nr,r); long base=t.dR? p.h: p.h+1;
            for(long k=0;k<nr;k++) p.tp[base+k]=r[k]; for(long k=0;k<nl;k++) p.tp[base-1-k]=l[k]; }
        long checks=0;
        while(true){
            unsigned long long before=nshift;
            int r=run(t,1e9,1);
            if(r==1){ printf("engine halt\n"); return 0;}
            // advance plain to engine steps
            while(p.steps<steps){ uint8_t b=p.tp[p.h]; Tr tr=QI[p.q][b]; if(tr.q2<0){printf("plain halt\n");return 1;} p.tp[p.h]=tr.w; p.h+= tr.mr?1:-1; p.q=tr.q2; p.steps+=1; if(p.h<0||p.h>=(long)p.tp.size()){printf("plain out of range\n");return 1;} }
            if(nshift!=before || (nraw%100000==0)){ long dp; if(!flatEq(t,p,dp)){ printf("MISMATCH at steps %s diffpos %ld (q %d/%d)\n",steps.get_str().c_str(),dp,t.q,p.q); return 2;} checks++; }
            if(steps>maxs) break;
        }
        printf("ok: steps %s raw %llu shift %llu checks %ld items L %zu R %zu folds %llu\n",steps.get_str().c_str(),nraw,nshift,checks,t.L.size(),t.R.size(),nfold);
        return 0;
    }
    if(mode=="run"){ // fe run ckpt seconds
        Tape t; string extra; if(!load(t,argv[2],extra)){ fprintf(stderr,"no ckpt\n"); return 1; }
        double secs=atof(argv[3]);
        steps_known=false;
        unsigned long long b0=nbatch;
        auto t0=chrono::steady_clock::now();
        int r=run(t,secs,~0ULL);
        double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
        printf("result %d  %.1fs raw %llu shift %llu batch %llu terms %llu  L %zu R %zu words %zu\n",r,el,nraw,nshift,nbatch,nterms,t.L.size(),t.R.size(),WORDS.size());
        printf("imac %llu miss %llu fail %llu\n",nimac,imiss,ifail); printf("regions %llu fails nobig %llu big %llu sim %llu shiftfail %llu cache hit %llu miss %llu\n",nregion,rf_nobig,rf_big,rf_sim,rf_shiftfail,chit,cmiss);
        printf("near R: %s\nfar R: %s\n",brief(t.R,1,8).c_str(),far(t.R,8).c_str());
        if(getenv("DUMPIC")) dumpICache();
        save(t,argv[2],extra);
        return r==1? 10 : (r==2? 11: 0);
    }
    return 0;
}
int main2(int argc,char**argv){
    init(); Tape t; string extra; load(t,argv[2],extra); long N=atol(argv[3]); steps_known=false;
    for(long i=0;i<N;i++){
        unsigned long long r0=nraw,s0=nshift,b0=nbatch;
        int r=run(t,1e9,1);
        if(getenv("DBG") && t.q==3){ long nl=0; bool big=false; for(auto&it:t.L){ if(it.n>1000) big=true; else nl+=WORDS[it.w].size()*it.n.get_si(); }
            if(!big){ Wd l; peekCells(t.L,0,nl,l); string ls; for(auto c:l) ls+=char('0'+c); printf("   q3 %s L(near-first)=%s R=%s\n",t.dR?"R":"L",ls.c_str(),brief(t.R,1,3).c_str()); } }
        const char* kind= nbatch>b0? "B": (nshift>s0? "S": "r");
        if(*kind!='r' || i<0) printf("%ld %s q%d %s | L: %s | R: %s\n",i,kind,t.q,t.dR?"R":"L",brief(t.L,0,6).c_str(),brief(t.R,1,6).c_str());
        if(r) { printf("stop %d\n",r); break; }
    }
    return 0;
}
int main3(int argc,char**argv){ init(); Tape t; string ex; load(t,argv[2],ex); steps_known=false; long N=atol(argv[3]); for(long i=0;i<N;i++) run(t,1e9,1); save(t,argv[4],ex); return 0; }
