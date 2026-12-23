// rz.h: integers stored as runs of repeated base-2^54 digits.
// The digit counts of this machine are numbers like c*4^e +- small, 2/3*4^e, ...: a few runs of 0, 2^54-1, 0xaaa..,
// 0x555.. digits. All operations cost O(number of runs) instead of O(bits). 2^54 = 1 mod 81, so exact thirds,
// ninths, ... of such numbers are again constant runs.
#pragma once
#include <vector>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <algorithm>
#include <memory>
#include <gmpxx.h>
struct RZ{
    struct Run{ uint64_t d; int64_t c; };
    // small vector of runs with room for 4 inline
    struct Mag{
        Run* p; uint32_t n=0,cap=4; Run buf[4];
        Mag():p(buf){}
        ~Mag(){ if(p!=buf) free(p); }
        Mag(const Mag& o):p(buf){ assign(o); }
        Mag(Mag&& o) noexcept :p(buf){ take(o); }
        Mag& operator=(const Mag& o){ if(this!=&o) assign(o); return *this; }
        Mag& operator=(Mag&& o) noexcept { if(this!=&o){ if(p!=buf) free(p); p=buf; cap=4; n=0; take(o); } return *this; }
        void assign(const Mag& o){ if(o.n>cap) grow(o.n); n=o.n; for(uint32_t i=0;i<n;i++) p[i]=o.p[i]; }
        void take(Mag& o){ if(o.p!=o.buf){ p=o.p; cap=o.cap; n=o.n; o.p=o.buf; o.cap=4; o.n=0; } else { n=o.n; for(uint32_t i=0;i<n;i++) buf[i]=o.buf[i]; o.n=0; } }
        void grow(uint32_t need){ uint32_t nc=cap*2; if(nc<need) nc=need; Run* q=(Run*)malloc(sizeof(Run)*nc); for(uint32_t i=0;i<n;i++) q[i]=p[i]; if(p!=buf) free(p); p=q; cap=nc; }
        inline bool empty() const { return n==0; } inline size_t size() const { return n; }
        inline Run& back(){ return p[n-1]; } inline const Run& back() const { return p[n-1]; }
        inline Run& operator[](size_t i){ return p[i]; } inline const Run& operator[](size_t i) const { return p[i]; }
        inline void push_back(const Run& x){ if(n==cap) grow(n+1); p[n++]=x; } inline void pop_back(){ n--; } inline void clear(){ n=0; }
        inline Run* begin(){ return p; } inline Run* end(){ return p+n; } inline const Run* begin() const { return p; } inline const Run* end() const { return p+n; }
        void swap(Mag& o){ Mag t(std::move(o)); o=std::move(*this); *this=std::move(t); }
    };
    typedef unsigned __int128 u128;
    static const int DB=54; static const uint64_t MSK=(1ULL<<54)-1;
    // A long irregular number (more than DENSE_T runs, positive) that takes part in additions is kept as
    // base + offset: b points to a shared constant magnitude B and (r,neg) is a signed offset with
    // bits(offset) + 64 <= bits(B).  Additions and subtractions of ordinary numbers then only touch the offset;
    // everything else works on the full value (full()).  Without b the value is (r,neg) as before.
    struct Base{ Mag m; size_t bits; bool safe; };
    static size_t& DENSE_T(){ static size_t t=768; return t; }
    Mag r; bool neg=false; std::shared_ptr<const Base> b;
    RZ(){}
    RZ(long v){ setl(v); } RZ(int v){ setl(v); } RZ(long long v){ setl((long)v); }
    RZ(unsigned long v){ setu(v); } RZ(unsigned v){ setu(v); } RZ(unsigned long long v){ setu(v); }
    void setu(uint64_t v){ b.reset(); r.clear(); neg=false; while(v){ push(r,v&MSK,1); v>>=DB; } }
    void setl(long v){ if(v<0){ setu((uint64_t)(-(v+1))+1); neg=true; } else setu((uint64_t)v); }
    static void die(const char* s){ fprintf(stderr,"rz: %s\n",s); abort(); }
    // ---- magnitudes
    static inline void push(Mag& m,uint64_t d,int64_t c){ if(c<=0) return; if(!m.empty() && m.back().d==d) m.back().c+=c; else m.push_back(Run{d,c}); }
    static inline void trim(Mag& m){ while(!m.empty() && m.back().d==0) m.pop_back(); }
    static int64_t len(const Mag& m){ int64_t L=0; for(auto& x:m) L+=x.c; return L; }
    static void addMag(const Mag& a,const Mag& b,Mag& o){
        o.clear(); size_t ia=0,ib=0; int64_t ra= a.empty()?0:a[0].c, rb= b.empty()?0:b[0].c; uint64_t carry=0;
        while(ia<a.size()||ib<b.size()){
            bool ha=ia<a.size(), hb=ib<b.size(); uint64_t da=ha?a[ia].d:0, db=hb?b[ib].d:0;
            int64_t L= ha&&hb? std::min(ra,rb) : (ha?ra:rb);
            uint64_t s=da+db+carry; push(o,s&MSK,1); uint64_t c1=s>>DB;
            if(L>1){ uint64_t s2=da+db+c1; push(o,s2&MSK,L-1); }
            carry=c1;
            if(ha){ ra-=L; if(ra==0){ ia++; if(ia<a.size()) ra=a[ia].c; } }
            if(hb){ rb-=L; if(rb==0){ ib++; if(ib<b.size()) rb=b[ib].c; } }
        }
        if(carry) push(o,carry,1);
        trim(o);
    }
    // a >= b
    static void subMag(const Mag& a,const Mag& b,Mag& o){
        o.clear(); size_t ia=0,ib=0; int64_t ra= a.empty()?0:a[0].c, rb= b.empty()?0:b[0].c; int borrow=0;
        while(ia<a.size()){
            bool hb=ib<b.size(); uint64_t da=a[ia].d, db=hb?b[ib].d:0;
            int64_t L= hb? std::min(ra,rb) : ra;
            int64_t t=(int64_t)da-(int64_t)db-borrow; int b1=0; if(t<0){ t+=(int64_t)(MSK+1); b1=1; } push(o,(uint64_t)t,1);
            if(L>1){ int64_t t2=(int64_t)da-(int64_t)db-b1; if(t2<0) t2+=(int64_t)(MSK+1); push(o,(uint64_t)t2,L-1); }
            borrow=b1;
            ra-=L; if(ra==0){ ia++; if(ia<a.size()) ra=a[ia].c; }
            if(hb){ rb-=L; if(rb==0){ ib++; if(ib<b.size()) rb=b[ib].c; } }
        }
        if(borrow || ib<b.size()) die("subMag: a<b");
        trim(o);
    }
    static int cmpMag(const Mag& a,const Mag& b){
        int64_t la=len(a), lb=len(b); if(la!=lb) return la<lb?-1:1;
        size_t ia=a.size(), ib=b.size(); if(!ia) return 0; int64_t ra=a[ia-1].c, rb=b[ib-1].c;
        while(true){
            uint64_t da=a[ia-1].d, db=b[ib-1].d; if(da!=db) return da<db?-1:1;
            int64_t L=std::min(ra,rb); ra-=L; rb-=L;
            if(ra==0){ ia--; if(ia) ra=a[ia-1].c; } if(rb==0){ ib--; if(ib) rb=b[ib-1].c; }
            if(!ia||!ib) return 0;
        }
    }
    static void mulMag(const Mag& a,uint64_t m,Mag& o){
        o.clear(); if(m==0) return; uint64_t carry=0;
        if(m<512){ for(auto& x:a){ int64_t rem=x.c;
            while(rem>0){ uint64_t p=x.d*m+carry; uint64_t dg=p&MSK; uint64_t c1=p>>DB;
                if(c1==carry){ push(o,dg,rem); rem=0; } else { push(o,dg,1); rem--; carry=c1; } } }
            if(carry) push(o,carry,1); trim(o); return; }
        for(auto& x:a){ int64_t rem=x.c;
            while(rem>0){ u128 p=(u128)x.d*m+carry; uint64_t dg=(uint64_t)p&MSK; uint64_t c1=(uint64_t)(p>>DB);
                if(c1==carry){ push(o,dg,rem); rem=0; } else { push(o,dg,1); rem--; carry=c1; } } }
        while(carry){ push(o,carry&MSK,1); carry>>=DB; }
        trim(o);
    }
    // quotient and remainder by q < 2^63
    static uint64_t divMag(const Mag& a,uint64_t q,Mag& o){
        static thread_local Mag t; t.clear(); uint64_t rr=0;
        if(q<512){ const uint64_t m=~0ULL/q;   // quotient estimate by a multiply: at most 2 too small
            for(size_t i=a.size();i-->0;){ int64_t rem=a[i].c; uint64_t d=a[i].d;
            while(rem>0){ uint64_t cur=(rr<<DB)|d; uint64_t qd=(uint64_t)(((u128)cur*m)>>64); uint64_t r1=cur-qd*q;
                while(r1>=q){ r1-=q; qd++; }
                if(r1==rr){ push(t,qd,rem); rem=0; } else { push(t,qd,1); rem--; rr=r1; } } } }
        else for(size_t i=a.size();i-->0;){ int64_t rem=a[i].c; uint64_t d=a[i].d;
            while(rem>0){ u128 cur=((u128)rr<<DB)|d; uint64_t qd=(uint64_t)(cur/q); uint64_t r1=(uint64_t)(cur%q);
                if(r1==rr){ push(t,qd,rem); rem=0; } else { push(t,qd,1); rem--; rr=r1; } } }
        o.clear(); for(size_t i=t.size();i-->0;) push(o,t[i].d,t[i].c);
        trim(o); return rr;
    }
    static uint64_t modMag(const Mag& a,uint64_t q){
        if(q==1) return 0; uint64_t beta=(uint64_t)(((u128)1<<DB)%q); uint64_t rr=0;
        for(size_t i=a.size();i-->0;){ // x -> x*beta + d, c times
            uint64_t A=beta, Bc=a[i].d%q; uint64_t RA=1, RB=0; int64_t e=a[i].c;
            while(e){ if(e&1){ RB=(uint64_t)(((u128)RB*A+Bc)%q); RA=(uint64_t)((u128)RA*A%q); }
                Bc=(uint64_t)(((u128)Bc*A+Bc)%q); A=(uint64_t)((u128)A*A%q); e>>=1; }
            rr=(uint64_t)(((u128)RA*rr+RB)%q); }
        return rr;
    }
    static void shlMag(const Mag& a,uint64_t s,Mag& o){
        if(a.empty()){ o.clear(); return; }
        uint64_t k=s/DB; int b=s%DB; static thread_local Mag t; if(b) mulMag(a,1ULL<<b,t); else t=a;
        o.clear(); if(k) o.push_back(Run{0,(int64_t)k}); for(auto& x:t){ if(!o.empty()&&o.back().d==x.d) o.back().c+=x.c; else o.push_back(x); }
    }
    static void shrMag(const Mag& a,uint64_t s,Mag& o){
        int64_t k=s/DB; int b=s%DB; static thread_local Mag t; t.clear();
        for(auto& x:a){ if(k>=x.c){ k-=x.c; continue; } t.push_back(Run{x.d,x.c-k}); k=0; }
        if(b){ divMag(t,1ULL<<b,o); } else { o=t; trim(o); }
    }
    // ---- signed
    bool isZero() const { return !b && r.empty(); }
    void fix(){ if(r.empty()) neg=false; }
    static size_t bitsMag(const Mag& m){ if(m.empty()) return 0; int64_t L=len(m); uint64_t t=m.back().d; return (size_t)(DB*(L-1)) + (64-__builtin_clzll(t)); }
    static bool smallMag(const Mag& r,uint64_t& v){ if(r.empty()){ v=0; return true; } if(r.size()>2) return false; int64_t L=len(r); if(L>2) return false; uint64_t lo=r[0].d, hi= L==2? (r.size()==2? r[1].d : r[0].d) : 0; if(hi>>9) return false; v=lo|(hi<<DB); return true; }
    // the value as an ordinary number
    RZ full() const { RZ o; if(!b){ o.r=r; o.neg=neg; return o; }
        if(r.empty()) o.r=b->m; else addCore(b->m,false,r,neg,o);   // the offset may be out of range inside norm()
        return o; }
    // (ar,aneg) + (br,bneg) on ordinary numbers; o gets an ordinary number (o.b is not touched)
    static void addCore(const Mag& ar,bool aneg,const Mag& br,bool bneg,RZ& o){
        if(br.empty()){ if(&o.r!=&ar){ o.r=ar; } o.neg=aneg; o.fix(); return; }
        if(ar.empty()){ if(&o.r!=&br){ o.r=br; } o.neg=bneg; o.fix(); return; }
        // long number plus a small one: copy, then change the lowest digit in place
        if(ar.size()>8 && &o.r!=&ar && &o.r!=&br){ uint64_t v; if(smallMag(br,v) && !(v>>52)){ o.r=ar; o.neg=aneg; if(o.addSmallRaw(bneg? -(long)v : (long)v)) return; } }
        static thread_local Mag t;
        if(aneg==bneg){ addMag(ar,br,t); o.r.swap(t); o.neg=aneg; }
        else { int c=cmpMag(ar,br); if(c==0){ o.r.clear(); o.neg=false; } else if(c>0){ bool s=aneg; subMag(ar,br,t); o.r.swap(t); o.neg=s; } else { subMag(br,ar,t); o.r.swap(t); o.neg=bneg; } }
        o.fix();
    }
    // an ordinary long irregular positive number becomes base + 0
    void rebase(){ if(b || neg || r.size()<=DENSE_T()) return; size_t nb=bitsMag(r); if(nb<400) return;
        auto B=std::make_shared<Base>(); B->m.swap(r); r.clear(); B->bits=nb;
        // safe: the 8 bits below the leading 1 are not all equal, so an offset cannot change the bit length
        { const Mag& m=B->m; uint64_t top=m.back().d; uint64_t nxt= m.back().c>1? top : (m.size()>1? m[m.size()-2].d : 0);
          u128 t2=((u128)top<<DB)|nxt; int bl=DB+(64-__builtin_clzll(top)); unsigned x=(unsigned)((t2>>(bl-9))&255); B->safe= x!=0 && x!=255; }
        b=B; neg=false; }
    // keep the invariant of a based number, or make it ordinary again
    void norm(){ if(!b){ fix(); return; } if(r.empty()){ neg=false; return; }
        if(r.size()>DENSE_T() || bitsMag(r)+64>b->bits){ RZ f=full(); r.swap(f.r); neg=f.neg; b.reset(); fix(); rebase(); } }
    static void addsub(const RZ& a,const RZ& c,bool sub,RZ& o){
        bool cneg= sub? !c.neg : c.neg;
        if(!a.b && !c.b){ addCore(a.r,a.neg,c.r,cneg,o); o.b.reset(); o.rebase(); return; }
        if(a.b && !c.b){ RZ t; addCore(a.r,a.neg,c.r,cneg,t); auto B=a.b; o.r.swap(t.r); o.neg=t.neg; o.b=B; o.norm(); return; }
        if(!a.b && c.b && !sub){ RZ t; addCore(c.r,c.neg,a.r,a.neg,t); auto B=c.b; o.r.swap(t.r); o.neg=t.neg; o.b=B; o.norm(); return; }
        if(a.b && c.b && sub && a.b==c.b){ RZ t; addCore(a.r,a.neg,c.r,!c.neg,t); o.r.swap(t.r); o.neg=t.neg; o.b.reset(); o.fix(); return; }
        RZ x=a.full(), y=c.full(); addCore(x.r,x.neg,y.r, sub? !y.neg : y.neg, o); o.b.reset(); o.rebase();
    }
    RZ operator+(const RZ& c) const { RZ o; addsub(*this,c,false,o); return o; }
    RZ operator-(const RZ& c) const { RZ o; addsub(*this,c,true,o); return o; }
    RZ& operator+=(const RZ& c){ if(r.size()>8 && !c.b){ uint64_t v; if(smallMag(c.r,v) && !(v>>52) && addSmall(c.neg? -(long)v : (long)v)) return *this; } RZ o; addsub(*this,c,false,o); swapAll(o); return *this; }
    RZ& operator-=(const RZ& c){ RZ o; addsub(*this,c,true,o); swapAll(o); return *this; }
    void swapAll(RZ& o){ r.swap(o.r); std::swap(neg,o.neg); b.swap(o.b); }
    // add a small signed number in place when only the lowest digit changes
    inline bool addSmall(long v){ return addSmallRaw(v); }   // on a based number this changes the offset, which is the same thing
    inline bool addSmallRaw(long v){
        if(r.empty() || r[0].c!=1 || v>=(1L<<53) || v<=-(1L<<53)) return false;
        long d=(long)r[0].d + (neg? -v : v);
        if(d<0 || d>(long)MSK) return false;
        if(d==0 && r.size()==1){ if(b) return false; r.clear(); neg=false; return true; }
        if(r.size()>1 && r[1].d==(uint64_t)d) return false;      // keep runs merged
        r[0].d=(uint64_t)d; return true;
    }
    RZ operator-() const { RZ o= b? full() : *this; if(!o.r.empty()) o.neg=!o.neg; return o; }
    bool small(uint64_t& v) const { if(b) return false; return smallMag(r,v); }
    RZ operator*(const RZ& c) const { if(b) return full()*c; if(c.b) return *this*c.full(); uint64_t v; RZ o;
        if(c.small(v)){ if(v==1) o.r=r; else mulMag(r,v,o.r); } else if(small(v)){ if(v==1) o.r=c.r; else mulMag(c.r,v,o.r); } else die("big*big");
        o.neg= neg!=c.neg; o.fix(); return o; }
    RZ& operator*=(const RZ& c){ *this=*this*c; return *this; }
    // truncating division by a small positive number (as mpz_class operator/)
    RZ operator/(long q) const { if(b) return full()/q; if(q<=0) die("div"); RZ o; divMag(r,(uint64_t)q,o.r); o.neg=neg; o.fix(); return o; }
    RZ operator<<(unsigned long s) const { if(b) return full()<<s; RZ o; shlMag(r,s,o.r); o.neg=neg; o.fix(); return o; }
    RZ operator>>(unsigned long s) const { if(b) return full()>>s; if(neg) die("shr of a negative number"); RZ o; shrMag(r,s,o.r); return o; }
    static int cmpPlain(const Mag& ar,bool aneg,const Mag& br,bool bneg){ if(aneg!=bneg) return aneg?-1:1; int c=cmpMag(ar,br); return aneg?-c:c; }
    int cmp(const RZ& c) const {
        if(!b && !c.b) return cmpPlain(r,neg,c.r,c.neg);
        if(b && c.b && b==c.b) return cmpPlain(r,neg,c.r,c.neg);
        if(b && !c.b){ if(c.neg || bitsMag(c.r)+2<=b->bits) return 1; RZ x=full(); return cmpPlain(x.r,x.neg,c.r,c.neg); }   // value > 2^(bits(B)-2)
        if(!b && c.b) return -c.cmp(*this);
        RZ x=full(), y=c.full(); return cmpPlain(x.r,x.neg,y.r,y.neg); }
    int cmpl(long v) const { if(b) return 1; uint64_t m; if(!small(m)) return neg?-1:1; if(m>>62){ RZ t(v); return cmp(t); } long x= neg? -(long)m : (long)m; return x<v?-1:(x>v?1:0); }
    long get_si() const { uint64_t v; if(!small(v)) die("get_si: too big"); return neg? -(long)v : (long)v; }
    bool fits_slong_p() const { uint64_t v; return small(v) && v<(1ULL<<62); }
    bool bitsgt(size_t B) const { if(b){ if(b->bits>B+1) return true; return bits()>B; } if(r.size()>B/DB+2) return true; return bits()>B; }
    size_t bits() const { if(b){ if(b->safe || r.empty()) return b->bits; return full().bits(); } if(r.empty()) return 0; int64_t L=len(r); uint64_t t=r.back().d; return (size_t)(DB*(L-1)) + (64-__builtin_clzll(t)); }
    void to_mpz(mpz_class& z) const {
        if(b){ full().to_mpz(z); return; }
        int64_t L=len(r); z=0; if(!L) return; size_t nl=(size_t)((L*DB+63)/64)+1; std::vector<mp_limb_t> lb(nl,0); int64_t pos=0;
        for(auto& x:r) for(int64_t i=0;i<x.c;i++){ uint64_t bit=(uint64_t)pos*DB; size_t li=bit/64; int sh=bit%64; lb[li]|=x.d<<sh; if(sh>10) lb[li+1]|=x.d>>(64-sh); pos++; }
        mpz_import(z.get_mpz_t(),nl,-1,sizeof(mp_limb_t),0,0,lb.data()); if(neg) z=-z;
    }
    void from_mpz(const mpz_class& zz){
        b.reset(); r.clear(); neg= sgn(zz)<0; mpz_class z=abs(zz); size_t nb=mpz_sizeinbase(z.get_mpz_t(),2); if(sgn(z)==0){ neg=false; return; }
        size_t nd=(nb+DB-1)/DB; size_t nl=mpz_size(z.get_mpz_t());
        for(size_t i=0;i<nd;i++){ uint64_t bit=(uint64_t)i*DB; size_t li=bit/64; int sh=bit%64; uint64_t lo= li<nl? mpz_getlimbn(z.get_mpz_t(),li):0; uint64_t hi= li+1<nl? mpz_getlimbn(z.get_mpz_t(),li+1):0;
            uint64_t d= sh? ((lo>>sh)|(hi<<(64-sh))) : lo; push(r,d&MSK,1); }
        trim(r); fix();
    }
    std::string get_str(int base=10) const { mpz_class z; to_mpz(z); return z.get_str(base); }
    void set_str(const std::string& s,int base){ mpz_class z; z.set_str(s,base); from_mpz(z); }
    // sequential base-4 digits from the low end
    struct B4{ Mag own; const Mag* m; size_t ri=0; int64_t left=0; uint64_t cur=0; int pos=27;
        B4(const RZ& z){ if(z.b){ RZ f=z.full(); own.swap(f.r); m=&own; } else m=&z.r; if(!m->empty()) left=(*m)[0].c; }
        B4(const B4&)=delete;
        inline int next(){ if(pos==27){ if(ri>=m->size()){ return 0; } cur=(*m)[ri].d; pos=0; if(--left==0){ ri++; if(ri<m->size()) left=(*m)[ri].c; else left=0; } }
            int v=(cur>>(2*pos))&3; pos++; return v; } };
};
inline bool operator<(const RZ& a,const RZ& b){ return a.cmp(b)<0; } inline bool operator>(const RZ& a,const RZ& b){ return a.cmp(b)>0; }
inline bool operator<=(const RZ& a,const RZ& b){ return a.cmp(b)<=0; } inline bool operator>=(const RZ& a,const RZ& b){ return a.cmp(b)>=0; }
inline bool operator==(const RZ& a,const RZ& b){ return a.cmp(b)==0; } inline bool operator!=(const RZ& a,const RZ& b){ return a.cmp(b)!=0; }
#define RZ_SC(T) \
inline bool operator<(const RZ& a,T b){ return a.cmpl((long)b)<0; } inline bool operator>(const RZ& a,T b){ return a.cmpl((long)b)>0; } \
inline bool operator<=(const RZ& a,T b){ return a.cmpl((long)b)<=0; } inline bool operator>=(const RZ& a,T b){ return a.cmpl((long)b)>=0; } \
inline bool operator==(const RZ& a,T b){ return a.cmpl((long)b)==0; } inline bool operator!=(const RZ& a,T b){ return a.cmpl((long)b)!=0; } \
inline RZ operator+(const RZ& a,T b){ return a+RZ((long)b); } inline RZ operator-(const RZ& a,T b){ return a-RZ((long)b); } inline RZ operator*(const RZ& a,T b){ return a*RZ((long)b); } \
inline RZ operator+(T a,const RZ& b){ return RZ((long)a)+b; } inline RZ operator-(T a,const RZ& b){ return RZ((long)a)-b; } inline RZ operator*(T a,const RZ& b){ return RZ((long)a)*b; } \
inline RZ& operator+=(RZ& a,T b){ if(!a.addSmall((long)b)) a+=RZ((long)b); return a; } inline RZ& operator-=(RZ& a,T b){ if(!a.addSmall(-(long)b)) a-=RZ((long)b); return a; } inline RZ& operator*=(RZ& a,T b){ a*=RZ((long)b); return a; }
RZ_SC(int) RZ_SC(long) RZ_SC(unsigned long) RZ_SC(unsigned) RZ_SC(long long)
inline RZ abs(const RZ& a){ RZ o=a; if(!o.b) o.neg=false; return o; }
// ---- the small API used by the engine, for both number types
#ifdef SPARSE
typedef RZ Z;
inline void zswap(Z& a,Z& b){ a.swapAll(b); }
inline size_t zbits(const Z& a){ size_t b=a.bits(); return b?b:1; }
inline size_t zruns(const Z& a){ return a.r.size()+(a.b? a.b->m.size() : 0); }
inline bool zbitsgt(const Z& a,size_t B){ return a.bitsgt(B); }
inline unsigned long zfdiv_ui(const Z& a0,unsigned long q){ RZ af; if(a0.b) af=a0.full(); const RZ& a= a0.b? af : a0; uint64_t m=RZ::modMag(a.r,q); if(a.neg && m) m=q-m; return m; }
// floor division
inline unsigned long zfdiv_q_ui(Z& q,const Z& a0,unsigned long d){ RZ af; if(a0.b) af=a0.full(); const RZ& a= a0.b? af : a0; RZ o; uint64_t rem=RZ::divMag(a.r,d,o.r); o.neg=a.neg; if(a.neg && rem){ o.fix(); o-=RZ(1L); rem=d-rem; } o.fix(); zswap(q,o); return rem; }
inline void zfdiv_qr_ui(Z& q,Z& r,const Z& a,unsigned long d){ unsigned long rem=zfdiv_q_ui(q,a,d); r=Z(rem); }
inline void zshr(Z& o,const Z& a,unsigned long s){ RZ t=a>>s; zswap(o,t); }
inline void zshl(Z& o,const Z& a,unsigned long s){ RZ t=a<<s; zswap(o,t); }
inline void ztompz(const Z& a,mpz_class& z){ a.to_mpz(z); }
// one token: r<sign>,<digit hex>x<count hex>,... (digits from the low end); plain hex is read too
inline std::string zput(const Z& a0){ RZ af; if(a0.b) af=a0.full(); const RZ& a= a0.b? af : a0; std::string s="r"; s+= a.neg?'-':'+'; char buf[64]; for(auto& x:a.r){ snprintf(buf,sizeof buf,",%llx*%llx",(unsigned long long)x.d,(unsigned long long)x.c); s+=buf; } return s; }
inline void zget(Z& a,const std::string& s){ if(s.empty()||s[0]!='r'){ a.set_str(s,16); return; }
    a.b.reset(); a.r.clear(); a.neg= s.size()>1 && s[1]=='-'; const char* p=s.c_str()+2;
    while(*p==','){ p++; char* e; unsigned long long d=strtoull(p,&e,16); if(*e!='*') RZ::die("bad number token"); p=e+1; unsigned long long c=strtoull(p,&e,16); p=e; RZ::push(a.r,d,(int64_t)c); }
    RZ::trim(a.r); a.fix(); }
struct ZB4{ RZ::B4 b; ZB4(const Z& z):b(z){} inline int next(){ return b.next(); } };
#else
typedef mpz_class Z;
inline void zswap(Z& a,Z& b){ mpz_swap(a.get_mpz_t(),b.get_mpz_t()); }
inline size_t zbits(const Z& a){ return mpz_sizeinbase(a.get_mpz_t(),2); }
inline size_t zruns(const Z& a){ return mpz_size(a.get_mpz_t()); }
inline bool zbitsgt(const Z& a,size_t B){ return mpz_sizeinbase(a.get_mpz_t(),2)>B; }
inline unsigned long zfdiv_ui(const Z& a,unsigned long q){ return mpz_fdiv_ui(a.get_mpz_t(),q); }
inline unsigned long zfdiv_q_ui(Z& q,const Z& a,unsigned long d){ return mpz_fdiv_q_ui(q.get_mpz_t(),a.get_mpz_t(),d); }
inline void zfdiv_qr_ui(Z& q,Z& r,const Z& a,unsigned long d){ mpz_fdiv_qr_ui(q.get_mpz_t(),r.get_mpz_t(),a.get_mpz_t(),d); }
inline void zshr(Z& o,const Z& a,unsigned long s){ mpz_tdiv_q_2exp(o.get_mpz_t(),a.get_mpz_t(),s); }
inline void zshl(Z& o,const Z& a,unsigned long s){ mpz_mul_2exp(o.get_mpz_t(),a.get_mpz_t(),s); }
inline void ztompz(const Z& a,mpz_class& z){ z=a; }
inline std::string zput(const Z& a){ return a.get_str(16); }
inline void zget(Z& a,const std::string& s){ if(!s.empty() && s[0]=='r'){ a=0; bool neg= s.size()>1 && s[1]=='-'; const char* p=s.c_str()+2; unsigned long pos=0;
        while(*p==','){ p++; char* e; unsigned long long d=strtoull(p,&e,16); p=e+1; unsigned long long c=strtoull(p,&e,16); p=e;
            if(d){ mpz_class rep=((mpz_class(1)<<(54*c))-1)/((mpz_class(1)<<54)-1); rep*=mpz_class((unsigned long)d); rep<<=54*pos; a+=rep; } pos+=c; }
        if(neg) a=-a; return; }
    a.set_str(s,16); }
struct ZB4{ const mpz_class* z; size_t l=0,nl; ZB4(const Z& a):z(&a){ nl=mpz_size(a.get_mpz_t()); } inline int next(){ size_t li=l/32; int v= li<nl? (mpz_getlimbn(z->get_mpz_t(),li)>>(2*(l%32)))&3 : 0; l++; return v; } };
#endif
