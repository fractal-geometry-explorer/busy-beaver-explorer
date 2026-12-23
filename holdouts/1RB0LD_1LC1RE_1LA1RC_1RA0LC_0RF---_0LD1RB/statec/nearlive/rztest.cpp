#define SPARSE
#include "rz.h"
#include <random>
using namespace std;
static mt19937_64 rng(12345);
static mpz_class rnd(){ // structured: few terms c*2^e, sometimes /3 or /9
    mpz_class z=0; int nt=1+rng()%4;
    for(int i=0;i<nt;i++){ mpz_class c=(long)(rng()%(1ULL<<(1+rng()%60))); unsigned long e=rng()%3==0? rng()%200 : rng()%20000; mpz_class t=c<<e; int k=rng()%6; if(k==0) t/=3; if(k==1) t/=9; if(k==2) t=(t*2)/3; if(rng()%2) z+=t; else z-=t; }
    if(rng()%7==0) z=(long)(rng()%1000)-500;
    return z; }
#define CK(cond,msg) if(!(cond)){ printf("FAIL %s\n",msg); exit(1); }
int main(){
    for(int it=0;it<200000;it++){
        mpz_class a=rnd(), b=rnd(); RZ A,B; A.from_mpz(a); B.from_mpz(b); mpz_class t,u;
        (A+B).to_mpz(t); CK(t==a+b,"add"); (A-B).to_mpz(t); CK(t==a-b,"sub");
        CK((A<B)==(a<b) && (A==B)==(a==b) && (A>=B)==(a>=b),"cmp");
        long m=(long)(rng()%(1ULL<<(1+rng()%50)))-(rng()%3==0?1000:0); (A*m).to_mpz(t); CK(t==a*m,"mul");
        unsigned long q=1+rng()%(rng()%2?200:1000000000000ULL); CK(zfdiv_ui(A,q)==mpz_fdiv_ui(a.get_mpz_t(),q),"mod");
        { RZ Q; unsigned long r=zfdiv_q_ui(Q,A,q); mpz_class qq; unsigned long r2=mpz_fdiv_q_ui(qq.get_mpz_t(),a.get_mpz_t(),q); Q.to_mpz(t); CK(t==qq && r==r2,"fdiv"); }
        { (A/(long)q).to_mpz(t); CK(t==a/(long)q,"tdiv"); }
        unsigned long s=rng()%400; (A<<s).to_mpz(t); CK(t==(a<<s),"shl");
        if(a>=0){ (A>>s).to_mpz(t); CK(t==(a>>s),"shr"); CK(zbits(A)==mpz_sizeinbase(a.get_mpz_t(),2),"bits");
            ZB4 rd(A); for(int l=0;l<300;l++){ int v=rd.next(); mpz_class w=(a>>(2*l))&3; CK(v==w.get_si(),"b4"); } }
        long sv=(long)(rng()%2000)-1000; CK((A<sv)==(a<sv)&&(A==sv)==(a==sv)&&(A>sv)==(a>sv),"cmpl"); (A+sv).to_mpz(t); CK(t==a+sv,"addl");
        if(a.fits_slong_p() && abs(a)<(1L<<61)){ CK(A.get_si()==a.get_si(),"getsi"); }
        { RZ X=A; mpz_class x=a; for(int q=0;q<6;q++){ long d=(long)(rng()%2000)-1000; if(q==4) d=(long)(rng()%(1ULL<<52)); if(q==5) d=-(long)(rng()%(1ULL<<52)); if(q&1){ X+=d; x+=d; } else { X-=d; x-=d; } X.to_mpz(t); CK(t==x,"addsmall"); CK((X==RZ(0L))==(x==0),"zero"); } }
        RZ C; C.set_str(a.get_str(16),16); CK(C==A,"str"); CK(A.get_str(16)==a.get_str(16),"str2");
    }
    // random walk over a pool with a tiny threshold, so that most long numbers are in base + offset form
    for(int pass=0;pass<2;pass++){
        RZ::DENSE_T()= pass? 6 : 2; const int NP=8; RZ X[NP]; mpz_class x[NP]; mpz_class t; long based=0,steps=0;
        for(int i=0;i<NP;i++){ x[i]=rnd(); X[i].from_mpz(x[i]); }
        auto chk=[&](int i,const char* m){ X[i].to_mpz(t); if(t!=x[i]){ printf("FAIL walk %s\n",m); exit(1); } if(X[i].b) based++; steps++; };
        for(int it=0;it<400000;it++){
            int i=rng()%NP, j=rng()%NP, k=rng()%NP; int op=rng()%22;
            switch(op){
            case 0: X[k]=X[i]+X[j]; x[k]=x[i]+x[j]; chk(k,"add"); break;
            case 1: X[k]=X[i]-X[j]; x[k]=x[i]-x[j]; chk(k,"sub"); break;
            case 2: X[i]+=X[j]; x[i]+=x[j]; chk(i,"addeq"); break;
            case 3: X[i]-=X[j]; x[i]-=x[j]; chk(i,"subeq"); break;
            case 4: { long d=(long)(rng()%(1ULL<<(1+rng()%52)))-(long)(rng()%4096); X[i]+=d; x[i]+=d; chk(i,"addl"); break; }
            case 5: { long d=(long)(rng()%2000)-1000; X[k]=X[i]-d; x[k]=x[i]-d; chk(k,"subl"); break; }
            case 6: CK((X[i]<X[j])==(x[i]<x[j]) && (X[i]==X[j])==(x[i]==x[j]) && (X[i]>=X[j])==(x[i]>=x[j]) && (X[i]>X[j])==(x[i]>x[j]),"walk cmp"); break;
            case 7: { long v=(long)(rng()%2000)-1000; CK((X[i]<v)==(x[i]<v)&&(X[i]==v)==(x[i]==v)&&(X[i]>v)==(x[i]>v)&&(X[i]>=0)==(x[i]>=0),"walk cmpl"); break; }
            case 8: if(x[i]>=0){ size_t nb= sgn(x[i])? mpz_sizeinbase(x[i].get_mpz_t(),2) : 1; CK(zbits(X[i])==nb,"walk bits"); size_t B=rng()%3? nb+(rng()%5)-2 : rng()%30000; CK(zbitsgt(X[i],B)==(nb>B) || (sgn(x[i])==0),"walk bitsgt"); } break;
            case 9: { long m=(long)(rng()%600)-100; X[k]=X[i]*m; x[k]=x[i]*m; chk(k,"mul"); break; }
            case 10: { unsigned long q=1+rng()%300; unsigned long r1=zfdiv_q_ui(X[k],X[i],q); mpz_class qq; unsigned long r2=mpz_fdiv_q_ui(qq.get_mpz_t(),x[i].get_mpz_t(),q); x[k]=qq; CK(r1==r2,"walk rem"); chk(k,"fdiv"); break; }
            case 11: { unsigned long q=1+rng()%1000; CK(zfdiv_ui(X[i],q)==mpz_fdiv_ui(x[i].get_mpz_t(),q),"walk mod"); break; }
            case 12: if(x[i]>=0){ unsigned long sh=rng()%300; zshr(X[k],X[i],sh); x[k]=x[i]>>sh; chk(k,"shr"); } break;
            case 13: { unsigned long sh=rng()%300; zshl(X[k],X[i],sh); x[k]=x[i]<<sh; chk(k,"shl"); break; }
            case 14: X[k]=abs(X[i]); x[k]=abs(x[i]); chk(k,"abs"); break;
            case 15: X[k]=-X[i]; x[k]=-x[i]; chk(k,"neg"); break;
            case 16: { std::string tok=zput(X[i]); zget(X[k],tok); x[k]=x[i]; chk(k,"put"); break; }
            case 17: if(x[i]>=0){ ZB4 rd(X[i]); for(int l=0;l<200;l++){ int v=rd.next(); mpz_class w=(x[i]>>(2*l))&3; CK(v==w.get_si(),"walk b4"); } } break;
            case 18: zswap(X[i],X[j]); swap(x[i],x[j]); chk(i,"swap"); chk(j,"swap"); break;
            case 19: X[k]=X[i]; x[k]=x[i]; chk(k,"copy"); break;
            case 20: if(rng()%4==0){ x[k]=rnd(); X[k].from_mpz(x[k]); } else { mpz_class d=rnd(); RZ D; D.from_mpz(d); if(abs(d)<abs(x[i])){ X[k]=X[i]+D; x[k]=x[i]+d; chk(k,"near"); } } break;
            case 21: { uint64_t v; bool sm=X[i].small(v); CK(!sm || (abs(x[i])<(mpz_class(1)<<63) && (unsigned long)mpz_get_ui(mpz_class(abs(x[i])).get_mpz_t())==v),"walk small"); CK(X[i].isZero()==(sgn(x[i])==0),"walk zero"); break; }
            }
            // keep the pool from blowing up
            if(mpz_sizeinbase(x[k].get_mpz_t(),2)>60000){ x[k]=rnd(); X[k].from_mpz(x[k]); }
        }
        printf("walk %d: %ld checks, %ld on base+offset numbers\n",pass,steps,based);
    }
    printf("ok\n");
}
