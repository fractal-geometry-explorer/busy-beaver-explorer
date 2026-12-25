// far START N : iterate the epoch map (README, "The epoch map"; py/epoch_map.py) until N stack entries are used up.
//   g++ -O2 -o far far_map.cpp && ./far C 30000000        START = A, C or E, the state the table is started in
// The trajectory is followed twice at once.  The producer makes the first epochs one by one and writes down the new stack
// entries; the consumer is the same trajectory much later, event by event, reading those entries.  Between two events the
// state is fixed by the level j and the bottom entry, so only the size and the parity of an entry matter: sizes are kept
// as mantissa (long double) and exponent, parities exactly.  "close" is the smallest relative distance (below 10^-10) met
// in a comparison, 1 if there was none.  Counts of splits agree with the exact integers of epoch_map.py at 29,997 entries.
//   ./far C 800000000 100000000   prints "entry level parity-of-x" at every 100,000,000th entry, for py/oversized.py probe
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <vector>
typedef __int128 I; typedef long double D; typedef long long ll;
struct Q{D m; ll e; unsigned p;}; // m*2^e, p parity
static Q norm(Q a){int k; if(a.m==0) return a; a.m=frexpl(a.m,&k); a.e+=k; return a;}
static D val(const Q&a,ll e){ll d=a.e-e; if(d<-200) return 0; if(d>200) return 1e60L; return ldexpl(a.m,(int)d);}
I F[200];
struct Prod{ // trajectory with exact x,j and the first entries exact
  std::vector<I> B; size_t p=0; I x; int j; Q s; ll ep=0; ll splits=0;
  std::vector<Q> out; // new tops of this epoch, in push order
  I G(int k){return F[k]-2;}
  Q mk(I v){Q q; q.m=(D)v; q.e=0; q.p=(unsigned)(v&1); return norm(q);}
  Q lin(int a, I c){ // a*s + c
    Q q; q.p=((a&1)&s.p)^((unsigned)(c&1)); q.e=s.e; q.m=a*s.m+(s.e>300?0:ldexpl((D)c,-(int)s.e)); return norm(q);}
  void addS(const Q&t){ Q q; q.p=s.p^t.p; q.e=s.e; q.m=s.m+val(t,s.e); s=norm(q);}
  void subI(I v){ s.p^=(unsigned)(v&1); if(s.e<300) s.m-=ldexpl((D)v,-(int)s.e); s=norm(s);}
  void step(){ out.clear(); I e=B[p]; I g=G(j);
    if(x>g){Q t=lin(1,x); out.push_back(t); addS(t); x-=g+1; j++; ep++;}
    else if(x==g){Q t=lin(1,x+F[j+1]); out.push_back(t); addS(t); subI(e); x=e+x+2; p++; ep++;}
    else if(x>0){Q t=lin(3,x+g-2); out.push_back(t); addS(t); x+=G(j-1)+3; j--; ep++;}
    else if(e<g){Q t=lin(3,-2*e+g-2); out.push_back(t); addS(t); B[p]=e+1; subI(-1); x=G(j-1)+2; j--; ep++;}
    else { if(e>=2*G(j+2)||e==g||e==g+1||e==G(j+2)||e==G(j+2)-1||e==2*G(j+2)-1){printf("producer special\n");exit(0);}
      splits++; bool up=e>G(j+2); Q a=lin(1,0); Q b=up?lin(2,-g-1):lin(6,-2*e+G(j-1)-1); out.push_back(a); out.push_back(b);
      Q c; if(up){c=lin(28,-4*e-6*F[j]-1); out.push_back(c);} addS(a); addS(b); if(up) addS(c); B[p]=e+1; subI(-1);
      if(up){x=G(j-1)+4;j--;ep+=3;} else {x=1;ep+=2;} }
    if(B.size()<100) for(auto&q:out){ I v=0; if(q.e<120) { v=(I)ldexpl(q.m,(int)q.e); } B.push_back(v);} }
};
int main(int c,char**v){
  F[0]=3;F[1]=5;for(int i=2;i<180;i++)F[i]=F[i-1]+F[i-2];
  char a=v[1][0]; ll N=atoll(v[2]), every=c>3?atoll(v[3]):0, nextp=every;
  Prod P; std::vector<ll> es; if(a=='A'){es={3,6,12,28,53,309};P.x=6;P.j=0;} if(a=='C'){es={4,4,12,26,49,287};P.x=5;P.j=0;} if(a=='E'){es={4,12,26,49};P.x=5;P.j=1;}
  I S=0; for(ll e:es){P.B.push_back(e);S+=e;} P.s=P.mk(S);
  // long double has 64 bits: entries below 2^63 come out exact; larger ones need parity from Q
  // consumer
  std::vector<Q> pend; size_t pi=0; ll used=0; std::vector<char> kind; 
  for(ll e:es) {pend.push_back(P.mk(e));kind.push_back(0);}
  auto next=[&](char&k)->Q{ while(pi>=pend.size()){pend.clear();kind.clear();pi=0;ll sp=P.splits;P.step();for(auto&q:P.out)pend.push_back(q);for(size_t i=0;i<P.out.size();i++)kind.push_back(P.splits>sp&&i?(char)(i):0);} k=kind[pi]; return pend[pi++];};
  // Fibonacci as mantissa/exponent by level: keep F(lvl), F(lvl+1)
  ll lvl=P.j; Q f0=P.mk(F[lvl]), f1=P.mk(F[lvl+1]); // f0=F(lvl)
  auto up=[&](){Q t; t.p=f0.p^f1.p; t.e=f1.e; t.m=f1.m+val(f0,f1.e); f0=f1; f1=norm(t); lvl++;};
  I xi=P.x; Q x=P.mk(xi); ll splits=0,anom=0,anomEvents=0; D worst=0, worstA=0; double close=1; char k; Q e=next(k); ll carr=0;
  auto cmp=[&](const Q&u,const Q&w,D sub)->int{ // u ? w - sub
    ll E=w.e; D d=val(u,E)-(w.m-(E<200?ldexpl(sub,-(int)E):0)); D r=fabsl(d)/w.m; if(r<1e-10L&&E>70){ if(r<close)close=(double)r; } return d>1e-19L?1:d<-1e-19L?-1:0;};
  while(used<N){ if(every&&used>=nextp){printf("%lld %lld %u\n",used,lvl,x.p);nextp+=every;}
    // climb
    while(cmp(x,f0,2)>0){ Q t; t.p=x.p^f0.p^1; t.e=x.e; t.m=x.m-val(f0,x.e)+(x.e<200?ldexpl(1,-(int)x.e):0); x=norm(t); up(); }
    if(x.m<0) {printf("neg\n");return 0;}
    bool zero=val(x,0)<0.5L; if(zero&&used>70) printf("  residue 0 at entry %lld\n",used);
    if(!zero&&x.p==f0.p){ // merge at lvl
      Q t=e; t.p^=1; t.m+= t.e<200?ldexpl(1,-(int)t.e):0; x=norm(t); up(); used++; if(k)anom++; e=next(k); }
    else { if(!zero) up(); // x=0 at lvl
      Q th; th.p=0; th=f1; { th.m=f1.m+val(f0,f1.e); th=norm(th);} // F(lvl+2)
      D r=val(e,th.e)/(2*th.m); if(k){anomEvents++; if(r>worstA)worstA=r; if(r>0.3||used<3000000) printf("  big top (kind %d) at entry %lld, level %lld, x = 0: e/(2 G(j+2)) = %.6Lg\n",(int)k,used,lvl,r);} else if(r>worst)worst=r;
      int h=cmp(e,(Q){th.m,th.e+1,0},4);
      if(h>=0){printf("start %c: HALT at entry %lld (top kind %d), level %lld, e/(2G(j+2)) = %.6Lf, splits %lld, epochs log10 ~ %.1Lf, close %g\n",a,used,(int)k,lvl,r,splits,(f0.e)*0.30103L,close);return 0;}
      int g=cmp(e,f0,2); if(g>=0) splits++; else carr++;
      e.p^=1; if(e.e<200){e.m+=ldexpl(1,-(int)e.e);e=norm(e);} x=P.mk(1);
    }
  }
  printf("start %c: %lld entries used, level %lld, %lld splits, %lld big tops used, worst ordinary %.4Lf, worst big %.4Lf, producer splits %lld, carries %lld close %g\n",a,used,lvl,splits,anom,worst,worstA,P.splits,carr,close);
}
