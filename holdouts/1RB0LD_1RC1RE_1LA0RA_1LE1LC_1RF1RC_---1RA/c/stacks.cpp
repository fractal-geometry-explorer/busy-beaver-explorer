// stacks.cpp: 1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA on its two lists of block lengths (lean/StackMap.lean), run-length coded
// with exact integers.  Runs of equal numbers are crossed at once; when the same list shape comes back twice with the same
// changes of the counts, all further rounds of that loop are done at once.  See ../README.md, "Deep carries".
//   g++ -O2 -std=c++17 -o stacks stacks.cpp -lgmpxx -lgmp
// ./stacks run SECONDS                          from blank tape; counts the deep carries
// ./stacks check SECONDS                        the run with jumps against the run without
// ./stacks random ITEMS BITS SECONDS SEED OPS   random lists: how many halt within OPS operations
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <map>
#include <random>
#include <chrono>
#include <iostream>
#include <gmpxx.h>
using namespace std;
typedef mpz_class Z;
struct Run{long d;Z c;};
typedef vector<Run> St;
static void push(St&S,long d,const Z&c){if(c<=0)return;if(!S.empty()&&S.back().d==d)S.back().c+=c;else S.push_back({d,c});}
static void push1(St&S,long d){if(!S.empty()&&S.back().d==d)S.back().c+=1;else S.push_back({d,1});}
static const int K=12,NA=64;
struct Anchor{long n;size_t len;uint64_t h;long per;vector<long> d;vector<Z> c;size_t nl;vector<Z> D;size_t low,rlen,lowr;};
struct M{
  char q='B';St L,R;long n=0,jumps=0;vector<Anchor> a;int at=0;size_t low=0,lowr=0;bool jumping=true;
  M():a(NA){for(auto&x:a){x.n=-1;}}
  long pop(St&S){long d=S.back().d;if(S.back().c==1)S.pop_back();else S.back().c-=1;if(&S==&L){if(L.size()<low)low=L.size();}else if(R.size()<lowr)lowr=R.size();return d;}
  Run popall(St&S){Run r=std::move(S.back());S.pop_back();if(&S==&L){if(L.size()<low)low=L.size();}else if(R.size()<lowr)lowr=R.size();return r;}
  void bump(St&S,long k){if(S.empty()){push1(S,k-1);return;}long d=pop(S);push1(S,d+k);}
  bool step(){                                                       // false: halt
    n++;
    switch(q){
    case 'A':bump(L,1);q=R.empty()?'B':'R';break;
    case 'B':{if(R.empty()){bump(L,1);q='C';break;}
      if(R.back().d==1){Run r=popall(R);bump(L,1);push(L,1,r.c-1);push1(L,0);break;}
      long d=pop(R);bump(L,1);push1(L,0);if(d>=2)push1(R,d-2);q='R';break;}
    case 'R':{if(R.empty()){bump(L,1);q='C';break;}
      long d=R.back().d;
      if(d==2){Run r=popall(R);bump(L,2);push(L,2,r.c-1);push1(L,0);break;}
      pop(R);
      if(d==0){bump(L,1);q='E';}
      else if(d==1){bump(L,2);q='C';}
      else if(d==3){bump(L,2);push1(L,0);q='B';}
      else{long j=d/4;bump(L,2);if(j>1)push(L,2,j-1);push1(L,0);push1(R,d%4);}
      break;}
    case 'C':{if(L.empty()){bump(R,1);q='A';break;}
      long d=L.back().d;
      if(d==1){Run r=popall(L);bump(R,1);push(R,1,r.c-1);push1(R,0);break;}
      if(d==0){bump(R,1);q='R';if(L.size()==1&&L[0].c==1){L[0].d=2;low=0;}break;}
      pop(L);bump(R,1);if(d==2)bump(L,3);else{push1(L,d-3);push1(L,0);}q='B';break;}
    case 'E':{if(R.empty())return false;long d=pop(R);
      if(d==0){bump(L,2);q='A';}
      else if(d==1){push1(L,L.empty()?3:1);q='C';}
      else{push1(R,d-2);push1(L,L.empty()?2:0);q='B';}}
    }
    return true;}
  bool run1(){
    if(!step())return false;
    if(q=='C'&&jumping)anchor();
    return true;}
  void clear(){for(auto&x:a)x.n=-1;}
  void anchor(){
    uint64_t h=L.size()*1000003+R.size();size_t nl=min<size_t>(K,L.size()),nr=min<size_t>(K,R.size());
    for(size_t i=L.size()-nl;i<L.size();i++)h=h*6364136223846793005ull+L[i].d+7;
    for(size_t i=R.size()-nr;i<R.size();i++)h=h*6364136223846793005ull+R[i].d+11;
    Anchor&w=a[at];a[(at+NA-1)%NA].low=low;a[(at+NA-1)%NA].lowr=lowr;             // lowest L size between the previous anchor and this one
    size_t lw=low,lr=lowr;int hit=-1;
    for(int i=1;i<NA;i++){int j=(at+NA-i)%NA;if(a[j].n<0)break;if(a[j].low<lw)lw=a[j].low;if(a[j].lowr<lr)lr=a[j].lowr;if(a[j].h==h&&a[j].len==L.size()&&a[j].rlen==R.size()){hit=j;break;}}
    vector<long> d;vector<Z> c;for(size_t i=L.size()-nl;i<L.size();i++){d.push_back(L[i].d);c.push_back(L[i].c);}for(size_t i=R.size()-nr;i<R.size();i++){d.push_back(R[i].d);c.push_back(R[i].c);}
    long per=0;vector<Z> D;
    if(hit>=0&&a[hit].d==d&&lw+nl>=L.size()+(L.size()>nl?1:0)&&lr+nr>=R.size()+(R.size()>nr?1:0)){
      per=n-a[hit].n;for(size_t i=0;i<c.size();i++)D.push_back(c[i]-a[hit].c[i]);
      if(a[hit].per==per&&a[hit].D==D){
        long g=per+4;Z m=-1;for(size_t i=0;i<c.size();i++)if(D[i]<0){Z t;Z x=c[i]-g,y=-D[i];mpz_fdiv_q(t.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());if(m<0||t<m){m=t;if(m<0)m=0;}}
        if(m>0){for(size_t i=0;i<nl;i++)L[L.size()-nl+i].c+=m*D[i];for(size_t i=0;i<nr;i++)R[R.size()-nr+i].c+=m*D[nl+i];jumps++;clear();at=0;low=L.size();lowr=R.size();return;}}}
    w.n=n;w.len=L.size();w.h=h;w.per=per;w.d.swap(d);w.c.swap(c);w.nl=nl;w.D.swap(D);w.low=L.size();low=L.size();w.rlen=R.size();w.lowr=R.size();lowr=R.size();at=(at+1)%NA;a[at].n=-1;
  }
  size_t bits()const{Z s=0;for(auto&r:L)s+=r.c;return mpz_sizeinbase(s.get_mpz_t(),2);}
};
static string show(const St&L,size_t k){string s;for(size_t i=0;i<L.size()&&i<k;i++){string c=L[i].c.get_str();if(c.size()>13)c="~1e"+to_string(c.size()-1);if(L[i].d==1)s+="1^"+c+" ";else s+="*"+to_string(L[i].d)+(L[i].c==1?"":"^"+c)+" ";}return s;}
static double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int main(int c,char**v){
  string cmd=v[1];
  if(cmd=="run"){long carr=0,deep=0;map<long,double> hz;map<long,long> nd,mks;M m;m.L.push_back({0,1});double T=atof(v[2]),t=now();size_t nx=16;size_t mn=99;
    while(1){if(!m.run1()){printf("HALT after %ld operations, %ld jumps, 2^%zu cells, L: %s\n",m.n,m.jumps,m.bits(),show(m.L,40).c_str());return 0;}
      if((m.n&1023)==0||0){if(now()-t>T)break;}
      if(m.q=='C'&&m.R.empty()){
   size_t N=m.L.size();if(N>=3&&m.L[N-1].d==1&&m.L[N-2].d==0&&m.L[N-2].c==1){Z x=m.L[N-3].d==1?m.L[N-3].c:Z(0);long mk=m.L[N-3].d==1?m.L[N-4].d:m.L[N-3].d;Z D=m.L[N-1].c-4*x;carr++;if(D>0){deep++;size_t b=mpz_sizeinbase(m.L[N-1].c.get_mpz_t(),2);hz[b/20]+=1/m.L[N-1].c.get_d();nd[b/20]++;mks[mk]++;if(D<400)printf("NEAR q %s x %s mark %ld D %s\n",m.L[N-1].c.get_str().c_str(),x.get_str().c_str(),mk,D.get_str().c_str());}}
   if(m.L.size()>=nx){nx=nx*5/4+1;printf("t %.0f ops %ld jumps %ld runs %zu width 2^%zu: %s\n",now()-t,m.n,m.jumps,m.L.size(),m.bits(),show(m.L,14).c_str());fflush(stdout);}}}
    printf("carries %ld deep %ld\n",carr,deep);for(auto&k:hz)printf("  bits %ld-%ld deep %ld sum1/q %.3g\n",20*k.first,20*k.first+19,nd[k.first],k.second);for(auto&k:mks)printf("  mark %ld: %ld\n",k.first,k.second);printf("no halt: ops %ld jumps %ld runs %zu width 2^%zu\n",m.n,m.jumps,m.L.size(),m.bits());return 0;}
  if(cmd=="check"){ // every sweep start of the jumping run occurs, in order, in the run without jumps; every halt agrees
    M a,b;b.jumping=false;a.L.push_back({0,1});b.L.push_back({0,1});double T=atof(v[2]),t=now();long k=0,steps=0;
    auto same=[&](){if(a.L.size()!=b.L.size())return false;for(size_t i=a.L.size();i--;)if(a.L[i].d!=b.L[i].d||a.L[i].c!=b.L[i].c)return false;return true;};
    while(now()-t<T){do a.run1();while(!(a.q=='C'&&a.R.empty()));
      do{b.run1();steps++;if((steps&65535)==0&&now()-t>3*T){printf("ran out of time looking for sweep start %ld (jump over a long loop, or a mismatch)\n",k);break;}}while(!(b.q=='C'&&b.R.empty()&&same()));
      if(now()-t>3*T)break;k++;}
    printf("%ld sweep starts agree, %ld operations without jumps, %ld with (%ld jumps), tape 2^%zu\n",k,b.n,a.n,a.jumps,a.bits());return 0;}
  if(cmd=="dump"){M m;m.L.push_back({0,1});long k=atol(v[2]);while(k){if(!m.run1()){puts("HALT");return 0;}if(m.q=='C'&&m.R.empty())k--;}
    for(auto&r:m.L)printf("%ld:%s ",r.d,r.c.get_str().c_str());puts("");return 0;}
  if(cmd=="random"){ // random ITEMS BITS SECONDS SEED OPS
    int I=atoi(v[2]),B=atoi(v[3]);double T=atof(v[4]),t=now();mt19937_64 g(atol(v[5]));long lim=atol(v[6]);long st=0,ha=0,ops=0;
    while(now()-t<T){M m;m.L.push_back({0,1});for(int i=0;i<I;i++){m.L.push_back({1,Z((unsigned long)(g()>>(64-1-g()%B)))+1});push1(m.L,g()&1?2:5);}
      push(m.L,1,Z((unsigned long)(g()>>(64-B)))+1);m.q='C';string s=show(m.L,40);st++;
      while(m.n<lim)if(!m.run1()){ha++;if(ha<=4)printf("HALT ops %ld from %s\n   end %s\n",m.n,s.c_str(),show(m.L,12).c_str());break;}ops+=m.n;}
    printf("items %d bits %d starts %ld halts %ld ops %ld\n",I,B,st,ha,ops);}
}
