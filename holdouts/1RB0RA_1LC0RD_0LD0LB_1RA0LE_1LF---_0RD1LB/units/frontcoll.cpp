// Collisions in front of a regular stretch, on a large scale: how many units come close at once, and does it ever halt?
// A row = FRONT ordinary units (random kinds, lengths and even gaps from MIN to MAX) and 12 equal units with the gaps of one form of the real run.
// Mode "edge": the rhythm of the left end, 0 and 2 in turn, comes in.  Mode "set": a random rhythm of an automaton of closedset.py.
// Two neighbours are close when fewer than 8 cells are free between them; a group is a longest run of close neighbours.
// usage: frontcoll edge FRONT MIN MAX TRIPS TRIES SEED | frontcoll set FRONT MIN MAX TRIPS TRIES SEED R.txt
// build: g++ -O3 -march=native -std=c++17 -fopenmp -o frontcoll frontcoll.cpp
#define FEEDROW_LIB
#include "feedrow.cpp"
#include <omp.h>
int main(int c,char**v){ if(c<8) return 1; bool edge=string(v[1])=="edge"; int F=atoi(v[2]); int lo=atoi(v[3]),hi=atoi(v[4]); ll T=atoll(v[5]),N=atoll(v[6]); int seed=atoi(v[7]);
  vector<array<int,4>> R; if(!edge){ ifstream r(v[8]); int n; r>>n; R.resize(n); for(auto&x:R) for(int&y:x) r>>y; }
  static const char*form[]={"(18v6)12","(26u0)12","(22v6 38v6)6","(30u0 46u0)6","(26v6 58v6)6","(42v6)12","(34u0 66u0)6","(50u0)12","(46v6 62v6)6","(54u0 70u0)6"};
  ll runs=0,halts=0,misfit=0,trips=0,ends=0; map<int,ll> groups; map<int,ll> pieces; string ex;
  #pragma omp parallel for schedule(dynamic,64)
  for(ll t=0;t<N;t++){ mt19937_64 g(seed*1000003ULL+t); string s; for(int i=0;i<F;i++) s+=to_string(i?lo+2*(g()%((hi-lo)/2+1)):0)+(g()%2?"u":"v")+to_string(2*(g()%5))+" ";
    vector<U> u=parse(s+form[g()%10]),w; if(!F) u[0].gap=0; string a=tocells(u); Feed f(a,g()%2*2); int j=R.empty()?0:g()%R.size(),l=g()%2*2; ll k=0; map<int,ll> gr,pc; int before=1; bool ok=true;
    for(;k<T;k++){ if(edge) l=2-l; else { do l=g()%4; while(R[j][l]<0); j=R[j][l]; }
      if(!(ok=f.feed(l))) break; { f.row(w); int run=1,top=1,lone=0; for(size_t i=0;i<w.size();i++){ if(i&&w[i].gap<8) top=max(top,++run); else run=1; lone+=!whole(w[i]); } if(top!=before&&top>1) gr[top]++; before=top; if(lone) pc[min(lone,9)]++; } }
    #pragma omp critical
    { runs++; trips+=k; if(!ok){ if(f.halt){ halts++; if(ex.empty()) ex=tocells(u).size()<4000?text(u):"long"; } else if(!f.fits) misfit++; else ends++; } for(auto&x:gr) groups[x.first]+=x.second; for(auto&x:pc) pieces[x.first]+=x.second; } }
  printf("%s, %d units in front, gaps %d to %d: %lld rows, %lld trips, halts %lld, phase does not fit %lld, row used up %lld\n  groups of close units:",v[1],F,lo,hi,runs,trips,halts,misfit,ends);
  for(auto&x:groups) printf(" %d units %lld,",x.first,x.second); printf("\n  moments with lone pieces:"); for(auto&x:pieces) printf(" %d%s %lld,",x.first,x.first==9?"+":"",x.second); puts(""); if(halts) printf("  first halting row: %s\n",ex.c_str()); }
