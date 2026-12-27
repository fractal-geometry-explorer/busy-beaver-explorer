// How close can neighbouring units come behind k others?  M units (2 or more), settled as in the table of neighbours, collide in every
// way (the machinery of groups.cpp), but the head arrives only in the rhythms of an automaton of depth.py: the phase words that k units
// in front can send, all apart from each other and from the M.  Without an automaton: every rhythm.
// Prints for each kind of neighbours and each gap mod 4 the smallest gap met with the head on the left.
// Kind of a unit: zeros at the end (2 or 4), then the middle: left unit 0 or 2 (= 2 or more), right unit 0, 2 or 4 (= 4 or more).
// usage: rhythmpairs left_units.txt M MAXSTATES [Lk.txt]     build: g++ -O3 -march=native -fopenmp -o rhythmpairs rhythmpairs.cpp
#define main groups_main
#include "groups.cpp"
#undef main
#include "unitparse.h"
static bool settled(const string&a,const string&b,int g){            // the table; a, b as 0/1 cells, g cells between, mod 4 (as in closepairs.cpp)
  if(a.size()<5||b.size()<5) return false;
  const string u5{1,1,1,0,0}, u7{1,1,1,0,1,0,0}, v7{1,1,1,0,0,0,0}; bool f=a.substr(a.size()-4)==string(4,0);
  if(b==u5) return g==(f?0:2);
  if(b==u7||b==v7) return a==u5?g==2:g%2==0;
  return g==(f?2:0); }
struct E{ int nx[2]={-1,-1}; u8 idx[2]={0,0},dx[2]={0,0}; int up=0,ne=-1; };                              // ne = -1: not looked at yet
struct Seen{ vector<uint64_t> t; size_t n=0,mask; Seen():t(1<<20,0),mask(t.size()-1){} static size_t h(uint64_t k){ return k*0x9E3779B97F4A7C15ULL>>17; }
  bool add(uint64_t k){ size_t x=h(k)&mask; while(t[x]){ if(t[x]==k+1) return false; x=(x+1)&mask; } t[x]=k+1;
    if(++n*2>mask){ vector<uint64_t> o(t.size()*2,0); o.swap(t); mask=t.size()-1; for(uint64_t y:o) if(y){ size_t g=h(y-1)&mask; while(t[g]) g=(g+1)&mask; t[g]=y; } } return true; } };
int main(int c,char**v){ if(c<4) return 1; ifstream f(v[1]); vector<string> U; string s,l; while(getline(f,l)){ stringstream q(l); q>>s; for(char&x:s) x-='0'; U.push_back(s); }
  int M=atoi(v[2]); size_t cap=atof(v[3]); int n=1; vector<array<int,4>> R(1,{0,0,0,0}); if(c>4){ ifstream r(v[4]); r>>n; R.resize(n); for(auto&a:R) for(int&x:a) r>>x; }
  Store S; vector<E> e; vector<uint32_t> UP; map<array<int,5>,int> low; long halts=0; Seen seen; vector<uint64_t> Q;
  auto get=[&](const string&a,int b){ return S.get(a,b,key(a,b)); }; auto ins=[&](uint64_t i,int q,int j){ uint64_t k=(i*5+q)*n+j; if(seen.add(k)) Q.push_back(k); };
  function<void(int,string,const string*)> rec=[&](int i,string a,const string*last){ if(i==M){ int z=0; ins(get(canon(a,z),0),4,0); return; }
    for(auto&u:U){ if(!last){ rec(1,u,&u); continue; } for(int g=44;g<48;g++) if((a.back()+g)%2!=u[0]&&settled(*last,u,g%4)){ string b=a; for(int q=0;q<g;q++) b.push_back(1-b.back()); rec(i+1,b+u,&u); } } };
  rec(0,"",nullptr); size_t starts=S.size(),done=0;
  auto look=[&](size_t i){ E r; r.ne=0; r.up=UP.size(); string a=S.cells(i); int sd=S.side(i); if(!a.empty()){
      if(sd==0){ auto u=units(a); for(size_t x=1;x<u.size();x++){ auto&p=u[x-1],&q=u[x]; if((p.kind==2||p.kind==4)&&(q.kind==2||q.kind==4)){ auto z=low.emplace(array<int,5>{p.kind,min(p.mid,2),q.kind,min(q.mid,4),q.gap%4},q.gap); z.first->second=min(z.first->second,q.gap); } } }
      for(int q=0;q<(sd?1:2);q++){ r.idx[q]=sd?0:2*q+a[0]; Out o=visit(a,sd,r.idx[q]); if(o.kind!=1){ r.nx[q]=-2; continue; } r.dx[q]=o.dx; r.nx[q]=get(o.cells,o.side); }
      for(size_t x=0;x<a.size();){ size_t y=x; while(y+1<a.size()&&a[y+1]!=a[y]) y++; size_t L=y-x+1; if(L>=28&&L<44){ string b=a.substr(0,x); for(size_t q=0;q<L+4;q++) b.push_back(q%2?1-a[x]:a[x]); UP.push_back(get(b+a.substr(y+1),sd)); r.ne++; } x=y+1; } }
    e[i]=r; };
  while(!Q.empty()&&seen.n<cap){ uint64_t k=Q.back(); Q.pop_back(); done++; int j=k%n; uint64_t w=k/n; int q=w%5; size_t i=w/5; if(e.size()<S.size()) e.resize(S.size()); if(e[i].ne<0) look(i); const E r=e[i];
    for(int z=0;z<r.ne;z++) ins(UP[r.up+z],q,j);
    if(S.side(i)==1){ if(r.nx[0]==-2) halts++; else if(r.nx[0]>=0) ins(r.nx[0],q==4?4:(q+r.dx[0])%4,j); continue; }
    for(int z=0;z<2;z++) if(r.nx[z]!=-1){ int now=(r.idx[z]+1)%4,nj=j; if(q!=4){ nj=R[j][((now-q)%4+4)%4]; if(nj<0) continue; } if(r.nx[z]==-2) halts++; else ins(r.nx[z],(now+r.dx[z])%4,nj); } }
  printf("%d units, rhythms %s (%d states), starts %zu: configurations %zu, product states %zu%s, halts %ld\n",M,c>4?v[4]:"every",n,starts,S.size(),done,Q.empty()?" (complete)":" (NOT complete)",halts);
  for(auto&k:low){ auto&a=k.first; printf("%d %d %d %d %d %d\n",a[0],a[1],a[2],a[3],a[4],k.second); } }
