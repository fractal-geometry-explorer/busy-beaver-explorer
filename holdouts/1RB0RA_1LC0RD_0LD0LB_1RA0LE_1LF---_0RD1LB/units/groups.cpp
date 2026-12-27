// M units far apart, the head coming back from outside: every configuration that can follow, and which of them halt.
// A configuration at rest: the cells from the first wall to the last wall (a wall = two equal neighbours) and the side of
// the head; everything outside is alternating.  An alternating stretch of 44 cells or more is shortened by multiples of 4,
// so "far apart" is one class for each length mod 4.  A long gap may close at any later time: whenever a stretch has 28 to
// 43 cells, the configuration with 4 cells more is added too, so a stretch that shrinks from the long class can also
// stay in it (this covers every shrink of up to 16 cells per visit).  From the right the head arrives in one state, from the left in two.
// Phase of a rightward trip: index in the cycle A1 A0 B1 D0 minus the position, mod 4 (rhythm.py).
// Step 1: all configurations with free phases.  Step 2: those from which some choice of phases halts.  Step 3: those
// again, but with the phase differences read by the automaton R (file: states, then for each state the targets of 0..3).
// usage: groups units.txt M MAXSTATES [R.txt ...]       build: g++ -O3 -march=native -fopenmp -o groups groups.cpp
#include <bits/stdc++.h>
using namespace std;
typedef unsigned char u8; typedef unsigned __int128 K;
static const int W_[6][2]={{1,0},{1,0},{0,0},{1,0},{1,-1},{0,1}}, M_[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{-1,0},{1,-1}}, N_[6][2]={{1,0},{2,3},{3,1},{0,4},{5,-1},{3,1}};
static const int PS[4]={0,0,1,3}, PB[4]={1,0,1,0};
struct Out{ int kind; string cells, raw; int side, dx, ph; };      // kind 0 halt, 1 fine, 2 trouble; ph = exit phase relative to old first cell
static thread_local u8 t[4096];
static string canon(const string&s,int&dx0){ // shorten long alternating stretches; dx0 unchanged (first cell kept)
  string r; size_t i=0; while(i<s.size()){ size_t j=i; while(j+1<s.size()&&s[j+1]!=s[j]) j++; size_t len=j-i+1; // maximal alternating run i..j
      size_t keep=len; if(len>=48) keep=44+len%4; r.append(s,i,keep); i=j+1; } return r; }
static Out visit(const string&c,int side,int idx){ // side 0: head on the left, arrives with phase index idx; 1: from the right
  const int P=200; int n=c.size(), lo=P, hi=P+n-1, A=P-160, B=hi+160; for(int i=0;i<n;i++) t[P+i]=c[i];
  for(int x=lo-1;x>=A;x--) t[x]=1-t[x+1]; for(int x=hi+1;x<=B;x++) t[x]=1-t[x-1];
  int p,s,mn,mx; if(side==0){ p=lo-1; s=PS[idx]; for(int x=A;x<p;x++) t[x]^=1; } else { p=hi+1; s=t[p]?2:1; for(int x=p+1;x<=B;x++) t[x]^=1; }
  mn=side==0?lo-1:lo; mx=side==0?hi:hi+1; mn=min(mn,lo); mx=max(mx,hi); Out o; long steps=0;
  // mn..mx: beyond them the tape is untouched background
  while(true){ int b=t[p];
    if(p<=mn-1&&((s==2&&b==1)||(s==1&&b==0))){ o.side=0; break; }
    if(p>=mx+1){ int k=-1; for(int q=0;q<4;q++) if(PS[q]==s&&PB[q]==b) k=q; if(k>=0){ o.side=1; o.ph=((k-(p-P))%4+4)%4; break; } }
    int w=N_[s][b]; if(w<0){ o.kind=0; return o; } t[p]=W_[s][b]; mn=min(mn,p); mx=max(mx,p); p+=M_[s][b]; s=w; if(p<=A+2||p>=B-2||++steps>50000000){ o.kind=2; return o; } }
  if(o.side==0) for(int x=A;x<=p;x++) t[x]^=1; else for(int x=p;x<=B;x++) t[x]^=1;     // the head goes on and complements the outside
  int f=-1,l=-1; for(int x=A+1;x<B-1;x++) if(t[x]==t[x+1]){ if(f<0) f=x; l=x+1; }
  // the arrival side far out was complemented once more: a wall there would show at the border only
  o.kind=1; if(f<0){ o.cells=""; o.dx=0; return o; }
  string r((char*)t+f,(char*)t+l+1); o.dx=(((f-P)%4)+4)%4; int z=0; o.raw=r; o.cells=canon(r,z); return o; }
struct H{ size_t operator()(const K&k)const{ return (size_t)(k>>64)^(size_t)k; } };
static K key(const string&c,int side){ uint64_t a=1469598103934665603ULL+side,b=88172645463325252ULL*(side+3); for(u8 x:c){ a=(a^(x+2))*1099511628211ULL; a^=a>>29; b=(b+x+1)*0x9E3779B97F4A7C15ULL; b^=b>>31; } return (K)a<<64|b; }
struct Store{ vector<K> keys; vector<uint32_t> tab; vector<u8> bits; vector<uint64_t> off; vector<uint16_t> len; size_t mask;
  Store(){ tab.assign(1<<20,0); mask=tab.size()-1; }
  uint32_t get(const string&c,int side,K k){ size_t h=(size_t)(k>>64)*0x9E3779B97F4A7C15ULL>>7&mask; while(tab[h]){ if(keys[tab[h]-1]==k) return tab[h]-1; h=(h+1)&mask; }
    uint32_t n=keys.size(); keys.push_back(k); off.push_back(bits.size()); len.push_back(c.size()*2+side); for(size_t i=0;i<c.size();i+=8){ u8 b=0; for(size_t j=i;j<min(i+8,c.size());j++) b|=c[j]<<(j-i); bits.push_back(b); } tab[h]=n+1;
    if((size_t)n*2>mask){ tab.assign(tab.size()*2,0); mask=tab.size()-1; for(uint32_t q=0;q<keys.size();q++){ size_t g=(size_t)(keys[q]>>64)*0x9E3779B97F4A7C15ULL>>7&mask; while(tab[g]) g=(g+1)&mask; tab[g]=q+1; } } return n; }
  size_t size()const{ return keys.size(); } int side(uint32_t i)const{ return len[i]&1; }
  string cells(uint32_t i)const{ int n=len[i]/2; string c(n,0); for(int j=0;j<n;j++) c[j]=bits[off[i]+j/8]>>(j%8)&1; return c; } };
// CHECK=1: for every configuration and every long stretch in it, repeat each visit with that stretch 4 cells longer.  The
// outcome must be the same with one stretch 4 cells longer, and that stretch must still have at least 28 cells;
// or exactly the same, when the end of the group beyond the stretch vanished and the stretch became outside.
static int uniform_(const string&a,int sd,int k,const Out&o){ int badn=0;
  for(size_t x=0;x<a.size();){ size_t y=x; while(y+1<a.size()&&a[y+1]!=a[y]) y++; size_t L=y-x+1; if(L>=44){ string b=a.substr(0,x); for(size_t q=0;q<L+4;q++) b.push_back(q%2?1-a[x]:a[x]); b+=a.substr(y+1);
      Out p=visit(b,sd,k); if(p.kind==0&&o.kind==0){ x=y+1; continue; } bool ok=p.kind==o.kind&&p.kind==1&&p.side==o.side&&p.dx==o.dx; if(ok&&p.raw!=o.raw){ ok=false; const string&r=o.raw; for(size_t u=0;u<r.size();){ size_t w=u; while(w+1<r.size()&&r[w+1]!=r[w]) w++; size_t l=w-u+1; if(l>=28){ string g=r.substr(0,u); for(size_t q=0;q<l+4;q++) g.push_back(q%2?1-r[u]:r[u]); g+=r.substr(w+1); if(g==p.raw) ok=true; } u=w+1; }
        }
      if(!ok) badn++; } x=y+1; } return badn; }
struct E2{ int nx[2]; u8 idx[2],dx[2]; int eps,ne; };       // eps: first of ne consecutive entries in the list of longer versions
int main(int c,char**v){ ifstream f(v[1]); vector<pair<string,int>> U; string s; int sd; while(f>>s>>sd){ for(char&x:s) x-='0'; U.push_back({s,sd}); }
  int M=atoi(v[2]); size_t lim=atof(v[3]); Store S; vector<uint32_t> starts; auto get=[&](const string&a,int b){ return S.get(a,b,key(a,b)); };
  function<void(int,string,int)> rec=[&](int i,string a,int sd2){ if(i==M){ int z=0; starts.push_back(get(canon(a,z),sd2)); return; }
      for(auto&u:U) if(u.second==sd2){ if(i==0){ rec(1,u.first,sd2); continue; } for(int g=44;g<48;g++){ string b=a; for(int q=0;q<g;q++) b.push_back(1-b.back()); if(b.back()==u.first[0]) continue; rec(i+1,b+u.first,sd2);} } };
  rec(0,"",0); rec(0,"",1); sort(starts.begin(),starts.end()); starts.erase(unique(starts.begin(),starts.end()),starts.end());
  vector<E2> e; vector<uint32_t> EP; size_t halts=0,tr=0,ml=0; long nonuni=0; bool chk=getenv("CHECK"); bool full=true; const size_t BATCH=200000;
  struct R1{ E2 e; string out[2]; K k[2]; vector<pair<string,K>> up; int sd[2],kind[2]; }; vector<R1> rr;
  while(e.size()<S.size()){ if(S.size()>lim){ full=false; break; } size_t a0=e.size(), n=min(BATCH,S.size()-a0); rr.assign(n,R1());
    #pragma omp parallel for schedule(dynamic,500)
    for(size_t z=0;z<n;z++){ uint32_t i=a0+z; R1&r=rr[z]; string a=S.cells(i); int sd3=S.side(i); r.e.nx[0]=r.e.nx[1]=-1; r.kind[0]=r.kind[1]=-1; r.e.idx[0]=r.e.idx[1]=r.e.dx[0]=r.e.dx[1]=0;
      if(a.size()){ int m=sd3==0?2:1,h=1-a[0]; for(int q=0;q<m;q++){ int k=sd3==0?(h?2*q:2*q+1):0; Out o=visit(a,sd3,k); r.e.idx[q]=k; r.kind[q]=o.kind; if(o.kind==1){ r.e.dx[q]=o.dx; r.out[q]=o.cells; r.sd[q]=o.side; r.k[q]=key(o.cells,o.side); } if(chk){ int u=uniform_(a,sd3,k,o); if(u) {
          #pragma omp atomic
          nonuni+=u;
          if(nonuni<4){
          #pragma omp critical
          { string w=a; for(char&x:w) x+='0'; printf("  not uniform: %s side %d phase %d kind %d\n",w.c_str(),sd3,k,o.kind); } } }
        } }
        for(size_t x=0;x<a.size();){ size_t y=x; while(y+1<a.size()&&a[y+1]!=a[y]) y++; size_t L=y-x+1; if(L>=28&&L<44){ string b=a.substr(0,x+2)+string(); b=a.substr(0,x); for(size_t q=0;q<L+4;q++) b.push_back(q%2?1-a[x]:a[x]); b+=a.substr(y+1); r.up.push_back({b,key(b,sd3)}); } x=y+1; } } }
    for(size_t z=0;z<n;z++){ R1&r=rr[z]; for(int q=0;q<2;q++){ if(r.kind[q]==0){ r.e.nx[q]=-2; halts++; } else if(r.kind[q]==2){ r.e.nx[q]=-3; tr++; } else if(r.kind[q]==1){ r.e.nx[q]=S.get(r.out[q],r.sd[q],r.k[q]); ml=max(ml,r.out[q].size()); } }
      r.e.eps=EP.size(); r.e.ne=r.up.size(); for(auto&u:r.up) EP.push_back(S.get(u.first,S.side(a0+z),u.second)); e.push_back(r.e); } }
  size_t N=e.size(); printf("M=%d units %zu: starts %zu, configurations %zu%s, halting arrivals %zu, trouble %zu, longest %zu cells\n",M,U.size(),starts.size(),S.size(),full?" (complete)":" (NOT complete)",halts,tr,ml); fflush(stdout);
  if(chk) printf("check of long stretches: %ld failures\n",nonuni);
  if(tr) { printf("trouble: result not valid\n"); }
  vector<char> bad(N,0); bool ch=true; auto isb=[&](int x){ return x==-2||(x>=0&&(size_t)x<N&&bad[x]); };
  while(ch){ ch=false; for(size_t i=N;i-->0;) if(!bad[i]){ bool b=isb(e[i].nx[0])||isb(e[i].nx[1]); for(int q=0;q<e[i].ne&&!b;q++) b=isb(EP[e[i].eps+q]); if(b){ bad[i]=1; ch=true; } } }
  size_t nb=0,sb=0; for(char b:bad) nb+=b; for(uint32_t x:starts) if(x<N) sb+=bad[x]; printf("configurations that some rhythm makes halt: %zu; starts among them %zu\n",nb,sb); fflush(stdout);
  for(int file=4;file<c;file++){ ifstream r(v[file]); int n; r>>n; vector<array<int,4>> R(n); for(auto&a:R) for(int&x:a) r>>x;
    // product state: configuration, q = last phase from the left relative to its first cell (4: none yet), state of R
    auto enc=[&](uint64_t i,int q,int j){ return (i*5+q)*n+j; }; vector<uint64_t> tab(1<<22,0); size_t mask=tab.size()-1; vector<uint64_t> Q; vector<uint32_t> from;
    auto ins=[&](uint64_t k,uint32_t fr){ size_t h=(k*0x9E3779B97F4A7C15ULL>>20)&mask; while(tab[h]){ if(tab[h]==k+1) return; h=(h+1)&mask; } tab[h]=k+1; Q.push_back(k); from.push_back(fr);
      if(Q.size()*2>mask){ tab.assign(tab.size()*2,0); mask=tab.size()-1; for(uint64_t y:Q){ size_t g=(y*0x9E3779B97F4A7C15ULL>>20)&mask; while(tab[g]) g=(g+1)&mask; tab[g]=y+1; } } };
    for(uint32_t x:starts) if(x<N&&bad[x]) ins(enc(x,4,0),UINT32_MAX);
    size_t hh=0,first=0,a=0,cap=170000000; for(;a<Q.size()&&Q.size()<cap&&!(hh&&n>1);a++){ uint64_t k=Q[a]; int j=k%n; uint64_t w=k/n; int q=w%5; size_t i=w/5;
      auto go=[&](int y,int nq,int nj){ if(y==-2){ if(!hh++) first=a; return; } if(y<0||(size_t)y>=N||!bad[y]) return; ins(enc(y,nq,nj),a); };
      for(int z=0;z<e[i].ne;z++) go(EP[e[i].eps+z],q,j);
      if(S.side(i)==1){ go(e[i].nx[0],q==4?4:(q+e[i].dx[0])%4,j); }
      else for(int z=0;z<2;z++){ int now=(e[i].idx[z]+1)%4,nj=j; if(q!=4){ nj=R[j][((now-q)%4+4)%4]; if(nj<0) continue; } go(e[i].nx[z],(now+e[i].dx[z])%4,nj); } }
    printf("rhythms %s (%d states): product states %zu%s, halts %zu\n",v[file],n,Q.size(),a==Q.size()?" (complete)":" (NOT complete)",hh);
    if(hh){ vector<size_t> p; for(uint32_t x=first;x!=UINT32_MAX;x=from[x]) p.push_back(x); printf("shortest halting path, %zu steps\n",p.size()); size_t z=0; for(size_t y=p.size();y-->0;z++) if(z<3||y<3){ size_t i=Q[p[y]]/n/5; string o=S.cells(i); for(char&x:o) x+='0'; printf("  %s%s%s\n",S.side(i)?"":"> ",o.c_str(),S.side(i)?" <":""); } }
    fflush(stdout); }
}
