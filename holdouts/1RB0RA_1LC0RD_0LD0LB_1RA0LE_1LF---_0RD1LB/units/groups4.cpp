// Like groups.cpp, but explores only what a given set of rhythms can reach, so that four units fit into memory.
// Configurations, the shortening of long stretches and the phases are those of groups.cpp.
// usage: groups4 units.txt M MAXSTATES HEAD R.txt [BREAKS [BACK out.txt]]     HEAD: side of the head at the start, 0 left, 1 right
// BREAKS: allow up to so many letters that R forbids; after each, any allowed rhythm may start afresh
// out.txt: the last three breaks before each halt with at most BREAKS breaks, with BACK letters before them (see pullback.cpp)
// build: g++ -O3 -march=native -fopenmp -o groups4 groups4.cpp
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
struct E2{ int nx[2]; u8 idx[2],dx[2]; int eps; short ne; char done; };
int main(int c,char**v){ ifstream f(v[1]); vector<pair<string,int>> U; string s; int sd; while(f>>s>>sd){ for(char&x:s) x-='0'; U.push_back({s,sd}); }
  int M=atoi(v[2]); size_t cap=atof(v[3]); int only=atoi(v[4]); ifstream r(v[5]); int n; r>>n; vector<array<int,4>> R(n); for(auto&a:R) for(int&x:a) r>>x;
  Store S; vector<uint32_t> starts; auto get=[&](const string&a,int b){ return S.get(a,b,key(a,b)); };
  function<void(int,string,int)> rec=[&](int i,string a,int sd2){ if(i==M){ int z=0; starts.push_back(get(canon(a,z),sd2)); return; }
      for(auto&u:U) if(u.second==sd2){ if(i==0){ rec(1,u.first,sd2); continue; } for(int g=44;g<48;g++){ string b=a; for(int q=0;q<g;q++) b.push_back(1-b.back()); if(b.back()==u.first[0]) continue; rec(i+1,b+u.first,sd2);} } };
  rec(0,"",only); sort(starts.begin(),starts.end()); starts.erase(unique(starts.begin(),starts.end()),starts.end());
  vector<E2> e; vector<uint32_t> EP; vector<uint64_t> Q; vector<uint32_t> tab(1<<24,0); int layer=0, maxb=c>6?atoi(v[6]):0; vector<uint32_t> from; vector<u8> lay; size_t hits=0; size_t mask=tab.size()-1,hh=0,tr=0,ml=0;
  auto enc=[&](uint64_t i,int q,int j){ return (i*5+q)*n+j; };
  Q.reserve(cap+20000000); from.reserve(cap+20000000);
  auto ins=[&](uint64_t k,uint32_t fr,int le=4){ size_t h=(k*0x9E3779B97F4A7C15ULL>>20)&mask; while(tab[h]){ if(Q[tab[h]-1]==k) return; h=(h+1)&mask; } Q.push_back(k); from.push_back(fr); lay.push_back(layer); tab[h]=Q.size();
      if(Q.size()*4>mask*3){ size_t m=tab.size()*2; vector<uint32_t>().swap(tab); tab.assign(m,0); mask=m-1; for(size_t y=0;y<Q.size();y++){ size_t g=(Q[y]*0x9E3779B97F4A7C15ULL>>20)&mask; while(tab[g]) g=(g+1)&mask; tab[g]=y+1; } } };
  for(uint32_t x:starts) ins(enc(x,4,0),UINT32_MAX);
  struct Late{ size_t a; int y; u8 q; int j; int l; }; vector<Late> later;  struct R1{ E2 e; string out[2]; K k[2]; vector<pair<string,K>> up; int sd[2],kind[2]; }; size_t a=0; const size_t BATCH=400000; auto t0=time(0); size_t say=0;
  more: while(a<Q.size()&&Q.size()<cap&&!hh){ size_t b=min(Q.size(),a+BATCH); e.resize(S.size(),E2{{0,0},{0,0},{0,0},0,0,0}); vector<uint32_t> need; for(size_t z=a;z<b;z++){ uint32_t i=Q[z]/n/5; if(!e[i].done){ e[i].done=1; need.push_back(i); } }
    vector<R1> rr(need.size());
    #pragma omp parallel for schedule(dynamic,300)
    for(size_t z=0;z<need.size();z++){ uint32_t i=need[z]; R1&r=rr[z]; string a=S.cells(i); int sd3=S.side(i); r.e.nx[0]=r.e.nx[1]=-1; r.kind[0]=r.kind[1]=-1; r.e.idx[0]=r.e.idx[1]=r.e.dx[0]=r.e.dx[1]=0;
      if(a.size()){ int m=sd3==0?2:1,h=1-a[0]; for(int q=0;q<m;q++){ int k=sd3==0?(h?2*q:2*q+1):0; Out o=visit(a,sd3,k); r.e.idx[q]=k; r.kind[q]=o.kind; if(o.kind==1){ r.e.dx[q]=o.dx; r.out[q]=o.cells; r.sd[q]=o.side; r.k[q]=key(o.cells,o.side); } }
        for(size_t x=0;x<a.size();){ size_t y=x; while(y+1<a.size()&&a[y+1]!=a[y]) y++; size_t L=y-x+1; if(L>=28&&L<44){ string b=a.substr(0,x); for(size_t q=0;q<L+4;q++) b.push_back(q%2?1-a[x]:a[x]); b+=a.substr(y+1); r.up.push_back({b,key(b,sd3)}); } x=y+1; } } }
    for(size_t z=0;z<need.size();z++){ R1&r=rr[z]; int sd3=S.side(need[z]); for(int q=0;q<2;q++){ if(r.kind[q]==0) r.e.nx[q]=-2; else if(r.kind[q]==2){ r.e.nx[q]=-3; tr++; } else if(r.kind[q]==1){ r.e.nx[q]=S.get(r.out[q],r.sd[q],r.k[q]); ml=max(ml,r.out[q].size()); } }
      r.e.eps=EP.size(); r.e.ne=r.up.size(); for(auto&u:r.up) EP.push_back(S.get(u.first,sd3,u.second)); r.e.done=1; e[need[z]]=r.e; }
    for(;a<b;a++){ uint64_t k=Q[a]; int j=k%n; uint64_t w=k/n; int q=w%5; size_t i=w/5; const E2&x=e[i];
      auto go=[&](int y,int nq,int nj,int le=4){ if(y==-2){ hits++; if(c<=8) hh++; return; } if(y<0) return; ins(enc(y,nq,nj),a,le); };
      for(int z=0;z<x.ne;z++) go(EP[x.eps+z],q,j);
      if(S.side(i)==1) go(x.nx[0],q==4?4:(q+x.dx[0])%4,j);
      else for(int z=0;z<2;z++){ int now=(x.idx[z]+1)%4,nj=j,le=4; if(q!=4){ int l=((now-q)%4+4)%4; nj=R[j][l]; le=l; if(nj<0){ if(R[0][l]>=0&&x.nx[z]!=-1&&layer<maxb) later.push_back({a,x.nx[z],(u8)((now+x.dx[z])%4),R[0][l],l}); continue; } } go(x.nx[z],(now+x.dx[z])%4,nj,le); } }
    if(a>=say && (say=a+30000000)) { fprintf(stderr,"%zu done, %zu found, %zu configurations, %ld s\n",a,Q.size(),S.size(),(long)(time(0)-t0)); } }
  if(layer<maxb&&a==Q.size()&&!hh){ printf("up to %d breaks: product states %zu, halts 0\n",layer,Q.size()); fflush(stdout); layer++; auto now=later; later.clear();
    for(auto&l:now) if(l.y==-2){ hits++; if(c<=8) hh++; } else if(l.y>=0) ins(enc(l.y,l.q,l.j),l.a,l.l); goto more; }
  if(a==Q.size()&&hits&&c>8){ // every path to a halt with at most maxb breaks, as an automaton
    vector<uint32_t> hd(Q.size(),UINT32_MAX); struct Ed{ uint32_t from,next; u8 l; }; vector<Ed> ed; auto find=[&](uint64_t k)->uint32_t{ size_t h=(k*0x9E3779B97F4A7C15ULL>>20)&mask; while(tab[h]){ if(Q[tab[h]-1]==k) return tab[h]-1; h=(h+1)&mask; } return UINT32_MAX; };
    vector<u8> dist(Q.size(),200); vector<vector<uint32_t>> bk(maxb+2);
    auto succ=[&](uint32_t z,auto&&f){ uint64_t k=Q[z]; int j=k%n; uint64_t w=k/n; int q=w%5; size_t i=w/5; const E2&x=e[i]; for(int y=0;y<x.ne;y++) f((int)EP[x.eps+y],q,j,4,0); if(S.side(i)==1) f(x.nx[0],q==4?4:(q+x.dx[0])%4,j,4,0);
      else for(int y=0;y<2;y++){ int now=(x.idx[y]+1)%4,nj=j,le=4,br=0; if(q!=4){ le=((now-q)%4+4)%4; nj=R[j][le]; if(nj<0){ nj=R[0][le]; br=1; if(nj<0) continue; } } f(x.nx[y],(now+x.dx[y])%4,nj,le,br); } };
    for(uint32_t z=0;z<Q.size();z++) succ(z,[&](int y,int q,int j,int le,int br){ if(y==-2){ if(br<dist[z]){ dist[z]=br; bk[br].push_back(z); } return; } if(y<0) return; uint32_t t=find(enc(y,q,j)); if(t==UINT32_MAX) return; ed.push_back({z,hd[t],(u8)(le|br<<3)}); hd[t]=ed.size()-1; });
    for(int d=0;d<=maxb;d++) for(size_t z=0;z<bk[d].size();z++){ uint32_t t=bk[d][z]; if(dist[t]!=d) continue; for(uint32_t g=hd[t];g!=UINT32_MAX;g=ed[g].next){ int nd=d+(ed[g].l>>3); uint32_t f=ed[g].from; if(nd<dist[f]&&nd<=maxb){ dist[f]=nd; bk[nd].push_back(f); } } }
    vector<int> id(Q.size(),-1); int m=0; for(uint32_t z=0;z<Q.size();z++) if(lay[z]+dist[z]<=maxb) id[z]=m++;
    { // last three breaks before the halt, with BACK letters before them, whatever came earlier
      int back=c>7?atoi(v[7]):0; const int LASTB=3; auto ok=[&](uint32_t z){ return id[z]>=0; }; vector<char> tl(Q.size(),0); vector<uint32_t> st; vector<int> d0(Q.size(),100000); deque<uint32_t> dq;
      for(uint32_t z=0;z<Q.size();z++) if(ok(z)&&dist[z]<=LASTB) succ(z,[&](int y,int q,int j,int le,int br){ if(!br||y<0) return; uint32_t t=find(enc(y,q,j)); if(t!=UINT32_MAX&&ok(t)&&dist[t]<=LASTB-1&&lay[z]+1+dist[t]<=maxb&&(dist[t]==LASTB-1)){ if(d0[z]){ d0[z]=0; dq.push_back(z); } if(!tl[t]){ tl[t]=1; st.push_back(t); } } });
      for(size_t a=0;a<st.size();a++) succ(st[a],[&](int y,int q,int j,int le,int br){ if(y<0) return; uint32_t t=find(enc(y,q,j)); if(t==UINT32_MAX||!ok(t)||dist[t]>LASTB-1||tl[t]) return; tl[t]=1; st.push_back(t); });
      while(dq.size()){ uint32_t t=dq.front(); dq.pop_front(); for(uint32_t g=hd[t];g!=UINT32_MAX;g=ed[g].next){ uint32_t f=ed[g].from; if(!ok(f)) continue; int w=(ed[g].l&7)<4; if(d0[t]+w<d0[f]&&d0[t]+w<=back){ d0[f]=d0[t]+w; if(w) dq.push_back(f); else dq.push_front(f); } } }
      // state 0: anything; contexts and tails are separate copies
      vector<int> ic(Q.size(),-1),it(Q.size(),-1); int k=1; for(uint32_t z=0;z<Q.size();z++){ if(d0[z]<=back) ic[z]=k++; if(tl[z]) it[z]=k++; } FILE*o=fopen(v[8],"w"); fprintf(o,"%d\ns 0\n",k); for(int l=0;l<4;l++) fprintf(o,"e 0 %d 0\n",l);
      for(uint32_t z=0;z<Q.size();z++) if(ic[z]>=0||it[z]>=0){ if(ic[z]>=0&&(d0[z]==back||from[z]==UINT32_MAX)) fprintf(o,"e 0 4 %d\n",ic[z]); succ(z,[&](int y,int q,int j,int le,int br){ if(y==-2){ if(it[z]>=0) fprintf(o,"h %d %d\n",it[z],le); return; } if(y<0) return; uint32_t t=find(enc(y,q,j)); if(t==UINT32_MAX) return; if(ic[z]>=0&&ic[t]>=0) fprintf(o,"e %d %d %d\n",ic[z],le,ic[t]); if(it[z]>=0&&it[t]>=0) fprintf(o,"e %d %d %d\n",it[z],le,it[t]); if(br&&ic[z]>=0&&d0[z]==0&&it[t]>=0&&dist[t]==LASTB-1) fprintf(o,"e %d %d %d\n",ic[z],le,it[t]); }); } fclose(o); printf("last three breaks, %d letters kept: %d states, tail part %zu\n",back,k,st.size()); }
    printf("states on halting paths with at most %d breaks: %d\n",maxb,m); }
  printf("M=%d head starts %s, %zu units, rhythms %s: starts %zu, configurations %zu, product states %zu%s, trouble %zu, longest %zu, halts %zu\n",M,only?"right":"left",U.size(),v[5],starts.size(),S.size(),Q.size(),a==Q.size()?" (complete)":" (NOT complete)",tr,ml,hits); }
