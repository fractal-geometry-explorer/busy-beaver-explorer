// Rows of far-apart units in which one place holds a group of units that have come close.
// A group is fed with every rhythm of the row in front, visit after visit, its parts colliding in every way.  Parts that end up
// CUT or more cells apart are assumed not to meet again; the gap between them is kept mod 4 only.  A part of the unit list that
// is left in front of the rest is dropped, and the rest is fed with any rhythm of the row from then on.
// Without R.txt: the closed set of rhythms (words of length n) of rows of units, as rowrhythms.py; then the rhythms behind one
// group, closed again under more units (PREFIX0.txt, PREFIX1.txt).  With R.txt: the groups behind that set only.
// usage: rowgroups units.txt groups.txt n CAP CUT PREFIX [R.txt]      lines of both lists: cells, side of the head
// build: g++ -O3 -march=native -fopenmp -o rowgroups rowgroups.cpp
#include <bits/stdc++.h>
using namespace std;
typedef unsigned char u8; typedef unsigned __int128 K;
static const int W_[6][2]={{1,0},{1,0},{0,0},{1,0},{1,-1},{0,1}}, M_[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{-1,0},{1,-1}}, N_[6][2]={{1,0},{2,3},{3,1},{0,4},{5,-1},{3,1}};
static const int PS[4]={0,0,1,3}, PB[4]={1,0,1,0};
struct Out{ int f=0; int kind; string cells, raw; int side, dx, ph; };      // kind 0 halt, 1 fine, 2 trouble; ph = exit phase relative to old first cell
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
  o.f=f-P; string r((char*)t+f,(char*)t+l+1); o.dx=(((f-P)%4)+4)%4; int z=0; o.raw=r; o.cells=canon(r,z); return o; }
struct H{ size_t operator()(const K&k)const{ return (size_t)(k>>64)^(size_t)k; } };
static K key(const string&c,int side){ uint64_t a=1469598103934665603ULL+side,b=88172645463325252ULL*(side+3); for(u8 x:c){ a=(a^(x+2))*1099511628211ULL; a^=a>>29; b=(b+x+1)*0x9E3779B97F4A7C15ULL; b^=b>>31; } return (K)a<<64|b; }
struct Store{ vector<K> keys; vector<uint32_t> tab; vector<u8> bits; vector<uint64_t> off; vector<uint16_t> len; size_t mask;
  Store(){ tab.assign(1<<20,0); mask=tab.size()-1; }
  uint32_t get(const string&c,int side,K k){ size_t h=(size_t)(k>>64)*0x9E3779B97F4A7C15ULL>>7&mask; while(tab[h]){ if(keys[tab[h]-1]==k) return tab[h]-1; h=(h+1)&mask; }
    uint32_t n=keys.size(); keys.push_back(k); off.push_back(bits.size()); len.push_back(c.size()*2+side); for(size_t i=0;i<c.size();i+=8){ u8 b=0; for(size_t j=i;j<min(i+8,c.size());j++) b|=c[j]<<(j-i); bits.push_back(b); } tab[h]=n+1;
    if((size_t)n*2>mask){ tab.assign(tab.size()*2,0); mask=tab.size()-1; for(uint32_t q=0;q<keys.size();q++){ size_t g=(size_t)(keys[q]>>64)*0x9E3779B97F4A7C15ULL>>7&mask; while(tab[g]) g=(g+1)&mask; tab[g]=q+1; } } return n; }
  size_t size()const{ return keys.size(); } int side(uint32_t i)const{ return len[i]&1; }
  string cells(uint32_t i)const{ int n=len[i]/2; string c(n,0); for(int j=0;j<n;j++) c[j]=bits[off[i]+j/8]>>(j%8)&1; return c; } };
struct E2{ int nx[2]; u8 idx[2],dx[2],ph[2]; short np[2]; int pc[2]; char done; };
static int CUT=28; static const int MAXLEN=1500; static bool PLAIN=true; static set<string> DROP; 
// F: words of length n over 0..3 (2 bits a letter); hist codes: 1 then letters, so every length <= n-1 has its own code
typedef unordered_set<uint32_t> Set;
struct Auto{ vector<array<int,4>> R; };
static Auto autom(const vector<string>&F,int n){ unordered_set<string> fac; for(auto&w:F) for(int i=0;i<n;i++) for(int l=1;i+l<=n;l++) fac.insert(w.substr(i,l)); unordered_map<string,int> id; vector<string> q(1,""); id[""]=0; Auto A;
  for(size_t a=0;a<q.size();a++){ array<int,4> r; for(int l=0;l<4;l++){ string w=q[a]+char('0'+l); r[l]=-1; if(!fac.count(w)) continue; string t=(int)w.size()<n?w:w.substr(1); auto it=id.find(t); if(it==id.end()){ id[t]=q.size(); r[l]=q.size(); q.push_back(t); } else r[l]=it->second; } A.R.push_back(r); } return A; }
struct Group{ vector<uint32_t> starts, PC; vector<char> isst; Store S; vector<E2> e; size_t tr=0,lng=0;
  uint32_t get(const string&a,int b){ return S.get(a,b,key(a,b)); }
  bool start(uint32_t x){ if(isst.size()<=x) isst.resize(x*2+100,0); if(isst[x]) return false; isst[x]=1; starts.push_back(x); return true; }
  // nx: the rightmost piece (dx: shift of the phases to its first cell); pc..: the other pieces, new starts
  void need(vector<uint32_t>&nd){ struct R1{ int drop[2]={0,0}; E2 e; vector<string> out[2]; int sd[2],kind[2]; }; vector<R1> rr(nd.size());
    #pragma omp parallel for schedule(dynamic,300)
    for(size_t z=0;z<nd.size();z++){ uint32_t i=nd[z]; R1&r=rr[z]; string a=S.cells(i); int sd3=S.side(i); r.e=E2{{-1,-1},{0,0},{0,0},{0,0},{0,0},{0,0},1}; r.kind[0]=r.kind[1]=-1;
      if(a.size()){ int m=sd3==0?2:1,h=1-a[0]; for(int q=0;q<m;q++){ int k=sd3==0?(h?2*q:2*q+1):0; Out o=visit(a,sd3,k); r.e.idx[q]=k; r.kind[q]=o.kind; if(o.kind!=1) continue; r.e.ph[q]=o.ph; r.sd[q]=o.side; const string&b=o.raw; size_t f=0; string cur; int F0=o.f;
          // far runs of the input, as positions relative to its first cell
          vector<pair<int,int>> fr; for(size_t x=0;x<a.size();){ size_t y=x; while(y+1<a.size()&&a[y+1]!=a[y]) y++; if((int)(y-x+1)>=CUT) fr.push_back({x,y}); x=y+1; }
          size_t f0=0; for(size_t x=0;x<b.size();){ size_t y=x; while(y+1<b.size()&&b[y+1]!=b[y]) y++; int L=y-x+1; bool far=L>=CUT; if(!far&&L>=CUT/2) for(auto&w:fr) if(min(w.second,(int)y+F0)-max(w.first,(int)x+F0)>=CUT/2) far=true;
            if(far&&x>0&&y+1<b.size()){ string left=cur+b.substr(f,x-f+1); bool oneR=false; { size_t z=y; while(z+1<b.size()&&b[z+1]==b[z]) z++; size_t w=z; while(w+1<b.size()&&b[w+1]!=b[w]) w++; oneR=z-y==2&&(z+1==b.size()||(int)(w-z+1)>=CUT); }
              bool oneL=left.size()==3; bool keep; if(PLAIN) keep=oneL||oneR; else { string lk=left; for(char&q:lk) q+=48; keep=!DROP.count(lk+char('0'+o.side))||cur!=""; } if(keep){ int K=CUT+((L-CUT)%4+4)%4; cur=left; for(int p=1;p<K-1;p++) cur.push_back(p%2?1-b[x]:b[x]); f=y; } else { if(PLAIN) r.out[q].push_back(left); else r.drop[q]=1; cur=""; f=y; f0=y; } } x=y+1; }
          r.out[q].push_back(cur+b.substr(f)); r.e.dx[q]=((o.f+(int)f0)%4+400)%4; } } }
    for(size_t z=0;z<nd.size();z++){ R1&r=rr[z]; for(int q=0;q<2;q++){ if(r.kind[q]==0) r.e.nx[q]=-2; else if(r.kind[q]==2){ r.e.nx[q]=-3; tr++; } else if(r.kind[q]==1){ auto&O=r.out[q]; if((int)O.back().size()>MAXLEN){ lng++; r.e.nx[q]=-3; } else r.e.nx[q]=get(O.back(),r.sd[q]); r.e.pc[q]=PC.size(); r.e.np[q]=O.size()-1; for(size_t y=0;y+1<O.size();y++){ if((int)O[y].size()>MAXLEN) lng++; else PC.push_back(get(O[y],r.sd[q])); } r.e.np[q]=PC.size()-r.e.pc[q]; if(r.drop[q]) r.e.np[q]=-1; } } e[nd[z]]=r.e; } } };
struct St{ uint32_t i,j; uint64_t h; uint8_t q,o; bool operator==(const St&b)const{ return i==b.i&&j==b.j&&h==b.h&&q==b.q&&o==b.o; } };
static uint64_t hs(const St&s){ uint64_t a=((uint64_t)s.i<<40^s.h)*0x9E3779B97F4A7C15ULL; a^=a>>31; a+=((uint64_t)s.j<<8|s.q<<4|s.o); a*=0xBF58476D1CE4E5B9ULL; return a^a>>29; }
int main(int c,char**v){ if(c<7) return 1; const char*given=c>7?v[7]:nullptr; const int K=1;
  int n=atoi(v[3]); size_t cap=atof(v[4]); CUT=atoi(v[5]); Group G0,G1; string s; int sd;
  { ifstream f(v[1]); while(f>>s>>sd){ DROP.insert(s+char('0'+sd)); for(char&x:s) x-='0'; G0.start(G0.get(s,sd)); } ifstream h(v[2]); while(h>>s>>sd){ for(char&x:s) x-='0'; G1.start(G1.get(s,sd)); } }
  int stage=0; bool gr=false;
  set<string> F; { string a; for(int i=0;i<n;i++) a+=i%2?'2':'0'; F.insert(a); for(char&x:a) x='0'+'2'-x; F.insert(a); } auto t0=time(0); vector<uint32_t> hl;
  
  for(int round=1;;round++){ Auto A=autom(vector<string>(F.begin(),F.end()),n); if(given) gr=true; Group*g=gr?&G1:&G0; PLAIN=!gr; hl.clear(); size_t before=F.size(),sb=g->starts.size(); { size_t m=A.R.size(); vector<int> c(m,0); size_t k=1; while(true){ map<array<int,5>,int> id; vector<int> nn(m); for(size_t i=0;i<m;i++){ array<int,5> a{c[i],0,0,0,0}; for(int l=0;l<4;l++) a[l+1]=A.R[i][l]<0?-1:c[A.R[i][l]]; nn[i]=id.emplace(a,(int)id.size()).first->second; } c.swap(nn); if(id.size()==k) break; k=id.size(); } Auto B; B.R.resize(k); vector<int> o(k,-1); vector<int> q; o[c[0]]=0; q.push_back(0); vector<int> rep(k,-1); for(size_t i=0;i<m;i++) rep[c[i]]=i; vector<int> cl{c[0]}; for(size_t a=0;a<cl.size();a++) for(int l=0;l<4;l++){ int y=A.R[rep[cl[a]]][l]; if(y<0){ B.R[a][l]=-1; continue; } int t=c[y]; if(o[t]<0){ o[t]=cl.size(); cl.push_back(t); } B.R[a][l]=o[t]; } B.R.resize(cl.size()); A=B; } 
    { vector<St> Q; vector<uint32_t> tab(1<<22,0),from; size_t mask=tab.size()-1,hh=0,first=0; if(given){ ifstream h(given); int m; h>>m; A.R.assign(m,{}); for(auto&x:A.R) for(int&y:x) h>>y; } uint64_t top=1ull<<(2*(n-1));
      auto ins=[&](const St&k,uint32_t fr){ size_t h=hs(k)&mask; while(tab[h]){ if(Q[tab[h]-1]==k) return; h=(h+1)&mask; } Q.push_back(k); from.push_back(fr); tab[h]=Q.size(); if(Q.size()*2>mask){ tab.assign(tab.size()*2,0); mask=tab.size()-1; for(size_t y=0;y<Q.size();y++){ size_t g=hs(Q[y])&mask; while(tab[g]) g=(g+1)&mask; tab[g]=y+1; } } };
      auto emit=[&](St k,int ph,uint32_t fr){ if(k.o<4){ int d=((ph-k.o)%4+4)%4; uint64_t w=(uint64_t)k.h*4+d; if(w>=(uint64_t)4*top){ string t; for(int z=n-1;z>=0;z--) t+=char('0'+(w>>(2*z)&3)); F.insert(t); w=top|(w&(top-1)); } k.h=w; } k.o=ph; ins(k,fr); };
      for(uint32_t x:g->starts) ins(St{x,0,1,4,4},UINT32_MAX);
      size_t a=0; while(a<Q.size()&&Q.size()<cap&&F.size()<200000){ size_t b=min(Q.size(),a+400000); g->e.resize(g->S.size(),E2{}); vector<uint32_t> nd; for(size_t z=a;z<b;z++) if(!g->e[Q[z].i].done){ g->e[Q[z].i].done=1; nd.push_back(Q[z].i); } g->need(nd);
        for(;a<b;a++){ St k=Q[a]; const E2 x=g->e[k.i]; int side=g->S.side(k.i); bool emp=g->S.cells(k.i).empty();
          if(emp){ static thread_local string none; uint32_t other=g->get(none,1-side); if(other>=g->e.size()) g->e.resize(g->S.size(),E2{});
            if(side==1){ St y=k; y.i=other; ins(y,a); } else for(int now=0;now<4;now++){ St y=k; if(k.q<4){ int t=A.R[k.j][((now-k.q)%4+4)%4]; if(t<0) continue; y.j=t; } y.q=now; y.i=other; emit(y,now,a); } continue; }
          for(int z=0;z<(side?1:2);z++){ St y=k; if(!side){ int now=(x.idx[z]+1)%4; if(k.q<4){ int t=A.R[k.j][((now-k.q)%4+4)%4]; if(t<0) continue; y.j=t; } y.q=now; } int t=x.nx[z]; if(t==-2){ if(!hh++) first=a; hl.push_back(a); continue; } for(int p=0;p<x.np[z];p++){ uint32_t w=g->PC[x.pc[z]+p]; if(g->start(w)) ins(St{w,0,1,4,4},UINT32_MAX); } if(t<0) continue; if(x.np[z]){ y.j=0; y.q=4; } y.i=t; int dx=x.dx[z];
            bool out=g->S.side(t)==1; int ph=x.ph[z]; if(y.q<4) y.q=(y.q+dx)%4; if(y.o<4) y.o=(y.o+dx)%4; if(out) emit(y,(ph+dx)%4,a); else ins(y,a); } } }
      size_t lm=0; for(auto l:g->S.len) lm=max(lm,(size_t)l/2);
      if(hh){ map<uint32_t,size_t> hs_; for(size_t y=0;y<hl.size();y++){ uint32_t z=hl[y]; int k=0; while(from[z]!=UINT32_MAX) z=from[z],k++; hs_[Q[z].i]++; } printf("halting starts %zu\n",hs_.size()); int k=0; for(auto&w:hs_) if(k++<12){ string o=g->S.cells(w.first); for(char&x:o) x+=48; printf("   %s %zu\n",o.c_str(),w.second); } }
      printf("stage %d %s round %d: words %zu -> %zu, automaton %zu, configurations %zu (longest %zu), starts %zu, states %zu%s, trouble %zu, too long %zu, halting arrivals %zu (%ld s)\n",stage,gr?"groups":"units",round,before,F.size(),A.R.size(),g->S.size(),lm,g->starts.size(),Q.size(),a==Q.size()?"":" (NOT complete)",g->tr,g->lng,hh,(long)(time(0)-t0)); fflush(stdout);
      if(hh){ vector<size_t> p; for(uint32_t y=first;y!=UINT32_MAX;y=from[y]) p.push_back(y); printf("  halting path %zu steps, start ",p.size()); string o=g->S.cells(Q[p.back()].i); for(char&x:o) x+=48; printf("%s\n",o.c_str()); }
      if(a<Q.size()) return 1; }
    if(given) return 0;
    if(gr){ gr=false; continue; }
    if(F.size()==before&&g->starts.size()==sb){ printf("STAGE %d CLOSED: %zu words of length %d, automaton %zu\n",stage,F.size(),n,A.R.size()); fflush(stdout); ofstream o(string(v[6])+to_string(stage)+".txt"); o<<A.R.size()<<"\n"; for(auto&r:A.R) o<<r[0]<<" "<<r[1]<<" "<<r[2]<<" "<<r[3]<<"\n"; if(stage==K) return 0; stage++; gr=true; } } }
