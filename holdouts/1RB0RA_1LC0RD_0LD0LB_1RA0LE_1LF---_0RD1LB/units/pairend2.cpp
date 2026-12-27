// A row of units with the rhythms R, then a group of MA units that may collide in every way, then the right end, all followed
// exactly: the pair and the right end together (twenty-eighth pass).  Head on the left of all at the start.  The right end is a
// shape as in rightend.cpp (blank on its right), kept whole: nothing is split off, and shapes longer than MAXLEN are not followed.
// usage: pairend2 unitsA.txt MA right_ends.txt MAXLEN R.txt CAP [path.txt [BETWEEN [CUT SEEDS.txt [KEEP.txt]]]]
// CUT: a unit of unitsA CUT or more cells ahead is split off as in rightend.cpp; the search stops there and writes the shape
// that is left to SEEDS.txt (to go on with rightend.cpp and the rhythms of a row with one colliding pair).   (BETWEEN 1: one unit of unitsA, 28 to 31
// alternating cells ahead of the right end, is part of it at the start)
// build: g++ -O3 -march=native -fopenmp -o pairend2 pairend2.cpp
#include "groupvisits.h"
static thread_local vector<u8> T;
static size_t LM=140;
static Out visitE(const string&c,int idx){                    // as visitEnd in rightend.cpp
  const int P=400,n=c.size(),Z=P+n+4000; T.assign(Z,0); for(int i=0;i<n;i++) T[P+i]=c[i]; for(int x=P-1;x>=0;x--) T[x]=1-T[x+1];
  int p=P-1,s=PS[idx],mn=P-1; for(int x=0;x<p;x++) T[x]^=1; long steps=0; Out o; o.ph=0;
  while(true){ int b=T[p]; if(p<=mn-1&&((s==2&&b==1)||(s==1&&b==0))) break; int w=N_[s][b]; if(w<0){ o.kind=0; return o; }
    T[p]=W_[s][b]; mn=min(mn,p); p+=M_[s][b]; s=w; if(p<3||p>Z-3||++steps>20000000){ o.kind=2; return o; } }
  for(int x=0;x<=p;x++) T[x]^=1;
  int f=1,l=Z-1; while(T[f]!=T[f+1]) f++; while(l>0&&!T[l]) l--;
  o.kind=1; o.side=0; o.dx=(((f-P)%4)+4)%4; o.raw=string((char*)&T[f],(char*)&T[l]+1)+string(1,0); o.cells=o.raw; if(o.cells.size()>LM) o.kind=2; return o; }
struct GroupE: Group{                                          // the right end: visits from the left only
  int CUT=0; set<string> ord,keep; set<string> seeds; size_t splits=0;     // CUT > 0: a unit CUT or more cells ahead is split off (as in rightend.cpp)
  void need(vector<uint32_t>&nd){ vector<E2> rr(nd.size()); vector<string> out[2]; out[0].resize(nd.size()); out[1].resize(nd.size()); vector<int> kd[2]; kd[0].assign(nd.size(),-1); kd[1].assign(nd.size(),-1);
    #pragma omp parallel for schedule(dynamic,300)
    for(size_t z=0;z<nd.size();z++){ string a=S.cells(nd[z]); E2&r=rr[z]; r.nx[0]=r.nx[1]=-1; r.idx[0]=r.idx[1]=r.dx[0]=r.dx[1]=r.ph[0]=r.ph[1]=0; r.eps=0; r.ne=0;
      if(a.empty()) continue; int h=1-a[0]; for(int q=0;q<2;q++){ int k=h?2*q:2*q+1; Out o=visitE(a,k); r.idx[q]=k; kd[q][z]=o.kind; if(o.kind==1){ r.dx[q]=o.dx; out[q][z]=o.cells;
          if(CUT){ const string&w=o.cells; for(size_t b=0;b<w.size();){ size_t y=b; while(y+1<w.size()&&w[y+1]!=w[y]) y++;
              if((int)(y-b+1)>=CUT&&b&&ord.count(w.substr(0,b+1))&&!keep.count(w.substr(y))){ kd[q][z]=3; out[q][z]=w.substr(y); break; } b=y+1; } } } } }
    for(size_t z=0;z<nd.size();z++){ E2 r=rr[z]; for(int q=0;q<2;q++){ if(kd[q][z]==0) r.nx[q]=-2; else if(kd[q][z]==2){ r.nx[q]=-3; tr++; } else if(kd[q][z]==1) r.nx[q]=get(out[q][z],0); else if(kd[q][z]==3){ r.nx[q]=-4; splits++; seeds.insert(out[q][z]); } }
      r.eps=EP.size(); r.ne=0; r.done=1; e[nd[z]]=r; } } };
int main(int c,char**v){ if(c<7) return 1;
  auto rd=[&](const char*f){ ifstream g(f); vector<pair<string,int>> U; string s; int sd; while(g>>s>>sd){ for(char&x:s) x-='0'; U.push_back({s,sd}); } return U; };
  Group A; GroupE B; A.M=atoi(v[2]); B.M=1; A.only=B.only=0; A.init(rd(v[1])); LM=atoi(v[4]);
  int between=c>8?atoi(v[8]):0; if(c>9) B.CUT=atoi(v[9]);
  if(c>11){ ifstream g(v[11]); string s; while(g>>s){ for(char&x:s) x-='0'; B.keep.insert(s); } }
  for(auto&u:rd(v[1])) if(u.second==0) B.ord.insert(u.first); vector<pair<string,int>> UA=rd(v[1]);
  { ifstream g(v[3]); string s; while(g>>s){ for(char&x:s) x-='0'; while(s.size()&&!s.back()) s.pop_back(); s+=string(1,0); size_t i=0; while(i+1<s.size()&&s[i]!=s[i+1]) i++; s=s.substr(i);
      if(!between){ B.starts.push_back(B.get(s,0)); continue; }
      for(auto&u:UA) if(u.second==0) for(int gp=28;gp<32;gp++){ string b=u.first; for(int q=0;q<gp;q++) b.push_back(1-b.back()); if(b.back()==s[0]) continue; B.starts.push_back(B.get(b+s,0)); } } } ifstream r(v[5]); int n; r>>n; vector<array<int,4>> R(n); for(auto&a:R) for(int&x:a) r>>x; size_t cap=atof(v[6]);
  uint32_t em[2]={A.get("",0),A.get("",1)}, bm[2]={B.get("",0),B.get("",1)};
  typedef uint64_t u; auto enc=[](u a,u b,u j,u q,u o,u p){ return a<<43|b<<18|j<<9|q<<6|o<<3|p; }; // a 21, b 25, j 9
  vector<u> Q; vector<uint32_t> from,tab(1<<26,0); size_t mask=tab.size()-1; const bool keep=c>7&&strcmp(v[7],"-"); Q.reserve(cap+1000); if(keep) from.reserve(cap+1000); auto hs=[&](u k){ k*=0x9E3779B97F4A7C15ULL; return (k^k>>29)&mask; };
  auto ins=[&](u k,uint32_t f){ size_t h=hs(k); while(tab[h]){ if(Q[tab[h]-1]==k) return; h=(h+1)&mask; } Q.push_back(k); if(keep) from.push_back(f); tab[h]=Q.size(); if(Q.size()*20>mask*17){ size_t m=tab.size()*2; vector<uint32_t>().swap(tab); tab.assign(m,0); mask=m-1; for(size_t y=0;y<Q.size();y++){ size_t g=hs(Q[y]); while(tab[g]) g=(g+1)&mask; tab[g]=y+1; } } };
  for(u a:A.starts) for(u b:B.starts) ins(enc(a,b,0,4,4,4),UINT32_MAX);
  size_t a=0,hh=0,first=0,hA=0; auto t0=time(0); size_t say=20000000;
  auto prep=[&](auto&G,vector<uint32_t>&w){ G.e.resize(G.S.size(),E2{{0,0},{0,0},{0,0},{0,0},0,0,0}); vector<uint32_t> nd; for(uint32_t i:w) if(!G.e[i].done){ G.e[i].done=1; nd.push_back(i); } G.need(nd); G.e.resize(G.S.size(),E2{{0,0},{0,0},{0,0},{0,0},0,0,0}); };
  printf("starts %zu\n",Q.size());
  while(a<Q.size()&&Q.size()<cap&&!hh){ size_t b=min(Q.size(),a+400000); vector<uint32_t> wa,wb; for(size_t z=a;z<b;z++){ wa.push_back(Q[z]>>43); wb.push_back(Q[z]>>18&0x1ffffff); } prep(A,wa); prep(B,wb); if(A.S.size()>>21||B.S.size()>>25){ puts("table full"); break; }
    for(;a<b&&!hh;a++){ u k=Q[a]; uint32_t i=k>>43,g=k>>18&0x1ffffff; int j=k>>9&511,q=k>>6&7,o=k>>3&7,p=k&7; const E2 x=A.e[i],y=B.e[g]; int sa=A.S.side(i),sb=B.S.side(g);
      for(int z=0;z<x.ne;z++) ins(enc(A.EP[x.eps+z],g,j,q,o,p),a); for(int z=0;z<y.ne;z++) ins(enc(i,B.EP[y.eps+z],j,q,o,p),a);
      if(sb==1){ if(g==bm[1]) continue; int t=y.nx[0]; if(t==-2){ hh++; first=a; } else if(t>=0) ins(enc(i,t,j,q,o,p<4?(p+y.dx[0])%4:4),a); continue; }
      if(g==bm[0]) continue;
      auto give=[&](uint32_t i2,int j2,int q2,int o2,int ph,int l){ // the pair sends the head out with phase ph (new frame), l letter or -1
        for(int z=0;z<2;z++){ int now=(y.idx[z]+1)%4; if(l>=0&&p<4&&((now-p)%4+4)%4!=l) continue; int t=y.nx[z]; if(t==-2){ if(!hh++) first=a; } else if(t>=0) ins(enc(i2,t,j2,q2,ph,(now+y.dx[z])%4),a); } };
      if(i==em[1]){ ins(enc(em[0],g,j,q,o,p),a); continue; }
      if(i==em[0]){ for(int now=0;now<4;now++){ int j2=j; if(q<4){ j2=R[j][((now-q)%4+4)%4]; if(j2<0) continue; } give(em[1],j2,now,o,now,o<4?((now-o)%4+4)%4:-1); } continue; }
      for(int z=0;z<(sa?1:2);z++){ int j2=j,q2=q; if(!sa){ int now=(x.idx[z]+1)%4; if(q<4){ j2=R[j][((now-q)%4+4)%4]; if(j2<0) continue; } q2=now; } int t=x.nx[z]; if(t==-2){ hA++; continue; } if(t<0) continue; int dx=x.dx[z]; if(q2<4) q2=(q2+dx)%4;
        if(A.S.side(t)==1){ int ph=x.ph[z],l=o<4?((ph-o)%4+4)%4:-1; give(t,j2,q2,0,(ph+dx)%4,l); } else ins(enc(t,g,j2,q2,o<4?(o+dx)%4:4,p),a); } }
    if(a>say){ fprintf(stderr,"%zu of %zu, configurations %zu and %zu, %ld s\n",a,Q.size(),A.S.size(),B.S.size(),(long)(time(0)-t0)); say+=40000000; } }
  printf("group of %d, then the right end (up to %zu cells, longer: %zu): configurations %zu and %zu, states %zu%s, halts in the first %zu, in the second %zu (%ld s)\n",A.M,LM,B.tr,A.S.size(),B.S.size(),Q.size(),a==Q.size()&&!hh?" (complete)":" (NOT complete)",hA,hh,(long)(time(0)-t0));
  if(c>10){ FILE*f=fopen(v[10],"w"); for(auto x:B.seeds){ for(char&z:x) z+=48; fprintf(f,"%s\n",x.c_str()); } fclose(f); printf("split off: %zu times, %zu shapes left after it (written to %s)\n",B.splits,B.seeds.size(),v[10]); }
  if(hh&&!keep){ puts("halt found; give path.txt to see the way"); return 0; }
  if(hh){ vector<uint32_t> p; for(uint32_t y=first;y!=UINT32_MAX;y=from[y]) p.push_back(y); u k=Q[p.back()]; string x=A.S.cells(k>>43),y=B.S.cells(k>>18&0x1ffffff); for(char&z:x) z+=48; for(char&z:y) z+=48; printf("path %zu, start %s  |  %s\n",p.size(),x.c_str(),y.c_str()); if(c<8||!strcmp(v[7],"-")) return 0; FILE*f=fopen(v[7],"w"); for(size_t z=p.size();z-->0;){ k=Q[p[z]]; string x=A.S.cells(k>>43),y=B.S.cells(k>>18&0x1ffffff); for(char&z:x) z+=48; for(char&z:y) z+=48; fprintf(f,"%s %d | %s %d j%d q%d o%d p%d\n",x.c_str(),A.S.side(k>>43),y.c_str(),B.S.side(k>>18&0x1ffffff),(int)(k>>9&511),(int)(k>>6&7),(int)(k>>3&7),(int)(k&7)); } } }
