// blkctl: least closed set of abstract configurations over "run-block n-gram" side languages.
// usage: blkctl K NB T SEEDSTEP [MAXCFG] [TL NBL]
// A configuration is (state, exact window of 2K+1 cells, sL, sR). A side state is: the last NB blocks of the side read from its far
// end towards the head, plus the unfinished token. Tokens: left side 110->b, 10->a, else the single bit; right side the same words
// read backwards. A block is a maximal run of equal tokens with its length capped at T. Leading blank cells are skipped.
// Push (a cell leaves the window into a side) is the deterministic automaton step. Pop (a cell enters the window from a side state s)
// ranges over all (s', c) with step(s', c) = s that were produced by some push so far; when a new such pair appears later, every
// configuration that popped from s is revisited. The set is seeded with the real configuration after SEEDSTEP steps from blank tape.
// If the search ends without reaching A on 1, the set is closed under the machine's steps and has no halting member.
#include <bits/stdc++.h>
using namespace std;
int Wr[6][2]={{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}}, Mv[6][2]={{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}}, Sn[6][2]={{1,-1},{2,3},{1,4},{1,2},{3,5},{3,0}};
int K,NB,T;
struct Side { bool left; unordered_map<string,int> id; vector<string> name; vector<array<int,2>> d; vector<vector<pair<int,int>>> pre; int nb,cap;
  int intern(const string&s){ auto it=id.find(s); if(it!=id.end()) return it->second; int n=name.size(); id[s]=n; name.push_back(s); d.push_back({-1,-1}); pre.push_back({}); return n; }
  void emit(string&s,char tk){ size_t n=s.size(); if(n>1&&s[n-2]==tk){ if(s[n-1]<cap) s[n-1]++; } else { s+=tk; s+=(char)1; if((int)(s.size()-1)/2>nb) s.erase(1,2); } }
  string nextc(const string&s0,int c){ string s=s0; char&p=s[0];
    if(left){ if(p==0){ if(c==0){ if(s.size()>1) emit(s,'0'); } else p=1; } else if(p==1){ if(c==0){ p=0; emit(s,'a'); } else p=2; } else { if(c==0){ p=0; emit(s,'b'); } else emit(s,'1'); } }
    else { if(p==0){ if(c==1) emit(s,'1'); else { if(s.size()>1) p=1; } } else if(p==1){ if(c==0) emit(s,'0'); else p=2; } else { if(c==1){ p=0; emit(s,'b'); } else { p=1; emit(s,'a'); } } }
    return s; }
  // returns target; sets fresh if the transition is new
  int step(int st,int c,bool&fresh){ fresh=false; if(d[st][c]<0){ int x=intern(nextc(name[st],c)); d[st][c]=x; pre[x].push_back({st,c}); fresh=true; } return d[st][c]; }
  string show(int s){ string o; const string&x=name[s]; for(size_t i=1;i<x.size();i+=2){ o+=x[i]; o+=to_string((int)x[i+1]); if(x[i+1]==cap&&(x[i]=='a'||x[i]=='b'||x[i]=='0'||x[i]=='1')) o+='+'; o+=' '; } o+="|p"+to_string((int)x[0]); return o; } };
struct Cfg { uint8_t q; uint64_t win; int32_t sl, sr; };
struct Key { uint64_t a, b; bool operator==(const Key &o) const { return a == o.a && b == o.b; } };
struct KH { size_t operator()(const Key &k) const { return k.a * 0x9E3779B97F4A7C15ULL ^ (k.b * 0xC2B2AE3D27D4EB4FULL + (k.b >> 29)); } };
static Key key(const Cfg &c) { return Key{c.win, ((uint64_t)c.q << 56) | ((uint64_t)(uint32_t)c.sl << 28) | (uint32_t)c.sr}; }
static Cfg unkey(const Key &k) { return Cfg{(uint8_t)(k.b >> 56), k.a, (int32_t)((k.b >> 28) & 0xfffffff), (int32_t)(k.b & 0xfffffff)}; }
struct Wait { uint8_t ns; uint64_t w; int32_t other; Key from; };
int main(int argc,char**argv){ K=atoi(argv[1]); NB=atoi(argv[2]); T=atoi(argv[3]); long long seed=atoll(argv[4]); long long maxcfg=argc>5?atoll(argv[5]):50000000;
  int W=2*K+1; Side L,R; L.left=true; R.left=false; L.nb=R.nb=NB; L.cap=R.cap=T; if(argc>7){ L.cap=atoi(argv[6]); L.nb=atoi(argv[7]); }
  string z(1,(char)0); L.intern(z); R.intern(z); bool fr;
  Cfg c0; { int SZ=1<<23; vector<uint8_t> t(SZ,0); long long h=SZ/2,lo=h,hi=h; int q=0;
    for(long long i=0;i<seed;i++){ int y=t[h]; t[h]=Wr[q][y]; int m=Mv[q][y]; q=Sn[q][y]; h+=m; if(h<lo)lo=h; if(h>hi)hi=h; }
    int sl=0; for(long long x=lo-2;x<h-K;x++) sl=L.step(sl,t[x],fr); int sr=0; for(long long x=hi+2;x>h+K;x--) sr=R.step(sr,t[x],fr);
    uint64_t w=0; for(int j=0;j<W;j++) w|=(uint64_t)t[h-K+j]<<j; c0=Cfg{(uint8_t)q,w,sl,sr}; }
  unordered_map<Key,Key,KH> par; const Key NONE{~0ULL,~0ULL}; deque<Cfg> Q; par[key(c0)]=NONE; Q.push_back(c0);
  vector<vector<Wait>> waitL, waitR; // configs that popped from a left / right state
  auto add=[&](const Cfg&n,const Key&from){ Key k=key(n); if(!par.count(k)){ par[k]=from; Q.push_back(n); } };
  auto report=[&](Key k,const char*what){ printf("%s\n",what); vector<Key> path; while(!(k==NONE)&&path.size()<60){ path.push_back(k); k=par[k]; }
    for(int i=(int)path.size()-1;i>=0;i--){ Cfg x=unkey(path[i]); printf("  %c  L[%s]  ",'A'+x.q,L.show(x.sl).c_str()); for(int j=0;j<W;j++){ if(j==K)putchar('<'); putchar('0'+((x.win>>j)&1)); if(j==K)putchar('>'); } printf("  R[%s]\n",R.show(x.sr).c_str()); } };
  long long it=0;
  while(!Q.empty()){ Cfg c=Q.front(); Q.pop_front(); Key kc=key(c); if(++it%2000000==0) fprintf(stderr,"configs %zu queue %zu left %zu right %zu\n",par.size(),Q.size(),L.name.size(),R.name.size());
    if((long long)par.size()>maxcfg){ printf("LIMIT %zu configurations (left states %zu, right states %zu)\n",par.size(),L.name.size(),R.name.size()); return 3; }
    int y=(c.win>>K)&1; int ns=Sn[c.q][y]; if(ns<0){ report(kc,"HALT reachable in the abstraction"); printf("configs %zu, left states %zu, right states %zu\n",par.size(),L.name.size(),R.name.size()); return 1; }
    uint64_t w=(c.win&~(1ULL<<K))|((uint64_t)Wr[c.q][y]<<K);
    if(Mv[c.q][y]>0){ int from=c.sl; int a=L.step(from,w&1,fr);
      if(fr){ if((int)waitL.size()<=a) waitL.resize(a+1); for(auto&wt:waitL[a]) add(Cfg{wt.ns,wt.w|(uint64_t)(w&1),from,wt.other},wt.from); }
      if((int)waitR.size()<=c.sr) waitR.resize(c.sr+1); waitR[c.sr].push_back(Wait{(uint8_t)ns,w>>1,a,kc});
      for(auto [st,cc]:R.pre[c.sr]) add(Cfg{(uint8_t)ns,(w>>1)|((uint64_t)cc<<(W-1)),a,st},kc);
      if(c.sr==0) add(Cfg{(uint8_t)ns,(w>>1),a,0},kc); }
    else { int from=c.sr; int cell=(w>>(W-1))&1; int a=R.step(from,cell,fr);
      if(fr){ if((int)waitR.size()<=a) waitR.resize(a+1); for(auto&wt:waitR[a]) add(Cfg{wt.ns,wt.w|((uint64_t)cell<<(W-1)),wt.other,from},wt.from); }
      if((int)waitL.size()<=c.sl) waitL.resize(c.sl+1); uint64_t wb=(w<<1)&((1ULL<<W)-1); waitL[c.sl].push_back(Wait{(uint8_t)ns,wb,a,kc});
      for(auto [st,cc]:L.pre[c.sl]) add(Cfg{(uint8_t)ns,wb|(uint64_t)cc,st,a},kc);
      if(c.sl==0) add(Cfg{(uint8_t)ns,wb,0,a},kc); }
  }
  printf("CLOSED: %zu configurations, left states %zu, right states %zu, no halt\nresult NONHALT\n",par.size(),L.name.size(),R.name.size()); return 0; }
