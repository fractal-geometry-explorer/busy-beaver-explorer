// tokcps: n-gram closed position set over run-length tokens.
// usage: tokcps MACHINE K T WMIN WMAX [MAXCFG] [-v]
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <map>
#include <deque>
#include <algorithm>
using namespace std;
static int NS[6][2],WR[6][2],MV[6][2];
static vector<string> WORDS={"0","1","10","01","1101010","0011001"}; // id 6 = BLANK
static const int BLANK=6;
static int K,T,WMIN,WMAX; static int CAP01=6; static inline int capw(int w){return w<=1?CAP01:T;}
struct Tok{ unsigned char w,c; bool operator==(const Tok&o)const{return w==o.w&&c==o.c;} };
typedef vector<Tok> Side; // index 0 = nearest the head
struct Cfg{ unsigned char q; string win; int h; Side L,R; };
static string key(const Cfg&c){ string s; s.push_back(c.q); s.push_back((char)c.h); s+=c.win; s.push_back('|'); for(auto&t:c.L){s.push_back(t.w);s.push_back(t.c);} s.push_back('|'); for(auto&t:c.R){s.push_back(t.w);s.push_back(t.c);} return s; }
static string skey(const Side&s,int n){ string r; for(int i=0;i<n;i++){r.push_back(s[i].w);r.push_back(s[i].c);} return r; }
// grams per side (0 = left, 1 = right): prefix (k-1 tokens, positions 0..k-2 counted from nearest... ) 
// A gram is the full side of k tokens. Lookup when nearest token removed: new side = old[1..k-1] + X; prefix key = old[1..k-1].
// So we index grams by their first k-1 tokens (nearest first) and store the k-th token.
static unordered_map<string, vector<Tok>> grams[2];
static unordered_set<string> gramset[2];
static unordered_map<string, vector<Cfg>> waiters[2];
static unordered_set<string> seen; static deque<Cfg> Q; static long long maxcfg;
static unordered_map<string,string> parent; static bool verbose=false;
static string curparent;
static void add(const Cfg&c){ string k=key(c); if(seen.insert(k).second){ Q.push_back(c); if(verbose) parent[k]=curparent; } }
static void record(int side,const Side&s){
  string full=skey(s,K); if(!gramset[side].insert(full).second) return;
  string pre=skey(s,K-1); Tok last=s[K-1]; grams[side][pre].push_back(last);
  auto it=waiters[side].find(pre); if(it!=waiters[side].end()){ for(auto c:it->second){ Side&S= side?c.R:c.L; S.push_back(last); add(c);} }
}
static void need(int side,Cfg c){ // side has K-1 tokens; glue
  Side&S= side?c.R:c.L; string pre=skey(S,K-1);
  waiters[side][pre].push_back(c);
  auto it=grams[side].find(pre); if(it!=grams[side].end()){ vector<Tok> v=it->second; for(auto t:v){ Cfg d=c; (side?d.R:d.L).push_back(t); add(d);} }
}
// push word id w onto side s (nearest)
static void pushtok(int side,Side&s,int w){
  if(s[0].w==w && w!=BLANK){ if(s[0].c<capw(w)) s[0].c++; }
  else if(s[0].w==BLANK && w==0){ /* absorbed */ return; }
  else { s.insert(s.begin(),Tok{(unsigned char)w,1}); if((int)s.size()>K) s.pop_back(); }
  record(side,s);
}
static int haltfound=0; static string haltkey;
static void process(Cfg c){
  curparent=key(c);
  for(long long it=0;it<1000000;it++){
    // normalise window: pushes
    while(c.h>WMAX){ // push from left end of window
      int best=-1,bl=0; int room=c.h-WMIN;
      for(int w=5;w>=0;w--){ int l=WORDS[w].size(); if(l<=room && c.win.compare(0,l,WORDS[w])==0 && l>bl){best=w;bl=l;} }
      pushtok(0,c.L,best); c.win.erase(0,bl); c.h-=bl;
    }
    while((int)c.win.size()-1-c.h>WMAX){
      int best=-1,bl=0; int room=(int)c.win.size()-1-c.h-WMIN; int n=c.win.size();
      for(int w=5;w>=0;w--){ int l=WORDS[w].size(); if(l<=room && c.win.compare(n-l,l,WORDS[w])==0 && l>bl){best=w;bl=l;} }
      pushtok(1,c.R,best); c.win.erase(n-bl,bl);
    }
    if(c.h<0||c.h>=(int)c.win.size()){
      int side = c.h<0?0:1; Side&S= side?c.R:c.L; Tok t=S[0];
      string cells = t.w==BLANK? string("0") : WORDS[t.w];
      vector<Cfg> outs;
      auto emit=[&](Cfg d){
        if(side==0){ d.win=cells+d.win; d.h+=cells.size(); } else { d.win=d.win+cells; }
        outs.push_back(d);
      };
      if(t.w==BLANK){ emit(c); }
      else if(t.c==1){ Cfg d=c; Side&D= side?d.R:d.L; D.erase(D.begin()); 
        if(D.back().w==BLANK){ D.push_back(Tok{BLANK,1}); emit(d);} else { // need glue: do window insert first then glue
          if(side==0){ d.win=cells+d.win; d.h+=cells.size(); } else { d.win=d.win+cells; }
          need(side,d); return; } }
      else if(t.c<capw(t.w)){ Cfg d=c; Side&D= side?d.R:d.L; D[0].c--; record(side,D); emit(d); }
      else { Cfg d=c; Side&D= side?d.R:d.L; record(side,D); emit(d); Cfg e=c; Side&E= side?e.R:e.L; E[0].c=capw(t.w)-1; record(side,E); emit(e); }
      for(auto&d:outs) add(d);
      return;
    }
    int y=c.win[c.h]-'0'; int q=c.q;
    if(NS[q][y]<0){ haltfound=1; haltkey=key(c); return; }
    c.win[c.h]='0'+WR[q][y]; c.h+=MV[q][y]; c.q=NS[q][y];
  }
  fprintf(stderr,"long run in window\n"); add(c);
}

static unordered_set<string> realkeys;
struct RT{ int w; long c; };
static void realrun(long long N){
  // exact tracker
  vector<RT> L{{BLANK,1}}, R{{BLANK,1}}; string win="0"; int h=0; int q=0;
  auto abskey=[&](){ Cfg c; c.q=q; c.win=win; c.h=h; for(int i=0;i<K;i++){ RT t = i<(int)L.size()? L[i] : RT{BLANK,1}; if(i<(int)L.size()) t=L[i]; else t=RT{BLANK,1}; c.L.push_back(Tok{(unsigned char)t.w,(unsigned char)(t.w==BLANK?1:min<long>(t.c,capw(t.w)))}); }
     for(int i=0;i<K;i++){ RT t = i<(int)R.size()? R[i] : RT{BLANK,1}; c.R.push_back(Tok{(unsigned char)t.w,(unsigned char)(t.w==BLANK?1:min<long>(t.c,capw(t.w)))}); }
     // pad after BLANK with BLANK
     for(int i=1;i<K;i++){ if(c.L[i-1].w==BLANK) c.L[i]=Tok{BLANK,1}; if(c.R[i-1].w==BLANK) c.R[i]=Tok{BLANK,1}; }
     return key(c); };
  auto push=[&](vector<RT>&S,int w){ if(S[0].w==w&&w!=BLANK) S[0].c++; else if(S[0].w==BLANK&&w==0) return; else S.insert(S.begin(),RT{w,1}); };
  for(long long i=0;i<N;i++){
    while(h>WMAX){ int best=-1,bl=0; int room=h-WMIN; for(int w=5;w>=0;w--){ int l=WORDS[w].size(); if(l<=room && win.compare(0,l,WORDS[w])==0 && l>bl){best=w;bl=l;} } push(L,best); win.erase(0,bl); h-=bl; }
    while((int)win.size()-1-h>WMAX){ int best=-1,bl=0; int room=(int)win.size()-1-h-WMIN; int n=win.size(); for(int w=5;w>=0;w--){ int l=WORDS[w].size(); if(l<=room && win.compare(n-l,l,WORDS[w])==0 && l>bl){best=w;bl=l;} } push(R,best); win.erase(n-bl,bl); }
    if(h<0||h>=(int)win.size()){ int side=h<0?0:1; vector<RT>&S= side?R:L; string cells = S[0].w==BLANK? string("0"):WORDS[S[0].w];
      if(S[0].w!=BLANK){ if(--S[0].c==0) S.erase(S.begin()); }
      if(side==0){ win=cells+win; h+=cells.size(); } else win=win+cells;
      realkeys.insert(abskey()); }
    int y=win[h]-'0'; if(NS[q][y]<0){ printf("real halts\n"); return; }
    win[h]='0'+WR[q][y]; h+=MV[q][y]; q=NS[q][y];
  }
}

int main(int argc,char**argv){
  const char*m=argv[1]; K=atoi(argv[2]); T=atoi(argv[3]); WMIN=atoi(argv[4]); WMAX=atoi(argv[5]); maxcfg=argc>6?atoll(argv[6]):20000000;
  if(argc>7) verbose=true; if(getenv("CAP01")) CAP01=atoi(getenv("CAP01"));
  for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=m+q*7+y*3; if(p[2]=='-'){NS[q][y]=-1;continue;} WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
  long long RN= getenv("REALN")? atoll(getenv("REALN")):0; if(RN) { realrun(RN); fprintf(stderr,"real keys %zu\n",realkeys.size()); }
  Cfg c0; c0.q=0; c0.win="0"; c0.h=0; c0.L=Side(K,Tok{BLANK,1}); c0.R=Side(K,Tok{BLANK,1});
  record(0,c0.L); record(1,c0.R); add(c0);
  long long n=0;
  while(!Q.empty()){ Cfg c=Q.front(); Q.pop_front(); process(c); n++; if(haltfound) break; if((long long)seen.size()>maxcfg){ printf("result LIMIT configs %zu\n",seen.size()); return 3; } }
  if(haltfound){ printf("result UNKNOWN configs %zu processed %lld\n",seen.size(),n);
    if(verbose){ string k=haltkey; for(int i=0;i<200&&k.size();i++){ // print
        const char*p=k.c_str(); printf("%c h=%d ", 'A'+p[0], (int)p[1]); size_t j=2; while(k[j]!='|')putchar(k[j++]); j++; printf("  L:"); while(k[j]!='|'){ int w=k[j],c=k[j+1]; printf(" %s^%d", w==BLANK?"B":WORDS[w].c_str(), c); j+=2;} j++; printf("  R:"); while(j<k.size()){int w=k[j],c=k[j+1]; printf(" %s^%d", w==BLANK?"B":WORDS[w].c_str(), c); j+=2;} printf("  %s\n", realkeys.count(k)?"real":"UNREAL"); auto it=parent.find(k); if(it==parent.end())break; k=it->second; } }
    return 1; }
  printf("result NONHALT configs %zu grams %zu %zu\n",seen.size(),gramset[0].size(),gramset[1].size());
}
