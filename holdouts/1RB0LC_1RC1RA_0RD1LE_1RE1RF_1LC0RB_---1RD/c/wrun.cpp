// wrun MACHINE MAXRECORDS [--tape] [--every N] [--extrema] [--rules]
// Exact run-length simulator with runs of arbitrary words. The tape is two stacks of items (word, count); single
// cells are one-letter words. When the head faces a run (w, n) it tries a chain step: simulate one copy of w alone;
// if the head leaves it on the far side in the state it entered with, all n copies are crossed at once. Otherwise one
// cell is taken (which rotates the word of the run), so a run is entered at whatever alignment closes.
// Cells left behind are folded back into runs (a copy of the word next to its run is absorbed; three copies of a
// word of period <= MAXP among single cells start a run).
// Prints, every N-th new right end ("record"): record, step, the top run behind the head; with --extrema instead
// (--rules: the chain rules used, with how often and over how many copies; --tape: the final tape)
// the maxima and minima of the wedge (the run of a 4-letter word at the right end): record, step, copies.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <unordered_map>
#include <map>
#include <algorithm>
using namespace std;
typedef unsigned long long u64; typedef __int128 i128;
int wr[6][2],mv[6][2],nx[6][2];
vector<string> W; unordered_map<string,int> Wid;
int wid(const string&s){auto it=Wid.find(s); if(it!=Wid.end())return it->second; W.push_back(s); return Wid[s]=W.size()-1;}
struct It{int w; long long n;};
vector<It> L,R; // L: top = cell left of head, words in tape order; R: top = cell right of head, words in tape order
const int MAXP=20;
bool extrema=false, rules=false; const char*dec(__int128 x){static char b[64]; int k=63; b[k]=0; if(x==0)b[--k]='0'; while(x>0){b[--k]='0'+(int)(x%10);x/=10;} return b+k;}
i128 steps=0; long long nbase=0,nchain=0; map<long long,long long> failc; long long rec=0, lrec=0; bool halted=false;
struct Ch{bool ok; int w2; long long s; long long uses; long long copies;}; map<long long,Ch> memo;
Ch& chain(int q,int dir,int w){
  long long key=((long long)w<<4)|(q<<1)|(dir>0); auto it=memo.find(key); if(it!=memo.end())return it->second;
  string t=W[w]; int n=t.size(); int pos=dir>0?0:n-1; int st=q; long long s=0; Ch c={false,0,0,0,0};
  while(s<100000){int r=t[pos]-'0'; int nn=nx[st][r]; if(nn<0)break; t[pos]='0'+wr[st][r]; pos+=mv[st][r]; st=nn; s++;
    if(pos<0||pos>=n){ if(st==q && ((dir>0&&pos>=n)||(dir<0&&pos<0))) c={true,wid(t),s,0,0}; break; } }
  return memo[key]=c;
}
// read up to k single cells from the top of stack S (nearest first); returns how many, stops at a multi-letter run
int peek(vector<It>&S,int k,char*buf,int&items){int got=0; items=0; for(int i=S.size()-1;i>=0&&got<k;i--){ if(W[S[i].w].size()!=1)break; long long n=S[i].n; char c=W[S[i].w][0]; items++; for(long long j=0;j<n&&got<k;j++)buf[got++]=c; } return got;}
void droptop(vector<It>&S,int k){ while(k>0){It&t=S.back(); if(t.n<=k){k-=t.n;S.pop_back();} else {t.n-=k;k=0;}} }
vector<int> rootw, rootm; // primitive root of each word and its multiplicity
void pushrun(vector<It>&S,int w,long long n){
  if((int)rootw.size()<=w){ rootw.resize(w+1,-1); rootm.resize(w+1,0); }
  if(rootw[w]<0){ string t=W[w]; int L=t.size(), p=L; for(int d=1;d<L;d++) if(L%d==0){ bool same=true; for(int j=d;j<L&&same;j++) if(t[j]!=t[j-d])same=false; if(same){p=d;break;} }
    int r=wid(t.substr(0,p)); if((int)rootw.size()<=w){ rootw.resize(W.size(),-1); rootm.resize(W.size(),0);} rootw[w]=r; rootm[w]=L/p; }
  n*=rootm[w]; w=rootw[w];
  if(!S.empty()&&S.back().w==w)S.back().n+=n; else S.push_back({w,n}); }
void fold(vector<It>&S,bool left){
  // absorb: literal cells on top spelling the word of the run beneath
  char buf[3*MAXP+4]; int items;
  for(;;){
    int got=peek(S,3*MAXP,buf,items); int below=(int)S.size()-1; { int g=0; for(int i=S.size()-1;i>=0;i--){ if(W[S[i].w].size()!=1){below=i;break;} below=i-1; } }
    bool did=false;
    if(below>=0 && W[S[below].w].size()>1){ const string&w=W[S[below].w]; int n=w.size();
      // total literal cells above 'below'
      long long tot=0; for(int i=S.size()-1;i>below;i--)tot+=S[i].n;
      if(tot==n){ bool eq=true; for(int j=0;j<n&&eq;j++){ char c= left? w[n-1-j] : w[j]; if(buf[j]!=c)eq=false; } if(eq){ S.resize(below+1); S.back().n++; did=true; } }
    }
    if(did)continue;
    // create: three copies of a period p (2..MAXP) among the top literal cells
    for(int p=2;p<=MAXP&&!did;p++){ if(got<3*p)break; bool per=true; for(int j=p;j<3*p&&per;j++) if(buf[j]!=buf[j-p])per=false; if(!per)continue;
      bool prim=true; for(int d=1;d<p&&prim;d++) if(p%d==0){bool same=true; for(int j=d;j<p&&same;j++) if(buf[j]!=buf[j-d])same=false; if(same)prim=false;} if(!prim)continue;
      string w(p,'0'); for(int j=0;j<p;j++){ if(left) w[p-1-j]=buf[j]; else w[j]=buf[j]; }
      droptop(S,3*p); pushrun(S,wid(w),3); did=true; }
    if(!did)break;
  }
}
int popcell(vector<It>&S,bool left,bool&blank){
  blank=false; if(S.empty()){blank=true;return 0;}
  It&t=S.back(); const string&w=W[t.w]; int n=w.size();
  if(n==1){int c=w[0]-'0'; if(--t.n==0)S.pop_back(); return c;}
  string ws=w; if(--t.n==0)S.pop_back();
  if(left){ for(int j=0;j<n-1;j++) pushrun(S,wid(string(1,ws[j])),1); return ws[n-1]-'0'; }
  else { for(int j=n-1;j>=1;j--) pushrun(S,wid(string(1,ws[j])),1); return ws[0]-'0'; }
}
// read k cells from the top of S, nearest first, without changing it; returns the number read
int readcells(vector<It>&S,bool left,int k,char*buf){ int got=0; for(int i=S.size()-1;i>=0&&got<k;i--){ const string&w=W[S[i].w]; int n=w.size(); long long c=S[i].n;
    for(long long j=0;j<c&&got<k;j++) for(int x=0;x<n&&got<k;x++) buf[got++]= left? w[n-1-x] : w[x]; } return got; }
struct Ch2{bool ok; string out; long long s; long long uses; long long copies;}; unordered_map<string,Ch2> memo2;
// back-context chain: with the |u| cells b behind the head, crossing one copy of u gives back b behind the head again
Ch2& chain2(int q,int dir,const string&u,const string&bnear){ // bnear: cells behind, nearest first
  string key; key.push_back('A'+q); key.push_back(dir>0?'R':'L'); key+=u; key.push_back('|'); key+=bnear;
  auto it=memo2.find(key); if(it!=memo2.end())return it->second;
  int n=u.size(); string t(2*n,'0'); int pos; 
  if(dir>0){ for(int j=0;j<n;j++){ t[n-1-j]=bnear[j]; t[n+j]=u[j]; } pos=n; } else { for(int j=0;j<n;j++){ t[n+j]=bnear[j]; t[j]=u[j]; } pos=n-1; }
  int st=q; long long s=0; Ch2 c={false,"",0,0,0};
  while(s<200000){int r=t[pos]-'0'; int nn=nx[st][r]; if(nn<0)break; t[pos]='0'+wr[st][r]; pos+=mv[st][r]; st=nn; s++;
    if(pos<0||pos>=2*n){ if(st==q){ if(dir>0&&pos>=2*n){ bool eq=true; for(int j=0;j<n&&eq;j++) if(t[2*n-1-j]!=bnear[j])eq=false; if(eq) c={true,t.substr(0,n),s,0,0}; }
        if(dir<0&&pos<0){ bool eq=true; for(int j=0;j<n&&eq;j++) if(t[j]!=bnear[j])eq=false; if(eq) c={true,t.substr(n,n),s,0,0}; } } break; } }
  return memo2[key]=c;
}
int main(int argc,char**argv){
  char*m=argv[1]; long long maxrec=atoll(argv[2]); long long every=16; bool tape=false;
  for(int i=3;i<argc;i++){ if(!strcmp(argv[i],"--tape"))tape=true; if(!strcmp(argv[i],"--rules"))rules=true; if(!strcmp(argv[i],"--extrema"))extrema=true; if(!strcmp(argv[i],"--every"))every=atoll(argv[++i]); }
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){char*c=m+s*7+r*3;
    if(c[0]=='-'){nx[s][r]=-1;wr[s][r]=1;mv[s][r]=1;}else{wr[s][r]=c[0]-'0';mv[s][r]=c[1]=='R'?1:-1;nx[s][r]=c[2]-'A';}}
  wid("0");wid("1");
  int st=0; int cur=0; // cur = cell under head
  // head model: the head sits on a cell 'cur'; L and R hold the rest
  while(rec<maxrec){
    int r=cur; int nn=nx[st][r]; if(nn<0){halted=true;break;}
    int d=mv[st][r]; int wv=wr[st][r]; steps++; st=nn; nbase++;
    // move: push written cell behind, then take the next cell (with chain steps on runs)
    vector<It>&back = d>0? L : R; vector<It>&front = d>0? R : L;
    pushrun(back,wv,1); fold(back,d>0);
    for(;;){
      if(front.empty()){ cur=0; if(d>0){rec++; { // wedge extrema, exact to one record: the nearest run of a 4-letter word within 12 items of the right end
            static long long pw=-1,ext=0,extrec=0; static int dirn=0; static i128 extst=0;
            long long wn=0; for(int i=L.size()-1;i>=0&&i>=(int)L.size()-12;i--) if(W[L[i].w].size()==4){wn=L[i].n;break;}
            if(extrema){ if(pw<0){ext=wn;extrec=rec;extst=steps;}
              if(dirn>=0){ if(wn>ext){ext=wn;extrec=rec;extst=steps;} else if(wn<ext-8){ printf("max %lld %s %lld\n",extrec,dec(extst),ext); fflush(stdout); dirn=-1; ext=wn;extrec=rec;extst=steps; } }
              if(dirn<0){ if(wn<ext){ext=wn;extrec=rec;extst=steps;} else if(wn>ext+8){ printf("min %lld %s %lld\n",extrec,dec(extst),ext); fflush(stdout); dirn=1; ext=wn;extrec=rec;extst=steps; } }
              pw=wn; } }
          if(!extrema&&rec%every==0){ // report
            long long wn=0; int ww=-1; for(int i=L.size()-1;i>=0&&i>=(int)L.size()-12;i--) if(W[L[i].w].size()==4){wn=L[i].n;ww=L[i].w;break;}
            printf("%lld %s %lld %s\n",rec, ({static char b[64]; i128 x=steps; int k=63; b[k]=0; if(x==0)b[--k]='0'; while(x>0){b[--k]='0'+(int)(x%10);x/=10;} b+k;}), wn, ww>=0?W[ww].c_str():"-"); }
          } else lrec++; break; }
      It t=front.back(); 
      if(W[t.w].size()>1 || t.n>1){ Ch&c=chain(st,d,t.w); if(!c.ok) failc[((long long)t.w<<4)|(st<<1)|(d>0)]++; if(c.ok){ nchain++; c.uses++; c.copies+=t.n; front.pop_back(); steps+=(i128)c.s*t.n; pushrun(back,c.w2,t.n); fold(back,d>0); continue; } }
      { // back-context chain on units u = w^j
        const string&w=W[t.w]; int wl=w.size(); bool done=false; char bb[64];
        for(int j=1;j*wl<=24&&j<=t.n&&!done;j++){ int ul=j*wl; long long units=t.n/j; if(units<2)break;
          if(readcells(back,d>0,ul,bb)<ul)break; string u; for(int x=0;x<j;x++)u+=w; string bn(bb,ul);
          Ch2&c=chain2(st,d,u,bn); if(!c.ok)continue;
          nchain++; c.uses++; c.copies+=units; // take the back cells, emit out^units, put the back cells again
          bool bl; for(int x=0;x<ul;x++) popcell(back,d>0,bl);
          front.back().n-=units*j; if(front.back().n==0)front.pop_back();
          pushrun(back,wid(c.out),units); 
          for(int x=ul-1;x>=0;x--) pushrun(back,bn[x]-'0',1);
          fold(back,d>0); steps+=(i128)c.s*units; done=true; }
        if(done)continue;
      }
      bool blank; cur=popcell(front,d<0,blank); break;
    }
  }
  fprintf(stderr,"base %lld chain %lld\n",nbase,nchain); { vector<pair<long long,long long>> v; for(auto&kv:failc)v.push_back({-kv.second,kv.first}); sort(v.begin(),v.end()); for(int i=0;i<(int)v.size()&&i<12;i++) fprintf(stderr,"fail %lld x  state %c dir %s word %s\n",-v[i].first,(char)('A'+((v[i].second>>1)&7)),(v[i].second&1)?"R":"L",W[v[i].second>>4].c_str()); }
  fprintf(stderr,"%s records %lld left %lld items %zu+%zu words %zu memo %zu\n",halted?"HALT":"end",rec,lrec,L.size(),R.size(),W.size(),memo.size());
  fprintf(stderr,"steps %s\n",dec(steps));
  if(rules){ for(auto&kv:memo) if(kv.second.ok&&kv.second.uses) printf("rule %c %s  %s -> %s  steps %lld  uses %lld copies %lld\n",(char)('A'+((kv.first>>1)&7)),(kv.first&1)?"R":"L",W[kv.first>>4].c_str(),W[kv.second.w2].c_str(),kv.second.s,kv.second.uses,kv.second.copies);
    for(auto&kv:memo2) if(kv.second.ok&&kv.second.uses){ size_t bar=kv.first.find('|'); printf("rule %c %c  %s back %s -> %s  steps %lld  uses %lld copies %lld\n",kv.first[0],kv.first[1],kv.first.substr(2,bar-2).c_str(),kv.first.substr(bar+1).c_str(),kv.second.out.c_str(),kv.second.s,kv.second.uses,kv.second.copies); } }
  if(tape){ for(auto&t:L){ if(t.n==1)printf("%s ",W[t.w].c_str()); else printf("(%s)^%lld ",W[t.w].c_str(),t.n);} printf("[%c %d] ",'A'+st,cur); for(int i=R.size()-1;i>=0;i--){auto&t=R[i]; if(t.n==1)printf("%s ",W[t.w].c_str()); else printf("(%s)^%lld ",W[t.w].c_str(),t.n);} printf("\n"); }
}
