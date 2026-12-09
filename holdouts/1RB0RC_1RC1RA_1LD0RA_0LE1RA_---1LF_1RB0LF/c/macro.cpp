// Run-length simulator for 1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF.
// Tape = two stacks of items (word, count), nearest cell first.  Runs of the block words (dense 1^10 0, sparse 1010^8,
// b = 110, and the pair 110110) are crossed with shift rules found and checked on the fly by simulating the window
// u + w (the rule holds for every surrounding tape because the head never leaves the window; u up to 11 cells).
// With JUMP=10 (environment), cycle jumps: when the tape at four round ends JUMP rounds apart has the same words and
// counts changing by constant amounts (and the step counts by a constant second difference), the cycle is applied k
// times at once, every decreasing count staying >= MARGIN (default 64).  A round ends when the head, going left,
// passes 40 cells left of the middle of the visited part.
// usage: [JUMP=10] macro ROUNDS [every] [dump]
//   prints round, exact step count, lo, hi at every `every`-th round end; dump=1 adds the right stack (counters),
//   dump=2 prints the step of every new leftmost/rightmost cell (LREC/RREC), dump=3 a tape hash at every 50th new
//   leftmost cell (compare with hrec.c), dump=4 prints also every round end where the words right of the first
//   counter change.  DUMPFROM/DUMPCOUNT print the whole tape when F starts crossing the middle in those rounds.
#include <bits/stdc++.h>
#define round rnd_
using namespace std;
typedef long long ll;
static const int WR[6][2]={{1,0},{1,1},{1,0},{0,1},{0,1},{1,0}};
static const int MV[6][2]={{1,1},{1,1},{-1,1},{-1,1},{0,-1},{1,-1}};
static const int NX[6][2]={{1,2},{2,0},{3,0},{4,0},{-1,5},{1,5}};
struct Item{ string w; ll k; };
typedef vector<Item> Stack;   // back() = nearest to the head
Stack Ls, Rs; int st=0; __int128 steps=0; ll pos=0;
static string i2s(__int128 x){ if(x==0) return "0"; string r; bool ng=x<0; if(ng) x=-x; while(x>0){ r+=char('0'+(int)(x%10)); x/=10;} if(ng) r+='-'; reverse(r.begin(),r.end()); return r; }  // pos = head position (cell index)
ll cellsAcc=0;
static char peekcell(Stack&S, ll i){ // i-th nearest cell
  for(ll j=(ll)S.size()-1;j>=0;j--){ ll len=(ll)S[j].w.size()*S[j].k; if(i<len) return S[j].w[i%S[j].w.size()]; i-=len; }
  return '0'; }
static string peek(Stack&S,int n){ string s; for(int i=0;i<n;i++) s+=peekcell(S,i); return s; }
static char popcell(Stack&S){
  if(S.empty()) return '0';
  Item &t=S.back();
  if(t.k>1){ t.k--; Item c{t.w,1}; S.push_back(c); }
  Item &u=S.back(); char c=u.w[0];
  if(u.w.size()==1) S.pop_back(); else u.w=u.w.substr(1);
  return c; }
// block families (reading order); for a stack orientation we keep rotations of the word and of its reverse
static vector<string> fam={"11111111110","10100000000","110"};
static unordered_set<string> rotsF[3], rotsRev[3];
static bool isrot(const string&x, int f, bool left){ return left? rotsRev[f].count(x): rotsF[f].count(x); }
static void compress(Stack&S, bool left){
  // gather top literal (k==1) items into a string of up to 24 cells
  string s; int nitems=0;
  for(ll j=(ll)S.size()-1;j>=0 && s.size()<24;j--){ if(S[j].k!=1) break; s+=S[j].w; nitems++; }
  for(int f=0;f<3;f++){ size_t m=fam[f].size(); if(s.size()<m) continue;
    string x=s.substr(0,m); if(!isrot(x,f,left)) continue;
    // count items covering exactly m cells
    size_t c=0; int ni=0; for(ll j=(ll)S.size()-1;j>=0;j--){ c+=S[j].w.size(); ni++; if(c>=m) break; }
    if(c!=m) continue;
    ll below=(ll)S.size()-1-ni;
    if(below>=0 && S[below].k>=1 && S[below].w==x && (S[below].k>1 || true)){
      // merge only into an existing run (k>=2) or a word item equal to x
      for(int i=0;i<ni;i++) S.pop_back(); S.back().k++; return; }
    if(s.size()>=2*m && s.substr(m,m)==x){
      size_t c2=0; int ni2=0; for(ll j=(ll)S.size()-1;j>=0;j--){ if(S[j].k!=1) break; c2+=S[j].w.size(); ni2++; if(c2>=2*m) break; }
      if(c2==2*m){ for(int i=0;i<ni2;i++) S.pop_back(); S.push_back(Item{x,2}); return; }
    }
  }
}
static void pushcell(Stack&S,char c,bool left){ S.push_back(Item{string(1,c),1}); compress(S,left); }
static void pushrun(Stack&S,const string&w,ll k){
  if(k<=0) return;
  if(!S.empty() && S.back().w==w) S.back().k+=k; else S.push_back(Item{w,k}); }
// rule cache: key dir|q|u|w -> (v, s) or s=-1 none
struct Rule{ string v; int s; };
static unordered_map<string,Rule> cache;
static Rule findrule(char dir,int q,const string&u,const string&w){
  // dir 'R': window reading order = rev? we work in reading order: R: tape = u_read + w ; head at |u|, end at len with state q and last |u| = u_read
  string key=string(1,dir)+char('A'+q)+"|"+u+"|"+w;
  auto it=cache.find(key); if(it!=cache.end()) return it->second;
  Rule r{"",-1};
  vector<int> T; int p,s=q; int n=0;
  if(dir=='R'){ for(char c:u) T.push_back(c-'0'); for(char c:w) T.push_back(c-'0'); p=u.size(); }
  else { for(char c:w) T.push_back(c-'0'); for(char c:u) T.push_back(c-'0'); p=w.size(); }
  int L=T.size();
  while(n<4000){
    if(p<0||p>=L) break;
    int b=T[p]; int ns=NX[s][b]; if(ns<0) break;
    T[p]=WR[s][b]; p+=MV[s][b]; s=ns; n++;
    if(dir=='R' && p==L && s==q){ bool ok=true; for(size_t i=0;i<u.size();i++) if(T[w.size()+i]!=u[i]-'0') ok=false;
        if(ok){ string v; for(size_t i=0;i<w.size();i++) v+=char('0'+T[i]); r={v,n}; } break; }
    if(dir=='L' && p==0 && s==q){ bool ok=true; for(size_t i=0;i<u.size();i++) if(T[i]!=u[i]-'0') ok=false;
        if(ok){ string v; for(size_t i=0;i<w.size();i++) v+=char('0'+T[u.size()+i]); r={v,n}; break; } }
  }
  cache[key]=r; return r;
}
static string rev(string s){ reverse(s.begin(),s.end()); return s; }
static ll accel=0; static ll curround=0; static ll rnd_=0; static int dumpcfg=0; static ll dumpfrom=0, dumpcount=0; static ll nsingle=0;
static bool tryaccel(){
  if(MV[st][0]==1 || MV[st][1]==1){}
  // rightward: R top is a run
  if(!Rs.empty() && Rs.back().k>=2 && (st<=2)){
    Item it=Rs.back(); string w=it.w; ll k=it.k;
    if(w.size()==3 && k>=4){ // use doubled word
      string ww=w+w; ll kk=k/2; ll rem=k%2;
      for(int ul=0;ul<=5;ul++){ string u=rev(peek(Ls,ul)); Rule r=findrule('R',st,u,ww);
        if(r.s>=0){ Rs.pop_back(); if(rem) Rs.push_back(Item{w,1}); // remainder is farther: (x)^k = (xx)^kk x  -> after the doubled run
            // remainder must be farther from head than the run: push it first (deeper)
            for(int i=0;i<ul;i++) popcell(Ls);
            string vr=rev(r.v); // left stack nearest-first
            // v is reading order of 6 cells; split into halves for 3-cell runs if periodic
            if(vr.substr(0,3)==vr.substr(3,3)) pushrun(Ls,vr.substr(0,3),2*kk); else pushrun(Ls,vr,kk);
            string ur=rev(u); for(int i=ul-1;i>=0;i--) Ls.push_back(Item{string(1,ur[i]),1});
            steps+= (ll)r.s*kk; pos+= (ll)ww.size()*kk; accel++; return true; } }
    } else if(w.size()>=6){
      for(int ul=0;ul<=11;ul++){ string u=rev(peek(Ls,ul)); Rule r=findrule('R',st,u,w);
        if(r.s>=0){ Rs.pop_back(); for(int i=0;i<ul;i++) popcell(Ls);
            pushrun(Ls,rev(r.v),k); string ur=rev(u); for(int i=ul-1;i>=0;i--) Ls.push_back(Item{string(1,ur[i]),1});
            steps+=(ll)r.s*k; pos+=(ll)w.size()*k; accel++; return true; } }
    }
  }
  if(!Ls.empty() && Ls.back().k>=2 && st==5){
    Item it=Ls.back(); string w=rev(it.w); ll k=it.k;
    if(dumpcfg && k>=100 && w.size()==11 && curround>=dumpfrom && curround<dumpfrom+dumpcount){
      printf("CFG round=%lld steps=%s : 0^inf ",curround,i2s(steps).c_str());
      for(size_t j=0;j<Ls.size();j++){ if(Ls[j].k>1) printf("(%s)^%lld ",rev(Ls[j].w).c_str(),Ls[j].k); else printf("%s ",rev(Ls[j].w).c_str()); }
      printf("F> ");
      for(ll j=(ll)Rs.size()-1;j>=0;j--){ if(Rs[j].k>1) printf("(%s)^%lld ",Rs[j].w.c_str(),Rs[j].k); else printf("%s ",Rs[j].w.c_str()); }
      printf("0^inf\n"); }
    for(int ul=1;ul<=11;ul++){ string u=peek(Rs,ul); Rule r=findrule('L',st,u,w);
      if(r.s>=0){ Ls.pop_back(); for(int i=0;i<ul;i++) popcell(Rs);
        pushrun(Rs,r.v,k); for(int i=ul-1;i>=0;i--) Rs.push_back(Item{string(1,u[i]),1});
        steps+=(ll)r.s*k; pos-=(ll)w.size()*k; accel++; return true; } }
  }
  if(getenv("DBG")){ if(!Rs.empty()&&Rs.back().k>=3&&st<=2) fprintf(stderr,"missR %c %s k=%lld u=%s\n",'A'+st,Rs.back().w.c_str(),Rs.back().k,rev(peek(Ls,5)).c_str()); if(!Ls.empty()&&Ls.back().k>=3&&st==5) fprintf(stderr,"missL %c %s k=%lld u=%s\n",'A'+st,rev(Ls.back().w).c_str(),Ls.back().k,peek(Rs,4).c_str()); }
  return false;
}
static bool step1(){
  char c=popcell(Rs); int b=c-'0'; int ns=NX[st][b]; if(ns<0){ Rs.push_back(Item{string(1,c),1}); return false; }
  char wc='0'+WR[st][b];
  if(MV[st][b]==1){ pushcell(Ls,wc,true); pos++; }
  else { char x=popcell(Ls); Rs.push_back(Item{string(1,wc),1}); compress(Rs,false); Rs.push_back(Item{string(1,x),1}); compress(Rs,false); pos--; }
  st=ns; steps++; nsingle++; return true; }
struct Snap{ string sig; vector<ll> cnt; __int128 steps; ll lo,hi,pos; };
static ll njumps=0;
static Snap snap(ll lo,ll hi){ Snap z; z.steps=steps; z.lo=lo; z.hi=hi; z.pos=pos; z.sig=string(1,'A'+st)+"|";
  for(auto&it:Ls){ z.sig+=it.w; z.sig+= it.k>1?"*,":","; if(it.k>1) z.cnt.push_back(it.k);} z.sig+="|";
  for(auto&it:Rs){ z.sig+=it.w; z.sig+= it.k>1?"*,":","; if(it.k>1) z.cnt.push_back(it.k);} return z; }
static void setcnt(const vector<ll>&c){ size_t i=0; for(auto&it:Ls) if(it.k>1) it.k=c[i++]; for(auto&it:Rs) if(it.k>1) it.k=c[i++]; }
int main(int argc,char**argv){
  ll ROUNDS=atoll(argv[1]); ll every=argc>2?atoll(argv[2]):1; int dump=argc>3?atoi(argv[3]):0;
  for(int f=0;f<3;f++){ string w=fam[f]; for(size_t i=0;i<w.size();i++){ string r=w.substr(i)+w.substr(0,i); rotsF[f].insert(r); rotsRev[f].insert(rev(r)); } }
  ll lo=0,hi=0; int side=1; vector<Snap> hist; ll JUMP=getenv("JUMP")?atoll(getenv("JUMP")):0; ll MARGIN=getenv("MARGIN")?atoll(getenv("MARGIN")):64; ll JUMPMAX=getenv("JUMPMAX")?atoll(getenv("JUMPMAX")):(1LL<<40); if(getenv("DUMPFROM")){dumpcfg=1; dumpfrom=atoll(getenv("DUMPFROM")); dumpcount=atoll(getenv("DUMPCOUNT"));}
  while(true){
    if(!tryaccel()){ if(!step1()){ printf("HALT steps=%s state=%c round=%lld\n",i2s(steps).c_str(),'A'+st,round); return 0; } }
    if(pos<lo){ lo=pos; if(dump==2) printf("LREC %lld %lld\n",(ll)steps,lo); if(dump==3){ static ll nrec=0; if(++nrec%50==0){ unsigned long long h=1469598103934665603ULL; ll nl=hi-pos+1; string s; for(ll i=lo;i<pos;i++) s+=peekcell(Ls,pos-1-i); for(ll i=0;i<=hi-pos;i++) s+=peekcell(Rs,i); for(char c:s){h^=c;h*=1099511628211ULL;} printf("H %lld %c %llx\n",(ll)steps,'A'+st,h);} } } if(pos>hi){ hi=pos; if(dump==2) printf("RREC %lld %lld\n",(ll)steps,hi);}
    if(hi-lo<200) continue;
    ll c=(lo+hi)/2;
    if(side==1 && pos<c-40){ side=0; round++; curround=round;
      bool pr=(round%every==0);
      if(dump==4){ string sh; bool on=false; for(ll j=(ll)Rs.size()-1;j>=0;j--){ if(!on && Rs[j].k>1 && Rs[j].w.size()==3) on=true; if(on){ sh+= Rs[j].k>1? string("*"): Rs[j].w; sh+=","; } }
        static string prevsh; if(sh!=prevsh){ pr=true; prevsh=sh; } }
      if(pr){
        printf("%lld %s lo=%lld hi=%lld items=%zu+%zu single=%lld accel=%lld jumps=%lld",round,i2s(steps).c_str(),lo,hi,Ls.size(),Rs.size(),nsingle,accel,njumps);
        if(dump){ printf(" R:"); for(ll j=(ll)Rs.size()-1;j>=0;j--){ if(Rs[j].k>1) printf(" (%s)^%lld ",Rs[j].w.c_str(),Rs[j].k); else printf("%s",Rs[j].w.c_str()); } }
        printf("\n"); fflush(stdout);
      }
      if(round>=ROUNDS) break;
      if(JUMP){
        hist.push_back(snap(lo,hi)); if(hist.size()>(size_t)(3*JUMP+1)) hist.erase(hist.begin());
        if(hist.size()==(size_t)(3*JUMP+1)){
          Snap &a=hist[0], &b=hist[JUMP], &c2=hist[2*JUMP], &d=hist[3*JUMP];
          if(a.sig==b.sig && b.sig==c2.sig && c2.sig==d.sig && a.hi==d.hi){
            size_t m=d.cnt.size(); bool ok=true; vector<ll> dl(m);
            for(size_t i=0;i<m;i++){ dl[i]=d.cnt[i]-c2.cnt[i]; if(dl[i]!=c2.cnt[i]-b.cnt[i]||dl[i]!=b.cnt[i]-a.cnt[i]) ok=false; }
            __int128 s1=d.steps-c2.steps, s0=c2.steps-b.steps, sm=b.steps-a.steps; __int128 dd=s1-s0; if(dd!=s0-sm) ok=false;
            ll dlo=d.lo-c2.lo, dpos=d.pos-c2.pos; if(dlo!=c2.lo-b.lo||dpos!=c2.pos-b.pos) ok=false;
            if(ok){ ll k=LLONG_MAX; for(size_t i=0;i<m;i++) if(dl[i]<0){ ll kk=(d.cnt[i]-MARGIN)/(-dl[i]); if(kk<k) k=kk; }
              if(k==LLONG_MAX) k=JUMPMAX; if(k>JUMPMAX) k=JUMPMAX; if(round+k*JUMP>ROUNDS) k=(ROUNDS-round)/JUMP;
              if(k>=2){ vector<ll> nc(m); for(size_t i=0;i<m;i++) nc[i]=d.cnt[i]+k*dl[i]; setcnt(nc);
                steps+= (__int128)k*s1 + dd*(__int128)k*(k+1)/2; lo+=k*dlo; pos+=k*dpos; round+=k*JUMP; curround=round; njumps++; hist.clear(); } }
          }
        }
      }
    }
    if(side==0 && pos>c+40) side=1;
  }
  fprintf(stderr,"accel=%lld rules=%zu\n",accel,cache.size());
}
