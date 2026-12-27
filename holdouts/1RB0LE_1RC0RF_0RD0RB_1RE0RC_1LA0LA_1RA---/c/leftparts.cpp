// All left parts of the tape of 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA--- up to the first gap of B or more zeros, at cycle starts.
//
// Starts with the word of cycle 13 of the machine's own run and tries both odd remainders (1 and 3 zeros left) of the gap behind the part.
// The gap of B or more zeros is taken as the main gap with an inexhaustible block behind it.  All smaller gaps are exact.  If the list ends, it is
// complete.  Counted are halts, second visits to the first word within one cycle, cycles in which state D meets an empty block on the way back
// (then the head turns left for a moment), how deep it goes, and whether it ever crosses a whole gap there.  The last lines count the cycles by
// the number of blocks that are exactly empty when the way back starts, and by the longest row of neighbouring ones among them.
// "return r": the head comes back r pairs from behind a stretch of blocks.  Such a stretch ends at the next block of at least r pairs, which
// stops the head.  For every different stretch (with all blocks to its left) the quotient of that block and r is counted; below 1 is impossible.
// "used up": gaps h, g with h within 14 of 3g, whose block sends the head back in this cycle, and the gap z to the left of h.  The next block then has
// (3h - z)/4 pairs, up to a few, so it fails to stop the head only if z is about 3h.  Counted by the size of h, with the largest z/h.
// build: g++ -O2 -std=c++17 -pthread -o leftparts leftparts.cpp
// usage: leftparts B [M]   (1000: 1 second, 3000: 10 seconds, 10000: 30 seconds, 30000 60: 4 minutes; the second number is the size of the table in millions of slots)
//        leftparts random  (300,000 random chains: halts and other ends by number of visits to the first word)
//        leftparts test    (runs the halting tape of py/no_cut_works.py as a check of the counters)
#include <bits/stdc++.h>
using namespace std;typedef long long Z;static const char*T="1RB0LE1RC0RF0RD0RB1RE0RC1LA0LA1RA---";
typedef vector<Z> W; // positive v>0: zeros run of v ; 0: a one
struct Res{int st;Z rem;int emp;int visits;}; // st 0 ok,1 halt,2 stuck ; rem = min zeros between head and first word at bounces
static const Z MAINB=1LL<<61;static const int TH=13;
static thread_local vector<Z> bs0; // blocks after the first visit (front last)
static thread_local Z passed,depth;static thread_local int npass;static thread_local bool odd;static thread_local vector<pair<size_t,Z>> gs;
Res cyc(W&l,int r){bs0.clear();passed=0;npass=0;depth=0;gs.clear();
  auto popc=[&]()->int{if(l.empty())return 0;Z&t=l.back();if(t==0){l.pop_back();return 1;}if(--t==0)l.pop_back();return 0;};
  auto push=[&](int c){if(c)l.push_back(0);else if(l.size()&&l.back()>0)l.back()++;else l.push_back(1);};
  auto pushz=[&](Z n){if(n<=0)return;if(l.size()&&l.back()>0)l.back()+=n;else l.push_back(n);};
  for(int i=0;i<r;i++)push(0);for(int x:{1,0,1,1,1,0})push(x);
  vector<Z> bs={MAINB};vector<char> f={1};int q=0;Res R{0,(Z)4e18,0,0};int phase=0;size_t fg=0,LS=0;
  for(long s=0;s<20000000;s++){
    size_t L=l.size();
    if(q==0&&f.back()==1&&L>=6&&l[L-1]==1&&l[L-2]==0&&l[L-3]==0&&l[L-4]==0&&l[L-5]==1&&l[L-6]==0){
      while(f.size()>=3&&f[0]==0){if(f[1]==1)bs.back()++;else bs.push_back(0);f.erase(f.begin(),f.begin()+2);}
      if(f.size()==1&&L>=7&&l[L-7]>=5){Z k=(l[L-7]-1)/4;if(bs.size()>1){Z&m=bs[bs.size()-2];if(m<MAINB/2){k=min(k,m);m-=k;}bs.back()+=3*k;}else bs.back()+=0;l[L-7]-=4*k;}
    }
    // phase
    if(phase==0){bool g=false;for(size_t i=0;i<l.size()&&i<260;i++)if(l[i]>=TH){g=true;break;}if(!g){phase=1;R.visits=1;}}
    if(f.empty()){Z&n=bs.back();
      if(phase==1&&q==3&&n>=6){phase=2;bs0=bs;fg=l.size();if(!(l.size()&&l.back()>0))fg++;}
      if(q==3){if(bs.size()==1)break;if(n>0){if(n>MAINB/2){/* joined with main */break;}if(phase==2){size_t ix=l.size()-(l.size()&&l.back()>0);while(gs.size()&&gs.back().first>=ix)gs.pop_back();gs.push_back({ix,2*n-1});}pushz(2*n-2);if(phase==2&&n>1)gs.back().second=l.back()+1;/* with zeros that stood there before */push(1);push(1);push(1);push(0);bs.pop_back();continue;}else if(phase==2)R.emp++;}
      if(q==2){f.push_back(popc());q=0;if(bs.size()==1)continue;Z&m=bs[bs.size()-2];
        if(m>0){if(m<MAINB/2)m--;n++;}else if(bs.size()==2){Z t=n;bs.pop_back();bs.back()=t;}else{Z t=min(MAINB,n+2+bs[bs.size()-3]);bs.pop_back();bs.pop_back();bs.back()=t;}continue;}
      if(n>0){if(n<MAINB/2)n--;f.push_back(0);f.push_back(1);}else if(bs.size()>1){bs.pop_back();f.push_back(0);f.push_back(0);}else{R.st=2;return R;}
    }
    if(phase==2&&bs.size()<bs0.size()&&l.size()<LS){ Z z=0;for(size_t i=max<size_t>(fg,1)-1;i<l.size();i++)z+=l[i]>0?l[i]:1;R.rem=min(R.rem,l.size()<fg?0:z);if(l.size()<fg)R.visits=2;} LS=l.size();
    if(phase==2&&gs.size()&&l.size()<=gs.back().first+1){Z z=l.size()==gs.back().first+1&&l.back()>0?l.back():0;depth=max(depth,gs.back().second-z);}
    if(phase==2)while(gs.size()&&l.size()<=gs.back().first){if(gs.size()>1){passed=max(passed,gs.back().second);npass++;}gs.pop_back();}
    int x=f.back(),k=6*q+3*x;if(T[k]=='-'){R.st=1;return R;}
    f.pop_back();q=T[k+2]-65;if(T[k+1]=='R')push(T[k]-48);else{f.push_back(T[k]-48);f.push_back(popc());}
  }
  odd=l.size()&&l.back()>0&&l.back()%2;while(l.size()&&l.back()>0)l.pop_back();
  return R;}
W conv(const string&s){W l;for(size_t i=0;i<s.size();){if(s[i]=='1'){l.push_back(0);i++;continue;}size_t j=i;while(j<s.size()&&s[j]=='0')j++;l.push_back(j-i);i=j;}return l;}
string sh(const W&l,size_t lim=100000){string s;for(Z v:l){if(v==0)s+='1';else if(v<5)s+=string(v,'0');else s+="("+to_string(v)+")";}return s.substr(0,lim);}
void cut(W&l,Z big){for(size_t i=0;i<l.size();i++)if(l[i]>=big){if(l[i]%2==0)odd=false;l.resize(i);break;}}
#include <thread>
#include <mutex>
string pk(const W&w){string s;for(Z v:w){do{s+=char((v&127)|(v>127?128:0));v>>=7;}while(v);}return s;}
W up(const string&s){W w;for(size_t i=0;i<s.size();){Z v=0;int k=0;while(true){unsigned char c=s[i++];v|=(Z)(c&127)<<k;k+=7;if(!(c&128))break;}w.push_back(v);}return w;}
// Set of 96-bit fingerprints (open addressing, 64 parts with a lock each).  Two of 10^9 words share a fingerprint with a chance below 10^-10.
struct Prints{static const int NS=64;size_t cap;vector<uint32_t> a;vector<mutex> mx;vector<size_t> n;
  Prints(size_t slots):cap(slots/NS+7),a(cap*NS*3),mx(NS),n(NS){}
  static uint64_t mix(uint64_t h){h^=h>>32;h*=0xd6e8feb86659fd93ull;h^=h>>32;h*=0xd6e8feb86659fd93ull;return h^h>>32;}
  bool add(const string&s){uint64_t x=0x9e3779b97f4a7c15ull,y=0xc2b2ae3d27d4eb4full;
    for(size_t i=0;i<s.size();i+=8){uint64_t w=0;memcpy(&w,s.data()+i,min<size_t>(8,s.size()-i));x=mix(x^w);y=mix(y+w*0xff51afd7ed558ccdull);}x=mix(x^s.size());y=mix(y+s.size());
    uint32_t k[3]={(uint32_t)x|1,(uint32_t)(x>>32),(uint32_t)y};size_t g=(y>>32)%NS,i=mix(x^y)%cap;lock_guard<mutex> q(mx[g]);uint32_t*t=&a[g*cap*3];
    for(;;i=i+1==cap?0:i+1){uint32_t*u=t+3*i;if(!u[0]){if(++n[g]>cap*9/10){puts("table full: give more slots");exit(1);}memcpy(u,k,12);return true;}if(!memcmp(u,k,12))return false;}}};
// Pairs that state D comes back into a long gap in front of these blocks (left to right), with an endless block behind them.
int back(const vector<int>&b){const int G=4000;string l(G,'0'),r(400,'0');for(size_t i=0;i<r.size();i++)r[i]="01"[i%2];
  for(size_t i=b.size();i-->0;){r+="00";for(int j=0;j<b[i];j++)r+="01";}r+="00";
  int q=3;size_t low=G;while(r.size()>100){if(l.empty()){puts("return too long");exit(1);}const char*a=T+6*q+3*(r.back()-'0');if(a[0]=='-'){puts("halt behind a gap");exit(1);}
    r.back()=a[0];if(a[1]=='R'){l+=r.back();r.pop_back();}else{r+=l.back();l.pop_back();}q=a[2]-65;low=min(low,l.size());}
  return (G-low+1)/2;}
struct Fit{mutex mx;unordered_set<uint64_t> seen;struct Row{long n[7]={},open=0;double best=1e30;string ex;};map<int,Row> rows;struct Used{long n=0,near=0;double most=-1;Z z=0,h=0,g=0;};map<int,Used> used;
  // Blocks of FAR or more pairs are cut to an endless one; that is right as long as every return is much shorter, which is checked.
  static const int FAR=300;
  static int cached(const vector<int>&t){static thread_local unordered_map<string,int> M;string k((const char*)t.data(),4*t.size());auto f=M.find(k);if(f!=M.end())return f->second;
    int r=back(t);if(r>FAR/3){puts("a long return: raise FAR");exit(1);}return M[k]=r;}
  void add(const W&w0){int n=bs0.size(),r=1;uint64_t h=7;vector<uint64_t> left(n+1);for(int i=n;i-->0;)left[i]=h=Prints::mix(h*31+bs0[i]+1);
    vector<int> t;for(int j=1;j<n;j++){Z b=bs0[j];
      if(b>=r){if(r>1){lock_guard<mutex> q(mx);string e;for(int x:t)e+=" "+to_string(x);
          if(seen.insert(Prints::mix(left[j]^hash<string>()(e))).second){Row&w=rows[r];double m=(double)b/r;int k=0;for(double x=3;k<6&&m>=x;x*=3)k++;w.n[k]++;if(m<w.best){w.best=m;w.ex=to_string(b)+" before"+e;}
            if(b>=20){vector<Z> a;for(Z x:w0)if(x>=5)a.push_back(x);for(size_t i=0;i+1<a.size();i++){Z z=i?a[i-1]:0;if(llabs(a[i]-3*a[i+1])>14||llabs(3*a[i]-z-4*b)>32)continue;
                int o=0;for(Z x=300;a[i]>=x;x*=3)o++;Used&u=used[o];u.n++;double q=(double)z/a[i];if(q>=2)u.near++;if(q>u.most){u.most=q;u.z=z;u.h=a[i];u.g=a[i+1];}break;}}}}
        r=1;if(b>=FAR)t.clear();else t.insert(t.begin(),(int)b);}
      else{t.insert(t.begin(),(int)b);r=cached(t);}}
    if(r>1){lock_guard<mutex> q(mx);rows[r].open++;}}} fit;
int main(int c,char**v){
 if(string(v[1])=="test"){ // the halting tape of py/no_cut_works.py: the head must be seen to come back to the first word
  string u="11000111(5)1110111000111011101110111000111(7)111(7)111(67)111(5)111000111(5)1110111(5)1110001110001110111(7)1110111(7)111(7)111000111(5)1110001110111(5)111",e;
  for(size_t i=0;i<u.size();i++)if(u[i]=='('){e+=string(atoi(u.c_str()+i+1),'0');i=u.find(')',i);}else e+=u[i];
  for(int r:{1,3}){W l=conv(e);Res R=cyc(l,r);printf("r %d: %s, visits to the first word %d, gaps crossed on the way back %d\n",r,R.st==1?"halts":"no halt",R.visits,npass);}
  return 0;}
 if(string(v[1])=="random"){mt19937_64 g(1);long n[3][3]={};
  for(int t=0;t<300000;t++){string s="1100011100000111011100011101110111011100000111"+string(61+2*(g()%30),'0')+"111";int k=g()%30;
   for(int i=0;i<k;i++)s+=string(g()%6?3+2*(g()%3):1,'0')+(g()%4?"111":"1110111");W l=conv(s);Res R=cyc(l,1+2*(g()&1));n[R.st][R.visits]++;}
  for(int i=0;i<2;i++)printf("%s: one visit %ld, two visits %ld\n",i?"halts":"no halt",n[i][1],n[i][2]);
  return 0;}
 Z B=atoll(v[1]);W l=conv("110001110001110000011101110101111101110000011100000111"+string(89,'0')+"111");cut(l,B);
 Prints seen(c>2?(size_t)(atof(v[2])*1e6):min<size_t>(12000000,3000+400*B));vector<string> cur={pk(l)};size_t total=1;seen.add(cur[0]);
 long halts=0,vis=0,pass=0,emp=0;map<Z,long> D;map<Z,string> DE;map<pair<int,int>,long> E;map<pair<int,int>,string> EE;mutex g;int lev=0;atomic<long> evn{0};
 while(cur.size()){vector<string> nx;vector<thread> th;atomic<size_t> ix{0};
  for(int t=0;t<4;t++)th.emplace_back([&]{vector<string> my;map<Z,long> d;map<Z,string> de;map<pair<int,int>,long> e;map<pair<int,int>,string> ee;long h=0,vi=0,pa=0,em=0;while(true){size_t a=ix.fetch_add(256);if(a>=cur.size())break;for(size_t i=a;i<min(cur.size(),a+256);i++)for(int r:{1,3}){W w=up(cur[i]);const W w0=w;Res R=cyc(w,r);if(R.st){h++;continue;}if(R.visits>1)vi++;if(npass)pa++;fit.add(w0);{int k=0,run=0,best=0;for(Z b:bs0){run=b==0?run+1:0;k+=b==0;best=max(best,run);}if(k&&!e[{k,best}]++)ee[{k,best}]=sh(up(cur[i]))+" with "+to_string(r)+" left";}if(R.emp){em++;if(!d[depth]++)de[depth]=sh(up(cur[i]));}cut(w,B);if(!odd)evn++;string s=pk(w);if(seen.add(s))my.push_back(s);}}
    lock_guard<mutex> q(g);halts+=h;vis+=vi;pass+=pa;emp+=em;for(auto&x:d){if(!D[x.first])DE[x.first]=de[x.first];D[x.first]+=x.second;}for(auto&x:e){if(!E[x.first])EE[x.first]=ee[x.first];E[x.first]+=x.second;}for(auto&s:my)nx.push_back(move(s));});
  for(auto&t:th)t.join();total+=nx.size();cur.swap(nx);lev++;if(c>2)fprintf(stderr,"level %d: %zu words, %zu new\n",lev,total,cur.size());}
 printf("B %lld: even gaps %ld, %zu words %s after %d levels, halts %ld, second visits %ld, with empty blocks %ld, a gap crossed on the way back %ld\n",B,(long)evn,total,cur.empty()?"CLOSED":"open",lev,halts,vis,emp,pass);
 for(auto&x:D)printf("  deepest bounce %lld zeros: %ld cases, e.g. %s\n",x.first,x.second,DE[x.first].c_str());
 for(auto&x:E)printf("  %d empty blocks, %d in a row: %ld cases, e.g. %s\n",x.first.first,x.first.second,x.second,EE[x.first].c_str());
 for(auto&[r,w]:fit.rows){printf("  return %d: next block / return below 3, 9, 27, 81, 243, 729, larger:",r);for(long x:w.n)printf(" %ld",x);printf("; no next block %ld; smallest %.1f, %s\n",w.open,w.best,w.ex.c_str());}
 for(auto&[o,u]:fit.used)printf("  used up, h below %lld: %ld cases, z/h at least 2 in %ld, at most %.3f (z %lld, h %lld, g %lld)\n",(long long)(300*pow(3,o)+.5),u.n,u.near,u.most,u.z,u.h,u.g);}
