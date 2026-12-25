// All left parts of the tape of 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA--- up to the first gap of B or more zeros, at cycle starts.
//
// Starts with the word of cycle 13 of the machine's own run and tries both odd remainders (1 and 3 zeros left) of the gap behind the part.
// The gap of B or more zeros is taken as the main gap with an inexhaustible block behind it.  All smaller gaps are exact.  If the list ends, it is
// complete.  Counted are halts, second visits to the first word within one cycle, cycles in which state D meets an empty block on the way back
// (then the head turns left for a moment), how deep it goes, and whether it ever crosses a whole gap there.  The last lines count the cycles by
// the number of blocks that are exactly empty when the way back starts, and by the longest row of neighbouring ones among them.
// build: g++ -O2 -pthread -o leftparts leftparts.cpp
// usage: leftparts B       (1000: 1 second, 3000: 10 seconds, 10000: 1 minute and 1 GB)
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
      if(q==3){if(bs.size()==1)break;if(n>0){if(n>MAINB/2){/* joined with main */break;}if(phase==2){size_t ix=l.size()-(l.size()&&l.back()>0);while(gs.size()&&gs.back().first>=ix)gs.pop_back();gs.push_back({ix,2*n-1});}pushz(2*n-2);push(1);push(1);push(1);push(0);bs.pop_back();continue;}else if(phase==2)R.emp++;}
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
 const int NS=64;vector<unordered_set<string>> seen(NS);vector<mutex> mx(NS);vector<string> cur={pk(l)};seen[0].insert("");size_t total=1;hash<string> H;seen[H(cur[0])%NS].insert(cur[0]);
 long halts=0,vis=0,pass=0,emp=0;map<Z,long> D;map<Z,string> DE;map<pair<int,int>,long> E;map<pair<int,int>,string> EE;mutex g;int lev=0;atomic<long> evn{0};
 while(cur.size()){vector<string> nx;vector<thread> th;atomic<size_t> ix{0};
  for(int t=0;t<4;t++)th.emplace_back([&]{vector<string> my;map<Z,long> d;map<Z,string> de;map<pair<int,int>,long> e;map<pair<int,int>,string> ee;long h=0,vi=0,pa=0,em=0;while(true){size_t a=ix.fetch_add(256);if(a>=cur.size())break;for(size_t i=a;i<min(cur.size(),a+256);i++)for(int r:{1,3}){W w=up(cur[i]);Res R=cyc(w,r);if(R.st){h++;continue;}if(R.visits>1)vi++;if(npass)pa++;{int k=0,run=0,best=0;for(Z b:bs0){run=b==0?run+1:0;k+=b==0;best=max(best,run);}if(k&&!e[{k,best}]++)ee[{k,best}]=sh(up(cur[i]))+" with "+to_string(r)+" left";}if(R.emp){em++;if(!d[depth]++)de[depth]=sh(up(cur[i]));}cut(w,B);if(!odd)evn++;string s=pk(w);size_t k=H(s)%NS;bool nw;{lock_guard<mutex> q(mx[k]);nw=seen[k].insert(s).second;}if(nw)my.push_back(s);}}
    lock_guard<mutex> q(g);halts+=h;vis+=vi;pass+=pa;emp+=em;for(auto&x:d){if(!D[x.first])DE[x.first]=de[x.first];D[x.first]+=x.second;}for(auto&x:e){if(!E[x.first])EE[x.first]=ee[x.first];E[x.first]+=x.second;}for(auto&s:my)nx.push_back(move(s));});
  for(auto&t:th)t.join();total+=nx.size();cur.swap(nx);lev++;if(total>60000000){puts("TOO MANY");break;}}
 printf("B %lld: even gaps %ld, %zu words %s after %d levels, halts %ld, second visits %ld, with empty blocks %ld, a gap crossed on the way back %ld\n",B,(long)evn,total,cur.empty()?"CLOSED":"open",lev,halts,vis,emp,pass);
 for(auto&x:D)printf("  deepest bounce %lld zeros: %ld cases, e.g. %s\n",x.first,x.second,DE[x.first].c_str());
 for(auto&x:E)printf("  %d empty blocks, %d in a row: %ld cases, e.g. %s\n",x.first.first,x.first.second,x.second,EE[x.first].c_str());}
