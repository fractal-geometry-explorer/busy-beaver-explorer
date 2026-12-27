// The counter's word map read cell by cell instead of round by round (README, "Rounds as letters that pass through the cells").
//
// Every round is a letter R sent into the word from the left. A cell reads the letters one after the other and hands letters on, so the
// letters that arrive at cell k are a stream S_k, and S_(k+1) depends on S_k alone. A stream is a list of blocks (h,E): h letters e, then
// one letter E; the last block is repeated for ever. One step passes the stream through the next blank cells (4 of them if h >= 1).
//
//   letterstreams check L          the streams of the three starts, first 400 cells, against a plain letter-by-letter run of L rounds
//   letterstreams run K            K steps for the three starts; longest list, last block
//   letterstreams far N K          N streams (h,R),(h,R),.. with h random below 3^5 .. 3^30, K steps each
//   letterstreams tight SEC H      lists that keep the pair table with as little to spare as possible, all counts from about H up
//   letterstreams words SEC LEN    least constants for rules on blocks up to LEN apart, grown until SEC seconds are over
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef unsigned long long u64; typedef long long ll;
struct B{ll h;char E;bool operator==(const B&o)const{return h==o.h&&E==o.E;}};
typedef vector<B> L; struct Halt{};
static inline const char* PRE(char l){switch(l){case'e':return"";case'F':return"0";case'G':return"00";case'D':return"001";case'R':return"1";case'P':return"10";case'Q':return"100";case'W':return"1001";}return"";}
static inline char INV(const string&p){static const pair<const char*,char>T[]={{"",'e'},{"0",'F'},{"00",'G'},{"001",'D'},{"1",'R'},{"10",'P'},{"100",'Q'},{"1001",'W'}};for(auto&t:T)if(p==t.first)return t.second;abort();}
static const char*RU[][3]={{"000","001",""},{"0011","0010",""},{"01","01","e"},{"0010","0001","e"},{"1000","0101","e"},{"101","01","eR"},{"10011","01000",""},{"10010","01","eD"}};
static string one(char l,const string&w,string&em){string p=PRE(l);size_t i=0;for(;;){
  for(auto&r:RU)if(p==r[0]){string rest=w.substr(i);for(const char*c=r[2];*c;c++)rest=one(*c,rest,em);return string(r[1])+rest;}
  if(p.size()>=2&&p[0]=='1'&&p[1]=='1')throw Halt();
  if(i==w.size()){em+=INV(p);return "";}
  p+=w[i++];}}
struct Out{L o;ll h=0;void e(ll n){h+=n;}void ev(char c){if(c=='e')h++;else{o.push_back({h,c});h=0;}}};
static bool toks(const string&w,vector<int>&t){t.clear();size_t i=0;while(i<w.size()){if(w.compare(i,2,"01")==0&&i+2<=w.size()){t.push_back(3);i+=2;}
  else if(i+4<=w.size()){int d=w.compare(i,4,"0001")==0?0:w.compare(i,4,"0011")==0?1:w.compare(i,4,"0010")==0?2:-1;if(d<0)return false;t.push_back(d);i+=4;}else return false;}return true;}
static void hits(ll h,string&w,Out&o){static const char*D[]={"0001","0011","0010"};vector<int>t;while(h){if(toks(w,t)){string r;for(int x:t){if(x==3)r+="01";else{ll s=h+x;h=s/3;r+=D[s%3];}}w=r;o.e(h);return;}
  string em;w=one('e',w,em);h--;for(char c:em)o.ev(c);}}
static void feed(const B&b,string&w,Out&o){hits(b.h,w,o);string em;w=one(b.E,w,em);for(char c:em)o.ev(c);}
static int cellsN(const B&b){if(b.h)return 4;switch(b.E){case'R':return 3;case'D':return 1;case'F':return 2;case'W':return 1;case'Q':return 1;case'P':return 2;case'G':return 1;}return 4;}
// returns false on halt
static bool step(const L&s,L&r){string w(cellsN(s[0]),'0');Out o;try{for(auto&b:s)feed(b,w,o);for(int g=0;;g++){string w0=w;feed(s.back(),w,o);if(w==w0)break;if(g>40)abort();}
  feed(s.back(),w,o); /* once more: the block before may still hold letters e left over from the time the cells changed */}catch(Halt&){return false;}
  r=o.o;
  while(r.size()>1&&r[r.size()-2]==r.back())r.pop_back();return true;}
// ---- lists that keep the pair table
static int tight(double T,int H){int seed=1,slackx=0;mt19937_64 g(seed);auto R=[&](int n){return (ll)(g()%n);};
 auto id=[](char E){return E=='R'?0:E=='D'?1:2;};
 int La[3][3]={{-4,-2,-1},{-4,-2,-1},{1,1,1}},Fi[3][3]={{-5,-3,-1},{-7,-5,-4},{-2,-2,-2}};
 clock_t t0=clock();ll n=0,st=0,hl=0;while(double(clock()-t0)/CLOCKS_PER_SEC<T){L s;s.push_back({H+R(81),"RDF"[R(3)]});int m=2+R(9);
  while((int)s.size()<m){B b=s.back();char E="RRDF"[R(4)];ll l=b.h*(b.E=='R'?1:3)+(s.size()==1?Fi:La)[id(b.E)][id(E)];if(l<0)l=0;static const int X[]={0,0,0,0,1,1,2,3};s.push_back({l+X[R(slackx?8:4)]+(R(12)==0?R(40):0),E});}
  s.push_back({s.back().h*3+100,'R'});L s0=s,r;n++;for(int k=0;k<200;k++){st++;if(!step(s,r)){hl++;if(hl<4){printf("HALT step %d:",k);for(auto&b:s0)printf(" %lld%c",b.h,b.E);printf(" | before:");for(size_t i=0;i<s.size()&&i<9;i++)printf(" %lld%c",s[i].h,s[i].E);puts("");}break;}s=r;if(s.size()>400)break;}}
 printf("H=%d lists %lld steps %lld halts %lld\n",H,n,st,hl); return 0;}
// ---- rules on blocks up to WL apart
int WL=3;const char LT[]="RDFWGPQ";static int id(char c){return strchr(LT,c)-LT;}static const int w3[]={1,3,3,1,3,1,1};
const ll NO=LLONG_MIN/4;typedef vector<ll> V;static int P7[8];
static string sh(const L&s){string r;for(auto&b:s)r+=to_string(b.h)+b.E+" ";return r;}
// key: f + 2*( e2 + 7*(len-1 + 8*wordcode))
static inline size_t key(int f,int len,int code,int e2){return f+2*(e2+7*((len-1)+4*(size_t)code));}
static bool relax(V&T,const L&r,vector<pair<size_t,ll>>*ch=0){bool c=false;for(size_t i=0;i+1<r.size();i++){ll m=r[i].h;int code=0;for(int len=1;len<=WL&&i+len<r.size();len++){int e=id(r[i+len-1].E);code=code*7+e;m*=w3[e];if(m>(1ll<<55))break;ll d=m-r[i+len].h;ll&q=T[key(i==0,len,code,id(r[i+len].E))];if(d>q){if(ch)ch->push_back({key(i==0,len,code,id(r[i+len].E)),d});q=d;c=true;}}}return c;}
static int words(double TT,int wl){WL=wl;int NS=20;size_t N=2*7*4*(size_t)pow(7,WL)+100;V T(N,NO);set<pair<ll,char>>S;ll LM[7]={0};
 mt19937_64 g0(1);for(int i=0;i<4000;i++){L s={{(ll)(g0()%(u64)pow(3,4+i%26)),'R'}},r;for(int k=0;k<500;k++){step(s,r);s=r;L q=s;q.push_back(q.back());q.push_back(q.back());q.push_back(q.back());relax(T,q);S.insert({min<ll>(s[0].h,40),s[0].E});for(auto&b:s)LM[id(b.E)]=max(LM[id(b.E)],b.h);}}
 V T0=T;double t0=omp_get_wtime();ll tot=0,hl=0;vector<ll>chg((int)TT+2);map<int,ll>when;map<int,string>ex;
 #pragma omp parallel num_threads(4)
 {mt19937_64 g(7+omp_get_thread_num());auto R=[&](int n){return(ll)(g()%n);};V M;vector<pair<ll,char>>SS;double syn=-1;ll LL[7];
  while(omp_get_wtime()-t0<TT){if(omp_get_wtime()-syn>0.1){
   #pragma omp critical
   {M=T;SS.assign(S.begin(),S.end());memcpy(LL,LM,sizeof LM);}syn=omp_get_wtime();}
   auto p=SS[R(SS.size())];L s;s.push_back({p.first<40?p.first:40+R(80),p.second});int m=2+R(7);int tr=0;
   while((int)s.size()<m&&tr++<40){int e2=R(3)?R(3):R(7);ll l=0;bool ok=true;int n=s.size();
     for(int len=1;len<=WL&&len<=n&&ok;len++){int code=0;ll mm=s[n-len].h;for(int t=n-len;t<n;t++){int e=id(s[t].E);code=code*7+e;mm*=w3[e];}ll k=M[key(n==len,len,code,e2)];if(k==NO)ok=false;else l=max(l,mm-k);}
     if(!ok)continue;static const int X[]={0,0,0,0,1,1,2,3};if(e2>2){if(l>LL[e2])continue;s.push_back({l,LT[e2]});}else s.push_back({l+X[R(8)]+(R(10)==0?R(40):0),LT[e2]});}
   if(s.size()<2)continue;
   L a=s,r,o;int k;bool h=false;for(k=0;k<NS;k++){L a2=a;if(k==0)a2.push_back({a.back().h*3+100,'R'});if(!step(a2,r)){h=true;break;}if(k==0){/* tail block is ours only as a cap */o=r;}a=r;}
   if(h){
    #pragma omp critical
    {hl++;when[k]++;string z=sh(s);if(!ex.count(k)||z.size()<ex[k].size())ex[k]=z;}continue;}
   if(o.size()>1)o.pop_back(); // the last output block comes from the cap
   #pragma omp critical
   {tot++;if(relax(T,o))chg[(int)(omp_get_wtime()-t0)]++;S.insert({min<ll>(o[0].h,40),o[0].E});for(auto&b:o)if(id(b.E)>2)LM[id(b.E)]=max(LM[id(b.E)],b.h);}
  }}
 printf("lists %lld halting %lld letters W%lld G%lld P%lld Q%lld\nchanges per 5 s:",tot,hl,LM[3],LM[4],LM[5],LM[6]);for(size_t i=0;i+5<=chg.size();i+=5)printf(" %lld",accumulate(&chg[i],&chg[i]+5,0ll));puts("");
 for(auto&w:when)printf("halt at step %d: %lld  e.g. %s\n",w.first,w.second,ex[w.first].c_str());
 for(int f=0;f<2;f++)for(int a=0;a<3;a++){for(int b=0;b<3;b++)printf(" %d%c%c %lld->%lld",f,LT[a],LT[b],T0[key(f,1,a,b)],T[key(f,1,a,b)]);puts("");}
 for(int len=2;len<=WL;len++){ll mx=NO;int cd=0,cb=0,cf=0;for(int f=0;f<2;f++)for(int code=0;code<P7[0]+(int)pow(7,len);code++)for(int b=0;b<7;b++){ll x=T[key(f,len,code,b)];if(x>mx){mx=x;cd=code;cb=b;cf=f;}}string w;for(int i=0,q=cd;i<len;i++){w=string(1,LT[q%7])+w;q/=7;}printf("length %d: largest constant %lld at %d%s>%c;  RR>R %lld RRR>R %lld\n",len,mx,cf,w.c_str(),LT[cb],T[key(0,2,0,0)],T[key(0,3,0,0)]);} return 0;}

static const char*START[3]={"","001","01001"},*NAME[3]={"1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB","1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---","1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---"};
static L first(int i){L s={{0,'R'}};string w=START[i];if(w.empty())return s;Out o;for(int g=0;;g++){string w0=w;feed(s[0],w,o);if(w==w0)break;if(g>40)abort();}feed(s[0],w,o);L r=o.o;while(r.size()>1&&r[r.size()-2]==r.back())r.pop_back();return r;}
static int check(int rounds){int cells=0,cmp=0;for(int i=0;i<3;i++){L s=first(i),r;string st;{string w=START[i];for(int k=0;k<rounds;k++){string em;w=one('R',w,em);st+=em;}}
  for(;;){string exp;for(size_t j=0;exp.size()<st.size();j++){const B&b=s[min(j,s.size()-1)];exp+=string(min<ll>(b.h,(ll)st.size()),'e')+b.E;}
   // the finite run may leave the last letters inside a cell, so only what it has handed on is compared
   if(exp.compare(0,st.size(),st)!=0){printf("DIFFERENT start %d after %d cells\n",i,cells);return 1;}cmp++;
   int n=cellsN(s[0]);if(cells>=400)break;string w(n,'0'),t;for(char c:st){string em;w=one(c,w,em);t+=em;}st=t;cells+=n;if(!step(s,r)){puts("halt");return 1;}s=r;}}
 printf("check: %d streams, %d cells, all equal\n",cmp,cells);return 0;}
static int runs(ll K){for(int i=0;i<3;i++){L s=first(i),r;size_t mx=0;ll cells=0;for(ll k=0;k<K;k++){cells+=cellsN(s[0]);if(!step(s,r)){printf("%s: HALT at step %lld\n",NAME[i],k);return 1;}s=r;mx=max(mx,s.size());}
  printf("%s: %lld steps (%lld cells), no halt; longest list %zu blocks, last block %lld%c\n",NAME[i],K,cells,mx,s.back().h,s.back().E);}return 0;}
static int far(int N,int K){mt19937_64 g(5);ll st=0,hl=0;size_t mx=0;for(int i=0;i<N;i++){L s={{(ll)(g()%(u64)pow(3,5+i%26)),'R'}},r;for(int k=0;k<K;k++){st++;if(!step(s,r)){hl++;break;}s=r;mx=max(mx,s.size());}}
 printf("far: %d streams, %lld steps, %lld halts, longest list %zu blocks\n",N,st,hl,mx);return 0;}
int main(int c,char**v){string m=c>1?v[1]:"";auto A=[&](int i,double d){return c>i?atof(v[i]):d;};
 if(m=="check")return check(A(2,200));if(m=="run")return runs(A(2,300000));if(m=="far")return far(A(2,800),A(3,1500));
 if(m=="tight")return tight(A(2,30),A(3,30));if(m=="words")return words(A(2,45),A(3,3));puts("modes: check run far tight words (see the top of the file)");return 2;}
