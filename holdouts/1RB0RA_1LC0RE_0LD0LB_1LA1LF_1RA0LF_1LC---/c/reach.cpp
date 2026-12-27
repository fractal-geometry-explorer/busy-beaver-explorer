//   g++ -O2 -std=c++17 -o reach reach.cpp
// All tapes that the machine can reach when a run of LO or more cells is known only mod 4 (and may become short at any
// moment), as long as the tape has at most MR runs.  Nothing is merged.  Tells whether one of them halts.
//   ./reach LO MR MAXSTATES [START [PATHFILE]]    (MD=8 in the environment: remainders mod 8 instead of 4)
//   With PATHFILE: stops at the first halt and writes the way there: one line per
//                                              choice, "state head | runs left | runs right" (checked by py/way_check.py)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
using namespace std;typedef uint64_t u64;typedef uint32_t u32;
static const char*M="1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---";enum{A,B,C,D,E,F};
static int LO,MR,MD=4;struct R{int b,n;};struct Cf{vector<R> L,Q;int st,h;};
static int cl(long n){return n<LO?n:LO+((n-LO)%MD);}static int eb(int b,int n){return b^((n-1)&1);}
struct Set{vector<u64> t;size_t n=0,m;Set(){t.assign(1<<20,0);m=(1<<20)-1;}bool ins(u64 k){if(!k)k=1;size_t i=k&m;while(t[i]){if(t[i]==k)return false;i=(i+1)&m;}t[i]=k;if(++n*10>m*7){vector<u64> o;o.swap(t);m=m*2+1;t.assign(m+1,0);for(u64 x:o)if(x){size_t j=x&m;while(t[j])j=(j+1)&m;t[j]=x;}}return true;}};
static u64 hs(const string&s){u64 h=1469598103934665603ull;for(char c:s){h^=(unsigned char)c;h*=0x9E3779B97F4A7C15ull;h^=h>>29;}h*=0xBF58476D1CE4E5B9ull;return h^(h>>32);}
static string enc(const Cf&c){string s;s.push_back((char)(c.st*2+c.h+1));s.push_back((char)(c.L.size()+1));for(auto&r:c.L)s.push_back((char)(r.b*32+r.n));for(auto&r:c.Q)s.push_back((char)(r.b*32+r.n));return s;}
static Cf dec(const string&s){Cf c;int x=s[0]-1;c.st=x/2;c.h=x&1;int l=s[1]-1;for(size_t i=2;i<s.size();i++){R r{s[i]>>5,s[i]&31};((int)i-2<l?c.L:c.Q).push_back(r);}return c;}
static void mL(Cf&c,int b,int n){if(!c.L.empty()){R&t=c.L.back();if(eb(t.b,t.n)!=b){t.n=(t.n>=LO||n>=LO)?LO+((t.n+n)%MD):cl(t.n+n);return;}}else if(b==0){if(n>=LO){fprintf(stderr,"lead\n");n=LO+((n-1)%MD);}else n--;b=1;if(!n)return;}c.L.push_back({b,n});}
static void mR(Cf&c,int b,int n){int e=eb(b,n);if(!c.Q.empty()){R&t=c.Q.back();if(t.b!=e){t.b=b;t.n=(t.n>=LO||n>=LO)?LO+((t.n+n)%MD):cl(t.n+n);return;}}else if(e==0){if(n>=LO)n=LO+((n-1)%MD);else n--;if(!n)return;}c.Q.push_back({b,n});}
// returns 0 halt, 1 one successor (c changed), 2 two successors (d also)
static int step(Cf&c,Cf&d){int st=c.st,h=c.h;
  if(st==A&&!c.Q.empty()&&c.Q.back().b!=h&&c.Q.back().n>=4){int n=c.Q.back().n,k=n>=LO?LO+((n%MD)&~3):n&~3,r=n&3;if(r)c.Q.back().n=r;else c.Q.pop_back();mL(c,1-h,k);return 1;}
  if(((st==B&&!h)||(st==C&&h))&&!c.L.empty()){R&t=c.L.back();if(eb(t.b,t.n)==1-h&&t.n>=2){int n=t.n,k=n>=LO?LO+((n%MD)&~1):n&~1;if(n&1)t.n=1;else c.L.pop_back();mR(c,h,k);return 1;}}
  const char*x=M+7*st+3*h;if(x[2]=='-')return 0;int w=x[0]-'0';c.st=x[2]-'A';
  if(x[1]=='R'){mL(c,w,1);if(c.Q.empty()){c.h=0;return 1;}R&t=c.Q.back();c.h=t.b;t.b^=1;if(t.n==1){c.Q.pop_back();return 1;}if(t.n==LO){t.n=LO+MD-1;d=c;d.Q.back().n=LO-1;return 2;}t.n--;return 1;}
  mR(c,w,1);if(c.L.empty()){c.h=0;return 1;}R&t=c.L.back();c.h=eb(t.b,t.n);if(t.n==1){c.L.pop_back();return 1;}if(t.n==LO){t.n=LO+MD-1;d=c;d.L.back().n=LO-1;return 2;}t.n--;return 1;}
int main(int c,char**v){LO=atoi(v[1]);MR=atoi(v[2]);if(getenv("MD"))MD=atoi(getenv("MD"));if(LO%MD||MD%4||LO+MD>32){puts("LO must be a multiple of MD, MD of 4, LO + MD at most 32");return 1;}size_t mx=atol(v[3]);Set S;vector<string> st;vector<u32> sid,par;string blob;vector<size_t> off;const char*PF=c>5?v[5]:nullptr;auto put=[&](const string&e,u32 p){if(PF){sid.push_back(off.size());off.push_back(blob.size());blob+=e;blob.push_back(0);par.push_back(p);}st.push_back(e);};Cf s{{},{},c>4?v[4][0]-'A':A,0};put(enc(s),~0u);S.ins(hs(st[0]));size_t done=0,cut=0,halts=0,ts=0;vector<size_t> tl(64);
  while(!st.empty()&&S.n<mx){Cf x=dec(st.back());st.pop_back();u32 me=~0u;if(PF){me=sid.back();sid.pop_back();}done++;Cf d;
    for(int k=0;;k++){int r=step(x,d);if(!r){if(PF){FILE*f=fopen(PF,"w");vector<u32> w;for(u32 i=me;i!=~0u;i=par[i])w.push_back(i);for(size_t i=w.size();i--;){Cf y=dec(string(blob.c_str()+off[w[i]]));fprintf(f,"%c %d |",'A'+y.st,y.h);for(auto&z:y.L)fprintf(f," %d",z.n);fprintf(f," |");for(int j=y.Q.size();j--;)fprintf(f," %d",y.Q[j].n);fputs("\n",f);}fclose(f);printf("way of %zu choices written, %zu states seen\n",w.size(),S.n);return 0;}if(halts++<5){printf("HALT: L");for(auto&z:x.L)printf(" %d",z.n);printf(" | %c%d | R",'A'+x.st,x.h);for(int i=x.Q.size();i--;)printf(" %d",x.Q[i].n);puts("");}break;}
      if((int)(x.L.size()+x.Q.size())>MR){cut++;break;}
      bool stop=r==2||k>=60||(x.st==A&&x.L.empty()&&x.h==0);if(!stop)continue;
      string e=enc(x);if(S.ins(hs(e)))put(e,me);if(r==2){e=enc(d);if(S.ins(hs(e)))put(e,me);}break;}}
  printf("LO %d runs <= %d: %s, %zu states, cut %zu, halts %zu\n",LO,MR,st.empty()?"all seen":"stopped",S.n,cut,halts);}
