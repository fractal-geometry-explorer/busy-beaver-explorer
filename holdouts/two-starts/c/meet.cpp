// Do two runs from blank tape ever have a common configuration (up to a shift, the renaming and the mirror)?
//   meet STEPS < PAIRS        lines "M N RENAMING MIRROR", as for near.cpp
// Every configuration has a hash (tape relative to the head, state). A run keeps its first 2,000 hashes and then those divisible by
// 1024, so two runs that join keep the same ones from then on. A negative result covers the steps run and no more.
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
using namespace std;typedef unsigned long long u64;typedef __uint128_t u128;const u64 P=(1ULL<<61)-1;
static u64 mul(u64 a,u64 b){u128 x=(u128)a*b;u64 r=(x&P)+(u64)(x>>61);return r>=P?r-P:r;}
static u64 pw(u64 a,u64 e){u64 r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
const u64 C[6]={0x123456789abcdefULL,0xfedcba987654321ULL,0x5a5a1234deadbeULL,0x77f3e1c9a55aa1ULL,0x1c0ffee0ddba11ULL,0x9e3779b97f4a7cULL};
struct T{int w[12],d[12],n[12];};
T parse(const string&s){T t;for(int i=0;i<12;i++){const char*p=&s[i/2*7+3*(i&1)];if(p[2]=='-'){t.n[i]=-1;t.w[i]=0;t.d[i]=1;}else{t.w[i]=p[0]-'0';t.d[i]=p[1]=='R'?1:-1;t.n[i]=p[2]-'A';}}return t;}
const u64 B=1234567890123457ULL;const u64 IB=pw(B,P-2);
// hash of config relative to head; states renamed by q; mir flips
vector<pair<u64,long>> run(T t,const int*q,bool mir,long steps,bool&halt){vector<char>tp(4000001,0);long p=2000000;int s=0;u64 h=0,bp=1,ib=1;vector<pair<u64,long>>o;halt=false;
 for(long i=0;i<steps;i++){u64 g=mul(h,ib);g=(g+C[q[s]])%P;g=mul(g,0x1f3a5c7e9b1d2f4bULL%P);if(!(g%1024)||i<2000)o.push_back({g,i});
  int k=2*s+tp[p];if(t.n[k]<0){halt=true;break;}if(t.w[k]!=tp[p]){if(t.w[k]){h+=bp;if(h>=P)h-=P;}else h=h>=bp?h-bp:h+P-bp;tp[p]=t.w[k];}
  int d=t.d[k];p+=d;if(p<2||p>3999998)break;if((d>0)!=mir){bp=mul(bp,B);ib=mul(ib,IB);}else{bp=mul(bp,IB);ib=mul(ib,B);}s=t.n[k];}
 sort(o.begin(),o.end());return o;}
int main(int c,char**v){long st=atof(v[1]);vector<array<string,4>>L;array<string,4>a;while(cin>>a[0]>>a[1]>>a[2]>>a[3])L.push_back(a);atomic<int>nx{0};vector<string>out(L.size());auto w=[&]{for(int i;(i=nx++)<(int)L.size();){int q[6],id[6]={0,1,2,3,4,5};for(int j=0;j<6;j++)q[j]=L[i][2][j]-'A';bool h1,h2;auto x=run(parse(L[i][0]),q,0,st,h1),y=run(parse(L[i][1]),id,L[i][3]=="1",st,h2);
  long n=0,fx=-1,fy=-1;for(size_t a=0,b=0;a<x.size()&&b<y.size();){if(x[a].first<y[b].first)a++;else if(x[a].first>y[b].first)b++;else{n++;if(fx<0||x[a].second<fx){fx=x[a].second;fy=y[b].second;}a++;b++;}}
  char s[300];sprintf(s,"%s %s shared %ld of %zu first at %ld %ld%s%s",L[i][0].c_str(),L[i][1].c_str(),n,x.size(),fx,fy,h1?" M halts":"",h2?" N halts":"");out[i]=s;}};vector<thread>t;for(int i=0;i<4;i++)t.emplace_back(w);for(auto&x:t)x.join();for(auto&s:out)puts(s.c_str());}
