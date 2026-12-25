#include "k52.h"
#include <cstdio>
#include <random>
#include <time.h>
using namespace std; typedef uint64_t u64;typedef __int128 i128;typedef unsigned __int128 u128;
int main(){ mt19937_64 g(5); K52::V dg,out; int bad=0,neg=0;
 for(int it=0;it<60000;it++){ int nt=1+g()%26; int h=g()%26; vector<vector<u64>> k(nt),d(nt); K52::Term t[32]; vector<i128> a(nt); int mode=g()%3;
  for(int j=0;j<nt;j++){ size_t n=g()%40+(j==0?40:0); k[j].resize(n); for(auto&x:k[j])x=mode==0?g():mode==1?~0ULL:(g()&1?0:~0ULL); size_t nd=K52::unpack(d[j],k[j].data(),n); u64 c=g()>>(12+5); if(j==0)c=c|(1ULL<<46); if(j==0&&it%5==0)c=1; t[j]={d[j].data(),nd,c}; }
  // reference: schoolbook with 128-bit
  auto ref=[&](i128 delta,vector<u64>&r)->bool{ size_t L=84;r.assign(L,0);i128 c=delta; for(size_t l=0;l<L;l++){ i128 lo=(i128)(u64)c,hi=c>>64; for(int j=0;j<nt;j++)if(l<k[j].size()){u128 p=(u128)k[j][l]*t[j].a; if(j%2==0){lo+=(u64)p;hi+=(u64)(p>>64);}else{lo-=(u64)p;hi-=(u64)(p>>64);}} r[l]=(u64)lo;c=hi+(lo>>64);} return c>=0; };
  vector<u64> r; int64_t dl=(int64_t)(g()>>4)*(g()&1?1:-1)>>(g()%50); ref(dl,r); u64 lowb=h?r[0]&((1ULL<<h)-1):0; dl-=lowb; bool ok=ref(dl,r);
  int e=K52::run(out,dg,t,nt,dl,h); if(!ok){neg++; if(e!=0&&e!=-1){bad++;} continue;}
  if(e!=1){bad++;if(bad<5)printf("e=%d nt %d h %d\n",e,nt,h);continue;} vector<u64> s(r.size());for(size_t l=0;l<r.size();l++)s[l]=h?(r[l]>>h)|(l+1<r.size()?r[l+1]<<(64-h):0):r[l]; while(!s.empty()&&!s.back())s.pop_back(); if(s!=out){bad++;if(bad<5)printf("diff nt %d h %d %zu %zu\n",nt,h,s.size(),out.size());} }
 printf("bad %d (negative cases %d)\n",bad,neg);
 // speed
 size_t n=8000; vector<vector<u64>> k(26,vector<u64>(n)),d(26);K52::Term t[26];for(int j=0;j<26;j++){for(auto&x:k[j])x=g();size_t nd=K52::unpack(d[j],k[j].data(),n);t[j]={d[j].data(),nd,(g()>>18)};}t[0].a|=1ULL<<51; for(int j=1;j<26;j++)t[j].a>>=4;
 clock_t c0=clock();for(int z=0;z<2000;z++)K52::run(out,dg,t,26,0,0);double s=(clock()-c0)/1e6;printf("kernel %.2f ns per word per 25 phases\n",s/2000/n*1e9); c0=clock();for(int z=0;z<20000;z++)K52::unpack(d[z%26],k[z%26].data(),n);printf("unpack %.2f ns/word\n",(clock()-c0)/1e6/20000/n*1e9); }
