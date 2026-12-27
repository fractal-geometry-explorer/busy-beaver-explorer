// Coverage-guided search for REAL low blocks: X >= M everywhere, generations F(X), F(F(X)), ... up to K.
// Keeps X when some generation shows a 5-window (with an entry below M) not seen before in that generation class, or a new low.
// usage: fuzz M K N SEC SEED
#include "forced.h"
#include <unordered_set>
#include <chrono>
#include <map>
typedef unsigned long long u64;
int main(int c,char**v){int M=atoi(v[1]),K=atoi(v[2]),N=atoi(v[3]);double sec=atof(v[4]);mt19937_64 g(atoi(v[5]));auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 struct E{vector<int>x;int low;int r;};vector<E> pool;vector<vector<int>> byLow(20);unordered_set<u64> seen;vector<int> gl(K+1,0);map<int,pair<vector<int>,int>> best;long runs=0,cnt[20]={0};double nxt=10;
 auto rv=[&]{int z=g()%4;return z<2?(int)(g()%3):z==2?(int)(g()%8):(int)(g()%26);};
 while(el()<sec){vector<int>x;int r;if(pool.size()<50||g()%200==0){x.resize(N);for(auto&t:x)t=rv();r=g()%10;}else{
   auto sel=[&]()->E&{ // half the time one of the lower ones
     if(g()%3){int l=0;for(int q=19;q>0;q--)if(!byLow[q].empty()){l=q;if(g()%2)break;}auto&b=byLow[l];if(!b.empty())return pool[b[g()%3?b.size()-1-g()%min<size_t>(b.size(),200):g()%b.size()]];}
     return pool[g()%pool.size()];};
   E&a=sel();x=a.x;r=a.r;int k=1+g()%4;while(k--){int i=g()%N;switch(g()%7){case 0:x[i]=rv();break;case 1:x[i]=max(0,x[i]+(int)(g()%7)-3);break;case 2:{x.erase(x.begin()+i);x.push_back(rv());break;}case 3:{x.insert(x.begin()+i,rv());x.pop_back();break;}
     case 4:{E&b=sel();int L=5+g()%35,j=g()%N;for(int q=0;q<L&&i+q<N&&j+q<N;q++)x[i+q]=b.x[j+q];break;}case 5:{E&b=sel();int s=g()%N;auto y=b.x;for(int q=i;q<N;q++)x[q]=y[(q-i+s)%N];break;}case 6:{int j=g()%N;x[i]=x[j];}}}
   if(g()%30==0)r=g()%10;}
  vector<int>a=x,o;for(auto&t:a)t+=M;bool keep=false;int low=0;runs++;for(int k=1;k<=K;k++){if(!runf(M,r,a,o)){printf("NORMAL SHAPE LOST gen %d\n",k);low=-19;keep=true;gl[k]=-99;break;}u64 q=0;int n=0;for(size_t i=0;i<o.size();i++){int d=o[i]-M;low=min(low,d);if(d<gl[k]){gl[k]=d;keep=true;}int s=min(max(d,-20),3)+20;q=(q<<5|s)&((1ULL<<25)-1);if(++n>=5){bool neg=false;int nn=0,sm=0;for(int j=0;j<5;j++){int e=(int)(q>>(5*j)&31)-20;if(e<0){neg=true;nn++;sm-=e;}}if(neg&&(nn>=2||sm>=4)){if(seen.insert(q).second){keep=true;}}}}a=o;}
  if(keep){int l=min(19,-low);pool.push_back({x,low,r});byLow[l].push_back(pool.size()-1);cnt[l]++;if(!best.count(low))best[low]={x,r};}
  if(el()>nxt){printf("t %.0f runs %ld pool %zu windows %zu lowest by gen:",el(),runs,pool.size(),seen.size());for(int k=1;k<=K;k++)printf(" %d",gl[k]);puts("");fflush(stdout);nxt*=1.7;}}
 auto it=best.begin();printf("lowest %d, r %d, X:",it->first,it->second.second);for(int t:it->second.first)printf(" %d",t);puts("");vector<int>a=it->second.first,o;for(auto&t:a)t+=M;for(int k=1;k<=K;k++){runf(M,it->second.second,a,o);printf("gen %d:",k);for(int t:o)printf(" %d",t-M);puts("");a=o;}}
