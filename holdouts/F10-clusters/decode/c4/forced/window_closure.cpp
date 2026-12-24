#include "forced.h"
#include <set>
#include <map>
#include <unordered_map>
#include <chrono>
// closure of a window language: start from all sequences >=m, capped at m+B (cap = "large"); add l-windows of F(sequence) and resample. m fixed.
typedef unsigned long long u64;
int main(int c,char**v){int m=atoi(v[1]),l=atoi(v[2]),B=atoi(v[3]);double sec=atof(v[4]);mt19937 g(atoi(v[5]));if(l>11){puts("window length at most 11 (6 bits per symbol)");return 1;}const int OFF=20;int N=70;
 // node = l-1 symbols; map node -> list of next symbols
 auto sym=[&](int t){return min(t-m,B)+OFF;}; unordered_map<u64,vector<int>> nx; long W=0; int seen=0;
 auto has=[&](u64 k,int s)->bool{ // windows all>=OFF always allowed
   auto it=nx.find(k);bool all=s>=OFF;u64 q=k;for(int i=0;i<l-1;i++){if((int)(q&63)<OFF)all=false;q>>=6;}if(all)return true;if(it==nx.end())return false;for(int x:it->second)if(x==s)return true;return false;};
 u64 mask=(1ULL<<(6*(l-1)))-1;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 long runs=0;int fl=0;double nextp=1;long dead=0;vector<u64> starts;
 while(el()<sec){ vector<int>S;u64 k=0;for(int i=0;i<l-1;i++){int s=OFF+(g()%3?g()%3:g()%(B+1));S.push_back(s);k=(k<<6|s)&mask;}
   while((int)S.size()<N){auto it=nx.find(k);bool all=true;u64 q=k;for(int i=0;i<l-1;i++){if((int)(q&63)<OFF)all=false;q>>=6;}int s=-1;
     if(it!=nx.end()&&(!all||g()%2))s=it->second[g()%it->second.size()];else if(all)s=OFF+(g()%3?g()%3:g()%(B+1));if(s<0){dead++;break;}S.push_back(s);k=(k<<6|s)&mask;}
   if((int)S.size()<20)continue;
   vector<int>T,o;for(int s:S)T.push_back(s-OFF==B?m+B+(int)(g()%25):m+s-OFF);bool ok=runf(m,g()%8,T,o);runs++;if(!ok){printf("m %d l %d: ABNORMAL after %.0fs, windows %ld floor %d\n",m,l,el(),W,fl);return 0;}
   u64 kk=0;for(size_t i=0;i<o.size();i++){int s=sym(o[i]);if(s<0||o[i]-m<-18){printf("m %d l %d B %d: FLOOR RUNAWAY after %.1fs windows %ld\n",m,l,B,el(),W);return 0;}fl=min(fl,o[i]-m);if((int)i>=l-1&&!has(kk,s)){nx[kk].push_back(s);W++;}kk=(kk<<6|s)&mask;}
   if(el()>nextp){printf("  m %d l %d t %.0f runs %ld windows %ld floor %d\n",m,l,nextp,runs,W,fl);nextp*=3;}
 }
 printf("m %d l %d B %d: END runs %ld windows %ld floor %d dead %ld\n",m,l,B,runs,W,fl,dead);}
