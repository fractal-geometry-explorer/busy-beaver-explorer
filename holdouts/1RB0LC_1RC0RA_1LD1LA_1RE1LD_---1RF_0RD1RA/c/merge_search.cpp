// merge_search N CAP RM RC OC ZC TB TC RS SEED SECONDS MAXRIGHT
// random search in the abstract system: run concretely, now and then replace the right side by another reachable one of the same DFA state
#include <bits/stdc++.h>
using namespace std; const char*M="1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA";
#include "right_dfa.h"
mt19937 g;
string cls(const string&R){ S s{0,0,0,0,{},{},0}; for(int i=R.size()-1;i>=0;i--)s=step(s,R[i]-48); string o; auto p=[&](int x){o+=char(48+x);}; p(s.st);p(s.oc);p(s.cur);p(s.gap);p(s.rl); for(auto&x:s.v)for(int y:x)p(y); o+="|"; for(int y:s.tl)p(y); return o; }
struct P{string L;int q;string R;int par;string from;int depth;};
int main(int c,char**v){ int*A[]={&N,&CAP,&RM,&RC,&OC,&ZC,&TB,&TC,&RS}; for(int i=1;i<=9;i++)*A[i-1]=atoi(v[i]); g.seed(atoi(v[10])); double T0=atof(v[11]); int MR=c>12?atoi(v[12]):34;
 unordered_map<string,vector<string>>G; unordered_set<string>sR,sP; vector<P>pop; auto reg=[&](const string&R){ if((int)R.size()>MR||!sR.insert(R).second)return; G[cls(R)].push_back(R); };
 auto rnd=[&](size_t n){return (size_t)(g()%n);};
 static unsigned char t[4000];
 auto trim=[&](int h,int lo,int hi,string&L,string&R){ L.clear();R.clear(); int a=lo; while(a<h&&!t[a])a++; for(int i=a;i<h;i++)L+=char('0'+t[i]); int b=hi; while(b>=h&&!t[b])b--; for(int i=h;i<=b;i++)R+=char('0'+t[i]); };
 auto sim=[&](const string&L,int q,const string&R,int lim,int par,int depth,const string&from,double pr)->int{ memset(t,0,sizeof t); int h=2000,lo=h-L.size(),hi=h+R.size(); for(size_t i=0;i<L.size();i++)t[lo+i]=L[i]-'0'; for(size_t i=0;i<R.size();i++)t[h+i]=R[i]-'0'; string a,b;
   for(int n=0;n<lim;n++){ const char*e=M+q*7+t[h]*3; if(e[2]=='-')return n; if(g()<pr*4294967295.0){ trim(h,lo,hi,a,b); reg(b); if(a.size()<30&&(int)b.size()<=MR&&pop.size()<4000000){ string k=a+char('A'+q)+b; if(sP.insert(k).second)pop.push_back({a,q,b,par,from,depth}); } } t[h]=e[0]-'0'; h+=e[1]=='R'?1:-1; q=e[2]-'A'; lo=min(lo,h);hi=max(hi,h); if(h<5||h>3990)return -1; } return -1; };
 sim("",0,"",200000,-1,0,"",0.05); size_t base=pop.size(); auto t0=chrono::steady_clock::now(); long it=0; int bd=99;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T0){ it++; if(it%4000000==0)fprintf(stderr,"it %ld pop %zu cl %zu\n",it,pop.size(),G.size()); size_t i=rnd(3)?rnd(pop.size()):(pop.size()-1-rnd(min<size_t>(pop.size(),20000))); if(pop[i].depth+1>=bd)continue; auto&gg=G[cls(pop[i].R)]; if(gg.size()<2)continue; string R2=gg[rnd(gg.size())]; if(R2==pop[i].R)continue; string L=pop[i].L;int q=pop[i].q; int d=pop[i].depth;
   int n=sim(L,q,R2,120+rnd(400),i,d+1,R2,0.02); if(n>=0){ bd=d+1; printf("HALT depth %d (it %ld, classes %zu)\n",bd,it,G.size()); vector<array<string,3>>ch; string r2=R2; int j=i; while(j>=0){ ch.push_back({pop[j].L+" "+char('A'+pop[j].q),pop[j].R,r2}); r2=pop[j].from; j=pop[j].par; if(r2.empty())break; } for(auto it=ch.rbegin();it!=ch.rend();++it)printf("   %s> %s  ->  %s\n",(*it)[0].c_str(),(*it)[1].c_str(),(*it)[2].c_str()); printf("   halts after %d\n",n); } }
 printf("%d %d %d %d %d: it %ld pop %zu classes %zu\n",N,CAP,RM,RC,OC,it,pop.size(),G.size()); }
