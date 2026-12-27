// forced-trip model: pairs (n,z), trips per visit chosen by caller; returns the payoff (n1+1)/2 of every front block
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <algorithm>
#include <cmath>
using namespace std; typedef long long ll; const int INF=1<<28; struct P{int n,z;};
struct Q{ vector<P> R,L; // R.back() = first
 void trip(){ for(;;){ if(R.empty())R.push_back({0,INF}); P a=R.back();
   if(!(a.n&1)){a.n+=3; if(a.z<INF){a.z--; if(!a.z){R.pop_back();R.back().n+=a.n;return;}} R.back()=a;return;}
   if(a.z==2){L.push_back(a);R.pop_back();continue;}
   R.pop_back();
   if(a.z==1){ if(R.back().n==1){ if(R.back().z<INF)R.back().z++; } else {R.back().n--;R.push_back({1,1});} R.push_back({a.n,2});return;}
   if(a.z==3)R.back().n+=3; else R.push_back({3,a.z>=INF?INF:a.z-3}); R.push_back({a.n,2});return; } }
 void trips(int t){ while(t--){ trip(); // back up one pair is enough: a trip changes only at the stop, but the pair before may merge
     } while(!L.empty()){R.push_back(L.back());L.pop_back();} }
 // visit: returns payoff or -1
 int front(){ size_t N=R.size(); if(N<3)return -1; P a=R[N-1],b=R[N-2]; if(!(a.n&1)||a.z!=2||b.n!=1||b.z!=2||a.n<3)return -1; return (a.n+1)/2; }
 void pop(){ R.pop_back();R.pop_back();R.back().n+=5; }
 void init(int m,int res){ R.clear();L.clear(); int w=(m+2)/3; vector<P> v; for(int j=1;j<=w;j++){int n=2*m-1-6*(j-1); if(n<1)n=1; v.push_back({n,2});v.push_back({1,2});} for(int i=0;i<res;i++)v.push_back({3,2}); v.push_back({3,INF}); for(size_t i=v.size();i-->0;)R.push_back(v[i]); }
};
// run forced sequence; out = payoffs; returns false if abnormal shape
static bool runf(int m,int res,const vector<int>&T,vector<int>&out){ Q q;q.init(m,res);out.clear(); for(int t:T){int f=q.front(); if(f<0){out.push_back(0);return false;} out.push_back(f); q.pop(); q.trips(t);} return true; }
