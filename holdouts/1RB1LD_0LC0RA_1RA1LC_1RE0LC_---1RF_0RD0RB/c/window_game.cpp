// Boundary game of 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB on the last K runs before the tail (README, "How far can
// the tail fall"). A pass from an empty run inside the window is exact; any other pass may enter in any head state.
//   window_game K MAXSTATES     prints a cycle of passes with negative total, or that there is none
// boundary game: state = last <=K runs before the tail; everything left of it is hostile. weight = change of the tail (copies)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <ctime>
using namespace std; typedef string S; // chars: run value; BIG+r for runs >= BIGT with residue r
static int K,BT; static const int T=14;
static inline int nm(int v){ return v>=BT? BT+((v-BT)%3+ (BT%3) ,(v%3)) : v; }   // BIG code = BT + v%3
static inline bool big(int c){return c>=BT;}
static inline int add(int c,int d){ if(big(c)) return BT+((c-BT)+d+3)%3; int v=c+d; return v>=BT? BT+v%3 : v; }
struct Out{S w;int dn;};
static vector<int> out_;
// run a pass over rest (window part + T ones). prefix already in out_. picks: runs popped from the unknown part. ret 0 ok,1 halt,2 need pick
static int pass(int st,int p,int e,const vector<int>&r,const int*picks,int np,int&used,vector<int>&full){
 used=0; size_t i=0,n=r.size(); auto at=[&](size_t q){return q<n?r[q]:0;}; vector<int>&o=out_;
 for(;;){ int k=at(i); i++; if(e){k=add(k,-1);} e=0;
  for(;;){ if(!st){ if(big(k)){ o.push_back(add(p,2));p=0; for(int j=0;j<=K;j++)o.push_back(2); k=k-BT; }
     while(k>=3){o.push_back(add(p,2));p=0;k-=3;}
     if(k==0){ if(!p){ int l; if(o.empty()){ if(used>=np) return 2; l=picks[used++]; } else { l=o.back();o.pop_back(); } p=add(l,2);break;} o.push_back(p); full=o; for(;i<n;i++)full.push_back(r[i]); return 0;}
     if(k==1){o.push_back(p);p=1;break;}
     if(at(i)>=1){p=add(p,4);e=1;break;} if(at(i+1)<1) return 1; o.push_back(add(p,2));p=2;i++;st=1;e=1;break; }
   else { if(k>=1){o.push_back(p);p=0;k=add(k,-1);st=0;continue;} if(at(i)>=1){p=add(p,2);e=1;st=0;break;} if(at(i+1)<1) return 1; o.push_back(p);p=2;i++;e=1;break; } } } }
static bool finish(const vector<int>&f,Out&o){ int m=f.size(); while(m>0&&f[m-1]==1)m--; o.dn=(int)f.size()-m-T; int c=max(0,m-K); o.w.assign(f.begin()+c,f.begin()+m); return true; }
static int halts=0;
static void succ(const S&w,vector<Out>&res){ res.clear(); int n=w.size(); int j=n-1; while(j>=0&&w[j])j--; vector<int> r(w.begin()+(j>=0?j+1:0),w.end()); r.insert(r.end(),T,1); vector<int> full; int used; Out o; vector<vector<int>> st;
 auto go=[&](const vector<int>&pre,int s,int p,int e){ vector<vector<int>> todo{{}}; while(!todo.empty()){ auto pk=todo.back();todo.pop_back(); out_=pre; int c=pass(s,p,e,r,pk.data(),pk.size(),used,full); if(c==1){halts++;continue;} if(c==2){ for(int a=0;a<BT+3;a++){ auto q=pk;q.push_back(a);todo.push_back(q);} continue;} finish(full,o); res.push_back(o);} };
 if(j>=1){ vector<int> pre(w.begin(),w.begin()+j-1); go(pre,0,add(w[j-1],2),0); }
 else { bool f0=!r.empty()&&r[0]==0; for(int a=0;a<BT+3;a++){ if(a>=1) go({},0,a,0); if(j<0&&a>=2&&!f0) go({},0,a,1); } if(j<0&&!f0) go({},1,2,1); }
 sort(res.begin(),res.end(),[](const Out&a,const Out&b){return a.w<b.w||(a.w==b.w&&a.dn<b.dn);}); res.erase(unique(res.begin(),res.end(),[](const Out&a,const Out&b){return a.w==b.w;}),res.end()); }
int main(int c,char**v){ K=atoi(v[1]); size_t MAX=atol(v[2]); BT=3*K+9; BT-=BT%3; 
 unordered_map<S,int> id; vector<S> st; vector<int> from,to; vector<signed char> wt; vector<long> beg; S s(K,6); id[s]=0;st.push_back(s); vector<Out> res; 
 for(size_t i=0;i<st.size();i++){ beg.push_back(to.size()); S cur=st[i]; succ(cur,res); for(auto&o:res){ auto it=id.find(o.w); int j; if(it==id.end()){ j=st.size(); id[o.w]=j; st.push_back(o.w);} else j=it->second; to.push_back(j); wt.push_back(o.dn);} if(st.size()>MAX){ printf("K %d over %zu states (expanded %zu)\n",K,st.size(),i); return 0; } }
 beg.push_back(to.size()); size_t n=st.size(); printf("K %d states %zu edges %zu halts %d\n",K,n,to.size(),halts); fflush(stdout);
 // smallest mean weight by bisection over lambda with Bellman-Ford (weights in units of 1/Q)
 vector<long> d(n); vector<int> par(n); vector<int> pe(n);
 auto neg=[&](long num,long den,bool show){ fill(d.begin(),d.end(),0); fill(par.begin(),par.end(),-1); for(int it=0;it<3000;it++){ bool ch=false; int last=-1; for(size_t i=0;i<n;i++) for(long q=beg[i];q<beg[i+1];q++){ long x=d[i]+wt[q]*den-num; if(x<d[to[q]]){ d[to[q]]=x; par[to[q]]=i; pe[to[q]]=q; ch=true; last=to[q]; } } if(!ch) return false;
     if(it%20==19||it<5){ // cycle in parent graph?
       vector<char> col(n,0); for(size_t a=0;a<n;a++){ if(col[a]) continue; int x=a; vector<int> path; while(x>=0&&!col[x]){col[x]=1;path.push_back(x);x=par[x];} if(x>=0&&col[x]==1){ if(show){ vector<int> cy; int y=x; do{cy.push_back(y);y=par[y];}while(y!=x); reverse(cy.begin(),cy.end()); int tot=0; for(int z:cy) tot+=wt[pe[z]]; printf(" cycle of %zu passes, tail %d:\n",cy.size(),tot); int cnt=0; for(int z:cy){ if(cnt++>40)break; printf("   %+d  ->",wt[pe[z]]); for(char ch2:st[z]) if(ch2) printf(" %d",(int)ch2); else printf(" ."); puts(""); } } return true; } for(int y:path) col[y]=2; } } } return true; };
 bool ng=neg(0,1,true); if(!ng){ long m=*min_element(d.begin(),d.end()); printf(" NO NEGATIVE CYCLE. lowest potential %ld\n",m); long lo=0,hi=1000; while(lo<hi){ long md=(lo+hi+1)/2; if(neg(md,1000,false)) hi=md-1; else lo=md; } printf(" mean gain per pass at least %.3f\n",lo/1000.); } }
