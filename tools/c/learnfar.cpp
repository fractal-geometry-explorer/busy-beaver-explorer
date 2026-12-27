// learnfar: learn a finite automaton for one half of the tape from false paths to a halt, for any machine.
// The other half is kept exact. A class of tape halves is a leaf of a tree of tests (exact half, state, head cell, a few cells). A shortest
// abstract path from blank tape to a halt is walked back to the step where a real half and its class behave differently; that test splits the
// class. When no path is left among exact halves of up to ML cells, the automaton gets a full closure check (saturation, as in finite automata
// reduction); CLOSED is printed only if it passes. The tests only guide the search, so they cannot make CLOSED wrong. Not a checked proof.
//   g++ -O3 -march=native -o learnfar tools/c/learnfar.cpp && ./learnfar MACHINE MIRROR(0/1) SECONDS
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;typedef string S;
int TB=22;int W[6][2],D[6][2],N[6][2];long CAP=20000;
vector<array<int,2>>B;int SK=-1;struct T{u L;int s,b;S pre;};vector<T>ts;
long hits=0;
bool halts(u L,int s,int b,const S&r){static thread_local vector<char>t;static thread_local vector<int>qb;static thread_local int lo=0,hi=-1;if(t.empty()){t.assign(1<<17,0);qb.assign(1<<17,0);}const int O=1<<16;
 int x=O;lo=O-64;hi=O+r.size()+1;for(int i=0;i<64;i++)t[O-1-i]=L>>i&1;t[O]=b;for(size_t i=0;i<r.size();i++)t[O+1+i]=r[i]-'0';bool h=0;{int q=0;for(size_t i=r.size();i--;){q=B[q][r[i]-'0'];qb[O+1+i]=q;}if(q==SK)h=1;}
 if(!h)
 for(long i=0;i<CAP;i++){int c=t[x],q=N[s][c];if(q<0){h=1;break;}t[x]=W[s][c];if(D[s][c]<0){int e=B[x>=hi?0:qb[x+1]][t[x]];if(x>=hi)qb[x+1]=0;qb[x]=e;if(e==SK){h=1;break;}}x+=D[s][c];s=q;if(x<lo)lo=x;if(x>hi){hi=x;qb[x]=0;qb[x+1]=0;}if(lo<9||hi>(1<<17)-9)break;}
 memset(&t[lo],0,hi-lo+1);return h;}
vector<S>rep;vector<array<int,2>>d;vector<vector<array<int,2>>>pre;
S strip(S w){while(w.size()&&w.back()=='0')w.pop_back();return w;}
struct Nd{int t,c[2],leaf;};vector<Nd>tr;vector<int>leafof; // discrimination tree: every test splits one class in two
unordered_map<S,int>pos;vector<int>root;
int bc(const S&w){int q=0;for(size_t i=w.size();i--;)q=B[q][w[i]-'0'];return q;}
int sift(const S&w){auto e=pos.find(w);if(e==pos.end()){int b=bc(w);if(root[b]<0){root[b]=tr.size();tr.push_back({-1,{0,0},(int)rep.size()});leafof.push_back(root[b]);rep.push_back(w);}e=pos.emplace(w,root[b]).first;}int n=e->second;while(tr[n].t>=0){const T&t=ts[tr[n].t];n=tr[n].c[halts(t.L,t.s,t.b,t.pre+w)];}e->second=n;return tr[n].leaf;}
void split(int q,const S&w,const T&t){ts.push_back(t);bool h=halts(t.L,t.s,t.b,t.pre+rep[q]);int n=leafof[q],z=rep.size();rep.push_back(w);tr.push_back({-1,{0,0},q});tr.push_back({-1,{0,0},z});tr[n].t=ts.size()-1;tr[n].c[h]=tr.size()-2;tr[n].c[!h]=tr.size()-1;leafof[q]=tr.size()-2;leafof.push_back(tr.size()-1);}
int sinkq=-1;void build(){d.clear();for(size_t i=0;i<rep.size();i++){array<int,2>a;for(int c=0;c<2;c++)a[c]=sift(strip(S(1,'0'+c)+rep[i]));d.push_back(a);}sinkq=-1;
 pre.assign(rep.size(),{});for(size_t i=0;i<d.size();i++)for(int c=0;c<2;c++)pre[d[i][c]].push_back({(int)i,c});}
struct K{u L;int q;int par;char s,b;};
int cls(const S&w){int q=0;for(size_t i=w.size();i--;)q=d[q][w[i]-'0'];return q;}
// full check: least fixpoint of the situations that can reach a halt, as an NFA over (class, state); the exact half is read as a word
bool closed(){int n=d.size();if(n>1500)return 0;int m=6*n+1,Wd=(m+63)/64,AC=m-1;typedef vector<u>V;vector<V>X[2];for(auto&x:X)x.assign(m,V(Wd,0));auto s1=[&](int b,int a,int x){X[b][a][x>>6]|=1ull<<(x&63);};
 s1(0,AC,AC);s1(1,AC,AC);struct J{int s,b,w,s2;};vector<J>bk;for(int s=0;s<6;s++)for(int b=0;b<2;b++){if(N[s][b]<0){for(int q=0;q<n;q++)s1(b,6*q+s,AC);continue;}if(D[s][b]<0)for(int q=0;q<n;q++)s1(b,6*q+s,6*d[q][W[s][b]]+N[s][b]);else bk.push_back({s,b,W[s][b],N[s][b]});}
 bool ch=1;while(ch){ch=0;for(auto&j:bk)for(int q=0;q<n;q++)for(int e=0;e<2;e++){V z(Wd,0);const V&a=X[e][6*q+j.s2];for(int i=0;i<Wd;i++)for(u y=a[i];y;y&=y-1){const V&g=X[j.w][i*64+__builtin_ctzll(y)];for(int k=0;k<Wd;k++)z[k]|=g[k];}V&t=X[j.b][6*d[q][e]+j.s];for(int k=0;k<Wd;k++)if(z[k]&~t[k]){t[k]|=z[k];ch=1;}}}
 vector<char>ok(m,0);ok[AC]=1;for(bool g=1;g;){g=0;for(int x=0;x<m;x++)if(!ok[x])for(int y=0;y<m;y++)if(ok[y]&&(X[0][x][y>>6]>>(y&63)&1)){ok[x]=1;g=1;break;}}
 return d[0][0]==0&&!ok[0];}
int main(int c,char**v){S M=v[1];bool MIR=atoi(v[2]);double sec=atof(v[3]);int ML=8;size_t mx=2000000;CAP=5000;for(int s=0;s<6;s++)for(int b=0;b<2;b++){S x=M.substr(s*7+3*b,3);W[s][b]=x[0]=='1';D[s][b]=(x[1]=='R')!=MIR?1:-1;N[s][b]=x[2]=='-'?-1:x[2]-'A';}
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};B={{0,0}};
 vector<K>Q;vector<int>tab;u mask;double lastp=0;
 root.assign(1,-1);sift("");
 for(int it=0;;it++){build();
  // BFS
  Q.clear();if(tab.empty())tab.assign(1<<TB,-1);else fill(tab.begin(),tab.end(),-1);mask=tab.size()-1;int hit=-1;
  auto add=[&](u L,int s,int b,int q,int p){if(L>>ML)return;u h=(L*0x9E3779B97F4A7C15ull)^((u)(q*12+s*2+b)*0xC2B2AE3D27D4EB4Full);h^=h>>29;h*=0xBF58476D1CE4E5B9ull;h^=h>>32;for(h&=mask;tab[h]>=0;h=(h+1)&mask){K&k=Q[tab[h]];if(k.L==L&&k.q==q&&k.s==s&&k.b==b)return;}tab[h]=Q.size();Q.push_back({L,q,p,(char)s,(char)b});};
  add(0,0,0,0,-1);
  for(size_t i=0;i<Q.size()&&Q.size()<mx;i++){K k=Q[i];int s2=N[k.s][k.b];if(s2<0||k.q==sinkq){hit=i;break;}if(D[k.s][k.b]>0){for(auto&p:pre[k.q])add(k.L<<1|W[k.s][k.b],s2,p[1],p[0],i);}else add(k.L>>1,s2,k.L&1,d[k.q][W[k.s][k.b]],i);}
  if(hit<0){bool ex=Q.size()<mx;if(closed()){printf("%s %d CLOSED states %zu tests %zu %.1fs\n",v[1],MIR,rep.size(),ts.size(),el());for(size_t i=0;i<d.size();i++)printf("%d,%d%s",d[i][0],d[i][1],i+1<d.size()?";":"\n");return 0;}
   if(!ex||ML>=60||el()>sec){printf("%s %d open ML %d states %zu %.0fs%s\n",v[1],MIR,ML,rep.size(),el(),ex?"":" nodes");return 0;}ML+=2;continue;}
  vector<int>P;for(int j=hit;j>=0;j=Q[j].par)P.push_back(j);reverse(P.begin(),P.end());
  // backward
  S r=rep[Q[hit].q];bool done=0;
  auto dist=[&](const K&k,const S&w){// k config halts with w, rep of its class does not: walk along w
    S cur=w;int n=w.size();vector<int>q(n+1);q[n]=0;for(int i=n;i--;)q[i]=d[q[i+1]][w[i]-'0'];
    // words w[0..i)+rep(q[i]) : i=n halts, i=0 does not
    int lo=0,hi=n;auto o=[&](int i){return halts(k.L,k.s,k.b,w.substr(0,i)+rep[q[i]]);};while(hi-lo>1){int m=(lo+hi)/2;if(o(m))hi=m;else lo=m;}
    split(q[lo],strip(S(1,w[lo])+rep[q[lo+1]]),{k.L,k.s,k.b,w.substr(0,lo)});};
  for(int j=(int)P.size()-2;j>=0&&!done;j--){K a=Q[P[j]],b=Q[P[j+1]];int w=W[a.s][a.b];
   if(D[a.s][a.b]>0){r=S(1,'0'+b.b)+r;}
   else{char wc='0'+w;S x=r.empty()?"":r.substr(1);char f=r.empty()?'0':r[0];if(f==wc&&cls(x)==a.q){r=x;continue;}
     S uu=S(1,wc)+rep[a.q];if(halts(b.L,b.s,b.b,uu)){r=rep[a.q];continue;}
     if(halts(b.L,b.s,b.b,rep[b.q]))split(b.q,strip(uu),{b.L,b.s,b.b,""});else dist(b,r);done=1;}}
  if(!done){if(halts(Q[P[0]].L,Q[P[0]].s,Q[P[0]].b,"")){printf("%s %d HALTS\n",v[1],MIR);return 0;}dist(Q[P[0]],r);}
  if(el()>sec||rep.size()>4000){printf("%s %d open ML %d states %zu %.0fs\n",v[1],MIR,ML,rep.size(),el());return 0;}}
}
