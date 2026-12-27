// mergefar: search for a finite automaton (FAR certificate) by merging states, and undo the merges that let in a halt.
// The automaton reads the tape left of the head from its far end. It grows one transition at a time. A new transition goes to the
// existing state whose left halves behave most like it on sample right halves; if every such choice meets a halt, it gets a new state.
// After each choice the smallest closed set of situations is brought up to date (post* of a pushdown system whose stack is the right
// half). When that set contains a halt, the merges it rests on are traced, the latest one is undone and the combination is not tried
// again. "CLOSED" is printed only when no transition is open and no halt is in the set, so the sampling cannot make it wrong.
//   g++ -O2 -o mergefar tools/c/mergefar.cpp
//   ./mergefar MACHINE MIRROR(0/1) SAMPLES STEPS MAXDIFF(0..1) MAXSTATES SEED SECONDS [WORDS(0/1)] [LOOKAHEAD]
// WORDS = 1 also samples from random tapes of the words 1111110 and 111110. SHOW=n in the environment prints the first n conflicts.
#include <bits/stdc++.h>
using namespace std;
int W[6][2],D[6][2],N[6][2];const long LEN=1<<20;vector<unsigned char>t(LEN);
bool halts(const string&l,int q,const string&r,long S){long o=LEN/2,p=o,lo=o-l.size(),hi=o+r.size();for(size_t i=0;i<l.size();i++)t[lo+i]=l[i]-'0';for(size_t i=0;i<r.size();i++)t[o+i]=r[i]-'0';bool H=false;
 for(long s=0;s<S;s++){int b=t[p];if(N[q][b]<0){H=true;break;}t[p]=W[q][b];p+=D[q][b];q=N[q][b];if(p<lo)lo=p;if(p>hi)hi=p;if(lo<9||hi>LEN-9)break;}
 memset(&t[lo],0,hi-lo+1);return H;}
struct Tp{string l,r;int q;};
Tp orbit(string l,int q,string r,long S){long o=LEN/2,p=o,lo=o-l.size(),hi=o+r.size();for(size_t i=0;i<l.size();i++)t[lo+i]=l[i]-'0';for(size_t i=0;i<r.size();i++)t[o+i]=r[i]-'0';
 for(long s=0;s<S;s++){int b=t[p];if(N[q][b]<0){q=-1;break;}t[p]=W[q][b];p+=D[q][b];q=N[q][b];if(p<lo)lo=p;if(p>hi)hi=p;}
 string a,b;for(long i=lo;i<p;i++)a+=char('0'+t[i]);for(long i=p;i<=hi;i++)b+=char('0'+t[i]);memset(&t[lo],0,hi-lo+1);
 size_t z=a.find('1');a=z==string::npos?"":a.substr(z);while(b.size()&&b.back()=='0')b.pop_back();return {a,b,q};}
// ---- automaton ----
const int MX=6000; int n=0; int dl[MX][2]; vector<pair<int,int>> pre[MX]; // preds (s,b)
string rep[MX]; vector<char> row[MX];
// nodes: 0 = final (blank right half); control(q,s)=1+18s+q ; mid(q,s,b)=1+18s+6+2q+b
inline int ctl(int q,int s){return 1+18*s+q;} inline int mid(int q,int s,int b){return 1+18*s+6+2*q+b;}
inline bool isctl(int x){return x>0&&(x-1)%18<6;}

vector<vector<int>> out[2]; vector<vector<int>> epsin;
unordered_map<uint64_t,int> E;
struct Tr{int c,x,y,p1,p2,ds,dw;}; vector<Tr> tr;
struct Wt{int q,y,i;}; vector<Wt> wait_[MX][2]; vector<pair<int,int>> wtr; vector<pair<int,int>> need;
size_t qh=0; int haltat=-1;
inline uint64_t key(int c,int x,int y){return ((uint64_t)c<<60)|((uint64_t)x<<30)|y;}
void add(int c,int x,int y,int p1=-1,int p2=-1,int ds=-1,int dw=0){if(!E.emplace(key(c,x,y),(int)tr.size()).second)return;if(c<2)out[c][x].push_back(y);else epsin[y].push_back(x);
 if(c<2&&isctl(x)&&N[(x-1)%18][c]<0&&haltat<0)haltat=tr.size();tr.push_back({c,x,y,p1,p2,ds,dw});}
int idx(int c,int x,int y){return E.at(key(c,x,y));}
void step(int i,int c,int x,int y){
 if(c==2){for(int k=0;k<2;k++)for(size_t j=0;j<out[k][y].size();j++)add(k,x,out[k][y][j],i,idx(k,y,out[k][y][j]));return;}
 for(size_t j=0;j<epsin[x].size();j++)add(c,epsin[x][j],y,i,idx(2,epsin[x][j],x));
 if(!isctl(x))return;int q=(x-1)%18,s=(x-1)/18;if(N[q][c]<0)return;int w=W[q][c],q2=N[q][c];
 if(D[q][c]>0){if(dl[s][w]>=0)add(2,ctl(q2,dl[s][w]),y,i,-1,s,w);else{if(wait_[s][w].empty())need.push_back({s,w});}
   wait_[s][w].push_back({q2,y,i});wtr.push_back({s,w});}
 else for(auto&e:pre[s]){int m=mid(q2,e.first,e.second);add(e.second,ctl(q2,e.first),m,i,-1,e.first,e.second);add(w,m,y,i,-1,e.first,e.second);}}
size_t LIM=30000000;
bool run(){while(qh<tr.size()&&haltat<0&&tr.size()<LIM){auto e=tr[qh];step(qh++,e.c,e.x,e.y);}return haltat<0;}
struct Snap{size_t t,w,nd,q;};
Snap snap(){return{tr.size(),wtr.size(),need.size(),qh};}
void undo(Snap z){while(tr.size()>z.t){auto e=tr.back();tr.pop_back();E.erase(key(e.c,e.x,e.y));if(e.c<2)out[e.c][e.x].pop_back();else epsin[e.y].pop_back();}
 while(wtr.size()>z.w){auto&p=wtr.back();wait_[p.first][p.second].pop_back();wtr.pop_back();}need.resize(z.nd);qh=z.q;haltat=-1;}
bool setT(int s,int w,int u){dl[s][w]=u;pre[u].push_back({s,w});
 for(size_t k=0;k<wait_[s][w].size();k++){auto x=wait_[s][w][k];add(2,ctl(x.q,u),x.y,x.i,-1,s,w);}
 for(int q=0;q<6;q++)for(int c=0;c<2;c++)if(N[q][c]>=0&&D[q][c]<0){int x=ctl(q,u);size_t k=out[c][x].size();for(size_t i=0;i<k;i++){int y=out[c][x][i];int id=idx(c,x,y);if((size_t)id>=qh)continue;int m=mid(N[q][c],s,w);add(w,ctl(N[q][c],s),m,id,-1,s,w);add(W[q][c],m,y,id,-1,s,w);}}
 return run();}
void unsetT(int s,int w,int u,Snap z){undo(z);dl[s][w]=-1;pre[u].pop_back();}
// the transitions a halt rests on
set<pair<int,int>> blame(){set<pair<int,int>>R;vector<int>st{haltat};unordered_set<int>sn{haltat};while(!st.empty()){auto e=tr[st.back()];st.pop_back();if(e.ds>=0)R.insert({e.ds,e.dw});for(int p:{e.p1,e.p2})if(p>=0&&sn.insert(p).second)st.push_back(p);}return R;}
bool look(int K,size_t from,set<pair<int,int>>&bl){struct U{int s,w,u;Snap z;};vector<U>us;bool ok=true;int n0=n;size_t h=from;
 for(int k=0;k<K&&ok;k++){size_t e=need.size();for(;h<e&&ok;h++){auto [s,w]=need[h];if(dl[s][w]>=0)continue;if(n>=MX-2)break;Snap z=snap();int u=n++;dl[u][0]=dl[u][1]=-1;us.push_back({s,w,u,z});ok=setT(s,w,u);}}
 if(!ok)bl=blame();
 for(size_t i=us.size();i--;)unsetT(us[i].s,us[i].w,us[i].u,us[i].z);n=n0;return ok;}
int main(int c,char**a){const char*T=a[1];bool mir=atoi(a[2]);for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*x=T+q*7+b*3;W[q][b]=x[0]=='1';D[q][b]=(x[1]=='R')!=mir?1:-1;N[q][b]=x[0]=='-'?-1:x[2]-'A';}
 int nc=atoi(a[3]);long S=atol(a[4]);double th=atof(a[5]);int maxn=atoi(a[6]);mt19937 g(atoi(a[7]));double sec=atof(a[8]);long OS=200000;int words=c>9?atoi(a[9]):0;int K=c>10?atoi(a[10]):0;
 out[0].resize(18*MX+1);out[1].resize(18*MX+1);epsin.resize(18*MX+1);
 vector<pair<int,string>>CS;{set<pair<int,string>>cs;for(int k=0;k<100*nc&&(int)cs.size()<nc;k++){Tp x;if(words&&k%2){string l="101",r;int m=4+g()%5;for(int i=0;i<m;i++)l+=g()%2?"1111110":"111110";m=g()%6;for(int i=0;i<m;i++)r+=g()%2?"1111110":"111110";r=string(1,l.back())+r;l.pop_back();x=orbit(l,4,r,g()%OS);}
   else x=orbit("",0,"",exp((g()%100000)/1e5*log((double)OS)));if(x.q>=0)cs.insert({x.q,x.r});}CS.assign(cs.begin(),cs.end());}
 auto mk=[&](string r){rep[n]=r;dl[n][0]=dl[n][1]=-1;row[n].clear();for(auto&x:CS)row[n].push_back(halts(r,x.first,x.second,S));return n++;};
 mk("");dl[0][0]=0;pre[0].push_back({0,0});add(0,0,0);add(2,ctl(0,0),0);run();

 size_t nh=0;auto t0=time(0);long tries=0,conf=0;int best=0;
 struct Lv{int s,w,u;bool nw;Snap z;size_t nh;};vector<Lv>st;map<string,int>ids;auto rid=[&](int v){return ids.emplace(rep[v],(int)ids.size()).first->second;};
 typedef array<int,3> T3;map<T3,vector<vector<T3>>>cl;map<pair<int,int>,int>cur; // current merges (rid s,w)->rid v
 map<string,vector<char>>rows;auto rowof=[&](const string&r)->const vector<char>&{auto it=rows.find(r);if(it!=rows.end())return it->second;vector<char>v;for(auto&x:CS)v.push_back(halts(r,x.first,x.second,S));return rows[r]=v;};
 map<string,int>dist;double lastt=0;
 while(nh<need.size()){auto [s,w]=need[nh];if(dl[s][w]>=0){nh++;continue;}
  string r=rep[s]+char('0'+w);const auto&ru=rowof(r);vector<pair<int,int>>cand;for(int v=0;v<n;v++){int d=0;const auto&rv=rowof(rep[v]);for(size_t i=0;i<CS.size();i++)d+=ru[i]!=rv[i];if(d<=th*CS.size())cand.push_back({d,-v});}
  sort(cand.begin(),cand.end());int pick=-1;int rs=rid(s);
  for(auto&e:cand){int v=-e.second;T3 k{rs,w,rid(v)};bool bad=false;auto it=cl.find(k);if(it!=cl.end())for(auto&cz:it->second){bool all=true;for(auto&x:cz)if(x!=k){auto f=cur.find({x[0],x[1]});if(f==cur.end()||f->second!=x[2]){all=false;break;}}if(all){bad=true;break;}}
   if(!bad){pick=v;break;}}
  Snap z=snap();bool nw=pick<0;if(nw){if(n>=maxn){printf("max states\n");break;}pick=n++;rep[pick]=r;dl[pick][0]=dl[pick][1]=-1;}else cur[{rs,w}]=rid(pick);
  st.push_back({s,w,pick,nw,z,nh});tries++;set<pair<int,int>>bl;bool ok=setT(s,w,pick);if(!ok)bl=blame();else if(!nw||tries%8==0)ok=look(K,nh,bl);
  if(ok)nh++;else{conf++;vector<T3>cz;int lev=-1;for(size_t i=0;i<st.size();i++)if(!st[i].nw&&bl.count({st[i].s,st[i].w})){cz.push_back({rid(st[i].s),st[i].w,rid(st[i].u)});lev=i;}
   if(lev<0){puts("halt without merges");return 1;}for(auto&x:cz)cl[x].push_back(cz);if(getenv("SHOW")&&conf<=atoi(getenv("SHOW"))){printf("conflict:");for(size_t i=0;i<st.size();i++)if(!st[i].nw&&bl.count({st[i].s,st[i].w}))printf("  %s+%d=%s",rep[st[i].s].c_str(),st[i].w,rep[st[i].u].c_str());puts("");}
   while((int)st.size()>lev){auto&e=st.back();if(!e.nw)cur.erase({rid(e.s),e.w});unsetT(e.s,e.w,e.u,e.z);nh=e.nh;if(e.nw)n--;st.pop_back();}}
  if(n>best||time(0)-t0>lastt+9){best=max(best,n);if(time(0)-t0>lastt+9||best%200==0){lastt=time(0)-t0;printf("%d states (most %d), %zu merges, %ld tries, %ld conflicts, open %zu, edges %zu, %lds last %s\n",n,best,cur.size(),tries,conf,need.size()-nh,tr.size(),(long)(time(0)-t0),rep[n-1].substr(0,150).c_str());fflush(stdout);}}
  if(tr.size()>=LIM||time(0)-t0>sec){printf("limit: %d states, open %zu, edges %zu\n",n,need.size()-nh,tr.size());return 1;}}
 if(nh>=need.size()&&haltat<0){printf("CLOSED mir=%d states %d edges %zu time %ld\n",mir,n,tr.size(),(long)(time(0)-t0));for(int s=0;s<n;s++)printf("%d,%d%s",dl[s][0],dl[s][1],s+1<n?";":"\n");}
}
