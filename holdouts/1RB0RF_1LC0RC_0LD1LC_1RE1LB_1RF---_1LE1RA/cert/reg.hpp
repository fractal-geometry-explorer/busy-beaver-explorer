// regular sets of tapes, read from the wall leftwards. letter 0 = '1', letter 1 = 's'
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> VI;struct LH{size_t operator()(unsigned long long x)const{x^=x>>31;x*=0x9e3779b97f4a7c15ULL;return x^(x>>29);}};template<class V>using UM=unordered_map<unsigned long long,V,LH>;
struct VH{size_t operator()(const VI&v)const{size_t h=v.size();for(int x:v)h=(h^(size_t)(x+0x9e37))*0x100000001b3ULL;return h^(h>>29);}};
struct Dfa{vector<array<int,2>> t;vector<char> a;bool empty()const{return t.empty();}int size()const{return t.size();}};
struct Nfa{vector<vector<pair<int,int>>> e;vector<char> acc;VI st;int add(){e.push_back({});acc.push_back(0);return e.size()-1;}
 void path(int u,const string&o,int v){ // letters then eps to v
  for(char c:o){int w=add();e[u].push_back({c=='1'?0:1,w});u=w;} e[u].push_back({-1,v});}};
struct Part{int z;VI E,L,S,F,P,W_,M;vector<int> w;void init(int n){z=n?1:0;E.resize(n);L.resize(n);S.assign(n,0);F.resize(n+1);P.resize(n+1);M.assign(n+1,0);for(int i=0;i<n;i++)E[i]=L[i]=i;if(z){F[0]=0;P[0]=n;}w.clear();}
 void mark(int e){int s=S[e],i=L[e],j=F[s]+M[s];E[i]=E[j];L[E[i]]=i;E[j]=e;L[e]=j;if(!M[s]++)w.push_back(s);}
 void split(){while(w.size()){int s=w.back(),j=F[s]+M[s];w.pop_back();if(j==P[s]){M[s]=0;continue;}if(M[s]<=P[s]-j){F[z]=F[s];P[z]=F[s]=j;}else{P[z]=P[s];F[z]=P[s]=j;}for(int i=F[z];i<P[z];i++)S[E[i]]=z;M[s]=M[z++]=0;}}};
static Dfa minim(const vector<array<int,2>>&t,const vector<char>&a){ // Valmari
 int n=t.size();VI hd(n+1,0);for(int i=0;i<n;i++)for(int c=0;c<2;c++)if(t[i][c]>=0)hd[t[i][c]+1]++;for(int i=0;i<n;i++)hd[i+1]+=hd[i];VI rv(hd[n]),pp(hd.begin(),hd.end()-1);for(int i=0;i<n;i++)for(int c=0;c<2;c++)if(t[i][c]>=0)rv[pp[t[i][c]]++]=i;
 vector<char> live(n,0);VI st;for(int i=0;i<n;i++)if(a[i]){live[i]=1;st.push_back(i);}
 while(st.size()){int s=st.back();st.pop_back();for(int k=hd[s];k<hd[s+1];k++){int p=rv[k];if(!live[p]){live[p]=1;st.push_back(p);}}}
 Dfa r;if(!n||!live[0])return r;
 VI id(n,-1),bk;for(int i=0;i<n;i++)if(live[i]){id[i]=bk.size();bk.push_back(i);}int m=bk.size();
 VI T,H;vector<char> lb;for(int c=0;c<2;c++)for(int i=0;i<m;i++){int x=t[bk[i]][c];if(x>=0&&live[x]){T.push_back(i);H.push_back(id[x]);lb.push_back(c);}}int e=T.size();
 Part B,C;B.init(m);for(int i=0;i<m;i++)if(a[bk[i]])B.mark(i);B.split();
 C.init(e);if(e){int k=0;while(k<e&&lb[k]==0)k++;if(k<e&&k>0){for(int i=0;i<k;i++)C.mark(i);C.split();}}
 VI ih(m+1,0),in(e);for(int i=0;i<e;i++)ih[H[i]+1]++;for(int i=0;i<m;i++)ih[i+1]+=ih[i];{VI q(ih.begin(),ih.end()-1);for(int i=0;i<e;i++)in[q[H[i]]++]=i;}
 int b=1,c=0;while(c<C.z){for(int i=C.F[c];i<C.P[c];i++)B.mark(T[C.E[i]]);B.split();c++;while(b<B.z){for(int i=B.F[b];i<B.P[b];i++){int s=B.E[i];for(int k=ih[s];k<ih[s+1];k++)C.mark(in[k]);}C.split();b++;}}
 int k=B.z;VI ord(k,-1),q;int s0=B.S[id[0]];ord[s0]=0;q.push_back(s0);
 for(size_t i=0;i<q.size();i++){int s=bk[B.E[B.F[q[i]]]];array<int,2> d={-1,-1};for(int c=0;c<2;c++){int x=t[s][c];if(x>=0&&live[x]){int y=B.S[id[x]];if(ord[y]<0){ord[y]=q.size();q.push_back(y);}d[c]=ord[y];}}r.t.push_back(d);r.a.push_back(a[s]);}
 return r;}
size_t LIMIT=3000000;
static Dfa det(const Nfa&N){
 int n=N.e.size();vector<int> mark(n,0);int stamp=0;
 auto clo=[&](VI&S){stamp++;VI o;VI st;for(int s:S)if(mark[s]!=stamp){mark[s]=stamp;st.push_back(s);}
  while(st.size()){int s=st.back();st.pop_back();bool imp=N.acc[s];for(auto&p:N.e[s]){if(p.first<0){if(mark[p.second]!=stamp){mark[p.second]=stamp;st.push_back(p.second);}}else imp=true;}if(imp)o.push_back(s);}
  sort(o.begin(),o.end());return o;};
 unordered_map<VI,int,VH> num;vector<const VI*> q;vector<array<int,2>> t;vector<char> a;
 VI s=N.st;VI c0=clo(s);q.push_back(&num.emplace(c0,0).first->first);
 for(size_t i=0;i<q.size();i++){const VI&S=*q[i];char ac=0;VI nx[2];for(int s:S){ac|=N.acc[s];for(auto&p:N.e[s])if(p.first>=0)nx[p.first].push_back(p.second);}
  array<int,2> d={-1,-1};for(int c=0;c<2;c++)if(nx[c].size()){VI k=clo(nx[c]);if(k.empty())continue;auto it=num.emplace(k,(int)q.size());if(it.second)q.push_back(&it.first->first);d[c]=it.first->second;}
  t.push_back(d);a.push_back(ac);if(q.size()>LIMIT)throw 7;}
 return minim(t,a);}
static Dfa uni(const Dfa&A,const Dfa&B){if(A.empty())return B;if(B.empty())return A;Nfa N;for(int i=0;i<A.size()+B.size();i++)N.add();
 for(int i=0;i<A.size();i++){N.acc[i]=A.a[i];for(int c=0;c<2;c++)if(A.t[i][c]>=0)N.e[i].push_back({c,A.t[i][c]});}
 int o=A.size();for(int i=0;i<B.size();i++){N.acc[o+i]=B.a[i];for(int c=0;c<2;c++)if(B.t[i][c]>=0)N.e[o+i].push_back({c,o+B.t[i][c]});}
 N.st={0,o};return det(N);}
static bool subset(const Dfa&A,const Dfa&B){if(A.empty())return true;if(B.empty())return false;unordered_set<unsigned long long,LH> S={0};vector<pair<int,int>> st={{0,0}};
 while(st.size()){auto p=st.back();st.pop_back();if(A.a[p.first]&&!B.a[p.second])return false;for(int c=0;c<2;c++){int x=A.t[p.first][c];if(x<0)continue;int y=B.t[p.second][c];if(y<0)return false;if(S.insert(((unsigned long long)x<<32)|y).second)st.push_back({x,y});}}return true;}
// transducer: step(ts,letter char) -> list of (out,ts); end(ts)->list of out
typedef vector<pair<string,int>> Outs;
template<class F,class G> static Dfa image(const Dfa&A,const Outs&init,F step,G end){
 Nfa N;if(A.empty())return Dfa();unordered_map<long long,int> id;vector<pair<int,int>> todo;int fin=N.add();N.acc[fin]=1;
 auto node=[&](int q,int ts){long long k=((long long)q<<20)|ts;auto it=id.find(k);if(it!=id.end())return it->second;int v=N.add();id[k]=v;todo.push_back({q,ts});return v;};
 for(auto&p:init){int u=N.add();N.st.push_back(u);int v=node(0,p.second);N.path(u,p.first,v);}
 for(size_t i=0;i<todo.size();i++){auto [q,ts]=todo[i];int u=id[((long long)q<<20)|ts];
  for(int c=0;c<2;c++)if(A.t[q][c]>=0)for(auto&p:step(ts,c?'s':'1')){int v=node(A.t[q][c],p.second);N.path(u,p.first,v);}
  if(A.a[q])for(auto&o:end(ts))N.path(u,o,fin);}
 return det(N);}
// stage 2: 0='a',1='b'
static string feed(int&s,const char*l){string o;for(;*l;l++){if(s==0){if(*l=='1')o+='s';else{o+='1';s=1;}}else{if(*l=='1')o+='1';else{o+='s';s=0;}}}return o;}
static vector<string> endL(int s){return {feed(s,"1")};}
static Dfa cross(const Dfa&A){ // states 0,1: s2 ; 2: 'z'
 return image(A,{{"",2}},[](int ts,char a)->Outs{if(ts==2){if(a=='s')return{{"1",2}};return{{"11s",0}};}int s=ts;string o=feed(s,a=='1'?";":"1");return{{o,s}};},
  [](int ts)->vector<string>{if(ts==2)return{"111"};return endL(ts);});}
// round: 0 c,1 i,2 h, L: 8+s2+2*pos+4*mg
static string Lf(int&s,int&mg,char c){if(mg){if(c==';'){mg=0;return feed(s,"11");}return feed(s,"1");}char b[2]={c,0};return feed(s,b);}
static Dfa round_(const Dfa&A,int wall){
 Outs in;if(wall==0)in={{"",0}};else if(wall==1)in={{"1s",8+0+2+4}};else{int s=0,mg=1;string o="1s";o+=Lf(s,mg,';');o+=Lf(s,mg,';');o+=Lf(s,mg,'1');in={{o,8+s+0+4*mg}};}
 return image(A,in,[](int ts,char a)->Outs{
  if(ts==0){if(a=='s')return{{"s",0}};return{{"1",1},{"",2}};}
  if(ts==1)return{{string(1,a),a=='1'?1:0}};
  if(ts==2){if(a=='1')return{{"1",2}};return{{"s",8+2+4}};}
  int s=ts&1,pos=ts>>1&1,mg=ts>>2&1;
  if(a=='1'){if(!pos)return{};string o=Lf(s,mg,';');return{{o,8+s+2+4*mg}};}
  string o=Lf(s,mg,'1');return{{o,8+s+2*(pos^1)+4*mg}};},
  [](int ts)->vector<string>{if(ts<8||!(ts>>1&1)||(ts>>2&1))return{};return endL(ts&1);});}
template<class F,class G> static Dfa filt(const Dfa&A,int f0,F step,G ok){ // step returns -1 to reject
 if(A.empty())return Dfa();UM<int> id;vector<pair<int,int>> q={{0,f0}};id[f0]=0;vector<array<int,2>> t;vector<char> a;
 for(size_t i=0;i<q.size();i++){auto p=q[i];a.push_back(A.a[p.first]&&ok(p.second));array<int,2> d={-1,-1};for(int c=0;c<2;c++)if(A.t[p.first][c]>=0){int f=step(p.second,c?'s':'1');if(f<0)continue;auto it=id.emplace(((unsigned long long)A.t[p.first][c]<<32)|(unsigned)f,(int)q.size());if(it.second)q.push_back({A.t[p.first][c],f});d[c]=it.first->second;}t.push_back(d);}
 return minim(t,a);}
static Dfa ones(const Dfa&A){return filt(A,1,[](int,char a){return a=='1'?0:1;},[](int f){return f==1;});}
static Dfa evs(const Dfa&A){return filt(A,1,[](int,char a){return a=='1'?0:1;},[](int f){return f==0;});}
int CAPZ=9,PER=8,CAPV=3;
typedef map<int,Dfa> MD;
static void strip_(Dfa l,int V,MD&out){while(!l.empty()){if(V>=CAPV){out[V]=uni(out[V],l);return;}
  Dfa n=filt(l,0,[](int f,char a){if(f==0)return a=='1'?1:4;if(f==1)return a=='1'?2:4;if(f==2)return a=='s'?3:4;return f;},[](int f){return f!=3;});
  // words starting with 11s are those that reach state 3
  if(!n.empty())out[V]=uni(out[V],n);
  int q=0;for(int c:{0,0,1}){q=q<0?-1:l.t[q][c];}
  if(q<0)return;Nfa N;for(int i=0;i<l.size();i++){N.add();N.acc[i]=l.a[i];for(int c=0;c<2;c++)if(l.t[i][c]>=0)N.e[i].push_back({c,l.t[i][c]});}N.st={q};l=det(N);V++;}}
// drain: 0 c,1 i,2 d,4+par z, 8+k h
static Dfa drain(const Dfa&A,int wall){Outs in;if(!wall)in={{"",0}};else in={{"sssss",4}};
 return image(A,in,[](int ts,char a)->Outs{if(ts==0){if(a=='s')return{{"s",0}};return{{"1",1},{"ss",2}};}
  if(ts==1)return{{string(1,a),a=='1'?1:0}};if(ts==2){if(a=='1')return{{"ss",2}};return{{"s",4}};}
  if(ts==4||ts==5){if(a=='s')return{{"s",ts^1}};if(ts==4)return{{"1",9}};return{};}
  if(ts==9&&a=='1')return{{"1",10}};return{};},[](int ts)->vector<string>{if(ts==10)return{""};return{};});}
static Dfa oddlead(const Dfa&A){return filt(A,0,[](int f,char a){int p=f/4,o=f%4;if(a=='1')return p*4+min(o+1,3);return o==0?(p^1)*4:0;},[](int f){return f%4==2&&f/4==1;});}
static Dfa widen(const Dfa&A){ // more than CAPZ leading zeros: add multiples of PER
 if(A.empty())return A;Nfa N;map<array<int,3>,int> id;vector<array<int,3>> q;auto node=[&](int k,int x,int y){array<int,3> K={k,x,y};auto it=id.find(K);if(it!=id.end())return it->second;int v=N.add();id[K]=v;q.push_back(K);return v;};
 // kind 0: (state, zeros*4+ones) ; kind 1: loop (state, i) ; kind 2: after loop (state)
 N.st={node(0,0,0)};
 for(size_t i=0;i<q.size();i++){auto [k,x,y]=q[i];int u=id[q[i]];
  if(k==0){int z=y/4,o=y%4;N.acc[u]=A.a[x];if(A.t[x][0]>=0){int v=node(0,A.t[x][0],z*4+min(o+1,3));N.e[u].push_back({0,v});}
   if(A.t[x][1]>=0){int v=node(0,A.t[x][1],o==0?min(z+1,CAPZ)*4:0);N.e[u].push_back({1,v});}
   if(o==0&&z>=CAPZ){int v=node(1,x,0);N.e[u].push_back({-1,v});}}
  else if(k==1){int v=node(1,x,(y+1)%PER);N.e[u].push_back({1,v});if(y==0){int w=node(2,x,0);N.e[u].push_back({-1,w});}}
  else{N.acc[u]=A.a[x];if(A.t[x][0]>=0){int v=node(2,A.t[x][0],0);N.e[u].push_back({0,v});}}}
 return det(N);}
static double now(){static auto t0=chrono::steady_clock::now();return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}
int LOG=0;size_t EPL=1000000;struct TooBig{};
static MD epoch(const Dfa&l,int V){MD res;auto putone=[&](const Dfa&x,int v){if(!x.empty())strip_(x,v,res);};
 Dfa X=cross(l);putone(ones(X),V);MD first;strip_(evs(X),V,first);MD D;vector<pair<int,Dfa>> nw;
 auto rounds=[&](const Dfa&l,int v){for(int w=0;w<3;w++){Dfa r=round_(l,w);if(r.empty())continue;putone(ones(r),v-w);Dfa e=evs(r);if(!e.empty()){MD t;strip_(e,v-w,t);for(auto&p:t)if(!p.second.empty())nw.push_back(p);}}};
 for(auto&p:first)if(!p.second.empty())rounds(p.second,p.first);
 int it=0;while(nw.size()){it++;set<int> td;for(auto&p:nw){Dfa w=widen(p.second);if(!subset(w,D[p.first])){D[p.first]=uni(D[p.first],w);td.insert(p.first);}}nw.clear();
  for(int v:td){Dfa L=D[v];Dfa a=drain(L,0),b=drain(L,1);if(!a.empty())nw.push_back({v,a});if(!b.empty())nw.push_back({v-1,b});Dfa o=oddlead(L);if(!o.empty())rounds(o,v);}
  if(LOG){printf("    it %d",it);for(auto&p:D)printf(" %d:%d",p.first,p.second.size());printf(" %.1f\n",now());fflush(stdout);}
  for(auto&p:D)if((size_t)p.second.size()>EPL)throw TooBig();
  if(it>200){printf("NO CONVERGENCE\n");exit(5);}}
 return res;}
static string word(const Dfa&A,size_t maxl=400){ // a shortest word
 if(A.empty())return "-";VI par(A.size(),-2),let(A.size());VI q={0};par[0]=-1;for(size_t i=0;i<q.size();i++){int s=q[i];if(A.a[s]){string w;while(par[s]!=-1){w+=let[s]?'s':'1';s=par[s];}/* w is reversed = left to right */string o;int k=0;string r(w.rbegin(),w.rend());vector<int> it;for(char c:r){if(c=='1')k++;else{it.push_back(k);k=0;}}for(int j=it.size()-1;j>=0;j--)o+=to_string(it[j])+(j?" ":"");if(k)o="H"+to_string(k)+" "+o;return o.substr(0,maxl);}
   for(int c=0;c<2;c++){int t=A.t[s][c];if(t>=0&&par[t]==-2){par[t]=s;let[t]=c;q.push_back(t);}}}return "?";}
// weaker language: merge states whose futures agree on the next k letters (and on acceptance along them)
static Dfa ktail(const Dfa&A,int k){int n=A.size();VI cl(n);for(int i=0;i<n;i++)cl[i]=A.a[i];
 for(int r=0;r<k;r++){map<array<int,3>,int> sig;VI nw(n);for(int i=0;i<n;i++){array<int,3> K={cl[i],A.t[i][0]<0?-1:cl[A.t[i][0]],A.t[i][1]<0?-1:cl[A.t[i][1]]};nw[i]=sig.emplace(K,(int)sig.size()).first->second;}cl=nw;}
 int m=*max_element(cl.begin(),cl.end())+1;Nfa N;for(int i=0;i<m;i++)N.add();for(int i=0;i<n;i++){if(A.a[i])N.acc[cl[i]]=1;for(int c=0;c<2;c++)if(A.t[i][c]>=0){pair<int,int> p={c,cl[A.t[i][c]]};auto&e=N.e[cl[i]];if(find(e.begin(),e.end(),p)==e.end())e.push_back(p);}}
 N.st={cl[0]};return det(N);}
// weaker language: remember only the last j letters read (and the item count mod P, and the first j letters exactly)
int QQ=2;
int ZZ=4,OP=1; // zero-run length mod ZZ, total number of ones mod OP
static Dfa jgram(const Dfa&A,int j,int P){Nfa N;UM<int> id;typedef unsigned long long ull;struct SH{size_t operator()(const pair<ull,int>&p)const{return LH()(p.first*31+p.second);}};unordered_set<pair<ull,int>,SH> seen;vector<pair<ull,int>> q; // key: 1gram | it<<40 | run<<44 | tot<<50
 auto node=[&](ull k){auto it=id.emplace(k,0);if(it.second)it.first->second=N.add();return it.first->second;};
 N.st={node(1)};q.push_back({1,0});seen.insert({1,0});ull top=1ULL<<j;
 for(size_t i=0;i<q.size();i++){auto [k,s]=q[i];int u=node(k);if(A.a[s])N.acc[u]=1;ull g=k&((1ULL<<32)-1);int it=k>>40&15,rn=k>>44&63,tot=k>>50;bool lst=g&1;
  for(int c=0;c<2;c++)if(A.t[s][c]>=0){ull h=g*2+c;if(h>=2*top)h=(h&(top-1))|top;int i2=(it+c)%P,M=c?ZZ:QQ,r2=(g>1&&lst==(bool)c)?(rn+1)%M:1%M,t2=(tot+!c)%OP;ull k2=h|((ull)i2<<40)|((ull)r2<<44)|((ull)t2<<50);int v=node(k2);pair<int,int> e={c,v};auto&E=N.e[u];if(find(E.begin(),E.end(),e)==E.end())E.push_back(e);
   if(seen.insert({k2,A.t[s][c]}).second)q.push_back({k2,A.t[s][c]});}}
 return det(N);}
// weaker language: remember the last j letters of the word in which a run longer than c+z-1 is shortened by multiples of z
static Dfa rgram(const Dfa&A,int j,int cc,int z,int hh=0){Nfa N;typedef unsigned long long ull;UM<int> id;struct SH{size_t operator()(const pair<ull,int>&p)const{return LH()(p.first*1000003+p.second);}};unordered_set<pair<ull,int>,SH> seen;vector<pair<ull,int>> q;
 auto node=[&](ull k){auto it=id.emplace(k,0);if(it.second)it.first->second=N.add();return it.first->second;};
 const ull I=(1ULL<<32)|1,LO=(1ULL<<32)-1;N.st={node(I)};q.push_back({I,0});seen.insert({I,0});ull top=1ULL<<j;
 for(size_t i=0;i<q.size();i++){auto [k,s]=q[i];int u=node(k);if(A.a[s])N.acc[u]=1;
  for(int c=0;c<2;c++)if(A.t[s][c]>=0){ull pr=k>>32;if(pr<(1ULL<<hh))pr=pr*2+c;ull h=(k&LO)*2+c;int r=0;while((h>>(r+1))&&((h>>r)&1)==(ull)c)r++;if(r>=cc+z)h>>=z;if(h>=2*top)h=(h&(top-1))|top;h|=pr<<32;int v=node(h);pair<int,int> e={c,v};auto&E=N.e[u];if(find(E.begin(),E.end(),e)==E.end())E.push_back(e);
   if(seen.insert({h,A.t[s][c]}).second)q.push_back({h,A.t[s][c]});}if(q.size()>400000)return A;}
 return det(N);}
// a small automaton X with A minus S <= X <= A plus S on words of the right kind (ty 1: ends with s; ty 0: ends with 11; never starts with 11s)
static Dfa dcmin(const Dfa&A,const Dfa&S,int ty,int RM=3000){
 // product, complete; label 1 must, 2 must not, 0 free
 UM<int> id;vector<array<int,3>> q;auto node=[&](int a,int s,int f){unsigned long long k=((unsigned long long)(a+1)<<34)|((unsigned long long)(s+1)<<6)|f;auto it=id.emplace(k,(int)q.size());if(it.second)q.push_back({a,s,f});return it.first->second;};
 // f: start progress 0,1,2 (seen "",1,11), 3 rest, 4 = starts with 11s ; times 3 plus trailing ones (0,1,2)
 node(0,S.empty()?-1:0,0);VI T0,T1;vector<char> L;
 for(size_t i=0;i<q.size();i++){auto [a,s,f]=q[i];int st=f/3,o=f%3;bool kind=st!=4&&i>0&&(ty?o==0:o==2);bool ina=a>=0&&A.a[a],ins=s>=0&&S.a[s];L.push_back(!kind||ins?0:ina?1:2);
  for(int c=0;c<2;c++){int s2=st==0?(c?3:1):st==1?(c?3:2):st==2?(c?4:3):st;int o2=c?0:min(o+1,2);int x=node(a<0?-1:A.t[a][c],s<0?-1:S.t[s][c],s2*3+o2);(c?T1:T0).push_back(x);}}
 int n=q.size();
 // minimize with three labels (Moore with hashing)
 {VI cl(L.begin(),L.end());size_t k=0;while(true){UM<int> sig;VI nw(n);unordered_map<unsigned long long,int,LH> m;for(int i=0;i<n;i++){unsigned long long key=((unsigned long long)cl[i]<<42)|((unsigned long long)cl[T0[i]]<<21)|cl[T1[i]];nw[i]=m.emplace(key,(int)m.size()).first->second;}bool same=m.size()==k;k=m.size();cl=nw;if(same)break;}
  VI rep(k,-1);for(int i=n-1;i>=0;i--)rep[cl[i]]=i;VI ord(k,-1),qq={cl[0]};ord[cl[0]]=0;VI t0,t1;vector<char> l;for(size_t i=0;i<qq.size();i++){int r=rep[qq[i]];for(int c=0;c<2;c++){int y=cl[c?T1[r]:T0[r]];if(ord[y]<0){ord[y]=qq.size();qq.push_back(y);}(c?t1:t0).push_back(ord[y]);}l.push_back(L[r]);}T0=t0;T1=t1;L=l;n=qq.size();}
 // signatures: which words of length <=5 must / must not be accepted from here
 vector<unsigned long long> P(n),N(n);{vector<unsigned long long> p(n),m(n);for(int i=0;i<n;i++){p[i]=L[i]==1;m[i]=L[i]==2;}for(int r=0;r<5;r++){vector<unsigned long long> p2(n),m2(n);int w=(2<<r)-1;for(int i=0;i<n;i++){p2[i]=(unsigned long long)(L[i]==1)|p[T0[i]]<<1|p[T1[i]]<<(1+w);m2[i]=(unsigned long long)(L[i]==2)|m[T0[i]]<<1|m[T1[i]]<<(1+w);}p=p2;m=m2;}P=p;N=m;}
 VI uf(n);iota(uf.begin(),uf.end(),0);auto find=[&](int x){while(uf[x]!=x)x=uf[x];return x;};
 vector<char> isr(n,0);VI red={find(0)};isr[red[0]]=1;
 struct UU{int x,y;unsigned long long p,m;char l;};vector<UU> J;
 auto roll=[&](){while(J.size()){auto&u=J.back();uf[u.y]=u.y;P[u.x]=u.p;N[u.x]=u.m;L[u.x]=u.l;J.pop_back();}};
 vector<pair<int,int>> st;auto merge=[&](int a,int b){st.assign(1,{a,b});while(st.size()){auto pr=st.back();st.pop_back();int x=find(pr.first),y=find(pr.second);if(x==y)continue;if((P[x]&N[y])||(N[x]&P[y])||(isr[x]&&isr[y]))return false;if(isr[y])swap(x,y);J.push_back({x,y,P[x],N[x],L[x]});uf[y]=x;P[x]|=P[y];N[x]|=N[y];if(!L[x])L[x]=L[y];st.push_back({T0[x],T0[y]});st.push_back({T1[x],T1[y]});if(J.size()>200000)return false;}return true;};
 size_t from=0;while(true){int blue=-1;for(size_t i=from;i<red.size();i++){for(int x:{T0[red[i]],T1[red[i]]}){int y=find(x);if(!isr[y]){blue=y;break;}}if(blue>=0){from=i;break;}}if(blue<0)break;
  bool ok=false;for(int r:red){if((P[r]&N[blue])||(N[r]&P[blue]))continue;if(merge(r,blue)){J.clear();ok=true;break;}roll();}
  if(!ok){isr[blue]=1;red.push_back(blue);if((int)red.size()>RM)return A;}}
 VI pos(n,-1);for(size_t i=0;i<red.size();i++)pos[red[i]]=i;vector<array<int,2>> t;vector<char> a;for(int r:red){t.push_back({pos[find(T0[r])],pos[find(T1[r])]});a.push_back(L[r]==1);}
 Dfa X=minim(t,a);if(X.empty())return X;
 X=filt(X,0,[](int f,char a){int st=f/3,o=f%3,c=a=='s';int s2=st==0?(c?3:1):st==1?(c?3:2):st==2?(c?4:3):st;if(s2==4)return -1;return s2*3+(c?0:min(o+1,2));},[ty](int f){return f>0&&(ty?f%3==0:f%3==2);});return X;}
static void save(const Dfa&A,const string&f){ofstream o(f);o<<A.size()<<"\n";for(int i=0;i<A.size();i++)o<<A.t[i][0]<<" "<<A.t[i][1]<<" "<<(int)A.a[i]<<"\n";}
static Dfa load(const string&f){ifstream i(f);int n;i>>n;Dfa A;for(int k=0;k<n;k++){array<int,2> t;int a;i>>t[0]>>t[1]>>a;A.t.push_back(t);A.a.push_back(a);}return A;}
#ifndef NOMAIN
int main(int c,char**v){CAPZ=atoi(v[1]);PER=atoi(v[2]);double lim=atof(v[3]);int lg=c>4?atoi(v[4]):1<<30;now();
 Dfa ALL;ALL.t={{1,0},{1,0}};ALL.a={1,0};
 struct Nd{Dfa l;int V,d,p;};deque<Nd> q;q.push_back({ALL,0,0,0});int n=0,worst=0;
 while(q.size()){Nd x=q.front();q.pop_front();n++;if(now()>lim){printf("TIME, %zu left\n",q.size()+1);break;}LOG=n>=lg;
  if(getenv("SAVE")&&n==atoi(getenv("SAVE"))){save(x.l,"node.dfa");return 0;}
  if(LOG){printf("  start %d V %d size %d: %s\n",n,x.V,x.l.size(),word(x.l,100).c_str());fflush(stdout);}
  MD r=epoch(x.l,x.V);printf("%d from %d depth %d V %d size %d ->",n,x.p,x.d,x.V,x.l.size());
  for(auto&p:r)if(p.first<0&&!p.second.empty()){worst=min(worst,p.first);printf(" [%d: %d | %s]",p.first,p.second.size(),word(p.second,60).c_str());q.push_back({p.second,p.first,x.d+1,n});}
  printf(" %.1fs left %zu\n",now(),q.size());fflush(stdout);}
 if(q.empty())printf("CLOSED nodes %d worst %d\n",n,worst);}
#endif
