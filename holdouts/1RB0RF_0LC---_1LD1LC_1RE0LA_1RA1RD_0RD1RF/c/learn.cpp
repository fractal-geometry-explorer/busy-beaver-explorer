// Search for a regular invariant: two finite automata, one reading each list of lean/Runs.lean from its far end, and a set of
// (mode, left state, right state) closed under the rules that never meets the halting case. Such a set would be a proof.
//   g++ -O2 -march=native -std=c++17 -o learn learn.cpp
//   ./learn 0 2e4 420 12 12 0 1 1                        the whole tape from blank (start mode 0 A, 1 C, 2 D, 3 E)
//   ./learn 1 5e3 150 12 12 300 1 0                      the left end: C, empty left list, then any 1s and 2s for ever on the right
//   LW="1 0 1" RW="1 2 2 3 2 2 2 2 2 2 2 1" ./learn 1 5e3 150 12 12 300 1 0      the same from the lists that recur there (farthest first)
// Arguments: start mode, T, seconds, K, M, length of a stand-in for an endless list, is there a real end on the left / on the right.
// Two lists are told apart when, with the same other side and the same runs on top, one halts within T rules and the other does not;
// run lengths from K up are kept modulo M. "CLOSED" means that a full pass found the set closed; "REACH HALT" that the set reaches
// the halting case (nothing is proved). The automata are only guesses from finite runs: soundness rests on the closing pass alone.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef vector<u> V; // bottom..top
int K=12,M=12; long T=20000;
static inline u cap(u v){return v<(u)K?v:K+(v-K)%M;}
static inline u pop(V&v){if(v.empty())return 0;u x=v.back();v.pop_back();return x;}
// main modes: 0 A,1 C,2 D,3 E
bool halts(int q,V l,V r){
 for(long i=0;i<T;i++)switch(q){
 case 1:{u n=pop(l);if(!n){u m=pop(l);l.push_back(m+2);q=2;}else if(n==1){u m=pop(l),a=pop(r);r.push_back(a+1);r.push_back(m+1);}else{l.push_back(n-2);r.push_back(1);}break;}
 case 2:{u p=pop(l),a=pop(r);if(!a){l.push_back(p+1);q=3;}else if(!p){u k=pop(l);r.push_back(a-1);r.push_back(k+1);q=1;}else{l.push_back(p-1);l.push_back(0);l.push_back(0);r.push_back(a-1);}break;}
 case 3:{u p=pop(l),a=pop(r);l.push_back(p+1);if(!a)q=0;else{r.push_back(a-1);q=2;}break;}
 default:{u p=pop(l),a=pop(r);if(a){l.push_back(p);l.push_back(a-1);l.push_back(0);q=2;}else{if(pop(r))return true;r.push_back(p+1);q=1;}}}
 return false;}
struct Test{int q;V top;V other;}; // config: this side = rep ++ top ; other side
int LEN=300;int BF=0,EL=0,ER=0;
struct Side{bool left; vector<V> rep; struct N{int leaf;Test t;int c[2];}; vector<N> tr; vector<map<u,int>> delta; vector<int> leafnode; long q=0;
 bool ask(const Test&t,const V&w){q++;V a=w;a.insert(a.end(),t.top.begin(),t.top.end());return left?halts(t.q,a,t.other):halts(t.q,t.other,a);}
 void init(){rep={V()};tr.push_back({0,{},{0,0}});leafnode={0};delta.resize(1);mt19937 g(left?5:7);if(left?EL:ER)delta[0][0]=0;else for(int i=0;i<LEN;i++)rep[0].push_back(left?(i&1?1+2*(g()%4):0):1+g()%2);}
 int sift(const V&w,int n=0){while(tr[n].leaf<0)n=tr[n].c[ask(tr[n].t,w)];return tr[n].leaf;}
 int d(int s,u x){auto it=delta[s].find(x);if(it!=delta[s].end())return it->second;V w=rep[s];w.push_back(x);int r=sift(w);delta[s][x]=r;return r;}
 int split(int s,const Test&t,const V&w){ // rep[s] vs w differ on t
  bool a=ask(t,rep[s]),b=ask(t,w);if(a==b){return -1;}
  int n=leafnode[s],ns=rep.size();rep.push_back(w);delta.emplace_back();
  int na=tr.size();tr.push_back({s,{},{0,0}});tr.push_back({ns,{},{0,0}});tr[n].leaf=-1;tr[n].t=t;tr[n].c[a]=na;tr[n].c[b]=na+1;leafnode[s]=na;leafnode.push_back(na+1);
  for(size_t i=0;i<delta.size();i++)for(auto&e:delta[i])if(e.second==s&&!((left?EL:ER)&&i==0&&e.first==0)){V z=rep[i];z.push_back(e.first);if(ask(t,z)==b)e.second=ns;}
  return ns;}
}L,R;
// micro contexts: mode + data popped from left / right (nearest first removed): data stacks concretely re-pushed
struct SV{ // tiny vector, at most 4 letters
 uint8_t n=0;uint32_t a[4]={0,0,0,0};SV(){}SV(initializer_list<u>x){for(u y:x)a[n++]=y;}
 size_t size()const{return n;}u&operator[](int i){return a[i];}u operator[](int i)const{return a[i];}const u*begin()const{return a;}const u*end()const{return a+n;}
 void push_front(u x){if(n>=4)abort();for(int i=n;i>0;i--)a[i]=a[i-1];a[0]=x;n++;}void pop_front(){for(int i=1;i<n;i++)a[i-1]=a[i];n--;a[n]=0;}};
struct Ctx{int q;SV dl,dr;int s,t;
 bool key(uint64_t&k)const{k=q;auto f=[&](const SV&v){if(v.size()>3)return false;k=k<<2|v.size();for(int i=0;i<3;i++){u x=i<(int)v.size()?v[i]:0;if(x>31)return false;k=k<<5|x;}return true;};if(!f(dl)||!f(dr))return false;if(s>=1<<14||t>=1<<14)return false;k=k<<14|s;k=k<<14|t;return true;}};
struct HH{size_t operator()(uint64_t x)const{x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;return x;}};
unordered_map<uint64_t,bool,HH> memo;
bool bad(const Ctx&c){uint64_t k;bool ok=c.key(k);if(ok){auto it=memo.find(k);if(it!=memo.end())return it->second;}V a=L.rep[c.s],b=R.rep[c.t];a.insert(a.end(),c.dl.begin(),c.dl.end());b.insert(b.end(),c.dr.begin(),c.dr.end());bool h=halts(c.q,a,b);if(ok)memo[k]=h;return h;}
unordered_set<uint64_t,HH> seen;deque<Ctx> work; vector<set<pair<int,u>>> inL,inR; vector<deque<Ctx>> waitL,waitR; bool refined; string why; long incons=0,capc=0;
void refine(Side&S,int s,Test t,V w){int n=S.split(s,t,w);if(n<0)incons++;refined=true;}
void add(const Ctx&c){if(refined)return;uint64_t k;if(!c.key(k)){puts("key");exit(1);}if(seen.insert(k).second){work.push_back(c);}}
void popped(const Ctx&c,bool left,int s2,u x){ // c needs pop on side; new data = x on bottom of data
 if(refined)return; Ctx y=c;(left?y.dl:y.dr).push_front(x);(left?y.s:y.t)=s2;
 if(bad(y)&&!bad(c)){Side&S=left?L:R;SV&td=const_cast<SV&>(left?c.dl:c.dr);Test t{c.q,V(td.begin(),td.end()),left?R.rep[c.t]:L.rep[c.s]};SV&oth=left?y.dr:y.dl;t.other.insert(t.other.end(),oth.begin(),oth.end());V w=S.rep[s2];w.push_back(x);refine(S,left?c.s:c.t,t,w);return;}
 add(y);}
void need(const Ctx&c,bool left){int s=left?c.s:c.t;auto&w=left?waitL:waitR;if((int)w.size()<=s)w.resize(s+1);w[s].push_back(c);auto&in=left?inL:inR;if((int)in.size()<=s)in.resize(s+1);auto cp=in[s];for(auto&e:cp)popped(c,left,e.first,e.second);}
// final config (q, l=state s + dl, r = state t + dr): push data one at a time
void norm(Ctx c){ // absorb dl,dr into states
 bool prev=bad(c);
 while(!refined&&(c.dl.size()||c.dr.size())){bool left=c.dl.size();Side&S=left?L:R;SV&dd=left?c.dl:c.dr;int&st=left?c.s:c.t;u x=dd[0];
  if(x!=cap(x)){x=cap(x);Ctx z=c;(left?z.dl:z.dr)[0]=x;if(bad(z)&&!prev){capc++;} c=z;prev=bad(c);}
  Ctx y=c;SV&yd=left?y.dl:y.dr;yd.pop_front();int s2=S.d(st,x);(left?y.s:y.t)=s2;
  if(bad(y)&&!prev){Test t{c.q,V(yd.begin(),yd.end()),left?R.rep[c.t]:L.rep[c.s]};SV&oth=left?c.dr:c.dl;t.other.insert(t.other.end(),oth.begin(),oth.end());V w=S.rep[st];w.push_back(x);refine(S,s2,t,w);return;}
  prev=bad(y);
  auto&in=left?inL:inR;if((int)in.size()<=s2)in.resize(s2+1);auto&wt=left?waitL:waitR;if((int)wt.size()<=s2)wt.resize(s2+1);
  if(in[s2].insert({st,x}).second){auto cp=wt[s2];for(auto&k:cp)popped(k,left,st,x);}
  if(refined)return; c=y;}
 if(!refined)add(c);}
vector<u> dec(u v,u d){if(v<(u)K)return{v-d};vector<u>o{cap(v-d)};u w=cap(v+M-d);if(w!=o[0])o.push_back(w);return o;}
bool reach=false;
void proc(const Ctx&c){ // dl: popped so far, index0 = deepest ; top = back
 auto l=[&](int i){return c.dl[c.dl.size()-1-i];};auto r=[&](int i){return c.dr[c.dr.size()-1-i];};int nl=c.dl.size(),nr=c.dr.size();
 auto go=[&](int q,SV a,SV b){norm({q,a,b,c.s,c.t});}; // a,b bottom..top
 if(!nl){need(c,true);return;}
 if(c.q==1){u n=l(0);if(n>=2){for(u x:dec(n,2))go(1,{x},{1});return;} if(nl<2){need(c,true);return;}if(n==0){go(2,{l(1)+2},{});return;}if(!nr){need(c,false);return;}go(1,{},{r(0)+1,l(1)+1});return;}
 if(!nr){need(c,false);return;}
 u p=l(0),a=r(0);
 if(c.q==2){if(!a){go(3,{p+1},{});return;}if(!p){if(nl<2){need(c,true);return;}for(u x:dec(a,1))go(1,{},{x,l(1)+1});return;}for(u y:dec(p,1))for(u x:dec(a,1))go(2,{y,0,0},{x});return;}
 if(c.q==3){if(!a)go(0,{p+1},{});else for(u x:dec(a,1))go(2,{p+1},{x});return;}
 if(a){for(u x:dec(a,1))go(2,{p,x,0},{});return;}
 if(nr<2){need(c,false);return;} if(r(1)){reach=true;return;} go(1,{},{p+1});}
int foldfrom(Side&S,int s,const V&w,int q,const V&other){for(size_t i=0;i<w.size()&&!refined;i++){u x=cap(w[i]);int s2=S.d(s,x);
  V rest(w.begin()+i+1,w.end());V a=S.rep[s2];a.insert(a.end(),rest.begin(),rest.end());
  if(S.left?halts(q,a,other):halts(q,other,a)){V y=S.rep[s];y.push_back(x);V b=y;b.insert(b.end(),rest.begin(),rest.end());if(S.left?halts(q,b,other):halts(q,other,b)){puts("start halts");exit(1);}refine(S,s2,{q,rest,other},y);return 0;}
  auto&in=S.left?inL:inR;if((int)in.size()<=s2)in.resize(s2+1);in[s2].insert({s,x});s=s2;}
 return s;}
int fold(Side&S,const V&w,int q,const V&other){return foldfrom(S,0,w,q,other);}
int main(int c,char**v){int st=atoi(v[1]);T=atof(v[2]);double tl=atof(v[3]);if(c>7)EL=atoi(v[7]),ER=atoi(v[8]);if(c>9)BF=1;if(c>6)LEN=atoi(v[6]);if(c>4){K=atoi(v[4]);M=atoi(v[5]);}
 L.left=true;R.left=false;L.init();R.init();auto t0=time(0);long it=0,tot=0;int gls=0,grs=0;double last=0;size_t mx=0;
 while(1){seen.clear();work.clear();inL.assign(1,{});inR.assign(1,{});waitL.clear();waitR.clear();refined=reach=false;
  if(EL)inL[0].insert({0,0});if(ER)inR[0].insert({0,0});
  { // close the generic languages: left (0 odd)*, right {1,2}*
   set<pair<int,int>> gl;map<pair<int,int>,tuple<int,int,u>> pl;map<int,pair<int,u>> pr;vector<pair<int,int>> q{{0,0}};gl.insert({0,0});while(!EL&&q.size()){auto [a,p]=q.back();q.pop_back();vector<u> xs=p==0?vector<u>{0}:vector<u>{1,3,5,7,9,11};if(p)for(u y=K;y<(u)(K+M);y++)if(y&1)xs.push_back(y);
     for(u x:xs){int b=L.d(a,x);if((int)inL.size()<=b)inL.resize(b+1);inL[b].insert({a,x});if(gl.insert({b,1-p}).second)pl[{b,1-p}]={a,p,x},q.push_back({b,1-p});}}
   set<int> gr{0};vector<int> qr{0};while(!ER&&qr.size()){int a=qr.back();qr.pop_back();for(u x:{1u,2u}){int b=R.d(a,x);if((int)inR.size()<=b)inR.resize(b+1);inR[b].insert({a,x});if(gr.insert(b).second)pr[b]={a,x},qr.push_back(b);}}
   if((int)gl.size()!=gls||(int)gr.size()!=grs){gls=gl.size();grs=gr.size();printf("  generic states: left %d right %d\n",gls,grs);}
   if(getenv("LW")){ auto rd=[&](const char*e){V o;stringstream q(e);u x;while(q>>x)o.push_back(x);return o;};V lw=rd(getenv("LW")),rw=rd(getenv("RW"));
    int a=fold(L,lw,st,[&]{V z=R.rep[0];z.insert(z.end(),rw.begin(),rw.end());return z;}());
    if(!refined)for(int b0:gr)if(!refined){V z=R.rep[b0];int b=foldfrom(R,b0,rw,st,L.rep[a]);if(!refined)add({st,{},{},a,b});}}
   else for(auto&a:gl)if(a.second==0)for(int b:gr)if(!refined){Ctx z{st,{},{},a.first,b};if(bad(z)){
     V suf;pair<int,int> cur=a;V rb=R.rep[b];while(!refined&&pl.count(cur)){auto [pa,pp,x]=pl[cur];V y=L.rep[pa];y.push_back(x);V full=y;full.insert(full.end(),suf.rbegin(),suf.rend());
       if(!halts(st,full,rb)){V top(suf.rbegin(),suf.rend());refine(L,cur.first,{st,top,rb},y);break;}suf.push_back(x);cur={pa,pp};}
     if(!refined){V lw=L.rep[0];lw.insert(lw.end(),suf.rbegin(),suf.rend());V sr;int c=b;while(!refined&&pr.count(c)){auto [pa,x]=pr[c];V y=R.rep[pa];y.push_back(x);V full=y;full.insert(full.end(),sr.rbegin(),sr.rend());
       if(!halts(st,lw,full)){V top(sr.rbegin(),sr.rend());refine(R,c,{st,top,lw},y);break;}sr.push_back(x);c=pa;}}
     if(!refined){printf("generic start really halts\n");exit(1);} } else add(z);}}
  int nref=0;size_t lim=0;while(!work.empty()&&!reach){if(refined){if(!nref)lim=2*seen.size()+20000;nref++;tot++;refined=false;if(nref>=max<size_t>(3,L.rep.size()/4)||seen.size()>lim){refined=true;break;}}Ctx x;if(BF?(it&3):(it%4==1)){x=work.front();work.pop_front();}else{x=work.back();work.pop_back();}proc(x);}
  if(nref){refined=true;}mx=max(mx,seen.size());it++;
  double el=difftime(time(0),t0);
  if(!refined||incons>50||el>tl||el-last>=30){last=el;printf("%.0fs refinements %ld: left states %zu right states %zu contexts %zu queries %ld %ld incons %ld cap %ld%s\n",el,tot,L.rep.size(),R.rep.size(),seen.size(),L.q,R.q,incons,capc,reach?" REACH HALT":refined?"":" *** CLOSED ***");fflush(stdout);}
  if(!refined||incons>50||el>tl)break;}

 if(!refined&&!reach){ auto pw=[&](const V&v){string o;for(int k=(int)v.size()-1,c=0;k>=0&&c<24;k--,c++)o+=to_string(v[k])+" ";if(v.size()>24)o+="...";return o;};
  for(int side=0;side<2;side++){Side&S=side?R:L;auto&in=side?inR:inL;puts(side?"RIGHT states (nearest first)":"LEFT states (nearest first)");for(size_t b=0;b<S.rep.size();b++){printf(" %zu: %s  <-",b,pw(S.rep[b]).c_str());if(b<in.size())for(auto&e:in[b])printf(" %d.%u",e.first,e.second);puts("");}}
  map<int,int> main0;for(uint64_t k:seen){int t=k&16383,s=k>>14&16383;uint64_t top=k>>28;/*dr 17 bits,dl 17 bits,q*/if((top&((1ull<<34)-1))==0)printf("ctx %c L%d R%d\n","ACDE"[top>>34],s,t);}
 }
}