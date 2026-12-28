// histpair.cpp: closed sets where each half tape is read by a finite automaton over cell histories, so that cells far from the head count.
// A cell is its bit with its last k visits (state, bit read).  A half tape is known by its n nearest cells exactly and by an automaton g
// that has read all the cells beyond: N nothing; P their number mod j; C the number of cells of one kind r mod j (last visited in
// state r; r = 12: the cell is 1); D the last j different cells; U the j most recent kinds; B the last j unusual cells (each kind on less
// than 5 percent of the tape); b the same with the parity of the distances.  Cells in D, U, B keep r visits.  Warm start after WARM steps.
//   g++ -O2 -march=native -o histpair tools/c/histpair.cpp
//   ./histpair MACHINE WARM MAXCONF SECONDS [k n g j r]      r=1 closed (never halts), 0 a halt is reached, 2 limit
// Classes are identified by 64-bit hashes: a "closed" is a hint to be checked, not a proof.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <array>
#include <algorithm>
#include <unordered_map>
#include <chrono>
using namespace std; typedef unsigned long long u64; typedef unsigned u32;
struct H{size_t operator()(u64 x)const{x^=x>>31;x*=0x9e3779b97f4a7c15ULL;x^=x>>29;return x;}};
template<class V> using M=unordered_map<u64,V,H>;
int nx[6][2],wr[6][2],dr[6][2],k1; struct Sym{int b;u64 h;}; M<int> sid;vector<Sym> sy;vector<int> stepc;vector<char> bgr;
int mk(int b,u64 h){u64 k=(h<<1)|b;auto it=sid.find(k);if(it!=sid.end())return it->second;int i=sy.size();sid[k]=i;sy.push_back({b,h});bgr.push_back(0);for(int q=0;q<6;q++)stepc.push_back(-1);return i;}
int wrt(int s,int q){int r=stepc[s*6+q];if(r>=0)return r;Sym z=sy[s];int e=2*q+z.b;u64 h=k1?((z.h<<4)|(e+1))&((1ULL<<(4*k1))-1):1;int v=mk(wr[q][z.b],h);return stepc[s*6+q]=v;}
struct G{char t;int j,r;}; G g; // t: 0 none, P cells mod j, C count of cells of class r mod j, D last j different (reduced to r visits), U spatial LRU, B last j unusual cells, b same + distance parity
int red(int s,int r){return ((sy[s].h&((1ULL<<(4*r))-1))<<1|sy[s].b)+1;}
typedef vector<int> V;
void gs(V&a,int y){ // a: automaton state; empty = only untouched blank so far
 if(a.empty()){ if(y==0)return; if(g.t=='N'){a={1};return;} a={1};if(g.t=='P'||g.t=='C')a={1,0};if(g.t=='b')a={1,0};}
 switch(g.t){case 'P':a[1]=(a[1]+1)%g.j;break;
 case 'C':{int e=sy[y].h&15;bool in=g.r==12?sy[y].b:g.r<6?(e&&(e-1)/2==g.r):(int)((e+11)%12)==g.r-13; if(in)a[1]=(a[1]+1)%g.j;break;}
 case 'D':{int x=red(y,g.r);if(a.size()>1&&a[1]==x)break;a.insert(a.begin()+1,x);if((int)a.size()>g.j+1)a.pop_back();break;}
 case 'U':{int x=red(y,g.r);auto it=find(a.begin()+1,a.end(),x);if(it!=a.end())a.erase(it);a.insert(a.begin()+1,x);if((int)a.size()>g.j+1)a.pop_back();break;}
 case 'B':if(!bgr[y]){a.insert(a.begin()+1,red(y,g.r));if((int)a.size()>g.j+1)a.pop_back();}break;
 case 'b':a[1]^=1;if(!bgr[y]){a.insert(a.begin()+2,red(y,g.r)*2+a[1]);a[1]=0;if((int)a.size()>g.j+2)a.pop_back();}break;}}
struct Side{int n;M<int> id;vector<V> w;vector<vector<int>> pred;vector<vector<int>> wait;M<int> pc;
 u64 hv(const V&v){u64 x=1469598103934665603ULL^v.size();for(int y:v){x^=y+1;x*=0x100000001b3ULL;x^=x>>29;}return x;}
 int in(const V&v){u64 k=hv(v);auto it=id.find(k);if(it!=id.end())return it->second;int i=w.size();id[k]=i;w.push_back(v);pred.push_back({});wait.push_back({});return i;}
 int push(int s,int y){u64 k=((u64)s<<32)|(u32)y;auto it=pc.find(k);if(it!=pc.end())return it->second;const V&o=w[s];V a(o.begin()+n,o.end());gs(a,o[n-1]);V v(n);v[0]=y;for(int j=1;j<n;j++)v[j]=o[j-1];v.insert(v.end(),a.begin(),a.end());int r=in(v);pc[k]=r;return r;}};
struct C{int q,s,l,r;};
size_t ncs;
int run(int n,int len,int head,int q0,const vector<int>&T,int maxc,double tl){auto t0=chrono::steady_clock::now();Side S[2];vector<C> cs;M<char> sc;bool ov=false;
 auto add=[&](int q,int s,int l,int r){if(s>=1<<17||l>=1<<22||r>=1<<22){ov=true;return;}u64 k=((u64)q<<61)^((u64)s<<44)^((u64)l<<22)^r;if(sc.emplace(k,1).second)cs.push_back({q,s,l,r});};
 M<char> es[2];
 auto edge=[&](int d,int from,int to){if(!es[d].emplace(((u64)from<<32)|(u32)to,1).second)return;S[d].pred[to].push_back(from);auto w=S[d].wait[to];int cell=S[d].w[to][0];
   for(int i:w){C c=cs[i];int b=sy[c.s].b,q=nx[c.q][b];int nb=S[1-d].push(d?c.l:c.r,wrt(c.s,c.q));if(d)add(q,cell,nb,from);else add(q,cell,from,nb);}};
 int st[2];for(int d=0;d<2;d++){S[d].n=n;int x=S[d].in(V(n,0));edge(d,x,S[d].push(x,0));if(d==0)for(int i=0;i<head;i++){int y=S[d].push(x,T[i]);edge(d,x,y);x=y;}else for(int i=len-1;i>head;i--){int y=S[d].push(x,T[i]);edge(d,x,y);x=y;}st[d]=x;}
 add(q0,T[head],st[0],st[1]);
 for(size_t i=0;i<cs.size();i++){ncs=cs.size();if(ov||(int)cs.size()>maxc)return 2;if((i&255)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>tl)return 2;
  C c=cs[i];int b=sy[c.s].b;if(nx[c.q][b]<0)return 0;int w=wrt(c.s,c.q),d=dr[c.q][b],fr=d?c.r:c.l,bk=d?c.l:c.r,q=nx[c.q][b];int nb=S[1-d].push(bk,w);
  S[d].wait[fr].push_back(i);auto ps=S[d].pred[fr];int cell=S[d].w[fr][0];for(int p:ps){if(d)add(q,cell,nb,p);else add(q,cell,p,nb);}
  edge(1-d,bk,nb);}
 return 1;}
int main(int c,char**a){string m=a[1];for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=&m[q*7+3*b];if(p[0]=='-')nx[q][b]=-1;else{nx[q][b]=p[2]-'A';wr[q][b]=p[0]-'0';dr[q][b]=p[1]=='R';}}
 int warm=atoi(a[2]),maxc=atoi(a[3]);double tl=atof(a[4]);vector<int> ks={1,2,4,8,13},ns={1,2,4,7};
 vector<G> gl={{'N',0,0}};for(int p:{2,3,4,5,6})gl.push_back({'P',p,0});for(int r=0;r<6;r++)gl.push_back({'C',2,r});gl.push_back({'C',2,12});gl.push_back({'C',3,12});
 for(int j:{1,2,4,8})for(int r:{0,1,2})gl.push_back({'D',j,r});for(int j:{2,4,8,16})for(int r:{1,2,4})gl.push_back({'U',j,r});for(int j:{1,2,3,5})for(int r:{1,3})gl.push_back({'B',j,r});for(int j:{1,2,4})gl.push_back({'b',j,2});
 bool one=c>5;if(one){ks={atoi(a[5])};ns={atoi(a[6])};gl={{a[7][0],atoi(a[8]),atoi(a[9])}};}
 int R[3]={0,0,0};
 for(int k:ks){k1=k;sid.clear();sy.clear();stepc.clear();bgr.clear();mk(0,0);size_t W=min(2*warm+4,8000000);vector<int>T(W,0);int h=W/2,lo=h,hi=h,q=0;
  for(int t=0;t<warm;t++){int b=sy[T[h]].b;if(nx[q][b]<0){printf("%s halts\n",a[1]);return 0;}int s=T[h];T[h]=wrt(s,q);h+=dr[q][b]?1:-1;q=nx[q][b];lo=min(lo,h);hi=max(hi,h);}
  vector<int> t(T.begin()+lo,T.begin()+hi+1);vector<int> f(sy.size(),0);for(int y:t)f[y]++;for(size_t i=0;i<f.size();i++)bgr[i]=f[i]*20>=(int)t.size(); // background: symbols on at least 5 percent of the cells
  size_t ns0=sy.size();
  for(auto&u:gl)for(int n:ns){g=u;int r=run(n,t.size(),h-lo,q,t,maxc,tl);R[r]++;if(one)printf("r=%d confs %zu syms %zu (real %zu)\n",r,ncs,sy.size(),ns0);
   if(r==1){printf("%s CLOSED warm %d k %d n %d g %c %d %d confs %zu\n",a[1],warm,k,n,u.t,u.j,u.r,ncs);fflush(stdout);if(!one)return 0;}if(r==2)break;}}
 printf("%s none halt %d limit %d\n",a[1],R[0],R[2]);}
