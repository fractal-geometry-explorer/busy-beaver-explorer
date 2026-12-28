// histcegar_long.cpp: long runs of the learned closed sets of tools/c/histcegar.cpp, for a list of machines, one after the other in rounds, with checkpoints.
// A cell is its bit with its last k visits; a half tape is known by as many of its nearest cells as a context tree asks for; the tree grows where
// the closed set leaves the real run.  Each round gives every open machine a slice of time; the state of a machine is its two trees.
//   histcegar_long LIST SECONDS_PER_SLICE MAXCONF TOTAL_SECONDS_PER_MACHINE        LIST: lines  MACHINE K WARM LEARN SLACK
// LR_CKPT/state.txt: per machine its status, time used, last closed-set sizes and the expanded contexts, each as (index of the context one cell shorter, 0 = none; farthest cell as bit:history).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <unordered_map>
#include <chrono>
#include <unistd.h>
#include <ctime>
using namespace std; typedef unsigned long long u64; typedef unsigned u32;
struct H{size_t operator()(u64 x)const{x^=x>>31;x*=0x9e3779b97f4a7c15ULL;x^=x>>29;return x;}};
template<class V> using M=unordered_map<u64,V,H>;
struct Set{vector<u64> t;size_t n=0,m;Set(size_t lg=16):t(size_t(1)<<lg,0),m((size_t(1)<<lg)-1){}
 static u64 mix(u64 x){x^=x>>31;x*=0x9e3779b97f4a7c15ULL;x^=x>>29;x*=0xbf58476d1ce4e5b9ULL;x^=x>>32;return x;}
 bool add(u64 x){if(!x)x=1;if(2*n>m){Set o;o.t.assign(t.size()*2,0);o.m=t.size()*2-1;for(u64 y:t)if(y)o.add(y);*this=move(o);}size_t i=mix(x)&m;while(t[i]){if(t[i]==x)return false;i=(i+1)&m;}t[i]=x;n++;return true;}
 bool has(u64 x)const{if(!x)x=1;size_t i=mix(x)&m;while(t[i]){if(t[i]==x)return true;i=(i+1)&m;}return false;}};
int nx[6][2],wr[6][2],dr[6][2],k1; struct Sym{int b;u64 h;}; M<int> sid;vector<Sym> sy;vector<int> stepc;
int mk(int b,u64 h){u64 k=(h<<1)|b;auto it=sid.find(k);if(it!=sid.end())return it->second;int i=sy.size();sid[k]=i;sy.push_back({b,h});for(int q=0;q<6;q++)stepc.push_back(-1);return i;}
int wrt(int s,int q){int r=stepc[s*6+q];if(r>=0)return r;Sym z=sy[s];int e=2*q+z.b;u64 h=((z.h<<4)|(e+1))&((1ULL<<(4*k1))-1);int v=mk(wr[q][z.b],h);return stepc[s*6+q]=v;}
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
struct Tree{M<int> ch;vector<char> ex{1};vector<int> par{-1},sm{-1},dep{0};M<int> pc;int nexp=1,maxd=1;
 int child(int n,int y){u64 k=((u64)n<<32)|(u32)y;auto it=ch.find(k);if(it!=ch.end())return it->second;int i=ex.size();ch[k]=i;ex.push_back(0);par.push_back(n);sm.push_back(y);dep.push_back(dep[n]+1);return i;}
 vector<int> path(int n){vector<int> v;while(n>0){v.push_back(sm[n]);n=par[n];}reverse(v.begin(),v.end());return v;}
 int first(int n){while(dep[n]>1)n=par[n];return sm[n];}
 int push(int x,int y){u64 k=((u64)x<<32)|(u32)y;auto it=pc.find(k);if(it!=pc.end())return it->second;vector<int> v=path(x);int n=child(0,y);size_t i=0;while(ex[n]){n=child(n,v[i]);i++;}pc[k]=n;return n;}
 void expand(vector<int> v){for(size_t a=0;a<=v.size();a++){int n=0;for(size_t i=a;i<v.size();i++)n=child(n,v[i]);if(!ex[n]){ex[n]=1;nexp++;maxd=max(maxd,dep[n]+1);}}pc.clear();}
 // forget the leaves that are not in use (rebuild from the expanded contexts)
 void rebuild(){vector<vector<int>> p;for(size_t i=1;i<ex.size();i++)if(ex[i])p.push_back(path(i));*this=Tree();for(auto&v:p)expand(v);}};
struct C{int q,s,l,r,p;};
struct Job{string m;int k,warm,learn,slack;string st="open";double used=0;int iter=0;size_t confs=0,halts=0,best=0,bestc=0,real=0,edge=0;int maxed=0;vector<pair<int,Sym>> ctx[2];int d0=0,d1=0;};
vector<Job> J;string ck;double dead;size_t maxc;double slice,total;
void save(){string f=ck+"/state.txt";FILE*o=fopen((f+".tmp").c_str(),"w");for(auto&j:J){fprintf(o,"J %s %d %s %.0f %d %zu %zu %zu %zu %zu %zu %d %d %d %zu %zu\n",j.m.c_str(),j.k,j.st.c_str(),j.used,j.iter,j.confs,j.halts,j.best,j.bestc,j.real,j.edge,j.maxed,j.d0,j.d1,j.ctx[0].size(),j.ctx[1].size());
  for(int d=0;d<2;d++)for(auto&v:j.ctx[d])fprintf(o,"%d %d:%llx\n",v.first,v.second.b,v.second.h);}
 fprintf(o,"END\n");fflush(o);fsync(fileno(o));fclose(o);rename((f+".tmp").c_str(),f.c_str());
 string g=ck+"/PROGRESS";o=fopen((g+".tmp").c_str(),"w");int c=0;double u=0;for(auto&j:J){c+=j.st=="CLOSED";u+=j.used;}fprintf(o,"closed %d of %zu, %.2f h used;",c,J.size(),u/3600);for(auto&j:J)fprintf(o," [%s it %d confs %zu halting %zu depth %d/%d]",j.st.c_str(),j.iter,j.confs,j.halts,j.d0,j.d1);fprintf(o,"\n");fclose(o);rename((g+".tmp").c_str(),g.c_str());}
void load(){FILE*f=fopen((ck+"/state.txt").c_str(),"r");if(!f)return;char m[64],s[32];int k;double u;while(fscanf(f," J %63s",m)==1){Job t;size_t n0,n1;if(fscanf(f,"%d %31s %lf %d %zu %zu %zu %zu %zu %zu %d %d %d %zu %zu",&k,s,&u,&t.iter,&t.confs,&t.halts,&t.best,&t.bestc,&t.real,&t.edge,&t.maxed,&t.d0,&t.d1,&n0,&n1)!=15){puts("bad state");exit(1);}
  t.st=s;t.used=u;t.k=k;for(int d=0;d<2;d++)for(size_t i=0;i<(d?n1:n0);i++){pair<int,Sym> v;if(fscanf(f,"%d %d:%llx",&v.first,&v.second.b,&v.second.h)!=3)exit(1);t.ctx[d].push_back(v);}
  for(auto&j:J)if(j.m==m&&j.k==k){t.m=j.m;t.warm=j.warm;t.learn=j.learn;t.slack=j.slack;j=t;}}
 fclose(f);}
Tree T[2];double lastsave;
void keep(Job&j){for(int d=0;d<2;d++){j.ctx[d].clear();vector<int> at(T[d].ex.size(),0);int c=0;for(size_t i=1;i<T[d].ex.size();i++)if(T[d].ex[i]){at[i]=++c;j.ctx[d].push_back({at[T[d].par[i]],sy[T[d].sm[i]]});}}j.d0=T[0].maxd;j.d1=T[1].maxd;}
void work(Job&j,double until){ double t0=now();
 for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=&j.m[q*7+3*b];if(p[0]=='-')nx[q][b]=-1;else{nx[q][b]=p[2]-'A';wr[q][b]=p[0]-'0';dr[q][b]=p[1]=='R';}}
 k1=j.k;sid.clear();sy.clear();stepc.clear();mk(0,0);T[0]=Tree();T[1]=Tree();
 for(int d=0;d<2;d++){vector<int> at{0};for(auto&v:j.ctx[d]){int n=T[d].child(at[v.first],mk(v.second.b,v.second.h));T[d].ex[n]=1;T[d].nexp++;T[d].maxd=max(T[d].maxd,T[d].dep[n]+1);at.push_back(n);}}
 int warm=j.warm,L=j.learn;size_t W=min((size_t)2*(warm+L)+4,(size_t)1<<25);vector<int>tp(W,0);int h=W/2,lo=h,hi=h,q=0;
 auto bad=[&](int h){return h<2||h+2>=(int)W||0;};
 for(int t=0;t<warm;t++){int s=tp[h],b=sy[s].b;if(nx[q][b]<0){j.st="HALTS";return;}tp[h]=wrt(s,q);h+=dr[q][b]?1:-1;q=nx[q][b];lo=min(lo,h);hi=max(hi,h);if(bad(h)){j.st="tape";return;}}
 vector<char> tq(L+1);vector<int> tr(L+1),tw(L+1);{vector<int>x=tp;int hh=h,qq=q;for(int t=0;t<=L;t++){int s=x[hh],b=sy[s].b;if(nx[qq][b]<0){j.st="HALTS";return;}tq[t]=qq;tr[t]=s;x[hh]=tw[t]=wrt(s,qq);hh+=dr[qq][b]?1:-1;qq=nx[qq][b];if(bad(hh)){j.st="tape";return;}}}
 double base=j.used;
 for(;;){ j.used=base+now()-t0; if(now()>until||time(0)>dead||j.used>total)break;
  if(T[0].ex.size()>40u*T[0].nexp+200000)T[0].rebuild();if(T[1].ex.size()>40u*T[1].nexp+200000)T[1].rebuild();
  int bl[2];for(int d=0;d<2;d++){int n=0;while(T[d].ex[n])n=T[d].child(n,0);bl[d]=n;}
  vector<vector<int>> pred[2],wait[2];Set es[2],sc,real;vector<C> cs;size_t halts=0;bool ov=false,cut=false;
  auto key=[](int q,int s,int l,int r){u64 x=((u64)s<<3|q)*0x9E3779B97F4A7C15ULL;x^=x>>29;x+=((u64)(u32)l<<32)|(u32)r;x*=0xbf58476d1ce4e5b9ULL;x^=x>>32;x*=0x94d049bb133111ebULL;return x^(x>>29);};
  vector<int> st[2];st[0]={bl[0]};st[1]={bl[1]};vector<pair<int,int>> e0[2];e0[0].push_back({bl[0],bl[0]});e0[1].push_back({bl[1],bl[1]});
  for(int i=lo;i<h;i++){int y=T[0].push(st[0].back(),tp[i]);e0[0].push_back({st[0].back(),y});st[0].push_back(y);}
  for(int i=hi;i>h;i--){int y=T[1].push(st[1].back(),tp[i]);e0[1].push_back({st[1].back(),y});st[1].push_back(y);}
  int sl=st[0].back(),sr=st[1].back();
  for(int t=0;t<=L;t++){int l=st[0].back(),r=st[1].back();real.add(key(tq[t],tr[t],l,r));int d=dr[(int)tq[t]][sy[tr[t]].b];int nb=T[1-d].push(st[1-d].back(),tw[t]);st[1-d].push_back(nb);if(st[d].size()>1)st[d].pop_back();}
  auto grow=[&](int d,int i){if((int)pred[d].size()<=i){pred[d].resize(i+i/2+1000);wait[d].resize(i+i/2+1000);}};
  auto add=[&](int q,int s,int l,int r,int p){if(sc.add(key(q,s,l,r))){cs.push_back({q,s,l,r,p});if(nx[q][sy[s].b]<0)halts++;}};
  auto edge=[&](int d,int f,int to){if(!es[d].add(((u64)f<<32)|((u32)to+1)))return;grow(d,to);pred[d][to].push_back(f);auto w=wait[d][to];int cell=T[d].first(to);
    for(int i:w){C c=cs[i];int b=sy[c.s].b,q=nx[c.q][b];int nb=T[1-d].push(d?c.l:c.r,wrt(c.s,c.q));if(d)add(q,cell,nb,f,i);else add(q,cell,f,nb,i);}};
  for(int d=0;d<2;d++)for(auto&x:e0[d])edge(d,x.first,x.second);
  add(tq[0],tr[0],sl,sr,-1);
  for(size_t i=0;i<cs.size();i++){if(cs.size()>maxc||halts>=1000){ov=true;break;}if((i&4095)==0&&(time(0)>dead||base+now()-t0>total+1800)){cut=true;break;}
   C c=cs[i];int b=sy[c.s].b;if(nx[c.q][b]<0)continue;int w=wrt(c.s,c.q),d=dr[c.q][b],fr=d?c.r:c.l,bk=d?c.l:c.r,q=nx[c.q][b];int nb=T[1-d].push(bk,w);grow(d,fr);wait[d][fr].push_back(i);auto ps=pred[d][fr];int cell=T[d].first(fr);
   for(int p:ps){if(d)add(q,cell,nb,p,i);else add(q,cell,p,nb,i);}edge(1-d,bk,nb);}
  if(cut)break;
  j.iter++;j.confs=cs.size();j.halts=halts;j.real=real.n; if(cs.size()>maxc)j.maxed++; else if(!ov&&(j.bestc==0||halts*(double)j.bestc<j.best*(double)cs.size())){j.best=halts;j.bestc=cs.size();}
  if(!ov&&halts==0){j.st="CLOSED";keep(j);j.used=base+now()-t0;return;}
  bool any=false;int md=1000;vector<pair<int,int>> ex;vector<char> rl(cs.size());for(size_t i=0;i<cs.size();i++){rl[i]=real.has(key(cs[i].q,cs[i].s,cs[i].l,cs[i].r));if(!rl[i]&&cs[i].p>=0&&rl[cs[i].p]){C p=cs[cs[i].p];int d=dr[p.q][sy[p.s].b];int f=d?p.r:p.l,g=d?p.l:p.r;if(T[1-d].dep[g]<T[d].dep[f]){f=g;d=1-d;}ex.push_back({d,f});md=min(md,T[d].dep[f]);}}
  j.edge=ex.size();for(auto&e:ex)if(T[e.first].dep[e.second]<=md+j.slack&&!T[e.first].ex[e.second]){T[e.first].expand(T[e.first].path(e.second));any=true;}
  if(!any){j.st="stuck";keep(j);return;}
  if(j.maxed>=20){j.st="toobig";keep(j);return;}
  if(now()-lastsave>120){j.used=base+now()-t0;keep(j);save();lastsave=now();}
 }
 j.used=base+now()-t0;keep(j);if(j.used>total)j.st="time";}
int main(int c,char**a){setvbuf(stdout,0,_IOLBF,0);const char*e=getenv("LR_CKPT");ck=e?e:".";e=getenv("LR_DEADLINE");dead=e?atof(e)-45:1e18;slice=atof(a[2]);maxc=atof(a[3]);total=atof(a[4]);
 FILE*f=fopen(a[1],"r");char m[64];Job x;while(fscanf(f,"%63s %d %d %d %d",m,&x.k,&x.warm,&x.learn,&x.slack)==5){x.m=m;J.push_back(x);}fclose(f);load();lastsave=now();
 for(;;){int b=-1;for(size_t i=0;i<J.size();i++)if(J[i].st=="open"&&(b<0||J[i].used<J[b].used))b=i;if(b<0)break;work(J[b],now()+slice);save();lastsave=now();Job&j=J[b];
  printf("%s k %d %s used %.0f iter %d confs %zu halting %zu real %zu edge %zu tree %zu %zu depth %d %d\n",j.m.c_str(),j.k,j.st.c_str(),j.used,j.iter,j.confs,j.halts,j.real,j.edge,j.ctx[0].size(),j.ctx[1].size(),j.d0,j.d1);if(time(0)>dead)for(;;)pause();} // saved; the wrapper ends the chunk
 save();puts("finished");return 0;}
