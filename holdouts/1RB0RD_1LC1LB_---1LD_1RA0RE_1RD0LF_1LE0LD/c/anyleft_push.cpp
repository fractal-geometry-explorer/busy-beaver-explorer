/* anyleft_push W CAPSUMS CAP1 CAP2 ... (env LIM = seconds): can the head, put in state D at the right end with any left tape, reach a halt?  The right side is kept exactly, however long (a pushdown
 * system); the left side is known by its nearest gaps, total weight at most W (a gap of 1 weighs 1, others 2), the i-th nearest capped at CAPi with its parity kept, and older cells come back only in ways
 * they were written.  Prints CLOSED (no halt), HALT (a halt, possibly false), or time/cap. */
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;const char*T="1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";
int C,K;unordered_map<string,int> cid;vector<string> cq;vector<array<int,2>> cn;vector<vector<pair<int,int>>> pops;vector<vector<int>> wt;// entries waiting per class
int gid(const string&q){auto it=cid.find(q);if(it!=cid.end())return it->second;int k=cq.size();cid[q]=k;cq.push_back(q);cn.push_back({-1,-1});pops.push_back({});wt.push_back({});return k;}
// string: v, gaps..., mark ('?' = partial last gap then unknown, 'T' = dropped tail)
int W;vector<int> CV;int capn(int n,int C){return n<=C?n:C-((n-C)&1);}
string cons(int x,string q){if(q=="?")return string{(char)x,(char)1,'?'};string r;char m=q.back();if(x!=q[0]){r=q;r[0]=x;int a=q[1];r[1]=(q.size()==3&&m=='?')?min(a+1,CV[0]):capn(a+1,CV[0]);return r;}r=string{(char)x,(char)1};r+=q.substr(1);
 int n=r.size()-2;/*gaps*/int w=0,k=0;for(;k<n;k++){int g=r[1+k];bool part=(k==n-1&&m=='?');int c=CV[min<size_t>(k,CV.size()-1)];g=part?min(g,c):capn(g,c);r[1+k]=g;w+=g==1?1:2;if(w>W)break;}
 if(k<n){r.resize(1+max(k,1));r+='T';}return r;}
struct HS{vector<u> t;size_t n=0;HS():t(1<<20,~0ull){}pair<int,bool> insert(u k){if(n*10>t.size()*6){vector<u> o(t.size()*2,~0ull);o.swap(t);n=0;for(u x:o)if(x!=~0ull)insert(x);}size_t h=(k*0x9E3779B97F4A7C15ull)>>20&(t.size()-1);while(t[h]!=~0ull){if(t[h]==k)return{0,false};h=(h+1)&(t.size()-1);}t[h]=k;n++;return{0,true};}size_t size(){return n;}};
struct E{vector<int> sum,w1,w2;};vector<E> es;vector<pair<int,int>> key;vector<int> todo;vector<pair<int,int>> q;unordered_map<u,int> id;HS in1,in2,inS;vector<tuple<int,int,int>> nw;/*entry,y,L1*/
int ent(int c,int x){u k=(u)c*2+x;auto it=id.find(k);if(it!=id.end())return it->second;int e=es.size();id[k]=e;es.push_back({});key.push_back({c,x});todo.push_back(e);return e;}
void addS(int e,int c){if(inS.insert((u)e<<32|c).second){es[e].sum.push_back(c);q.push_back({e,c});}}
int wof(int e){auto[c,x]=key[e];return T[(c%6)*7+x*3]-'0';}
int push(int L,int x){int k=cn[L][x];if(k>=0)return k;k=gid(cons(x,cq[L]));cn[L][x]=k;bool dup=false;for(auto&p:pops[k])if(p.first==x&&p.second==L)dup=true;if(!dup){pops[k].push_back({x,L});for(int e:wt[k])nw.push_back({e,x,L});}return k;}
void sub(int e,int y,int L1){auto[c,x]=key[e];const char*p=T+(c%6)*7+x*3;int g=ent(p[2]-'A'+6*L1,y);if(in1.insert((u)g<<32|e).second){es[g].w1.push_back(e);auto S=es[g].sum;for(int c2:S){int h=ent(c2,p[0]-'0');if(in2.insert((u)h<<32|e).second){es[h].w2.push_back(e);auto S2=es[h].sum;for(int d:S2)addS(e,d);}}}}
int main(int a,char**v){W=atoi(v[1]);size_t cap=atof(v[2]);string nm;for(int i=3;i<a;i++){CV.push_back(atoi(v[i]));nm+=string(" ")+v[i];}int r=gid("?");pops[r]={{0,r},{1,r}};/* capped partial gap: >=C may stay */int st=3+6*r;unordered_set<int> bs{st},be;be.insert(ent(st,0));
 auto done=[&](const char*m){printf("W%d caps%s %s: left classes %zu entries %zu sums %zu bottom controls %zu\n",W,nm.c_str(),m,cq.size(),es.size(),inS.size(),bs.size());exit(0);};
 auto t0=time(0);u it=0;while(1){if((++it&0xffffff)==0)fprintf(stderr,"W%d%s left classes %zu entries %zu sums %zu todo %zu q%zu nw%zu\n",W,nm.c_str(),cq.size(),es.size(),inS.size(),todo.size(),q.size(),nw.size());if((it&0xffff)==0&&time(0)-t0>atoi(getenv("LIM")))done("time");if(inS.size()>cap)done("cap");
  if(!nw.empty()){auto[e,y,L1]=nw.back();nw.pop_back();sub(e,y,L1);continue;}
  if(!q.empty()){auto[e,c]=q.back();q.pop_back();auto W1=es[e].w1;for(int f:W1){int g=ent(c,wof(f));if(in2.insert((u)g<<32|f).second){es[g].w2.push_back(f);auto S=es[g].sum;for(int d:S)addS(f,d);}}
   auto W2=es[e].w2;for(int f:W2)addS(f,c);if(be.count(e)&&bs.insert(c).second){int g=ent(c,0);be.insert(g);auto S=es[g].sum;for(int d:S)q.push_back({g,d});}continue;}
  if(todo.empty())break;int e=todo.back();todo.pop_back();auto[c,x]=key[e];int s=c%6,L=c/6;const char*p=T+s*7+x*3;if(p[0]=='-')done("HALT");
  if(p[1]=='R')addS(e,p[2]-'A'+6*push(L,p[0]-'0'));else{wt[L].push_back(e);auto P=pops[L];for(auto&pp:P)sub(e,pp.first,pp.second);}}
 done("CLOSED");}
