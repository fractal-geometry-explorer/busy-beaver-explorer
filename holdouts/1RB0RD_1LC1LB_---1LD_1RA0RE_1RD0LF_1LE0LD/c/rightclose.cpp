/* rightclose W CAPSUMS CAP1 CAP2 ... (env LIM = seconds): the mirror of anyleft_push.cpp.  What the trip wrote on the left is kept exactly (below it, any cell may come), the right side is known by its
 * nearest gaps, taken until they cover W cells, the i-th capped at CAPi with its parity kept.  Prints CLOSED (no halt), HALT (a halt, possibly false) or time/cap. */
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;const char*T="1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";
int C,K;unordered_map<string,int> cid;vector<string> cq;vector<array<int,2>> cn;vector<vector<pair<int,int>>> pops;vector<vector<int>> wt;// entries waiting per class
int gid(const string&q){auto it=cid.find(q);if(it!=cid.end())return it->second;int k=cq.size();cid[q]=k;cq.push_back(q);cn.push_back({-1,-1});pops.push_back({});wt.push_back({});return k;}
// string: v, gaps..., mark ('?' = partial last gap then unknown, 'T' = dropped tail)
int W;vector<int> CV;int capn(int n,int C){return n<=C?n:C-((n-C)&1);}
string cons(int x,string q){if(q=="?")return string{(char)x,(char)1,'?'};string r;char m=q.back();if(x!=q[0]){r=q;r[0]=x;int a=q[1];r[1]=capn(a+1,CV[0]);return r;}r=string{(char)x,(char)1};r+=q.substr(1);
 int n=r.size()-2;/*gaps*/int w=0,k=0;for(;k<n;k++){int g=r[1+k];bool part=false;int c=CV[min<size_t>(k,CV.size()-1)];g=part?min(g,c):capn(g,c);r[1+k]=g;if(w>=W)break;w+=g;}
 if(k<n){r.resize(1+max(k,1));r+='T';}return r;}
struct HS{vector<u> t;size_t n=0;HS():t(1<<20,~0ull){}pair<int,bool> insert(u k){if(n*10>t.size()*6){vector<u> o(t.size()*2,~0ull);o.swap(t);n=0;for(u x:o)if(x!=~0ull)insert(x);}size_t h=(k*0x9E3779B97F4A7C15ull)>>20&(t.size()-1);while(t[h]!=~0ull){if(t[h]==k)return{0,false};h=(h+1)&(t.size()-1);}t[h]=k;n++;return{0,true};}size_t size(){return n;}};

struct E{vector<int> sum,w1;};vector<E> es;vector<pair<int,int>> key;vector<int> todo;vector<pair<int,int>> q;unordered_map<u,int> id;HS inS,in1;vector<tuple<int,int,int>> nw;
// control c = class*6+state (class includes head cell). step on R pop. entry (c,y): left stack top is y; sum: controls when y has been popped (class then)
int ent(int c,int y){u k=(u)c*2+y;auto it=id.find(k);if(it!=id.end())return it->second;int e=es.size();id[k]=e;es.push_back({});key.push_back({c,y});todo.push_back(e);return e;}
void addS(int e,int c){if(inS.insert((u)e<<32|c).second){es[e].sum.push_back(c);q.push_back({e,c});}}
int push(int L,int x){int k=cn[L][x];if(k>=0)return k;k=gid(cons(x,cq[L]));cn[L][x]=k;bool dup=false;for(auto&p:pops[k])if(p.first==x&&p.second==L)dup=true;if(!dup){pops[k].push_back({x,L});for(int e:wt[k])nw.push_back({e,x,L});}return k;}
vector<vector<int>> w2;
void done(const char*m);unordered_set<int> bot;vector<int> bq;vector<vector<int>> bw;string nm;
void link(int f,int g){/* f waits for g: results of g, continue with f's y as top */if(in1.insert((u)g<<32|f).second){es[g].w1.push_back(f);auto S=es[g].sum;for(int d:S){int h=ent(d,key[f].second);if(h!=f){/*tail: sums of h flow to f*/if((int)w2.size()<=h)w2.resize(h+1);if(in1.insert(1ull<<63|(u)h<<32|f).second){w2[h].push_back(f);auto S2=es[h].sum;for(int x:S2)addS(f,x);}}}}}
void act(int e,int x,int r1){auto[c,y]=key[e];int s=c%6;const char*p=T+s*7+x*3;if(p[0]=='-')done("HALT");int w=p[0]-'0',t=p[2]-'A';if(p[1]=='R')link(e,ent(r1*6+t,w));else addS(e,push(push(r1,w),y)*6+t);}
void addbot(int c){if(bot.insert(c).second)for(int y=0;y<2;y++){int e=ent(c,y);if((int)bw.size()<=e)bw.resize(e+1);bw[e].push_back(1);auto S=es[e].sum;for(int d:S)addbot(d);}}
void done(const char*m){printf("W%d caps%s %s: right classes %zu entries %zu sums %zu fresh %zu\n",W,nm.c_str(),m,cq.size(),es.size(),inS.size(),bot.size());
 if(m[0]=='C'&&getenv("OUT")){FILE*f=fopen(getenv("OUT"),"w");for(auto&s:cq){for(size_t i=0;i+1<s.size();i++)fprintf(f,"%d ",(int)s[i]);fprintf(f,"%c\n",s.size()?s.back():'-');}fclose(f);}exit(0);}
int main(int a,char**v){W=atoi(v[1]);size_t cap=atof(v[2]);for(int i=3;i<a;i++){CV.push_back(atoi(v[i]));nm+=string(" ")+v[i];}int r=gid("?");pops[r]={{0,r}};addbot(r*6+3);auto t0=time(0);u it=0;int LIM=atoi(getenv("LIM"));
 while(1){if((++it&0xfff)==0&&(time(0)-t0>LIM||inS.size()>cap))done("time/cap");
  if(!nw.empty()){auto[e,x,r1]=nw.back();nw.pop_back();act(e,x,r1);continue;}
  if(!q.empty()){auto[e,c]=q.back();q.pop_back();if((int)bw.size()>e&&!bw[e].empty())addbot(c);auto W1=es[e].w1;for(int f:W1){int h=ent(c,key[f].second);if(h==f)continue;if((int)w2.size()<=h)w2.resize(h+1);if(in1.insert(1ull<<63|(u)h<<32|f).second){w2[h].push_back(f);auto S2=es[h].sum;for(int x:S2)addS(f,x);}}
   if((int)w2.size()>e){auto W2=w2[e];for(int f:W2)addS(f,c);}continue;}
  if(todo.empty())break;int e=todo.back();todo.pop_back();int R=key[e].first/6;wt[R].push_back(e);auto P=pops[R];for(auto&p:P)act(e,p.first,p.second);}
 done("CLOSED");}
