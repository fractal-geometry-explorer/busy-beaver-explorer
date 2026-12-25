/* wallclose ML CL MR CR CAP: smallest closed set when each half tape is known only by the cell next to the head, the length of the stretch it is in and
 * the lengths of the next ML (MR) stretches between walls, capped at CL (CR) keeping parity.  Prints CLOSED, or the first way to a halt it finds. */
// closure with features: each half tape is known by its top cell and the lengths of its top segments (cells between equal neighbours), capped keeping parity
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <map>
using namespace std;typedef unsigned long long u;
const char*M="1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";
struct Side{int m,c;map<vector<int>,int> id;vector<vector<int>> st;vector<vector<pair<int,int>>> pred;/*pred[q]=(q',b)*/ unordered_set<u> es;
 int get(const vector<int>&v){auto it=id.find(v);if(it!=id.end())return it->second;int k=st.size();id[v]=k;st.push_back(v);pred.push_back({});return k;}
 int push(int q,int b){vector<int> v=st[q];if(b==v[0]){for(int i=m+1;i>1;i--)v[i]=v[i-1];v[1]=1;}else{v[1]++;if(v[1]>c)v[1]-=2;}v[0]=b;return get(v);} };
int main(int a,char**v){Side L,R;L.m=atoi(v[1]);L.c=atoi(v[2]);R.m=atoi(v[3]);R.c=atoi(v[4]);size_t cap=atof(v[5]);
 vector<int> z(L.m+2,1);z[0]=0;int l0=L.get(z);vector<int> y(R.m+2,1);y[0]=0;int r0=R.get(y);
 // triple: left state, machine state, right state (right includes the head cell as its top)
 unordered_set<u> S;vector<u> Q;vector<int> par;unordered_map<u,vector<pair<int,int>>> dummy;
 auto enc=[](int l,int s,int r){return ((u)l<<35)|((u)s<<32)|(u)r;};
 vector<vector<pair<int,int>>> waitR,waitL;// waitR[q]: (l,s,b) triples waiting for a predecessor of right state q whose top cell popped
 struct W{int o,s;};vector<vector<W>> wR,wL;
 int curp=-1;
 auto add=[&](int l,int s,int r){u e=enc(l,s,r);if(S.insert(e).second){Q.push_back(e);par.push_back(curp);}};
 auto edgeL=[&](int q,int b){int t=L.push(q,b);u e=((u)q<<1)|b;if(L.es.insert(e).second){L.pred[t].push_back({q,b});if((int)wL.size()<=t)wL.resize(t+1);for(size_t i=0;i<wL[t].size();i++){W w=wL[t][i];/* moved left: right already pushed; head cell=b */ int r=R.push(w.o,b);add(q,w.s,r);}}return t;};
 auto edgeR=[&](int q,int b){int t=R.push(q,b);u e=((u)q<<1)|b;if(R.es.insert(e).second){R.pred[t].push_back({q,b});if((int)wR.size()<=t)wR.resize(t+1);for(size_t i=0;i<wR[t].size();i++){W w=wR[t][i];add(w.o,w.s,q);}}return t;};
 edgeL(l0,0);edgeR(r0,0);add(l0,0,r0);
 unordered_set<u> seenR,seenL;
 for(size_t i=0;i<Q.size();i++){if(Q.size()>cap){printf("cap; L %zu R %zu\n",L.st.size(),R.st.size());return 0;}
  curp=i;u e=Q[i];int l=e>>35,s=(e>>32)&7,r=(int)(e&0xffffffff);int b=R.st[r][0];const char*p=M+s*7+b*3;
  if(p[0]=='-'){printf("reaches halt at %zu; trace:",i);int j=i,n=0;while(j>=0&&n++<14){u f=Q[j];printf("\n  L(");for(int x:L.st[f>>35])printf("%d ",x);printf(") %c R(",'A'+(int)((f>>32)&7));for(int x:R.st[f&0xffffffff])printf("%d ",x);printf(")");j=par[j];}puts("");return 0;}
  int w=p[0]-'0',t=p[2]-'A';
  if(p[1]=='R'){int nl=edgeL(l,w);if((int)wR.size()<=r)wR.resize(r+1);u kk=enc(nl,t,r);if(seenR.insert(kk).second){wR[r].push_back({nl,t});for(size_t j=0;j<R.pred[r].size();j++)if(R.pred[r][j].second==b)add(nl,t,R.pred[r][j].first);}}
  else{ // write w on the head cell: right state becomes push(pred,w) for every pred of r by b
   for(size_t j=0;j<R.pred[r].size();j++){int q=R.pred[r][j].first;int nr=edgeR(q,w);u kk=enc(l,t,nr);if(seenL.insert(kk).second){if((int)wL.size()<=l)wL.resize(l+1);wL[l].push_back({nr,t});for(size_t x=0;x<L.pred[l].size();x++){auto pq=L.pred[l][x];int rr=edgeR(nr,pq.second);add(pq.first,t,rr);}}}
   // a predecessor of r found later must also be handled: remember by re-queueing
   if((int)waitR.size()<=r)waitR.resize(r+1);waitR[r].push_back({l,s});
  }
 }
 // late predecessors: iterate to a fixpoint
 for(;;){size_t before=Q.size(),e0=R.es.size()+L.es.size();
  for(size_t i=0;i<Q.size();i++){curp=i;u e=Q[i];int l=e>>35,s=(e>>32)&7,r=(int)(e&0xffffffff);int b=R.st[r][0];const char*p=M+s*7+b*3;if(p[0]=='-'){printf("reaches halt (late) %zu\n",i);return 0;}int w=p[0]-'0',t=p[2]-'A';if(Q.size()>cap){puts("cap");return 0;}
   if(p[1]=='R'){int nl=edgeL(l,w);for(size_t j=0;j<R.pred[r].size();j++)add(nl,t,R.pred[r][j].first);}
   else for(size_t j=0;j<R.pred[r].size();j++){int nr=edgeR(R.pred[r][j].first,w);for(size_t x=0;x<L.pred[l].size();x++){auto pq=L.pred[l][x];add(pq.first,t,edgeR(nr,pq.second));}}}
  if(Q.size()==before&&R.es.size()+L.es.size()==e0)break;}
 printf("CLOSED: triples %zu, left states %zu, right states %zu, edges %zu %zu\n",Q.size(),L.st.size(),R.st.size(),L.es.size(),R.es.size());}
