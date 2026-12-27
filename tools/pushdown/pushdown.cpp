// Closed sets of tapes from blank tape: the side of the head called "near" is a stack, kept exactly as a finite automaton whose
// nodes are the situations (state, window of K cells: head and the K-1 next far cells); edge a -x-> b: the nearest near cell can
// be x with the rest accepted from b.  The far side beyond the window is an n-gram closure (nx).
// usage: pushdown KMIN KMAX MAXEDGES < lines "MACHINE L|R"  (the far side).  Output per K: H = holds a halt, CLOSED = never halts.
#include <bits/stdc++.h>
using namespace std;typedef unsigned u;typedef unsigned long long U;struct R{int w,d,q;};R T[6][2];
struct HS{vector<U>t;size_t n=0,m;HS():t(1<<16,~0ull),m((1<<16)-1){}static size_t h(U x){x*=0x9E3779B97F4A7C15ull;return x^(x>>29);}
 bool add(U x){size_t i=h(x)&m;while(t[i]!=~0ull){if(t[i]==x)return false;i=(i+1)&m;}t[i]=x;if(++n*2>m){vector<U>o(2*(m+1),~0ull);o.swap(t);m=2*m+1;for(U y:o)if(y!=~0ull){size_t j=h(y)&m;while(t[j]!=~0ull)j=(j+1)&m;t[j]=y;}}return true;}};
int main(int c,char**v){string m;char sd;int K0=atoi(v[1]),K1=atoi(v[2]);size_t CAP=atof(v[3]);
 while(cin>>m>>sd){int k=0;string g;stringstream ss(m);while(getline(ss,g,'_')){for(int h=0;h<2;h++){string t=g.substr(3*h,3);T[k][h]=t[0]=='-'?R{-1,0,0}:R{t[0]-'0',((t[1]=='R')==(sd=='R'))?1:-1,t[2]-'A'};}k++;}
  // +1 = toward far side. window bit0=head
  string res;
  for(int K=K0;K<=K1;K++){u M=(1u<<K)-1;u nn=6<<K,bot=nn;vector<char>seen(nn+1,0);vector<array<vector<u>,2>>E(nn+1);vector<vector<u>>sup(nn+1);// sup[d]: nodes that include L(d)
   HS es,eps;vector<char>nx(1u<<(K-1),0);vector<vector<u>>wt(1u<<(K-1));nx[0]=1;
   struct Ev{u a,b;char t;};deque<Ev>q;// t 0/1 edge a -t-> b ; 2 eps a ⊇ b ; 3 node
   auto node=[&](u a){if(!seen[a]){seen[a]=1;q.push_back({a,0,3});}};
   auto edge=[&](u a,int x,u b){if(es.add((U)a<<33|(U)x<<32|b))q.push_back({a,b,(char)x});};
   auto ep=[&](u a,u b){if(a!=b&&eps.add((U)a<<32|b))q.push_back({a,b,2});};
   bool halt=false;edge(bot,0,bot);ep(0,bot);node(0);
   auto stepfar=[&](u a,int b){u s=a>>K,w=a&M;R&r=T[s][w&1];u a2=(u)r.q<<K|(w>>1)|(u)b<<(K-1);edge(a2,r.w,a);node(a2);};
   auto stepnear=[&](u a,int x,u d){u s=a>>K,w=a&M;R&r=T[s][w&1];u w2=((w&~1u)|r.w)<<1|x;int drop=w2>>K&1;w2&=M;u a2=(u)r.q<<K|w2;u ctx=w2>>1;if(!(nx[ctx]>>drop&1)){nx[ctx]|=1<<drop;for(u y:wt[ctx])stepfar(y,drop);}ep(a2,d);node(a2);};
   size_t nodes=0;
   while(q.size()&&!halt&&es.n+eps.n<CAP){Ev e=q.front();q.pop_front();
     if(e.t==3){nodes++;u s=e.a>>K,w=e.a&M;R&r=T[s][w&1];if(r.w<0){halt=true;break;}if(r.d>0){u cx=w>>1;wt[cx].push_back(e.a);for(int b=0;b<2;b++)if(nx[cx]>>b&1)stepfar(e.a,b);}}
     else if(e.t==2){sup[e.b].push_back(e.a);for(int x=0;x<2;x++)for(size_t i=0;i<E[e.b][x].size();i++)edge(e.a,x,E[e.b][x][i]);}
     else{E[e.a][(int)e.t].push_back(e.b);for(size_t i=0;i<sup[e.a].size();i++)edge(sup[e.a][i],e.t,e.b);
       if(e.a!=bot){u s=e.a>>K,w=e.a&M;R&r=T[s][w&1];if(r.w>=0&&r.d<0)stepnear(e.a,e.t,e.b);}}
   }
   char buf[99];if(halt){snprintf(buf,99," %d:H%zu",K,es.n);res+=buf;continue;}
   if(q.size()){snprintf(buf,99," %d:cap(%zu)",K,nodes);res+=buf;break;}
   snprintf(buf,99," %d:CLOSED(nodes %zu edges %zu)",K,nodes,es.n);res+=buf;break;}
  printf("%s %c%s\n",m.c_str(),sd,res.c_str());fflush(stdout);}}
