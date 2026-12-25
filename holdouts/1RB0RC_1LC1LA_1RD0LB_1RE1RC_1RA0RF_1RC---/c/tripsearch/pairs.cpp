// Used by search.py: pairs of gap lists, both met by the four real runs, that no such automaton may confuse, because
// swapping one for the other in a configuration of a real run stops the trip game. args: max list length, contexts
// per list, rules per test, rules per run, number of lists
#include <bits/stdc++.h>
using namespace std;struct Cf{int m,o;vector<char>L,G;};
int step(Cf&c){auto&L=c.L;auto&G=c.G;auto pg=[&]{if(G.empty())return 0;int g=G.back();G.pop_back();return g;};auto pl=[&]{if(L.empty())return 0;int b=L.back();L.pop_back();return b;};
 if(c.m==2){int b=pl(),q=b/3,r=b%3;if(r==0){while(--q>0)G.push_back(2);L.push_back(pl()+4);c.m=0;}else if(r==1){while(q-->0)G.push_back(2);if(L.size())G.push_back(1);else{c.m=1;c.o=4;}}else{int e=L.size()>0;for(int i=0;i<q+e;i++)G.push_back(2);if(!e){L.push_back(4);c.m=0;}}return 0;}
 int g=pg();if(c.m==0){if(g==1){int h=pg();if(h>2)return 1;if(h)G.push_back(h+2);c.m=2;}else if(g==2){c.m=1;c.o=3;}else if(g==3)L.push_back(3);else if(g==4){L.push_back(4);c.m=1;c.o=0;}else{L.push_back(5);c.m=2;}}
 else{if(g==1)c.o+=2;else if(g==2){L.push_back(c.o+2);c.m=0;c.o=0;}else if(g==3){L.push_back(c.o+3);c.o=0;}else if(g==4){L.push_back(c.o+3);int h=pg();if(h>3)return 1;if(h)G.push_back(h+1);c.m=2;c.o=0;}else{L.push_back(c.o+4);c.m=2;c.o=0;}}return 0;}
int main(int c,char**a){int LM=atoi(a[1]),per=atoi(a[2]),bud=atoi(a[3]);long ST=atol(a[4]);int nU=atoi(a[5]);map<string,int> id;vector<string>U;vector<vector<Cf>>R;vector<set<string>>Rs;
 for(int len=0;len<=LM;len+=1){ifstream f("starts.txt");int x;while(f>>x){Cf z{0,0,{},{}};while(x--){int b;f>>b;z.L.push_back(b);}f>>x;while(x--){int b;f>>b;z.G.push_back(b);}
  for(long k=0;k<ST;k++){if((int)z.G.size()==len&&z.L.size()<200){string u;for(char g:z.G)u+=char('0'+g);auto it=id.find(u);int j=-1;if(it!=id.end())j=it->second;else if((int)U.size()<nU){j=U.size();id[u]=j;U.push_back(u);R.push_back({});Rs.push_back({});}
    if(j>=0&&(int)R[j].size()<per){string key(z.L.begin(),z.L.end());key+=char(z.m);key+=char(z.o);if(Rs[j].insert(key).second){R[j].push_back(z);R[j].back().G.clear();}}}
   if(step(z)){puts("bad real");return 1;}}}}
 int n=U.size();vector<string>I(n,string(n,'.'));for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)for(auto&r:R[j]){Cf z=r;for(char g:U[i])z.G.push_back(g-'0');bool H=false;for(int k=0;k<bud&&!H;k++)H=step(z);if(H){I[i][j]='x';break;}}
 long inc=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(I[i][j]=='x'){I[j][i]='x';inc++;}
 mt19937 g(1);vector<int> best;for(int it=0;it<20000;it++){vector<int>cand(n),cl;iota(cand.begin(),cand.end(),0);while(cand.size()){int b=-1,bd=-1;for(int q=0;q<8;q++){int x=cand[g()%cand.size()];int d=0;for(int y:cand)d+=I[x][y]=='x';if(d>bd)bd=d,b=x;}cl.push_back(b);vector<int>nc;for(int y:cand)if(I[b][y]=='x')nc.push_back(y);cand=nc;}if(cl.size()>best.size())best=cl;}
 fprintf(stderr,"lists %d pairs %ld clique %zu:",n,inc,best.size());for(int x:best)fprintf(stderr," %s",U[x].c_str());fprintf(stderr,"\n");
 printf("%d\n",n);for(int i=0;i<n;i++)printf("%s %s\n",U[i].empty()?"-":U[i].c_str(),I[i].c_str());}
