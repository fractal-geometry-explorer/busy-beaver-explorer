// cbeam M UP m JFILE LOW BEAM LEVELS W SEEDFILE : backwards from a full visit word to a tape of the class (pieces of m+1 cells in J) that answers it. m=0: free tapes.
#include <bits/stdc++.h>
using namespace std;typedef unsigned char uc;typedef array<int,30> Row;int W[6][2],D[6][2],N[6][2];typedef basic_string<char> S;
struct Au{vector<Row> d;map<string,int> st;};static Au rd(const char*f){Au A;ifstream i(f);string l;getline(i,l);istringstream h(l);int n,k=0,a,b;char x,y;h>>n>>k;while(k--){string s;i>>s>>a;A.st[s]=a;}Row z;z.fill(-1);A.d.assign(n,z);while(i>>a>>x>>y>>b)A.d[a][(x-'A')*5+(y>='a'?y-'a':y-'A')]=b;return A;}
string nm(const S&w){string s;for(char a:w){s+=char('A'+a/5);s+=char('a'+a%5);}return s;}
struct Nd{S h;string u;float sc;int seed;};
int main(int c,char**v){const char*m=v[1];for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=m+s*7+b*3;if(t[0]=='-'){N[s][b]=-1;continue;}W[s][b]=t[0]-'0';D[s][b]=t[1]=='R'?1:-1;N[s][b]=t[2]-'A';}
 Au A=rd(v[2]),L=rd(v[5]);int M=atoi(v[3]);unordered_set<string> J;if(M){ifstream f(v[4]);string a,b;while(f>>a>>b)if(a=="J")J.insert(b);}size_t BM=atoi(v[6]);int LV=atoi(v[7]);float WW=atof(v[8]);size_t MX=getenv("MX")?atoi(getenv("MX")):150;
 vector<Nd> cur;vector<string> sd,sz;{ifstream f(v[9]);int n;string w,z;while(f>>n>>w>>z){S h;for(size_t i=0;i<w.size();i+=2)h+=char((w[i]-'A')*5+w[i+1]-'a');cur.push_back({h,"",0,(int)sd.size()});sd.push_back(w);sz.push_back(z);}}
 unordered_set<string> seen;
 auto tailok=[&](const string&s){if(!M||(int)s.size()<=M)return true;return J.count(s.substr(s.size()-M-1))>0;};
 vector<pair<string,int>> ls;for(auto&x:L.st)if(x.second>=0)ls.push_back(x);
 for(int l=1;l<=LV;l++){vector<Nd> nx;for(auto&nd:cur){const S&w=nd.h;struct P{int c,s,q;size_t i;S h;};
   for(int c0=0;c0<2;c0++){string u=nd.u+char('0'+c0);string ctx=(sz[nd.seed][0]=='-'?string(""):sz[nd.seed]);if(!tailok(u.size()<=(size_t)M?ctx+u:u))continue;vector<P> st{{c0,w[0]/5,0,0,{}}};
    while(!st.empty()){P p=st.back();st.pop_back();if(N[p.s][p.c]<0||p.h.size()>MX)continue;int wr=W[p.s][p.c],n=N[p.s][p.c];if(D[p.s][p.c]<0){if(n!=w[p.i]%5)continue;if(p.i+1==w.size()){string key((const char*)p.h.data(),p.h.size());key+='|';key+=M?u.substr(u.size()>(size_t)M?u.size()-M:0):"";if(p.h.empty()||!seen.insert(key).second)continue;nx.push_back({p.h,u,0,nd.seed});continue;}st.push_back({wr,w[p.i+1]/5,p.q,p.i+1,p.h});}
      else for(int y=0;y<5;y++){int q=A.d[p.q][n*5+y];if(q>=0){P r=p;r.c=wr;r.s=y;r.q=q;r.h+=char(n*5+y);st.push_back(r);}}}}}
  for(auto&d:nx){int best=0;auto tr=[&](int q){int k=0;for(char a:d.h){q=L.d[q][(int)a];if(q<0)break;k++;}return k;};
   if(!M||L.st.empty())best=tr(0);else for(auto&x:ls){string t=(d.u.size()>(size_t)M?d.u.substr(d.u.size()-M):d.u)+x.first;bool ok=true;for(size_t i=0;ok&&i+M+1<=t.size();i++)ok=J.count(t.substr(i,M+1));if(!ok)continue;best=max(best,tr(x.second));if(best==(int)d.h.size()){printf("FOUND level %d seed %s %s cells %s rest window %s inner %s\n",l,sz[d.seed].c_str(),sd[d.seed].c_str(),d.u.c_str(),x.first.c_str(),nm(d.h).c_str());return 0;}}
   if(best==(int)d.h.size()){printf("FOUND level %d seed %s %s cells %s inner %s\n",l,sz[d.seed].c_str(),sd[d.seed].c_str(),d.u.c_str(),nm(d.h).c_str());return 0;}
   d.sc=(d.h.size()-best)+WW*d.h.size();}
  size_t tot=nx.size();if(nx.size()>BM){nth_element(nx.begin(),nx.begin()+BM,nx.end(),[](const Nd&a,const Nd&b){return a.sc<b.sc;});nx.resize(BM);}cur=nx;if(cur.empty()){printf("dead at level %d\n",l);return 0;}if(l%10==0){auto it=min_element(cur.begin(),cur.end(),[](const Nd&a,const Nd&b){return a.sc<b.sc;});printf("%d %zu best %.1f %s\n",l,tot,it->sc,nm(it->h).substr(0,160).c_str());fflush(stdout);}}
}
