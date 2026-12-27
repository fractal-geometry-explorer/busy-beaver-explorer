#define NOMAIN
#include "reg.hpp"
// breadth first by epoch: exact one-languages below level 0, until none is left
int main(int c,char**v){CAPZ=atoi(v[1]);PER=atoi(v[2]);int T=atoi(v[3]);string name=v[4];CAPV=1;now();
 Dfa ALL;ALL.t={{1,0},{1,0}};ALL.a={1,0};Dfa EV;EV.t={{1,0},{2,0},{2,0}};EV.a={0,0,1};
 auto evenlead2=[&](const Dfa&A){return filt(A,0,[](int f,char a){int p=f/4,o=f%4;if(a=='1')return p*4+min(o+1,3);return o==0?(p^1)*4:0;},[](int f){return !(f%4==2&&f/4==0);});};
 auto diff=[&](const Dfa&A,const Dfa&B){ // A minus B
  if(B.empty())return A;UM<int> id;vector<pair<int,int>> q={{0,0}};id[0]=0;vector<array<int,2>> t;vector<char> a;
  for(size_t i=0;i<q.size();i++){auto p=q[i];a.push_back(A.a[p.first]&&!(p.second>=0&&B.a[p.second]));array<int,2> d={-1,-1};for(int c=0;c<2;c++){int x=A.t[p.first][c];if(x<0)continue;int y=p.second<0?-1:B.t[p.second][c];auto it=id.emplace(((unsigned long long)x<<32)|(unsigned)y,(int)q.size());if(it.second)q.push_back({x,y});d[c]=it.first->second;}t.push_back(d);}
  return minim(t,a);};
 map<int,vector<Dfa>> SO,SE;int DM=atoi(v[5]);auto less_=[&](Dfa A,map<int,vector<Dfa>>&S,int v){for(auto&B:S[v]){if(B.size()>DM)continue;Dfa C=diff(A,B);if(C.empty())return C;if(C.size()<=A.size())A=C;}return A;};
 struct CW{int first;string second;};vector<CW> cex;int now_t=0,T0=atoi(getenv("T0"));struct PW{string w;vector<int> r;};vector<PW> pw;{ifstream g(getenv("POOL"));string l;while(getline(g,l)){istringstream q(l);PW p;q>>p.w;int x;while(q>>x)p.r.push_back(x);pw.push_back(p);}}
 // first = highest level from which the word is not back in time (0: never a problem)
 auto retime=[&](int tt){now_t=tt;cex.clear();for(auto&p:pw){int f=-99;for(size_t k=0;k<p.r.size();k++)if(p.r[k]>max(T0-tt,1)){f=-(int)k-1;break;}if(f>-99)cex.push_back({f,p.w});}};
 size_t BMX=getenv("BMX")?atoi(getenv("BMX")):40;int S=atoi(v[6]);auto mem=[&](const Dfa&A,const string&s){int q=0;if(A.empty())return false;for(char c:s){q=A.t[q][c=='1'?0:1];if(q<0)return false;}return (bool)A.a[q];};
 auto ptest=[&](const Dfa&B,const Dfa&A,int v){for(auto&p:cex)if(p.first>=v&&mem(B,p.second)&&!mem(A,p.second))return false;return true;};
 struct AB{int j,p,z,q;};vector<AB> tab{{12,2,4,0},{12,2,4,8},{12,2,4,14},{12,3,8,8},{16,2,4,8},{16,2,4,16},{16,3,8,8},{16,3,8,14},{20,2,4,14},{20,3,8,14},{24,2,4,20},{24,3,8,20}};
 map<pair<char,int>,size_t> stt;auto sm=[&](const Dfa&A,int v,char ty){if(A.size()<=S)return A;Dfa best=A;AB bb{99,0,0,0};size_t&st=stt[{ty,v}];for(size_t i=st;i<tab.size();i++){auto k=tab[i];Dfa B;{size_t L0=LIMIT;LIMIT=400000;try{B=rgram(A,k.j,k.p,k.z,k.q);}catch(int){LIMIT=L0;continue;}LIMIT=L0;}if(B.size()>=max(S,A.size()/2))continue;if(getenv("SH")&&ty=='E'){int n=0;string w;for(auto&p:cex)if(p.first>=v&&mem(B,p.second)&&!mem(A,p.second)){n++;if(w.empty()||p.second.size()<w.size())w=p.second;}printf("      E%d A %d j%d p%d z%d h%d -> %d bad %d %s\n",v,A.size(),k.j,k.p,k.z,k.q,B.size(),n,w.c_str());}
 {vector<const string*> bw;for(auto&p:cex)if(p.first>=v&&mem(B,p.second)&&!mem(A,p.second)){bw.push_back(&p.second);if(bw.size()>BMX)break;}
  if(bw.size()&&bw.size()<=BMX){Nfa N;N.st={N.add()};for(auto*s:bw){int u=N.st[0];for(char c:*s){int w=N.add();N.e[u].push_back({c=='1'?0:1,w});u=w;}N.acc[u]=1;}B=diff(B,det(N));if(B.size()>=max(S,A.size()/2))continue;}}
 if(ptest(B,A,v)){best=B;bb=k;if(ty=='E')st=i;break;}}printf("   simplify %c%d %d -> %d (j%d c%d z%d h%d) %.1f\n",ty,v,A.size(),best.size(),bb.j,bb.p,bb.z,bb.q,now());fflush(stdout);return best;};
 auto wid=[&](const Dfa&A,int v){static const int CZ[]={3,5,9,17},PR[]={2,4,8,16};for(int k=1;k<4;k++){CAPZ=CZ[k];PER=PR[k];Dfa B=widen(A);if(ptest(B,A,v))return B;}return A;};
 if(getenv("SEED"))for(int q=-14;q<0;q++){string s=string("sd_")+getenv("SEED")+"_";for(string ty:{"O","E"}){ifstream f(s+ty+to_string(q));if(!f)continue;Dfa G=load(s+ty+to_string(q));if(!G.empty())(ty=="O"?SO:SE)[q].push_back(G);}}
 MD L;L[0]=ALL;
 for(int t=0;t<T;t++){MD nx;MD D,P;stt.clear();retime(t);
  auto one=[&](const Dfa&x,int v){MD r;if(x.empty())return;strip_(x,v,r);for(auto&p:r)if(p.first<0&&!p.second.empty())nx[p.first]=uni(nx[p.first],p.second);};
  auto ev=[&](const Dfa&x,int v){MD r;if(x.empty())return;strip_(x,v,r);for(auto&p:r)if(p.first<0&&!p.second.empty()){Dfa w=less_(p.second,SE,p.first);if(w.empty()||subset(w,D[p.first]))continue;w=sm(wid(w,p.first),p.first,'E');if(!subset(w,D[p.first])){D[p.first]=uni(D[p.first],w);P[p.first]=uni(P[p.first],w);}}};
  if(!t){P[0]=EV;}
  for(auto&p:L){Dfa X=cross(p.second);one(ones(X),p.first);ev(evs(X),p.first);}
  int n=0;while(P.size()){auto it=prev(P.end());int v=it->first;Dfa A=it->second;P.erase(it);n++;ev(drain(A,0),v);ev(drain(A,1),v-1);Dfa o=evenlead2(A);for(int w=0;w<3;w++){Dfa r=round_(o,w);one(ones(r),v-w);ev(evs(r),v-w);}
   if(getenv("VB")){printf("   %d at %d:",n,v);for(auto&p:D)printf(" %d:%d",p.first,p.second.size());printf(" %.1f\n",now());fflush(stdout);}}
  {MD n2;for(auto&p:nx){Dfa w=less_(p.second,SO,p.first);if(!w.empty())n2[p.first]=sm(w,p.first,'O');}nx=n2;for(auto&p:nx)SO[p.first].push_back(p.second);for(auto&p:D)if(!p.second.empty())SE[p.first].push_back(p.second);}
  printf("t%d steps %d O",t,n);for(auto&p:nx)printf(" %d:%d",p.first,p.second.size());printf(" | E");for(auto&p:D)printf(" %d:%d",p.first,p.second.size());printf(" %.1f\n",now());fflush(stdout);
  for(auto&p:nx)save(p.second,"tb/"+name+"_O_"+to_string(t)+"_"+to_string(p.first));for(auto&p:D)if(!p.second.empty())save(p.second,"tb/"+name+"_E_"+to_string(t)+"_"+to_string(p.first));
  L=nx;if(L.empty()){puts("CLOSED");return 0;}}
}
