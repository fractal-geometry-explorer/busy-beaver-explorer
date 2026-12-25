// usage: g++ -O3 -o joint joint.cpp && ./joint STEPS < start.txt   (start.txt: step and tape of each machine at the common start, see README)
// joint run: shared tape + tail pair; reports arrivals (tail class, state) and clean stretch; stops at a desync
#include <bits/stdc++.h>
using namespace std;typedef string S;
int W[6][2]={{1,1},{1,1},{1,0},{-1,1},{1,0},{0,1}},D[6][2]={{1,1},{1,-1},{-1,-1},{0,-1},{1,-1},{1,1}},N[6][2]={{1,5},{2,2},{3,4},{0,4},{5,1},{0,4}};
long c1,c2;int runin(int s,S&t,long&c){int p=0;for(int n=0;n<1000000;n++){if(p==(int)t.size())t+='0';int b=t[p]-'0';if(s==3&&!b)return -2;t[p]='0'+W[s][b];int d=D[s][b];s=N[s][b];p+=d;c++;if(p<0)return s;}return -3;}
void trimz(S&a){while(a.size()&&a.back()=='0')a.pop_back();}
int main(int c,char**v){long T=atol(v[1]);int k=6;S sa,sb;long na,nb;cin>>na>>sa>>nb>>sb;c1=na;c2=nb;
 auto red=[&](S&x,S&y,S&pre){size_t M=max(x.size(),y.size());x.resize(M,'0');y.resize(M,'0');size_t l=0;while(l<M&&x[l]==y[l])l++;l=l>(size_t)k?l-k:0;pre=x.substr(0,l);x=x.substr(l);y=y.substr(l);trimz(x);trimz(y);};
 S w;red(sa,sb,w);vector<char>t(3000000,0);size_t p=t.size();for(char q:w)t.push_back(q-'0');int s=4;map<tuple<S,S,int>,long> C;long ph=0;
 long st=0;for(;st<T;st++){if(p>=t.size()){C[{sa,sb,s}]++;long o1=c1,o2=c2;int r1=runin(s,sa,c1),r2=runin(s,sb,c2);if(r1!=r2||r1<0){printf("DESYNC st %ld\n",st);return 1;}S pre;red(sa,sb,pre);s=r1;p=t.size()-1;for(char q:pre)t.push_back(q-'0');ph++;continue;}
  int bb=t[p];if(s==3&&!bb){printf("BOTH HALT\n");return 0;}t[p]=W[s][bb];int d=D[s][bb];s=N[s][bb];p+=d;c1++;c2++;}
 printf("joint steps %ld: first machine at step %ld, second at %ld, tail visits %ld, classes %zu, cells %zu\n",st,c1,c2,ph,C.size(),t.size()-3000000);for(auto&z:C)printf("%s %s %c %ld\n",get<0>(z.first).c_str(),get<1>(z.first).c_str(),'A'+get<2>(z.first),z.second);}
