#define NOMAIN
#include "reg.hpp"
// one automaton: level v words after N+v wall blocks; seeds, all epochs, and everything after N blocks
int main(int c,char**v){string nm=v[1],sd=v[2];int N=atoi(v[3]);map<int,Dfa> L;auto add=[&](const string&f,int q){ifstream i(f);if(!i)return;i.close();Dfa A=load(f);if(!A.empty())L[q]=uni(L[q],A);};
 for(int q=-14;q<0;q++){for(string t:{"O","E"}){add("sd_"+sd+"_"+t+to_string(q),q);for(int e=0;e<40;e++)add("tb/"+nm+"_"+t+"_"+to_string(e)+"_"+to_string(q),q);}}
 for(auto&p:L)printf("%d:%d ",p.first,p.second.size());
 Nfa M;int s=M.add();M.st={s};auto put=[&](const Dfa&A,int at){int o=M.e.size();for(int i=0;i<A.size();i++)M.add();for(int i=0;i<A.size();i++){M.acc[o+i]=A.a[i];for(int k=0;k<2;k++)if(A.t[i][k]>=0)M.e[o+i].push_back({k,o+A.t[i][k]});}M.e[at].push_back({-1,o});};
 vector<int> wall={s};for(int i=0;i<N;i++){int e=M.add();M.path(wall.back(),"11s",e);wall.push_back(e);}
 for(auto&p:L)put(p.second,wall[N+p.first]);
 Dfa ALL;ALL.t={{1,0},{1,0}};ALL.a={1,0};Dfa EV;EV.t={{1,0},{2,0},{2,0}};EV.a={0,0,1};put(ALL,wall[N]);put(EV,wall[N]);
 Dfa D=det(M);printf("\nD %d\n",D.size());save(D,"D_"+nm);}
