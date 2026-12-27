// Random block lists of the three kinds (README, "Run-outs of the second kind"): how many halt within MAX steps?
//   g++ -O2 -pthread -o kinds c/kinds.cpp;  ./kinds 4000 1e6 4 4     (lists per thread, MAX, block size in units of 6, walls)
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef long long ll;
int main(int c,char**v){const char*M="1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF";int W[6][2],D[6][2],S[6][2];for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+s*7+r*3;if(p[0]=='-')S[s][r]=-1;else{W[s][r]=p[0]-'0';D[s][r]=p[1]=='R'?1:-1;S[s][r]=p[2]-'A';}}
 int T=atoi(v[1]);ll MAX=atof(v[2]);int SZ=atoi(v[3]),KM=atoi(v[4]),bad=c>5?atoi(v[5]):0;mutex mu;map<string,array<int,2>>st;vector<thread>th;int shown=0;
 for(int j=0;j<4;j++)th.emplace_back([&,j]{mt19937 rg(j*77+T);vector<char>t(1<<17);for(int it=0;it<T;it++){
   int chain=rg()%2; // 1 odd
   int k=rg()%(KM+1);int Li=rg()%3;string L=Li==0?"":Li==1?"10":"110";int n1=2*(rg()%SZ);if((Li<2)==(chain==1))n1++;
   int odd=-1,oR=0;if(chain==0){if(k<2)continue;odd=rg()%(k-1);oR=rg()%2?1:5;}if(bad){if(k<2)continue;odd=rg()%(k-1);oR=bad;}
   string s=L,d=L+" a"+to_string(n1);auto A=[&](int n){while(n--)s+="100";};A(n1);bool fold=n1==0&&Li==1; if(n1==0&&Li==0&&0)continue;
   for(int i=0;i<k;i++){int r=1+(rg()%2?0:rg()%4);for(int q=0;q<r;q++)s+="1010";d+=" w"+to_string(r);if(i<k-1){int R=6*(1+rg()%SZ);if(i==0&&n1==0&&(Li==1))R-=3;if(i==odd)R+=oR-(oR==5?6:0);A(R);d+=" a"+to_string(R);}}
   int cc=6*(1+rg()%(2*SZ))-(rg()%2);if(k==0)continue;A(cc);d+=" a"+to_string(cc)+(chain?" O":" E");s+="110";
   fill(t.begin(),t.end(),0);int o=60000;for(size_t i=0;i<s.size();i++)t[o+i]=s[i]-'0';int h=o+s.size()-2,q=0;bool H=false;ll n;for(n=0;n<MAX;n++){int b=t[h];if(S[q][b]<0){H=true;break;}t[h]=W[q][b];h+=D[q][b];q=S[q][b];if(h<5||h>131000)break;}
   lock_guard<mutex>g(mu);string key=string(chain?"odd ":"even ")+(odd>=0?"R"+to_string(oR):"")+(n1==0?" n0 ":" ")+"L"+L;st[key][0]++;if(H){st[key][1]++;if(shown++<14)printf("HALT %lld %s\n",n,d.c_str());}}});
 for(auto&x:th)x.join();for(auto&x:st)printf("%s: %d halts %d\n",x.first.c_str(),x.second[0],x.second[1]);}
