// windows M STEPS : distinct tape pieces of 7..61 cells at edge visits after round 60; writes S_6.txt .. S_60.txt for joint
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u64;int W[6][2],D[6][2],N[6][2];
int main(int c,char**v){const char*m=v[1];for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=m+s*7+b*3;if(t[0]=='-'){N[s][b]=-1;continue;}W[s][b]=t[0]-'0';D[s][b]=t[1]=='R'?1:-1;N[s][b]=t[2]-'A';}
 double S=atof(v[2]);const long L=1<<24;vector<char> T(L);long p=L/2,lo=p,hi=p,ep=0;int s=0;vector<int> ms{7,13,17,21,31,41,61};vector<unordered_set<u64>> H(ms.size());double nx=1e7;
 for(double st=0;st<S;st++){if(p<lo){lo=p;if(s==4&&++ep>60)for(size_t j=0;j<ms.size();j++){int k=ms[j];u64 w=0,mk=k==64?~0ULL:(1ULL<<k)-1;for(long i=p+1;i<=hi+k+4;i++){w=(w<<1|T[i])&mk;if(i>=p+k)H[j].insert(w);}}}hi=max(hi,p);
  if(st>=nx){printf("%.0e steps, %ld rounds, tape %ld:",st,ep,hi-lo);for(size_t j=0;j<ms.size();j++)printf(" m%d:%zu",ms[j],H[j].size());puts("");for(size_t j=0;j<ms.size();j++){ofstream o("S_"+to_string(ms[j]-1)+".txt");for(u64 w:H[j]){o<<"J ";for(int k=ms[j]-1;k>=0;k--)o<<(w>>k&1);o<<"\n";}}fflush(stdout);nx*=3;}
  int b=T[p];T[p]=W[s][b];p+=D[s][b];s=N[s][b];}}
