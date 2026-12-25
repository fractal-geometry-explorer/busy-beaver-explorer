// episode words of the real run: at each boundary (depth d from the edge at the start of the episode), the word of visits during that episode
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u64;int W[6][2],D[6][2],N[6][2];
int main(int c,char**v){const char*m=v[1];for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=m+s*7+b*3;if(t[0]=='-'){N[s][b]=-1;continue;}W[s][b]=t[0]-'0';D[s][b]=t[1]=='R'?1:-1;N[s][b]=t[2]-'A';}
 long S=atof(v[2]);int DM=atoi(v[3]);const long L=1<<24;vector<char> T(L);long p=L/2,lo=p,hi=p,st=0;int s=v[4][0]-'A';vector<string> w(DM+1);vector<map<string,long>> all(DM+1);long start=-1,ep=0,mxd=0;map<long,long> dep,grow;long far=0,ls=0;map<long,long> len;
 for(;st<S;st++){if(p<lo){if(s==4){if(start>=0){ep++;grow[start-p]++;long fd=far-start;int k=0;while((1L<<k)<fd)k++;dep[k]++;if(ep>300)for(int d=1;d<=DM;d++)all[d][w[d]]++;}start=p;far=p;for(auto&x:w)x.clear();}lo=p;}
  if(p>far)far=p;int b=T[p];if(N[s][b]<0){puts("halt");break;}T[p]=W[s][b];long q=p+D[s][b];s=N[s][b];if(start>=0){if(D[s][0]||1){long d=max(p,q)-start;if(d>=1&&d<=DM&&q!=p){w[d]+=char((q>p?'A':'a')+s);}}}p=q;}
 printf("steps %ld episodes %ld\n",st,ep);for(auto&g:grow)printf("growth %ld: %ld  ",g.first,g.second);puts("");for(auto&g:dep)printf("reach<=2^%ld: %ld  ",g.first,g.second);puts("");
 for(int d=1;d<=DM;d++)if(d<80||d%23==17||d%50==0){size_t mx=0;for(auto&x:all[d])mx=max(mx,x.first.size()/2);printf("d=%d: %zu words, longest %zu visits\n",d,all[d].size(),mx);}
 for(int d=1;d<=130;d++)for(auto&x:all[d])printf("W %d %ld %s\n",d,x.second,x.first.c_str());}
