// block lists of 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE at each sweep start (state B on the blank right end)
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){string M="1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE";double S=atof(v[1]);int mode=atoi(v[2]);
 int W[6][2],R[6][2],N[6][2];for(int s=0;s<6;s++)for(int b=0;b<2;b++){string x=M.substr(s*7+3*b,3);W[s][b]=x[0]=='1';R[s][b]=x[1]=='R'?1:-1;N[s][b]=x[2]=='-'?-1:x[2]-'A';}
 const int O=1<<20;vector<char>t(2*O);int x=O,s=0,hi=O-1,lo=O;vector<int>prev;long sw=0;int minx=O;
 for(double i=0;i<S;i++){int b=t[x];
  if(s==1&&x>hi){ // sweep start
   vector<int>g;int cnt=0;int p=x-1;if(!t[p]){hi=x;}else{int last=p;cnt=1;for(int y=p-1;y>=lo-1;y--){if(t[y]){int gap=last-y;if(gap==2)cnt++;else{if(gap==1){cnt=cnt;g.push_back(cnt);g.push_back(-1);cnt=1;}else{g.push_back(cnt);for(int z=5;z<=gap;z+=2)g.push_back(0);if(gap%2==0)g.push_back(-gap);cnt=1;}}last=y;}}g.push_back(cnt);
    sw++;
    if(mode==0){printf("%ld:",sw);for(int q:g)printf(" %d",q);puts("");}
    if(mode==1&&prev.size()){string o;int n=max(g.size(),prev.size());if(g.size()!=prev.size()){printf("%ld LEN %zu->%zu min %d |",sw,prev.size(),g.size(),O-minx);for(size_t j=0;j<g.size();j++)printf(" %d",g[j]);puts("");}}
    if(mode==2&&prev.size()&&g.size()==prev.size()){printf("%ld last %d v %d:",sw,prev[0],__builtin_ctz(g[0]));for(size_t j=1;j<g.size();j++)if(g[j]!=prev[j])printf(" b%zu(%d)%+d",j,prev[j],g[j]-prev[j]);puts("");}
    prev=g;minx=x;}
  }
  t[x]=W[s][b];int q=N[s][b];if(q<0){puts("HALT");return 0;}x+=R[s][b];s=q;if(x>hi+1)hi=x-1;if(x<lo)lo=x;if(x<minx)minx=x;if(x==hi+1){}
  if(t[x]&&x>hi)hi=x; if(W[0][0]){} }
 if(prev.size()){printf("final:");for(int q:prev)printf(" %d",q);puts("");}}
