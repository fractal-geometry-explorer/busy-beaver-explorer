// longest signal sequence that d cells can answer when nothing ever comes back from further left (right side chooses how the head enters)
#include <bits/stdc++.h>
using namespace std;int W[6][2]={{1,1},{1,1},{1,0},{-1,1},{1,0},{0,1}},D[6][2]={{1,1},{1,-1},{-1,-1},{0,-1},{1,-1},{1,1}},N[6][2]={{1,5},{2,2},{3,4},{0,4},{5,1},{0,4}};
int main(){for(int d=1;d<=22;d++){size_t Q=1u<<d;vector<int> best(Q,-2);vector<array<int,4>> nx(Q);for(size_t c=0;c<Q;c++)for(int s=1;s<=4;s++){unsigned t=c;int p=0,st=s;/* bit 0 = rightmost */nx[c][s-1]=-1;for(int k=0;k<100000;k++){int b=t>>p&1;if(st==3&&!b)break;t=(t&~(1u<<p))|(unsigned(W[st][b])<<p);int dd=D[st][b];st=N[st][b];p-=dd;if(p<0){nx[c][s-1]=t;break;}if(p>=d)break;}}
  // longest path / cycle by iterative dfs
  vector<char> col(Q,0);bool cyc=false;int mx=0;for(size_t r=0;r<Q&&!cyc;r++){if(col[r])continue;vector<pair<int,int>> st{{(int)r,0}};col[r]=1;best[r]=0;while(st.size()&&!cyc){auto&[u,i]=st.back();if(i==4){int v=u;col[v]=2;mx=max(mx,best[v]);st.pop_back();if(st.size())best[st.back().first]=max(best[st.back().first],best[v]+1);continue;}int y=nx[u][i++];if(y<0)continue;if(col[y]==1){cyc=true;break;}if(col[y]==2){best[u]=max(best[u],best[y]+1);continue;}col[y]=1;best[y]=0;st.push_back({y,0});}}
  printf("d%d %s",d,cyc?"endless":to_string(mx).c_str());puts("");}}
