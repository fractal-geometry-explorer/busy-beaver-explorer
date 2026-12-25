/* Is Conjecture 1 of ../README.md provable with a small automaton on the LEFT side?  Exhaustive search.
 *
 *   g++ -O3 -march=native -o wall_dfa_left wall_dfa_left.cpp && ./wall_dfa_left N RUN SECONDS
 *
 * Same start as wall_dfa_right.cpp (RUN 0: X ends in a single 1; RUN 3: in at least four 1s).  A deterministic automaton with at most N
 * states reads the left side from the blank end towards the head; the last cell read, and whether everything is blank, are known besides,
 * and 0 0 never occurs.  The right side is kept exactly, as a stack.  "none" means that no automaton of this size gives a proof. */
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <bitset>
#include <array>
#include <vector>
#include <ctime>
using namespace std;
typedef bitset<1100> B;
int T[6][2][3]={{{1,1,1},{0,1,5}},{{1,-1,2},{1,-1,5}},{{1,1,3},{1,-1,2}},{{0,0,-1},{1,1,4}},{{0,1,2},{1,1,5}},{{1,1,0},{0,-1,1}}};
int NN,need;long nodes=0;int D[16][2];
int check(int n){int NC=18*n,K=NC+2*NC,tot=K+4;static vector<array<B,3>> tr;tr.assign(tot,{});
 auto cid=[&](int s,int q,int l){return 18*q+3*s+l;};
 static bool re[16][3],st[16][3][4];memset(re,0,sizeof re);memset(st,0,sizeof st);
 vector<array<int,3>> w;st[0][2][0]=1;w.push_back({0,2,0});
 while(!w.empty()){auto e=w.back();w.pop_back();int q=e[0],l=e[1],k=e[2];re[q][l]=1;
  for(int a=0;a<2;a++){if(a==0&&l!=1)continue;int d=D[q][a];if(d<0)continue;int k2=a?min(k+1,need):0;if(!st[d][a][k2]){st[d][a][k2]=1;w.push_back({d,a,k2});}}}
 // chain: 1 W
 tr[K][1][K+1]=1;tr[K+1][2][K+2]=1;
 for(int q=0;q<n;q++)for(int l=0;l<3;l++)if(st[q][l][need]&&(need?l==1:l!=1))tr[cid(2,q,l)][1][K]=1;
 bool ch=true;while(ch){ch=false;
  for(int q=0;q<n;q++)for(int l=0;l<3;l++)if(re[q][l])for(int s=0;s<6;s++){int c=cid(s,q,l);
   if(tr[c][2].any()){if(s>=2&&s<=4)return 0;}
   for(int b=0;b<2;b++){B&t=tr[c][b];if(t.none())continue;if(s==3&&!b)return 0;
    int*r=T[s][b];int a=r[0],s2=r[2];
    if(r[1]>0){int d,l2=a;if(l==2&&!a){d=0;l2=2;}else if(!a&&l==0)continue;else d=D[q][a];if(d<0)continue;int c2=cid(s2,d,l2);
     for(int x=t._Find_first();x<tot;x=t._Find_next(x))for(int h=0;h<3;h++){B&w=tr[c2][h];B o=w|tr[x][h];if(o!=w){w=o;ch=true;}}}
    else{auto push=[&](int q0,int l0,int x){int c2=cid(s2,q0,l0),m=NC+2*c2+x;if(!tr[c2][x][m]){tr[c2][x][m]=1;ch=true;}B&w=tr[m][a];B o=w|t;if(o!=w){w=o;ch=true;}};
     if(l==2)push(0,2,0);else for(int q0=0;q0<n;q0++)if(D[q0][l]==q)for(int l0=(l?0:1);l0<3;l0++)if(re[q0][l0]&&!(l==0&&l0==2))push(q0,l0,l);}
   }}}
 return 1;}
bool found=false;double lim;
void dfs(int n){if(found||clock()/1e6>lim)return;nodes++;if(!check(n))return;
 // first undefined transition of a reached pair
 int q=-1,a=0;{vector<pair<int,int>>st;st.push_back({0,2});bool z[16][3]={};z[0][2]=1;
  for(size_t i=0;i<st.size()&&q<0;i++){int p=st[i].first,l=st[i].second;for(int b=1;b>=0;b--){if(!b&&l!=1)continue;int d=D[p][b];if(d<0){q=p;a=b;break;}if(!z[d][b]){z[d][b]=1;st.push_back({d,b});}}}}
 if(q<0){found=true;printf("FOUND %d\n",n);for(int i=0;i<n;i++)printf("%d %d\n",D[i][0],D[i][1]);return;}
 for(int d=0;d<=n&&d<NN;d++){D[q][a]=d;if(d==n)D[n][0]=D[n][1]=-1;dfs(d==n?n+1:n);D[q][a]=-1;if(found)return;}}
int main(int c,char**v){if(c<4)return 1;NN=atoi(v[1]);need=atoi(v[2]);lim=atof(v[3]);memset(D,-1,sizeof D);dfs(1);printf("left N %d nodes %ld %s time %.1f\n",NN,nodes,found?"found":clock()/1e6>lim?"timeout":"none",clock()/1e6);}
