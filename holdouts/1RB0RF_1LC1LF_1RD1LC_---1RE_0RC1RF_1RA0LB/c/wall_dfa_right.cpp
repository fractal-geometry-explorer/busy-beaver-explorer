/* Is Conjecture 1 of ../README.md provable with a small automaton on the RIGHT side?  Exhaustive search.
 *
 *   g++ -O3 -march=native -o wall_dfa_right wall_dfa_right.cpp && ./wall_dfa_right N RUN SECONDS
 *
 * Start: C on the last cell of X, then a 1, then three 0s (the wall).  X is any left side without 0 0 whose last run of 1s is a single 1
 * (RUN 0), has at least four 1s (RUN 3), or has 5, 9, 13, ... 1s (RUN 4).  A deterministic automaton with at most N states reads the right side from the
 * wall towards the head; the left side is kept exactly, as a stack, by saturation.  The search tries every automaton, choosing a
 * transition only when it is needed, and drops one as soon as a halt, or an arrival at the wall in C, D or E, becomes possible.
 * "found" would be a proof; "none" means that no automaton of this size gives one. */
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <bitset>
#include <vector>
#include <array>
#include <ctime>
using namespace std;
typedef bitset<1400> B;
int T[6][2][3]={{{1,1,1},{0,1,5}},{{1,-1,2},{1,-1,5}},{{1,1,3},{1,-1,2}},{{0,0,-1},{1,1,4}},{{0,1,2},{1,1,5}},{{1,1,0},{0,-1,1}}};
int NN,need;long nodes=0;int D[16][2];
// stack automaton: controls (state s, head cell b, class q) | one middle state per (control, symbol) | the language of the start
// returns 0 bad, 1 closed, 2 undefined (uq,ua)
int check(int n,int&uq,int&ua){int NC=12*n,K=NC+2*NC;enum{O=0,Zz=1,FIN=2,K1=3};
 int tot=K+8;static vector<array<B,3>> tr;tr.assign(tot,{});
 auto cid=[&](int s,int b,int q){return 12*q+2*s+b;};
 // chain: o: 1->o,0->z,Z->FIN ; z: 1->o
 tr[K+O][1][K+O]=1;tr[K+O][0][K+Zz]=1;tr[K+O][2][K+FIN]=1;tr[K+Zz][1][K+O]=1;
 int c0=cid(2,1,D[0][1]);
 // left stack = 1^(need) then anything
 if(need==4){int p=c0;for(int i=0;i<3;i++){tr[p][1][K+K1+i]=1;p=K+K1+i;}tr[p][1][K+K1+3]=1;p=K+K1+3;tr[p][0][K+Zz]=1;tr[p][2][K+FIN]=1;tr[p][1][K+K1]=1;}
 else if(need==0){tr[c0][0][K+Zz]=1;tr[c0][2][K+FIN]=1;}
 else{int p=c0;for(int i=0;i<need;i++){int x=i==need-1?K+O:K+K1+i;tr[p][1][x]=1;p=x;}}
 bool ch=true;uq=-1;
 while(ch){ch=false;
  for(int q=0;q<n;q++)for(int s=0;s<6;s++)for(int b=0;b<2;b++){int c=cid(s,b,q);
   for(int g=0;g<3;g++){B&t=tr[c][g];if(t.none())continue;
    if(s==3&&!b)return 0;
    int*r=T[s][b];int a=r[0],s2=r[2];
    if(r[1]<0){int d=D[q][a];if(d<0){if(uq<0||q*2+a<uq*2+ua){uq=q;ua=a;}continue;}
      if(g==2){B&w=tr[cid(s2,0,d)][2];B o=w|t;if(o!=w){w=o;ch=true;}}
      else{int c2=cid(s2,g,d);for(int x=t._Find_first();x<tot;x=t._Find_next(x))for(int h=0;h<3;h++){B&w=tr[c2][h];B o=w|tr[x][h];if(o!=w){w=o;ch=true;}}}}
    else{if(q==0){if(s2>=2&&s2<=4)return 0;}
      for(int q0=0;q0<n;q0++)for(int x=0;x<2;x++)if(D[q0][x]==q){int c2=cid(s2,x,q0);
        if(g==2&&a==0){B&w=tr[c2][2];B o=w|t;if(o!=w){w=o;ch=true;}}
        else{int m=NC+2*c2+a;if(!tr[c2][a][m]){tr[c2][a][m]=1;ch=true;}B&w=tr[m][g];B o=w|t;if(o!=w){w=o;ch=true;}}}}
   }}}
 return uq<0?1:2;}
double lim;bool found=false;
void dfs(int n){if(found||clock()/1e6>lim)return;nodes++;int q,a;int r=check(n,q,a);if(r==0)return;if(r==1){found=true;printf("FOUND %d states\n",n);for(int i=0;i<n;i++)printf("%d %d\n",D[i][0],D[i][1]);return;}
 for(int d=1;d<=n&&d<NN;d++){D[q][a]=d;if(d==n)D[n][0]=D[n][1]=-1;dfs(d==n?n+1:n);D[q][a]=-1;if(found)return;}}
int main(int c,char**v){if(c<4)return 1;NN=atoi(v[1]);need=atoi(v[2]);lim=atof(v[3]);memset(D,-1,sizeof D);D[0][1]=1;D[0][0]=-1;dfs(2);printf("N %d nodes %ld %s time %.1f\n",NN,nodes,found?"found":clock()/1e6>lim?"timeout":"none",clock()/1e6);}
