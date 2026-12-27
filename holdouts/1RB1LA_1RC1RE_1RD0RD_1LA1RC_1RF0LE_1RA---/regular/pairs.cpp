// Search all automata with up to N <= 10 states that read the tape left of the head as a single 1 and then pairs 10, 11.
// For each one the exact set of right-hand sides that may lead to a halt is computed, as in far.cpp; a proof if blank tape is not in it.
// usage: pairs N PART PARTS [six table entries]   (default: this machine)   A row that leaves the pairs counts as a halt.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 B;
static const char*TM[6]={"1RB1LA","1RC1RE","1RD0RD","1LA1RC","1RF0LE","1RA---"};
int N; int d[12][2]; long nodes=0,proofs=0; int part,parts; 
// cell states: 0 blank edge; 1+2p pair state p (odd height); 2+2p after a 1
static inline int ctz(B x){unsigned long long l=x;return l?__builtin_ctzll(l):64+__builtin_ctzll((unsigned long long)(x>>64));}
bool ok(int used){ // true if no halt from blank with the transitions known so far
 int n=1+2*used,S=6*n+1,H=6*n;static B T[2][140];for(int r=0;r<2;r++)for(int i=0;i<S;i++)T[r][i]=0;T[0][H]=T[1][H]=(B)1<<H;
 static int D[24][2];D[0][0]=0;D[0][1]=1;for(int p=0;p<used;p++){D[1+2*p][0]=-2;D[1+2*p][1]=2+2*p;for(int b=0;b<2;b++)D[2+2*p][b]=d[p][b]<0?-1:1+2*d[p][b];}
 struct Ru{int q,r,w,t;};static Ru L[3];int nl=0;
 for(int q=0;q<6;q++)for(int r=0;r<2;r++){const char*p=TM[q]+3*r;if(p[0]=='-'){for(int i=0;i<n;i++)T[r][6*i+q]|=(B)1<<H;continue;}
  int w=p[0]-'0',t=p[2]-'A';if(p[1]=='R'){for(int i=0;i<n;i++)if(D[i][w]==-2)T[r][6*i+q]|=(B)1<<H;else if(D[i][w]>=0)T[r][6*i+q]|=(B)1<<(6*D[i][w]+t);}else L[nl++]={q,r,w,t};}
 bool ch=true;while(ch){ch=false;for(int z=0;z<nl;z++)for(int i=0;i<n;i++)for(int b=0;b<2;b++){int j=D[i][b];if(j<0)continue;B m=T[b][6*i+L[z].t],a=0;while(m){int s=ctz(m);m&=m-1;a|=T[L[z].w][s];}B&dst=T[L[z].r][6*j+L[z].q];if(a&~dst){dst|=a;ch=true;}}}
 B v=1,f=1;while(f){int s=ctz(f);f&=f-1;B x=T[0][s]&~v;v|=x;f|=x;}return !(v>>H&1);}
void rec(int pos,int used){ // next transition to fill: pos = 2p+b
 if(pos==2*used){proofs++;printf("PROOF with %d pair states:",used);for(int p=0;p<used;p++)printf(" %d%d",d[p][0],d[p][1]);puts("");fflush(stdout);return;}
 int p=pos/2,b=pos&1;for(int x=0;x<=min(used,N-1);x++){d[p][b]=x;nodes++;int u=max(used,x+1);if(u>used){d[x][0]=d[x][1]=-1;}
  if(pos==5&&(int)((d[0][0]*7+d[0][1]*5+d[1][0]*3+d[1][1]+d[2][0]*11+x*13)%parts)!=part)continue;
  if(ok(u))rec(pos+1,u);}
 d[p][b]=-1;}
int main(int c,char**v){N=atoi(v[1]);part=atoi(v[2]);parts=atoi(v[3]);if(c>9)for(int i=0;i<6;i++)TM[i]=v[4+i];d[0][0]=d[0][1]=-1;rec(0,1);printf("N=%d part %d: %ld nodes, %ld proofs\n",N,part,nodes,proofs);}
