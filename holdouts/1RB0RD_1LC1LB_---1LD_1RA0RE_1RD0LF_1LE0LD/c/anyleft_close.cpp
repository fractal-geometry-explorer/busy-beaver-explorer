/* anyleft_close CL KL MAXCLASSES SECONDS CR KR (env PP = period of the caps, default 2): forward closed set from D at the right end with any left tape; each side is known by
 * its nearest KL (KR) gaps, capped at CL (CR) modulo PP, and only cells that were written can be read back.  Prints CLOSED or HALT. */
// as cps2, bitset version without histories. args C K maxclasses seconds
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;int C,K,CR,KR;const char*T="1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";const char ZZ=100;
int PP=2;struct Side{int C,K;unordered_map<string,int> id;vector<string> qs;vector<array<int,2>> cn;vector<vector<pair<int,int>>> pops;
 int get(const string&q){auto it=id.find(q);if(it!=id.end())return it->second;int k=qs.size();id[q]=k;qs.push_back(q);cn.push_back({-1,-1});pops.push_back({});return k;}
 string cons(int x,const string&q){if(q[1]==ZZ)return string{(char)x,1,ZZ};if(x!=q[0]){string r=q;int a=r[1];r[1]=a==C?C-PP+1:a+1;r[0]=x;return r;}string s{(char)x,1};s+=q.substr(1);int n=s.size()-1;if(s.back()==ZZ)n--;if(n>K)s.resize(K+1);return s;}};
Side X[2];size_t N,W;vector<u> cf[6],wl[6];/* cf[s][r*W+l], wl[t][l*W+r2] */
struct It{int l,r;char s;};vector<It> st;u cnt=0;
struct Ed{int d,x,q,k;};vector<Ed> eds;
static bool setb(vector<u>&v,size_t a,size_t b){u&w=v[a*W+(b>>6)];u m=1ull<<(b&63);if(w&m)return false;w|=m;return true;}
void die(const char*m){printf("C%d K%d / C%d K%d %s: set %llu left %zu right %zu\n",C,K,CR,KR,m,cnt,X[0].qs.size(),X[1].qs.size());exit(0);}
inline void add(int l,int s,int r){if(setb(cf[s],r,l)){cnt++;st.push_back({l,r,(char)s});}}
inline int push(int d,int x,int q){int z=X[d].cn[q][x];if(z>=0)return z;int k=X[d].get(X[d].cons(x,X[d].qs[q]));if((size_t)k>=N)die("too many classes");X[d].cn[q][x]=k;X[d].pops[k].push_back({x,q});eds.push_back({d,x,q,k});return k;}
inline void go(int l,int s,int x,int r1){const char*a=T+s*7+x*3;if(a[0]=='-')die("HALT");int w=a[0]-'0',t=a[2]-'A';if(a[1]=='R')add(push(0,w,l),t,r1);else{int r2=push(1,w,r1);if(setb(wl[t],l,r2)){auto&P=X[0].pops[l];for(size_t i=0;i<P.size();i++){auto p=P[i];add(p.second,t,push(1,p.first,r2));}}}}
int main(int c,char**v){if(getenv("PP"))PP=atoi(getenv("PP"));C=atoi(v[1]);K=atoi(v[2]);N=atof(v[3]);double lim=atof(v[4]);CR=c>5?atoi(v[5]):C;KR=c>6?atoi(v[6]):K;X[0].C=C;X[0].K=K;X[1].C=CR;X[1].K=KR;W=(N+63)/64;for(int i=0;i<6;i++){cf[i].assign(N*W,0);wl[i].assign(N*W,0);}
 string B{0,ZZ};for(int d=0;d<2;d++){int b=X[d].get(B);X[d].pops[b].push_back({0,b});if(!d)X[d].pops[b].push_back({1,b});}add(0,3,0);auto t0=clock();u n=0;
 while(!st.empty()||!eds.empty()){
  if(!eds.empty()){Ed e=eds.back();eds.pop_back();if(e.d==1){for(int s=0;s<6;s++)for(size_t w=0;w<W;w++){u m=cf[s][e.k*W+w];while(m){int b=__builtin_ctzll(m);m&=m-1;go(w*64+b,s,e.x,e.q);}}}
   else for(int t=0;t<6;t++)for(size_t w=0;w<W;w++){u m=wl[t][e.k*W+w];while(m){int b=__builtin_ctzll(m);m&=m-1;add(e.q,t,push(1,e.x,w*64+b));}}continue;}
  It f=st.back();st.pop_back();for(size_t i=0;i<X[1].pops[f.r].size();i++){auto p=X[1].pops[f.r][i];go(f.l,f.s,p.first,p.second);}
  if(!(++n&0xfffff)&&(double)(clock()-t0)/CLOCKS_PER_SEC>lim)die("time");}
 die("CLOSED");}
