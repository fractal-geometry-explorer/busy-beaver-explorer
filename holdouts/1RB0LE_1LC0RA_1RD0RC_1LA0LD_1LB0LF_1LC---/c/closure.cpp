// Closure of the run under a description of the two sides that counts runs modulo P.
// Each side is read towards the head as gaps (the number of 0s after each 1); equal gaps in a row are a run.  Of each side
// only the last ML (MR) runs are kept, a run by its length up to TH and modulo P beyond.  The program adds everything
// that can follow; "HALT" means that the description cannot exclude a halt, "CLOSED" would prove that there is none.
// 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- from START 0; its mirror twin 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC--- from 4.
// g++ -O2 -o closure closure.cpp && ./closure START ML MR TH P CAP      e.g. ./closure 0 3 3 1 3 3e7
#include <bits/stdc++.h>
using namespace std;typedef string S;typedef unsigned long long u;
static const int T[6][2][3]={{{1,1,1},{0,0,4}},{{1,0,2},{0,1,0}},{{1,1,3},{0,1,2}},{{1,0,0},{0,0,3}},{{1,0,1},{0,0,5}},{{1,0,2},{-1,0,0}}};
int P,TH;
struct Auto{int m;unordered_map<S,int>id;vector<S>nm;vector<array<int,2>>d;
 // summary: sequence of bytes: pairs (gap,class) ... last char = open gap count 'a'+z (0..6)
 int get(const S&s){auto it=id.find(s);if(it!=id.end())return it->second;int k=nm.size();id[s]=k;nm.push_back(s);d.push_back({-1,-1});return k;}
 int next(int x,int b){if(d[x][b]>=0)return d[x][b];S s=nm[x];int r;
  if(s=="0"){r=b?get("a"):x;} // blank only
  else{char z=s.back();if(!b){if(z<'g')s.back()=z+1;r=get(s);}
   else{s.pop_back();int n=s.size();if(n>=2&&s[n-2]==z){int k=s[n-1]-'0';k++;if(k>TH+P)k=TH+1;s[n-1]='0'+k;}else{s+=z;s+='1';if((int)s.size()>2*m)s=s.substr(s.size()-2*m);}
    s+='a';r=get(s);}}
  d[x][b]=r;return r;}};
Auto A[2];

struct HS{vector<u>t;size_t n=0,mask;HS(){t.assign(1<<20,~0ull);mask=t.size()-1;}static u hh(u x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;return x^x>>33;}
 bool ins(u k){if(n*10>t.size()*7){vector<u>o;o.swap(t);t.assign(o.size()*2,~0ull);mask=t.size()-1;for(u x:o)if(x!=~0ull){size_t i=hh(x)&mask;while(t[i]!=~0ull)i=(i+1)&mask;t[i]=x;}}
  size_t i=hh(k)&mask;while(t[i]!=~0ull){if(t[i]==k)return 0;i=(i+1)&mask;}t[i]=k;n++;return 1;}};
int main(int c,char**v){int s0=atoi(v[1]);A[0].m=atoi(v[2]);A[1].m=atoi(v[3]);TH=atoi(v[4]);P=atoi(v[5]);size_t cap=atof(v[6]);
 A[0].get("0");A[1].get("0");HS H;vector<u>Q;
 auto enc=[&](int s,int h,int L,int R){return (((u)L<<30|R)<<4)|(s<<1|h);};
 vector<vector<pair<int,char>>> E[2];vector<vector<unsigned>> W[2];
 auto grow=[&](int k){if(E[k].size()<=A[k].nm.size()){E[k].resize(A[k].nm.size()+4096);W[k].resize(E[k].size());}};
 grow(0);grow(1);E[0][0].push_back({0,0});E[1][0].push_back({0,0});bool halt=false;
 auto add=[&](u k){if(H.ins(k))Q.push_back(k);};add(enc(s0,0,0,0));
 while(!Q.empty()){u k=Q.back();Q.pop_back();int h=k&1,s=k>>1&7,R=k>>4&((1<<30)-1),L=k>>34;const int*r=T[s][h];
  if(r[0]<0){halt=true;break;}
  int from=r[1]?0:1,to=1-from;int xs[2]={L,R};int n=A[from].next(xs[from],r[0]);grow(from);
  auto mk=[&](int side,int far,int b,int other,int ns){int a[2];a[side]=far;a[1-side]=other;return enc(ns,b,a[0],a[1]);};
  bool f=0;for(auto&e:E[from][n])if(e.first==xs[from]&&e.second==r[0]){f=1;break;}
  if(!f){E[from][n].push_back({xs[from],(char)r[0]});for(unsigned w:W[from][n])add(mk(from,xs[from],r[0],w>>3,w&7));}
  int y=xs[to];W[to][y].push_back((unsigned)n<<3|r[2]);for(auto&e:E[to][y])add(mk(to,e.first,e.second,n,r[2]));
  if(H.n>cap)break;}
 printf("m %d %d th %d p %d: %s configs %zu left %zu right %zu\n",A[0].m,A[1].m,TH,P,halt?"HALT":Q.empty()?"CLOSED!!!":"cap",H.n,A[0].nm.size(),A[1].nm.size());}
