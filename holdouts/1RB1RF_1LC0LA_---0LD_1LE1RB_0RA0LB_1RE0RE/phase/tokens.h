// Exact accelerated token system of 1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE (one phase at a time), 128-bit counts.
#pragma once
#include <vector>
#include <string>
#include <algorithm>
using namespace std;
typedef __int128 I;
struct It{char c;I n;};              // c: 0..4 token, 'A','B','U' run
static inline bool run(const It&x){return x.c>4;}
struct M{ vector<It> L,R;char mode='R';
 void tok(vector<It>&v,int t){v.push_back({(char)t,1});}
 void pushw(char c,I n){ if(n<=0)return; if(c=='B'&&!L.empty()&&L.back().c==2){L.pop_back();pushw('A',1);if(!--n)return;}
  if(c=='A'||c=='B'){ if(!L.empty()&&L.back().c==c)L.back().n+=n;else L.push_back({c,n}); }
  else for(I i=0;i<n;i++)tok(L,c=='x'?1:c=='z'?0:2); }
 int lt(int i){ int k=0; while(k<=i){ if((int)L.size()<=k)return -1; size_t p=L.size()-1-k; It it=L[p];
   if(run(it)){ vector<It> r; if(it.n>1)r.push_back({it.c,it.n-1}); if(it.c=='A')r.push_back({2,1}); r.push_back({0,1});r.push_back({1,1});
     L.erase(L.begin()+p);L.insert(L.begin()+p,r.begin(),r.end()); } k++; } return L[L.size()-1-i].c; }
 int rt(int i){ int k=0; while(k<=i){ if((int)R.size()<=k)return -1; size_t p=R.size()-1-k; It it=R[p];
   if(run(it)){ vector<It> r; if(it.n>1)r.push_back({it.c,it.n-1}); r.push_back({1,1});r.push_back({1,1});r.push_back({0,1});r.push_back({0,1});
     R.erase(R.begin()+p);R.insert(R.begin()+p,r.begin(),r.end()); } k++; } return R[R.size()-1-i].c; }
 void normL(){ int i=(int)L.size()-1;int b[41],nb=0; while(i>=0&&!run(L[i])&&nb<40){b[nb++]=L[i].c;i--;} if(!nb||b[0]!=0)return;
  char w[41];int nw=0;int j=1; while(j<nb){ if(b[j]==1&&j+1<nb&&b[j+1]==0){ if(j+2<nb&&b[j+2]==2){w[nw++]='A';j+=3;} else { if(j+2==nb&&i>=0&&L[i].c==2)return; w[nw++]='B';j+=2;} }
    else {w[nw++]=b[j]==1?'x':b[j]==0?'z':'t';j++;} }
  L.resize(i+1); for(int k=nw-1;k>=0;k--)pushw(w[k],1); tok(L,0); }
 void addU(I n){ if(!R.empty()&&R.back().c=='U')R.back().n+=n; else R.push_back({'U',n}); }
 void normR(){ size_t i=R.size(); while(i>0&&!run(R[i-1])&&R.size()-i<60)i--; vector<It> t(R.begin()+i,R.end()); R.resize(i);
  for(size_t j=0;j<t.size();){ if(j+3<t.size()&&t[j].c==1&&t[j+1].c==1&&t[j+2].c==0&&t[j+3].c==0){addU(1);j+=4;} else R.push_back(t[j++]); } }
 bool tl(const char*T,int l){ if((int)R.size()<l)return false; for(int k=0;k<l;k++)if(R[R.size()-l+k].c!=T[k])return false; return true; }
 bool fast(){ size_t n=L.size(),r=R.size();
  if(mode=='B'){ if(r>1&&R[r-1].c==1&&R[r-2].c==1&&n>1&&L[n-1].c==0&&L[n-2].c=='B'&&L[n-2].n>=2){ I q=L[n-2].n/2; L[n-2].n-=2*q; if(!L[n-2].n)L.erase(L.begin()+n-2);
     R.pop_back();R.pop_back();addU(q);tok(R,1);tok(R,1);return true;} return false; }
  if(mode!='R'||!n||L[n-1].c!=0)return false;
  if(r>1&&R[r-1].c==1&&R[r-2].c=='U'&&n>1&&L[n-2].c==2){ I q=R[r-2].n;R.erase(R.begin()+r-2);L.pop_back();L.pop_back();pushw('A',q);tok(L,2);tok(L,0);return true; }
  static const char T0[]={1,1,0,1},T1[]={1,1,0,1,1,1,1,0,1};
  for(int w=0;w<2;w++){ int l=w?9:4; if(!tl(w?T1:T0,l))continue; bool mr=(int)r>l&&R[r-1-l].c=='U';
   if(mr&&n>2&&L[n-2].c==1&&L[n-3].c=='A'){ I k=L[n-3].n;int q=w?2:1;size_t pos=r-1-l;
     if(pos==0){ if(!w&&k>3){I j=(k-1)/3;R[0].n+=4*j;L[n-3].n-=3*j;return true;} }
     else if(pos>2&&R[pos-1].c==2&&R[pos-2].c==1&&R[pos-3].c=='U'&&R[pos-3].n>1){ I j=min<I>(R[pos-3].n-1,(k-1)/q); if(j>0){R[pos-3].n-=j;R[pos].n+=(w?3:2)*j;L[n-3].n-=q*j;return true;} } }
   if(!w&&mr){ I q=R[r-1-l].n;R.erase(R.begin()+r-1-l);L.pop_back();pushw('B',2*q);tok(L,0);return true; } }
  return false; }
 void pr(int k){R.resize(R.size()-k);} void pl(int k){L.resize(L.size()-k);}
 int step(){ 
  if(mode=='R'){ int a=rt(0);
   if(a<0){tok(R,1);tok(R,1);mode='B';}
   else if(a==0){ if(lt(0)!=0)return 2; int b=rt(1); if(b==1){pr(2);pl(1);tok(L,2);tok(L,0);} else if(b==0&&rt(2)==1){pr(3);tok(R,2);pl(1);tok(L,1);mode='B';} else return 2; }
   else if(a==1){int b=rt(1); if(b<0)pr(1);else if(b>2)return 2;else{pr(2);tok(R,b+1);} tok(L,0);mode='B';}
   else if(a==2){pr(1);tok(L,1);tok(L,0);}
   else if(a==3){int b=rt(1); if(b<0)pr(1);else if(b>2)return 2;else{pr(2);tok(R,b+1);} tok(L,1);tok(L,0);mode='A';}
   else {pr(1);tok(R,0);tok(R,1);tok(R,1);mode='B';} return 0; }
  int a=lt(0);
  if(mode=='A'){ if(a==0){mode='R';return 0;} if(rt(0)!=2)return 2; pr(1);
   if(a<0){tok(R,1);tok(R,1);tok(L,0);mode='R';}
   else if(a==2){pl(1);tok(R,1);tok(R,1);tok(R,1);mode='B';}
   else {int b=lt(1);
    if(b==0){int d=lt(2); tok(R,1);tok(R,0);tok(R,0);tok(R,1); if(d<0){pl(2);tok(L,0);mode='R';} else if(d==1){pl(3);tok(R,1);mode='B';} else if(d==2){pl(3);tok(L,1);tok(L,0);mode='R';} else return 2;}
    else if(b==1){pl(2);tok(R,1);tok(R,0);tok(R,1);tok(R,1);mode='B';}
    else if(b==2){pl(2);tok(R,1);tok(R,0);tok(R,1);tok(L,1);tok(L,0);mode='R';} else return 2;} return 0; }
  if(a==0){int b=rt(0); if(b<0)pl(1);else if(b>=1&&b<=3){pl(1);R.back().c++;}else return 2; mode='A';return 0;}
  if(a==1){int b=lt(1);
   if(b==0){int d=lt(2); if(d<0){pl(2);tok(R,0);tok(R,1);tok(L,0);mode='R';} else if(d==1){pl(3);tok(R,0);tok(R,1);tok(R,1);} else if(d==2){pl(3);tok(R,0);tok(R,1);tok(L,1);tok(L,0);mode='R';} else return 2;}
   else if(b==1){pl(2);tok(R,1);tok(R,1);} else if(b==2){pl(2);tok(R,1);tok(L,1);tok(L,0);mode='R';} else return 2; return 0;}
  return a==2?1:2; }
 typedef vector<pair<char,I>> W;
 W words(){ W o; for(int i=(int)L.size()-2;i>=0;i--){char c=L[i].c;I n=L[i].n; if(c<5)c=c==1?'x':c==0?'z':'t'; if(!o.empty()&&o.back().first==c)o.back().second+=n; else o.push_back({c,n});} return o; }
 void start(const W&w){L.clear();R.clear();mode='R'; for(int i=(int)w.size()-1;i>=0;i--)pushw(w[i].first,w[i].second); pushw('x',1);pushw('B',3);tok(L,0);}
 int phase(W&o){ for(int i=0;i<2000000;i++){ normL();normR();
   if(i&&mode=='R'&&R.empty()&&L.size()>2&&L.back().c==0){ size_t n=L.size(); if(L[n-2].c=='B'&&L[n-2].n==3&&L[n-3].c==1){ o=words(); I x=o[1].second-1; o.erase(o.begin(),o.begin()+(x?1:2)); if(x)o[0].second=x; return 0; } }
   if(fast())continue; int e=step(); if(e)return e; } return 3; } };
