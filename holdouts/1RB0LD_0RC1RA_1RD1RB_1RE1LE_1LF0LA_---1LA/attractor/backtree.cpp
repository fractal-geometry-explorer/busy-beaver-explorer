// ./backtree D SECONDS : exact backward tree from the halt at the left end; cells 0..D-1; generation = left extensions before the halt
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 U;typedef long long ll;
struct Pr{int s,r,w,d;}; vector<Pr> into[6];
const char*T[6]={"1RB1RF","1RC1LC","1LD0LE","---1LE","1RF0LB","0RA1RE"};
struct N{U t;short p,f,lo;char s;};
int main(int c,char**v){int D=atoi(v[1]);double secs=atof(v[2]);
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*q=T[s]+3*r;if(q[0]=='-')continue;into[q[2]-'A'].push_back({s,r,q[0]-'0',q[1]=='R'?1:-1});}
 vector<ll> gen(D+2,0),mn(D+2,999);vector<string> ex(D+2);ll nodes=0;clock_t t0=clock();bool to=false;
 vector<N> st;st.push_back({0,0,1,0,'D'-'A'});
 while(!st.empty()){N a=st.back();st.pop_back();nodes++;if(!(nodes&0xfffff)&&clock()-t0>secs*CLOCKS_PER_SEC){to=true;break;}
  int lo=a.lo;bool fv=(a.p==lo)&&!(a.t>>a.p&1);
  if(fv){int k=lo;gen[k]++;if(a.f<mn[k]){mn[k]=a.f;string e(1,'A'+a.s);for(int j=lo;j<a.f;j++)e+='0'+(int)(a.t>>j&1);ex[k]=e;}lo++;}
  for(auto&q:into[(int)a.s]){int p=a.p-q.d;if(p<lo)continue; if(fv&&q.d!=-1)continue;
   N b=a;b.lo=lo;b.s=q.s;b.p=p; if(p>=a.f){if(p>=D)continue;b.f=p+1;} else if((int)(a.t>>p&1)!=q.w)continue;
   if(q.r)b.t|=(U)1<<p;else b.t&=~((U)1<<p);
   // no 00 left of head within [lo,p)
   bool ok=true;
   for(int j=lo;j+1<p&&ok;j++)if(!(b.t>>j&1)&&!(b.t>>(j+1)&1))ok=false;
   if(!ok)continue; st.push_back(b);}
 }
 printf("D=%d nodes %lld%s:",D,nodes,to?" TIMEOUT":"");for(int k=0;k<=D;k++)if(gen[k])printf(" k%d:%lld(f%lld)",k,gen[k],mn[k]);puts("");
 for(int k=0;k<=D;k++)if(gen[k]&&k<14)printf("   k%d %s\n",k,ex[k].c_str());}
