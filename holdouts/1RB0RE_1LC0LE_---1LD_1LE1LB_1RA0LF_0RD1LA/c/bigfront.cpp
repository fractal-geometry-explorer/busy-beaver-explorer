// Lists with the shapes seen in the run (c/shape_list.txt: count, then the numbers behind N; -9 a row of words, -8 a big number, -5/-55 an
// odd/even row of pieces).  The front number is >= B, the sizes behind it are small or large at random.  Does one of them halt?
// usage: g++ -O2 -o /tmp/bigfront bigfront.cpp && /tmp/bigfront SEED SECONDS B RULES       (4 55 250 25000)
#include "runs.h"
int main(int c,char**a){ mt19937_64 g(atol(a[1])); double sec=atof(a[2]); ll B=atol(a[3]),lim=atol(a[4]); vector<vector<ll>> S; ifstream f("shape_list.txt"); string ln; while(getline(f,ln)){istringstream is(ln);ll n;is>>n;vector<ll> v;while(is>>n)v.push_back(n);S.push_back(v);}
  ll n=0,h=0,vis=0; auto t0=clock(); auto R=[&](ll b){ return b+(ll)(g()%(ll)(3*b));}; int shown=0; auto sm=[&](){return g()%3<2;}; map<ll,int> front;
  while((clock()-t0)/1e6<sec){ V x; auto P=[&](int k,ll c){ if(k&&x.size()&&x.back().k==k)x.back().c+=c; else if(!k&&(c==5||c==6)){ if(x.size()&&x.back().k==c)x.back().c++; else x.push_back({(int)c,1}); } else x.push_back({k,c}); };
    int fr=g()%7; if(fr){P(6,R(max(3ll,B/6)));P(0,4);if(fr>3)P(0,4);for(int i=0;i<(fr-1)%3;i++)P(0,6);} P(0,0);P(0,0);P(0,R(B));
    for(ll v:S[g()%S.size()]){ if(v==-9)P(6,sm()?1+g()%12:R(max(3ll,B/6))); else if(v==-8)P(0,sm()?5+g()%60:R(B)); else if(v==-5||v==-55)P(5,2*(sm()?1+g()%8:R(B/6)/2)+(v==-5)); else P(0,v);}
    reverse(x.begin(),x.end()); M m; m.p=x; string s0=sh(x),pr; vector<string> tr; int r=0,w=0; while(m.st<lim){ V y=m.p; m.start(y); if(shown<2)tr.push_back(sh(y)); r=m.visit(lim); if(r)break; w++; } n++; vis+=w; if(r==1){h++; if(shown++<2){printf("  B=%lld halt at visit %d from %s\n",B,w,s0.c_str()); for(size_t i=tr.size()>9?tr.size()-9:0;i<tr.size();i++)printf("      %s\n",tr[i].c_str());}} }
  printf("B=%lld: %lld lists, %lld visits, %lld halts\n",B,n,vis,h); }
