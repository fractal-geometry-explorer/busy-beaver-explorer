// ./nextshape SHAPES D n   (SHAPES: 24-cell list from shapes.cpp)
// Behind every listed shape, cut to n cells, all right parts, cells guessed when first read, at most D cells deep:
// is the next left extension in the list too?
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef long long ll; typedef unsigned __int128 u;
const char*T[6]={"1RB1RF","1RC1LC","1LD0LE","---1LE","1RF0LB","0RA1RE"};
int wr[6][2],mv[6][2],nx[6][2];
int main(int c,char**v){for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*q=T[s]+3*r;wr[s][r]=q[0]-'0';mv[s][r]=q[1]=='R'?1:-1;nx[s][r]=q[0]=='-'?-1:q[2]-'A';}
 int D=atoi(v[2]);int n=atoi(v[3]);vector<string> sh;set<string> L;{ifstream h(v[1]);string l;while(h>>l){L.insert(l.substr(0,n+1));}sh.assign(L.begin(),L.end());}
 ll leaves=0,off=0,halt=0,unres=0,dead=0;double mass=0;map<string,ll> offs;map<int,ll> depthhist;
 #pragma omp parallel for schedule(dynamic,1) reduction(+:leaves,off,halt,unres,dead,mass)
 for(size_t i=0;i<sh.size();i++){struct F{u t;int k,p,s;};vector<F> st;u t=0;for(int j=0;j<n;j++)if(sh[i][1+j]=='1')t|=(u)1<<j;st.push_back({t,n,0,sh[i][0]-'A'});
  while(!st.empty()){F f=st.back();st.pop_back();while(true){if(f.p<0){leaves++;string w(1,'A'+f.s);w+='0';/*new leftmost is blank*/for(int j=0;j<n-1;j++)w+=char('0'+(int)(f.t>>j&1));if(!L.count(w)){off++;
      #pragma omp critical
      if(offs.size()<2000)offs[sh[i]+">"+w]++;}break;}
    if(f.p>=D){unres++;mass+=pow(0.5,D-n);break;}
    if(f.p>=f.k){f.k=f.p+1;F g=f;g.t|=(u)1<<f.p;st.push_back(g);}
    int x=(int)(f.t>>f.p&1);if(nx[f.s][x]<0){if(f.p==0)halt++;else dead++;break;}
    if(wr[f.s][x])f.t|=(u)1<<f.p;else f.t&=~((u)1<<f.p);f.p+=mv[f.s][x];f.s=nx[f.s][x];}}}
 printf("n=%d D=%d shapes %zu leaves %lld off %lld halts %lld dead %lld unresolved %lld mass per shape %.4f\n",n,D,sh.size(),leaves,off,halt,dead,unres,mass/sh.size());int k=0;for(auto&x:offs)if(k++<12)printf("%s %lld\n",x.first.c_str(),x.second);}
