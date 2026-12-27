// What two colliding units turn into.  Start: two units of the list far apart, gap as in the table of settled neighbours, head on
// the left.  Every rhythm, every collision (the machinery of groups.cpp; stretches of 44 cells or more count mod 4).
// Every tape met with the head on the left is read as a row of units: 111 (01) 00, 111 (01) 0000, or a lone 11, 00, 0000.
// Prints how many tapes there are of each kind, and for two whole units the smallest gap of each class mod 4.
// usage: closepairs left_units.txt     build: g++ -O2 -fopenmp -o closepairs closepairs.cpp
#define main groups_main
#include "groups.cpp"
#undef main
#include "unitparse.h"
static bool settled(const string&a,const string&b,int g){            // the table; a, b as 0/1 cells, g cells between, mod 4
  if(a.size()<5||b.size()<5) return false;
  const string u5{1,1,1,0,0}, u7{1,1,1,0,1,0,0}, v7{1,1,1,0,0,0,0}; bool f=a.substr(a.size()-4)==string(4,0);
  if(b==u5) return g==(f?0:2);
  if(b==u7||b==v7) return a==u5?g==2:g%2==0;
  return g==(f?2:0); }
int main(int,char**v){ ifstream f(v[1]); vector<string> U; string s,l; while(getline(f,l)){ stringstream q(l); q>>s; for(char&x:s) x-='0'; U.push_back(s); }
  Store S; auto get=[&](const string&a,int b){ return S.get(a,b,key(a,b)); }; int z=0; long halts=0,odd=0;
  for(auto&a:U) for(auto&b:U) for(int g=44;g<48;g++) if((a.back()+g)%2!=b[0]&&settled(a,b,g%4)){ string w=a; for(int q=0;q<g;q++) w.push_back(1-w.back()); get(canon(w+b,z),0); }
  printf("starts %zu\n",S.size()); map<string,long> kinds; map<array<int,4>,int> low; const char*nm[]={"00","11","111(01)00","0000","111(01)0000"};
  for(size_t i=0;i<S.size();i++){ string a=S.cells(i); int sd=S.side(i); if(a.empty()) continue;
    if(sd==0){ auto u=units(a); string k; for(auto&x:u){ k+=string(k.empty()?"":" + ")+nm[x.kind]; odd+=x.mid&1; } kinds[k]++;
      if(u.size()==2&&u[0].kind%2==0&&u[1].kind%2==0&&u[0].kind&&u[1].kind){ int c=min(u[1].mid,4)+u[1].kind*10; auto r=low.emplace(array<int,4>{u[0].kind,u[0].mid==0,c,u[1].gap%4},u[1].gap); r.first->second=min(r.first->second,u[1].gap); } }
    for(int q=0;q<(sd?1:2);q++){ Out o=visit(a,sd,sd?0:2*q+a[0]); if(o.kind!=1){ halts++; continue; } get(o.cells,o.side); }
    for(size_t x=0;x<a.size();){ size_t y=x; while(y+1<a.size()&&a[y+1]!=a[y]) y++; size_t L=y-x+1; if(L>=28&&L<44){ string b=a.substr(0,x); for(size_t q=0;q<L+4;q++) b.push_back(q%2?1-a[x]:a[x]); get(b+a.substr(y+1),sd); } x=y+1; } }
  printf("configurations %zu (complete), halts %ld, middles of odd length %ld\nwith the head on the left the tape is:\n",S.size(),halts,odd); for(auto&k:kinds) printf("  %-30s %ld\n",k.first.c_str(),k.second);
  printf("two whole units: smallest gap (left ending, left is 11100 or 1110000, right unit, gap mod 4: smallest)\n"); for(auto&x:low){ auto&k=x.first; printf("  %s %s %s middle %d%s, %d mod 4: %d\n",k[0]==2?"..00  ":"..0000",k[1]?"short":"long ",k[2]/10==2?"111(01)00  ":"111(01)0000",k[2]%10,k[2]%10==4?" or more":"",k[3],x.second); } }
