// standard_tapes: passes from tapes of the standard form a^x (0 a b^y a^z)* 0 a b^c 1 (a = 10, b = 110), head at the left end in state B.
//   standard_tapes run STEPS [pass]    reads tapes from stdin, one a line, written "x5 0 5 1 2a1 0 c6" for a^5, the blocks (y or y"a"z) and
//                                      b^c 1; prints the first unsafe birth (three 1s made right of the head, away from the left end) and
//                                      the halt, if any, within STEPS steps; with "pass" it stops at the end of the first pass
//   standard_tapes search SEED SECONDS M   one pass from random tapes with 2 to 11 blocks and counts below M, y = 5 more often than others
// g++ -O2 -o standard_tapes standard_tapes.cpp
#include <bits/stdc++.h>
using namespace std;
const int W[6][2]={{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}}, Mv[6][2]={{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}}, S[6][2]={{1,-1},{2,3},{1,4},{1,2},{3,5},{3,0}};
const int Z=1<<20, P0=Z/2; vector<char> t(Z); int used_lo=P0, used_hi=P0;
string tape(const string&d){ string s="0",w; istringstream is(d); auto rep=[&](const char*u,int n){ while(n-->0) s+=u; };
  while(is>>w){ if(w[0]=='x') rep("10",stoi(w.substr(1))); else if(w[0]=='c'){ s+="010"; rep("110",stoi(w.substr(1))); s+="1"; } else { size_t q; int y=stoi(w,&q); s+="010"; rep("110",y); if(q<w.size()) rep("10",stoi(w.substr(q+1))); } }
  return s; }
struct Res{ long birth=-1, halt=-1, ends=0, steps=0; bool edge=false; };
Res run(const string&s,long lim,bool one){ Res r; fill(t.begin()+used_lo,t.begin()+used_hi+1,0); for(size_t i=0;i<s.size();i++) t[P0+i]=s[i]-'0'; int p=P0,q=1,first=P0,lo=P0,hi=P0+s.size(); // every cell left of `first` is 0
  long k=0; for(;k<lim;k++){ int c=t[p]; if(q==1&&!c&&k){ while(first<p&&!t[first]) first++; if(first>=p){ r.ends++; if(one) break; } } if(q==0&&c){ r.halt=k; break; }
    if(r.birth<0&&q==3&&!c&&t[p+1]&&t[p+2]){ const char*E="100101011"; bool ok=true; for(int j=0;j<9;j++) if(t[p-9+j]!=E[j]-'0') ok=false; for(int j=first;j<p-9&&ok;j++) if(t[j]) ok=false; if(!ok) r.birth=k; }
    int m=Mv[q][c]; t[p]=W[q][c]; q=S[q][c]; p+=m; first=min(first,p); lo=min(lo,p); hi=max(hi,p); if(p<50||p>Z-50){ r.edge=true; break; } }
  r.steps=k; used_lo=max(0,lo-2); used_hi=min(Z-1,hi+2); return r; }
int main(int ac,char**av){ if(ac<3) return 1; string d;
  if(string(av[1])=="run"){ long lim=atol(av[2]), n=0, bad=0, halts=0; bool one=ac>3; while(getline(cin,d)){ if(d.empty()) continue; n++; string s=tape(d); Res r=run(s,lim,one); if(r.birth>=0) bad++; if(r.halt>=0) halts++;
      if(r.birth>=0||r.halt>=0||r.edge) printf("%zu cells  unsafe birth %ld  halt %ld  (steps; -1 = none)  left-end events %ld  %s%s\n",s.size(),r.birth,r.halt,r.ends,d.c_str(),r.edge?"  OUT OF TAPE":""); }
    printf("%ld tapes, %ld with an unsafe birth, %ld halt\n",n,bad,halts); return 0; }
  if(ac<5) return 1;
  mt19937_64 g(atoi(av[2])); double lim=atof(av[3]); int M=atoi(av[4]); auto r=[&](int m){ return (int)(g()%m); }; auto t0=chrono::steady_clock::now(); long n=0,bad=0,halts=0;
  for(;n%1000||chrono::duration<double>(chrono::steady_clock::now()-t0).count()<lim;n++){ int m[]={3,6,M,M}; d="x"+to_string(2*r(4)+5); for(int i=2+r(10);i--;){ int y=r(m[r(4)]), z=r(5)?0:r(4); if(!r(4)) y=5; d+=" "+to_string(y)+(z?"a"+to_string(z):""); } d+=" c"+to_string(r(m[r(4)]));
    Res x=run(tape(d),20000000,true); if(x.birth>=0||x.halt>=0){ bad++; halts+=x.halt>=0; printf("%s  unsafe birth at step %ld%s\n",d.c_str(),x.birth,x.halt>=0?", halts in the pass":""); fflush(stdout); } }
  printf("%ld tapes, %ld with an unsafe birth in the first pass, %ld halt in it\n",n,bad,halts); }
