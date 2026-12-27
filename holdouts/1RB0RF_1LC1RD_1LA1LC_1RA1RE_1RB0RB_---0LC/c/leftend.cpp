// The left end of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC as rules (README.md, "The left end as rules").  Trusted C++.
//   g++ -O3 -march=native -std=c++17 -o leftend leftend.cpp
//   ./leftend check                          fast run against the plain machine; the 16 rules on many tapes and gaps
//   ./leftend lone SECONDS SEED STEPS P N0   random tapes: how often a lone 1 appears, and what gap stands before it when it is met
//                                            (first N0 frames as in the end word, then random with ratio P %)
#include <bits/stdc++.h>

using namespace std; typedef unsigned char uc; typedef uint64_t u;
static const int EW[36][2]={
{3,0},{0,3},{0,1},{0,1},{1,3},{5,2},{0,1},{0,0},{0,1},{4,2},{4,3},{0,0},{0,0},{0,0},{0,0},{0,1},{1,1},{1,0},{1,0},{2,0},{0,0},{4,0},{2,3},{0,2},{2,0},{3,0},{0,0},{1,0},{1,5},{1,0},{1,5},{5,2},{0,0},{0,1},{0,1},{1,0}
};
struct Fr{int n,g;}; // 1^n 0^g
struct Rng{u st; u operator()(){st^=st<<13;st^=st>>7;st^=st<<17;return st*2685821657736338717ULL;}};
// exact simulator. tape = base cells, blocks 1^(3k+2)0 for k in S, 1^(3t+1), head D on gap 0^g, frames fr (top last), fresh frames
template<class F> struct MacT{ int nx[12]; vector<uc> base; vector<int> S; int t,g; vector<Fr> fr; u steps=0; u ops=0; long cellsteps=0; vector<uc> tp; F fresh; int turns=0; int lostk=0;
 MacT(F f):fresh(f){tp.reserve(1<<16); const char*M="1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC";for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*q=M+7*s+3*b; nx[2*s+b]=q[0]=='-'?-1:(q[0]-'0')|(q[1]=='R')<<1|(q[2]-'A')<<2;}}
 Fr top(){ if(fr.empty()) return fresh(); Fr f=fr.back(); fr.pop_back(); return f; }
 // 1 = ok, 2 = halt, 0 = limit
 int bulk(u lim){ while(steps<lim){ ops++; if(g>=3){ if(S.size()<2) return 1; int m=S.back();S.pop_back();int x=S.back();S.pop_back(); fr.push_back({3*t+4,g-3}); steps+=15+9*m+3*t; t=x+1; g=3*m+2; }
   else { if(g!=2) return 1; Fr f=top(); if(f.n<4||f.n%3!=1){ fr.push_back(f); return 1; } int j=(f.n-4)/3; S.push_back(t+1); S.insert(S.end(),j,0); steps+=6+3*j; t=0; g=f.g; } } return 0; }
 bool inedge=false; int edge(u lim){ inedge=true; turns++; const int PAD=512; tp.assign(PAD,0); auto put=[&](int b,int k){tp.insert(tp.end(),k,b);}; tp.insert(tp.end(),base.begin(),base.end()); for(int k:S){put(1,3*k+2);put(0,1);} put(1,3*t+1); long h=tp.size(); int s=3; long lo=PAD; put(0,g); { Fr f=top(); put(1,f.n);put(0,f.g);} S.clear(); u k0=0;
  for(;;){ if(steps>lim||lo<8) return 0; if(h>=(long)tp.size()-2){Fr f=top(); put(1,f.n);put(0,f.g);} int e=nx[2*s+tp[h]]; if(e<0) return 2; tp[h]=e&1;h+=(e&2)-1;s=e>>2;steps++;k0++;cellsteps++; if(h<lo)lo=h;
   if(s==3&&!tp[h]&&tp[h-1]){ // try to parse
     long a=h-1; while(tp[a])a--; int n1=h-1-a; if(n1%3!=1) continue; long z=h; long E=tp.size(); while(z<E&&!tp[z])z++; if(z==E) continue; int gg=z-h; if(gg<2) continue;
     // frames on the right
     static vector<Fr> f2; f2.clear(); long q=z; while(q<E){ long o=q; while(q<E&&tp[q])q++; long w=q; while(q<E&&!tp[q])q++; f2.push_back({(int)(w-o),(int)(q-w)}); }
     // blocks on the left: tp[a]=0 ends a block
     static vector<int> rs; rs.clear(); long b=a; while(true){ long d=b-1; while(d>=lo&&tp[d])d--; int n=b-1-d; if(d<lo||n%3!=2) break; rs.push_back((n-2)/3); b=d; } // remaining base: cells lo..b
     if(gg>=3?rs.size()<2:(f2[0].n<4||f2[0].n%3!=1)) continue; // no gain
     base.assign(tp.begin()+lo,tp.begin()+b+1); S.assign(rs.rbegin(),rs.rend()); t=(n1-1)/3; g=gg; for(size_t i=f2.size();i--;) fr.push_back(f2[i]); inedge=false; return 1; } } }
 int run(u lim){ for(;;){ int q=bulk(lim); if(q!=1) return q; q=edge(lim); if(q!=1) return q; } }
 string cells(){ string o; for(uc c:base)o+='0'+c; for(int k:S)o+=string(3*k+2,'1')+"0"; o+=string(3*t+1,'1')+"|"+string(g,'0'); for(size_t i=fr.size();i--;)o+=string(fr[i].n,'1')+string(fr[i].g,'0'); return o; }
 void start(int gap){ base.assign(9,1); base.push_back(0); S.clear(); t=1; g=gap; fr.clear(); steps=ops=0; turns=0; cellsteps=0; }
};
struct Out{int e;vector<int>S;int t,g;vector<Fr> f;};
static vector<int> Z(int n){return vector<int>(n,0);}
// the left-end rules; name gives the case. S empty (m<0) or [m]
static Out rule(int e,int m,int t,int G,string&nm){ Fr F{3*t+4,G-3},D{3*t+2,G-3};
 if(m<0){ if(e==1){nm="A1";return{1,Z(t+2),0,G-3,{}};} if(e==3){nm="A3";return{1,Z(3),0,6,{D}};} nm="A5";return{3,Z(2),0,3*e-11,{F}}; }
 if(m==0){ if(t>=2){nm="B";return{e+2,Z(t),0,G-3,{}};} if(e==1&&t==0){nm="B10";return{1,Z(3),0,6,{{2,G-6}}};} if(t==0){nm="B0";return{3,Z(2),0,3*e-5,{{4,G-6}}};} nm="B1";return{3,Z(2),0,3*e+1,{{4,G-9}}}; }
 if(e==1){ if(m==1){ if(t==0){nm="C0";return{1,Z(2),1,2,{{7,G-5}}};} if(t==1){nm="C1";return{1,Z(3),1,5,{{4,G-5}}};} if(t==2){nm="C2";return{1,Z(4),2,2,{{4,G-5}}};} nm="C3";auto S=Z(t+2);S[4]=1;return{1,S,1,2,{{4,G-5}}}; }
  if(m==2){nm="C4";return{1,Z(3),1,3,{D}};} nm="C5";return{1,Z(4),0,3*m-5,{F}}; }
 if(m==1){ if(e==3){nm="E3";return{3,Z(2),0,4,{{3*t+6,G-3}}};} nm="E5";return{1,Z(e-2),1,9,{D}}; }
 nm="E";return{1,Z(e-1),2,3*m-2,{F}}; }
static void rules_check(){ auto f=[&]{return Fr{100,2};}; MacT<decltype(f)> m(f); map<string,array<long,3>> R; // ok, bad, largest bad gap
 for(int e=1;e<=21;e+=2)for(int a=-1;a<=12;a++)for(int t=0;t<=12;t++)for(int G=3;G<=40;G++){ m.start(G);m.base.assign(3*e,1);m.base.push_back(0);if(a>=0)m.S.push_back(a);m.t=t;m.fr.push_back({100,2}); string nm;Out o=rule(e,a,t,G,nm); int q=m.edge(20000); auto fr=m.fr; reverse(fr.begin(),fr.end()); while(fr.size()&&fr.back().n==100)fr.pop_back(); bool ok=q==1&&(int)m.base.size()==3*o.e+1&&m.S==o.S&&m.t==o.t&&m.g==o.g&&fr.size()==o.f.size(); for(size_t i=0;ok&&i<fr.size();i++)ok=fr[i].n==o.f[i].n&&fr[i].g==o.f[i].g; auto&r=R[nm]; if(ok)r[0]++;else{r[1]++;r[2]=max(r[2],(long)G);} }
 for(auto&a:R)printf("%s ok %ld bad %ld, largest gap where it fails %ld\n",a.first.c_str(),a.second[0],a.second[1],a.second[2]); }

static void plain_check(){ // the fast run against the plain machine, and the halting tape of lean/CycleHalt.lean
 int hw[]={0,1,1,0,0,1,0,0,1,0,0,1}; size_t i=0; auto f=[&]{Fr x{4,2}; if(i<12){x={3*hw[i]+4,3*hw[i+1]+2};i+=2;} return x;}; MacT<decltype(f)> m(f); m.start(5); int q=m.run(1000000); printf("halting tape: %s after %llu steps\n",q==2?"halts":"no halt",(unsigned long long)m.steps);
 Rng R{12345}; vector<Fr> used; auto g=[&]{Fr x{4,2}; while(R()%100<45)x.n+=3; while(R()%100<45)x.g+=3; used.push_back(x); return x;}; MacT<decltype(g)> a(g); int same=0,bad=0,skip=0;
 for(int n=0;n<200;n++){ used.clear(); a.start(3*(n%9)+2); int q=a.run(600000); if(q==0&&a.inedge){skip++;continue;} string s=string(9,'1')+"0"+"1111"+string(3*(n%9)+2,'0'); for(auto&x:used)s+=string(x.n,'1')+string(x.g,'0'); vector<uc> t(4000,0); for(char c:s)t.push_back(c-'0'); long h=4014; int st=3; bool halt=false; for(u k=0;k<a.steps;k++){int e=a.nx[2*st+t[h]]; if(e<0){halt=true;break;} t[h]=e&1;h+=(e&2)-1;st=e>>2;}
  bool ok=(q==2)==halt; if(q==0){ string x=a.cells(); size_t z=x.find('|'); x.erase(z,1); ok=ok&&st==3; for(size_t i=0;ok&&i<x.size();i++){ size_t j=h-z+i; if(j<t.size()&&t[j]!=x[i]-'0')ok=false; } } ok?same++:bad++; }
 printf("plain machine: %d runs agree, %d differ, %d ended inside a visit (not compared)\n",same,bad,skip); }
static void lone(double sec,int seed,u LIM,int p,int n0){ Rng R{88172645463325252ULL*(2*seed+1)}; int ui=0; auto dr=[&]{int k=0;while((int)(R()%100)<p)k++;return k;};
 auto f=[&]{Fr f; if(ui<n0)f={3*EW[ui][0]+4,3*EW[ui][1]+2}; else {f.n=3*dr()+4;f.g=3*dr()+2;} ui++;return f;}; MacT<decltype(f)> m(f); map<string,long> K; long ed=0,cr=0,ht=0,N=0; auto t0=chrono::steady_clock::now();
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<sec){ N++; ui=0; m.start(20);
  for(;;){ if(m.bulk(LIM)!=1)break; ed++; bool one=!m.fr.empty()&&m.fr.back().n==1; string k; if(one){int g=m.g; k="g"+to_string(min(g,3))+" G"+to_string(min(m.fr.back().g,3))+" "; if(m.fr.size()>1)k+=" next n%3="+to_string(m.fr[m.fr.size()-2].n%3);} int q=m.edge(LIM); if(one)K[k+(q==2?" HALT":q==1?(!m.fr.empty()&&m.fr.back().n==1?" stays on top":m.fr.size()>1&&m.fr[m.fr.size()-2].n==1?" stays 2nd":" gone"):" lim")]++; if(q==2){ht++; if(ht<4){printf("HALT steps %llu\n",(unsigned long long)m.steps);} break;} if(q!=1)break; for(int i=1;i<=3&&i<=(int)m.fr.size();i++)if(m.fr[m.fr.size()-i].n==1&&!one){cr++;K["created at depth "+to_string(i)+" with g "+to_string(m.g)]++;}  } }
 printf("first %d frames of the end word, N %ld edges %ld with 1 near top %ld halts %ld\n",n0,N,ed,cr,ht); for(auto&a:K)printf("%8ld %s\n",a.second,a.first.c_str()); }

int main(int c,char**v){ if(c==2&&!strcmp(v[1],"check")){plain_check();rules_check();return 0;} if(c==7&&!strcmp(v[1],"lone")){lone(atof(v[2]),atoi(v[3]),atol(v[4]),atoi(v[5]),atoi(v[6]));return 0;} fprintf(stderr,"see the first lines of leftend.cpp\n"); return 2; }
