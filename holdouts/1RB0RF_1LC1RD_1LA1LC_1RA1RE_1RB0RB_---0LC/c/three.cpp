// The rules of lean/Three.lean (the next three cells decide) on run lengths, from blank tape.  Trusted C++; README.md, "Three cells at a time".
//   g++ -O3 -march=native -std=c++17 -o three three.cpp
//   ./three check MOVES [STATE]     compare every move, cell by cell and step by step, with the plain machine
//   ./three run SECONDS [STATE]     run by the rules (about 2*10^9 machine steps a second), with counts of the single 1s
// STATE 0 = A (this machine), 3 = D and 2 = C (the two machines that share its table)

#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef long long ll; struct Fr{ll n,g;}; const ll INF=1e15;
struct M{ vector<ll> a; ll L,g; vector<Fr> f; u steps=0,ops=0; u met[3]={0},mk110=0,mk011=0,mk011c2=0,badl=0; u fr[3][3]={{0}}; void see(){ if(f.empty())return; Fr&F=f.back(); if(F.n==1&&F.g>0) lonegap[g%3]++; fr[F.n%3][g%3]++; } u lonegap[3]={0}; u cnt[8]={0};
 ll pop(){ if(a.empty())return 0; ll x=a.back(); a.pop_back(); return x; }
 void push(ll n,ll G){ if(n==0){g+=G;return;} f.push_back({n,G}); }
 // 0 halt, 1 ok
 int op(){ ops++; if(L%3==0)badl++; if(g<3&&f.size()&&f.back().n==1&&g>0)met[g]++; if(g==0&&f.size()&&f.back().n==1)met[0]++; if(g>=3){ cnt[3]++; ll k=pop(),A=pop(); f.push_back({L+3,g-3}); if(g==3&&f.size()>1){Fr x=f.back();f.pop_back();f.back().n+=x.n;} steps+=3*k+L+8; L=A+2; g=k; return 1; }
  if(f.empty()) return 0; Fr&F=f.back(); if(g==2){ cnt[2]++; L+=3; g=0; steps+=3; if(--F.n==0){g=F.g;f.pop_back();} return 1; }
  if(g==1){ if(F.n==1) return 0; if(F.n==3){mk011++; if(L%3==2)mk011c2++;} cnt[1]++; steps+=3*L+9; ll A=pop(); g=L+2; L=A+2; F.n-=2; if(!F.n){g+=F.g;f.pop_back();} return 1; }
  if(F.n>=3){ cnt[0]++; a.push_back(L+1); L=1; F.n-=3; if(!F.n){g=F.g;f.pop_back();} steps+=3; return 1; }
  if(F.n==1){ cnt[4]++; if(F.g>=2){ L+=3; F.g-=2; ll G=F.g; f.pop_back(); ll k=pop(),A=pop(); steps+=3*k+(L-3)+8; if(G==0&&f.size())f.back().n+=L; else f.push_back({L,G}); L=A+2; g=k; return 1; } L+=3; steps+=3; f.pop_back(); if(f.empty())return 0; g=0; if(--f.back().n==0){g=f.back().g;f.pop_back();} return 1; }
  cnt[5]++; if(F.g>=2)mk110++; steps+=3*L+9; ll A=pop(); g=L+1; L=A+2; F.n=1; F.g--; if(F.g==0){ f.pop_back(); if(f.size())f.back().n++; else return 0; } return 1; }
 string str(){ string o; for(ll x:a)o+=string(x,'1')+"0"; o+=string(L,'1')+"|"+string(g>200?200:g,'0'); for(size_t i=f.size();i--;)o+=string(f[i].n,'1')+string(min(f[i].g,200ll),'0'); return o; } };
int main(int c,char**v){ if(c<3||(strcmp(v[1],"check")&&strcmp(v[1],"run"))){fprintf(stderr,"see the first lines of three.cpp\n");return 2;} bool runit=v[1][0]==(char)114; u N=atoll(v[2]); int st0=c>3?atoi(v[3]):0;
 const char*T="1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC"; int nx[12]; for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*q=T+7*s+3*b; nx[2*s+b]=q[0]=='-'?-1:(q[0]-'0')|(q[1]=='R')<<1|(q[2]-'A')<<2;}
 vector<unsigned char> t(400000,0); long h=200000; int s=st0; u k=0; auto st=[&]{int e=nx[2*s+t[h]]; if(e<0){puts("halt");exit(1);} t[h]=e&1;h+=(e&2)-1;s=e>>2;k++;}; while(!(s==3&&k>8))st();
 M m; long lo=h-1; vector<ll> r; ll run=0; long i=h-60; bool seen=false; for(;i<h;i++){ if(t[i])seen=true,run++; else if(seen){r.push_back(run);run=0;} } m.L=run; m.a=r; m.g=0; i=h; ll z=0; while(i<h+60&&!t[i])i++,z++; m.g=i==h+60?INF:z; vector<Fr> F; while(i<h+60){ Fr x{0,0}; while(t[i])i++,x.n++; while(i<h+60&&!t[i])i++,x.g++; if(i==h+60)x.g=INF; F.push_back(x);} for(size_t j=F.size();j--;)m.f.push_back(F[j]); printf("start step %llu %s\n",k,m.str().c_str());
 u k0=k; if(runit){ double sec=atof(v[2]); auto t0=chrono::steady_clock::now(); u nx=1000000000ull; for(;;){ int q=1; for(int i=0;i<4096&&q;i++)q=m.op(); if(!q){printf("HALT step %llu\n",m.steps+k);break;} double T=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(m.steps>=nx||T>sec){printf("steps %.4e ops %.3e pairs(110) %llu lone %llu right-after-one-gap %llu left runs %zu frames %zu\n",(double)m.steps,(double)m.ops,m.cnt[5],m.cnt[4],m.cnt[1],m.a.size(),m.f.size());fflush(stdout);nx*=10; if(T>sec){ printf("L=0 mod 3: %llu; single 1 after 110: %llu, after 011: %llu (leftmost run: %llu); met at gap 0: %llu, 1: %llu, 2: %llu\n",m.badl,m.mk110,m.mk011,m.mk011c2,m.met[0],m.met[1],m.met[2]); break;}} } return 0; }
 u agree=0; for(u n=0;n<N;n++){ if(!m.op()){puts("rules halt");break;} string x=m.str(); size_t z=x.find('|'); x.erase(z,1); // run plain until same
   bool ok=false; for(u q=0;q<2000000&&!ok;q++){ st(); if(s==3){ ok=true; for(size_t j=0;j<x.size()&&ok;j++)if(t[h-z+j]!=x[j]-'0')ok=false; } } if(!ok){printf("mismatch at op %llu %s\n",n,x.substr(0,200).c_str());break;} if(m.steps+k0!=k){puts("step count differs");break;} agree++; }
 printf("agree %llu ops, plain step %llu; g>=3 %llu g2 %llu g1 %llu g0:%llu n1 %llu n2 %llu\n",agree,k,m.cnt[3],m.cnt[2],m.cnt[1],m.cnt[0],m.cnt[4],m.cnt[5]); (void)lo; }
