// A row with the rhythms R, then a group of MA units, then a group of MB units far to its right: can the second group send
// a target rhythm? The rhythm between the groups is not restricted.
// Target files (written by groups4.cpp and pullback.cpp): first line the number of states; "s z" start, "e a l b" step on
// letter l (4: none; +8: a break of the rhythm), "h a l" the last letter. State 0 stands for any rhythm before the tail.
// usage: twogroups units.txt MA MB R.txt target.txt MAXSTATES
// build: g++ -O3 -march=native -fopenmp -o twogroups twogroups.cpp
#include "groupvisits.h"
int main(int c,char**v){ // units MA MB R.txt target.txt CAP
  if(c<7) return 1; vector<pair<string,int>> U; { ifstream g(v[1]); string s; int sd; while(g>>s>>sd){ for(char&x:s) x-='0'; U.push_back({s,sd}); } }
  Group A,B; A.M=atoi(v[2]); B.M=atoi(v[3]); A.only=B.only=1; A.init(U); B.init(U); ifstream r(v[4]); int n; r>>n; vector<array<int,4>> R(n); for(auto&a:R) for(int&x:a) r>>x; size_t cap=atof(v[6]);
  FILE*f=fopen(v[5],"r"); int m; if(!f||fscanf(f,"%d",&m)!=1){ puts("cannot read the target file"); return 1; } vector<uint32_t> st; struct Ed{ uint32_t to; u8 l; }; vector<vector<Ed>> T(m); char ch; int x,y,l; while(fscanf(f," %c",&ch)==1){ if(ch=='s'){ if(fscanf(f,"%d",&x)==1) st.push_back(x); } else if(ch=='h'){ if(fscanf(f,"%d %d",&x,&l)==2) T[x].push_back({(uint32_t)m,(u8)l}); } else if(fscanf(f,"%d %d %d",&x,&l,&y)==3) T[x].push_back({(uint32_t)y,(u8)l}); } fclose(f);
  uint32_t ea[2]={A.get("",0),A.get("",1)}, eb[2]={B.get("",0),B.get("",1)}; typedef uint64_t u; if(n>256||m>=16384){ puts("too large"); return 1; }
  struct S{ uint32_t a,b,z; int j,q,o,p,r; }; auto enc=[](const S&s){ return (u)s.a<<51|(u)s.b<<34|(u)s.j<<26|(u)s.z<<12|s.q<<9|s.o<<6|s.p<<3|s.r; }; auto dec=[](u k){ return S{(uint32_t)(k>>51),(uint32_t)(k>>34&0x1ffff),(uint32_t)(k>>12&0x3fff),(int)(k>>26&255),(int)(k>>9&7),(int)(k>>6&7),(int)(k>>3&7),(int)(k&7)}; };
  vector<u> Q; vector<uint32_t> tab(1<<26,0); size_t mask=tab.size()-1; Q.reserve(cap+30000000); auto hs=[&](u k){ k*=0x9E3779B97F4A7C15ULL; return (k^k>>29)&mask; };
  auto ins=[&](const S&s){ u k=enc(s); size_t h=hs(k); while(tab[h]){ if(Q[tab[h]-1]==k) return; h=(h+1)&mask; } Q.push_back(k); tab[h]=Q.size(); if(Q.size()*4>mask*3){ size_t m=tab.size()*2; vector<uint32_t>().swap(tab); tab.assign(m,0); mask=m-1; for(size_t y=0;y<Q.size();y++){ size_t g=hs(Q[y]); while(tab[g]) g=(g+1)&mask; tab[g]=y+1; } } };
  for(u a:A.starts) for(u b:B.starts) for(u z:st) ins(S{(uint32_t)a,(uint32_t)b,(uint32_t)z,0,4,4,4,4});
  size_t a=0,hits=0; auto t0=time(0); auto prep=[&](Group&G,vector<uint32_t>&w){ G.e.resize(G.S.size(),E2{{0,0},{0,0},{0,0},{0,0},0,0,0}); vector<uint32_t> nd; for(uint32_t i:w) if(!G.e[i].done){ G.e[i].done=1; nd.push_back(i); } G.need(nd); G.e.resize(G.S.size(),E2{{0,0},{0,0},{0,0},{0,0},0,0,0}); };
  while(a<Q.size()&&Q.size()<cap){ size_t e=min(Q.size(),a+400000); vector<uint32_t> wa,wb; for(size_t z=a;z<e;z++){ S s=dec(Q[z]); wa.push_back(s.a); wb.push_back(s.b); } prep(A,wa); prep(B,wb); if(A.S.size()>8191||B.S.size()>131071){ puts("table full"); return 1; }
    for(;a<e;a++){ S s=dec(Q[a]); const E2 x=A.e[s.a],y=B.e[s.b]; int sa=A.S.side(s.a),sb=B.S.side(s.b);
      for(int z=0;z<x.ne;z++){ S t=s; t.a=A.EP[x.eps+z]; ins(t); } for(int z=0;z<y.ne;z++){ S t=s; t.b=B.EP[y.eps+z]; ins(t); } for(auto&g:T[s.z]) if(g.l==4){ if((int)g.to==m){ hits++; continue; } S t=s; t.z=g.to; ins(t); }
      auto out=[&](S t,int ph,int nr){ int old=t.r; t.r=nr; if(old==4){ ins(t); return; } int l=((ph-old)%4+4)%4; for(auto&g:T[t.z]) if(g.l==l){ if((int)g.to==m){ hits++; continue; } S w=t; w.z=g.to; ins(w); } }; // group B sends the head out to the right
      auto intoB=[&](S t,int l){ // head arrives at B from the left; l: letter or -1; t.p old phase
        if(s.b==eb[0]){ for(int now=0;now<4;now++){ if(l>=0&&t.p<4&&((now-t.p)%4+4)%4!=l) continue; S w=t; w.p=now; w.b=eb[1]; out(w,now,now); } return; }
        for(int z=0;z<2;z++){ int now=(y.idx[z]+1)%4; if(l>=0&&t.p<4&&((now-t.p)%4+4)%4!=l) continue; int g=y.nx[z]; if(g<0) continue; S w=t; int dx=y.dx[z]; w.b=g; w.p=(now+dx)%4; if(B.S.side(g)==1) out(w,y.ph[z],(y.ph[z]+dx)%4); else { if(w.r<4) w.r=(w.r+dx)%4; ins(w); } } };
      if(sb==1){ if(s.b==eb[1]){ S t=s; t.b=eb[0]; ins(t); continue; } int g=y.nx[0]; if(g<0) continue; S t=s; int dx=y.dx[0]; t.b=g; if(t.p<4) t.p=(t.p+dx)%4; if(B.S.side(g)==1) out(t,y.ph[0],(y.ph[0]+dx)%4); else { if(t.r<4) t.r=(t.r+dx)%4; ins(t); } continue; }
      if(s.a==ea[1]){ S t=s; t.a=ea[0]; ins(t); continue; }
      for(int w=0;w<(s.a==ea[0]?4:sa?1:2);w++){ int j2=s.j,q2=s.q,now=s.a==ea[0]?w:(x.idx[w]+1)%4; if(!sa){ if(s.q<4){ j2=R[s.j][((now-s.q)%4+4)%4]; if(j2<0) continue; } q2=now; } S t=s; t.j=j2;
        if(s.a==ea[0]){ t.a=ea[1]; t.q=now; int lt=s.o<4?((now-s.o)%4+4)%4:-1; t.o=now; intoB(t,lt); continue; }
        int g=x.nx[w]; if(g<0) continue; int dx=x.dx[w]; t.a=g; t.q=q2<4?(q2+dx)%4:4; if(A.S.side(g)==1){ int lt=s.o<4?((x.ph[w]-s.o)%4+4)%4:-1; t.o=(x.ph[w]+dx)%4; intoB(t,lt); } else { t.o=s.o<4?(s.o+dx)%4:4; ins(t); } } } }
  printf("row, %d units, %d units, target %s: states %zu%s, configurations %zu and %zu, ways to the target %zu (%ld s)\n",A.M,B.M,v[5],Q.size(),a==Q.size()?" (complete)":" (NOT complete)",A.S.size(),B.S.size(),hits,(long)(time(0)-t0)); }
