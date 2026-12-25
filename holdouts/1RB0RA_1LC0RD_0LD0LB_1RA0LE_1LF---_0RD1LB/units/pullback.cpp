// Which rhythms must come in from the left so that a group of M units sends one of the target rhythms on to the right?
// Counts the breaks of the incoming rhythm (letters that R forbids; after one, any rhythm of R may start afresh), layer by
// layer, stops at the least number that reaches the target (with a 9th argument it goes on to MAXB), and writes the incoming
// rhythms from BACK letters before their first break as a new target file.
// Target files (written by groups4.cpp and pullback.cpp): first line the number of states; "s z" start, "e a l b" step on
// letter l (4: none; +8: a break of the rhythm), "h a l" the last letter. State 0 stands for any rhythm before the tail.
// usage: pullback units.txt M R.txt target.txt MAXSTATES MAXB out.txt BACK [all]
// build: g++ -O3 -march=native -fopenmp -o pullback pullback.cpp
#include "groupvisits.h"
int main(int c,char**v){ // units M R.txt target.txt CAP MAXB out.txt BACK
  if(c<9) return 1; vector<pair<string,int>> U; { ifstream g(v[1]); string s; int sd; while(g>>s>>sd){ for(char&x:s) x-='0'; U.push_back({s,sd}); } }
  Group A; A.M=atoi(v[2]); A.only=1; A.init(U); ifstream r(v[3]); int n; r>>n; vector<array<int,4>> R(n); for(auto&a:R) for(int&x:a) r>>x; size_t cap=atof(v[5]); int maxb=atoi(v[6]),back=atoi(v[8]);
  FILE*f=fopen(v[4],"r"); int m; if(!f||fscanf(f,"%d",&m)!=1){ puts("cannot read the target file"); return 1; } vector<uint32_t> st; struct Ed{ uint32_t to; u8 l; }; vector<vector<Ed>> T(m); char ch; int x,y,l; while(fscanf(f," %c",&ch)==1){ if(ch=='s'){ if(fscanf(f,"%d",&x)==1) st.push_back(x); } else if(ch=='h'){ if(fscanf(f,"%d %d",&x,&l)==2) T[x].push_back({(uint32_t)m,(u8)(l&7)}); } else if(fscanf(f,"%d %d %d",&x,&l,&y)==3) T[x].push_back({(uint32_t)y,(u8)(l&7)}); } fclose(f);
  uint32_t em[2]={A.get("",0),A.get("",1)}; typedef uint64_t u; auto enc=[](u a,u z,u j,u q,u o){ return a<<37|z<<15|j<<6|q<<3|o; }; // a 27, z 22, j 9
  vector<u> Q; vector<uint32_t> tab(1<<24,0); vector<u8> lay; size_t mask=tab.size()-1; Q.reserve(cap+1000); int layer=0; auto hs=[&](u k){ k*=0x9E3779B97F4A7C15ULL; return (k^k>>29)&mask; };
  auto find=[&](u k)->uint32_t{ size_t h=hs(k); while(tab[h]){ if(Q[tab[h]-1]==k) return tab[h]-1; h=(h+1)&mask; } return UINT32_MAX; };
  auto ins=[&](u k){ size_t h=hs(k); while(tab[h]){ if(Q[tab[h]-1]==k) return; h=(h+1)&mask; } Q.push_back(k); lay.push_back(layer); tab[h]=Q.size(); if(Q.size()*4>mask*3){ size_t m=tab.size()*2; vector<uint32_t>().swap(tab); tab.assign(m,0); mask=m-1; for(size_t y=0;y<Q.size();y++){ size_t g=hs(Q[y]); while(tab[g]) g=(g+1)&mask; tab[g]=y+1; } } };
  const u HALT=~0ull; for(u a:A.starts) for(u z:st) ins(enc(a,z,0,4,4)); size_t ns0=Q.size();
  auto succ=[&](u k,auto&&g){ // g(next state or HALT, input letter or 4, break)
    uint32_t i=k>>37,z=k>>15&0x3fffff; int j=k>>6&511,q=k>>3&7,o=k&7; const E2 x=A.e[i]; int sa=A.S.side(i);
    auto put=[&](uint32_t i2,uint32_t z2,int j2,int q2,int o2,int le,int br){ g((int)z2==m?HALT:enc(i2,z2,j2,q2,o2),le,br); };
    for(auto&t:T[z]) if(t.l==4) put(i,t.to,j,q,o,4,0);
    for(int y=0;y<x.ne;y++) g(enc(A.EP[x.eps+y],z,j,q,o),4,0);
    auto send=[&](uint32_t i2,int j2,int q2,int ph,int o2,int le,int br){ if(o==4) put(i2,z,j2,q2,o2,le,br); else { int l=((ph-o)%4+4)%4; for(auto&t:T[z]) if(t.l==l) put(i2,t.to,j2,q2,o2,le,br); } };
    if(i==em[1]){ g(enc(em[0],z,j,q,o),4,0); return; }
    for(int w=0;w<(i==em[0]?4:sa?1:2);w++){ int j2=j,q2=q,le=4,br=0,now=i==em[0]?w:(x.idx[w]+1)%4; if(!sa){ if(q<4){ le=((now-q)%4+4)%4; j2=R[j][le]; if(j2<0){ br=1; j2=R[0][le]; if(j2<0) continue; } } q2=now; }
      if(i==em[0]){ send(em[1],j2,q2,now,now,le,br); continue; }
      int t=x.nx[w]; if(t<0) continue; int dx=x.dx[w]; if(q2<4) q2=(q2+dx)%4; if(A.S.side(t)==1) send(t,j2,q2,x.ph[w],(x.ph[w]+dx)%4,le,br); else put(t,z,j2,q2,o<4?(o+dx)%4:4,le,br); } };
  vector<u> later; size_t a=0,hits=0; auto t0=time(0);
  for(;;){ while(a<Q.size()&&Q.size()<cap){ size_t b=min(Q.size(),a+400000); { A.e.resize(A.S.size(),E2{{0,0},{0,0},{0,0},{0,0},0,0,0}); vector<uint32_t> nd; for(size_t z=a;z<b;z++){ uint32_t i=Q[z]>>37; if(!A.e[i].done){ A.e[i].done=1; nd.push_back(i); } } A.need(nd); A.e.resize(A.S.size(),E2{{0,0},{0,0},{0,0},{0,0},0,0,0}); }
      for(;a<b;a++) succ(Q[a],[&](u t,int,int br){ if(br){ if(layer<maxb) later.push_back(t); } else if(t==HALT) hits++; else ins(t); }); }
    bool full=a==Q.size(); printf("at most %d breaks coming in: states %zu%s, pair configurations %zu, ways to the target %zu (%ld s)\n",layer,Q.size(),full?" (complete)":" (NOT complete)",A.S.size(),hits,(long)(time(0)-t0)); fflush(stdout);
    if(!full) return 1; if((hits&&c<=9)||layer>=maxb) break; layer++; vector<u> L; L.swap(later); for(u t:L) if(t==HALT) hits++; else ins(t); }
  if(!hits) return 0; int B=layer; size_t N=Q.size(); // all paths with at most B breaks
  vector<u8> dist(N,200); { vector<uint32_t> off(N+1,0); // predecessors, compact
    #pragma omp parallel for schedule(dynamic,65536)
    for(size_t z=0;z<N;z++) succ(Q[z],[&](u t,int,int){ if(t==HALT) return; uint32_t w=find(t); if(w!=UINT32_MAX) __atomic_fetch_add(&off[w],1u,__ATOMIC_RELAXED); });
    size_t sum=0; for(size_t z=0;z<=N;z++){ sum+=off[z]; off[z]=sum; } if(sum>>32){ puts("too many steps"); return 1; } printf("  %zu steps (%ld s)\n",sum,(long)(time(0)-t0)); fflush(stdout); vector<uint32_t> pre(sum);
    #pragma omp parallel for schedule(dynamic,65536)
    for(size_t z=0;z<N;z++) succ(Q[z],[&](u t,int,int){ if(t==HALT) return; uint32_t w=find(t); if(w!=UINT32_MAX) pre[__atomic_sub_fetch(&off[w],1u,__ATOMIC_RELAXED)]=z; });
    vector<vector<uint32_t>> bk(B+1); 
    #pragma omp parallel for schedule(dynamic,65536)
    for(size_t z=0;z<N;z++) succ(Q[z],[&](u t,int,int br){ if(t==HALT&&br<=B&&br<dist[z]) dist[z]=br; });
    for(size_t z=0;z<N;z++) if(dist[z]<=B) bk[dist[z]].push_back(z);
    for(int d=0;d<=B;d++) for(size_t a=0;a<bk[d].size();a++){ uint32_t t=bk[d][a]; if(dist[t]!=d) continue; for(size_t g=off[t];g<off[t+1];g++){ uint32_t f=pre[g]; if(dist[f]<=d) continue; succ(Q[f],[&](u k,int,int br){ if(k!=Q[t]) return; int nd=d+br; if(nd<dist[f]&&nd<=B){ dist[f]=nd; bk[nd].push_back(f); } }); } }
    printf("  backward search done (%ld s)\n",(long)(time(0)-t0)); fflush(stdout); }
  vector<uint32_t> hd(N,UINT32_MAX); struct Re{ uint32_t from,next; u8 l; }; vector<Re> ed;
  for(uint32_t z=0;z<N;z++) if(lay[z]+dist[z]<=B) succ(Q[z],[&](u t,int le,int br){ if(t==HALT) return; uint32_t w=find(t); if(w==UINT32_MAX||lay[w]+dist[w]>B) return; ed.push_back({z,hd[w],(u8)(le|br<<3)}); hd[w]=ed.size()-1; });
  auto good=[&](uint32_t z){ return lay[z]+dist[z]<=B; }; vector<int> d0(N,100000); deque<uint32_t> dq; size_t ng=0;
  for(uint32_t z=0;z<N;z++) if(good(z)){ ng++; if(lay[z]>0) continue; bool b=false; succ(Q[z],[&](u t,int,int br){ if(br){ if(t==HALT) b=true; else { uint32_t w=find(t); if(w!=UINT32_MAX&&good(w)) b=true; } } }); if(b){ d0[z]=0; dq.push_back(z); } }
  while(dq.size()){ uint32_t t=dq.front(); dq.pop_front(); for(uint32_t g=hd[t];g!=UINT32_MAX;g=ed[g].next){ uint32_t w=ed[g].from; if((ed[g].l>>3)||!good(w)||lay[w]) continue; int k=(ed[g].l&7)<4; if(d0[t]+k<d0[w]&&d0[t]+k<=back){ d0[w]=d0[t]+k; if(k) dq.push_back(w); else dq.push_front(w); } } }
  vector<int> id(N,-1); int k=1; for(uint32_t z=0;z<N;z++) if(good(z)&&(lay[z]>0||d0[z]<=back)) id[z]=k++; FILE*o=fopen(v[7],"w"); fprintf(o,"%d\ns 0\n",k); for(int l=0;l<4;l++) fprintf(o,"e 0 %d 0\n",l); // state 0: anything before the tail
  for(uint32_t z=0;z<N;z++) if(id[z]>=0){ if(lay[z]==0&&(d0[z]==back||z<ns0)) fprintf(o,"e 0 4 %d\n",id[z]); succ(Q[z],[&](u t,int le,int br){ if(lay[z]+br>B) return; if(t==HALT){ fprintf(o,"h %d %d\n",id[z],le+8*br); return; } uint32_t w=find(t); if(w!=UINT32_MAX&&id[w]>=0&&lay[z]+br+dist[w]<=B) fprintf(o,"e %d %d %d\n",id[z],le+8*br,id[w]); }); } fclose(o); printf("states on ways to the target %zu, tail automaton with %d letters kept: %d states\n",ng,back,k); }
