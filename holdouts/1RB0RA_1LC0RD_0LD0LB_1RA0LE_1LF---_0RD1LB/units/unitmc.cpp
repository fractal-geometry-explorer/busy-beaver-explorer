// Random closure of the language of neighbouring units.  A row is the left edge, units with their middles, the gaps, and the
// alternating end; blank outside.  Letters: ^n edge of n cells, u<m> = 111 (m cells) 00, v<m> = 111 (m cells) 0000, b B a = lone 00, 0000, 11,
// numbers = gaps (-1: two walls share a cell), $n end.  Gaps from CG and middles from CM on count mod 4 only.
// The set starts with all stretches of M units in the rows of the real run.  Each round draws rows all of whose stretches are in the set,
// runs them plainly for VISITS left-end visits and adds the new stretches.  Reports halts, and how many of them came
// directly from a row of whole units.
// usage: unitmc snap.txt M ROUNDS SAMPLES VISITS SEED GAPMAX [CG CM MAXUNITS set_out.txt]
// build: g++ -std=c++17 -O3 -march=native -fopenmp -o unitmc unitmc.cpp
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef unsigned char u8;
static const int W[6][2]={{1,0},{1,0},{0,0},{1,0},{1,-1},{0,1}},D[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{-1,0},{1,-1}},N[6][2]={{1,0},{2,3},{3,1},{0,4},{5,-1},{3,1}};
static int CG=24,CM=16; typedef vector<int> Row; // letters coded kind*1000+value ; kinds 0 edge,1 u,2 v,3 b,4 B,5 a,6 gap,7 end
static int capv(int x,int c){ return x<c?x:c+((x-c)&3); }
static bool parse(const u8*t,int lo,int hi,Row&r){ r.clear(); vector<int> w; for(int y=lo;y<hi;y++) if(t[y]==t[y+1]) w.push_back(y); size_t i=0; int pe=lo-1; bool first=true;
  auto gap=[&](int p){ int g=p-pe-1; r.push_back((first?0:6000)+500+capv(g,CG)); first=false; };
  while(i<w.size()){ int p=w[i],c=t[p]; if(c==1&&i+2<w.size()&&w[i+1]==p+1&&t[w[i+2]]==0){ int q=w[i+2],m=q-p-3; if(m&1) return false; bool f=i+4<w.size()&&w[i+3]==q+1&&t[q+1]==0&&w[i+4]==q+2&&t[q+2]==0; gap(p); r.push_back((f?2000:1000)+capv(m,CM)); pe=q+(f?3:1); i+=f?5:3; }
    else if(c==0){ bool f=i+2<w.size()&&w[i+1]==p+1&&w[i+2]==p+2; gap(p); r.push_back(f?4000:3000); pe=p+(f?3:1); i+=f?3:1; } else { gap(p); r.push_back(5000); pe=p+1; i++; } }
  r.push_back((first?0:7000)+500+capv(hi-pe,40)); if(first) r[0]=8000; return true; }
struct Rng{ uint64_t x; uint32_t operator()(){ x^=x<<13; x^=x>>7; x^=x<<17; return (x*0x2545F4914F6CDD1DULL)>>33; } };
static string show(const Row&r){ string s; for(int x:r){ int k=x/1000,v=x%1000-500; if(k==0||k==6||k==7) s+=(k==0?"^":k==7?"$":"")+to_string(v)+(k!=7&&v>=CG?"+":""); else if(k==1||k==2) s+=(k==1?"u":"v")+to_string(x%1000); else s+=k==3?"b":k==4?"B":"a"; s+=" "; } return s; }
int main(int c,char**v){ if(c<8) return 1; int M=atoi(v[2]),RD=atoi(v[3]),SN=atoi(v[4]),VS=atoi(v[5]); uint64_t seed=atoll(v[6]); int GM=atoi(v[7]); if(c>8) CG=atoi(v[8]); if(c>9) CM=atoi(v[9]); int MAXU=c>10?atoi(v[10]):40;
  struct VH{ size_t operator()(const Row&r)const{ size_t h=7; for(int x:r) h=(h^x)*0x9E3779B97F4A7C15ULL,h^=h>>29; return h; } };
  unordered_map<Row,vector<int>,VH> nx; unordered_set<Row,VH> S; int L=2*M-1; // window: M units with the gaps between and before: 2M letters; contexts of 2M-1
  auto add=[&](const Row&r){ int nw=0; Row w; for(size_t i=0;i<r.size();i++){ w.assign(r.begin()+max(0,(int)i-L),r.begin()+i+1); if((int)i<L) w.insert(w.begin(),-1); if(S.insert(w).second){ nw++; int z=w.back(); w.pop_back(); nx[w].push_back(z); } } return nw; };
  ifstream f(v[1]); string l; size_t rows=0,bad=0; unordered_set<Row,VH> seen; { // rows of the run from snap.c lines
    while(getline(f,l)){ istringstream q(l); string s; q>>s; if(s.empty()||!isdigit(s[0])||atoll(s.c_str())<1000000) continue; vector<u8> t; vector<pair<int,int>> a; while(q>>s) a.push_back(s[0]=='I'?make_pair(1,stoi(s.substr(1))):s[0]=='O'?make_pair(0,stoi(s.substr(1))):make_pair(2,stoi(s)));
      size_t k=0; int pend=0; if(a[0].first==2){ pend=a[0].second; k=1; } int x0=a[k].first; for(int y=0;y<pend;y++) t.push_back((x0+pend-y)&1); for(;k<a.size();k++){ if(a[k].first<2) t.insert(t.end(),a[k].second,a[k].first); else for(int y=0;y<a[k].second;y++) t.push_back(1-t.back()); }
      int hi=t.size()-1; while(hi>0&&t[hi]==0) hi--; t.push_back(0); Row r; if(!parse(t.data(),0,hi,r)){ bad++; continue; } if(seen.insert(r).second) add(r); rows++; } }
  printf("M=%d caps %d %d: rows %zu (different %zu), misfit %zu, windows %zu\n",M,CG,CM,rows,seen.size(),bad,S.size()); Rng g0{seed*0x9E3779B97F4A7C15ULL+12345}; for(int i=0;i<20;i++) g0();
  int nt=omp_get_max_threads(); vector<Rng> R(nt); for(auto&g:R){ g.x=((uint64_t)g0()<<32)|g0()|1; }
  for(int rd=0;rd<RD;rd++){ vector<Row> nw; long halts=0,wh=0,unf=0,mis=0,newt=0; string exh; double t0=omp_get_wtime();
    #pragma omp parallel
    { Rng&g=R[omp_get_thread_num()]; vector<u8> t(400000);
      #pragma omp for schedule(dynamic,50)
      for(int sm=0;sm<SN;sm++){ Row r; int un=0; for(;;){ Row k; int i=r.size(); k.assign(r.begin()+max(0,i-L),r.end()); if(i<L) k.insert(k.begin(),-1); auto it=nx.find(k); if(it==nx.end()) break; const auto&o=it->second; int z=o[g()%o.size()]; if(un>=MAXU) for(int q=0;q<20&&z/1000!=7;q++) z=o[g()%o.size()]; r.push_back(z); if(z/1000==7||z==8000) break; if(z/1000>=1&&z/1000<=5) un++; if(r.size()>400) break; }
        if(r.back()/1000!=7) continue; string s; auto alt=[&](int n){ for(int q=0;q<n;q++) s.push_back(s.empty()?0:1-s.back()); }; bool ok=true; int A=60000;
        for(size_t i=0;i<r.size();i++){ int k=r[i]/1000,x=r[i]%1000; if(k==0||k==6||k==7){ x-=500; int cp=k==7?40:CG; if(x>=cp) x+=4*(g()%(GM+1)); if(k==0){ int f=r[1]/1000; int b=(f==1||f==2||f==5)?1:0; string h; for(int q=0;q<x;q++) h.push_back((b+x-q)&1); s=h; } else if(x<0){ s.pop_back(); } else alt(x); }
          else { if(x>=CM&&k<3) x+=4*(g()%4); int b=(k==1||k==2||k==5); if(!s.empty()&&s.back()==b&&!(i&&r[i-1]==6499)) ok=false; if(k<3){ s+=string(3,1); alt(x); int e=s.back(); if(e==0) { ok=false; break; } s+=string(k==1?2:4,0); } else s+=string(k==4?4:2,b); } if(!ok) break; }
        if(!ok){
          #pragma omp atomic
          mis++;
          continue; }
        int n=s.size(); if(n+2*A>(int)t.size()) t.resize(n+2*A); fill(t.begin(),t.end(),0); memcpy(&t[A],s.data(),n); int p=A,st=2,lo=A,hi=A+n-1; bool any=false; int vis=0; bool lone=false; for(int x:r) lone|=x/1000>=3&&x/1000<=5; long lim=20000000; 
        while(vis<VS){ int b=t[p]; if(N[st][b]<0){
            #pragma omp critical
            { halts++; wh+=!lone; if(exh.empty()) exh=show(r)+" after "+to_string(vis)+" visits"; }
            break; }
          t[p]=W[st][b]; p+=D[st][b]; st=N[st][b]; if(p>hi) hi=p; if(--lim<0){
            #pragma omp atomic
            unf++;
            break; }
          if(p<lo){ lo=p; if(st==2){ vis++; int h=hi; while(h>lo&&t[h]==0) h--; Row q; if(!parse(t.data(),lo,h,q)){
                #pragma omp atomic
                mis++;
                break; }
              // new?
              lone=false; for(int x:q) lone|=x/1000>=3&&x/1000<=5; bool nn=false; Row w; for(size_t i=0;i<q.size()&&!nn;i++){ w.assign(q.begin()+max(0,(int)i-L),q.begin()+i+1); if((int)i<L) w.insert(w.begin(),-1); if(!S.count(w)) nn=true; }
              if(nn){ any=true;
                #pragma omp critical
                nw.push_back(q); } } } }
        if(any){
          #pragma omp atomic
          newt++; } } }
    int nn=0; for(auto&q:nw) nn+=add(q); int lets; { set<int> z; for(auto&w:S) z.insert(w.back()); lets=z.size(); }
    if(rd<4||rd%5==4||halts) printf("round %d: new windows %d, all %zu, letters %d, tapes with new %ld of %d, halts %ld (%ld of them from a row of whole units), unfinished %ld, misfit %ld, %.1fs%s%s\n",rd,nn,S.size(),lets,newt,SN,halts,wh,unf,mis,omp_get_wtime()-t0,halts?"  e.g. ":"",exh.c_str()); fflush(stdout); } 
  if(c>11){ ofstream o(v[11]); for(auto&w:S) o<<show(w)<<"\n"; } }
