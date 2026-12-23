// Trip lemma checker with the two clock ticks as single steps (21 December 2026).  As tripchk.cpp (explicit abstract
// search of one trip `plc Z> prc w` over a word language R read from the far end; left of the head a learned
// run-length E-state (last rE runs, lengths exact below cE then mod mE) plus an exact buffer of <= B cells), but when
// the head is in state Y on a 1 with `0 0 0 0` (tick) or `0 0 0 0 1 1` (second-regime tick) beside it and the right
// side is a block 1^(6+4j) 0 V with V in the language, the tick is one step (assume-guarantee: its P-steps are
// shorter trips on words of the language): either it completes (Y on a block 1^(6+4j') 0 V', any V' in the
// language) or one of its P-steps fails, which starts a trip from the stack `(0 0 0 1 (0000)*)+ 0^6` (or
// `1 1 (0000)* ...` for the second-regime tick) on a word of the language.  For the T14 pair (mirror image).
// usage: mkdfas.py M L1 4 0 2 1 PRE; mkrk.py 4 PRE; tripmac PRE B maxstates rE cE mE PE
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 K;
struct H{ size_t operator()(const K&k)const{ uint64_t a=(uint64_t)k, b=(uint64_t)(k>>64); return a*0x9E3779B97F4A7C15ULL ^ (b+0x632BE59BD9B4E019ULL+(a<<6)+(a>>2)); } };
int W_[6][2],D_[6][2],S_[6][2]; int nR,nE; int rE,cE,mE,PE;
struct EK{ string pf; vector<pair<int,int>> hist; int s,n; bool wall; bool operator==(const EK&o)const{return pf==o.pf&&hist==o.hist&&s==o.s&&n==o.n&&wall==o.wall;} };
struct EH{ size_t operator()(const EK&k)const{ size_t h=hash<string>()(k.pf)*31+k.s*7+k.n*131+k.wall; for(auto&p:k.hist) h=h*1000003+p.first*17+p.second; return h; } };
unordered_map<EK,int,EH> eid; vector<EK> estates; vector<array<int,2>> Edyn;
int getE(const EK&k){ auto it=eid.find(k); if(it!=eid.end()) return it->second; int i=estates.size(); eid[k]=i; estates.push_back(k); Edyn.push_back({-1,-1}); return i; }
int Estep(int i,int b){ if(Edyn[i][b]>=0) return Edyn[i][b]; EK x=estates[i]; EK y=x; 
  if((int)y.pf.size()<PE) y.pf.push_back('0'+b);
  if(x.wall){ y.wall=false; y.hist.clear(); y.s=b; y.n=(1<cE)?1:cE; }
  else if(b==x.s){ y.n = (x.n+1<cE)? x.n+1 : cE+((x.n+1-cE)%mE); }
  else { y.hist.push_back({x.s,x.n}); if((int)y.hist.size()>rE) y.hist.erase(y.hist.begin()); if(rE==0) y.hist.clear(); y.s=b; y.n=(1<cE)?1:cE; }
  int j=getE(y); Edyn[i][b]=j; return j; } vector<array<int,2>> R,E; vector<int> acc,dead; vector<vector<pair<int,int>>> Rp,Ep;
int B; int Z,Y,Hh; vector<int> plc,prc,jz;
struct St{int q,e,r,ll,rl; uint32_t lb,rb;};
K pack(const St&s){ K k=s.q; k=(k<<16)|s.e; k=(k<<16)|s.r; k=(k<<5)|s.ll; k=(k<<24)|s.lb; k=(k<<5)|s.rl; k=(k<<24)|s.rb; return k; }
vector<St> V; vector<int> par; unordered_map<K,int,H> idx;
long deadfolds=0; vector<array<char,2>> allowE; bool changedE=false;
int add(const St&s,int p){ K k=pack(s); auto it=idx.find(k); if(it!=idx.end()) return -1; idx[k]=V.size(); V.push_back(s); par.push_back(p); return V.size()-1; }
void foldL(St&s){ while(s.ll>B){ int c0=s.lb&1; if((int)allowE.size()<=s.e) allowE.resize(s.e+1,{0,0}); if(!allowE[s.e][c0]){allowE[s.e][c0]=1; changedE=true;} s.e=Estep(s.e,c0); s.lb>>=1; s.ll--; } }
void foldR(St&s){ while(s.rl>B){ int c=(s.rb>>(s.rl-1))&1; s.r=R[s.r][c]; if(dead[s.r]) deadfolds++; s.rb&=~(1u<<(s.rl-1)); s.rl--; } }
string edesc(int e){ if(e>=(int)estates.size()) return "?"; EK&k=estates[e]; if(k.wall) return "wall"; string o=k.pf+"|"; for(auto&p:k.hist) o+=to_string(p.first)+"^"+to_string(p.second)+","; o+=to_string(k.s)+"^"+to_string(k.n); return o; }
string show(const St&s){ string o(1,"ABCDEF"[s.q]); o+=" e{"+edesc(s.e)+"} ["; for(int i=0;i<s.ll;i++) o+=char('0'+((s.lb>>i)&1)); o+="] > ["; for(int i=0;i<s.rl;i++) o+=char('0'+((s.rb>>i)&1)); o+="] r"+to_string(s.r); return o; }

int Rk[4096]; // R state -> L1 component code: 0 other, 10+k for ('R',k), plus trailing ones in last4
vector<int> Rstate_R2; // R states (('R',2), last4=1111)
long nmac1=0,nmac2=0,nmacfail=0;
// right-shape: returns 1 macro applies, 0 not, -1 need unfold
int rshape(const St&u){
  int z=-1; for(int k=0;k<u.rl;k++) if(!((u.rb>>k)&1)){z=k;break;}
  if(z>=0){ if(z<6||z%4!=2) return 0; int r=u.r; for(int k=u.rl-1;k>z;k--) r=R[r][(u.rb>>k)&1]; return acc[r]?1:0; }
  int code=Rk[u.r]; if(code<100) return 0; int k=(code/10)%10, t1=code%10; // k in1..4, t1 trailing ones
  if((u.rl+k)%4!=2) return 0;
  if(u.rl+t1>=6) return 1;
  return -1;
}
int main(int argc,char**argv){
  string pre=argv[1]; B=atoi(argv[2]); long maxst=atol(argv[3]);
  { ifstream f(pre+".R"); f>>nR; R.resize(nR); acc.resize(nR); dead.resize(nR); for(int i=0;i<nR;i++) f>>R[i][0]>>R[i][1]>>acc[i]>>dead[i]; }
  { ifstream f(pre+".Rk"); for(int i=0;i<nR;i++){ f>>Rk[i]; if(Rk[i]==124+0) {} } }
  for(int i=0;i<nR;i++) if(Rk[i]==124) Rstate_R2.push_back(i);
  if(Rstate_R2.empty()){ fprintf(stderr,"no R2 state\n"); return 2; }
  rE=atoi(argv[4]); cE=atoi(argv[5]); mE=atoi(argv[6]); PE=atoi(argv[7]); { EK w; w.wall=true; w.s=0; w.n=0; getE(w); }
  { ifstream f(pre+".M"); string tab,a,b,j; f>>tab>>a>>b>>Z>>Y>>Hh>>j;
    for(int i=0;i<12;i++){int s=i/2,c=i%2; if(tab[3*i]=='-'){S_[s][c]=-1;continue;} W_[s][c]=tab[3*i]-'0'; D_[s][c]=tab[3*i+1]=='R'?1:-1; S_[s][c]=tab[3*i+2]-'A';}
    if(a!="-") for(char ch:a) plc.push_back(ch-'0'); if(b!="-") for(char ch:b) prc.push_back(ch-'0'); for(char ch:j) jz.push_back(ch-'0'); }
  Rp.resize(nR);
  for(int i=0;i<nR;i++) for(int c=0;c<2;c++) Rp[R[i][c]].push_back({i,c});
  allowE.assign(1,{0,0});
 for(int iter=0;;iter++){
  changedE=false; V.clear(); par.clear(); idx.clear(); deadfolds=0; Ep.assign(estates.size()+1,{});
  for(int i=0;i<(int)allowE.size();i++) for(int c=0;c<2;c++) if(allowE[i][c]){ int j=Estep(i,c); if((int)Ep.size()<=j) Ep.resize(j+1); Ep[j].push_back({i,c}); }
  // starts
  for(int a=0;a<nR;a++) if(acc[a]){
    St s{Z,0,a,0,0,0,0};
    for(int c:plc){ s.lb|=(uint32_t)c<<s.ll; s.ll++; foldL(s);}  
    for(int i=0;i<(int)prc.size();i++){ s.rb|=(uint32_t)prc[i]<<s.rl; s.rl++; }
    foldR(s); add(s,-1);
  }
  map<string,long> exits; long rets=0,wrongs=0,badret=0; int badidx=-1, haltidx=-1;
  for(size_t i=0;i<V.size();i++){
    if((long)V.size()>maxst){ printf("GAVEUP states %zu\n",V.size()); return 3; }
    St s=V[i];
    vector<St> hs;
    if(s.rl>0) hs.push_back(s); else for(auto&pr:Rp[s.r]){ St t=s; t.r=pr.first; t.rb=pr.second; t.rl=1; hs.push_back(t);} 
    auto cellstep=[&](St t,int i){ int c=t.rb&1;
      if(S_[t.q][c]<0){ if(haltidx<0) haltidx=i; return; }
      int w=W_[t.q][c], d=D_[t.q][c], q2=S_[t.q][c];
      if(d==1){ St u=t; u.q=q2; u.rb>>=1; u.rl--; u.lb|=(uint32_t)w<<u.ll; u.ll++; foldL(u); add(u,i); }
      else {
        vector<pair<St,int>> lefts;
        if(t.ll>0){ St u=t; int cl=(u.lb>>(u.ll-1))&1; u.lb&=~(1u<<(u.ll-1)); u.ll--; lefts.push_back({u,cl}); }
        else if(t.e==0){ string k=string(1,"ABCDEF"[q2])+" "+char('0'+w); exits[k]++; return; }
        else if(t.e<(int)Ep.size()) for(auto&pr:Ep[t.e]){ St u=t; u.e=pr.first; lefts.push_back({u,pr.second}); }
        for(auto&[u0,cl]:lefts){ St u=u0; u.q=q2; uint32_t rest=u.rb>>1; u.rb=cl|((uint32_t)w<<1)|(rest<<2); u.rl=u.rl-1+2; foldR(u); add(u,i); }
      }
    };
    std::function<void(St,int)> macro=[&](St t,int i){ int c=t.rb&1; (void)c;
      if(t.ll<4){ cellstep(t,i); return; }
        auto bitL=[&](int k){ return (int)((t.lb>>(t.ll-1-k))&1); }; // k=0 nearest head
        int kind=-1;
        if(!bitL(0)&&!bitL(1)&&!bitL(2)&&!bitL(3)) kind=0;
        else if(t.ll>=6 && bitL(0)&&bitL(1)&&!bitL(2)&&!bitL(3)&&!bitL(4)&&!bitL(5)) kind=1;
        if(kind>=0){
          vector<St> todo={t}, mpieces, rest;
          while(!todo.empty()){ St u=todo.back(); todo.pop_back(); int a=rshape(u);
            if(a==1) mpieces.push_back(u); else if(a==0) rest.push_back(u);
            else { if(u.rl>=28){ rest.push_back(u); continue; } for(auto&pr:Rp[u.r]){ St v=u; v.r=pr.first; v.rb|=(uint32_t)pr.second<<v.rl; v.rl++; todo.push_back(v);} } }
          if(!mpieces.empty()){
            if(kind==0) nmac1++; else nmac2++;
            St b=t; b.ll-=(kind==0?4:6); b.lb&=(b.ll>=32?0xffffffffu:((1u<<b.ll)-1));
            // completion
            St cpl=b; if(kind==1){ for(int x=0;x<2;x++){ cpl.lb|=1u<<cpl.ll; cpl.ll++; foldL(cpl);} }
            cpl.q=Y; for(int r2:Rstate_R2){ St v=cpl; v.r=r2; v.rb=0; v.rl=0; add(v,i); }
            // failure: left = b [11 (0000)*] (0001 (0000)*)* 000000 (kind 1 allows no 0001 block; kind 0 needs >=1)
            // BFS over (left abstract, nfa state)
            auto push=[&](St x,const char*w){ for(const char*p=w;*p;p++){ x.lb|=(uint32_t)(*p-'0')<<x.ll; x.ll++; foldL(x);} return x; };
            set<pair<K,int>> seen; vector<pair<St,int>> q;
            St b0=b; if(kind==1) b0=push(b0,"11");
            q.push_back({b0,kind==1?1:0});
            // nfa: 0 -> 0001 -> 2 ; 1 (after 11) -> 0000 ->1, 0001 -> 2 ; 2 -> 0000 ->2, 0001 ->2 ; final from 1 or 2 by 000000
            for(size_t qi=0;qi<q.size();qi++){
              auto [x,ns]=q[qi]; St key=x; key.q=0; key.r=0; key.rb=0; key.rl=0;
              if(!seen.insert({pack(key),ns}).second) continue;
              if(qi>200000) break;
              if(ns==1){ q.push_back({push(x,"0000"),1}); q.push_back({push(x,"0001"),2}); }
              if(ns==0){ q.push_back({push(x,"0001"),2}); }
              if(ns==2){ q.push_back({push(x,"0000"),2}); q.push_back({push(x,"0001"),2}); }
              if(ns>=1){ St f=push(x,"000000"); nmacfail++;
                for(int a2=0;a2<nR;a2++) if(acc[a2]){ St v=f; v.q=Z; v.r=a2; v.rb=0; v.rl=0; for(int k2=0;k2<(int)prc.size();k2++){ v.rb|=(uint32_t)prc[k2]<<v.rl; v.rl++; } foldR(v); add(v,i);} }
            }
          }
          for(St u:rest){ cellstep(u,i); }
          return;
        }
      
      cellstep(t,i);
    };
    for(St t:hs){
      int c=t.rb&1; bool empty=(t.e==0&&t.ll==0);
      if(empty && t.q==Y && c==Hh){
        // unfold to |jz| cells
        vector<St> cs={t}; bool more=true;
        while(more){ more=false; vector<St> nc; for(St u:cs){ if(u.rl>=(int)jz.size()){nc.push_back(u);continue;} more=true; for(auto&pr:Rp[u.r]){ St v=u; v.r=pr.first; v.rb|=(uint32_t)pr.second<<v.rl; v.rl++; nc.push_back(v);} } cs=nc; }
        for(St u:cs){ bool ok=true; for(size_t k=0;k<jz.size();k++) if(((u.rb>>k)&1)!=jz[k]) ok=false;
          if(!ok){wrongs++; continue;}
          int r=u.r; for(int k=u.rl-1;k>=(int)jz.size();k--) r=R[r][(u.rb>>k)&1];
          if(acc[r]) rets++; else { badret++; if(badidx<0) badidx=i; } }
        continue;
      }

      if(t.q==Y && c==1){
        vector<St> lp={t}, lpo;
        while(!lp.empty()){ St u=lp.back(); lp.pop_back();
          if(u.ll>=6 || u.e==0 || u.e>=(int)Ep.size() || Ep[u.e].empty()){ lpo.push_back(u); continue; }
          for(auto&pr:Ep[u.e]){ St v=u; v.e=pr.first; v.lb=(v.lb<<1)|pr.second; v.ll++; lp.push_back(v);} }
        for(St t:lpo) macro(t,i);
        continue;
      }
      cellstep(t,i);
    }
    if(haltidx>=0) break;
  }
  long na=0; for(auto&a:allowE) na+=a[0]+a[1];
  fprintf(stderr,"iter %d states %zu allowedE %ld changed %d mac %ld %ld fail %ld\n",iter,V.size(),na,(int)changedE,nmac1,nmac2,nmacfail);
  if(changedE && haltidx<0 && badidx<0) continue;
  printf("states %zu returns %ld wrong %ld badreturns %ld deadfolds %ld exits:",V.size(),rets,wrongs,badret,deadfolds);
  for(auto&[k,v]:exits) printf(" [%s]:%ld",k.c_str(),v); printf("\n");
  int show_i=haltidx>=0?haltidx:badidx;
  if(show_i>=0){ printf(haltidx>=0?"HALT\n":"BADRETURN\n"); vector<int> path; for(int x=show_i;x>=0;x=par[x]) path.push_back(x);
    printf("path length %zu\n",path.size()); for(int k=path.size()-1;k>=0;k--) printf("  %s\n",show(V[path[k]]).c_str()); return 1; }
  if(changedE){ printf("UNFINISHED\n"); return 4; }
  printf("CLOSED\n"); return 0;
 }
}
