// Trip lemma checker (explicit abstract search, sound over-approximation).  Every word of a regular language L
// (DFA R read from the word's far end, with a window of the last kR cells; written with mkdfas.py, which also writes
// the machine's region) is run through one trip `plc Z> prc w`, the head confined right of the region's first cell.
// Abstraction: right of the head = exact buffer of <= B cells + R-state (unfolding uses R's predecessors, so the
// unvisited part stays in L); left of the head = exact buffer of <= B cells + E-state, E a run-length DFA from the
// region start (the first PE cells kept exactly, then the last rE runs with lengths exact below cE and then mod mE),
// built on demand.  Unfolding E uses only the E-transitions that some fold has used; a fold that uses a new one
// restarts the search, until nothing changes (a least fixpoint).  Prints CLOSED (no trip halts and every return
// leaves a word of L), or HALT / BADRETURN with the abstract path, or GAVEUP past maxstates.
// usage: python3 ../py/mkdfas.py MACHINE L1 4 0 2 1 PREFIX  (writes PREFIX.R, .M; its E file is not used here)
//        tripchk PREFIX B maxstates rE cE mE PE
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
int main(int argc,char**argv){
  string pre=argv[1]; B=atoi(argv[2]); long maxst=atol(argv[3]);
  { ifstream f(pre+".R"); f>>nR; R.resize(nR); acc.resize(nR); dead.resize(nR); for(int i=0;i<nR;i++) f>>R[i][0]>>R[i][1]>>acc[i]>>dead[i]; }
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
      if(S_[t.q][c]<0){ haltidx=i; break; }
      int w=W_[t.q][c], d=D_[t.q][c], q2=S_[t.q][c];
      if(d==1){ St u=t; u.q=q2; u.rb>>=1; u.rl--; u.lb|=(uint32_t)w<<u.ll; u.ll++; foldL(u); add(u,i); }
      else {
        vector<pair<St,int>> lefts;
        if(t.ll>0){ St u=t; int cl=(u.lb>>(u.ll-1))&1; u.lb&=~(1u<<(u.ll-1)); u.ll--; lefts.push_back({u,cl}); }
        else if(t.e==0){ string k=string(1,"ABCDEF"[q2])+" "+char('0'+w); exits[k]++; continue; }
        else if(t.e<(int)Ep.size()) for(auto&pr:Ep[t.e]){ St u=t; u.e=pr.first; lefts.push_back({u,pr.second}); }
        for(auto&[u0,cl]:lefts){ St u=u0; u.q=q2; uint32_t rest=u.rb>>1; u.rb=cl|((uint32_t)w<<1)|(rest<<2); u.rl=u.rl-1+2; foldR(u); add(u,i); }
      }
    }
    if(haltidx>=0) break;
  }
  long na=0; for(auto&a:allowE) na+=a[0]+a[1];
  fprintf(stderr,"iter %d states %zu allowedE %ld changed %d\n",iter,V.size(),na,(int)changedE);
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
