// CEGAR search for a closed-set certificate from blank tape (see learnfar.cpp for the idea).
// Right DFA = classes of right tapes under a growing set of experiments (u, s, c): "does 0^inf u s> c v halt within CAP?".
// Each round: build the DFA from the blank tape, look for a shortest abstract halting path by explicit search of the
// pushdown system (stack = exact left tape), and add the experiments on that path that tell a class representative
// from the tape the path used instead.  Ends when the search finds no abstract halt (then post* is run as the check).
// usage: cegar TABLE CAP MAXROUNDS BFSLIMIT
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t U;
int W[6][2],D[6][2],S[6][2]; long CAP;
struct Col{ string u; int s; string v1; };
vector<Col> cols;
bool halts(const string&u,int st,const string&v){
  static vector<char> t; long L=u.size()+CAP+2; size_t need=L+v.size()+CAP+4; if(t.size()<need) t.assign(need*2,0);
  memcpy(&t[L-u.size()],u.data(),u.size()); memcpy(&t[L],v.data(),v.size());
  long pos=L,lo=L-u.size(),hi=L+v.size(); bool h=false; for(long n=0;n<CAP;n++){ int b=t[pos]; if(S[st][b]<0){ h=true; break; } t[pos]=W[st][b]; pos+=D[st][b]; st=S[st][b]; if(pos<lo)lo=pos; if(pos>hi)hi=pos; }
  memset(&t[lo],0,hi-lo+1); return h; }
unordered_map<string,string> cache;
string strip(string v){ while(!v.empty()&&v.back()==0) v.pop_back(); return v; }
const string& sig(const string&v){ string&s=cache[v]; for(size_t k=s.size();k<cols.size();k++) s+=halts(cols[k].u,cols[k].s,cols[k].v1+v)?'1':'0'; return s; }
struct PH{ size_t operator()(const pair<U,U>&p) const { return p.first*0x9E3779B97F4A7C15ull ^ (p.second+0x7F4A7C15)*0xC2B2AE3D27D4EB4Full; } };
size_t MAXCL=4000; int NR; vector<string> rep; vector<array<int,2>> dl; vector<array<vector<int>,2>> pr;
void build(){ map<string,int> cid; rep.clear(); dl.clear(); cid[sig("")]=0; rep.push_back("");
  for(size_t i=0;i<rep.size();i++){ dl.push_back({0,0}); for(int b=0;b<2;b++){ string v=strip(string(1,(char)b)+rep[i]); const string&sg=sig(v); auto it=cid.find(sg); int id; if(it==cid.end()){ id=rep.size(); cid[sg]=id; rep.push_back(v);} else id=it->second; dl[i][b]=id; } if(rep.size()>MAXCL){ fprintf(stderr,"class limit: %zu classes after closing %zu; last experiment: u=%s s=%c v1=%s\n",rep.size(),i,[&]{string x; for(char ch:cols.back().u) x+=char('0'+ch); return x;}().c_str(),'A'+cols.back().s,[&]{string x; for(char ch:cols.back().v1) x+=char('0'+ch); return x;}().c_str()); exit(7);} }
  NR=rep.size(); pr.assign(NR,{}); for(int i=0;i<NR;i++) for(int b=0;b<2;b++) pr[dl[i][b]][b].push_back(i); }
struct Step{ int b,r0; };
// post* with justifications; returns the choices (b, r0) of a run from the initial configuration to a halting head, or empty
bool postStar(vector<Step>&out,size_t&nheads){
  struct HJ{ int type; U a,e,c; int b,r0; }; struct RJ{ int type; int b,r0; U e2,c1,h3; };
  struct Info{ vector<U> ret, incl, callers; }; unordered_map<U,Info> H; unordered_map<U,HJ> hj; unordered_map<pair<U,U>,RJ,PH> rj; unordered_map<pair<U,U>,Step,PH> callPred; unordered_map<pair<U,U>,pair<U,U>,PH> inclInfo;
  deque<U> wl; deque<pair<U,U>> rq; U haltHead=~0ull; Step haltStep{0,0};
  auto addHead=[&](U h,HJ j){ if(H.find(h)==H.end()){ H[h]; hj[h]=j; wl.push_back(h);} };
  function<void(U,U,RJ)> addRet=[&](U h,U c,RJ j){ if(rj.emplace(make_pair(h,c),j).second){ H[h].ret.push_back(c); rq.push_back({h,c}); } };
  auto addIncl=[&](U from,U to,U e2,U c1){ if(inclInfo.emplace(make_pair(from,to),make_pair(e2,c1)).second){ H[from].incl.push_back(to); vector<U> v=H[from].ret; for(U c:v) addRet(to,c,RJ{2,0,0,e2,c1,from}); } };
  addHead(2,HJ{0,0,0,0,0,0});
  while((!wl.empty()||!rq.empty())&&haltHead==~0ull){
    if(!rq.empty()){ auto [h,c]=rq.front(); rq.pop_front();
      vector<U> cal=H[h].callers; for(U hc:cal){ U h3=c*4+hc%4; addHead(h3,HJ{2,hc,h,c,0,0}); addIncl(h3,hc,h,c); }
      vector<U> inc=H[h].incl; for(U h2:inc){ auto ii=inclInfo[{h,h2}]; addRet(h2,c,RJ{2,0,0,ii.first,ii.second,h}); } continue; }
    U h=wl.front(); wl.pop_front(); int g=h%4; U c=h/4; int r=c%NR, s=c/NR;
    for(int b=0;b<2&&haltHead==~0ull;b++) for(int r0:pr[r][b]){ if(S[s][b]<0){ haltHead=h; haltStep={b,r0}; break; } int wr=W[s][b],d=D[s][b],s2=S[s][b];
      if(d>0){ U h2=((U)s2*NR+r0)*4+wr; addHead(h2,HJ{1,h,0,0,b,r0});
        if(callPred.emplace(make_pair(h2,h),Step{b,r0}).second){ H[h2].callers.push_back(h); vector<U> v=H[h2].ret; for(U cc:v){ U h3=cc*4+h%4; addHead(h3,HJ{2,h,h2,cc,0,0}); addIncl(h3,h,h2,cc);} } }
      else { int r2=dl[dl[r0][wr]][g==1]; U c2=(U)s2*NR+r2; if(g==2) addHead(c2*4+2,HJ{1,h,0,0,b,r0}); else addRet(h,c2,RJ{1,b,r0,0,0,0}); } } }
  nheads=H.size(); out.clear(); if(haltHead==~0ull) return false;
  // reconstruct iteratively with an explicit work stack of tasks: (kind 0: path to head h) (kind 1: ret run (e,c)) (kind 2: emit step)
  struct Task{ int kind; U a,b; Step st; }; vector<Task> ts; ts.push_back({2,0,0,haltStep}); ts.push_back({0,haltHead,0,{0,0}});
  while(!ts.empty()){ Task t=ts.back(); ts.pop_back();
    if(t.kind==2){ out.push_back(t.st); continue; }
    if(t.kind==0){ HJ j=hj[t.a]; if(j.type==0) continue;
      if(j.type==1){ ts.push_back({2,0,0,Step{j.b,j.r0}}); ts.push_back({0,j.a,0,{0,0}}); }
      else { ts.push_back({1,j.e,j.c,{0,0}}); ts.push_back({2,0,0,callPred[{j.e,j.a}]}); ts.push_back({0,j.a,0,{0,0}}); } continue; }
    RJ j=rj[{t.a,t.b}]; if(j.type==1){ ts.push_back({2,0,0,Step{j.b,j.r0}}); }
    else { ts.push_back({1,j.h3,t.b,{0,0}}); ts.push_back({1,j.e2,j.c1,{0,0}}); ts.push_back({2,0,0,callPred[{j.e2,t.a}]}); }
    if(out.size()>50000000) break; }
  return true; }
int main(int argc,char**argv){
  if(getenv("MAXCL")) MAXCL=atol(getenv("MAXCL")); const char*TAB=argv[1]; CAP=atof(argv[2]); int MAXR=atoi(argv[3]); size_t LIM=atof(argv[4]);
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=TAB+(s*2+b)*3; if(t[0]=='-'){S[s][b]=-1;continue;} W[s][b]=t[0]-'0';D[s][b]=t[1]=='R'?1:-1;S[s][b]=t[2]-'A';}
  set<tuple<string,int,string>> colset;
  auto addCol=[&](const string&u,int s,const string&v1){ string uu=u; size_t z=0; while(z<uu.size()&&uu[z]==0) z++; uu=uu.substr(z); if(colset.insert({uu,s,v1}).second){ cols.push_back({uu,s,v1}); return 1; } return 0; };
  for(int round=0;round<MAXR;round++){
    auto t0=chrono::steady_clock::now(); build(); auto t1=chrono::steady_clock::now();
    struct C{ int s,r; string st; int b,r0; }; vector<C> Q; vector<Step> ch; size_t nheads=0;
    bool hf=postStar(ch,nheads); auto t2=chrono::steady_clock::now(); if(getenv("TIME")) fprintf(stderr,"  round %d: classes %d cols %zu build %.2fs post %.2fs witness %zu cache %zu\n",round,NR,cols.size(),chrono::duration<double>(t1-t0).count(),chrono::duration<double>(t2-t1).count(),ch.size(),cache.size());
    if(!hf){ printf("round %d: %d classes, %zu experiments, post* %zu heads: no abstract halt.  CLOSED\n",round,NR,cols.size(),nheads);
      FILE*f=fopen("cert_dfa.txt","w"); fprintf(f,"%d\n",NR); for(int i=0;i<NR;i++) fprintf(f,"%d %d\n",dl[i][0],dl[i][1]); fclose(f);
      f=fopen("cert_cols.txt","w"); for(auto&c:cols){ for(char x:c.u) fputc('0'+x,f); fprintf(f," %c ",'A'+c.s); for(char x:c.v1) fputc('0'+x,f); fputc('\n',f);} fclose(f); return 0; }
    { int s=0,r=0; string st; bool ok=true; for(size_t i=0;i<ch.size();i++){ Step x=ch[i]; if(dl[x.r0][x.b]!=r){ ok=false; fprintf(stderr,"witness inconsistent at %zu\n",i); break; } Q.push_back({s,r,st,x.b,x.r0}); if(S[s][x.b]<0) break;
        int wr=W[s][x.b],d=D[s][x.b],s2=S[s][x.b]; if(d>0){ st+=char(wr); r=x.r0; } else { int c=0; if(!st.empty()){ c=st.back(); st.pop_back(); } r=dl[dl[x.r0][wr]][c]; } s=s2; }
      if(!ok) return 6; }
    vector<int> path(Q.size()); iota(path.begin(),path.end(),0);
    // along the path: config i has (st, s, r); the step taken from it used tape b.rep(r0) in place of rep(r)
    int added=0;
    for(size_t k=0;k<path.size();k++){ C&q=Q[path[k]]; int b=q.b,r0=q.r0;
      string used=strip(string(1,(char)b)+rep[r0]);
      if(used!=rep[q.r] && halts(q.st,q.s,used)!=halts(q.st,q.s,rep[q.r])) added+=addCol(q.st,q.s,"");
      if(k+1<path.size()){ C&n=Q[path[k+1]]; int wr=W[q.s][b]; if(D[q.s][b]<0){ int c=q.st.empty()?0:q.st.back();
          string t1=strip(string(1,(char)wr)+rep[r0]); int rm=dl[r0][wr];
          if(t1!=rep[rm] && halts(n.st,n.s,string(1,(char)c)+t1)!=halts(n.st,n.s,string(1,(char)c)+rep[rm])) added+=addCol(n.st,n.s,string(1,(char)c));
          string t2=strip(string(1,(char)c)+rep[rm]);
          if(t2!=rep[n.r] && halts(n.st,n.s,t2)!=halts(n.st,n.s,rep[n.r])) added+=addCol(n.st,n.s,""); } } }
    if(round%10==0||!added){ fprintf(stderr,"round %d: %d classes, %zu experiments, path %zu, heads %zu, added %d\n",round,NR,cols.size(),path.size(),nheads,added); fflush(stderr); }
    if(!added){ printf("round %d: abstract halting path of %zu steps with no separating experiment within cap %ld (classes %d)\n",round,path.size(),CAP,NR); return 4; }
  }
  printf("round limit; %d classes, %zu experiments\n",NR,cols.size()); return 5;
}
