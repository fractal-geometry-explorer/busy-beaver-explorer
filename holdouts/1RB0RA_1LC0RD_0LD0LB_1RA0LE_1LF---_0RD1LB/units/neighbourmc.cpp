// Random closure of the language of neighbouring groups.  A row is the left edge, groups of cells (units closer than 28 cells
// form one group) with long gaps between them, and the right end.  The set starts with all stretches of M neighbouring groups (with the
// gaps mod 4) in the rows of the real run.  Each round draws SAMPLES rows all of whose stretches are in the set, with random
// long gaps of 28 to 28+4*GAPMAX cells, runs each plainly for VISITS left-end visits and adds the new stretches.  A halt would show
// that no description by M neighbours, closed under the machine, proves that the run never halts.
// usage: neighbourmc rows.txt M ROUNDS SAMPLES VISITS SEED GAPMAX left_units.txt [set_out.txt]     (rows.txt: rowtokens.py; M at least 2)
// build: g++ -std=c++17 -O3 -march=native -fopenmp -o neighbourmc neighbourmc.cpp
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef unsigned char u8;
static const int W[6][2]={{1,0},{1,0},{0,0},{1,0},{1,-1},{0,1}},D[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{-1,0},{1,-1}},N[6][2]={{1,0},{2,3},{3,1},{0,4},{5,-1},{3,1}};
static const int CUT=28;
// row: tokens  "<" g u g u ... g e">" as strings; far gap stored as '0'..'3' = (run length) mod 4; edge token: "^", end token: "$"+cells
typedef vector<int> Row; static unordered_map<string,int> id; static vector<string> nm; static int tok(const string&s){ auto r=id.emplace(s,(int)nm.size()); if(r.second) nm.push_back(s); return r.first->second; }
// parse cells [lo,hi] at a left-end visit into tokens
static vector<string> parse(const u8*t,int lo,int hi){ vector<string> r; string cur; int i=lo; bool first=true; // trailing blank cut by caller
  vector<int> w; for(int y=lo;y<hi;y++) if(t[y]==t[y+1]) w.push_back(y); // walls between y,y+1
  int a=lo; auto cells=[&](int x,int y){ string s; for(int q=x;q<=y;q++) s+=char(48+t[q]); return s; };
  int st=-1; for(size_t k=0;k<w.size();k++){ int L=k?w[k]-w[k-1]:w[0]-lo+1; if(k==0){ r.push_back("^"+string(1,char(48+(L%4)))+char(48+t[lo])); st=w[0]; if(L<CUT){ r.back()="^"+cells(lo,w[0]); r.back()+="near"; } }
    else if(L>=CUT){ r.push_back(cells(st,w[k-1]+1)); r.push_back(string("~")+char(48+L%4)); st=w[k]; } }
  if(st<0){ r.push_back("$all"); return r; } r.push_back("$"+cells(st,hi)); return r; }
struct Rng{ uint64_t x; uint32_t operator()(){ x^=x<<13; x^=x>>7; x^=x<<17; return (x*0x2545F4914F6CDD1DULL)>>33; } };
int main(int c,char**v){ if(c<9) return 1; int M=atoi(v[2]),RD=atoi(v[3]),SN=atoi(v[4]),VS=atoi(v[5]); uint64_t seed=atoll(v[6]); if(c<9||M<2) return 1; int GM=atoi(v[7]);
  struct VH{ size_t operator()(const Row&r)const{ size_t h=7; for(int x:r) h=(h^x)*0x9E3779B97F4A7C15ULL,h^=h>>29; return h; } };
  unordered_map<Row,vector<int>,VH> nxt; unordered_set<Row,VH> S; vector<Row> starts;
  // window: 2M-1 tokens  item gap item gap ... ; context = first 2M-2 tokens, but moved by one token at a time
  int Lw=2*M; auto add=[&](const Row&r)->int{ int nw=0; Row w; for(size_t i=0;i<r.size();i++){ w.assign(r.begin()+max(0,(int)i-Lw+2),r.begin()+i+1); if((int)i<Lw-2) w.insert(w.begin(),-1); if(S.insert(w).second){ nw++; int z=w.back(); w.pop_back(); nxt[w].push_back(z); } } return nw; };
  ifstream f(v[1]); string l; size_t rows=0; while(getline(f,l)){ istringstream q(l); string s; Row r; while(q>>s) r.push_back(tok(s)); add(r); rows++; }
  printf("windows of %d groups: real rows %zu, windows %zu, tokens %zu\n",M,rows,S.size(),nm.size());
  Rng g0{seed*0x9E3779B97F4A7C15ULL+12345}; for(int i=0;i<20;i++) g0(); 
  for(int rd=0;rd<RD;rd++){ vector<Row> T; vector<uint64_t> sd; while((int)T.size()<SN){ Row r; bool ok=false; while(r.size()<100){ Row w(r.begin()+max(0,(int)r.size()-(Lw-2)),r.end()); if((int)r.size()<Lw-2) w.insert(w.begin(),-1); auto it=nxt.find(w); if(it==nxt.end()) break; r.push_back(it->second[g0()%it->second.size()]); if(nm[r.back()][0]=='$'){ ok=true; break; } } if(ok){ T.push_back(r); sd.push_back(g0()|1); } }
    vector<vector<vector<string>>> out(SN); vector<string> hal(SN); long un=0,odd=0;
    #pragma omp parallel for schedule(dynamic,16) reduction(+:un,odd)
    for(int z=0;z<SN;z++){ Rng g{sd[z]}; for(int i=0;i<9;i++) g(); static thread_local vector<u8> t; t.assign(60000,0); int p=30000,q=p; bool bad=false; const Row&r=T[z];
      for(size_t i=0;i<r.size();i++){ const string&s=nm[r[i]]; if(s[0]=='^'){ if(s.size()>4&&s.substr(s.size()-4)=="near"){ for(size_t y=1;y<s.size()-4;y++) t[q++]=s[y]-48; } else { int L=CUT+((s[1]-48-CUT)%4+4)%4+4*(g()%GM); for(int y=0;y<L;y++) t[q++]=((s[2]-48)+y)&1; } }
        else if(s[0]=='~'){ int L=CUT+((s[1]-48-CUT)%4+4)%4+4*(g()%GM); for(int y=1;y<L-1;y++){ t[q]=1-t[q-1]; q++; } }
        else if(s=="$all") bad=true; else { size_t y=s[0]=='$'?1:0; if(i&&r.size()>1&&nm[r[i-1]][0]=='^'){ if((t[q-1]!=s[y]-48)) { odd++; bad=true; break; } y++; } else if(i&&t[q-1]==s[y]-48){ odd++; bad=true; break; } for(;y<s.size();y++) t[q++]=s[y]-48; } }
      if(bad) continue; int hi=q-1,lo=p,s=2,rec=0; long n=0; for(;n<20000000&&rec<VS;n++){ int b=t[p]; if(N[s][b]<0){ string h; for(int x:r) h+=nm[x]+" "; hal[z]=h; break; } t[p]=W[s][b]; p+=D[s][b]; s=N[s][b]; if(p>hi) hi=p; if(p<lo){ lo=p; if(s==2){ rec++; int e=hi; while(e>lo&&!t[e]) e--; e++; out[z].push_back(parse(&t[0],lo,e)); } } if(p<10||p>59990){ un++; break; } } if(n>=20000000) un++; }
    size_t nw=0,ht=0,ns=0; string ex; for(int z=0;z<SN;z++){ int k=0; for(auto&o:out[z]){ Row r; for(auto&s:o) r.push_back(tok(s)); k+=add(r); } nw+=k; ns+=k>0; if(hal[z].size()){ ht++; if(ex.empty()||hal[z].size()<ex.size()) ex=hal[z]; } }
    printf("round %d: new windows %zu, all %zu, tokens %zu, tapes with something new %zu of %d, halts %zu, unfinished %ld, misfit %ld\n",rd,nw,S.size(),nm.size(),ns,SN,ht,un,odd); if(ht) printf("   halting row: %s\n",ex.c_str()); { static set<string> US; if(US.empty()){ ifstream u(v[8]); string x; int d; while(u>>x>>d) US.insert(x); } size_t oo=0,om=0,in=0,en=0; for(auto&w:S) if(w.size()==(size_t)Lw-1&&w[0]>=0&&nm[w[0]][0]!='^'&&nm[w[0]][0]!='~'){ if(nm[w.back()][0]=='$') continue; bool all=true; int no=0; for(size_t i=0;i<w.size();i+=2) if(!US.count(nm[w[i]])) all=false,no++; oo+=all; om+=!all&&no==1; } for(auto&x:nm) if(x[0]=='$') en++; else if(x[0]!='^'&&x[0]!='~') in++; printf("     windows of list units only %zu, with one close group %zu; different groups %zu, right ends %zu\n",oo,om,in,en); } fflush(stdout); if(!nw&&!ht) break; }
  if(c>9){ ofstream o(v[9]); for(auto&w:S){ for(int x:w) o<<(x<0?string("."):nm[x])<<" "; o<<"\n"; } }  }
