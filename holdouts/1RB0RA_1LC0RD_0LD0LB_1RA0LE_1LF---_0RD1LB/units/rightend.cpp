// The right end of the tape behind a row of ordinary units: every shape up to a given length, for every rhythm R allows.
// A shape: the cells from the first wall (two equal neighbours) after the last long gap to the first blank after the last 1;
// left of it alternating background, right of it blank.  The head always comes from the left; the rhythm of its trips is
// read by the automaton R.  When an ordinary unit is CUT or more cells ahead of the rest it joins the row: it is dropped
// and the rhythm may start afresh (R covers any number of ordinary units).  Any other piece stays part of the shape, and so
// does every unit whose splitting off leaves a shape listed in KEEP (used to remove halts that come only from forgetting it).
// Shapes longer than MAXLEN are not followed.  Everything else is exact, so "closed, halts 0" covers any number of visits.
// For each halt the shape split off last is printed: these are the candidates for KEEP.
// usage: rightend right_ends.txt ordinary_units.txt R.txt CUT MAXLEN MAXSTATES [KEEP.txt [CHECK.txt [path]]]
// CHECK.txt: shapes to look up in the result (rightrun.py writes those of the real run); those not found go to stderr
// path: stop at the first halt before any splitting off and print the shapes that lead to it (keeps every state in memory)
// build: g++ -O3 -march=native -fopenmp -o rightend rightend.cpp
#include "groupvisits.h"
static thread_local vector<u8> T;
static string show(string s){ for(char&x:s) x+=48; return s; }
static string cells(string s){ for(char&x:s) x-=48; return s; }
static Out visitEnd(const string&c,int idx){
  const int P=400,n=c.size(),Z=P+n+4000; T.assign(Z,0); for(int i=0;i<n;i++) T[P+i]=c[i]; for(int x=P-1;x>=0;x--) T[x]=1-T[x+1];
  int p=P-1,s=PS[idx],mn=P-1; for(int x=0;x<p;x++) T[x]^=1; long steps=0; Out o;       // the head has complemented what it passed
  while(true){ int b=T[p]; if(p<=mn-1&&((s==2&&b==1)||(s==1&&b==0))) break; int w=N_[s][b]; if(w<0){ o.kind=0; return o; }
    T[p]=W_[s][b]; mn=min(mn,p); p+=M_[s][b]; s=w; if(p<3||p>Z-3||++steps>20000000){ o.kind=2; return o; } }
  for(int x=0;x<=p;x++) T[x]^=1;
  int f=1,l=Z-1; while(T[f]!=T[f+1]) f++; while(l>0&&!T[l]) l--;
  o.kind=1; o.side=0; o.dx=(((f-P)%4)+4)%4; o.raw=string((char*)&T[f],(char*)&T[l]+1)+string(1,0); return o; }
int main(int c,char**v){
  if(c<7) return 1;
  const int CUT=atoi(v[4]); const size_t LM=atoi(v[5]),cap=atof(v[6]); string s; int sd;
  if(LM>400){ puts("MAXLEN at most 400"); return 1; }
  set<string> ord,keep; { ifstream g(v[2]); while(g>>s>>sd) if(sd==0) ord.insert(cells(s)); } if(c>7){ ifstream g(v[7]); while(g>>s) keep.insert(cells(s)); }
  vector<array<int,4>> R; { ifstream r(v[3]); int n; r>>n; R.resize(n); for(auto&a:R) for(int&x:a) r>>x; }
  struct St{ string c; short j; char q; uint32_t split; long par=-1; char by=0; long self=-1; }; vector<St> all; const bool PATH=c>9&&!strcmp(v[9],"path"); vector<string> split;      // split: the last shape after splitting off (0: none yet)
  struct H{ size_t operator()(const K&k)const{ return (size_t)(k>>64)^(size_t)k; } }; unordered_set<K,H> seen,shapes; map<string,uint32_t> sid; split.push_back("none"); map<string,long> shed;
  vector<St> cur; long halts=0,trouble=0,dropped=0; size_t longest=0; set<uint32_t> blame;
  auto add=[&](St&&x,vector<St>&to){ if(seen.insert(key(x.c,x.j*8+x.q)).second){ shapes.insert(key(x.c,0)); longest=max(longest,x.c.size()); if(PATH) all.push_back(x); to.push_back(move(x)); to.back().self=PATH?all.size()-1:-1; } };
  { ifstream f(v[1]); while(f>>s){ s=cells(s); while(s.size()&&!s.back()) s.pop_back(); s+=string(1,0); size_t i=0; while(i+1<s.size()&&s[i]!=s[i+1]) i++; add({s.substr(i),0,4,0},cur); } }
  auto report=[&](const St&x,int idx){
    #pragma omp critical
    { printf("halt: the head comes with phase %d to %s; before (last first), with the phase that made each shape:\n",idx,show(x.c).c_str()); long p=x.self; while(p>=0){ printf("  %s (%d)\n",show(all[p].c).c_str(),all[p].by); p=all[p].par; } fflush(stdout); _exit(0); } };
  int layer=0; for(;cur.size()&&seen.size()<=cap;layer++){ vector<St> nx; const size_t B=200000;
    for(size_t a=0;a<cur.size();a+=B){ size_t e=min(cur.size(),a+B); struct Re{ vector<St> out; vector<char> cut; vector<string> shed; int halts=0,trouble=0,dropped=0; }; vector<Re> res(e-a);
      #pragma omp parallel for schedule(dynamic,200)
      for(size_t i=a;i<e;i++){ const St&x=cur[i]; Re&r=res[i-a]; int h=1-x.c[0];
        for(int z=0;z<2;z++){ int idx=h?2*z:2*z+1,now=(idx+1)%4,j=0; if(x.q<4){ j=R[x.j][((now-x.q)%4+4)%4]; if(j<0) continue; }
          Out o=visitEnd(x.c,idx); if(o.kind==0){ r.halts++; if(PATH&&!x.split) report(x,idx); continue; } if(o.kind==2){ r.trouble++; continue; }
          string w=o.raw; int q=(now+o.dx)%4; bool cut=false,again=true;
          while(again){ again=false; for(size_t b=0;b<w.size();){ size_t y=b; while(y+1<w.size()&&w[y+1]!=w[y]) y++;
              if((int)(y-b+1)>=CUT&&(b==0||ord.count(w.substr(0,b+1)))&&!keep.count(w.substr(y))){ if(b) r.shed.push_back(w.substr(0,b+1)); w=w.substr(y); cut=again=true; q=4; j=0; break; }
              b=y+1; } }
          if(w.size()>LM){ r.dropped++; continue; } r.out.push_back({w,(short)j,(char)q,x.split,x.self,(char)idx}); r.cut.push_back(cut); } }
      for(size_t i=0;i<e-a;i++){ Re&r=res[i]; if(r.halts) blame.insert(cur[a+i].split); halts+=r.halts; trouble+=r.trouble; dropped+=r.dropped; for(auto&u:r.shed) shed[u]++;
        for(size_t k=0;k<r.out.size();k++){ St&u=r.out[k]; if(r.cut[k]){ auto it=sid.emplace(u.c,(uint32_t)split.size()); if(it.second) split.push_back(u.c); u.split=it.first->second; } add(move(u),nx); } } }
    cur.swap(nx); }
  printf("cut %d, length up to %zu: %s after %d visits, states %zu, shapes %zu, longest %zu, halts %ld, trouble %ld, too long to follow %ld\n",CUT,LM,cur.empty()?"closed":"NOT closed",layer,seen.size(),shapes.size(),longest,halts,trouble,dropped);
  if(c>8){ ifstream g(v[8]); int n=0,k=0; while(g>>s) if(s.size()<=LM){ n++; bool f=shapes.count(key(cells(s),0)); k+=f; if(!f) fprintf(stderr,"missing %s\n",s.c_str()); } printf("shapes to look up, within the length: %d, found %d\n",n,k); }
  printf("units that joined the row:"); for(auto&t:shed) printf(" %s(%ld)",show(t.first).c_str(),t.second); puts("");
  for(uint32_t b:blame) printf("halt after splitting off, shape %s\n",b?show(split[b]).c_str():"none"); }
