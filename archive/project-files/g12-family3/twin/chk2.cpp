// Closure checker, two visit kinds (B=1, A=0). Input chk_in.txt from dump9.py, names chk_names.txt.
#include <bits/stdc++.h>
using namespace std;
int n; vector<array<int,2>> D; vector<char> acc, dead_;
struct Node{ char t; int a,b,kind; string cells; };
vector<Node> nodes; int rootK[2];
vector<vector<char>> notinc; vector<char> clm[2]; vector<vector<int>> succ[2]; size_t clsize[2];
vector<pair<int,string>> comp; vector<string> sp,spn;
inline long long key(int a,int b){ return (long long)a*n+b; }
int dl(int q,const string&s){ for(char c:s) q=D[q][c-'0']; return q; }
string nm(int x){ return to_string(x)+"<"+spn[x]+":"+sp[x]+">"; }
bool go(int k,int x,int p,unordered_map<long long,char>&memo){
  if(dead_[x]) return true; long long kk=(long long)k*n+x; auto it=memo.find(kk); if(it!=memo.end()) return it->second;
  const Node&nd=nodes[k]; bool r;
  if(nd.t=='R') r=go(nd.a,D[x][0],p,memo)&&go(nd.b,D[x][1],p,memo);
  else if(nd.t=='C'){ r=false; for(int y:succ[nd.kind][x]) if(clm[nd.kind][key(x,y)]&&go(nd.a,y,p,memo)){ r=true; break; } }
  else if(nd.t=='B') r=false;
  else r=!notinc[x][dl(p,nd.cells)];
  memo[kk]=r; return r; }
bool okpair(int kd,int q,int p){ if(dead_[q]) return true; unordered_map<long long,char> memo; return go(rootK[kd],q,p,memo); }
string why(int k,int x,int p,string path,int depth){
  if(dead_[x]) return ""; const Node&nd=nodes[k];
  if(nd.t=='R'){ string a=why(nd.a,D[x][0],p,path+"0",depth); if(a.size()) return a; return why(nd.b,D[x][1],p,path+"1",depth); }
  if(nd.t=='C'){ string det; for(int y:succ[nd.kind][x]) if(clm[nd.kind][key(x,y)]){ string w=why(nd.a,y,p,path+(nd.kind?"[B]":"[A]"),depth); if(w.empty()) return ""; if(depth&&det.size()<3000) det+="\n      [y="+nm(y)+"] "+w; }
    return string("no target for call ")+(nd.kind?"B":"A")+" at "+path+" on "+nm(x)+det; }
  if(nd.t=='B') return "bad at "+path+" "+nm(x);
  int t=dl(p,nd.cells); if(notinc[x][t]) return "exit at "+path+" out "+nd.cells+" have "+nm(x)+" need "+nm(t); return ""; }
int main(int argc,char**argv){
  ifstream f("chk_in.txt"); f>>n; D.resize(n); for(int i=0;i<n;i++) f>>D[i][0]>>D[i][1];
  acc.resize(n); for(int i=0;i<n;i++){int a;f>>a;acc[i]=a;}
  int nn; f>>nn>>rootK[1]>>rootK[0]; nodes.resize(nn);
  for(int i=0;i<nn;i++){ string t; f>>t; nodes[i].t=t[0]; if(t=="R") f>>nodes[i].a>>nodes[i].b; else if(t=="C") f>>nodes[i].a>>nodes[i].kind; else if(t=="E"){ f>>nodes[i].cells; if(nodes[i].cells=="-") nodes[i].cells=""; } }
  { ifstream g("chk_names.txt"); int o,l; string rest; while(g>>o>>l){ getline(g,rest); comp.push_back({o,rest}); } }
  dead_.assign(n,1); { vector<vector<int>> rev(n); for(int i=0;i<n;i++) for(int c=0;c<2;c++) rev[D[i][c]].push_back(i);
    deque<int> q; for(int i=0;i<n;i++) if(acc[i]){ dead_[i]=0; q.push_back(i);} while(!q.empty()){ int x=q.front(); q.pop_front(); for(int y:rev[x]) if(dead_[y]){dead_[y]=0;q.push_back(y);} } }
  notinc.assign(n,vector<char>(n,0)); { vector<array<vector<int>,2>> rev(n); for(int i=0;i<n;i++) for(int c=0;c<2;c++) rev[D[i][c]][c].push_back(i);
    deque<pair<int,int>> q; for(int a=0;a<n;a++) if(acc[a]) for(int b=0;b<n;b++) if(!acc[b]){ notinc[a][b]=1; q.push_back({a,b}); }
    while(!q.empty()){ auto [a,b]=q.front(); q.pop_front(); for(int c=0;c<2;c++) for(int x:rev[a][c]) for(int y:rev[b][c]) if(!notinc[x][y]){ notinc[x][y]=1; q.push_back({x,y}); } } }
  sp.assign(n,"~"); spn.assign(n,"?"); { deque<int> q; for(auto&c:comp){ if(sp[c.first]=="~"){ sp[c.first]=""; spn[c.first]=c.second; q.push_back(c.first);} } while(!q.empty()){ int x=q.front(); q.pop_front(); for(int b=0;b<2;b++){ int y=D[x][b]; if(sp[y]=="~"){ sp[y]=sp[x]+char('0'+b); spn[y]=spn[x]; q.push_back(y);} } } }
  for(int k=0;k<2;k++){ clm[k].assign((size_t)n*n,0); succ[k].assign(n,{}); clsize[k]=0;
    for(int x=0;x<n;x++) if(!dead_[x]) for(int y=0;y<n;y++) if(!dead_[y]){ clm[k][key(x,y)]=1; succ[k][x].push_back(y); clsize[k]++; } }
  int rnd=0; bool ch=true; int W=getenv("WATCH")?atoi(getenv("WATCH")):-1; int WR=getenv("WROUND")?atoi(getenv("WROUND")):0;
  while(ch){ ch=false; vector<pair<int,long long>> rem;
    for(int k=0;k<2;k++) for(int x=0;x<n;x++) for(int y:succ[k][x]) if(clm[k][key(x,y)]&&!okpair(k,x,y)) rem.push_back({k,key(x,y)});
    if(W>=0&&rnd==WR) for(auto&[k,kk]:rem){ int x=kk/n,y=kk%n; if(y==W) printf("round %d remove %s(%s,%s): %s\n",rnd,k?"B":"A",nm(x).c_str(),nm(y).c_str(),why(rootK[k],x,y,"",getenv("DEEP")?1:0).c_str()); }
    if(getenv("WX")){int X=atoi(getenv("WX")); int K=getenv("WK")?atoi(getenv("WK")):1; int c=0; for(int y:succ[K][X]) if(clm[K][key(X,y)]) c++; int r=0; for(auto&[k,kk]:rem) if(k==K&&kk/n==X) r++; fprintf(stderr,"  x=%d live %d removing %d\n",X,c,r); if(r==c&&c>0){ for(auto&[k,kk]:rem) if(k==K&&kk/n==X){ printf("last removal %s(%s,%s): %s\n",K?"B":"A",nm(X).c_str(),nm(kk%n).c_str(),why(rootK[K],X,kk%n,"",1).c_str()); break;} } }
    for(auto&[k,kk]:rem){ clm[k][kk]=0; clsize[k]--; }
    for(int k=0;k<2;k++) for(int x=0;x<n;x++){ vector<int> v; for(int y:succ[k][x]) if(clm[k][key(x,y)]) v.push_back(y); succ[k][x]=v; }
    if(!rem.empty()) ch=true; fprintf(stderr,"round %d removed %zu\n",rnd++,rem.size()); }
  set<int> Top; for(int i=0;i<n;i++) if(!dead_[i]) Top.insert(i);
  ch=true; while(ch){ ch=false; for(auto it=Top.begin();it!=Top.end();){ int q=*it; bool ok=false; for(int t:Top) if(clm[1][key(q,D[t][0])]){ok=true;break;} if(!ok){ it=Top.erase(it); ch=true;} else ++it; } }
  printf("ClB %zu ClA %zu Top %zu contains0 %d\n",clsize[1],clsize[0],Top.size(),(int)Top.count(0));
  for(int k=0;k<2;k++) for(auto&a:comp) for(auto&b:comp) if(clm[k][key(a.first,b.first)]) printf("CL%s %s -> %s\n",k?"B":"A",a.second.c_str(),b.second.c_str());
  if(argc==2){ printf("why top %s\n",why(rootK[1],0,D[0][0],"",1).c_str()); }
  if(argc>3){ int k=atoi(argv[1]),q=atoi(argv[2]),p=atoi(argv[3]); printf("why %s\n",why(rootK[k],q,p,"",1).c_str()); }
}
