// exactgame_any M NMAX Z MAXST [LEAST=1: the rest is blank instead of free] : K_n = crossing words of a right side whose first n cells are real tape cells and whose rest may answer anything (regular, exact, contains
// all words of real tapes). K_0 = everything, K_{n+1} = Phi(K_n). Minimal deterministic automata; for each n the edge game with Z exact cells is played.
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u64;static int W[6][2],D[6][2],N[6][2];typedef array<int,30> Row;/* x (0..5) * 5 + y (0..4) */
struct VH{size_t operator()(const vector<int>&v)const{u64 h=v.size();for(int x:v){h^=x+0x9E3779B97F4A7C15ULL+(h<<6)+(h>>2);h*=0xBF58476D1CE4E5B9ULL;}return h^h>>31;}};struct H1{size_t operator()(u64 h)const{h^=h>>31;h*=0x9E3779B97F4A7C15ULL;return h^h>>29;}};
static long nih=0;
static vector<Row> mini(const vector<Row>&d){int n=d.size();vector<int> cl(n,0);int k=1;while(true){unordered_map<vector<int>,int,VH> id;vector<int> c2(n);for(int i=0;i<n;i++){vector<int> r{cl[i]};for(int t:d[i])r.push_back(t<0?-1:cl[t]);c2[i]=id.insert({r,(int)id.size()}).first->second;}int k2=id.size();cl=c2;if(k2==k)break;k=k2;}
 // renumber so that the start state 0 stays 0
 vector<int> mp(k,-1);int nx=0;vector<int> rep;for(int i=0;i<n;i++)if(mp[cl[i]]<0){mp[cl[i]]=nx++;rep.push_back(i);}vector<Row> o(k);for(int a=0;a<k;a++)for(int j=0;j<30;j++){int t=d[rep[a]][j];o[a][j]=t<0?-1:mp[cl[t]];}return o;}
int main(int c,char**v){const char*m=v[1];for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=m+s*7+b*3;if(t[0]=='-'){N[s][b]=-1;continue;}W[s][b]=t[0]-'0';D[s][b]=t[1]=='R'?1:-1;N[s][b]=t[2]-'A';}
 int NM=atoi(v[2]),Z=atoi(v[3]);size_t MS=atof(v[4]);const int XS[4]={0,1,4,5};vector<Row> K(1);K[0].fill(-1);if(!getenv("LEAST"))for(int x:XS)for(int y=0;y<5;y++)K[0][x*5+y]=0;auto t0=time(0);
 string full="1101110110101110111011001011101101011101110110010111011010111011101100101110110101110111011001011101101011101110110010111011010111011";
 for(int n=0;;n++){
  // edge game
  if(Z>0){struct Cf{int z,q,par;signed char s,x,y;};vector<string> zs;unordered_map<string,int> zid;auto zi=[&](const string&t){auto it=zid.find(t);if(it!=zid.end())return it->second;int i=zs.size();zs.push_back(t);zid[t]=i;return i;};struct Mv{int k,z,s;};unordered_map<u64,Mv,H1> memo;
   auto run=[&](int z,int s,bool left)->Mv{u64 k=(u64)z*16+s*2+left;auto it=memo.find(k);if(it!=memo.end())return it->second;string t=zs[z];int p=left?-1:(int)t.size()-1;bool first=left;Mv r;for(long q=0;;q++){if(p<0){if(s==4&&!first){r={1,zi(t),4};break;}first=false;t="0"+t;p=0;if(t.size()>(size_t)Z+300||q>1000000){r={3,z,s};break;}}if(p==(int)t.size()){r={0,zi(t),s};break;}int b=t[p]-'0';if(N[s][b]<0){r={2,z,s};break;}t[p]='0'+W[s][b];p+=D[s][b];s=N[s][b];}return memo[k]=r;};
   vector<Cf> qq;unordered_set<u64,H1> sn;set<int> starts;deque<pair<int,int>> st;long nl=0;string ex;starts.insert(zi(full.substr(0,Z)));st.push_back({*starts.begin(),-1});size_t gi=0;bool lim=false;long ret=0;
   auto word=[&](int j){string w;while(j>=0&&qq[j].x){w=string()+(char)qq[j].x+(char)qq[j].y+w;j=qq[j].par;}return w;};
   auto arrive=[&](int z,int s,bool left,int q,int par,char x,char y){Mv r=run(z,s,left);if(r.k==0){u64 k=((u64)r.z<<32)|((u64)q<<3)|r.s;if(sn.insert(k).second)qq.push_back({r.z,q,par,(signed char)r.s,x,y});return;}if(r.k==1){ret++;int p=zi(zs[r.z].substr(0,Z));if(starts.insert(p).second)st.push_back({p,0});return;}nl++;string w=word(par)+x+y;if(ex.empty()||w.size()<ex.size())ex=w;};
   while(!st.empty()||gi<qq.size()){if(qq.size()>3e7){lim=true;break;}if(!st.empty()){auto a=st.front();st.pop_front();arrive(a.first,4,true,0,-1,0,0);continue;}int i=gi++;Cf g=qq[i];for(int y=0;y<5;y++){int q2=K[g.q][g.s*5+y];if(q2>=0)arrive(g.z,y,false,q2,i,'A'+g.s,'A'+y);}}
   printf("n=%d: %zu states; edge game Z=%d: %ld losing plays, %zu beginnings, %zu configurations%s  %s  (%lds)\n",n,K.size(),Z,nl,starts.size(),qq.size(),lim?" LIMIT":"",nl||lim?ex.substr(0,150).c_str():"safe",(long)(time(0)-t0));fflush(stdout);
   if(!nl&&!lim&&!getenv("LEAST")){if(c>5){ofstream o(v[5]);o<<K.size()<<"\n";for(size_t i=0;i<K.size();i++)for(int j=0;j<30;j++)if(K[i][j]>=0)o<<i<<" "<<(char)('A'+j/5)<<" "<<(char)('A'+j%5)<<" "<<K[i][j]<<"\n";}return 0;}}
  if(n==NM){if(getenv("OUT")){ofstream o(getenv("OUT"));o<<K.size()<<"\n";for(size_t i=0;i<K.size();i++)for(int j=0;j<30;j++)if(K[i][j]>=0)o<<i<<" "<<(char)('A'+j/5)<<" "<<(char)('A'+j%5)<<" "<<K[i][j]<<"\n";}break;}
  // Phi: outer state = set of (cell value, inner state); for a question x the cell runs, the inner side answers
  int k=K.size();unordered_map<vector<int>,int,VH> id;vector<vector<int>> S;auto get=[&](vector<int>&a){sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());auto it=id.find(a);if(it!=id.end())return it->second;int i=S.size();S.push_back(a);id[a]=i;return i;};
  // reach[(cc,i),x] -> list of (y,(cc',i'))
  vector<array<vector<pair<int,int>>,4>> R(2*k);vector<char> done(2*k,0);auto comp=[&](int a){if(done[a])return;done[a]=1;for(int xi=0;xi<4;xi++){set<array<int,3>> vis;vector<array<int,3>> stk{{a%2,XS[xi],a/2}};auto&out=R[a][xi];while(!stk.empty()){auto e=stk.back();stk.pop_back();if(!vis.insert(e).second)continue;int b=e[0],s=e[1];if(N[s][b]<0){nih++;continue;}int w=W[s][b],t=N[s][b];if(D[s][b]<0)out.push_back({t,e[2]*2+w});else for(int y=0;y<5;y++){int i2=K[e[2]][t*5+y];if(i2>=0)stk.push_back({w,y,i2});}}sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());}};
  vector<int> s0{0,1};get(s0);vector<Row> d;bool big=false;for(size_t i=0;i<S.size();i++){Row r;r.fill(-1);auto cur=S[i];for(int xi=0;xi<4;xi++){vector<int> o[5];for(int a:cur){comp(a);for(auto&e:R[a][xi])o[e.first].push_back(e.second);}for(int y=0;y<5;y++)if(o[y].size())r[XS[xi]*5+y]=get(o[y]);}d.push_back(r);if(S.size()>MS){big=true;break;}}
  if(big){printf("n=%d: more than %zu states before minimisation\n",n+1,MS);break;}
  K=mini(d);printf("   inner halts dropped: %ld\n",nih);nih=0;}
}
