// Which holdouts are one table with two starts, although their tables differ in a few entries?
//
//   near screen LIST STEPS MINEQ T PERMILLE   all ordered pairs (M, N) of LIST, N under every renaming of its states and both
//                                            orientations, with at least MINEQ equal entries (12 = the same table, left out)
//   near pairs STEPS T < PAIRS                the pairs of a file, lines "M N RENAMING MIRROR"
//
// M runs from blank tape for STEPS steps. At every visit to an entry where the tables differ, N (renamed) is started in the
// configuration of M, and both run up to T steps. The visit fails when they never have the same tape, head and state again. `screen`
// prints the pairs with at most PERMILLE failures per 1000 visits. RENAMING: the i-th letter is the state of N for the i-th state of M.
// Tapes are compared by a 64-bit hash of the cells written since the visit. Everything here is an observation on a run, not a proof.
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef unsigned long long u64;
struct Tab{signed char w[12],d[12],n[12];}; // n=-1 halt
static Tab parse(const string&s){Tab t;for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*p=&s[i*7+3*b];int k=2*i+b;
 if(p[0]=='-'||p[2]=='-'||p[2]=='Z'){t.w[k]=0;t.d[k]=1;t.n[k]=-1;}else{t.w[k]=p[0]-'0';t.d[k]=p[1]=='R'?1:-1;t.n[k]=p[2]-'A';}}return t;}
static u64 Z(u64 x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
int T;long STEPS;
struct Res{long visits,fails;long first;long maxm,maxn;bool ran;};
static bool conv(const Tab&M,const Tab&N,vector<char>&tp,long pos,int st,int&mi,int&ni){
 // exact comparison: hash of cells changed (xor of Z(pos) when bit is 1 relative to start), state, pos
 static thread_local vector<u64> h;h.assign(T+1,0);int len=0;vector<pair<long,char>> und;
 {long p=pos;int s=st;u64 t=0;for(int i=1;i<=T;i++){int k=2*s+tp[p];if(M.n[k]<0||p<2||p+2>=(long)tp.size())break;und.push_back({p,tp[p]});if(tp[p]!=M.w[k])t^=Z(p);tp[p]=M.w[k];p+=M.d[k];s=M.n[k];h[i]=t^Z(-(p*8+s+1));len=i;}
 for(int i=und.size();i--;)tp[und[i].first]=und[i].second;und.clear();}
 long p=pos;int s=st;u64 t=0;bool ok=false;
 for(int j=1;j<=T&&!ok;j++){int k=2*s+tp[p];if(N.n[k]<0||p<2||p+2>=(long)tp.size())break;und.push_back({p,tp[p]});if(tp[p]!=N.w[k])t^=Z(p);tp[p]=N.w[k];p+=N.d[k];s=N.n[k];u64 g=t^Z(-(p*8+s+1));
  for(int i=1;i<=len;i++)if(h[i]==g){ok=true;mi=i;ni=j;break;}}
 for(int i=und.size();i--;)tp[und[i].first]=und[i].second;return ok;}
static Res test(const Tab&M,const Tab&N,int dif,int permille){Res r{0,0,-1,0,0,true};static thread_local vector<char> tp;tp.assign(200000,0);long p=100000;int s=0;
 for(long i=0;i<STEPS;i++){if(p<300||p>199700)break;int k=2*s+tp[p];if(M.n[k]<0)break;if(dif>>k&1){r.visits++;int a=0,b=0;if(!conv(M,N,tp,p,s,a,b)){r.fails++;if(r.first<0)r.first=i;if(r.visits>=30&&r.fails*1000>permille*r.visits)return r;if(r.fails>40&&r.fails*1000>permille*r.visits)return r;}else{r.maxm=max(r.maxm,(long)a);r.maxn=max(r.maxn,(long)b);}}
  tp[p]=M.w[k];p+=M.d[k];s=M.n[k];}
 return r;}
static int screen(int c,char**v){ifstream f(v[1]);STEPS=atof(v[2]);int mineq=atoi(v[3]);T=atoi(v[4]);int pm=atoi(v[5]);vector<string>names;string l;while(f>>l)if(l.size()==41)names.push_back(l);int n=names.size();vector<Tab>t;for(auto&x:names)t.push_back(parse(x));
 vector<array<int,6>>ps;array<int,6>a{0,1,2,3,4,5};do ps.push_back(a);while(next_permutation(a.begin(),a.end()));
 atomic<int>nx{0};mutex mu;atomic<long>cand{0};auto work=[&]{for(int i;(i=nx++)<n;)for(int j=0;j<n;j++)if(i!=j)for(auto&q:ps)for(int m=0;m<2;m++){
   // N pulled back to M's names: N'(s,b)= N(q[s],b) with next state q^-1
   int dif=0,cnt=0;const Tab&M=t[i],&N=t[j];int sg=m?-1:1;for(int k=0;k<12&&12-cnt>=mineq;k++){int kk=2*q[k/2]+(k&1);bool hm=M.n[k]<0,hn=N.n[kk]<0;bool same=hm&&hn||(!hm&&!hn&&M.w[k]==N.w[kk]&&M.d[k]==sg*N.d[kk]&&q[M.n[k]]==N.n[kk]);if(!same){dif|=1<<k;cnt++;}}
   if(12-cnt<mineq||!cnt)continue;cand++;Tab P;int inv[6];for(int s=0;s<6;s++)inv[q[s]]=s;for(int k=0;k<12;k++){int kk=2*q[k/2]+(k&1);P.w[k]=N.w[kk];P.d[k]=sg*N.d[kk];P.n[k]=N.n[kk]<0?-1:inv[(int)N.n[kk]];}
   Res r=test(M,P,dif,pm);if(r.fails*1000<=pm*r.visits||!r.visits){string qs;for(int s=0;s<6;s++)qs+=char('A'+q[s]);lock_guard<mutex>g(mu);printf("%s %s %s %d diff",names[i].c_str(),names[j].c_str(),qs.c_str(),m);for(int k=0;k<12;k++)if(dif>>k&1)printf(" %c%d",'A'+k/2,k&1);printf(" | visits %ld fails %ld first %ld max %ld %ld\n",r.visits,r.fails,r.first,r.maxm,r.maxn);}}};
 vector<thread>th;for(int i=0;i<4;i++)th.emplace_back(work);for(auto&x:th)x.join();fprintf(stderr,"machines %d candidates %ld\n",n,(long)cand);return 0;}
static int pairs(int c,char**v){STEPS=atof(v[2]);T=atoi(v[3]);string A,B,q0,m0;vector<array<string,4>>L;while(cin>>A>>B>>q0>>m0)L.push_back({A,B,q0,m0});atomic<int>nx{0};mutex mu;auto w=[&]{for(int i;(i=nx++)<(int)L.size();){Tab M=parse(L[i][0]),N=parse(L[i][1]),P;int m=L[i][3]=="1",sg=m?-1:1,q[6],inv[6];for(int s=0;s<6;s++){q[s]=L[i][2][s]-'A';inv[q[s]]=s;}
int dif=0;for(int k=0;k<12;k++){int kk=2*q[k/2]+(k&1);P.w[k]=N.w[kk];P.d[k]=sg*N.d[kk];P.n[k]=N.n[kk]<0?-1:inv[(int)N.n[kk]];bool h=M.n[k]<0,g=P.n[k]<0;if(!(h&&g)&&(h||g||M.w[k]!=P.w[k]||M.d[k]!=P.d[k]||M.n[k]!=P.n[k]))dif|=1<<k;}
Res r=test(M,P,dif,1000);lock_guard<mutex>g(mu);printf("%d %s %s %s %d visits %ld fails %ld first %ld max %ld %ld\n",i+1,L[i][0].c_str(),L[i][1].c_str(),L[i][2].c_str(),m,r.visits,r.fails,r.first,r.maxm,r.maxn);}};vector<thread>t;for(int i=0;i<4;i++)t.emplace_back(w);for(auto&x:t)x.join();return 0;}
int main(int c,char**v){if(c>1&&string(v[1])=="screen"&&c==7)return screen(c-1,v+1);if(c==4&&string(v[1])=="pairs")return pairs(c,v);
 fprintf(stderr,"usage: see the head of this file\n");return 2;}
