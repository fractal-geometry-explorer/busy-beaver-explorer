// Run-length trip simulator for 1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC (see qsim.cpp for the cell version).
// R is a list of pairs (n,z): n ones then z zeros (the last z is INF).  A trip parses pairs from the left:
//   n even            -> stop: n += 3, z -= 1 (z = 0: merge with the next pair)
//   n odd, z == 1     -> stop: (n,1)(n',z') becomes (n,2)(1,1)(n'-1,z')   (n' = 1: (n,2)(1,1+z'))
//   n odd, z == 2     -> pass
//   n odd, z >= 3     -> stop: (n,z) becomes (n,2)(3,z-3)   (z = 3: (n,2)(3+n',z'))
// usage: qsim2 MAXVISITS MODE [LOGEVERY]   MODE 0 stats at powers of two, 1 hash of every visit tape, 2 front block of every visit,
//   9 CAP: one line per visit: visit, T, clean blocks, frontier pairs, reservoir pairs | frontier word (for frontier_shapes.py)
//   6 M SP RES SEED: start from a random clean queue instead of the real run (prints HALT, UNMODELLED, EVEN or OK)
//   4 one line per visit: visit, front block, clean blocks, pairs, reservoir pairs, stops even/101/z3 so far, end trips so far, ones
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <cstdint>
using namespace std;
typedef long long ll;
static const char*TM="1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC";
const ll INF=1LL<<50;
int W[6][2],Mv[6][2],S[6][2];
struct P{ll n,z;};
vector<P> Ls,Rs; ll k; unsigned long long visits=0,trips=0; unsigned __int128 steps=0; unsigned long long ltok=0; long long ADJ=0; 
unsigned long long cnt[4]; unsigned long long endt=0; // endt: trips that write on the blank end
static inline void trip(){
  for(;;){
    if(Rs.empty()) Rs.push_back({0,INF});
    P&a=Rs.back();
    if(!(a.n&1)){ steps+=8*(ltok+a.n/2)+2; a.n+=3; if(a.z>=INF)endt++; if(a.z<INF){a.z--; if(a.z==0){ P b=Rs[Rs.size()-2]; Rs.pop_back(); Rs.back().n=a.n+b.n; /* a invalid now */ Rs.back().n=Rs.back().n; }} cnt[0]++; break;}
    if(a.z==2){ltok+=(a.n-1)/2+1;Ls.push_back(a);Rs.pop_back();continue;}
    if(a.z==1){ steps+=8*(ltok+(a.n-1)/2)+8; P cur=a; Rs.pop_back(); P&nx=Rs.back();
      if(nx.n==1){ nx.z+=1; } else { nx.n-=1; Rs.push_back({1,1}); }
      Rs.push_back({cur.n,2}); cnt[1]++; break;}
    // z>=3
    { steps+=8*(ltok+(a.n-1)/2+1)+2; P cur=a; if(cur.z>=INF)endt++; Rs.pop_back();
      if(cur.z==3){ Rs.back().n+=3; } else Rs.push_back({3,cur.z>=INF?INF:cur.z-3});
      Rs.push_back({cur.n,2}); cnt[2]++; break;}
  }
  k-=2;trips++;
}
static vector<unsigned char> buf;
static inline void need(long p){
  while((long)buf.size()<=p+1){
    if(Rs.empty()){buf.push_back(0);continue;}
    P a=Rs.back();Rs.pop_back();
    for(ll i=0;i<a.n;i++)buf.push_back(1);
    ll z=a.z>=INF?4:a.z; for(ll i=0;i<z;i++)buf.push_back(0);
    if(a.z>=INF){ /* end of tape: remember nothing left */ }
  }}
int post_visit(){
  buf.clear(); buf.push_back(0);
  long p=0;int q=4,lastd=-1;unsigned long long st=0;
  for(;;){
    need(p);
    int b=buf[p];
    if(q==3&&b==1&&lastd==-1&&buf[p+1]==1&&st>0){
      for(long i=1;i<p;i++) if(buf[i]!=1) return 2;
      if(buf[0]!=0) return 2;
      k=p-1;
      // re-encode buf[p..] into pairs, pushed in reverse
      vector<P> tmp; long i=p; long e=buf.size();
      bool tail=Rs.empty();
      if(tail){ while(e>p&&buf[e-1]==0)e--; }
      while(i<e){ ll n=0,z=0; while(i<e&&buf[i]==1){n++;i++;} while(i<e&&buf[i]==0){z++;i++;}
        tmp.push_back({n,z});}
      if(tail){ if(tmp.empty())tmp.push_back({0,INF}); else tmp.back().z=INF; }
      else if(tmp.back().z==0){ // buffer ended inside a 1-run?  cannot happen: need() pushes whole pairs
        return 2; }
      for(size_t j=tmp.size();j-->0;)Rs.push_back(tmp[j]);
      return 0;}
    if(S[q][b]<0) return 1;
    buf[p]=W[q][b];lastd=Mv[q][b];p+=lastd;q=S[q][b];st++;steps++;
    if(p<0) return 2;
  }
}
uint64_t hashR(){uint64_t h=1469598103934665603ULL;
  for(size_t i=Rs.size();i-->0;){ P a=Rs[i];
    for(ll j=0;j<a.n;j++){h^=1;h*=1099511628211ULL;}
    if(a.z<INF) for(ll j=0;j<a.z;j++){h^=0;h*=1099511628211ULL;}}
  return h;}
int main(int c,char**v){
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*t=TM+7*q+3*b;
    if(t[0]=='-'){S[q][b]=-1;W[q][b]=1;Mv[q][b]=1;}else{W[q][b]=t[0]-'0';Mv[q][b]=t[1]=='R'?1:-1;S[q][b]=t[2]-'A';}}
  unsigned long long maxv=strtoull(v[1],0,10);int mode=atoi(v[2]);
  // start: visit 4 of the real run (step 178): 0 1^11 0^2 1^3
  if(mode==6){ // random clean queue: M blocks of weight about M (sizes 6(M-j)+1+2*rand(0..SP)), then RES reservoir units
    int M=atoi(v[3]),SP=atoi(v[4]),RES=atoi(v[5]); srand(atoi(v[6])); vector<P> L;
    for(int j=1;j<=M;j++){ ll n=6*(M-j)+1+2*(rand()%(SP+1)); L.push_back({n,2}); L.push_back({1,2}); }
    for(int r=0;r<RES;r++) L.push_back({3,2});
    L.push_back({3,INF});
    for(size_t i=L.size();i-->0;) Rs.push_back(L[i]);
    visits=0; steps=0; }
  else { Rs.push_back({3,INF});Rs.push_back({11,2}); visits=4; steps=178; } unsigned long long nextrep=8; ll minfront=INF; ll minsmall=INF;
  for(;;){
    while(!Ls.empty()){Rs.push_back(Ls.back());Ls.pop_back();} ltok=0;
    if(mode==1){printf("%llu %016llx\n",visits,(unsigned long long)hashR());}
    ll n1=Rs.back().n; if(n1<minfront)minfront=n1;
    if(mode==4){ size_t N=Rs.size(); long Lc=0; // per-visit log for level_law.py: clean prefix, reservoir, stop counts, ones
      while(2*Lc+1<(long)N){ P b=Rs[N-1-2*Lc], sp=Rs[N-2-2*Lc]; if((b.n&1)&&b.z==2&&sp.n==1&&sp.z==2)Lc++; else break; }
      long res=0; while(res<(long)N && Rs[res].n==3 && (Rs[res].z==2||Rs[res].z>=INF))res++;
      long ones=0; for(auto&a:Rs)ones+=a.n;
      printf("%llu %lld %ld %zu %ld %llu %llu %llu %llu %ld\n",visits,n1,Lc,N,res,cnt[0],cnt[1],cnt[2],endt,ones);}
    if(mode==9){ size_t N=Rs.size(); long Lc=0; // frontier word: the pairs between the clean prefix and the reservoir; sizes above CAP shown as O/E
      while(2*Lc+1<(long)N){ P b=Rs[N-1-2*Lc], sp=Rs[N-2-2*Lc]; if((b.n&1)&&b.z==2&&sp.n==1&&sp.z==2)Lc++; else break; }
      long res=0; while(res<(long)N && Rs[res].n==3 && (Rs[res].z==2||Rs[res].z>=INF))res++;
      long cap=atol(v[3]); printf("%llu %lld %ld %ld %ld |",visits,(n1+1)/2,Lc,(long)N-2*Lc-res,res);
      for(long i=(long)N-1-2*Lc;i>=res;i--){ P p=Rs[i]; if(p.n<=cap)printf(" %lld",p.n); else printf(" %c",(p.n&1)?'O':'E'); if(p.z>=INF)printf("$"); else if(p.z!=2)printf("_%lld",p.z);}
      printf("\n"); }
    if(mode==2) printf("%llu %lld %lld %zu %llu\n",visits,n1,Rs.back().z,Rs.size(),(unsigned long long)steps);
    if(mode==0&&visits==nextrep){ ll cells=0; for(auto&a:Rs)cells+=a.n+(a.z<INF?a.z:0);
       printf("steps %.6e visit %llu trips %llu cells %lld front %lld pairs %zu minfront %lld  stops even/101/z3 %llu %llu %llu\n",(double)steps,visits,trips,cells,n1,Rs.size(),minfront,cnt[0],cnt[1],cnt[2]);fflush(stdout);
       nextrep*=2;minfront=INF;}
    if(mode==6){ static ll mn=INF; if(n1<mn)mn=n1; if(visits>=maxv)printf("OK minfront %lld endfront %lld pairs %zu\n",mn,n1,Rs.size()); }
    if(visits>=maxv)break;
    int r=post_visit();
    if(r==1){printf("HALT after visit %llu\n",visits);return 0;}
    if(r==2){printf("UNMODELLED after visit %llu\n",visits);return 0;}
    if(k%2==0){printf("EVEN counter %lld after visit %llu\n",k,visits);return 0;}
    { ll T=(k+1)/2; size_t deep=0; size_t np=Rs.size(); ll firstTail=-1; ll t=0;
      while(k>=0){trip();t++; if(Ls.size()>deep)deep=Ls.size(); if(firstTail<0&&Ls.size()+12>=np)firstTail=t;}
      if(mode==3&&visits>=strtoull(v[3],0,10)){
        printf("v %llu front %lld trips %lld pairs %zu deepest %zu tailtrips %lld | tail:",visits,2*T-1,T,np,deep,firstTail<0?0:T-firstTail);
        vector<P> all; for(auto&a:Ls)all.push_back(a); for(size_t i=Rs.size();i-->0;)all.push_back(Rs[i]);
        size_t st=all.size()>14?all.size()-14:0; for(size_t i=st;i<all.size();i++){ if(i==Ls.size())printf(" ^"); if(all[i].z>=INF)printf(" %lld$",all[i].n); else if(all[i].z==2)printf(" %lld",all[i].n); else printf(" %lld_%lld",all[i].n,all[i].z);}
        printf("\n");}
    }
    visits++; steps++;
  }
  return 0;}
