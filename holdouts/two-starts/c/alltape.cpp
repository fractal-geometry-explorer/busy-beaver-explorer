// Which machines are one table with two starts, on EVERY tape (not only on the tapes of one run)?
//
//   alltape LIST STEPS OFF [PART PARTS]      LIST: one machine per line; STEPS: the longest detour looked at (16 is enough);
//                                            OFF: how far apart the two heads may stand (0 = same cell)
//
// For machines A, B (B also mirrored) and every pair of states (q1, q2): start both on the same unknown tape.  Cells are
// decided only when one of the heads reads them.  In every case the two must come to the same tape and head again within
// STEPS steps, or both halt.  The pairs of states they come back in are checked the same way until nothing new appears.
// A printed line is thus a closed relation: from related states A halts if and only if B does, for every tape.  States
// that are only passed through inside a detour need not be related to anything, and are missing from the list.
// Line: A B mir=0/1 size=(pairs) blank=(1: both start states are related) seed=... rel: (state of A, state of B, head offset) ...
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>
#include <set>
#include <map>
#include <algorithm>
#include <cstdlib>
using namespace std;
int K=16, OFF=2;
struct M{ int w[6][2],m[6][2],n[6][2]; string s; };
M parse(const string&s,bool mir){ M r; r.s=s; for(int q=0;q<6;q++)for(int b=0;b<2;b++){ const char*p=&s[7*q+3*b]; if(p[2]=='-'||p[0]=='-')r.n[q][b]=-1; else {r.w[q][b]=p[0]-'0'; r.m[q][b]=((p[1]=='R')!=mir)?1:-1; r.n[q][b]=p[2]-'A';} } return r; }
const int Z=64;
struct C{ signed char t[2*Z]; int p,q; bool h; };
typedef int P; // q1,q2,off
static P mk(int a,int b,int o){return (a*6+b)*16+o+8;}
const M*A,*B; 
struct Pt{ int p,q; vector<pair<int,int>> d; };
// histories as diff from the initial tape
struct H{ C c; vector<C> h; };
static bool same(const C&a,const C&b){ return memcmp(a.t,b.t,2*Z)==0; }
// unknown = 2
static bool rec(vector<C>&h1,vector<C>&h2,set<P>&out,int budget){
  // advance alternately
  while(true){
    C&a=h1.back(); C&b=h2.back();
    bool d1=a.h||(int)h1.size()>K, d2=b.h||(int)h2.size()>K;
    if(a.h&&b.h) return true;
    if(d1&&d2) return false;
    int who = d1?2: d2?1: (h1.size()<=h2.size()?1:2);
    vector<C>&hh= who==1?h1:h2; const M*m= who==1?A:B; C c=hh.back();
    int v=c.t[c.p];
    if(v==2){ if(--budget<0)return false; int pos=c.p; for(int x=0;x<2;x++){ vector<C>g1=h1,g2=h2; for(auto&z:g1)if(z.t[pos]==2)z.t[pos]=x; for(auto&z:g2)if(z.t[pos]==2)z.t[pos]=x; if(!rec(g1,g2,out,budget))return false; } return true; }
    if(m->n[c.q][v]<0){ c.h=true; hh.push_back(c); // halted: the other must halt
      continue; }
    c.t[c.p]=m->w[c.q][v]; c.p+=m->m[c.q][v]; c.q=m->n[c.q][v]; if(c.p<1||c.p>=2*Z-1)return false; hh.push_back(c);
    vector<C>&o= who==1?h2:h1;
    if(!hh.back().h) for(size_t i=1;i<o.size();i++) if(!o[i].h && abs(o[i].p-c.p)<=OFF && same(o[i],c)){
        const C&x= who==1?c:o[i]; const C&y= who==1?o[i]:c; out.insert(mk(x.q,y.q,y.p-x.p)); return true; }
  }
}
// note: a cell known on one side by reading but marked 2 on the other is updated on both, so tapes compare exactly
static map<P,pair<bool,set<P>>> cache;
static bool one(P p,set<P>&o){ auto it=cache.find(p); if(it!=cache.end()){ o=it->second.second; return it->second.first;} C c; memset(c.t,2,sizeof c.t); c.h=false; vector<C> h1{c},h2{c}; h1[0].p=Z; h1[0].q=p/16/6; h2[0].p=Z+p%16-8; h2[0].q=p/16%6; set<P> s; bool r=rec(h1,h2,s,12); cache[p]={r,s}; o=s; return r; }
static bool closure(P s,set<P>&S){ vector<P> st{s}; S={s}; while(!st.empty()){ P p=st.back(); st.pop_back(); set<P> o; if(!one(p,o))return false; for(P x:o)if(S.insert(x).second)st.push_back(x);} return true; }
int main(int c,char**v){ if(c>2)K=atoi(v[2]); if(c>3)OFF=atoi(v[3]); FILE*f=fopen(v[1],"r"); char b[99]; vector<string> L; while(fscanf(f,"%98s",b)==1)L.push_back(b);
 vector<M> X,Y; for(auto&s:L){X.push_back(parse(s,0));Y.push_back(parse(s,1));}
 int part=c>4?atoi(v[4]):0, np=c>5?atoi(v[5]):1;
 for(size_t i=part;i<L.size();i+=np)for(size_t j=i;j<L.size();j++)for(int mir=0;mir<2;mir++){ A=&X[i]; B=mir?&Y[j]:&X[j]; cache.clear(); set<P> best; P bs=0; bool blank=false;
   for(int q=0;q<6;q++)for(int r=0;r<6;r++)for(int o=-OFF;o<=OFF;o++){ if(i==j&&!mir&&q==r)continue; set<P> S; if(closure(mk(q,r,o),S)){ if(q==0&&r==0&&o==0)blank=true; if(S.size()>best.size()){best=S;bs=mk(q,r,o);} } }
   if(best.size()>=1){ printf("%s %s mir=%d size=%zu blank=%d seed=%c%c%d rel:",L[i].c_str(),L[j].c_str(),mir,best.size(),blank,'A'+bs/16/6,'A'+bs/16%6,bs%16-8); for(P p:best)printf(" %c%c%d",'A'+p/16/6,'A'+p/16%6,p%16-8); puts(""); fflush(stdout);} }
}
