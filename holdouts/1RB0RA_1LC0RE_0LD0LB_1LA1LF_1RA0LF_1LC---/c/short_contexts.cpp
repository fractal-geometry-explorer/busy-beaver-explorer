//   g++ -O3 -std=c++17 -o short_contexts short_contexts.cpp && ./short_contexts SECONDS
// Real run from blank tape, trip by trip.  Before every trip each run of 8 to 63 cells is tested: the trip is run again
// with this run 400 cells longer.  If the outcome differs (lengths below 8 exactly, longer ones mod 4), the length
// mattered.  Then the 1, 2 and 3 runs on each side are noted: 1-7 a length, a-d a longer run with remainder 0-3, | the end
// of the tape, and as last sign the number of runs on the right if it is below 4.  Writes them to ctx1, ctx2, ctx3.
// With a second argument it only checks the neighbour rule: runs of 8 to 255 cells whose left neighbour is shorter than 8 or
// whose right neighbour has 2 cells are tested, and those that mattered (the rule is broken) are printed.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <random>
#include <unordered_map>
#include <ctime>
#include <algorithm>
using namespace std;enum{A,B,C,D,E,F};
struct R{int b;long n;};static vector<R> L,Q;static int h,st;
static void pL(int b,long n){if(!L.empty()){R&t=L.back();if((t.b^((t.n-1)&1))!=b){t.n+=n;return;}}else if(b==0){n--;b=1;if(!n)return;}L.push_back({b,n});}
static void pR(int b,long n){int e=b^((n-1)&1);if(!Q.empty()){R&t=Q.back();if(t.b!=e){t.b=b;t.n+=n;return;}}else if(e==0){n--;if(!n)return;}Q.push_back({b,n});}
static int oL(){if(L.empty())return 0;R&t=L.back();int e=t.b^((t.n-1)&1);if(--t.n==0)L.pop_back();return e;}
static int oR(){if(Q.empty())return 0;R&t=Q.back();int b=t.b;t.b^=1;if(--t.n==0)Q.pop_back();return b;}
static const char*M="1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---";
static bool step(){
  if(st==A&&!Q.empty()&&Q.back().b!=h&&Q.back().n>=4){R&r=Q.back();long k=r.n&~3L;r.n-=k;if(!r.n)Q.pop_back();pL(1-h,k);return true;}
  if(((st==B&&h==0)||(st==C&&h==1))&&!L.empty()){R&r=L.back();if((r.b^((r.n-1)&1))==1-h&&r.n>=2){long k=r.n&~1L;r.n-=k;if(!r.n)L.pop_back();pR(h,k);return true;}}
  const char*x=M+7*st+3*h;if(x[2]=='-')return false;int w=x[0]-'0';st=x[2]-'A';if(x[1]=='R'){pL(w,1);h=oR();}else{pR(w,1);h=oL();}return true;}
static void list(vector<long>&r){r.clear();if(Q.empty()){r.push_back(1);return;}int i=Q.size()-1;if(Q[i].b==1){r.push_back(Q[i].n+1);i--;}else r.push_back(1);for(;i>=0;i--)r.push_back(Q[i].n);}
static void build(const vector<long>&r){L.clear();Q.clear();st=A;h=0;int b=0;vector<R> t;for(size_t i=0;i<r.size();i++){long n=r[i];int s=b;if(i==0){n--;s=1;}if(n>0)t.push_back({s,n});b=b^((r[i]-1)&1);}for(int i=t.size();i--;)pR(t[i].b,t[i].n);}


#include <map>
#include <string>
int main(int c,char**v){double sec=atof(v[1]);bool NX=c>2;long tests=0;build({6});vector<long> r{6},o;clock_t t0=clock();long k=0;
  struct X{long first=0,n=0;};map<string,X> cx[4][2];long next=1000;
  auto let=[](long x){return x<8?(char)('0'+x):"abcd"[x&3];};
  long mxl=0,first0=0;map<long,long> ln;auto can=[&](const vector<long>&v){string z;for(long x:v)z+=let(x);return z;};
  auto save=[&](){return make_pair(L,Q);};auto load=[&](const pair<vector<R>,vector<R>>&p){L=p.first;Q=p.second;st=A;h=0;};auto rep=[&](){printf("%ld trips, %zu runs:",k,r.size());for(int w=1;w<4;w++)printf("  +-%d: end %zu inner %zu",w,cx[w][0].size(),cx[w][1].size());puts("");fflush(stdout);};
  for(;;k++){if(k%65536==0&&(clock()-t0)/1e6>sec)break;if(k==next){rep();next*=4;}bool ok;do ok=step();while(ok&&!(st==A&&L.empty()&&h==0));if(!ok){puts("HALT");return 1;}list(o);int n=o.size(),m=r.size();
    {vector<int> js;for(int j=0;j<m;j++)if(r[j]>=8&&r[j]<(NX?256:64)&&(!NX||j==0||r[j-1]<8||(j+1<m&&r[j+1]==2)))js.push_back(j);tests+=js.size();
      if(!js.empty()){auto sv=save();string co=can(o);for(int j:js){vector<long> x=r;x[j]+=400;build(x);bool ok2;do ok2=step();while(ok2&&!(st==A&&L.empty()&&h==0));vector<long> o2;string c2="HALT";if(ok2){list(o2);c2=can(o2);}
        if(c2!=co){if(NX){printf("rule broken in trip %ld, run %d:",k+1,j);for(long y:r)printf(" %ld",y);puts("");}mxl=max(mxl,r[j]);ln[r[j]]++;if(j==0)first0++;for(int w=1;w<4;w++){string z;for(int i=j-w;i<=j+w;i++)z+=i<0?'<':i>=m?'|':let(r[i]);bool in=m-1-j>=4;if(!in)z+=to_string(m-1-j);auto&y=cx[w][in][z];if(!y.n++)y.first=k;}}}load(sv);}}
    r=o;}
  rep();printf("%ld runs tested; ",tests);printf("lengths that mattered:");for(auto&x:ln)printf(" %ld:%ld",x.first,x.second);printf("; leftmost %ld\n",first0);for(int w=1;w<4;w++){FILE*f=fopen(("ctx"+to_string(w)).c_str(),"w");for(int in=0;in<2;in++)for(auto&x:cx[w][in])fprintf(f,"%s %d %ld %ld\n",x.first.c_str(),in,x.second.n,x.second.first);fclose(f);}for(int in=0;in<2;in++){printf("%s +-2:",in?"inner":"end");for(auto&x:cx[2][in])printf(" %s(%ld,%.0e)",x.first.c_str(),x.second.n,(double)x.second.first);puts("");}}
