// How much does the token machine of 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE repeat itself, i.e. can a run jump?
//   ./repeats phrases N [BURN]  LZ phrases of the first N branches after BURN stops (a phrase is the longest stretch seen
//                               before; it may overlap itself, so a loop of any count is one phrase). Counter = control.
//   ./repeats words N [BURN]    effective number of different branch words of length 2^j (sampled pairs that collide).
//                               A branch word fixes one symbolic rule, so this is the size a table of jumps would need.
//   ./repeats digits M [BURN]   stops until the head leaves M tokens a side, as one token grows by 4 (chains by 2).
// Rules as in hunt.c. BURN defaults to 2e9 stops from the blank tape. g++ -O2 -o repeats repeats.cpp
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
typedef long long ll; typedef unsigned long long u64;
struct Tok { bool D=true; ll c=3,g=-1; std::vector<ll> L,K,Z; };   // last entry = next to the head; g, Z = -1: blank
static ll pop(std::vector<ll>&v){ if(v.empty()) return 0; ll x=v.back(); v.pop_back(); return x; }
static void chain(Tok&x,ll k){
  if(x.g<0){ x.K.assign(1,k); x.Z.assign(1,-1); return; }
  if(x.g==2){ x.K.back()+=k; return; }
  x.K.push_back(k); x.Z.push_back(x.g-1);
}
// One stop. Returns the branch taken (0..7), or -1 at the halt.
static int step(Tok&x){
  if(x.D){ int b=(x.c&1?0:1)+(x.g==2?2:0);
    if(x.c&1){ chain(x,(x.c+1)/2); x.D=false; x.c=1; x.g=0; }
    else { chain(x,x.c/2); ll b2=pop(x.L),b3=pop(x.L); x.c=b3+3; x.g=b2+1; }
    return b; }
  ll k=pop(x.K),z=pop(x.Z);
  if(z==1||z==3) return -1;
  if(z){ x.L.push_back(x.c+1); if(z==2){ x.c=2*k-1; return 4; } x.D=true; x.c=2*k; x.g=z<0?-1:z-3; return z<0?6:5; }
  x.D=true;
  if(k==1){ x.K.back()+=(x.c-1)/2; ll b2=pop(x.L),b3=pop(x.L); x.c=b3+3; x.g=b2+1; return 7; }
  x.c+=4; if(x.K.back()>=2){ x.K.back()--; x.g=2*k-3; return 7; }
  pop(x.K); ll z2=pop(x.Z); x.g=z2<0?-1:2*k-4+z2; return z2?7:-1;
}
static void phrases(const char*name,const std::string&s){          // suffix automaton of the part read so far
  std::vector<std::array<int,8>> nx; std::vector<int> len,link;
  auto node=[&](int l){ std::array<int,8> e; e.fill(-1); nx.push_back(e); len.push_back(l); link.push_back(-1); return (int)len.size()-1; };
  node(0); int last=0,p=0,l=0; ll z=0; size_t mark=1<<12;
  for(size_t i=0;i<s.size();i++){ int ch=s[i];
    if(nx[p][ch]>=0){ p=nx[p][ch]; l++; } else { z++; p=0; l=0; }
    int cur=node(len[last]+1),q=last; while(q>=0&&nx[q][ch]<0){ nx[q][ch]=cur; q=link[q]; }
    if(q<0) link[cur]=0; else { int r=nx[q][ch]; if(len[r]==len[q]+1) link[cur]=r; else {
      int cl=node(len[q]+1); nx[cl]=nx[r]; link[cl]=link[r]; while(q>=0&&nx[q][ch]==r){ nx[q][ch]=cl; q=link[q]; } link[r]=link[cur]=cl; } }
    last=cur; while(p>0&&len[link[p]]>=l) p=link[p];
    if(i+1==mark){ printf("%s: %9zu branches, %6lld phrases, mean length %.0f\n",name,mark,z,(double)mark/z); mark*=4; } }
}
static void words(Tok&x,ll N){
  const int J=13; const size_t R=1<<13; u64 pw[J]; pw[0]=0x9E3779B97F4A7C15ULL; for(int j=1;j<J;j++) pw[j]=pw[j-1]*pw[j-1];
  std::vector<u64> ring(R,0),H[J]; std::vector<char> on(R,0); u64 h=0;
  for(ll n=0;n<N;n++){ ring[n&(R-1)]=h; on[n&(R-1)]=n%499==0;
    for(int j=0;j<J;j++){ ll s=n-(1LL<<j); if(s>=0&&on[s&(R-1)]) H[j].push_back(h-ring[s&(R-1)]*pw[j]); }
    int b=step(x); if(b<0){ printf("halt\n"); return; } u64 v=(b+1)*0xD6E8FEB86659FD93ULL; v^=v>>32; v*=0xD6E8FEB86659FD93ULL; v^=v>>32; h=h*pw[0]+v; }
  for(int j=0;j<J;j++){ auto&X=H[j]; std::sort(X.begin(),X.end()); double pr=0; for(size_t i=0,k;i<X.size();i=k){ for(k=i;k<X.size()&&X[k]==X[i];k++); pr+=(double)(k-i)*(k-i-1)/2; }
    printf("length %4d: %zu samples, %.0f equal pairs, effective number %.2g\n",1<<j,X.size(),pr,pr?(double)X.size()*X.size()/2/pr:INFINITY); }
}
static void digits(Tok&x,size_t m){
  for(int s=0;s<3;s++){ for(int i=0;i<200003;i++) step(x); if(x.L.size()<m||x.K.size()<m) continue;
    for(int side=0;side<3;side++) for(size_t d=1;d<=m;d+=2){ printf("start %d, %s %zu:",s,side==0?"block":side==1?"chain":"gap",d);
      for(int j=0;j<10;j++){ Tok w; w.D=x.D; w.c=x.c; w.g=x.g; w.L.assign(x.L.end()-m,x.L.end()); w.K.assign(x.K.end()-m,x.K.end()); w.Z.assign(x.Z.end()-m,x.Z.end());
        if(side==0) w.L[m-d]+=4*j; else if(side==1) w.K[m-d]+=2*j; else w.Z[m-d]+=4*j;
        ll n=0; while((w.D?(w.c&1||w.L.size()>=2)&&w.g>=0&&(w.g>2||!w.K.empty()):w.K.size()>=2)&&step(w)>=0) n++; printf(" %lld",n); } printf("\n"); } }
}
int main(int c,char**v){
  if(c<3){ fprintf(stderr,"usage: repeats phrases|words|digits N [BURN]\n"); return 1; }
  std::string mode=v[1]; ll N=(ll)atof(v[2]),burn=c>3?(ll)atof(v[3]):2000000000LL; Tok x; for(ll i=0;i<burn;i++) if(step(x)<0){ printf("halt at stop %lld\n",i); return 0; }
  if(mode=="phrases"){ std::string s; for(ll i=0;i<N;i++) s.push_back((char)step(x)); phrases("token machine",s); s.clear();
    for(ll i=1;(ll)s.size()<N;i++){ s.append(__builtin_ctzll(i),1); s.push_back(0); } phrases("binary counter",s); }
  else if(mode=="words") words(x,N); else digits(x,N);
}
