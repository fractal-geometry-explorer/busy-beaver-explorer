// zcps: NGramCPS for 1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA started at the carry entry
//   0^inf U D> R0 (1011110101)^n 1011110110 0^inf   with U arbitrary: every left NL-gram is seeded.
// usage: zcps NL NR [MAXCONF]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <unordered_set>
#include <unordered_map>
#include <deque>
using namespace std;
static const char*TM="1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA";
int Wr[6][2],Mv[6][2],Nx[6][2];
int NW[2]; uint64_t MASK[2];
unordered_set<uint64_t> G[2];                 // grams, bit 0 = nearest cell
unordered_map<uint64_t, vector<uint64_t>> waitK[2]; // key (NW-1 cells) -> configs waiting
unordered_set<uint64_t> seen; vector<uint64_t> XP,YP; long ntrip=0; int TRIP=1; deque<uint64_t> Q;
// config packing: q(3) a(1) L(NL) R(NR)
static inline uint64_t pack(int q,int a,uint64_t L,uint64_t R){return ((uint64_t)q)|((uint64_t)a<<3)|(L<<4)|(R<<(4+NW[0]));}
void push(uint64_t c){ if(seen.insert(c).second) Q.push_back(c); }
// a pending move: config c moved to side s needs gram with key k: we store (newq,newa,otherwin) encoded
struct Pend{int q,a; uint64_t other; int side;};
unordered_map<uint64_t, vector<Pend>> pend[2];
void addgram(int s,uint64_t g){
  if(!G[s].insert(g).second) return;
  uint64_t k=g & (MASK[s]>>1); // nearest NW-1 cells? no: key is the near NW-1 cells
  (void)k;
  uint64_t key=g & ((1ULL<<(NW[s]-1))-1);
  auto it=pend[s].find(key);
  if(it!=pend[s].end()) for(auto&p:it->second){ if(s==0) push(pack(p.q,p.a,g,p.other)); else push(pack(p.q,p.a,p.other,g)); }
}
int main(int argc,char**argv){
  if(getenv("TRIP")) TRIP=atoi(getenv("TRIP")); NW[0]=atoi(argv[1]); NW[1]=atoi(argv[2]); long maxc=argc>3?atol(argv[3]):200000000;
  for(int i=0;i<2;i++) MASK[i]=(NW[i]==64)?~0ULL:((1ULL<<NW[i])-1);
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=TM+7*s+3*b; if(t[2]=='-'){Nx[s][b]=-1;continue;} Wr[s][b]=t[0]-'0';Mv[s][b]=t[1]=='R'?1:-1;Nx[s][b]=t[2]-'A';}
  // left grams: all
  for(uint64_t g=0;g<=MASK[0];g++) G[0].insert(g);
  string R0="01011010101111011101111111111101111111111011010111101110110111101011011110101";
  vector<string> rights;
  for(int n=1;n<=NW[1]/10+3;n++){ string t=R0; for(int i=0;i<n;i++) t+="1011110101"; t+="1011110110"; t+=string(NW[1]+2,'0'); rights.push_back(t);}
  for(auto&t:rights){
    // head on t[0] in D; right side = t[1..]
    for(size_t i=1;i+NW[1]<=t.size();i++){ uint64_t g=0; for(int j=0;j<NW[1];j++) if(t[i+j]=='1') g|=1ULL<<j; G[1].insert(g);}
  }
  for(auto&t:rights){ uint64_t R=0; for(int j=0;j<NW[1];j++) if(t[1+j]=='1') R|=1ULL<<j;
    for(uint64_t L=0;L<=MASK[0];L++) push(pack(3,t[0]-'0',L,R)); }
  for(int n=0;n<=NW[1]/10+3;n++){
    string x; for(int i=0;i<=n;i++) x+="1011110101"; x+="1011110110"; x+=string(80,'0');
    string y="1"; for(int i=0;i<=n;i++) y+="1011011110"; y+="1011011110110"; y+=string(80,'0');
    uint64_t xp=0,yp=0; for(int j=0;j<NW[1]+1;j++){ if(x[j]=='1') xp|=1ULL<<j; if(y[j]=='1') yp|=1ULL<<j; }
    XP.push_back(xp); YP.push_back(yp);
    for(size_t i=1;i+NW[1]<=y.size();i++){ uint64_t g=0; for(int j=0;j<NW[1];j++) if(y[i+j]=='1') g|=1ULL<<j; G[1].insert(g);}
  }
  long n=0;
  while(!Q.empty()){
    uint64_t c=Q.front(); Q.pop_front(); n++;
    if((long)seen.size()>maxc){ printf("LIMIT configs %zu\n",seen.size()); return 3; }
    int q=c&7, a=(c>>3)&1; uint64_t L=(c>>4)&MASK[0], R=(c>>(4+NW[0]))&MASK[1];
    if(Nx[q][a]<0){ printf("trips %ld ",ntrip); printf("HALT reached: configs %zu grams L %zu R %zu; state %c read %d L(near first) ",seen.size(),G[0].size(),G[1].size(),'A'+q,a);
      for(int j=0;j<NW[0];j++) putchar('0'+((L>>j)&1)); printf(" R "); for(int j=0;j<NW[1];j++) putchar('0'+((R>>j)&1)); printf("\n"); return 1; }
    if(q==4 && TRIP){
      // trip trigger: L near cells 0,1,0 and head cell + R window is a prefix of an X-form tape
      uint64_t hr = (uint64_t)a | (R<<1); int len=NW[1]+1;
      bool lok = ((L&7)==2);
      bool xok=false;
      for(auto&xp:XP) if(((hr ^ xp) & ((len>=64)?~0ULL:((1ULL<<len)-1)))==0){xok=true;break;}
      if(lok && xok){
        ntrip++;
        uint64_t Lk = L>>3;  // NW0-3 known cells, need 3 far cells from grams (all grams present on left)
        for(uint64_t e=0;e<8;e++){ uint64_t nL = Lk | (e<<(NW[0]-3)); if(!G[0].count(nL)) continue;
          for(auto&yp:YP){ int na=yp&1; uint64_t nR=(yp>>1)&MASK[1]; push(pack(3,na,nL,nR)); } }
        continue;
      }
      if(xok && TRIP>1){ printf("E at body without 010: L "); for(int j=0;j<NW[0];j++) putchar('0'+((L>>j)&1)); printf("\n"); }
    }
    int w=Wr[q][a], nq=Nx[q][a];
    int s = Mv[q][a]>0 ? 1 : 0;   // side we move toward (pop from), other side gets pushed
    int o = 1-s;
    uint64_t win = s==1? R : L, oth = s==1? L : R;
    // push w onto other side
    uint64_t noth = ((oth<<1)|w) & MASK[o];
    addgram(o, noth);  // the new window is a gram of that side's tape
    int na = win & 1;
    uint64_t key = win>>1;  // NW-1 known cells
    pend[s][key].push_back({nq,na,noth,s});
    for(int x=0;x<2;x++){ uint64_t g = key | ((uint64_t)x<<(NW[s]-1)); if(G[s].count(g)){ if(s==0) push(pack(nq,na,g,noth)); else push(pack(nq,na,noth,g)); } }
  }
  printf("trips %ld\n",ntrip); printf("CLOSED configs %zu grams L %zu R %zu\n",seen.size(),G[0].size(),G[1].size());
  return 0;
}
