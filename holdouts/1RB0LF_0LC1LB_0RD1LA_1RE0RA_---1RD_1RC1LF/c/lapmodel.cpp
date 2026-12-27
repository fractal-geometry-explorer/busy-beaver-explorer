// Memoized (hashlife-style) exact simulation of the two-phase carry counter.
// s[0] is the bit next to the right end. Laps alternate A (op 0) and B (op 1).
// usage: hl Tfile unit totalbits w [stopAtLap]   (strings in s-form; first op A)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <unordered_map>
typedef unsigned __int128 u128x; typedef long long ll;
struct u128{ u128x hi,lo; u128():hi(0),lo(0){} u128(unsigned long long x):hi(0),lo(x){} u128(int x):hi(0),lo((unsigned long long)x){}
  u128& operator+=(const u128&o){ u128x l=lo+o.lo; hi+=o.hi+(l<lo); lo=l; return *this; } };
static inline u128 operator+(u128 a,const u128&b){ a+=b; return a; }
static inline u128 operator-(const u128&a,const u128&b){ u128 r; r.lo=a.lo-b.lo; r.hi=a.hi-b.hi-(a.lo<b.lo); return r; }
static inline bool operator<(const u128&a,const u128&b){ return a.hi<b.hi||(a.hi==b.hi&&a.lo<b.lo); }
static inline bool operator>=(const u128&a,const u128&b){ return !(a<b); }
std::string str(u128 x){ char b[80]; snprintf(b,80,"0x%016llx%016llx%016llx%016llx",(unsigned long long)(x.hi>>64),(unsigned long long)x.hi,(unsigned long long)(x.lo>>64),(unsigned long long)x.lo); return b; }
u128 parse(const char*c){ u128 x; if(c[0]=='0'&&c[1]=='x')c+=2; for(;*c;c++){ int d= *c<='9'? *c-'0' : (*c|32)-'a'+10; x.hi=(x.hi<<4)|(x.lo>>124); x.lo=(x.lo<<4)|(u128x)d; } return x; }
int w, J; std::vector<unsigned char> s; int Tlen; u128 now=0; int maxd; 
struct Res{ u128 dt; std::string pre; int mode; int op; };
std::vector<std::unordered_map<std::string,Res>> memo;
u128 limit; bool limited=false; bool hitlimit=false;
// scan block j. returns 0 = stopped, 1 = exit in seek mode, 2 = exit in toggle mode
inline int scan(int j,int mode,int op){ int lo=j*w, hi=lo+w; int i=lo; 
  for(;i<hi;i++){ int b=s[i];
    if(mode==1){ if(b==(op?0:1)) continue; mode=2; }
    else { s[i]=b^1; if(i>maxd){ maxd=i; if(i>=Tlen) printf("front %d at lap %s op %c\n",i,str(now+1).c_str(),op?'B':'A'); }
           if(op==0){ if(b==1) return 0; } else { if(b==0) return 0; } mode=1; } }
  return mode; }
// returns exit mode (1/2), sets op; or 0 if limit hit
int G(int j,int parity,int*opout){
  if(j<0){ *opout=parity; if(limited&&now>=limit){hitlimit=true;return 0;} return 1; }
  std::string key((char*)&s[0],(j+1)*w); key.push_back('0'+parity);
  auto it=memo[j].find(key);
  if(it!=memo[j].end()){ const Res&r=it->second; if(!limited|| now+r.dt<limit){ memcpy(&s[0],r.pre.data(),(j+1)*w); now+=r.dt; *opout=r.op; return r.mode; } }
  u128 t0=now; int md0=maxd;
  for(;;){ int op; int m=G(j-1,parity,&op); if(m==0) return 0;
    int r=scan(j,m,op);
    if(r){ if(it==memo[j].end()){ Res R; R.dt=now-t0; R.pre.assign((char*)&s[0],(j+1)*w); R.mode=r; R.op=op; memo[j][key]=R; } *opout=op; return r; }
    now+=u128(1); parity=op^1; }
}
int main(int c,char**v){ FILE*f=fopen(v[1],"r"); static char T0[1<<20]; int n=fread(T0,1,(1<<20)-1,f); while(n>0&&T0[n-1]<'0')n--; const char*u=v[2]; int ul=strlen(u); int total=atoi(v[3]); w=atoi(v[4]);
 if(c>5){ limited=true; limit=parse(v[5]); }
 J=(total+w-1)/w; s.assign(J*w,0); for(int i=0;i<J*w;i++) s[i]= i<n? T0[i]-'0' : u[(i-n)%ul]-'0'; Tlen=n; maxd=n-1; memo.resize(J);
 int op; int m=G(J-1,0,&op);
 if(m==0){ printf("STOPPED at lap %s (completed laps), next op %c\n",str(now).c_str(), (int)((now.lo)&1)?'B':'A'); }
 else printf("EXIT at lap %s op %c mode %d  (scan left the %d-bit window)\n",str(now+1).c_str(),op?'B':'A',m,J*w);
 size_t ms=0; for(auto&mm:memo)ms+=mm.size(); printf("memo %zu maxd %d\n",ms,maxd);
 for(int i=0;i<=maxd+12&&i<J*w;i++)putchar('0'+s[i]); putchar('\n'); return 0; }
