// W_m streams as hash-consed trees: S_{m+1} = cell m applied to S_m (twice if its bit is not back).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <cmath>
using namespace std; typedef uint32_t u32; typedef uint64_t u64;
static inline int cellf(int &x,int e){ if(e==0)return 0; if(e==1){x^=1;return 0;} if(e==2) return x?3:1; int o=x?3:2; x^=1; return o; }
struct Tab{ vector<u32> lo,hi,meta; vector<u64> cnt; vector<u32> ht; u64 mask; u32 base;
  Tab(int lg,u32 b):base(b){ ht.assign(1ull<<lg,~0u); mask=(1ull<<lg)-1; }
  static u64 h(u32 a,u32 b){ u64 x=((u64)a<<32)|b; x*=0x9E3779B97F4A7C15ull; x^=x>>29; x*=0xBF58476D1CE4E5B9ull; x^=x>>32; return x;}
  u32 get(u32 a,u32 b,u32 m,u64 c){ u64 i=h(a,b)&mask; while(ht[i]!=~0u){u32 v=ht[i]; if(lo[v-base]==a&&hi[v-base]==b) return v; i=(i+1)&mask;}
    u32 id=base+lo.size(); lo.push_back(a);hi.push_back(b);meta.push_back(m);cnt.push_back(c); ht[i]=id; if(lo.size()*2>ht.size()){fprintf(stderr,"full\n");exit(3);} return id;}
};
Tab*S; u32 semp[1<<16];
int slev(u32 s){return s<64?0:S->meta[s-64];}
double scnt(u32 s){ if(s<64){int c=0; for(int i=0;i<3;i++) if((s>>(2*i))&3) c++; return c;} return (double)S->cnt[s-64]; }
bool sempty(u32 s){return s==semp[slev(s)];}
u32 sjoin(u32 a,u32 b){ int l=slev(a); if(a==semp[l]&&b==semp[l]) return semp[l+1]; double c=scnt(a)+scnt(b); return S->get(a,b,l+1,(u64)c);} // cnt may overflow: saturate
vector<u64> mk,mv; u64 mm,mc=0;
u64 Gc(int x,u32 s){ // returns (x'<<32)|o
  if(sempty(s)) return ((u64)x<<32)|s;
  if(s<64){ int o=0; for(int i=0;i<3;i++) o|=cellf(x,(s>>(2*i))&3)<<(2*i); return ((u64)x<<32)|o; }
  u64 key=((u64)s<<1)|x; u64 i=(key*0x9E3779B97F4A7C15ull>>20)&mm;
  while(mk[i]!=~0ull){ if(mk[i]==key) return mv[i]; i=(i+1)&mm; }
  u64 r1=Gc(x,S->lo[s-64]); u64 r2=Gc((int)(r1>>32),S->hi[s-64]);
  u64 r=(r2&0xffffffff00000000ull)|sjoin((u32)r1,(u32)r2);
  i=(key*0x9E3779B97F4A7C15ull>>20)&mm; while(mk[i]!=~0ull) i=(i+1)&mm; mk[i]=key; mv[i]=r; mc++; if(mc*10>(mm+1)*7){fprintf(stderr,"memo full\n");exit(3);} return r;
}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); unsigned long long t,n; long rl; fscanf(f,"%llu %llu %ld ",&t,&n,&rl);
  vector<int> Z; int ch; while((ch=fgetc(f))=='0'||ch=='1') Z.push_back(ch-'0');
  int M=atoi(argv[2]); int lg=argc>3?atoi(argv[3]):26; int every=argc>4?atoi(argv[4]):10;
  S=new Tab(lg,64); mk.assign(1ull<<lg,~0ull); mv.assign(1ull<<lg,0); mm=(1ull<<lg)-1;
  semp[0]=0; for(int l=1;l<(1<<16);l++) semp[l]=S->get(semp[l-1],semp[l-1],l,0);
  int p=n%3, code=0; for(int i=0;i<3;i++){int pat=((p+i)%3)!=2; code|=(pat?3:2)<<(2*i);} u32 s=code;
  int L=Z.size(); if(M>L) M=L;
  for(int m=0;m<M;m++){
    int x=Z[m]; u64 r=Gc(x,s); int x1=r>>32; u32 o=(u32)r;
    if(x1!=x){ u64 r2=Gc(x1,s); o=sjoin(o,(u32)r2); }
    s=o;
    if(m%every==0||m==M-1){ printf("m=%d level=%d events=%.4g nodes=%zu memo=%llu\n",m+1,slev(s),scnt(s),S->lo.size(),(unsigned long long)mc); fflush(stdout);}  
    if(sempty(s)){ printf("stream empty after cell %d\n",m); break; }
  }
}
