// The slow reference for parity_front.cpp: walks every level, no jumps.
//   parity_levels BITS LEVELS [PRINT_LAST [STEP]]    prints, for the last levels: offset, tokens used, parity, the tokens
// Front of 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD--- followed block by block (4 cells = 1 level), exact.
// Signal at a level: bits c_0 c_1 ...; token k is (cD dA if c_k), then eF eA.  A settled block is Z = 0001, S = 1011 or
// P = 1001 (= Z that still owes the letter e; it is sent at once).  It passes on c'_k = 1 + p0 + c_0 + ... + c_k mod 2
// (p0 = 1 for S).  A level is left as soon as its block looks settled; if the deeper side later gives an answer that a
// settled block does not expect, the level was left too early and is resumed (rollback).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
using namespace std; typedef uint64_t u64;
static const int W[6][2]={{1,0},{0,0},{1,1},{1,0},{0,1},{1,-1}},D[6][2]={{1,-1},{-1,1},{-1,-1},{1,1},{-1,-1},{1,0}},X[6][2]={{1,4},{2,5},{3,2},{0,3},{0,0},{3,0}};
struct F{vector<uint8_t> t;vector<uint32_t> hb;}; // cells from the bond leftwards; last 8 crossings of the bonds at 4, 8, ...
typedef vector<u64> E;struct S{F f;long off;int k,par;E eaten;};
static u64*s;static size_t n;static long steps=0;
static int enter(F&f,int q){int p=0;for(;;){if(p<0)return q;if(p+4>=(int)f.t.size()){f.t.resize(p+20,0);}if(f.hb.size()<f.t.size()/4+2)f.hb.resize(f.t.size()/4+2,0);
  steps++;int b=f.t[p];if(W[q][b]<0)return -1;int d=D[q][b],x=X[q][b];f.t[p]=W[q][b];int np=p-d,hi=np>p?np:p;if(hi>0&&!(hi&3)){uint32_t&h=f.hb[hi/4-1];h=h<<4|(x+1);}p=np;q=x;}}
static inline int bit(long i){return s[i>>6]>>(i&63)&1;}
static void fwd(long off,int p0){size_t w0=off>>6;s[w0]&=~0ull<<(off&63);u64 ca=(1^p0)?~0ull:0;
  for(size_t i=w0;i<n;i++){u64 x=s[i];x^=x<<1;x^=x<<2;x^=x<<4;x^=x<<8;x^=x<<16;x^=x<<32;x^=ca;if(i==w0)x&=~0ull<<(off&63);s[i]=x;ca=(x>>63)?~0ull:0;}}
static void bwd(long off,int p0){size_t w0=off>>6;u64 pr=0;for(size_t i=w0;i<n;i++){u64 x=s[i];s[i]=x^(x<<1|pr);pr=x>>63;}
  s[w0]&=~0ull<<(off&63);if(1^p0)s[w0]^=1ull<<(off&63);}
int main(int c,char**v){long need=atol(v[1]),maxlev=atol(v[2]),pr=c>3?atol(v[3]):0,step=c>4?atol(v[4]):100000;n=(need+63)/64+1;s=(u64*)malloc(n*8);for(size_t i=0;i<n;i++)s[i]=~0ull;
  const long KEEP=5000;vector<S> st;st.push_back({F{vector<uint8_t>(24,0),{}},0,0,0,E()});st[0].f.t[0]=1;
  long maxk=0,rb=0,maxback=0,top=0;size_t mt=0;bool resumed=false;int minf=0;long hk[70]={0};
  while(true){long m=st.size()-1;if(m>=maxlev)break;
    S cur=st.back();F deep;int res=0;bool feed=resumed;resumed=false;int until=cur.k+minf;minf=0;
    for(;;){
      if(feed){long i=cur.off+cur.k;if(i+64>=(long)n*64){printf("out of bits: level %ld used %ld rollbacks %ld\n",m,cur.off,rb);return 0;}
        int q[4]={2,3,4,4},e[4]={3,0,5,0};for(int a=bit(i)?0:2;a<4;a++){int r=enter(cur.f,q[a]);if(r<0){res=2;break;}if(r!=e[a]){res=3;break;}}
        if(res)break;cur.k++;if(cur.k>100000){printf("stuck level %ld\n",m);return 0;}}
      feed=true;if(cur.k<until)continue;auto&t=cur.f.t;int z=t[3]*8+t[2]*4+t[1]*2+t[0];if(cur.f.hb.empty())continue;uint32_t h=cur.f.hb[0];
      bool full=(h&0xffff)==0x5651||(h&0xffff)==0x3441,half=(h&0xfff)==0x156;
      if(((z==1||z==11)&&full)||(z==9&&half)){
        deep.t.assign(t.begin()+4,t.end());deep.hb.assign(cur.f.hb.begin()+1,cur.f.hb.end());
        while(deep.t.size()>12&&!deep.t.back())deep.t.pop_back();deep.t.resize(deep.t.size()+8,0);
        if(z==9){int r=enter(deep,4);if(r<0){res=2;break;}if(r!=0)continue;}
        cur.par=z==11;res=1;break;}}
    if(res==2){printf("HALT level %ld token %d offset %ld front %zu rollbacks %ld\n",m,cur.k,cur.off,cur.f.t.size(),rb);return 0;}
    if(res==3){if(m==0){puts("odd answer at level 0");return 0;}
      st.pop_back();rb++;resumed=true;minf=cur.k+1;S&p=st.back();if(p.f.t.empty()){puts("rollback too deep");return 0;}
      bwd(p.off+p.k,p.par);for(int j=0;j<p.k;j++){long i=p.off+j;s[i>>6]=(s[i>>6]&~(1ull<<(i&63)))|((p.eaten[j>>6]>>(j&63))&1)<<(i&63);}
      maxback=max(maxback,top-(long)st.size());continue;}
    cur.eaten.assign((cur.k+63)/64,0);for(int j=0;j<cur.k;j++)cur.eaten[j>>6]|=(u64)bit(cur.off+j)<<(j&63);maxk=max<long>(maxk,cur.k);
    fwd(cur.off+cur.k,cur.par);st.back()=cur;mt=max(mt,deep.t.size());long no=cur.off+cur.k;st.push_back({deep,no,0,0,E()});
    if(m>KEEP){vector<uint8_t>().swap(st[m-KEEP].f.t);vector<uint32_t>().swap(st[m-KEEP].f.hb);}
    if((long)st.size()>top){top=st.size();if(m%step==0&&m)fprintf(stderr,"level %ld used %ld maxk %ld rollbacks %ld deepest %ld front %zu steps %ld\n",m,cur.off,maxk,rb,maxback,mt,steps);}}
  printf("no halt to level %zu: used %ld (%.3f a level) maxk %ld rollbacks %ld deepest %ld longest front %zu steps %ld\n",st.size()-1,st.back().off,(double)st.back().off/(st.size()-1),maxk,rb,maxback,mt,steps);
  for(long m=max(0l,(long)st.size()-1-pr);m<(long)st.size()-1&&pr;m++){printf("%ld off %ld k %d p%d ",-3-4*m,st[m].off,st[m].k,st[m].par);for(int j=0;j<st[m].k;j++)printf("%s",st[m].eaten[j>>6]>>(j&63)&1?"10":"0");puts("");}
}
