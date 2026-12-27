// Front of 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD--- followed block by block (4 cells = 1 level), exact.
// Signal at a level: bits c_0 c_1 ...; token k is (cD dA if c_k), then eF eA.  A settled block is Z = 0001, S = 1011 or
// P = 1001 (= Z that still owes the letter e; it is sent at once).  It passes on c'_k = 1 + p0 + c_0 + ... + c_k mod 2
// (p0 = 1 for S).  A level is left as soon as its block looks settled; if the deeper side later gives an answer that a
// settled block does not expect, the level was left too early and is resumed (rollback).
//
//   parity_front LEVELS [CPU_SECONDS [PRINT_EVERY [SAVE_FILE]]]     (at most CPU_SECONDS; resumes from SAVE_FILE)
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
// Batches: J = 2^14 levels are followed on a window of the signal; since one level divides by 1 + x modulo 2, J levels
// divide by 1 + x^J, so the rest of the signal is brought forward by  new(i) = old(i) + new(i - J).
#include <cstring>
#include <ctime>
// Save and load: the counters, the front and the part of the signal that is not used up yet.
struct H{long L0,off,rb,maxback,maxk,steps,mt,nt,nh,nw;};
static void save(const char*fn,H h,const F&f,const u64*w){char tmp[4096];snprintf(tmp,sizeof tmp,"%s.tmp",fn);FILE*o=fopen(tmp,"wb");
  bool ok=o&&fwrite(&h,sizeof h,1,o)==1&&fwrite(f.t.data(),1,h.nt,o)==(size_t)h.nt&&fwrite(f.hb.data(),4,h.nh,o)==(size_t)h.nh&&fwrite(w,8,h.nw,o)==(size_t)h.nw;
  if(o&&fclose(o))ok=false;if(!ok||rename(tmp,fn)){puts("cannot save");exit(2);}}
int main(int c,char**v){const long J=16384,G=3000,WN=(1<<17)/64,KEEP=G;long maxlev=atol(v[1]);double tl=c>2?atof(v[2]):1e9;long prt=c>3&&atol(v[3])?atol(v[3]):1000000;const char*ck=c>4?v[4]:0;
  size_t N=(size_t)(maxlev*1.96)/64+4*WN;vector<u64> g(N,~0ull);long base=0; // g holds the signal of level L0; word base/64 is the window start
  s=(u64*)malloc(WN*8);n=WN;long L0=0,off0=0;F f0{vector<uint8_t>(24,0),{}};f0.t[0]=1;
  long rb=0,maxback=0,maxk=0,lastp=0;size_t mt=0;time_t t0=time(0);double c0=clock();
  time_t ts=t0;if(FILE*o=ck?fopen(ck,"rb"):0){H h;bool ok=fread(&h,sizeof h,1,o)==1;f0.t.resize(h.nt);f0.hb.resize(h.nh);size_t w=h.off/64;ok=ok&&w+h.nw<=N;
    ok=ok&&fread(f0.t.data(),1,h.nt,o)==(size_t)h.nt&&fread(f0.hb.data(),4,h.nh,o)==(size_t)h.nh&&fread(&g[w],8,h.nw,o)==(size_t)h.nw;fclose(o);
    if(!ok||w+h.nw!=N){puts("save file does not fit this level limit");return 2;}
    L0=h.L0;off0=h.off;rb=h.rb;maxback=h.maxback;maxk=h.maxk;steps=h.steps;mt=h.mt;lastp=L0/prt;fprintf(stderr,"resumed at level %ld\n",L0);}
  auto keep=[&]{size_t w=off0/64;save(ck,{L0,off0,rb,maxback,maxk,steps,(long)mt,(long)f0.t.size(),(long)f0.hb.size(),(long)(N-w)},f0,&g[w]);ts=time(0);};
  while(L0<maxlev){
    base=off0/64;if(base+WN+J/64>=(long)N){puts("array too short");return 2;}
    memcpy(s,&g[base],WN*8);long ob=base*64;
    vector<S> st;st.push_back({f0,off0-ob,0,0,E()});F fs;long offs=0;vector<u64> ws(WN);
    long top=0;bool resumed=false;int minf=0;
    while(true){long m=st.size()-1;
      if(m==J&&!resumed){fs=st.back().f;offs=st.back().off;memcpy(ws.data(),s,WN*8);}
      if(m>=J+G)break;
      S cur=st.back();F deep;int res=0;bool feed=resumed;resumed=false;int until=cur.k+minf;minf=0;
      for(;;){
        if(feed){long i=cur.off+cur.k;if(i+J+64>=WN*64){printf("window too short at level %ld\n",L0+m);return 2;}
          int q[4]={2,3,4,4},e[4]={3,0,5,0};for(int a=bit(i)?0:2;a<4;a++){int r=enter(cur.f,q[a]);if(r<0){res=2;break;}if(r!=e[a]){res=3;break;}}
          if(res)break;cur.k++;}
        feed=true;if(cur.k<until)continue;auto&t=cur.f.t;int z=t[3]*8+t[2]*4+t[1]*2+t[0];if(cur.f.hb.empty())continue;uint32_t h=cur.f.hb[0];
        bool full=(h&0xffff)==0x5651||(h&0xffff)==0x3441,half=(h&0xfff)==0x156;
        if(((z==1||z==11)&&full)||(z==9&&half)){
          deep.t.assign(t.begin()+4,t.end());deep.hb.assign(cur.f.hb.begin()+1,cur.f.hb.end());
          while(deep.t.size()>12&&!deep.t.back())deep.t.pop_back();deep.t.resize(deep.t.size()+8,0);
          if(z==9){int r=enter(deep,4);if(r<0){res=2;break;}if(r!=0)continue;}
          cur.par=z==11;res=1;break;}}
      if(res==2){size_t w=cur.f.t.size();printf("HALT level %ld token %d offset %ld front %zu rollbacks %ld deepest %ld\nleft of the bond:",L0+m,cur.k,ob+cur.off,w,rb,maxback);for(int i=w-1;i>=0;i--)putchar('0'+cur.f.t[i]);puts("");
        
        return 0;}
      if(res==3){if(m==0){printf("odd answer goes back past level %ld from about %ld\n",L0,L0+top);return 2;}
        st.pop_back();rb++;resumed=true;minf=cur.k+1;S&p=st.back();if(p.f.t.empty()){puts("rollback too deep");return 2;}
        bwd(p.off+p.k,p.par);for(int j=0;j<p.k;j++){long i=p.off+j;s[i>>6]=(s[i>>6]&~(1ull<<(i&63)))|((p.eaten[j>>6]>>(j&63))&1)<<(i&63);}
        maxback=max(maxback,top-(long)st.size());continue;}
      cur.eaten.assign((cur.k+63)/64,0);for(int j=0;j<cur.k;j++)cur.eaten[j>>6]|=(u64)bit(cur.off+j)<<(j&63);maxk=max<long>(maxk,cur.k);
      fwd(cur.off+cur.k,cur.par);mt=max(mt,deep.t.size());long no=cur.off+cur.k;st.back()=move(cur);st.push_back({move(deep),no,0,0,E()});
      if(m>KEEP){vector<uint8_t>().swap(st[m-KEEP].f.t);vector<uint32_t>().swap(st[m-KEEP].f.hb);}
      top=max(top,(long)st.size());}
    // commit J levels
    long wo=offs/64,wv=wo+1+J/64+1; // words of the window that are taken from the direct calculation
    memcpy(&g[base+wo],&ws[wo],(wv-wo)*8);
    {u64*G0=g.data();const long d=J/64;for(size_t i=base+wv;i<N;i+=d){size_t e=min(N,i+d);for(size_t k=i;k<e;k++)G0[k]^=G0[k-d];}}
    L0+=J;off0=ob+offs;f0=fs;
    if(ck&&time(0)-ts>=240)keep();
    if(L0/prt!=lastp){lastp=L0/prt;fprintf(stderr,"level %ld used %ld maxk %ld rollbacks %ld deepest %ld front %zu steps %ld cpu %.0f s\n",L0,off0,maxk,rb,maxback,mt,steps,(clock()-c0)/CLOCKS_PER_SEC);if((clock()-c0)/CLOCKS_PER_SEC>tl)break;}
  }
  if(ck)keep();
  u64 hsh=0;for(int i=0;i<64;i++){long j=off0+i;hsh|=(g[j>>6]>>(j&63)&1)<<i;}
  printf("no halt to level %ld: used %ld (%.4f a level) maxk %ld rollbacks %ld deepest %ld front %zu steps %ld next bits %016lx front crc ",L0,off0,(double)off0/L0,maxk,rb,maxback,mt,steps,hsh);
  for(auto x:f0.t)putchar('0'+x);puts("");
}
