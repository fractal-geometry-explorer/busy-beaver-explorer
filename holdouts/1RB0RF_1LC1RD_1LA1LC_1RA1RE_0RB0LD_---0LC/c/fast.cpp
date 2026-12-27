// Fast exact run of the three-cell map (lean/Three.lean) for 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC and, with table F, for
// 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC and the two machines that share its table.  Trusted C++; 1 to 7*10^10 machine steps a second.
// Table G started in C is 1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA (mirrored, states renamed).
//   g++ -O3 -march=native -std=c++17 -o fast fast.cpp
//   ./fast TABLE START TARGET [SECONDS]     TABLE G or F; START A, C or D (G: A or C), or R1, R2, ... for a made-up tape
//                                           (state D after 11, then a gap and 60 random frames; steps counted from 0); stops at TARGET steps or at a halt
// Left of the head the tape is 11 and then cell triples, one bit each: 111 is 0 and 101 is 1 (orbit_shape in lean/Three.lean).  Right of the
// head it is a bit string.  A table does all moves inside a window of 10 triples on the left and 6 on the right; stretches that repeat every
// three triples are kept as a count and crossed at once; every other move is done one at a time by slowop, which also reports the risky moves
// (cells 110 or 100 before a blank with more than a single 1 left of the head, 011 on a run of three ones).
// Under tools/longrun it keeps its state in $LR_CKPT/state.bin.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <chrono>
#include <vector>
#include <algorithm>
#include <string>
#include <unistd.h>
#include <immintrin.h>
using namespace std;
typedef uint64_t u;
#ifndef LA
#define LA 10
#endif
#ifndef RB
#define RB 6
#endif
#ifndef SW
#define SW 12
#endif
static const int RC=3*RB;
static bool G=true;
struct E{ u r; uint32_t l; uint16_t steps; uint8_t nl,nr; };   // nl==0: no jump
static vector<E> T; static uint16_t cls[1<<RC]; static int ncls;
static uint8_t *RA,*LAr; static u pR,pL,baseL; 
static inline u ld(const uint8_t*a,u p){u w;memcpy(&w,a+(p>>3),8);return w>>(p&7);}
static inline void st(uint8_t*a,u p,u bits,int n){u w;memcpy(&w,a+(p>>3),8);int s=p&7;u m=((1ull<<n)-1)<<s;w=(w&~m)|(bits<<s);memcpy(a+(p>>3),&w,8);}
// build one entry; left bit 1 = B (101), 0 = C (111), low bit nearest the head
static uint32_t rv(uint32_t x,int n){uint32_t y=0;for(int i=0;i<n;i++)y|=((x>>i)&1)<<(n-1-i);return y;}
static E build(uint32_t l0,uint32_t r){ uint32_t l=rv(l0,LA);
  unsigned __int128 R=r; int nr=RC; u L=l; int nl=LA; u steps=0; bool any=false;
  for(int it=0;it<400;it++){
    if(nr<3)break; int q=(int)(R&7); // low bit = nearest cell
    if(q==0){ // 000
      if(!L)break; int n=__builtin_ctzll(L); u L1=L>>(n+1); if(!L1)break; int m=__builtin_ctzll(L1);
      if(n+1+m+1>nl)break; int k=3*m+2,ll=3*n+1; if(nr-3+k+ll+3>50)break;
      L=(L1>>(m+1))<<1; nl=nl-(n+1+m+1)+1; R>>=3; nr-=3;
      R=(R<<(ll+3))|((((unsigned __int128)1)<<(ll+3))-1); nr+=ll+3; R<<=k; nr+=k; steps+=3*k+ll+8;
    } else if(q==4){ if(nl>=30)break; L<<=1;nl++;R>>=3;nr-=3;steps+=3; }        // 001 -> C
    else if(q==7){ if(nl>=30)break; L=L<<1|1;nl++;R>>=3;nr-=3;steps+=G?5:3; }  // 111 -> B
    else break;
    any=true;
  }
  E e; if(!any||nl==0){e.nl=0;e.nr=0;e.l=0;e.r=0;e.steps=0;return e;} e.r=(u)R;e.l=rv((uint32_t)L,nl);e.steps=steps;e.nl=nl;e.nr=nr;return e;
}
static void init(){
  ncls=1; vector<uint32_t> w(1,0);
  for(uint32_t r=0;r<(1u<<RC);r++){ bool ok=true; int i=0; for(;i<RB;i++){int q=(r>>(3*i))&7; if(q!=0&&q!=4&&q!=7){ok=false;break;} } 
    // allow words whose first two triples are in the grid
    if(ok){ for(int j=0;j+1<RB;j++){int q=(r>>(3*j))&7,q2=(r>>(3*j+3))&7; if(q==4&&q2!=7)ok=false;} }
    if(ok){cls[r]=ncls++;w.push_back(r);} else cls[r]=0; }
  T.assign((u)ncls<<LA,E{0,0,0,0,0});
  for(int c=1;c<ncls;c++)for(uint32_t l=0;l<(1u<<LA);l++)T[((u)c<<LA)+l]=build(l,w[c]);
}
static u steps_; static string events; static void ev(const char*w,u l,u r,u t){ char b[160]; snprintf(b,160,"risky %s: %llu ones left of the head, %llu runs beyond them, step %llu\n",w,(unsigned long long)l,(unsigned long long)r,(unsigned long long)t); fputs(b,stdout); fflush(stdout); events+=b; }
static u single1=0,risky=0,slow=0,look=0;
static void pushR(int bit,u n){ while(n){int c=n>48?48:(int)n; pR-=c; st(RA,pR,bit?((1ull<<c)-1):0,c); n-=c;} }
// Repeats: at array position p a stretch of E units is left out.  Right: a unit is 72 cells, the 9-bit word pat eight times.  Left: a unit is
// 24 triples, the 3-bit word pat eight times.  The last entry is the one nearest the head.
static u blk=0;
struct Rep{ u p,E; uint32_t pat; };
static vector<Rep> repR,repL; static u stop=~0ull; static const u FAR=1ull<<30; static u trigR=~0ull,trigL=0;
static void trig(){ trigR=repR.empty()?~0ull:repR.back().p-128; trigL=repL.empty()?0:repL.back().p+64; }
static inline uint32_t rot9(uint32_t q,u d){ d%=9; return ((q>>d)|(q<<(9-d)))&511; }   // bit j of the result is bit (j+d) mod 9 of q
static inline uint32_t rot3(uint32_t q,u d){ d%=3; return ((q>>d)|(q<<(3-d)))&7; }
static bool lit(const uint8_t*a,u p,u n,uint32_t pat,int per){ // are the n bits from p on the word pat over and over?
  u w=0; for(int i=0;i<45;i+=per)w|=(u)pat<<i; for(;n>=45;n-=45,p+=45)if((ld(a,p)^w)&((1ull<<45)-1))return false; return !((ld(a,p)^w)&((1ull<<n)-1)); }
static void fill(uint8_t*a,u p,u n,uint32_t pat,int per){ u w=0; for(int i=0;i<45;i+=per)w|=(u)pat<<i; for(;n>=45;n-=45,p+=45)st(a,p,w,45); if(n)st(a,p,w&((1ull<<n)-1),(int)n); }
static void copybits(uint8_t*a,u from,u to,u n){ // short stretches only
  static uint8_t b[256]; for(u i=0;i<n;i++)b[i]=(a[(from+i)>>3]>>((from+i)&7))&1; for(u i=0;i<n;i++)st(a,to+i,b[i],1); }
static void putR(u E,uint32_t pat){ // E units in front of everything on the right
  if(!repR.empty()){ Rep&o=repR.back(); u g=o.p-pR; if(g<(1u<<16)&&o.pat==rot9(pat,g)&&lit(RA,pR,g,pat,9)){ o.E+=E+g/72; pR+=g/72*72; trig(); return; } }
  repR.push_back({pR,E,pat}); trig(); }
static void putL(u E,uint32_t pat){ // E units on top of the left stack
  if(!repL.empty()){ Rep&o=repL.back(); u g=pL-o.p; if(g<(1u<<16)&&pat==rot3(o.pat,g)&&lit(LAr,o.p,g,o.pat,3)){ o.E+=E+g/24; pL-=g/24*24; trig(); return; } }
  repL.push_back({pL,E,pat}); trig(); }
static void writeoutL(){ Rep&o=repL.back(); u m=o.E<64?o.E:64,d=pL-o.p; if(d>200){fprintf(stderr,"writeoutL\n");exit(1);} copybits(LAr,o.p,o.p+24*m,d); fill(LAr,o.p,24*m,o.pat,3); pL+=24*m; o.E-=m; if(!o.E)repL.pop_back(); trig(); }
static void writeoutR(){ Rep&o=repR.back(); u m=o.E<64?o.E:64,d=o.p-pR; if(d>200){fprintf(stderr,"writeoutR\n");exit(1);} copybits(RA,pR,pR-72*m,d); fill(RA,o.p-72*m,72*m,o.pat,9); o.p-=0; pR-=72*m; o.E-=m;
  if(!o.E)repR.pop_back(); trig(); }
static void nearR(){ // a repeat on the right is near the head: sweep it at once or write a part of it out
  Rep o=repR.back(); u d=o.p-pR; uint32_t q=rot9(o.pat,9-d%9); bool ok=lit(RA,pR,d,q,9); for(int i=0;i<9;i+=3){int t=(q>>i)&7; ok&=t==4||t==7;}
  if(!ok||steps_+216*o.E+FAR>stop){writeoutR();return;}
  repR.pop_back(); uint32_t b=(q&1)|((q>>3&1)<<1)|((q>>6&1)<<2); steps_+=72*o.E+(G?16*o.E*__builtin_popcount(b):0); blk++; putL(o.E,b); trig(); }
static void nearL(){ // the same on the left: unwind it at once if the head stands at three blanks after a triple 111
  Rep o=repL.back(); u d=pL-o.p; bool ok=d>0&&(ld(RA,pR)&7)==0&&!(ld(LAr,pL-1)&1)&&lit(LAr,o.p,d-1,o.pat,3)&&rot3(o.pat,d-1)==5;
  if(!ok||steps_+216*o.E+FAR>stop){writeoutL();return;}
  repL.pop_back(); steps_+=216*o.E; blk++; pR+=3; putR(o.E,0x1FC); pR-=3; st(RA,pR,0,3); trig(); }
static u scan1(){ u n=0; while(pL-n>baseL){ u w=ld(LAr,pL-n-48)&((1ull<<48)-1); if(w){ return n+(__builtin_clzll(w)-16); } n+=48; } return ~0ull; }
static u scan(){ for(;;){ u n=scan1(); if(repL.empty()||(n!=~0ull&&pL-n>repL.back().p))return n; u d=pL-repL.back().p; if(d>200){ // a long row of 111: write it out by hand
      Rep&o=repL.back(); vector<char> t(d); for(u i=0;i<d;i++)t[i]=ld(LAr,o.p+i)&1; u m=o.E<64?o.E:64; fill(LAr,o.p,24*m,o.pat,3); for(u i=0;i<d;i++)st(LAr,o.p+24*m+i,t[i],1); pL+=24*m; o.E-=m; if(!o.E)repL.pop_back(); trig(); }
    else writeoutL(); } }
static u leftB(){u c=0; for(auto&o:repL)c+=8*o.E*__builtin_popcount(o.pat); for(u p=baseL;p<pL;p++)c+=(LAr[p>>3]>>(p&7))&1;return c;}

// number of bytes i>=b with a[i]==a[i+d]
static u eqrun(const uint8_t*a,u b,int d){ u i=b; for(;;){ __m256i x=_mm256_loadu_si256((const __m256i*)(a+i)),y=_mm256_loadu_si256((const __m256i*)(a+i+d)); uint32_t m=~(uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(x,y)); if(m)return i-b+__builtin_ctz(m); i+=32; if(i-b>(1u<<20))return i-b; } }
// number of bytes going down from b (a[b],a[b-1],...) with a[i]==a[i-d]
static u eqrund(const uint8_t*a,u b,int d){ u n=0; while(b>=n+64){ __m256i x=_mm256_loadu_si256((const __m256i*)(a+b-n-31)),y=_mm256_loadu_si256((const __m256i*)(a+b-n-31-d)); uint32_t m=~(uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(x,y)); if(m)return n+__builtin_clz(m); n+=32; if(n>(1u<<20))return n; } return n; }
static __attribute__((noinline)) u bulkright(){ // right side periodic with 3 triples: returns triples swept (multiple of 24)
  u b=pR>>3; u M=eqrun(RA,b,9); u e=(b+M+9)*8; if(!repR.empty()&&e>repR.back().p)e=repR.back().p; u t=(e-pR)/72; if(t<4)return 0; return 24*t; }
static __attribute__((noinline)) u bulkleft(){ // bits below pL-1 periodic with 3: returns number j of blocks
  u top=pL-1; u b=(top>>3)-1; if(b<80)return 0; u M=eqrund(LAr,b,3); u low=(b+1-M)*8>=24?(b+1-M)*8-24:0; if(low<baseL+8)low=baseL+8; if(!repL.empty()&&low<repL.back().p)low=repL.back().p; if(top<low+60)return 0; return (top-low)/3-1; }

static bool slowop(){ slow++;
  int q=(int)(ld(RA,pR)&7);
  auto put=[&](int b){ st(LAr,pL,b,1); pL++; };
  auto eat1=[&](u&l){ u n=scan(); if(n==~0ull){ l=3*(pL-baseL)+2; pL=baseL; } else { l=3*n+1; pL-=n; st(LAr,pL-1,0,1);} };
  if(q==4){pR+=3;put(0);steps_+=3;}
  else if(q==7){pR+=3;put(1);steps_+=G?5:3;}
  else if(q==5){pR+=3;put(G?1:0);steps_+=3;}
  else if(q==2)return false;
  else if(q==0||(q==1&&!G)){ pR+=3; u n=scan(),l,k; if(n==~0ull){l=3*(pL-baseL)+2;k=0;pL=baseL;}
    else { l=3*n+1; pL-=n+1; u m=scan(); if(m==~0ull){k=3*(pL-baseL)+3;pL=baseL;} else {k=3*m+2;pL-=m;st(LAr,pL-1,0,1);} }
    pushR(1,l+3);pushR(0,k);steps_+=3*k+l+8; }
  else if(q==6){ u l; int j=ld(RA,pR+3)&3; pR+=3; eat1(l); if(j==1){ev("011",l,leftB(),steps_);risky++;} pushR(0,l+2);steps_+=3*l+9; }
  else { // 110 (q=3), or 100 (q=1) for G
    u l; int j=ld(RA,pR+3)&1; u old=steps_; pR+=3; eat1(l); if(!j){ if(l==1)single1++; else {risky++;ev(q==3?"110":"100",l,leftB(),old);} }
    pushR(1,1);pushR(0,l+1);steps_+=3*l+((q==1||!G)?9:11); }
  return true; }
static u bitsR=1ull<<31,bitsL=1ull<<29;
static string ck;
static void expand(){ // write every repeat out (for the hash)
  vector<char> b; auto bit=[](const uint8_t*a,u p){return (char)((a[p>>3]>>(p&7))&1);};
  if(!repL.empty()){ u p=baseL; for(auto&o:repL){ for(;p<o.p;p++)b.push_back(bit(LAr,p)); for(u i=0;i<24*o.E;i++)b.push_back(o.pat>>(i%3)&1); } for(;p<pL;p++)b.push_back(bit(LAr,p)); for(u i=0;i<b.size();i++)st(LAr,baseL+i,b[i],1); pL=baseL+b.size(); }
  if(!repR.empty()){ b.clear(); u p=pR; for(size_t k=repR.size();k--;){ auto&o=repR[k]; for(;p<o.p;p++)b.push_back(bit(RA,p)); for(u i=0;i<72*o.E;i++)b.push_back(o.pat>>(i%9)&1); } u n=b.size(); pR=p-n; for(u i=0;i<n;i++)st(RA,pR+i,b[i],1); }
  repL.clear();repR.clear();trig(); }
static u hashbits(const uint8_t*a,u p,u e){ u h=0; for(;p<e;p++)h=h*1000003+1+((a[p>>3]>>(p&7))&1); return h; }
static u rightend(){ u b=bitsR/8+15; while(b>(pR>>3)&&!RA[b])b--; return b+1; }   // bytes up to the last 1
static void save(){ if(ck.empty())return; string t=ck+"/state.tmp",n=ck+"/state.bin"; FILE*o=fopen(t.c_str(),"wb"); if(!o){perror("state");exit(1);} u re=rightend(),rb=pR>>3,lb=(pL>>3)+1;
  u h[10]={0x3b3b0003,pR,pL,steps_,single1,risky,slow,re,lb,(u)events.size()}; bool ok=fwrite(h,8,10,o)==10; ok&=fwrite(RA+rb,1,re-rb,o)==re-rb; ok&=fwrite(LAr,1,lb,o)==lb; ok&=fwrite(events.data(),1,events.size(),o)==events.size(); u nr[2]={repR.size(),repL.size()}; ok&=fwrite(nr,8,2,o)==2; ok&=fwrite(repR.data(),sizeof(Rep),nr[0],o)==nr[0]; ok&=fwrite(repL.data(),sizeof(Rep),nr[1],o)==nr[1];
  ok&=fflush(o)==0&&fsync(fileno(o))==0; ok&=fclose(o)==0; if(!ok){fprintf(stderr,"checkpoint not written\n");exit(1);} rename(t.c_str(),n.c_str());
  t=ck+"/PROGRESS.tmp"; o=fopen(t.c_str(),"w"); fprintf(o,"%.6e steps, %llu risky moves, %llu single 1s\n",(double)steps_,(unsigned long long)risky,(unsigned long long)single1); fclose(o); rename(t.c_str(),(ck+"/PROGRESS").c_str()); }
static bool load(){ if(ck.empty())return false; FILE*f=fopen((ck+"/state.bin").c_str(),"rb"); if(!f)return false; u h[10]; auto bad=[&]{fprintf(stderr,"bad checkpoint\n");exit(1);}; if(fread(h,8,10,f)!=10||(h[0]!=0x3b3b0002&&h[0]!=0x3b3b0003))bad();
  pR=h[1];pL=h[2];steps_=h[3];single1=h[4];risky=h[5];slow=h[6]; u rb=pR>>3; if(fread(RA+rb,1,h[7]-rb,f)!=h[7]-rb||fread(LAr,1,h[8],f)!=h[8])bad(); events.resize(h[9]); if(fread(&events[0],1,h[9],f)!=h[9])bad(); if(h[0]==0x3b3b0003){ u nr[2]; if(fread(nr,8,2,f)!=2)bad(); repR.resize(nr[0]);repL.resize(nr[1]); if(fread(repR.data(),sizeof(Rep),nr[0],f)!=nr[0]||fread(repL.data(),sizeof(Rep),nr[1],f)!=nr[1])bad(); trig(); } fclose(f); return true; }
int main(int c,char**v){
  if(c<4){fprintf(stderr,"fast TABLE START TARGET [SECONDS]\n");return 2;}
  G=v[1][0]=='G'; char S=v[2][0]; stop=(u)atof(v[3]); double sec=c>4?atof(v[4]):1e18; init();
  if(getenv("LR_CKPT"))ck=getenv("LR_CKPT");
  RA=(uint8_t*)calloc(bitsR/8+64,1);LAr=(uint8_t*)calloc(bitsL/8+64,1); baseL=128;
  if(load())printf("resumed at step %llu\n",(unsigned long long)steps_);
  else { pR=bitsR/2; pL=baseL;
    if(S=='R'){ srand48(atoi(v[2]+1)); u p=pR+3*(lrand48()%4)+2; for(int i=0;i<60;i++){ int n=4,g=2; while(drand48()<.45)n+=3; for(int j=0;j<n;j++)st(RA,p++,1,1); while(drand48()<.45)g+=3; p+=g; } steps_=0; if(getenv("SHOW")){ for(u q=pR;q<p;q++)putchar('0'+((RA[q>>3]>>(q&7))&1)); puts(""); } }
    else if(S=='A'){st(RA,pR+3,1,1);steps_=G?23:21;} else if(S=='C'&&G)steps_=3; else if(S=='C'){st(RA,pR,31,5);steps_=13;} else if(S=='D'&&!G){st(LAr,pL,1,1);pL++;steps_=11;} else {fprintf(stderr,"no such start\n");return 2;} }
  auto t0=chrono::steady_clock::now(); bool halt=false; const E*TT=T.data(); double nxt=300;
  auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  for(;;){
    for(int i=0;i<(1<<22);i++){
      if(__builtin_expect(pR>trigR||pL<trigL,0)){ if(pR>trigR)nearR(); else nearL(); continue; }
      bool room=steps_+FAR<stop; u R=ld(RA,pR);
      { const u M0=0x49249249249249ull,M2=M0<<2; u bad=((~R)&M2)|(((R^(R>>1))&M0)<<2)|(1ull<<59); int n=__builtin_ctzll(bad)/3; 
        if(n>=18&&((R^(R>>9))&((1ull<<48)-1))==0&&room){ u R2=ld(RA,pR+45); if(((R2^(R2>>9))&((1ull<<48)-1))==0){ u N=bulkright(); if(N){ blk++; if(N>=400){ u b=_pext_u64(R,M0)&7; pR+=3*N; steps_+=3*N+(G?2:0)*(N/3)*__builtin_popcountll(b); putL(N/24,(uint32_t)b); continue; }
            u b=_pext_u64(R,M0)&7; u w=b*01111111111111111ull&((1ull<<48)-1); for(u i=0;i<N;i+=48)st(LAr,pL+i,w,(N-i)>=48?48:(int)(N-i)); pL+=N;pR+=3*N; steps_+=3*N+(G?2:0)*(N/3)*__builtin_popcountll(b); continue; } } }
        if(n>=SW&&room){ if(n>18)n=18; u m=(1ull<<n)-1; u b=_pext_u64(R,M0)&m; st(LAr,pL,b,n); pL+=n; pR+=3*n; steps_+=3*n+(G?2*__builtin_popcountll(b):0); continue; } }
      { u x=ld(LAr,pL-57); if((R&7)==0&&((x^0xb6db6db6db6db6ull)&((1ull<<57)-1))==0 && pL>baseL+700&&room){ // C on top, (BCB)^18 below
          u j=bulkleft(); if(j>=18){ blk++; if(j>=400){ j&=~7ull; pL-=3*j; st(LAr,pL-1,0,1); steps_+=27*j; pR+=3; putR(j/8,0x1FC); pR-=3; st(RA,pR,0,3); trig(); continue; } u e=pR+3; const u W=0x1FCull|(0x1FCull<<9)|(0x1FCull<<18)|(0x1FCull<<27)|(0x1FCull<<36); u i=0; for(;i+5<=j;i+=5)st(RA,e-9*(i+5),W,45); for(;i<j;i++)st(RA,e-9*(i+1),0x1FC,9);
            pR-=9*j; st(RA,pR,0,3); pL-=3*j; st(LAr,pL-1,0,1); steps_+=27*j; continue; } } }
      u r=R&((1u<<RC)-1); u l=ld(LAr,pL-LA)&((1u<<LA)-1);
      const E&e=TT[((u)cls[r]<<LA)+l];
      if(__builtin_expect(e.nl!=0&&pL>=baseL+LA&&steps_+70000<stop,1)){ pR+=RC-(int)e.nr; st(RA,pR,e.r,e.nr); st(LAr,pL-LA,e.l,e.nl); pL+=(int)e.nl-LA; steps_+=e.steps; }
      else { if(steps_>=stop)goto out; if(!slowop()){halt=true;goto out;} }
    }
    if(pR<1000||pL>bitsL-1000||pR>bitsR-1000){puts("tape full");save();return 1;}
    double e=el(); if(e>nxt){save();printf("%.4e steps, single 1s %llu, risky %llu\n",(double)steps_,(unsigned long long)single1,(unsigned long long)risky);fflush(stdout);nxt=e+300;}
    if(e>sec)break;
  }
  out:
  if(halt)events+="HALT at step "+to_string(steps_)+" (cells 0 1 0)\n";
  save();
  printf("repeats left out: %zu right, %zu left\n",repR.size(),repL.size()); expand();
  printf("%s at step %llu; single 1s behind two blanks %llu, risky moves %llu, slow moves %llu, bulk jumps %llu, hash %llx %llx\n",halt?"HALT":"stop",(unsigned long long)steps_,(unsigned long long)single1,(unsigned long long)risky,(unsigned long long)slow,(unsigned long long)blk,(unsigned long long)hashbits(LAr,baseL,pL),(unsigned long long)hashbits(RA,pR,max(pR,rightend()*8)));
}
