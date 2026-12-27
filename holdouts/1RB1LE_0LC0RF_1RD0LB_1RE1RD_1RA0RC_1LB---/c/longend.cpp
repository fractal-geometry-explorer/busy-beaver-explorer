/* longend.cpp: the run of any of the six machines, whole blocks of 2^k round trips at a time.  Driver and checks: py/longend.py.
 *
 *   g++ -O3 -march=native -std=c++17 -o longend longend.cpp -lpthread
 *   longend long  TABLE K WORD TAIL TRIP     2^K round trips from (WORD, TAIL); needs about 2^K / 14 bytes of memory at its peak
 *   longend run   TABLE K WORD TAIL TRIP     the same, and a hash of the final word (more memory)
 *   longend naive TABLE K WORD TAIL TRIP     the same, one round trip at a time
 *   longend coin  TABLE K SEED               the right end fed with random bits, for comparison
 *   longend rate  TABLE EFFORT SEED LEVEL... the chance of a halt per excursion from 2$ with random bits, by multilevel splitting:
 *                                            EFFORT excursions a level; one level is a new smallest score (`score` in endbeam.cpp)
 *
 * The state.  At a return of the head to the left end the tape is one letter s, a bulk word of letters w (s = 1, c = 0) and the
 * tail.  A round trip replaces w by its running XOR and the tail t by split(G(t), y), y = the parity of the new w; pairs of odd
 * groups at the front of the new tail become letters of w, and a defect in a second slot takes the last letter of w back
 * (`endlayer.py split`).  Instead of w the program keeps v = the running XOR of (s w): then y is the last letter of the new v, and
 * the groups 2a+1, 2b+1 that join the word are the letters 1^(a+1) 0^(b+1) of v.
 *
 * The jump.  As a power series v is divided by 1+x in every round trip, so 2^k round trips divide it by (1+x)^(2^k) = 1+x^(2^k).
 * What an old word sends to the right during the next N = 2^k round trips is determined by the last N letters F of v/(1+x^N):
 * the letter i before the end, after j round trips, is a coefficient of F (1+x)^(N-j), and at most j letters are taken back in j
 * round trips.  For the first N/2 round trips the last N/2 letters of F (1+x^(N/2)) are enough; then the letters added so far are
 * put behind F and the last N/2 letters serve the second half.  So N round trips cost O(N log N / 64) word operations, plus one
 * table lookup each for the tail (every tail met is stored with its two successors). */
#define ENDBEAM_NO_MAIN
#include "endbeam.cpp"
#include <immintrin.h>
#include <sstream>
#include <chrono>
#include <array>
#include <unordered_map>

/* ---- the tails met, numbered; each with its two transitions, computed once */
struct Tr{int next=-2;int len=0;u64 bits=0;int pool=-1;};             // len = -1: the last letter of the bulk goes back to the tail
static M*mc;static vector<string>T;static vector<array<Tr,2>>X;static vector<u64>cnt;static vector<float>sco;static unordered_map<string,int>ID;static vector<vector<u8>>pool;
static u64 trip,trip0,stopAt;static bool halted=false;
static int id(const string&t){auto r=ID.emplace(t,(int)T.size());if(r.second){T.push_back(t);X.emplace_back();cnt.push_back(0);sco.push_back((float)score(t));}return r.first->second;}
static void stop(const char*w,int i){printf("%s at round trip %llu, tail %s\n",w,trip,fmt(T[i]).c_str());halted=true;}
static bool fill(int i,int y){string U;int r=mc->G(T[i],U);if(r){stop(r==1?"HALT":"OUTSIDE THE MODEL",i);return false;}
 Tr t;vector<u8>L;size_t k=0;
 if(y){if(U.size()>2&&reg(U,0)){L.assign((U[0]+1)/2,0);k=2;}else{U=string("\1\4",2)+U;t.len=-1;}}
 while(t.len==0&&k+2<U.size()&&reg(U,k)&&reg(U,k+2)){L.insert(L.end(),((u8)U[k]+1)/2,1);L.insert(L.end(),((u8)U[k+2]+1)/2,0);k+=4;}
 if(t.len==0){t.len=L.size();if(L.size()<=64)for(size_t j=0;j<L.size();j++)t.bits|=(u64)L[j]<<j;else{t.pool=pool.size();pool.push_back(L);}}
 t.next=id(U.substr(k));X[i][y]=t;return true;}
/* ---- statistics: how close the defects come in each excursion from the tail 2$ */
static float mn=100;static u64 exc=0,H[64];static int cur;
static inline void visit(){cnt[cur]++;if(cur==0){H[min(63,(int)ceilf(mn))]++;exc++;mn=100;}else if(sco[cur]<mn)mn=sco[cur];}
/* ---- 2^k round trips at once.  F[k]: the last 2^k letters of v/(1+x^(2^k)); D[k]: the letters added, with their values at the end
   of the block, after P[k] letters of the old word were taken away */
static vector<u64>F[48],D[48],E[48];static u64 Dn[48],P[48];
static inline u64 px(u64 x){return (u64)_mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_set_epi64x(0,x),_mm_set1_epi8((char)0xFF),0));}
static inline void need(vector<u64>&v,size_t n){if(v.size()<n){if(n>1<<20)v.reserve(n+n/64);v.resize(n+(n>1<<20?n/64:n/4+8));}}
static void leaf(){static u64 row[65];u64 f=F[6][0];row[64]=f;for(int j=64;j>1;j--)row[j-1]=row[j]^(row[j]<<1);
 vector<u64>&W=D[6];need(W,80);u64 n=0,p=0;
 for(int j=1;j<=64;j++){u64 c=row[j]>>(63-p)&1;
  if(n){u64 a=0-c;size_t w=(n+63)>>6;for(size_t i=0;i<w;i++){W[i]=px(W[i])^a;a=0-(W[i]>>63);}c=W[(n-1)>>6]>>((n-1)&63)&1;}
  Tr*t=&X[cur][c];if(t->next<0){if(!fill(cur,c))break;t=&X[cur][c];}
  if(t->len<0){if(n)n--;else p++;}
  else if(t->len){need(W,(n+t->len)/64+3);if(t->pool<0){size_t i=n>>6;int s=n&63;W[i]=(s?W[i]&((1ull<<s)-1):0)|t->bits<<s;if(s+t->len>64)W[i+1]=t->bits>>(64-s);n+=t->len;}
   else for(u8 b:pool[t->pool]){size_t i=n>>6;int s=n&63;W[i]=(s?W[i]&((1ull<<s)-1):0)|(u64)b<<s;n++;}}
  cur=t->next;trip++;visit();}
 Dn[6]=n;P[6]=p;}
// bits [a, a+n) of s, copied to d from bit b on
static void copy(vector<u64>&d,u64 b,const vector<u64>&s,u64 a,u64 n){if(!n)return;need(d,(b+n)/64+2);u64*q=&d[0];const u64*r=s.data();size_t S=s.size();
 if(b&63){int h=64-(b&63);if((u64)h>n)h=n;u64 x=r[a>>6]>>(a&63);if((a&63)&&(a>>6)+1<S)x|=r[(a>>6)+1]<<(64-(a&63));q[b>>6]=(q[b>>6]&((1ull<<(b&63))-1))|x<<(b&63);a+=h;b+=h;n-=h;}
 size_t i=b>>6,j=a>>6,w=(n+63)>>6;int k=a&63;if(!k){if(w)memcpy(q+i,r+j,8*w);return;}
 for(size_t z=0;z<w;z++)q[i+z]=r[j+z]>>k|(j+z+1<S?r[j+z+1]<<(64-k):0);}
static void sim(int k){if(k==6){leaf();return;}
 size_t h=1ull<<(k-7);u64 Hb=h*64;vector<u64>&f=F[k];need(F[k-1],h);for(size_t i=0;i<h;i++)F[k-1][i]=f[i]^f[i+h];
 sim(k-1);if(halted)return;u64 d1=Dn[k-1],p1=P[k-1];vector<u64>&e=E[k];need(e,h+d1/64+2);copy(e,0,f,Hb-p1,Hb);
 {size_t w=(d1+63)/64;const u64*s=D[k-1].data();for(size_t i=0;i<w;i++)e[h+i]=s[i]^e[i];}
 copy(F[k-1],0,e,d1,Hb);
 sim(k-1);if(halted)return;u64 d2=Dn[k-1],p2=P[k-1];
 if(p2<=d1){copy(D[k],0,e,Hb,d1-p2);copy(D[k],d1-p2,D[k-1],0,d2);Dn[k]=d1-p2+d2;P[k]=p1;}
 else{copy(D[k],0,D[k-1],0,d2);Dn[k]=d2;P[k]=p1+p2-d1;}}
// the last block, for a word shorter than half of it: the final word is not kept, which saves half the memory
static void top(int k,const string&w){size_t h=1ull<<(k-7);u64 Hb=h*64,n=w.size();vector<u64>&f=F[k-1];f.assign(h,0);for(u64 i=0;i<n;i++)if(w[i]=='1'){u64 b=Hb-n+i;f[b>>6]|=1ull<<(b&63);}
 vector<u64>e(h);sim(k-1);if(halted)return;u64 d1=Dn[k-1],p1=P[k-1];for(u64 i=0;i+p1<n;i++)if(w[i]=='1'){u64 b=Hb-n+p1+i;e[b>>6]|=1ull<<(b&63);}
 e.resize(h+d1/64+3);{size_t z=(d1+63)/64;const u64*s=D[k-1].data();for(size_t i=0;i<z;i++)e[h+i]=s[i]^e[i];}
 copy(F[k-1],0,e,d1,Hb);vector<u64>().swap(e);sim(k-1);if(halted)return;printf("word %llu letters, tail %s\n",n-p1+d1-P[k-1]+Dn[k-1],fmt(T[cur]).c_str());}
static u64 hsh(const vector<u64>&v,u64 n){u64 h=n;for(u64 i=0;i<n;i+=64){u64 x=v[i>>6];if(n-i<64)x&=(1ull<<(n-i))-1;h=(h^x)*0xD6E8FEB86659FD93ull;h^=h>>32;}return h;}
static string tailin(const string&s){string r;stringstream q(s);string x;while(q>>x){int m=atoi(x.c_str()),g=4;if(x.back()=='$')g=0;else if(x.find('_')!=string::npos)g=atoi(x.c_str()+x.find('_')+1)+1;r+=(char)m;r+=(char)g;}return r;}
static void report(double sec){u64 n=trip-trip0;printf("%llu round trips in %.0f s; %zu tails; %llu returns to 2$, one in %.4f round trips\n",n,sec,T.size(),exc,double(n)/exc);
 printf("closest approach in an excursion (score at most s: number of excursions)\n");u64 c=0;for(int i=0;i<64;i++){c+=H[i];if(c&&i<=40)printf("  %d: %llu\n",i,c);}
 vector<int>o;for(size_t i=0;i<T.size();i++)if(cnt[i])o.push_back(i);sort(o.begin(),o.end(),[](int a,int b){return sco[a]<sco[b];});printf("closest tails:");for(int i=0;i<3&&i<(int)o.size();i++)printf("  %s (%llu)",fmt(T[o[i]]).c_str(),cnt[o[i]]);puts("");}
static int rate(int c,char**v){u64 E=atoll(v[3]);mt19937_64 R(atoi(v[4]));vector<int>Q{0};double p=1,ph=0;
 for(int l=5;l<=c;l++){double L=l<c?atof(v[l]):-1e9;vector<int>N;u64 hit=0,hl=0;
  for(u64 e=0;e<E;e++){int i=Q[R()%Q.size()];u64 r=0;int nb=0;bool first=true;
   for(;;){if(sco[i]<=L){hit++;if(N.size()<1u<<26)N.push_back(i);break;}if(i==0&&!first)break;first=false;if(!nb){r=R();nb=64;}int y=r&1;r>>=1;nb--;
    if(X[i][y].next==-3){hl++;break;}
    if(X[i][y].next<0){string U;int g=mc->G(T[i],U);if(g){if(g!=1){puts("outside the model");return 1;}X[i][y].next=-3;hl++;break;}fill(i,y);}
    i=X[i][y].next;}}
  ph+=p*hl/E;p*=double(hit)/E;printf("level %g: reached by %llu of %llu, chance per excursion %.3g; halts on the way %llu, chance of a halt so far %.3g; %zu tails\n",L,hit,E,p,hl,ph,T.size());fflush(stdout);if(!hit)break;Q.swap(N);}
 return 0;}
int main(int c,char**v){if(c<5){fputs("see the comment at the top\n",stderr);return 2;}
 string m=v[1];mc=new M(atoi(v[2]));int K=atoi(v[3]);auto t0=chrono::steady_clock::now();auto sec=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};id(string("\2\0",2));
 if(m=="rate")return rate(c,v);
 if(m=="coin"){mt19937_64 R(atoi(v[4]));cur=0;u64 n=1ull<<K;u64 r=0;for(u64 i=0;i<n&&!halted;i++){if(!(i&63))r=R();int y=r&1;r>>=1;if(X[cur][y].next<0&&!fill(cur,y))break;cur=X[cur][y].next;trip++;visit();}report(sec());return 0;}
 string w=v[4];cur=id(tailin(v[5]));trip=trip0=c>6?atoll(v[6]):0;
 if(m=="naive"){vector<u8>L;for(char x:w)L.push_back(x-'0');u64 n=1ull<<K;for(u64 i=0;i<n&&!halted;i++){u8 a=0;for(auto&x:L){a^=x;x=a;}Tr*t=&X[cur][a];if(t->next<0){if(!fill(cur,a))break;t=&X[cur][a];}if(t->len<0)L.pop_back();else if(t->pool<0)for(int j=0;j<t->len;j++)L.push_back(t->bits>>j&1);else for(u8 b:pool[t->pool])L.push_back(b);cur=t->next;trip++;visit();}
  vector<u64>o(L.size()/64+1);for(size_t i=0;i<L.size();i++)o[i>>6]|=(u64)L[i]<<(i&63);printf("word %zu letters, hash %016llx, tail %s\n",L.size(),hsh(o,L.size()),fmt(T[cur]).c_str());report(sec());return 0;}
 u64 N=1ull<<K,n=w.size();if(N<n||K<7){puts("K too small");return 2;}if(m=="long"){top(K,w);report(sec());return 0;}F[K].assign(N/64,0);for(u64 i=0;i<n;i++)if(w[i]=='1'){u64 b=N-n+i;F[K][b>>6]|=1ull<<(b&63);}
 sim(K);if(!halted){/* the whole word: what is left of the old one after N round trips (the old letters are far from the end), then D */
  vector<u64>o;u64 q=n-P[K];if(P[K]>n){puts("the word ran out");return 1;}copy(o,0,F[K],N-n,q);copy(o,q,D[K],0,Dn[K]);printf("word %llu letters, hash %016llx, tail %s\n",q+Dn[K],hsh(o,q+Dn[K]),fmt(T[cur]).c_str());}
 report(sec());}
