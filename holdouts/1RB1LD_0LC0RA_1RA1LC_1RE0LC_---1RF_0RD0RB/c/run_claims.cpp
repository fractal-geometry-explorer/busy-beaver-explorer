// claims (M, r1..rm, loss): tapes ... r0 r1 .. rm 1 1 1 ..., r0 in M, anything (runs < LIM) further left.
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <sys/mman.h>
using namespace std; typedef uint64_t u; typedef unsigned char uc; typedef uint32_t U;
static int LIM,K,SL,LB; static U ALL; static atomic<u>*tab; static u SZ;
struct Cl{ U M; uc n,loss; uc r[90]; };
static inline u mx(u h,int a){ h=(h^(u)(a+1))*0xbf58476d1ce4e5b9ULL; h^=h>>29; h*=0x94d049bb133111ebULL; return h^h>>32; }
static vector<pair<int,int>> dummy; static u P0,P1; // pending ones with which a pass can arrive at a run boundary, e = 0, 1 (bit masks)
struct Ps{ int p,e; bool end; };
static void arrivals(){ // least set: start q+2 (q<LIM) after an empty run; read any nonempty run
  P0=P1=0; bool ch=true; for(int q=0;q<LIM;q++) P0|=1ull<<(q+2); // the run read next must not be empty
  while(ch){ ch=false; for(int e=0;e<2;e++) for(int p=0;p<60;p++) if((e?P1:P0)>>p&1) for(int r=1;r<LIM;r++){ int k=r-e,pp=p,ee=0; bool ok=true,en=false; while(k>3){ if(pp+2>=LIM) ok=false; pp=0;k-=3; } if(k==3) pp+=4; else if(k==2){pp+=4;ee=1;} else if(k==1){ if(pp>=LIM) ok=false; pp=1; } else en=true; if(!ok||en) continue; if(pp-0>=LIM+4) continue; u&T=ee?P1:P0; if(!(T>>pp&1)){T|=1ull<<pp;ch=true;} } }
  // pending ones are ones on the tape: p < LIM
  P0&=(1ull<<LIM)-1; P1&=(1ull<<LIM)-1; }
static inline u hk(u h){ return h*0x9e3779b97f4a7c15ULL; }
struct Wk{ vector<Cl> out; long fol=0,sto=0,cov=0,det=0,probes=0; int deep=0; size_t mlen=0;
 // entry: 36 bits hash | 22 mask | 6 loss
 inline bool probe(u h,U M,int loss){ u g=hk(h); u p=g>>(64-LB)<<3; u tag=(g&((1ull<<(64-LB))-1))&0xfffffffffull; for(int i=0;i<8;i++){ u v=tab[p+i].load(memory_order_relaxed); if(!v) return false; if(v>>28==tag&&(int)(v&63)>=loss&&!(M&~(U)(v>>6&0x3fffff))) return true; } return false; }
 inline void put(u h,U M,int loss){ u g=hk(h); u p=g>>(64-LB)<<3; u tag=g&((1ull<<(64-LB))-1)&0xfffffffffull; u v=tag<<28|(u)M<<6|loss; for(int i=0;i<8;i++){ u z=tab[p+i].load(memory_order_relaxed); if(!z&&tab[p+i].compare_exchange_strong(z,v)) return; } tab[p+(v*0x2545F4914F6CDD1DULL>>61)].store(v,memory_order_relaxed); }
 void store(U M,const uc*r,int n,int loss){ // r[0..n) known runs, M before them
  u hs[100]; u h=77; hs[0]=h; int cells=0,cut=-1,want=K+SL*loss; for(int i=n-1,j=1;i>=0;i--,j++){ __builtin_prefetch(&tab[hk(h)>>(64-LB)<<3]); cells+=r[i]+1; if(cut<0&&cells>=want) cut=i; h=mx(h,r[i]); hs[j]=h; }
  for(int j=0;j<n;j++) if(probe(hs[j],1u<<r[n-1-j],loss)){cov++;return;} if(probe(hs[n],M,loss)){cov++;return;}
  Cl o; if(cut>=0){ o.M=1u<<r[cut]; r+=cut+1; n-=cut+1; } else o.M=M; if(n>88){puts("long");_Exit(1);} put(hs[n],o.M,loss); o.n=n;o.loss=loss; memcpy(o.r,r,n); out.push_back(o); sto++; deep=max(deep,loss); mlen=max(mlen,(size_t)n); }
 // tape: M, then b[0..n). b has room; all b < LIM. run inner passes until none is left
 void settle(U M,uc*b,int n,int loss){ for(;;){ while(n>0&&b[n-1]==1){n--;loss--;} if(loss<=0) return; if(loss>deep) deep=loss; int j=n-1; while(j>=0&&b[j]) j--; if(j<0) { if((M&1)&&0){} store(M,b,n,loss); return; }
   det++; if(j==0){ // the run before is M
      U m2=0; // p = r0+2 : first write adds to a set
      if(!setpass(M<<2,0,b,1,n,loss,M,b,n)) return; continue; }
   if(!onepass(b[j-1]+2,0,b,j+1,n,j-1,loss,n)) return; } }
 // pass reading b[i..n) with p,e; writes from index o of the same array (o <= i-2 so no overlap trouble as at most one more run is written than read per run)
 uc tmp[300];
 bool onepass(int p,int e,uc*b,int i,int n,int o,int&loss,int&nn){ int t=0; bool end=false; int i0=i; for(;i<n&&!end;i++){ int k=b[i]-e; e=0; while(k>3){ if(p+2>=LIM) return false; tmp[t++]=p+2;p=0;k-=3;} if(k==3)p+=4; else if(k==2){p+=4;e=1;} else if(k==1){ if(p>=LIM) return false; tmp[t++]=p;p=1;} else { if(p>=LIM) return false; tmp[t++]=p;end=true;} }
   if(end){ int rest=n-i; memmove(b+o+t,b+i,rest); memcpy(b+o,tmp,t); nn=o+t+rest; } else { if(p>=LIM) return false; tmp[t++]=p; if(e) loss++; memcpy(b+o,tmp,t); nn=o+t; } return true; }
 // pass with a set of pending counts p (mask up to 32 bits); after the first write the values are exact
 bool setpass(u Pm,int e,const uc*b0,int i,int n,int&loss,U&M,uc*b,int&nn){ int add=0; bool end=false; 
   for(;i<n;i++){ int k=b0[i]-e; e=0; if(k>3){ M=(U)((Pm<<(add+2))&ALL); if(!M) return false; // continue with exact run: rest of this run k-3, p=0
          uc c[200]; int m=n-i; memcpy(c,b0+i,m); c[0]=k-3; int l2=loss,n2; if(!onepass(0,0,c,0,m,0,l2,n2)) return false; memcpy(b,c,n2); nn=n2; loss=l2; return true; }
      if(k==3) add+=4; else if(k==2){add+=4;e=1;} else if(k==1){ M=(U)((Pm<<add)&ALL); if(!M) return false; uc c[200]; int m=n-i-1; memcpy(c,b0+i+1,m); int l2=loss,n2; if(!onepass(1,0,c,0,m,0,l2,n2)) return false; memcpy(b,c,n2); nn=n2; loss=l2; return true; }
      else { M=(U)((Pm<<add)&ALL); if(!M) return false; int m=n-i-1; memmove(b,b0+i+1,m); nn=m; return true; } }
   M=(U)((Pm<<add)&ALL); if(!M) return false; if(e) loss++; nn=0; return true; }
 void step(const Cl&c){ fol++; uc b[260]; uc s[200]; // choose r0
   for(U m=c.M;m;m&=m-1){ int r0=__builtin_ctz(m); s[0]=r0; memcpy(s+1,c.r,c.n); 
     if(r0==0){ U M; int n,loss=c.loss; if(setpass((u)ALL<<2,0,s,1,c.n+1,loss,M,b,n)) settle(M,b,n,loss); }
     else { for(int e=0;e<2;e++){ U M; int n,loss=c.loss; u P=e?P1:P0; if(e&&r0==1) P&=~1ull; if(setpass(P,e,s,0,c.n+1,loss,M,b,n)) settle(M,b,n,loss); } } } }
};
int main(int c,char**v){ LIM=atoi(v[1]); K=atoi(v[2]); SL=atoi(v[3]); int T=atoi(v[4]); double lim=atof(v[5]); LB=atoi(v[6])-3; ALL=(1u<<LIM)-1; arrivals(); printf("P0 %llx P1 %llx\n",(long long)P0,(long long)P1); SZ=8ull<<LB; tab=(atomic<u>*)mmap(0,SZ*8,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0); madvise(tab,SZ*8,MADV_HUGEPAGE);
 vector<vector<uc>> q(64); vector<long> qn(64,0); auto push=[&](const Cl&x){ auto&d=q[x.loss]; const uc*p=(const uc*)&x.M; d.insert(d.end(),x.r,x.r+x.n); d.insert(d.end(),p,p+4); d.push_back(x.n); qn[x.loss]++; }; auto pop=[&](int l,Cl&x){ auto&d=q[l]; if(d.empty()) return false; x.loss=l; x.n=d.back(); d.pop_back(); memcpy(&x.M,&d[d.size()-4],4); d.resize(d.size()-4); memcpy(x.r,d.data()+d.size()-x.n,x.n); d.resize(d.size()-x.n); qn[l]--; return true; };
 { Cl w; w.n=0;w.loss=0;w.M=ALL; push(w); } vector<Wk> ws(T); auto t0=chrono::steady_clock::now(); auto tm=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; double say=10; long wait=1;
 while(wait){ vector<Cl> cur; Cl x; for(int l=63;l>=0&&cur.size()<100000;l--) while(cur.size()<100000&&pop(l,x)) cur.push_back(x); atomic<size_t> at{0}; vector<thread> th; for(auto&w:ws) th.emplace_back([&]{ for(size_t i;(i=at.fetch_add(128))<cur.size();) for(size_t j=i;j<min(cur.size(),i+128);j++) w.step(cur[j]); }); for(auto&t:th) t.join(); long st=0; for(auto&w:ws){ for(auto&y:w.out) push(y); w.out.clear(); st+=w.sto; } wait=0; for(long n:qn) wait+=n;
  if(tm()>say||!wait){ say=tm()*1.4; long f=0,cv=0,d=0; int dp=0; size_t ml=0; for(auto&w:ws){f+=w.fol;cv+=w.cov;d+=w.det;dp=max(dp,w.deep);ml=max(ml,w.mlen);} printf("%s %.0fs followed %ld covered %ld inner %ld waiting %ld deepest %d longest %zu |",wait?"":"CLOSED",tm(),f,cv,d,wait,dp,ml); for(int l=63;l>0;l--) if(qn[l]) printf(" %d:%ld",l,qn[l]); puts(""); fflush(stdout); if(wait&&tm()>lim){puts("stop");return 0;} } } }
