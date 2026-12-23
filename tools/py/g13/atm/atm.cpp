// The round of the hole-wandering machines as arithmetic: atm.py in C++, with plain pops batched and exact machine
// step counts (128 bits).  It starts at the third round start [12, 6], 284 steps from blank tape, and stops with
// DEGENERATE when a move is outside the domain of the rules, which is the domain of `next` in lean/Atm.lean.
//
// usage: atm <0|1> <max rounds> [report every]
//   0 = 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA, 1 = 1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB
// Each report line gives the round, the exact step count, the width (sum of the blocks) and, over the rounds since
// the last report, the smallest first, middle and last block at a round start, the smallest first block and odd
// stretch at a sub-round opening, the shortest run opened on, and the deepest stack.  The end prints the counts
// of each move and histograms of log2(width / x) for the first block, last block, middle blocks and odd stretches.
// Check: atm 0 68703 ends at step 999941489819780 with blocks 96712 126944 163209, as rsim.py and a plain run do.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
typedef long long ll; typedef unsigned __int128 u128;
struct It{ll n; char sep;};
static std::string s128(u128 x){ if(!x) return "0"; std::string s; while(x){ s.insert(s.begin(),'0'+(int)(x%10)); x/=10;} return s; }
int main(int argc,char**argv){
  int twin=atoi(argv[1]); ll maxr=atoll(argv[2]); ll every=argc>3?atoll(argv[3]):0;
  std::vector<It> S; std::vector<ll> B={12,6}; bool frame=false; u128 steps=284; ll rounds=2;
  // statistics
  ll minob1=1LL<<62; ll nopen=0, nsub=0, maxdepth=0, minodd=1LL<<62, minrun=1LL<<62, minlast=1LL<<62, minb1=1LL<<62, minmid=1LL<<62, maxblocks=0;
  u128 cnt[16]={0}; ll small_b1[16]={0}; ll hist_run[16]={0}; ll hist_odd[16]={0};
  const char*deg=0; ll hb1[70]={0}, hodd[70]={0}, hlast[70]={0}, hmid[70]={0}; ll curw=18; ll nrs=0,nodd=0,nmid=0;
  auto lg=[&](ll x){ int k=0; ll q=curw/(x>0?x:1); while(q>1){q>>=1;k++;} return k; };
  auto bump=[&](ll k,ll j){ B[0]+=k; if(B.size()>1) B[1]+=3*j; else B.push_back(3*j); };
  while(true){
    if(!frame){
      if(S.empty()){
        rounds++;
        curw=0; for(ll b:B) curw+=b; nrs++; hb1[lg(B[0])]++; hlast[lg(B.back())]++; for(size_t i=1;i+1<B.size();i++){hmid[lg(B[i])]++; nmid++;}
        if(B[0]<16) small_b1[B[0]]++;
        if(B[0]<minb1) minb1=B[0];
        if((ll)B.size()>maxblocks) maxblocks=B.size();
        if(B.back()<minlast) minlast=B.back();
        for(size_t i=1;i+1<B.size();i++) if(B[i]<minmid) minmid=B[i];
        if(every && rounds%every==0){
          ll w=0; for(ll b:B) w+=b;
          printf("round %lld steps %s width %lld | in this window: min first block %lld, min middle block %lld, min last block %lld (round starts); min first block at a sub-opening %lld, min odd stretch %lld, min run opened %lld, max stack items %lld, max blocks %lld\n",
            rounds,s128(steps).c_str(),w,minb1,minmid,minlast,minob1,minodd,minrun,maxdepth,maxblocks); fflush(stdout);
          minb1=minmid=minlast=minob1=minodd=minrun=1LL<<62; maxdepth=0; maxblocks=0;
        }
        if(rounds>maxr) break;
        S.push_back({1,'B'});
      } else {
        nsub++; if(B[0]<minob1) minob1=B[0];
        ll m=S.back().n; if(m<minrun) minrun=m; if(m<16) hist_run[m]++;
        if(m<1){deg="open on an empty run";break;}
        if(B[0]<1){deg="open on an empty first block";break;}
        S.back().n-=1; S.push_back({1,'S'});
      }
      nopen++;
      if((ll)S.size()>maxdepth) maxdepth=S.size();
      size_t i=0; ll s=B[0]; ll nc=0; u128 tot=0;
      while(true){
        bool last=(i==B.size()-1);
        if((s&1) && !last){
          if(s<minodd) minodd=s; if(s<16) hist_odd[s]++; hodd[lg(s)]++; nodd++;
          if(B[i+1]<(twin?2:1)){deg="cross into a short block";break;}
          S.back().n+=(s-1)/2; S.push_back({1,'M'}); tot+=s; nc++; i++; s=B[i]-1; continue;
        }
        tot+=s;
        if(s&1){
          S.back().n+=(s-1)/2-(twin?2:1);
          if(S.back().n<0){deg="odd end, short";break;}
          B.assign({twin?4LL:3LL,3LL}); steps+=36+3*nc+2*tot; cnt[0]++; break;
        }
        if(!last){
          S.back().n+=s/2-2;
          if(S.back().n<0){deg="land, short";break;}
          ll c=B[i+1]; if(c<3){deg="land on a block shorter than 3";break;}
          std::vector<ll> nb; nb.push_back(c);
          for(size_t q=i+2;q<B.size();q++) nb.push_back(B[q]);
          if(nb.size()>1) nb[1]+=3; else nb.push_back(3);
          B.swap(nb); steps+=8+3*nc+2*tot+6*(u128)c; cnt[1]++; break;
        }
        S.back().n+=s/2-4;
        if(S.back().n<0){deg="even end, short";break;}
        B.assign({1LL,6LL}); steps+=18+3*nc+2*tot; cnt[2]++; break;
      }
      if(deg) break;
      frame=true; if((ll)S.size()>maxdepth) maxdepth=S.size();
      continue;
    }
    ll r=S.back().n; char sep=S.back().sep;
    if(B.size()<2||B[0]<1||B[1]<1){deg="frame move with fewer than two blocks";break;}
    if(r>=2){
      ll j=r/2;   // j plain pops leave r mod 2
      S.back().n-=2*j; steps+=(u128)j*(10+6*(u128)B[0])+3*(u128)j*(u128)(j-1); bump(j,j); cnt[3]+=j; continue;
    }
    if(r==1){
      if(sep=='M'){ steps+=10+6*(u128)B[0]; S.pop_back(); bump(1,1); frame=false; cnt[4]++; continue; }
      if(sep=='S'){ steps+=11+6*(u128)B[0]; S.pop_back(); if(S.back().n<1){deg="seam pop on an empty run";break;} S.back().n-=1; bump(2,1); cnt[5]++; continue; }
      steps+=10+6*(u128)B[0]; S.pop_back(); bump(1,1); frame=false; cnt[6]++; continue;
    }
    if(sep=='M'){ steps+=9+6*(u128)B[0]; S.pop_back(); if(S.back().n<1){deg="mark pop on an empty run";break;} S.back().n-=1; bump(0,1); cnt[7]++; continue; }
    if(sep=='S'){ steps+=11; S.pop_back(); if(S.back().n<2){deg="split on a short run";break;} S.back().n-=2; B.insert(B.begin(),1); B[1]+=3; cnt[8]++; continue; }
    steps+=9+6*(u128)B[0]; S.pop_back(); bump(0,1); frame=false; cnt[9]++; continue;
  }
  if(deg){ printf("DEGENERATE %s at round %lld steps %s; blocks",deg,rounds,s128(steps).c_str()); for(ll b:B) printf(" %lld",b); printf("; stack"); for(auto&x:S) printf(" %c%lld",x.sep,x.n); printf("\n"); }
  ll w=0; for(ll b:B) w+=b;
  printf("END rounds %lld steps %s width %lld\n",rounds,s128(steps).c_str(),w);
  printf("blocks:"); for(ll b:B) printf(" %lld",b); printf("\n");
  { const char*nm[10]={"odd end","land","even end","pops","pop_mark","pop_seam","last","pop0_mark","split","last0"}; u128 tot=0; printf("moves:"); for(int i=0;i<10;i++){ printf(" %s %s%s",nm[i],s128(cnt[i]).c_str(),i<9?",":""); tot+=cnt[i]; } printf("; total %s\n",s128(tot).c_str()); }
  printf("round starts with first block b<16:"); for(int i=0;i<16;i++) printf(" %d:%lld",i,small_b1[i]); printf("\n");
  printf("runs opened m<16:"); for(int i=0;i<16;i++) printf(" %d:%lld",i,hist_run[i]); printf("\n");
  printf("odd stretches crossed s<16:"); for(int i=0;i<16;i++) printf(" %d:%lld",i,hist_odd[i]); printf("\n");
  printf("log2(width/x) histograms, k: first block at round start (%lld) / last block / middle blocks (%lld) / odd stretches crossed (%lld)\n",nrs,nmid,nodd); for(int k=0;k<45;k++) printf("  %d: %lld %lld %lld %lld\n",k,hb1[k],hlast[k],hmid[k],hodd[k]);
  printf("sub-openings %lld, max stack items %lld, max blocks at a round start %lld, min middle block at a round start %lld, min last block %lld\n",nsub,maxdepth,maxblocks,minmid,minlast);
}
