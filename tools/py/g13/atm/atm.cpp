// The round of the hole-wandering machines as arithmetic: atm.py in C++, with plain pops batched and exact machine
// step counts (128 bits).  It starts at the third round start [12, 6], 284 steps from blank tape, and stops with
// DEGENERATE when a move is outside the domain of the rules, which is the domain of `next` in lean/Atm.lean.
// The short-run rules (a seam on a run of no pair or one pair, three 1s in a row, a last block of 3 or 1, landings
// on blocks of one or two cells or from one pair over a mark) are included and counted.
//
// usage: atm <0|1> <max rounds> [report every [max moves [b1,b2,...]]]
//   with a list of blocks the run starts at that round start, at step 0 (max moves -1: no limit); for tests
//   0 = 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA, 1 = 1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB
// Each report line gives the round, the exact step count, the width (sum of the blocks) and, over the rounds since
// the last report, the smallest first, middle and last block at a round start, the smallest first block and odd
// stretch at a sub-round opening, the shortest run opened on, and the deepest stack.  The end prints the counts
// of each move, histograms of log2(width / x) for the first block, last block, middle blocks and odd stretches,
// and the counts of quarter rounds (the bottom run opens and its sub-round ends in a split) and of their chains.
// With max moves it stops after that many moves, a run of plain gliders counted as one move (the function `fast` of
// lean/AtmFast.lean), and prints the state in Lean syntax: the states of `fast_kernel` and `fast_native`.
// Check: atm 0 68703 ends at step 999941489819780 with blocks 96712 126944 163209, as rsim.py and a plain run do.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
typedef long long ll; typedef unsigned __int128 u128;
struct It{ll n; char sep;};
static std::string s128(u128 x){ if(!x) return "0"; std::string s; while(x){ s.insert(s.begin(),'0'+(int)(x%10)); x/=10;} return s; }
int main(int argc,char**argv){
  int twin=atoi(argv[1]); ll maxr=atoll(argv[2]); ll every=argc>3?atoll(argv[3]):0; ll maxm=argc>4?atoll(argv[4]):-1, nmoves=0;
  std::vector<It> S; std::vector<ll> B={12,6}; bool frame=false; u128 steps=284; ll rounds=2;
  if(argc>5){ B.clear(); for(char*p=argv[5];*p;){ B.push_back(strtoll(p,&p,10)); if(*p==',') p++; } steps=0; rounds=0; }
  // statistics
  ll minob1=1LL<<62; ll nopen=0, nsub=0, maxdepth=0, minodd=1LL<<62, minrun=1LL<<62, minlast=1LL<<62, minb1=1LL<<62, minmid=1LL<<62, maxblocks=0;
  u128 cnt[16]={0}; ll small_b1[16]={0}; ll hist_run[16]={0}; ll hist_odd[16]={0};
  const char*deg=0; ll hb1[70]={0}, hodd[70]={0}, hlast[70]={0}, hmid[70]={0}; ll curw=18; ll nrs=0,nodd=0,nmid=0;
  auto lg=[&](ll x){ int k=0; ll q=curw/(x>0?x:1); while(q>1){q>>=1;k++;} return k; };
  // quarter rounds: the bottom run opens and its sub-round ends in a split, so the first block b comes back as (b+1)/4 rounded down
  ll ninner[4]={0,0,0,0};   // inner blocks of 2 and of 4 cells crossed (odd stretch 1 or 3 behind a mark)
  ll hsplit[16]={0}, hinner[16]={0}, hlater[16]={0}, hland[16]={0};
  ll cr[1024]={0}, sp[1024]={0}, crl[4]={0,0,0,0}, crr[4]={0,0,0,0};   // blocks entered by an odd stretch (crossLe of lean/Scale.lean) and first blocks at a split, below 1024; per size limit 21, 64, 256, 1023 the count and the last round
  // size of a round start (Wide of lean/Drop.lean): min(first block - 1, least later block - 4)
  ll hsize[70]={0}, hspw[70]={0}, hshr[70]={0}, dmin[20], psz=0; for(int i=0;i<20;i++) dmin[i]=1LL<<62;
  const int lim[4]={21,64,256,1023};   // small values: first block at a split, inner block crossed, least later block at an opening, block landed on
  ll nshort=0;   // moves by the short-run rules (a seam pop or split on a run of fewer than 1 or 2 pairs)
  ll pb=0, chain=0, maxchain=0, nqbad=0, hchain[64]={0}, c3[8]={0}; bool bopen=false, bsplit=false;
  auto bump=[&](ll k,ll j){ B[0]+=k; if(B.size()>1) B[1]+=3*j; else B.push_back(3*j); };
  while(true){
    if(nmoves==maxm){
      printf("LEAN ⟨["); for(size_t i=S.size();i-->0;) printf("(%lld, %s)%s",S[i].n,S[i].sep=='B'?".bot":S[i].sep=='M'?".mark":".seam",i?", ":"");
      printf("], %s, [",frame?"true":"false"); for(size_t i=0;i<B.size();i++) printf("%lld%s",B[i],i+1<B.size()?", ":""); printf("]⟩\n");
      printf("after %lld moves: round %lld, step %s\n",nmoves,rounds,s128(steps).c_str()); break;
    }
    nmoves++;
    if(!frame){
      if(S.empty()){
        if(pb){ c3[(pb&1)|(bopen?2:0)|(bsplit?4:0)]++; if(bsplit&&B[0]!=(pb+1)/4) nqbad++;
          if(bsplit){chain++; if(chain>maxchain){maxchain=chain; if(chain>=6){printf("chain of %lld quarter rounds ends at round %lld: first block %lld, width %lld\n",chain,rounds+1,B[0],curw); fflush(stdout);}}} else { hchain[chain<63?chain:63]++; chain=0; } }
        pb=B[0]; bopen=false; bsplit=false;
        rounds++;
        curw=0; for(ll b:B) curw+=b; nrs++; hb1[lg(B[0])]++; hlast[lg(B.back())]++; for(size_t i=1;i+1<B.size();i++){hmid[lg(B[i])]++; nmid++;}
        { ll z=B[0]-1; for(size_t i=1;i<B.size();i++) if(B[i]-4<z) z=B[i]-4; if(z<1) z=1; hsize[lg(z)]++; int k=0; if(psz>0){ ll q=psz/z; while(q>1){q>>=1;k++;} hshr[k]++; } psz=z; int e=0; for(ll r=rounds;r>=10;r/=10) e++; if(z<dmin[e]) dmin[e]=z; }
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
        nsub++; if(B[0]<minob1) minob1=B[0]; if(S.size()==1) bopen=true;
        ll m=S.back().n; if(m<minrun) minrun=m; if(m<16) hist_run[m]++;
        if(m<1){deg="open on an empty run";break;}
        if(B[0]<1){deg="open on an empty first block";break;}
        S.back().n-=1; S.push_back({1,'S'});
      }
      nopen++;
      { ll ml=1LL<<62; for(size_t q=1;q<B.size();q++) if(B[q]<ml) ml=B[q]; if(ml<16) hlater[ml]++; }
      if((ll)S.size()>maxdepth) maxdepth=S.size();
      size_t i=0; ll s=B[0]; ll nc=0; u128 tot=0;
      while(true){
        bool last=(i==B.size()-1);
        if((s&1) && !last){
          if(s<minodd) minodd=s; if(s<16) hist_odd[s]++; hodd[lg(s)]++; nodd++;
          if(B[i+1]<1024){ ll c=B[i+1]; cr[c]++; for(int k=0;k<4;k++) if(c<=lim[k]){ crl[k]=rounds; crr[k]++; } }
          if(i>=1 && s<=3) ninner[s]++;
          if(i>=1 && s+1<16) hinner[s+1]++;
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
          ll c=B[i+1]; if(c<1){deg="land on an empty block";break;}
          if(c<16) hland[c]++;
          bool one=false;   // one pair over a mark: the mark goes too and the run below opens
          if(S.back().n<0){ if(S.back().n==-1 && S.back().sep=='M'){ S.pop_back(); one=true; nshort++; } else {deg="land, short";break;} }
          if(c<3) nshort++;
          std::vector<ll> nb; nb.push_back(c);
          for(size_t q=i+2;q<B.size();q++) nb.push_back(B[q]);
          if(nb.size()>1) nb[1]+=3; else nb.push_back(3);
          B.swap(nb); steps+=8+3*nc+2*tot+6*(u128)c; cnt[1]++; if(one) goto opened_not_frame; break;
        }
        S.back().n+=s/2-4;
        if(S.back().n==-2 && S.back().sep=='M'){
          // a last block of 3 after a crossing: by the run under the mark (u pairs on sp) and what lies below it
          size_t z=S.size(); ll u=S[z-2].n; char sp=S[z-2].sep; ll bn=z>=3?S[z-3].n:-1; char bs=z>=3?S[z-3].sep:0;
          int fr=-1; ll add=0;
          if(u>=3){ S.pop_back(); S.back().n-=3; B.assign({1LL,9LL}); add=27; fr=1; }
          else if(u==2 && sp=='B'){ S.clear(); B.assign({1LL,9LL}); add=27; fr=0; }
          else if(u==2 && sp=='M'){ S.pop_back(); S.pop_back(); B.assign({1LL,9LL}); add=27; fr=0; }
          else if(u==2 && bn>=1){ S.pop_back(); S.pop_back(); S.back().n-=1; B.assign({2LL,9LL}); add=28; fr=1; }
          else if(u==2 && bn==0 && bs=='B'){ S.clear(); B.assign({2LL,9LL}); add=28; fr=0; }
          else if(u==2 && bn==0 && bs=='M'){ S.pop_back(); S.pop_back(); S.pop_back(); B.assign({2LL,9LL}); add=28; fr=0; }
          else if(u==1 && sp=='B'){ S.clear(); B.assign({9LL,3LL}); add=88; fr=0; }
          else if(u==1 && sp=='S' && bn>=2){ S.pop_back(); S.pop_back(); S.back().n-=2; B.assign({1LL,3LL,6LL}); add=28; fr=1; }
          else if(u==1 && sp=='S' && bn==1 && bs=='B'){ S.clear(); B.assign({1LL,3LL,6LL}); add=28; fr=0; }
          else if(u==1 && sp=='S' && bn==1 && bs=='M'){ S.pop_back(); S.pop_back(); S.pop_back(); B.assign({1LL,3LL,6LL}); add=28; fr=0; }
          else if(u==1 && sp=='S' && bn==0 && bs=='B'){ S.clear(); B.assign({3LL,9LL}); add=53; fr=0; }
          if(fr<0){deg="even end, short";break;}
          steps+=add+3*nc+2*tot; nshort++; if(fr) break; goto opened_not_frame;
        }
        if(S.back().n==-1 && S.back().sep=='M'){ S.pop_back(); B.assign({1LL,6LL}); steps+=18+3*nc+2*tot; nshort++; goto opened_not_frame; }
        if(S.back().n==-3 && S.back().sep=='M' && S[S.size()-2].n>=2){ S.pop_back(); S.back().n-=2; B.assign({4LL,3LL}); steps+=35+3*nc+2*tot; nshort++; break; }
        if(S.back().n<0){deg="even end, short";break;}
        B.assign({1LL,6LL}); steps+=18+3*nc+2*tot; cnt[2]++; break;
      }
      if(deg) break;
      frame=true; if((ll)S.size()>maxdepth) maxdepth=S.size();
      continue;
      opened_not_frame: continue;
    }
    ll r=S.back().n; char sep=S.back().sep;
    if(B.size()<2||B[0]<1||B[1]<1){deg="frame move with fewer than two blocks";break;}
    if(r>=2){
      ll j=r/2;   // j plain pops leave r mod 2
      S.back().n-=2*j; steps+=(u128)j*(10+6*(u128)B[0])+3*(u128)j*(u128)(j-1); bump(j,j); cnt[3]+=j; continue;
    }
    if(r==1){
      if(sep=='M'){ steps+=10+6*(u128)B[0]; S.pop_back(); bump(1,1); frame=false; cnt[4]++; continue; }
      if(sep=='S'){
        It&lo=S[S.size()-2];
        if(lo.n>=1){ steps+=11+6*(u128)B[0]; S.pop_back(); S.back().n-=1; bump(2,1); cnt[5]++; continue; }
        // the short-run rules: the run below is empty
        nshort++;
        if(lo.sep=='B'){ steps+=11+6*(u128)B[0]; S.clear(); bump(2,1); frame=false; continue; }
        if(lo.sep=='M'){ steps+=11+6*(u128)B[0]; S.pop_back(); S.pop_back(); bump(2,1); frame=false; continue; }
        if(S[S.size()-3].n<1){
          char s3=S[S.size()-3].sep;
          if(s3=='B'){ steps+=12+6*(u128)B[0]; S.clear(); bump(3,1); frame=false; continue; }
          if(s3=='M'){ steps+=12+6*(u128)B[0]; S.pop_back(); S.pop_back(); S.pop_back(); bump(3,1); frame=false; continue; }
          deg="seam pop on three empty runs";break;
        }
        steps+=12+6*(u128)B[0]; S.pop_back(); S.pop_back(); S.back().n-=1; bump(3,1); continue;
      }
      steps+=10+6*(u128)B[0]; S.pop_back(); bump(1,1); frame=false; cnt[6]++; continue;
    }
    if(sep=='M'){ steps+=9+6*(u128)B[0]; S.pop_back(); if(S.back().n<1){deg="mark pop on an empty run";break;} S.back().n-=1; bump(0,1); cnt[7]++; continue; }
    if(sep=='S'){
      It lo=S[S.size()-2];
      if(lo.n>=1){ if(B[0]<1024) sp[B[0]]++; hspw[lg(B[0])]++; }
      if(lo.n>=2){ if(B[0]<16) hsplit[B[0]]++; steps+=11; S.pop_back(); S.back().n-=2; if(S.size()==1) bsplit=true; B.insert(B.begin(),1); B[1]+=3; cnt[8]++; continue; }
      nshort++;
      if(lo.n==1){
        if(lo.sep=='B'){ steps+=11; S.clear(); B.insert(B.begin(),1); B[1]+=3; frame=false; continue; }
        if(lo.sep=='M'){ steps+=11; S.pop_back(); S.pop_back(); B.insert(B.begin(),1); B[1]+=3; frame=false; continue; }
        if(S[S.size()-3].n<1){
          char s3=S[S.size()-3].sep;
          if(s3=='B'){ steps+=12; S.clear(); B.insert(B.begin(),2); B[1]+=3; frame=false; continue; }
          if(s3=='M'){ steps+=12; S.pop_back(); S.pop_back(); S.pop_back(); B.insert(B.begin(),2); B[1]+=3; frame=false; continue; }
          deg="split on a run of 1 over two seams on empty runs";break;
        }
        steps+=12; S.pop_back(); S.pop_back(); S.back().n-=1; B.insert(B.begin(),2); B[1]+=3; continue;
      }
      if(lo.sep=='B'){ steps+=36+6*(u128)B[0]; S.clear(); bump(3,1); frame=false; continue; }
      if(lo.sep=='M' && S[S.size()-3].n>=4){ steps+=20; S.pop_back(); S.pop_back(); S.back().n-=3; B.insert(B.begin(),1); B[1]+=6; continue; }
      if(lo.sep=='S' && S.size()>=3){   // three 1s in a row
        It l3=S[S.size()-3];
        if(l3.n>=2){ steps+=12; S.pop_back(); S.pop_back(); S.back().n-=2; B.insert(B.begin(),{1LL,3LL}); continue; }
        if(l3.n==1 && l3.sep=='B'){ steps+=12; S.clear(); B.insert(B.begin(),{1LL,3LL}); frame=false; continue; }
        if(l3.n==1 && l3.sep=='M'){ steps+=12; S.pop_back(); S.pop_back(); S.pop_back(); B.insert(B.begin(),{1LL,3LL}); frame=false; continue; }
        if(l3.n==1 && S[S.size()-4].n>=1){ steps+=13; S.pop_back(); S.pop_back(); S.pop_back(); S.back().n-=1; B.insert(B.begin(),{2LL,3LL}); continue; }
        if(l3.n==0 && l3.sep=='B'){ steps+=37; S.clear(); B[0]+=3; B.insert(B.begin(),3LL); frame=false; continue; }
        deg="three 1s in a row on a short run"; break;
      }
      deg="split on an empty run over a mark on a short run"; break;
    }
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
  printf("rounds by (first block odd, bottom run opened, split on the bottom run):"); for(int i=0;i<8;i++) if(c3[i]) printf(" %d%d%d:%lld",i&1,(i>>1)&1,(i>>2)&1,c3[i]); printf("; quarter rounds whose next first block is not (b+1)/4 rounded down: %lld\n",nqbad);
  printf("chains of consecutive quarter rounds, length:count"); for(int i=0;i<64;i++) if(hchain[i]) printf(" %d:%lld",i,hchain[i]); printf("\n");
  printf("moves by the short-run rules: %lld\n",nshort);
  printf("inner blocks crossed: of 2 cells %lld, of 4 cells %lld\n",ninner[1],ninner[3]);
  printf("blocks crossed or entered by a crossing (value:count, below 1024, first 24 values):"); { int k=0; for(int i=0;i<1024&&k<24;i++) if(cr[i]){ printf(" %d:%lld",i,cr[i]); k++; } } printf("\n");
  for(int k=0;k<4;k++) printf("  of at most %d cells: %lld, last in round %lld\n",lim[k],crr[k],crl[k]);
  printf("first block at a split (value:count, below 1024, first 24 values):"); { int k=0; for(int i=0;i<1024&&k<24;i++) if(sp[i]){ printf(" %d:%lld",i,sp[i]); k++; } } printf("\n");
  { const char*nm[4]={"first block at a split","inner block crossed","least later block at an opening","block landed on"}; ll*h[4]={hsplit,hinner,hlater,hland};
    for(int k=0;k<4;k++){ printf("%s, values below 16:",nm[k]); for(int i=0;i<16;i++) if(h[k][i]) printf(" %d:%lld",i,h[k][i]); printf("\n"); } }
  printf("size of round starts, least per decade of rounds:"); for(int i=0;i<20;i++) if(dmin[i]<(1LL<<62)) printf(" 1e%d:%lld",i,dmin[i]); printf("\n");
  { const char*nm[3]={"log2(width/size) at round starts","log2(width/first block) at splits","log2(size before/size after) over one round"}; ll*h[3]={hsize,hspw,hshr};
    for(int k=0;k<3;k++){ printf("%s:",nm[k]); for(int i=0;i<70;i++) if(h[k][i]) printf(" %d:%lld",i,h[k][i]); printf("\n"); } }
  printf("sub-openings %lld, max stack items %lld, max blocks at a round start %lld, min middle block at a round start %lld, min last block %lld\n",nsub,maxdepth,maxblocks,minmid,minlast);
}
