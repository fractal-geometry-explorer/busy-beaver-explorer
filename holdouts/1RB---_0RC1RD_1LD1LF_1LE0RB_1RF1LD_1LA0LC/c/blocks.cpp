// The run of 1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC, one full sweep at a time, by the block map of lean/Blocks.lean
// (sweep_run), from the blocks 1 1 7 7 7 1 of step 603.  Stops if the stack runs empty.
// "fuel" is the row of single 1s at the right end (the reserve); it is a counter, the blocks inside are a list, right to left.
//   g++ -O2 -o blocks blocks.cpp && ./blocks SWEEPS SECONDS
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u; typedef long long ll;
int main(int c,char**a){ ll N=atoll(a[1]); double lim=atof(a[2]);
 vector<u> x={7,7,7,1,1}; ll T=1; // 1 1 7 7 7 1
 vector<u> y; ll n=0; auto t0=chrono::steady_clock::now(); double worst=1e18; ll wn=0,maxq=0; ll hist[64]={0}; ll next=1000;
 for(;n<N;n++){
  ll B=T+2,low=B; y.clear(); y.reserve(x.size()*2+64); bool C=true; size_t i=0,L=x.size();
  auto op=[&](ll q){ 
   if(C){ ll need=q+1; ll a=2*q+2; while(need&&!y.empty()){a+=y.back()+1;y.pop_back();need--;} if(need){ if(B<need){printf("UNDERFLOW at sweep %lld (B %lld need %lld)\n",n,B,need);exit(0);} B-=need;a+=2*need; if(B<low)low=B;} y.push_back(a); }
   else { y.back()-=1; for(ll k=0;k<=q;k++)y.push_back(1);} C=!C; };
  while(i<L){ u b=x[i++]; ll m=(b-1)/2; // b>=3
   for(ll k=1;k<m;k++)op(0);
   ll z=0; while(i<L&&x[i]==1){z++;i++;} op(1+z); if(1+z>maxq)maxq=1+z; }
  if(!C)y.back()+=1;
  ll loss=T+2-low; hist[min(63LL,loss)]++; double mar=(double)low/(T+2); if(n>200&&mar<worst){worst=mar;wn=n;}
  // tail of single 1s
  size_t k=0; while(k<y.size()&&y[k]==1)k++; T=B+k; x.assign(y.begin()+k,y.end());
  double s=0; if(n==next||n+1==N||(n%64==0&&(s=chrono::duration<double>(chrono::steady_clock::now()-t0).count())>lim)){ __int128 cells=2*T; u mx=0; for(u b:x){cells+=b+1;mx=max(mx,b);} s=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
   printf("sweep %lld fuel %lld inner blocks %zu cells %lld largest %u longest row so far %lld worst low/fuel %.4f at %lld  %.1fs\n",n,T,x.size(),(ll)cells,mx,maxq-1,worst,wn,s);fflush(stdout); if(n==next)next*=2; if(s>lim)break; }
 }
 printf("greatest dip of the fuel within a sweep:"); for(int i=0;i<64;i++)if(hist[i])printf(" %d:%lld",i,hist[i]); puts("");
}
