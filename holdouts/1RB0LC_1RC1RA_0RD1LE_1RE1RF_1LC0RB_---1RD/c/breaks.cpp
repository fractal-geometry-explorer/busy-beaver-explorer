// Runs 1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD on its breaks only (README, "Data and breaks").
// Every other cell of the tape is a 1 except at a few breaks; a pass of the head over a stretch without a break moves its
// free bits by two cells and complements them (lean/Breaks.lean, left_pass and right_pass), so a round trip leaves it
// unchanged and is skipped.  Around a break, and at both ends, the plain table is run on a window that is widened when needed.
//
// usage: g++ -O2 -o breaks breaks.cpp
//   ./breaks R0 N 0        N round trips from the right end, starting at the first record >= R0 in state E; prints the tape
//   ./breaks R0 N 1        the positions of the breaks at every power of two of round trips
//   ./breaks R0 N 2        the bits around the left end before and after every birth
//   ./breaks R0 N 3 LEN    a shortened tape: whenever it is LEN + 400 cells long with the last break far from the end, 800
//                          cells are cut off at the right and the last 400 replaced by (1101)^100.  Not the machine's
//                          own run; it shows many births in a short time
//   ./breaks R0 N 4 [LEN SEED P1 P2]   at every birth the bits right of the counter, "|" for a break (first 900 letters).
//                          With LEN the tape is shortened as in mode 3, but random words 10 (P1 percent), 110 (P2 percent)
//                          and 1110 are written in at the right
//   ./breaks R0 N 5        run the plain table alongside and compare the whole tape after every round trip
// STOP HALT would be printed if a window halted.  Memory: 4 N bytes.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <map>
#include <algorithm>
using namespace std; typedef long long ll; typedef unsigned char u8;
static const int WR[6][2]={{1,0},{1,1},{0,1},{1,1},{1,0},{9,1}},MV[6][2]={{1,-1},{1,1},{1,-1},{1,1},{-1,1},{0,1}},NX[6][2]={{1,2},{2,0},{3,4},{4,5},{2,1},{0,3}};
static u8*T; static ll cur; static unsigned long long rs_=1; static int P1=-1,P2=0;
static unsigned rnd(){rs_^=rs_<<13;rs_^=rs_>>7;rs_^=rs_<<17;return rs_>>20;}
 static ll CUT=0; ll lo,hi; // cells lo..hi-1 ; T[lo] data, T[hi-1] lattice
vector<ll> L,R; // L: kinks left of head (increasing), R: kinks right of head, stack (back = nearest)
ll events=0,ret=0,births=0;
int W=30; int wmax=30; ll retry=0; static u8 t[1<<20]; static ll kb[1<<16];
static void die(const char*s){printf("STOP %s births %lld ret %lld ev %lld len %lld kinks %zu %zu\n",s,births,ret,events,hi-lo,L.size(),R.size());exit(1);}
// load P cells c[0..n) data at 0: outputs canonical kink offsets
static int loadP(const u8*c,int n,ll*out){int k=0;int i=0,seg=0;while(1){while(i+1<n&&c[i+1]==1)i+=2; if(i+1>=n){return i>=n?k:-k-1000000;} int j=i;while(j>seg-1&&c[j]==1){j-=2;} if(j<seg)die("load");out[k++]=j;seg=j+1;i=seg;}}
// goL: head at kink L.back() (carry E). goR: head inside a segment, next kink R.back()
map<string,ll> birthlog; ll lastnew=0;
static char ev(int kind,ll pos){ // kind 1: from right at kink pos ; 0: from left, d-start at pos (data cell) ; 2 left end
  events++;
  // window
  ll a,b; int li=L.size(); 
  if(kind==1){ // left cells .. pos
    ll p=pos; ll cov=0; li=(int)L.size()-1; ll seg=li>0?L[li-1]+1:lo; 
    while(1){ if(p-seg>=2*(W-cov)){ll x=2*(W-cov);a=p-x; a=seg+((a-seg)/2)*2;break;} cov+=(p-seg)/2+1; if(li==0){a=lo;break;} li--; p=L[li]; seg=li>0?L[li-1]+1:lo; }
  }else if(kind==0){ ll p=pos; ll cov=0; li=(int)L.size(); ll seg=li>0?L[li-1]+1:lo; 
    while(1){ if(p-seg>=2*(W-cov)){ll x=2*(W-cov);a=p-x;a=seg+((a-seg)/2)*2;break;} cov+=(p-seg)/2+1; if(li==0){a=lo;break;} li--; p=L[li]; seg=li>0?L[li-1]+1:lo; }
  }else a=lo;
  // right part start
  ll rs= kind==1?pos+1:(kind==0?pos:lo);
  int ri=(int)R.size()-1; ll cov=0; ll s=rs; int WW=kind==2?3*W:W; bool first=true;
  while(1){ ll e= ri>=0?R[ri]:hi-2; // last data cell of the segment
    ll n=(e-s)/2+1; if(kind==2&&first){} else {if(cov+n>WW&&!(first&&kind==0)){ b=s+2*max(1LL,(ll)WW-cov); break;} cov+=n;}
    first=false; if(ri<0){b=hi;break;} s=R[ri]+1; ri--; }
  bool lend=a==lo,rend=b==hi;
  int pad=lend?24:0; int m=0; for(int i=0;i<pad;i++)t[m++]=0;
  // left physical
  ll lefte= kind==1?pos:(kind==0?pos-1:lo-1); // last untouched cell
  if(kind!=2){memcpy(t+m,T+a,lefte-a+1);m+=lefte-a+1;}
  int h,q,Rx;
  if(kind==0){t[m++]=1;t[m++]=1;h=m;q=0;}else{t[m++]=0;h=m-1;q=4;}
  // right Q cells: iterate segments
  {int rj=(int)R.size()-1; ll x=rs; bool fd=(kind==0); Rx=h; bool got=false,newseg=false;
   // for kind1: segment begins right after the kink L.back(): cells 1 x 1 x ; for kind0 starts with data directly
   while(x<b){ if(!fd&&!newseg)t[m++]=1; fd=false;newseg=false; t[m++]=1-T[x];
     if(rj>=0&&x==R[rj]){ if(!got&&kind!=1){Rx=m;got=true;} x+=1; rj--; newseg=true;} else x+=2; }
   if(kind==1)Rx=h;
  }
  int base=m; if(rend){for(int i=0;i<60;i++)t[m++]=0;}
  int l=h,r=h;char out=0; ll n=0;
   while(1){int c=t[h];if(WR[q][c]==9){die("HALT");} t[h]=WR[q][c];h+=MV[q][c];q=NX[q][c];
    if(h<1||h>=m-2){ if(W>100000)die("edge"); W*=2; retry++; if(W>wmax)wmax=W; events--; char x=ev(kind,pos); W=30; return x;}
    if(kind!=2&&h<l&&q==4&&t[h]==0){ ll ab=a+(h-1-pad); // absolute of h-1, untouched
      // find segment containing ab
      if(ab>=lo){int j=L.size(); if(kind==1){} while(j>0&&L[j-1]>=ab)j--; ll seg=j>0?L[j-1]+1:lo; 
        bool isk=(j<(int)L.size()&&L[j]==ab);
        if(t[h-1]==1&&((ab-seg)&1)){out='L';break;} if(t[h-1]==0&&isk){out='K';break;} }
    }
    if(h>r&&h>Rx&&q==0&&t[h-1]==1&&t[h-2]==1&&t[h+1]==1){out='R';break;}
    if(h<l)l=h;if(h>r)r=h; if(++n>1000000)die("loop");
  }
  // write back
  static u8 w[1<<20]; int wn=0;
  while(!R.empty()&&R.back()<b)R.pop_back();
  if(out!='R'){
    ll ab=a+(h-1-pad); while(!L.empty()&&L.back()>ab)L.pop_back();
    int e= rend? max(r,base-1)+1 : base; if(rend)while(t[e-1]==0)e--;
    // Q cells h+1.. e : 1 x 1 x ...
    ll x=ab+1; int i=h+1; vector<ll> nk;
    if(t[i]!=1)die("q0"); i++;
    while(1){ if(i>=e){if(!rend)die("qend"); t[i]=0;} w[wn]=1-t[i]; if(i+1>=e){w[wn+1]=1;wn+=2;break;} if(t[i+1]==1){w[wn+1]=1;wn+=2;i+=2;} else {nk.push_back(x+wn);wn+=1;i+=1;} }
    if(!rend&&x+wn!=b){die("len L");}
    memcpy(T+x,w,wn); if(rend)hi=x+wn; for(int j=(int)nk.size()-1;j>=0;j--)R.push_back(nk[j]);
  }else{
    int s0=pad; ll na=a; if(lend){int i=0;while(t[i]==0)i++; s0=i-1; na=a-(pad-s0);if(kind==2)births++;}
    int e=h-2; int k=loadP(t+s0,e-s0,kb); if(k<0)die("loadP");
    while(!L.empty()&&L.back()>=a)L.pop_back();
    memcpy(T+na,t+s0,e-s0); if(lend)lo=na; for(int j=0;j<k;j++)L.push_back(na+kb[j]);
    ll x=na+(e-s0); ll x0=x; int i=h; int en=rend?max(r,base-1)+1:base; if(rend)while(t[en-1]==0)en--; vector<ll>nk;
    while(1){ if(i>=en){if(!rend)die("rend"); t[i]=0;} T[x]=1-t[i]; if(i+1>=en){T[x+1]=1;x+=2;break;} if(t[i+1]==1){T[x+1]=1;x+=2;i+=2;} else {nk.push_back(x);x+=1;i+=1;} }
    if(!rend&&x!=b){die("len R");} if(rend)hi=x; for(int j=(int)nk.size()-1;j>=0;j--)R.push_back(nk[j]);
    cur=x0;
  }
  return out;
}
 
int main(int c,char**v){ ll r0=atoll(v[1]),N=atoll(v[2]); int mode=atoi(v[3]); if(c>4)CUT=atoll(v[4]); if(c>7){rs_=atoll(v[5])*7919+1;P1=atoi(v[6]);P2=atoi(v[7]);}
 size_t cap=CUT?400000000ull:4*N+r0*3+100000; vector<u8> buf(cap,0); T=buf.data()+(CUT?200000000ull:20000);
 {// direct run until record r0 in state E
  ll h=0,l=0,H=0,rec=0;int q=0; while(1){int b=T[h];T[h]=WR[q][b];ll m=MV[q][b];q=NX[q][b];h+=m;if(h<l)l=h;if(h>H){H=h;rec++;if(rec>=r0&&q==4)break;}} lo=l;hi=H;
  int k=loadP(T+lo,hi-lo,kb); if(k<0)die("init");for(int i=0;i<k;i++)L.push_back(lo+kb[i]); }
 vector<u8> pb; u8*pt=nullptr; ll ph=0,pl=0,pH=0,cmp=0; int pq=0;
 if(mode==5){pb.assign(cap,0);pt=pb.data()+(T-buf.data());}
 while(ret<N){ // trip
  bool goL=true;
  while(1){
   if(goL){ if(L.empty()){ if(mode==2){printf("birth %lld ret %lld before:",births,ret);ll p=lo;for(int j=(int)R.size()-1;j>=0&&j>=(int)R.size()-4;j--){printf(" %lld:",(R[j]-p)/2+1);if(R[j]-p<80||true)for(ll x=max(p,R[j]-60);x<=R[j];x+=2)putchar('0'+T[x]);p=R[j]+1;}puts("");}
        if(mode==4){string k;ll p=lo;for(int j=(int)R.size()-1;j>=-1&&k.size()<1000;j--){ll e=j>=0?R[j]:hi-2;if(p!=lo){for(ll x=p;x<=e;x+=2)k+=char('0'+T[x]);k+='|';}p=e+1;}printf("B %lld %s\n",births,k.substr(0,900).c_str());}
       if(CUT&&mode==3){string k;ll p=lo;int nb=0;for(int j=(int)R.size()-1;j>=0&&nb<3;j--,nb++){if(nb){for(ll x=p;x<=R[j]&&x<p+100;x+=2)k+=char('0'+T[x]);k+='|';}p=R[j]+1;}if(!birthlog.count(k)&&birthlog.size()<200000)lastnew=births;birthlog[k]++;}
        ev(2,lo); goL=false;
        if(mode==2){printf("   after:");ll p=lo;for(size_t j=0;j<L.size();j++){printf(" %lld:",(L[j]-p)/2+1);for(ll x=max(p,L[j]-60);x<=L[j];x+=2)putchar('0'+T[x]);p=L[j]+1;}printf(" | ");for(ll x=p;x<p+40;x+=2)putchar('0'+T[x]);puts("");}
        continue;}
      char o=ev(1,L.back()); if(o=='R')goL=false; }
   else { ll seg=L.empty()?lo:L.back()+1; 
      if(R.empty()&&(hi-seg)/2>=6){ T[hi]=1;T[hi+1]=1;T[hi+2]=0;T[hi+3]=1;hi+=4;ret++; if(CUT&&P1>=0&&hi-lo>CUT+400&&hi-seg>2300){ hi-=800; ll y=hi-1200,e=hi-240; if((y-seg)&1)y++;
        while(y<e-8){int x=rnd()%100,k=x<P1?1:x<P1+P2?2:3; while(k--){T[y]=1;T[y+1]=1;y+=2;} T[y]=0;T[y+1]=1;y+=2;}
        while(y<hi-3){T[y]=1;T[y+1]=1;T[y+2]=0;T[y+3]=1;y+=4;} hi=y; }
      else if(CUT&&P1<0&&hi-lo>CUT+400&&hi-seg>1300){ hi-=800; for(ll y=hi-400;y<hi;y+=4){T[y]=1;T[y+1]=1;T[y+2]=0;T[y+3]=1;} } break;}
      ll e=R.empty()?hi-2:R.back(); ll p=e-14; if(p<cur)p=cur; if(p<cur)p=cur; if((e-p)&1)p++; if(p<cur)die("cur"); 
      char o=ev(0,p); goL=(o!='R'); }
  }
  if(mode==5){ // plain run up to the record in state E at which its tape has the same length
   while(1){int b=pt[ph];ll m=MV[pq][b];pt[ph]=WR[pq][b];pq=NX[pq][b];ph+=m;if(ph<pl)pl=ph;
    if(ph>pH){pH=ph;if(pq==4&&pH-pl>=hi-lo)break;}}
   if(pH-pl!=hi-lo||memcmp(pt+pl,T+lo,hi-lo)){printf("DIFFERENT at round trip %lld\n",ret);return 1;} cmp++; }
  if(mode==1&&(ret&(ret-1))==0){printf("ret %lld ev %lld len %lld births %lld kinks:",ret,events,hi-lo,births);for(ll x:L)printf(" %lld",x-lo);puts("");}
 }
 // final check dump
 if(mode==0){for(ll i=lo;i<hi;i++)putchar('0'+T[i]);puts("");}
 if(mode==5)printf("tape identical to the plain run at %lld of %lld round trips\n",cmp,ret);
 printf("max window %d retries %lld\n",wmax,retry); if(CUT&&mode==3){printf("distinct births %zu last new at %lld\n",birthlog.size(),lastnew);vector<pair<ll,string>>q;for(auto&x:birthlog)q.push_back({-x.second,x.first});sort(q.begin(),q.end());for(size_t i=0;i<q.size()&&i<12;i++)printf("%lld %s\n",-q[i].first,q[i].second.c_str());}
 printf("done ret %lld ev %lld len %lld births %lld kinks %zu\n",ret,events,hi-lo,births,L.size());
}
