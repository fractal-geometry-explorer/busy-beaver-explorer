// The run as a list of small whole numbers (README, "Lifetimes"): follows it until a block of irregular length runs out between two walls.
//   g++ -O2 -o /tmp/life c/lifetimes.cpp; /tmp/life MAXVISITS MAXBLOCKS [FILE [VISIT]]
// Every inner block i (0, 1, ...) has R = 6*4^(i-1)*y + o; y falls by 1 per move of the first wall; at y = 0 the block goes away and all y
// to its right are multiplied by 4.  FILE gets the list at VISIT (or at the end): "visit L n1 phi off g", then "r y o" per inner block, then
// the last wall.  L: 0 = '', 1 = '10', 2 = '110'.  Visits are counted from step 59,567 as in py/odometer/visits.py.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <functional>
typedef __int128 I; typedef long long ll;
using namespace std;
const I INF=((I)1)<<120;
int S; vector<I> mn; vector<I> lb; vector<unsigned char> ls; // e -> 4^ls e + lb
static inline void app(int x,int s,I b){ if(mn[x]>=INF) return; mn[x]=(mn[x]<<(2*s))+b; if(mn[x]>INF/16&&mn[x]<INF){puts("OVERFLOW");exit(1);} lb[x]=(lb[x]<<(2*s))+b; ls[x]+=s; if(ls[x]>50){puts("lazy");exit(1);} }
static inline void push(int x){ if(ls[x]||lb[x]){app(2*x,ls[x],lb[x]);app(2*x+1,ls[x],lb[x]);ls[x]=0;lb[x]=0;} }
void suf(int x,int l,int r,int a,I b){ // apply 4e+b to [a,S)
  if(a<=l){ if(mn[x]<INF) app(x,1,b); return;} if(a>r||mn[x]>=INF) return; push(x); int m=(l+r)/2; suf(2*x,l,m,a,b); suf(2*x+1,m+1,r,a,b); mn[x]=min(mn[2*x],mn[2*x+1]);}
void setv(int x,int l,int r,int p,I v){ if(l==r){mn[x]=v;ls[x]=0;lb[x]=0;return;} push(x); int m=(l+r)/2; if(p<=m) setv(2*x,l,m,p,v); else setv(2*x+1,m+1,r,p,v); mn[x]=min(mn[2*x],mn[2*x+1]);}
I getv(int p){ int x=1,l=0,r=S-1; while(l<r){push(x);int m=(l+r)/2; if(p<=m){x=2*x;r=m;} else {x=2*x+1;l=m+1;}} return mn[x]; }
int firstmin(I v){ int x=1; while(x<S){push(x); x=mn[2*x]<=v?2*x:2*x+1;} return x-S; }
string str(I x){ if(x<0) return "-"+str(-x); string s; do{s=char('0'+(int)(x%10))+s;x/=10;}while(x>0); return s; }
int main(int c,char**a){
  ll MV=atoll(a[1]); int cap=atoi(a[2]); S=1; while(S<cap) S*=2;
  mn.assign(2*S,INF); lb.assign(2*S,0); ls.assign(2*S,0);
  // block b sits between wall W[b] and the next wall; element b carries the wall on its LEFT: r[b]; the last wall is r of element nb (not yet born)
  vector<int> r(S+1,0), prv(S+1,-1), nxt(S+1,-1); vector<signed char> o(S+1,0);
  I T=0; int nb=0;
  // start: L='', n1=1, walls 2,1, R0=78 -> y0=52, c=72 -> g: 72/(6*4^0)=12
  r[0]=2; r[1]=1; setv(1,0,S-1,0,52); nb=1; prv[1]=0; nxt[0]=1; int head=0; // nb = element being born, its left wall is the last wall
  I g0=T-12; int L=0; /*0 '',1 '10',2 '110'*/ I n1=1; int phi=1; int off=0; ll vis=0; // c = 72 = 6*12 + 0
  I g=12; I gT=0; // g at time gT
  ll dele=0; ll front=0;
  function<void(const char*)> dump0; auto adv=[&](){ // process deletions up to time T
    while(mn[1]<=T){ int j=firstmin(T); if(getv(j)!=T){ printf("late %d\n",j); exit(1);} 
      if(o[j]){ int p=prv[j],n=nxt[j]; printf("ODD-BETWEEN vis %lld el %d off %d rl %d rr %d L %d n1 %s phi %d head %d nb %d\n",vis,j,o[j],r[j],r[n],L,str(n1).c_str(),phi,head,nb); if(c>3) dump0(a[3]); exit(0);}
      int n=nxt[j]; setv(1,0,S-1,j,INF); dele++;
      if(j+1<S) suf(1,0,S-1,j+1,-3*T); g=(g+(T-gT))*4; gT=T;
      // merge: walls j and n -> r[n]+=r[j]; element n now has left wall merged
      r[n]+=r[j]; int p=prv[j]; prv[n]=p; if(p>=0) nxt[p]=n; else head=n; }
  };
  auto dump=[&](const char*fn){ FILE*f=fopen(fn,"w"); fprintf(f,"%lld %d %s %d %d %s\n",vis,L,str(n1).c_str(),phi,off,str(g+T-gT).c_str()); for(int j=head;j!=nb;j=nxt[j]) fprintf(f,"%d %s %d\n",r[j],str(getv(j)-T).c_str(),o[j]); fprintf(f,"%d\n",r[nb]); fclose(f); };
  dump0=dump; ll dv=c>4?atoll(a[4]):-1;
  auto pop=[&](){ // first wall gone: first inner block becomes the first block
    int j=head; if(j==nb){puts("last wall folded");exit(1);} I y=getv(j)-T; if(y%2!=0){puts("y mod 2");exit(1);} n1=3*(y/2)+o[j];
    setv(1,0,S-1,j,INF); if(j+1<S) suf(1,0,S-1,j+1,-3*T); g=(g+(T-gT))*4; gT=T; head=nxt[j]; prv[head]=-1;
    front++; printf("FRONT vis %lld n1 %s mod4 %d mod256 %d off %d L %d phi %d walls r %d %d %d elems %lld births %d\n",vis,str(n1).c_str(),(int)(n1%4),(int)(n1%256),o[j],L,phi,r[head],nxt[head]>=0?r[nxt[head]]:0,(nxt[head]>=0&&nxt[nxt[head]]>=0)?r[nxt[nxt[head]]]:0,(ll)nb-dele-front,nb); fflush(stdout); };
  while(vis<MV){
    bool zig=false,neutral=false; 
    if(n1==0){ T+=2; zig=true; int nr=L==2?r[head]:r[head]-1; L=L==2?1:2; r[head]=nr; }
    else { n1-=1; T+=4;
      if(L==2) L=0;
      else if(L==1){ if(n1>=1){L=0;n1-=1;} else {zig=true;neutral=true; r[head]-=1; printf("FOLD10 vis %lld phi %d r %d\n",vis+1,phi,r[head]);} }
      else { zig=true; if(n1>=1){L=1;n1-=1;} else {L=2; r[head]-=1;} } }
    if(r[head]==0){ // the block next to it may also be at zero only if y=0
      pop(); }
    adv();
    if(zig){ vis++;
      if(neutral) phi^=1;
      else if(phi==0){ off+=1; phi=1; }
      else { g+=T-gT; gT=T; if(nb+2>=S){puts("cap");break;} setv(1,0,S-1,nb,T+g); o[nb]=off; if(off) printf("ODD BORN vis %lld el %d off %d g %s\n",vis,nb,off,str(g).c_str());
        r[nb+1]=1; prv[nb+1]=nb; nxt[nb]=nb+1; nb++; g=0; off=-1; phi=0; } }
    if(zig&&vis==dv){dump(a[3]);return 0;}
    if(vis%(MV/10?MV/10:1)==0&&zig) {printf("vis %lld births %d deleted %lld n1 %s\n",vis,nb,dele,str(n1).c_str());fflush(stdout);}
  }
}
