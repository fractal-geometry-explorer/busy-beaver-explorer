/* vcycle.c (8 December 2026): the list map of lean/Cycle.lean on run-length coded lists, one overflow cycle at a time.

   An overflow is a left-end visit whose runs are all even.  Its overflow vector V = v0 v1 ... v(k-1) a stands for the
   list 2^v0 4 2^v1 4 ... 4 2^a (runs of the left-end visit, 2^v = v runs of 2); an even run 2j+2 with j >= 2 is read
   as a 4 followed by j-1 entries -1 (a timer of -1 words, see README, section of 8 December 2026).
   From V the program applies the overflow law (ovfL of lean/OverflowLaw.lean, extended to isolated -1 entries by the
   formula checked in py/sixlaw.py), then rounds (scanF) until the next overflow, and prints its vector.

   build: gcc -O2 -o vcycle c/vcycle.c
   usage: MAXC=40 ./vcycle V...        (MAXC cycles; prints "c rounds=R V: ...", "SIX at cycle c" before an
                                         overflow that has a run of 6 or more, "UNMODELED" if two -1 entries are adjacent)
   e.g.   MAXC=40 ./vcycle 6            (blank tape: the first overflow is 2^6)
          MAXC=40 ./vcycle 2            (start in state B, the twin's question)                                     */
// RLE list map: one overflow cycle on overflow vectors.
// input: v0 v1 ... v_{k-1} a   (overflow list 2^v0 4 2^v1 4 ... 4 2^a), prints next overflow vector or BAD
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
typedef struct {ll v,c;} E;
// list stored reversed: L[n-1] is the front
static E *L,*T; static ll n,cap;
static void pushback_front(ll v,ll c){ // add at front
  if(c<=0) return;
  if(n>0 && L[n-1].v==v){L[n-1].c+=c;return;}
  if(n>=cap){cap*=2;L=realloc(L,cap*sizeof(E));T=realloc(T,cap*sizeof(E));}
  L[n].v=v;L[n].c=c;n++;
}
static ll tn;
static void out(ll v,ll c){ if(c<=0)return; if(tn>0&&T[tn-1].v==v){T[tn-1].c+=c;return;} T[tn].v=v;T[tn].c=c;tn++; }
// one round; returns 1 if round, 0 if no odd run (list unchanged)
static int round_(void){
  // find first odd entry
  ll i; for(i=n-1;i>=0;i--) if(L[i].v&1) break;
  if(i<0) return 0;
  tn=0; out(2,1);
  ll j;
  for(j=n-1;j>i;j--){ ll v=L[j].v,c=L[j].c; ll jj=(v-2)/2; if(jj==0) out(2,c); else { for(ll t=0;t<c;t++){out(1,jj);out(2,1);} } }
  // odd entry i
  ll v=L[i].v,c=L[i].c,k=v/2;
  out(1,k);
  ll rest_start; // index from which to copy (descending)
  if(c>1){ out(v+1,1); out(v,c-2); rest_start=i-1; }
  else { if(i-1>=0){ out(L[i-1].v+1,1); L[i-1].c-=1; rest_start=(L[i-1].c>0)?i-1:i-2; } else { out(1,1); rest_start=-1; } }
  // rebuild: L = T (front first) ++ L[rest_start..0]
  ll keep=rest_start+1; n=keep; // L[0..keep-1] stays
  for(ll t=tn-1;t>=0;t--) pushback_front(T[t].v,T[t].c);
  return 1;
}
static void setlist(E*a,ll m){ n=0; for(ll t=m-1;t>=0;t--) pushback_front(a[t].v,a[t].c); }
int main(int argc,char**argv){
  cap=1<<20; L=malloc(cap*sizeof(E)); T=malloc(cap*sizeof(E));
  int k=argc-2; ll*v=malloc(sizeof(ll)*(k+1)); for(int i=0;i<=k;i++) v[i]=atoll(argv[i+1]);
  ll maxc=getenv("MAXC")?atoll(getenv("MAXC")):20;
  for(ll cyc=0;cyc<maxc;cyc++){
    // overflow output, right-to-left fold (supports isolated -1 entries = runs of 6)
    E *a=malloc(sizeof(E)*(8*(k+2)+16)); ll m=0; // a[m-1] is the FIRST element (stack top)
    #define PUSH(val,cc) do{ ll _v=(val),_c=(cc); if(_c>0){ if(m>0&&a[m-1].v==_v)a[m-1].c+=_c; else {a[m].v=_v;a[m].c=_c;m++;} } }while(0)
    #define TT() do{ if(m==0){PUSH(1,1);} else { ll _w=a[m-1].v; a[m-1].c--; if(a[m-1].c==0)m--; PUSH(_w+1,1);} }while(0)
    ll aa=v[k]; int vk=k; int pend=0, unm=0;
    if(aa>=1){ PUSH(1,2); PUSH(2,aa-1); }
    else { if(k==0){ PUSH(1,1);PUSH(2,1);PUSH(1,1); vk=-1; } else { if(v[k-1]<0) unm=1; PUSH(1,1);PUSH(2,1);PUSH(1,1);PUSH(2,v[k-1]); vk=k-1; } }
    for(int i=vk-1;i>=0 && vk>=0;i--){
      if(v[i]==-1){ if(pend) unm=1; pend=1; continue; }
      if(pend){ TT(); TT(); PUSH(2,1); PUSH(1,1); PUSH(2,v[i]); pend=0; }
      else { TT(); PUSH(1,2); PUSH(2,v[i]); }
    }
    if(pend) unm=1;
    if(vk>=0){ TT(); PUSH(1,2); }
    if(unm){ printf("UNMODELED overflow V:"); for(int i=0;i<=k;i++) printf(" %lld",v[i]); printf("\n"); return 0; }
    // reverse a into front-first order
    for(ll i=0;i<m/2;i++){ E t=a[i]; a[i]=a[m-1-i]; a[m-1-i]=t; }
    setlist(a,m); free(a);
    ll rounds=0;
    while(round_()) rounds++;
    // overflow: all runs even; run 2j+2 (j>=2) -> group end then (j-1) entries -1
    ll nk=0; ll *nv=malloc(sizeof(ll)*(4*n+4)); ll cur=0; int bad=0;
    for(ll t=n-1;t>=0;t--){ ll r=L[t].v; if(r==2) cur+=L[t].c; else if(r%2==0 && r>=4){ for(ll q=0;q<L[t].c;q++){ nv[nk++]=cur; cur=0; for(ll z=0;z<(r-4)/2;z++) nv[nk++]=-1; } } else {bad=1;break;} }
    if(bad){ printf("BAD rounds=%lld\n",rounds); return 0; }
    { int big=0; for(ll t=0;t<n;t++) if(L[t].v>=6) big=1; if(big) { printf("SIX at cycle %lld:",cyc); for(ll t=n-1;t>=0;t--) if(L[t].v>=6) printf(" run%lld",L[t].v); printf("\n"); } }
    nv[nk]=cur; free(v); v=nv; k=nk;
    printf("%lld rounds=%lld V:",cyc,rounds); for(int i=0;i<=k;i++) printf(" %lld",v[i]); printf("\n"); fflush(stdout);
  }
}
