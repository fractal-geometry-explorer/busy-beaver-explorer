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
    // overflow output: [1,1] T(2^v0 1 1 T(2^v1 1 1 ... T(2^{a-1} 1 1)))  (a>=1) ; a==0: last group 2^{v_{k-1}} 1 2 1
    E *a=malloc(sizeof(E)*(4*(k+2)+8)); ll m=0; int pend=1; ll aa=v[k];
    #define EM(val,cc) do{ ll _v=(val),_c=(cc); if(_c>0){ if(pend){ if(m>0&&a[m-1].v==_v+1)a[m-1].c++; else {a[m].v=_v+1;a[m].c=1;m++;} _c--; pend=0;} if(_c>0){ if(m>0&&a[m-1].v==_v)a[m-1].c+=_c; else {a[m].v=_v;a[m].c=_c;m++;} } } }while(0)
    a[0].v=1;a[0].c=2;m=1; pend=1;
    if(k==0 && aa==0){ m=0; a[0].v=1;a[0].c=1;a[1].v=2;a[1].c=1;a[2].v=1;a[2].c=1;m=3; }
    else {
      for(int i=0;i<k;i++){ EM(2,v[i]); if(aa==0&&i==k-1){ EM(1,1);EM(2,1);EM(1,1);} else {EM(1,2); pend=1;} }
      if(aa>0){ EM(2,aa-1); EM(1,2); }
    }
    setlist(a,m); free(a);
    ll rounds=0;
    while(round_()) rounds++;
    // overflow: check all 2/4, read vector front to back
    ll nk=0; ll *nv=malloc(sizeof(ll)*(n+2)); ll cur=0; int bad=0;
    for(ll t=n-1;t>=0;t--){ if(L[t].v==2) cur+=L[t].c; else if(L[t].v==4){ for(ll q=0;q<L[t].c;q++){ nv[nk++]=cur; cur=0;} } else {bad=1;break;} }
    if(bad){ printf("BAD rounds=%lld list:",rounds); for(ll t=n-1;t>=0&&t>n-40;t--) printf(" %lld^%lld",L[t].v,L[t].c); printf("\n"); return 0; }
    nv[nk]=cur; free(v); v=nv; k=nk;
    printf("%lld rounds=%lld V:",cyc,rounds); for(int i=0;i<=k;i++) printf(" %lld",v[i]); printf("\n"); fflush(stdout);
  }
}
