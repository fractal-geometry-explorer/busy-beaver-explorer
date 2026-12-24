// List simulator for 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC, from one visit of the left end to the next.
// The tape at a visit is  C> 1 (10)^a0 s[0] (10)^a[0] s[1] (10)^a[1] ...  (see README, "The list as a binary
// counter").  Where the drain step of lean/Drain.lean applies it is done on the numbers; every other visit is run
// on the raw machine (the tape is written out, run cell by cell to the next visit, and read back), so the run is
// exact whatever the event is.
//
// usage: list_acc TRIPS [VERBOSE [MAXPREV]]
//   VERBOSE 1 prints the list before and after every visit that is not a drain step (OVF: no separator 1 left,
//   EXC: an empty counter in the way); 2 also prints every drain step that empties a counter (EMPTY, with the size
//   of the counter on its left, `prev`; a halt needs prev=1 and a separator 0 after it).  With MAXPREV only the
//   EMPTY lines with prev <= MAXPREV are printed.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
#define MAXK 4096
int k; ll a0; int s[MAXK]; ll a[MAXK];
static const char*TNF="1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC";
int tr[6][2][3];
unsigned char*tape; ll cap;
ll rawsteps=0; int halted=0;
void pr(const char*tag,ll n){printf("%s %lld a0=%lld [",tag,n,a0);for(int i=0;i<k;i++)printf("%s%d:%lld",i?" ":"",s[i],a[i]);printf("]\n");}
void raw(){ // render, run to next canonical, parse
  ll len=1+2*a0; for(int i=0;i<k;i++)len+=1+2*a[i];
  ll pad=16+len/2+1000; ll need=pad+len+pad+2*len+1000;
  if(need>cap){cap=need*2;tape=realloc(tape,cap);}
  memset(tape,0,need);
  ll p=pad; ll start=p; tape[p++]=1; for(ll j=0;j<a0;j++){tape[p++]=1;tape[p++]=0;}
  for(int i=0;i<k;i++){tape[p++]=s[i];for(ll j=0;j<a[i];j++){tape[p++]=1;tape[p++]=0;}}
  ll pos=start,lo=start,hi=p; int q=2; ll n=0;
  for(;;){
    int*x=tr[q][tape[pos]]; if(x[2]<0){halted=1;rawsteps+=n;return;}
    tape[pos]=x[0];pos+=x[1];q=x[2];n++;
    if(pos<lo)lo=pos; if(pos>hi)hi=pos;
    if(pos<8||pos>need-8){fprintf(stderr,"tape overflow\n");exit(1);}
    if(q==2&&pos==lo&&tape[pos]==1&&tape[pos+1]==1&&tape[pos+2]==0) break; // a0>=1
  }
  rawsteps+=n;
  // parse
  ll i=pos+1; ll end=hi+4; a0=0; while(tape[i]==1&&tape[i+1]==0){a0++;i+=2;}
  k=0;
  while(i<=hi){ int ss=tape[i++]; ll c=0; while(i<=hi+1&&tape[i]==1&&tape[i+1]==0){c++;i+=2;} s[k]=ss;a[k]=c;k++; if(k>=MAXK){fprintf(stderr,"k overflow\n");exit(1);} }
  while(k>0&&s[k-1]==0&&a[k-1]==0)k--;
}
int main(int c,char**v){
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=TNF+q*7+b*3; if(p[0]=='-'){tr[q][b][2]=-1;continue;} tr[q][b][0]=p[0]-'0';tr[q][b][1]=p[1]=='R'?1:-1;tr[q][b][2]=p[2]-'A';}
  ll N=atof(v[1]); int verbose=c>2?atoi(v[2]):1;
  a0=4;k=0; // canonical at step 75: 1 (10)^4
  ll nb=0,nraw=0,novf=0,nemp=0,ndeep=0; ll mprev=c>3?atoll(v[3]):-5;
  for(ll n=0;n<N;n++){
    int j=0; while(j<k&&s[j]==0&&a[j]>=1)j++;
    if(j<k&&s[j]==1&&a[j]>=1&&a0>=2){
      // record: block emptying
      if(a[j]==1){ nemp++; if(verbose>=2||(j>=1&&a[j-1]<=mprev)) printf("EMPTY n=%lld j=%d k=%d prev=%lld a0=%lld next=%d:%lld\n",n,j,k,j?a[j-1]:-1,a0,j+1<k?s[j+1]:-1,j+1<k?a[j+1]:-1); if(j>=3)ndeep++;}
      for(int i=0;i<j;i++)s[i]=1; s[j]=0;a[j]--; a0+=2; nb++; while(k>0&&s[k-1]==0&&a[k-1]==0)k--;
    } else {
      if(verbose) pr(j==k?"OVF":"EXC",n);
      if(j==k)novf++;
      raw(); nraw++;
      if(halted){printf("HALT at canonical step %lld\n",n);pr("was",n);return 0;}
      if(verbose) pr("  ->",n);
    }
  }
  pr("END",N); printf("empties %lld deep %lld\n",nemp,ndeep);printf("bounces %lld raw %lld (ovf %lld) rawsteps %lld\n",nb,nraw,novf,rawsteps);
}
