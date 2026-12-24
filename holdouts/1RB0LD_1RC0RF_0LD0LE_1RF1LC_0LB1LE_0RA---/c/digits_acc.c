// Digit-level simulator for 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---, from one visit of the right end to the next.
// tape = prefix bits ++ (010)^X[n] d[n] ... (010)^X[1] d[1] (010)^X[0], head in F on the cell after the last block.
// A digit d has a shape A,B,C,D and a width e: A = (10)^(2e+2), B = (10)^(2e) 0, C = 011 (10)^(2e+2),
// D = 011 (10)^(2e) 0  (README, "a base-4 odometer").  One trip adds 1 to the base-4 number; where that rule
// applies (function generic) it is done on the numbers, every other visit is run on the raw machine and the tape
// is read back, so the run is exact.
//
// usage: digits_acc VISITS [VERBOSE [CHECK [PREFIX X_n d_n ... X_1 d_1 X_0]]]
//   VERBOSE 1  print the list before and after every visit run on the raw machine
//   CHECK 1    run the raw machine at every visit as well and stop at the first difference from the rule
//   PREFIX...  start from a given list instead of blank tape, e.g.  1 4 A 34 D 4  (prefix "-" for none; a digit
//              with width e is written A1, B2, ...)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
static const char*TNF="1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---";
int tr[6][2][3];
#define MAXD 512
unsigned char*pre; ll prelen, precap;
int nd; int d[MAXD]; ll X[MAXD]; ll E[MAXD]; // X[0]=last block; X[i] block left of digit i (i>=1)
unsigned char*tape; ll cap;
int halted=0; ll rawsteps=0; ll TH=3;
static const char*SEP[4]={"1010","0","0111010","0110"}; static const int SL[4]={4,1,7,4};
ll seplen(int i){ return ((d[i]>=2)?3:0)+4*E[i]+((d[i]==0||d[i]==2)?4:1); }
ll render(ll pad){
  ll len=prelen; for(int i=0;i<=nd;i++)len+=3*X[i]; for(int i=1;i<=nd;i++)len+=seplen(i);
  ll need=pad+len+pad;
  if(need>cap){cap=need*2;tape=realloc(tape,cap);}
  memset(tape,0,need);
  ll p=pad; memcpy(tape+p,pre,prelen); p+=prelen;
  for(int i=nd;i>=0;i--){ for(ll j=0;j<X[i];j++){tape[p++]=0;tape[p++]=1;tape[p++]=0;} if(i>=1){
    if(d[i]>=2){tape[p++]=0;tape[p++]=1;tape[p++]=1;}
    for(ll j=0;j<2*E[i];j++){tape[p++]=1;tape[p++]=0;}
    if(d[i]==0||d[i]==2){tape[p++]=1;tape[p++]=0;tape[p++]=1;tape[p++]=0;} else tape[p++]=0; } }
  return p;
}
// left-to-right tokenization of tape[lo..hi-1]; keep the last clean run of (block digit)* block
#define MAXT 100000
static ll tX[MAXT]; static int tD[MAXT]; static ll tE[MAXT]; static ll tpos[MAXT];
void parse(ll lo,ll hi){
  // items: sequence of (block X, then digit) ; we collect blocks and digits; on failure reset
  int n=0; // number of complete (X,d) pairs collected in current clean run ; tpos[k]=start of block k
  ll i=lo; int have=0; ll curX=0; ll curstart=lo;
  // find blocks
  while(i<hi){
    ll b=0; ll st=i; while(i+2<hi+0&&i+3<=hi&&tape[i]==0&&tape[i+1]==1&&tape[i+2]==0){b++;i+=3;}
    if(b==0){ i++; n=0; have=0; continue; } // garbage cell: reset
    // block of b starting at st
    if(i==hi){ curX=b; curstart=st; have=1; break; }
    // parse digit after block
    ll j=i; int c011=0; if(j+3<=hi&&tape[j]==0&&tape[j+1]==1&&tape[j+2]==1){c011=1;j+=3;}
    ll k=0; while(j+2<=hi&&tape[j]==1&&tape[j+1]==0){k++;j+=2;}
    int z=0; if(j<hi&&tape[j]==0&&!(j+3<=hi&&tape[j+1]==1&&tape[j+2]==0&&0)){ // a single 0 not starting a block
      // it starts a block if tape[j..j+2]==010 ; then no zero token
      if(!(j+3<=hi&&tape[j]==0&&tape[j+1]==1&&tape[j+2]==0)){z=1;j++;}
    }
    int ok=0,dd=0; ll e=0;
    if(k%2==0){ if(z){ok=1;dd=c011?3:1;e=k/2;} else if(k>=2){ok=1;dd=c011?2:0;e=k/2-1;} }
    // next must be a block
    if(ok&&!(j+3<=hi&&tape[j]==0&&tape[j+1]==1&&tape[j+2]==0))ok=0;
    if(ok&&b>=TH&&n<MAXT-1){ tX[n]=b;tD[n]=dd;tE[n]=e;tpos[n]=st;n++; i=j; }
    else { n=0; if(ok){ /* small block: restart run at next block */ i=j; } else { if(j>i)i=j; else i++; } }
  }
  if(!have){ nd=0;X[0]=0; prelen=hi-lo; if(prelen>precap){precap=prelen*2+64;pre=realloc(pre,precap);} memcpy(pre,tape+lo,prelen); return; }
  if(curX<TH)n=0;
  if(n>MAXD-2){ int off=n-(MAXD-2); memmove(tX,tX+off,sizeof(ll)*(n-off)); memmove(tD,tD+off,sizeof(int)*(n-off)); memmove(tE,tE+off,sizeof(ll)*(n-off)); memmove(tpos,tpos+off,sizeof(ll)*(n-off)); n-=off; }
  nd=n; X[0]=curX; for(int t=0;t<n;t++){ int idx=n-t; X[idx]=tX[t]; d[idx]=tD[t]; E[idx]=tE[t]; }
  ll start=n?tpos[0]:curstart;
  prelen=start-lo; if(prelen>precap){precap=prelen*2+64;pre=realloc(pre,precap);} memcpy(pre,tape+lo,prelen);
}
void raw(){
  ll pad=1024; ll len0; ll head=render(pad); ll total=head+pad;
  // leftmost nonzero
  ll pos=head,hi=head,lo=pad; int q=5; ll n=0;
  for(;;){
    int*x=tr[q][tape[pos]]; if(x[2]<0){halted=1;rawsteps+=n;return;}
    tape[pos]=x[0];pos+=x[1];q=x[2];n++;
    if(pos<lo)lo=pos;
    if(pos<8||pos>total-8){ // grow
      ll add=total; unsigned char*t2=calloc(total+2*add,1); memcpy(t2+add,tape,total); free(tape); tape=t2; cap=total+2*add; pos+=add;hi+=add;lo+=add;total+=2*add;
    }
    if(pos>hi)hi=pos;
    if(q==5&&pos==hi)break;
  }
  rawsteps+=n;
  while(lo<hi&&tape[lo]==0)lo++;
  parse(lo,hi);
}
void pr(const char*tag,ll n){printf("%s %lld pre=",tag,n); if(prelen<=60)for(ll i=0;i<prelen;i++)putchar('0'+pre[i]); else printf("<%lld bits>",prelen); for(int i=nd;i>=0;i--){printf(" %lld",X[i]); if(i>=1){printf(" %c","ABCD"[d[i]]); if(E[i])printf("%lld",E[i]);}} printf("\n");}
int generic(){ // returns 1 if applied
  int j=1; while(j<=nd&&d[j]==3)j++;
  if(j>nd)return 0;
  for(int i=0;i<=j;i++)if(X[i]<TH)return 0;
  if(d[j]==1&&X[j]<TH+2)return 0;
  if(d[j]==0){X[j-1]+=1;d[j]=1;} else if(d[j]==1){X[j]-=2;d[j]=2;} else {X[j-1]+=1;d[j]=3;}
  for(int i=1;i<j;i++)d[i]=0;
  X[0]+=1; return 1;
}
int main(int c,char**v){
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=TNF+q*7+b*3; if(p[0]=='-'){tr[q][b][2]=-1;continue;} tr[q][b][0]=p[0]-'0';tr[q][b][1]=p[1]=='R'?1:-1;tr[q][b][2]=p[2]-'A';}
  ll N=atof(v[1]); int verbose=c>2?atoi(v[2]):1; int check=c>3?atoi(v[3]):0;
  prelen=0;precap=64;pre=malloc(64);nd=0;X[0]=0; cap=1<<16;tape=malloc(cap);
  // start: blank tape, state A: run raw from scratch: emulate by F at blank (state F reading 0 -> 0RA) : one step off; instead start in A
  { memset(tape,0,cap); ll pos=cap/2,hi=pos,lo=pos; int q=0; for(;;){int*x=tr[q][tape[pos]];tape[pos]=x[0];pos+=x[1];q=x[2]; if(pos<lo)lo=pos; if(pos>hi)hi=pos; if(q==5&&pos==hi)break;} while(lo<hi&&tape[lo]==0)lo++; parse(lo,hi);}
  if(c>4){ // start from a list: argv[4]=prefix bits (or "-"), then X_n d_n[e] ... X_1 d_1[e] X_0
    const char*p=v[4]; prelen=0; if(p[0]!='-'){prelen=strlen(p); for(ll i=0;i<prelen;i++)pre[i]=p[i]-'0';}
    int items=c-5; nd=(items-1)/2; 
    for(int t=0;t<items;t++){ int idx=nd-t/2; if(t%2==0)X[idx]=atoll(v[5+t]); else { const char*z=v[5+t]; d[idx]=z[0]-'A'; E[idx]=z[1]?atoll(z+1):0; } }
  }
  ll ng=0,nraw=0;
  for(ll n=0;n<N;n++){
    if(check){
      // compare generic with raw
      int nd0=nd; int d0[MAXD]; ll X0[MAXD]; memcpy(d0,d,sizeof d); memcpy(X0,X,sizeof X); ll E0[MAXD]; memcpy(E0,E,sizeof E); ll pl=prelen; unsigned char*p0=malloc(pl+1); memcpy(p0,pre,pl);
      int g=generic(); 
      if(g){ ll head=render(64); unsigned char*img=malloc(head+1); ll L1=head-64; memcpy(img,tape+64,L1);
        nd=nd0; memcpy(d,d0,sizeof d); memcpy(X,X0,sizeof X); memcpy(E,E0,sizeof E); prelen=pl; memcpy(pre,p0,pl);
        raw(); ll head2=render(64); ll L2=head2-64;
        ll s1=0; while(s1<L1&&img[s1]==0)s1++; ll s2=0; while(s2<L2&&tape[64+s2]==0)s2++;
        if(L1-s1!=L2-s2||memcmp(img+s1,tape+64+s2,L1-s1)){printf("MISMATCH at %lld\n",n);nd=nd0; memcpy(d,d0,sizeof d); memcpy(X,X0,sizeof X); memcpy(E,E0,sizeof E); prelen=pl; memcpy(pre,p0,pl);pr("from",n);return 1;}
        free(img); ng++; }
      else { raw(); nraw++; }
      free(p0);
      if(halted){printf("HALT at visit %lld\n",n);return 0;}
      continue;
    }
    if(generic()){ng++;continue;}
    if(verbose)pr("EXC",n);
    raw(); nraw++;
    if(halted){printf("HALT at visit %lld\n",n);return 0;}
    if(verbose)pr("  ->",n);
  }
  pr("END",N); printf("generic %lld raw %lld rawsteps %lld\n",ng,nraw,rawsteps);
}
