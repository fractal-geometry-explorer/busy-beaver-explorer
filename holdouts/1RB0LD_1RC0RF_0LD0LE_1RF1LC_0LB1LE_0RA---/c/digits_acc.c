// Digit-level simulator for 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---, from one visit of the right end to the next.
// tape = prefix bits ++ (010)^X[n] d[n] ... (010)^X[1] d[1] (010)^X[0], head in F on the cell after the last block.
// A digit d has a shape A,B,C,D and a width e: A = (10)^(2e+2), B = (10)^(2e) 0, C = 011 (10)^(2e+2),
// D = 011 (10)^(2e) 0  (README, "a base-4 odometer").  One trip adds 1 to the base-4 number; where that rule
// applies (function generic) it is done on the numbers.  Every other visit is run on the machine itself and the
// tape is read back, so the run is exact.  The machine is run on a run-length tape (function rle_trip): a block
// (010)^X is one entry, and when the head crosses a long run of one word by repeating the same cycle the whole
// run is crossed in one jump.  A cycle is only repeated when it provably repeats: same state, same word, and
// the same cells on the other side as far as the head went there.  So a visit costs time in the number of
// blocks, not in the length of the tape.
//
// Many visits at once (functions bulk and bulk2).  While only the digit rule applies, n visits add n to the
// base-4 number and change the blocks by counts of how often each digit steps, all in closed form; n is cut
// so that no block gets near running out.  After a block has run out, the part of the list to its right is the
// same odometer in the phase (100)^Y ("second form", function second_parse; README) until the carry reaches
// the break; its visits are jumped the same way.  Counts are 128-bit integers.
//
// usage: digits_acc VISITS [VERBOSE [CHECK [PREFIX X_n d_n ... X_1 d_1 X_0]]]
//   VERBOSE 1  print the list before and after every visit run on the machine itself; 2 a progress line only
//   CHECK 1    run the cell-by-cell machine at every visit as well and stop at the first difference from the rule
//   CHECK 2    at every visit the rule does not cover run both the run-length tape and the cell-by-cell machine
//              and stop at the first difference
//   CHECK 3    use the cell-by-cell machine instead of the run-length tape (the old behaviour)
//   CHECK 5    go one visit at a time and compare the second-form rule with the tape at every visit it covers
//   (any CHECK other than 0 turns the many-visit jumps off; so do the environment variables NOBULK, and
//   NOSECOND for the second form only)
//   PREFIX...  start from a given list instead of blank tape, e.g.  1 4 A 34 D 4  (prefix "-" for none; a digit
//              with width e is written A1, B2, ...)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
typedef __int128 ll; // counts of visits and of copies pass 2^63 before the first block runs out
// printf with %lld taking an ll (128 bits); also %s %c %d
static void xprintf(const char*f,...){ va_list ap; va_start(ap,f);
  for(;*f;f++){ if(*f!='%'){putchar(*f);continue;} f++;
    if(*f=='l'&&f[1]=='l'&&f[2]=='d'){ f+=2; ll x=va_arg(ap,ll); char b[48]; int i=0; int neg=x<0; if(neg)x=-x; do{b[i++]='0'+(int)(x%10);x/=10;}while(x); if(neg)putchar('-'); while(i)putchar(b[--i]); }
    else if(*f=='s')fputs(va_arg(ap,const char*),stdout); else if(*f=='c')putchar(va_arg(ap,int)); else if(*f=='d'){ char b[16]; snprintf(b,16,"%d",va_arg(ap,int)); fputs(b,stdout); }
    else putchar(*f); }
  va_end(ap); }
#define printf xprintf
static const char*TNF="1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---";
int tr[6][2][3];
#define MAXD 512
unsigned char*pre; ll prelen, precap;
int nd; int d[MAXD]; ll X[MAXD]; ll E[MAXD]; // X[0]=last block; X[i] block left of digit i (i>=1)
unsigned char*tape; ll cap;
int halted=0; ll rawsteps=0; ll TH=3;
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
static ll bstart[MAXD]; // after parse: where block i starts in the tape that was parsed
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
  bstart[0]=curstart;
  if(!have){ nd=0;X[0]=0; bstart[0]=-1; prelen=hi-lo; if(prelen>precap){precap=prelen*2+64;pre=realloc(pre,precap);} memcpy(pre,tape+lo,prelen); return; }
  if(curX<TH)n=0;
  if(n>MAXD-2){ int off=n-(MAXD-2); memmove(tX,tX+off,sizeof(ll)*(n-off)); memmove(tD,tD+off,sizeof(int)*(n-off)); memmove(tE,tE+off,sizeof(ll)*(n-off)); memmove(tpos,tpos+off,sizeof(ll)*(n-off)); n-=off; }
  nd=n; X[0]=curX; for(int t=0;t<n;t++){ int idx=n-t; X[idx]=tX[t]; d[idx]=tD[t]; E[idx]=tE[t]; bstart[idx]=tpos[t]; }
  ll start=n?tpos[0]:curstart;
  prelen=start-lo; if(prelen>precap){precap=prelen*2+64;pre=realloc(pre,precap);} memcpy(pre,tape+lo,prelen);
}
void raw(){
  ll pad=1024; ll head=render(pad); ll total=head+pad;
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
// ---- the machine on a run-length tape ------------------------------------------------------------------------
// Each side of the head is a stack of runs (word, count) below a small buffer of single cells; words and the
// buffer are stored deepest cell first.  Side 0 is left of the head, side 1 right of it.
#define WMAX 24
#define BUF 64
#define PEEK 48
typedef struct { unsigned char w[WMAX]; int len; ll cnt; } Run;
typedef struct { Run*st; int n,cap; unsigned char buf[BUF]; int bn; } Side;
static Side SD[2]; static ll netc[2]; static int Q; static ll njump=0, rlesteps=0;
typedef struct { int valid,q,depth,len,dirty; unsigned char w[WMAX]; ll cnt,net0,minrel; unsigned char pre[PEEK]; } Snap;
static Snap ring[2][4]; static int ringi[2];
static void inval(void){ for(int a=0;a<2;a++)for(int b=0;b<4;b++)ring[a][b].valid=0; }
static void pushrun(Side*s,const unsigned char*w,int len,ll cnt){
  // primitive root of the word
  int p=1; for(;p<len;p++){ if(len%p)continue; int ok=1; for(int i=p;i<len&&ok;i++)if(w[i]!=w[i-p])ok=0; if(ok)break; }
  cnt*=len/p; len=p;
  if(s->n&&s->st[s->n-1].len==len&&!memcmp(s->st[s->n-1].w,w,len)){s->st[s->n-1].cnt+=cnt;return;}
  if(s->n==s->cap){s->cap=s->cap?2*s->cap:256;s->st=realloc(s->st,sizeof(Run)*s->cap);}
  Run*r=&s->st[s->n++]; memcpy(r->w,w,len); r->len=len; r->cnt=cnt;
}
static void deposit(int sd,int upto){ // move the deepest cells of the buffer into runs
  Side*s=&SD[sd]; int i=0;
  for(int b=0;b<4;b++)ring[sd][b].dirty=1;
  while(i<upto){
    if(s->n){ Run*r=&s->st[s->n-1]; if(i+r->len<=s->bn&&!memcmp(s->buf+i,r->w,r->len)){r->cnt++;i+=r->len;continue;} }
    int bp=1,br=1;
    for(int p=1;p<=6;p++){ int r=1; while(i+(r+1)*p<=s->bn&&!memcmp(s->buf+i,s->buf+i+r*p,p))r++; if(r>=2&&r*p>bp*br){bp=p;br=r;} }
    pushrun(s,s->buf+i,bp,br); i+=bp*br;
  }
  memmove(s->buf,s->buf+i,s->bn-i); s->bn-=i;
}
static inline void pushc(int sd,int bit){ Side*s=&SD[sd]; if(s->bn==BUF)deposit(sd,BUF/2); s->buf[s->bn++]=bit; netc[sd]++; }
static void peek(int sd,int n,unsigned char*out){ // the n cells nearest to the head, nearest first
  Side*s=&SD[sd]; int k=0; for(int j=s->bn-1;j>=0&&k<n;j--)out[k++]=s->buf[j];
  for(int t=s->n-1;t>=0&&k<n;t--){ Run*r=&s->st[t]; for(ll c=0;c<r->cnt&&k<n;c++)for(int u=r->len-1;u>=0&&k<n;u--)out[k++]=r->w[u]; }
  while(k<n)out[k++]=0;
}
static int rawpop(int sd){ Side*s=&SD[sd];
  if(!s->bn){ if(!s->n)return 0; Run*r=&s->st[s->n-1]; memcpy(s->buf,r->w,r->len); s->bn=r->len; if(--r->cnt==0)s->n--; }
  return s->buf[--s->bn];
}
static ll rpos,rhi;
static int try_event(int sd){ // the head needs a cell from a run of side sd: jump if the last cycle provably repeats
  Side*s=&SD[sd]; Run*r=&s->st[s->n-1]; int o=1-sd;
  for(int k=1;k<=3;k++){
    Snap*z=&ring[sd][(ringi[sd]-k)&3];
    if(!z->valid||z->dirty||z->q!=Q||z->depth!=s->n||z->len!=r->len||z->cnt!=r->cnt+k||memcmp(z->w,r->w,r->len))continue;
    ll e=-z->minrel; if(e>PEEK||k*r->len>WMAX||netc[o]-z->net0!=(ll)k*r->len)continue;
    unsigned char now[PEEK+WMAX]; peek(o,(int)e+k*r->len,now);
    if(memcmp(now,z->pre,e))continue;
    ll m=r->cnt/k;
    // a visit ends when F stands on the rightmost cell reached so far: never jump onto or past that cell
    if(sd==1&&m>(rhi-rpos)/(k*r->len))m=(rhi-rpos)/(k*r->len);
    if(m<1)continue;
    // m more cycles: each takes k copies of the word and leaves the word u behind the first e cells of the other side
    int ul=k*r->len; unsigned char u[WMAX]; for(int i=0;i<ul;i++)u[i]=now[e+ul-1-i];
    for(int i=0;i<e+ul;i++)rawpop(o);
    deposit(o,SD[o].bn);
    pushrun(&SD[o],u,ul,m+1);
    for(int i=(int)e-1;i>=0;i--){ if(SD[o].bn==BUF)deposit(o,BUF/2); SD[o].buf[SD[o].bn++]=now[i]; }
    rpos+=(sd?1:-1)*m*ul; r=&s->st[s->n-1]; r->cnt-=m*k; if(r->cnt==0)s->n--;
    njump++; inval(); return 1;
  }
  Snap*z=&ring[sd][ringi[sd]&3]; ringi[sd]++;
  z->valid=1; z->dirty=0; z->q=Q; z->depth=s->n; z->len=r->len; memcpy(z->w,r->w,r->len); z->cnt=r->cnt; z->net0=netc[o]; z->minrel=0;
  peek(o,PEEK,z->pre);
  return 0;
}
static inline int popc(int sd){ Side*s=&SD[sd];
  while(!s->bn&&s->n){
    Run*r=&s->st[s->n-1];
    if(r->cnt>=2){ if(try_event(sd))continue; r=&s->st[s->n-1]; memcpy(s->buf,r->w,r->len); s->bn=r->len; if(--r->cnt==0)s->n--; }
    else { memcpy(s->buf,r->w,r->len); s->bn=r->len; s->n--; }
  }
  netc[sd]--; int o=1-sd; for(int b=0;b<4;b++){ Snap*z=&ring[o][b]; if(z->valid&&netc[sd]-z->net0<z->minrel)z->minrel=netc[sd]-z->net0; }
  return s->bn?s->buf[--s->bn]:0;
}
static void lcells(const char*bits){ for(;*bits;bits++){ if(SD[0].bn==BUF)deposit(0,BUF/2); SD[0].buf[SD[0].bn++]=*bits-'0'; } }
#define MAXR 4096
static ll redpos[MAXR], redcnt[MAXR]; static int nred;
static int inrle=0, keeprle=1; // inrle: the list could not be read back; the tape stays in run-length form for the next visit
void readback(){ // SD[0] holds the tape left of the head at a visit: read the list back from it
  // read the tape back: long runs of a rotation of 010 are shortened to 50 copies and put back after parsing;
  // if such a run turns out to lie outside the list (a block of fewer than three copies splits the list), the
  // tape stays in run-length form and the next visit starts from it
  deposit(0,SD[0].bn);
  for(int full=0;full<2;full++){
    ll need=64; for(int t=0;t<SD[0].n;t++){ Run*r=&SD[0].st[t]; need+=(!full&&r->len==3&&r->cnt>=200)?160:r->len*r->cnt; }
    if(need>((ll)1<<32)){ printf("FATAL: a long run that is not a block of the list (%lld cells)\n",need); exit(2); }
    if(need>cap){cap=need*2;tape=realloc(tape,cap);}
    ll p=0; nred=0;
    for(int t=0;t<SD[0].n;t++){ Run*r=&SD[0].st[t];
      int rot=-1; if(!full&&r->len==3&&r->cnt>=200){ if(!memcmp(r->w,"\0\1\0",3))rot=0; else if(!memcmp(r->w,"\1\0\0",3))rot=1; else if(!memcmp(r->w,"\0\0\1",3))rot=2; }
      if(rot<0||nred==MAXR){ for(ll c=0;c<r->cnt;c++)for(int u=0;u<r->len;u++)tape[p++]=r->w[u];
        continue; }
      ll c=r->cnt-(rot?1:0);
      if(rot==1){tape[p++]=1;tape[p++]=0;} else if(rot==2)tape[p++]=0;
      redpos[nred]=p; redcnt[nred++]=c-50; for(int j=0;j<50;j++){tape[p++]=0;tape[p++]=1;tape[p++]=0;}
      if(rot==1)tape[p++]=0; else if(rot==2){tape[p++]=0;tape[p++]=1;}
    }
    ll lo=0; while(lo<p&&tape[lo]==0)lo++;
    parse(lo,p);
    int bad=0;
    // a shortened run belongs to the block that holds its middle (its first or last copy can be part of a digit)
    static ll Xp[MAXD]; memcpy(Xp,X,sizeof(ll)*(nd+1));
    for(int k=0;k<nred;k++){ int f=-1; ll mid=redpos[k]+75; for(int i=0;i<=nd;i++)if(bstart[i]>=0&&bstart[i]<=mid&&mid<bstart[i]+3*Xp[i]){f=i;break;}
      if(f<0){bad=1;break;}
      X[f]+=redcnt[k]; }
    if(!bad)break;
    if(keeprle){inrle=1;break;}
  }
}
void rle_trip(){
  static const unsigned char B010[3]={0,1,0};
  SD[1].n=0; SD[1].bn=0; netc[0]=netc[1]=0;
  if(!inrle){
    SD[0].n=0; SD[0].bn=0; inval();
    for(ll i=0;i<prelen;i++){ if(SD[0].bn==BUF)deposit(0,BUF/2); SD[0].buf[SD[0].bn++]=pre[i]; }
    for(int i=nd;i>=0;i--){
      if(X[i]>=8){ deposit(0,SD[0].bn); pushrun(&SD[0],B010,3,X[i]); } else for(ll j=0;j<X[i];j++)lcells("010");
      if(i>=1){ if(d[i]>=2)lcells("011"); for(ll j=0;j<2*E[i];j++)lcells("10"); lcells((d[i]==0||d[i]==2)?"1010":"0"); }
    }
  }
  inrle=0; inval();
  int cur=0; ll n=0; rpos=0; rhi=0; Q=5;
  for(;;){
    int*x=tr[Q][cur]; if(x[2]<0){halted=1;rlesteps+=n;return;}
    Q=x[2]; n++;
    if(x[1]>0){ pushc(0,x[0]); rpos++; cur=popc(1); } else { pushc(1,x[0]); rpos--; cur=popc(0); }
    if(rpos>rhi)rhi=rpos;
    if(Q==5&&rpos==rhi)break;
  }
  rlesteps+=n;
  if(SD[1].n||SD[1].bn){ printf("FATAL: cells right of the head at a visit\n"); exit(2); }
  readback();
}
void pr(const char*tag,ll n){
  if(inrle){ printf("%s %lld runs:",tag,n); for(int t=0;t<SD[0].n;t++){ Run*r=&SD[0].st[t]; if(r->len*r->cnt>24){ putchar(' '); putchar('('); for(int u=0;u<r->len;u++)putchar('0'+r->w[u]); printf(")^%lld",r->cnt); } else { putchar(' '); for(ll c=0;c<r->cnt;c++)for(int u=0;u<r->len;u++)putchar('0'+r->w[u]); } } printf("\n"); return; }
  printf("%s %lld pre=",tag,n); if(prelen<=60)for(ll i=0;i<prelen;i++)putchar('0'+pre[i]); else printf("<%lld bits>",prelen); for(int i=nd;i>=0;i--){printf(" %lld",X[i]); if(i>=1){printf(" %c","ABCD"[d[i]]); if(E[i])printf("%lld",E[i]);}} printf("\n");}
int generic(){ // returns 1 if applied
  int j=1; while(j<=nd&&d[j]==3)j++;
  if(j>nd)return 0;
  for(int i=0;i<=j;i++)if(X[i]<TH)return 0;
  if(d[j]==1&&X[j]<TH+2)return 0;
  if(d[j]==0){X[j-1]+=1;d[j]=1;} else if(d[j]==1){X[j]-=2;d[j]=2;} else {X[j-1]+=1;d[j]=3;}
  for(int i=1;i<j;i++)d[i]=0;
  X[0]+=1; return 1;
}
// Many visits of the digit rule at once.  The digits are a base-4 number v (digit 1 lowest); a visit adds 1.  The
// visit that brings digit j to B or D adds a copy to block j-1, the one that brings it to C takes two from block
// j, and every visit adds one to the last block.  Among the numbers v+1..v+n those with digit j equal to c and all
// lower digits 0 are counted in closed form.  n is chosen so that the number never reaches all-D and no block can
// fall below TH even if nothing is added to it, so the rule applies at every one of the n visits.
typedef unsigned __int128 ull;
static ll cntdig(ull v,ull n,int j,int c){ // numbers u in (v, v+n] with u mod 4^j == c*4^(j-1)
  ull m=((ull)1)<<(2*j), t=(ull)c<<(2*(j-1));
  ull hi=(v+n>=t)?(v+n-t)/m+1:0, lo=(v>=t)?(v-t)/m+1:0; return (ll)(hi-lo);
}
static int bulk_ok(ull v,ull n){
  // the rule looks at blocks 0..j when digit j steps: only the blocks up to the highest digit that steps matter
  if(X[0]<TH) return 0;
  for(int j=1;j<=nd;j++){ if(((v+n)>>(2*(j-1)))==(v>>(2*(j-1)))) break; if(X[j]-2*cntdig(v,n,j,2)<TH) return 0; }
  return 1;
}
ll bulk(ll want){ // returns the number of visits done (0 if none can be done this way)
  if(nd<1||nd>60) return 0;
  ull v=0; for(int j=nd;j>=1;j--) v=v*4+d[j];
  ull top=(((ull)1)<<(2*nd))-1; if(v>=top) return 0;
  ull n=top-v; if((ull)want<n) n=want;
  if(!bulk_ok(v,n)){ ull lo=0,hi=n; while(hi-lo>1){ ull mid=lo+(hi-lo)/2; if(bulk_ok(v,mid))lo=mid; else hi=mid; } n=lo; }
  if(n==0) return 0;
  for(int j=1;j<=nd;j++){ X[j-1]+=cntdig(v,n,j,1)+cntdig(v,n,j,3); X[j]-=2*cntdig(v,n,j,2); }
  X[0]+=n; v+=n; for(int j=1;j<=nd;j++){ d[j]=v&3; v>>=2; }
  return (ll)n;
}
// ---- the second form of the list ------------------------------------------------------------------------------
// After a block has run out, the part of the tape right of it is the same odometer in another phase:
//   ... (100)^Y[n] g[n] (100)^Y[n-1] ... g[1] (100)^Y[0] 1 0      (head in F after it)
// with digits  A = (10)^(2e+2),  B = (10)^(2e+1) 00,  C = 1110 (10)^(2e) 100,  D = 1110 (10)^(2e-1) 00 100
// (D with e = 0 is 1100 100).  A visit adds 1 to the base-4 number.  When digit j steps, the block on its right
// loses a copy (for j = 1 that block is the last one, which gains one instead, and three on a visit where a higher
// digit steps); the step from B to C also takes a copy from the block on its left, and a digit going from D back
// to A gives one to the block on its right.  This is read off the run
// (2.5 million visits) and used only when CHECK is 0; `digits_acc N 0 5` runs the same visits on the tape instead.
// What is left of the part that reads this way stays in SD[0] untouched.
#define MAXS 64
static int n2; static int g[MAXS]; static ll Y[MAXS], F2[MAXS];
static ll cutcells; // cells of SD[0] that belong to the second-form list
static void trim_top(ll cells){ Side*s=&SD[0];
  while(cells>0){ if(s->bn){ s->bn--; cells--; continue; }
    Run*r=&s->st[s->n-1]; ll full=cells/r->len; if(full>=r->cnt){ cells-=r->cnt*r->len; s->n--; continue; }
    r->cnt-=full; cells-=full*r->len; if(cells>0){ memcpy(s->buf,r->w,r->len); s->bn=r->len; if(--r->cnt==0)s->n--; } }
}
static ll diglen(int dg,ll e){ return dg==0?4*e+4:dg==1?4*e+4:dg==2?4*e+7:(e?4*e+7:7); }
static void push_second(void){ // put the list back on SD[0]
  static const unsigned char W100[3]={1,0,0};
  for(int j=n2;j>=0;j--){
    deposit(0,SD[0].bn); if(Y[j]>0)pushrun(&SD[0],W100,3,Y[j]);
    if(j>=1){ ll e=F2[j];
      if(g[j]==0){ for(ll t=0;t<2*e+2;t++)lcells("10"); }
      else if(g[j]==1){ for(ll t=0;t<2*e+1;t++)lcells("10"); lcells("00"); }
      else if(g[j]==2){ lcells("1110"); for(ll t=0;t<2*e;t++)lcells("10"); lcells("100"); }
      else if(e){ lcells("1110"); for(ll t=0;t<2*e-1;t++)lcells("10"); lcells("00100"); }
      else lcells("1100100"); }
  }
  lcells("10");
}
static int second_parse(void){ // SD[0] holds the tape; on success the list is taken off SD[0]
  deposit(0,SD[0].bn);
  ll need=64; for(int t=0;t<SD[0].n;t++){ Run*r=&SD[0].st[t]; need+=(r->len==3&&r->cnt>=200)?160:r->len*r->cnt; }
  if(need>((ll)1<<30)) return 0;
  if(need>cap){cap=need*2;tape=realloc(tape,cap);}
  ll p=0; nred=0;
  for(int t=0;t<SD[0].n;t++){ Run*r=&SD[0].st[t];
    int rot=-1; if(r->len==3&&r->cnt>=200&&nred<MAXR){ if(!memcmp(r->w,"\1\0\0",3))rot=0; else if(!memcmp(r->w,"\0\1\0",3))rot=1; else if(!memcmp(r->w,"\0\0\1",3))rot=2; }
    if(rot<0){ for(ll c=0;c<r->cnt;c++)for(int u=0;u<r->len;u++)tape[p++]=r->w[u];
      continue; }
    ll c=r->cnt-(rot?1:0);
    if(rot==1)tape[p++]=0; else if(rot==2){tape[p++]=0;tape[p++]=0;}
    redpos[nred]=p; redcnt[nred++]=c-50; for(int j=0;j<50;j++){tape[p++]=1;tape[p++]=0;tape[p++]=0;}
    if(rot==1){tape[p++]=1;tape[p++]=0;} else if(rot==2)tape[p++]=1;
  }
  if(p<8||tape[p-2]!=1||tape[p-1]!=0) return 0;
  ll q=p-2; static ll bs[MAXS]; int n=0; // bs[j]: where block j starts in the shortened tape
  for(;;){
    ll b=0; while(q>=3&&tape[q-3]==1&&tape[q-2]==0&&tape[q-1]==0){b++;q-=3;}
    if(b<8){ n--; break; } // the digit just read has no block of the list on its left: it is not part of the list
    Y[n]=b; bs[n]=q;
    if(n==MAXS-1) break;
    // the digit left of this block
    ll r=q; int zz=0; if(r>=2&&tape[r-2]==0&&tape[r-1]==0){zz=1;r-=2;}
    ll k=0; while(r>=2&&tape[r-2]==1&&tape[r-1]==0){k++;r-=2;}
    int has11=(r>=2&&tape[r-2]==1&&tape[r-1]==1); int dg=-1; ll e=0;
    if(!zz){ if(has11&&(k&1)){dg=2;e=(k-1)/2;r-=2;} else if(!has11&&k>=2&&!(k&1)){dg=0;e=k/2-1;} }
    else { if(has11&&!(k&1)){dg=3;e=k/2;r-=2;} else if(!has11&&(k&1)){dg=1;e=(k-1)/2;} }
    // D with e = 0 is 1 100 100: its last two triples were counted with the block
    if(dg<0&&!zz&&k==0&&Y[n]>=10&&q>=4&&tape[q-1]==1&&tape[q-2]==0&&tape[q-3]==0&&tape[q-4]==1){ dg=3; e=0; r=q-1; Y[n]-=1; }
    if(dg<0) break;
    if(dg>=2){ if(Y[n]<9) break; } // C and D end in a copy of 100 that was counted with the block
    // the block left of the digit must be there
    if(!(r>=24&&tape[r-3]==1&&tape[r-2]==0&&tape[r-1]==0)) break;
    n++; g[n]=dg; F2[n]=e; q=r;
  }
  // blocks 0..n and digits 1..n were read
  if(n<1) return 0;
  n2=n;
  static ll Yp[MAXS]; memcpy(Yp,Y,sizeof(ll)*(n2+1));
  for(int k=0;k<nred;k++){ ll mid=redpos[k]+75; int f=-1; for(int j=0;j<=n2;j++)if(bs[j]<=mid&&mid<bs[j]+3*Yp[j]){f=j;break;}
    if(f<0){ if(mid>=bs[n2]) return 0; continue; } // a long run left of the list stays where it is
    Y[f]+=redcnt[k]; }
  for(int j=1;j<=n2;j++) if(g[j]>=2) Y[j-1]-=1;
  cutcells=2; for(int j=0;j<=n2;j++){ cutcells+=3*Y[j]; if(j>=1)cutcells+=diglen(g[j],F2[j]); }
  ll have=0; for(int t=0;t<SD[0].n;t++)have+=SD[0].st[t].len*SD[0].st[t].cnt;
  if(cutcells>have){ printf("FATAL: second-form list longer than the tape\n"); exit(2); }
  trim_top(cutcells);
  return 1;
}
static int bulk2_ok(ull v,ull n){
  for(int j=0;j<=n2;j++){
    if(j>=1&&((v+n)>>(2*(j-1)))==(v>>(2*(j-1)))) break;
    ll dec=0; if(j>=1) dec+=cntdig(v,n,j,2);
    if(j>=1&&j+1<=n2) dec+=cntdig(v,n,j+1,1)+cntdig(v,n,j+1,2)+cntdig(v,n,j+1,3);
    if(Y[j]-dec<12) return 0;
  }
  return 1;
}
static ll bulk2(ll want){
  if(n2<1||n2>60) return 0;
  ull v=0; for(int j=n2;j>=1;j--) v=v*4+g[j];
  ull top=(((ull)1)<<(2*n2))-1; if(v>=top) return 0;
  ull n=top-v; if((ull)want<n) n=want;
  if(!bulk2_ok(v,n)){ ull lo=0,hi=n; while(hi-lo>1){ ull mid=lo+(hi-lo)/2; if(bulk2_ok(v,mid))lo=mid; else hi=mid; } n=lo; }
  if(n==0) return 0;
  ll carries=0;
  for(int j=1;j<=n2;j++){ ll st=cntdig(v,n,j,1)+cntdig(v,n,j,2)+cntdig(v,n,j,3);
    Y[j]-=cntdig(v,n,j,2); if(j>=2){ Y[j-1]-=st; carries+=st; Y[j-1]+=cntdig(v,n,j,0); } }
  Y[0]+=n+2*carries; v+=n; for(int j=1;j<=n2;j++){ g[j]=v&3; v>>=2; }
  return (ll)n;
}
int main(int c,char**v){
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=TNF+q*7+b*3; if(p[0]=='-'){tr[q][b][2]=-1;continue;} tr[q][b][0]=p[0]-'0';tr[q][b][1]=p[1]=='R'?1:-1;tr[q][b][2]=p[2]-'A';}
  ll N=(ll)strtold(v[1],0); int verbose=c>2?atoi(v[2]):1; int check=c>3?atoi(v[3]):0;
  prelen=0;precap=64;pre=malloc(64);nd=0;X[0]=0; cap=1<<16;tape=malloc(cap);
  // start: blank tape, state A: run raw from scratch: emulate by F at blank (state F reading 0 -> 0RA) : one step off; instead start in A
  { memset(tape,0,cap); ll pos=cap/2,hi=pos,lo=pos; int q=0; for(;;){int*x=tr[q][tape[pos]];tape[pos]=x[0];pos+=x[1];q=x[2]; if(pos<lo)lo=pos; if(pos>hi)hi=pos; if(q==5&&pos==hi)break;} while(lo<hi&&tape[lo]==0)lo++; parse(lo,hi);}
  if(c>4){ // start from a list: argv[4]=prefix bits (or "-"), then X_n d_n[e] ... X_1 d_1[e] X_0
    const char*p=v[4]; prelen=0; if(p[0]!='-'){prelen=strlen(p); for(ll i=0;i<prelen;i++)pre[i]=p[i]-'0';}
    int items=c-5; nd=(items-1)/2; 
    for(int t=0;t<items;t++){ int idx=nd-t/2; if(t%2==0)X[idx]=atoll(v[5+t]); else { const char*z=v[5+t]; d[idx]=z[0]-'A'; E[idx]=z[1]?atoll(z+1):0; } }
  }
  ll ng=0,nraw=0,nbulk=0,nbulk2=0,nsame=0,ndiff=0; int check5=(check==5); if(check5)check=0; int usebulk=(check==0||check==4); if(check==4)check=0; if(getenv("NOBULK"))usebulk=0;
  for(ll n=0;n<N;n++){
    if(check==1){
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
    if(inrle&&check5&&second_parse()){ // compare one visit of the second-form rule with the tape
      int m0=n2; static int g0[MAXS]; static ll Y0[MAXS],F0[MAXS]; memcpy(g0,g,sizeof g); memcpy(Y0,Y,sizeof Y); memcpy(F0,F2,sizeof F2);
      ll b=bulk2(1); static int g1[MAXS]; static ll Y1[MAXS]; memcpy(g1,g,sizeof g); memcpy(Y1,Y,sizeof Y);
      n2=m0; memcpy(g,g0,sizeof g); memcpy(Y,Y0,sizeof Y); push_second();
      rle_trip(); nraw++; if(halted){printf("HALT at visit %lld\n",n);return 0;}
      if(b==1&&inrle&&second_parse()){ int same=(n2==m0); for(int j=0;same&&j<=m0;j++){ if(Y[j]!=Y1[j])same=0; if(j&&(g[j]!=g1[j]||F2[j]!=F0[j]))same=0; }
        if(same)nsame++; else { ndiff++; if(ndiff<=10){ printf("SECOND-FORM DIFFERENCE at visit %lld\n from:",n); for(int j=m0;j>=0;j--){printf(" %lld",Y0[j]); if(j)printf(" %c%lld","ABCD"[g0[j]],F0[j]);}
          printf("\n rule:"); for(int j=m0;j>=0;j--){printf(" %lld",Y1[j]); if(j)printf(" %c%lld","ABCD"[g1[j]],F0[j]);}
          printf("\n tape:"); for(int j=n2;j>=0;j--){printf(" %lld",Y[j]); if(j)printf(" %c%lld","ABCD"[g[j]],F2[j]);} printf("\n"); } }
        push_second(); }
      continue; }
    if(inrle&&usebulk&&!getenv("NOSECOND")&&second_parse()){ ll b=bulk2(N-n); push_second(); if(b>0){ ng+=b; nbulk2++; n+=b-1; continue; } }
    if(!inrle&&usebulk){ ll b=bulk(N-n); if(b>0){ ng+=b; nbulk++; n+=b-1; continue; } }
    if(!inrle&&generic()){ng++; if(verbose==2&&(n&0xfffffff)==0){pr("AT",n);fflush(stdout);} continue;}
    if(verbose==1)pr("EXC",n);
    if(check==3)raw();
    else if(check==2){ keeprle=0;
      int nd0=nd; static int d0[MAXD]; static ll X0[MAXD],E0[MAXD]; memcpy(d0,d,sizeof d); memcpy(X0,X,sizeof X); memcpy(E0,E,sizeof E);
      ll pl=prelen; unsigned char*p0=malloc(pl+1); memcpy(p0,pre,pl);
      rle_trip(); int h1=halted; halted=0;
      int nd1=nd; static int d1[MAXD]; static ll X1[MAXD],E1[MAXD]; memcpy(d1,d,sizeof d); memcpy(X1,X,sizeof X); memcpy(E1,E,sizeof E);
      ll pl1=prelen; unsigned char*p1=malloc(pl1+1); memcpy(p1,pre,pl1);
      nd=nd0; memcpy(d,d0,sizeof d); memcpy(X,X0,sizeof X); memcpy(E,E0,sizeof E); prelen=pl; memcpy(pre,p0,pl);
      raw();
      int same=(h1==halted); if(same&&!halted){ same=(nd==nd1&&prelen==pl1&&!memcmp(pre,p1,pl1)); for(int i=0;same&&i<=nd;i++){ if(X[i]!=X1[i])same=0; if(i&&(d[i]!=d1[i]||E[i]!=E1[i]))same=0; } }
      if(!same){ printf("RLE MISMATCH at visit %lld\n",n); pr("raw",n); return 1; }
      free(p0); free(p1);
    }
    else rle_trip();
    nraw++;
    if(halted){printf("HALT at visit %lld\n",n);return 0;}
    if(verbose==1)pr("  ->",n);
  }
  if(inrle){ ll cells=0; for(int t=0;t<SD[0].n;t++)cells+=SD[0].st[t].len*SD[0].st[t].cnt; if(cells<((ll)1<<28)){ keeprle=0; inrle=0; readback(); } }
  if(check5)printf("second-form rule against the tape: %lld visits the same, %lld different\n",nsame,ndiff);
  pr("END",N); printf("generic %lld other %lld cell-by-cell steps %lld run-length steps %lld jumps %lld bulk %lld second-form bulk %lld\n",ng,nraw,rawsteps,rlesteps,njump,nbulk,nbulk2);
}
