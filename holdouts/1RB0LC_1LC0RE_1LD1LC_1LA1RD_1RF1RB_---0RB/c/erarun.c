/* Era map (DeepMind nextStack516, with the halt case) of 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB,
   run-length form of py/era.py (nxt_rl), with exact machine step counts per era (formula checked against
   the raw machine by py/era.py validate_steps / this program's --check).

   A mode-0 configuration: 0^inf A>0 1^(d1+1) 0 ... 0 1^(dn+1) 0^inf, R = [d1..dn].
   usage: erarun ERAS [report_every]          (prints stats; exits 3 on HALT)
          erarun --dump ERAS                   (prints every R, for comparison with py)
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef int64_t i64;
typedef unsigned __int128 u128;
#define MAXL 4096
static i64 R[MAXL], R2[MAXL]; static int n;          /* current list */
static i64 seg[MAXL]; static int ns;                 /* ws segments, seg[0] is the front */
static u128 steps;
static int bonus_flag;

static void print128(u128 x, char *buf){ char t[64]; int i=0; if(!x){strcpy(buf,"0");return;} while(x){t[i++]='0'+(int)(x%10);x/=10;} for(int j=0;j<i;j++)buf[j]=t[i-1-j]; buf[i]=0; }

/* output list built at the back of R2 and then copied, built in reverse: out[0] is front */
static i64 out[MAXL]; static int no;   /* stored reversed: out[no-1] is the front */
static void push_front(i64 v){ if(no>=MAXL){fprintf(stderr,"overflow\n");exit(2);} out[no++]=v; }
static void bumpn(i64 a){ if(!a) return; if(no==0) push_front(a-1); else out[no-1]+=a; }

/* drain: segments s[0..m-1] (front first), counter c, stack 'out' (front at end) */
static void drain(i64 *s, int m, i64 c){
  for(int i=0;i<m;i++){
    i64 a=s[i];
    steps += 2*(u128)a*(u128)c + (u128)a*(u128)(a-1) + 4*(u128)a;   /* sum over the a w10: 2c+4, c increasing */
    c+=a; bumpn(a);
    if(i+1<m){ push_front(c); c=1; steps += 3; }
  }
  steps += (u128)(2*c);                                 /* final sweep over c */
  bumpn(1); push_front(c+1);
}

/* one era; returns 0 ok, 1 halt. stats out params */
static i64 st_cross, st_kturn; static int st_end;
static int era(void){
  /* scan */
  int i; i64 k;
  ns=1; seg[0]=0; st_end=0;
  i64 eat=0, cross=0;
  if(n==0){ k=0; i=0; }
  else {
    k=R[0]+1; i=1;
    for(;;){
      if(i==n){ if(k&1) return 1; break; }
      if(!(k&1)) break;
      /* cross: prepend k/2 w10 to the front segment, then a w010 */
      seg[0]+=k/2; eat+=k/2;
      memmove(seg+1,seg,sizeof(i64)*ns); seg[0]=0; ns++; if(ns>=MAXL){fprintf(stderr,"seg overflow\n");exit(2);}
      cross++; k=R[i]; i++;
    }
    seg[0]+=k/2; eat+=k/2;
    if(i==n) st_end=1;
  }
  st_cross=cross; st_kturn=k;
  /* turn: R0 = R[i..] */
  i64 c0 = (i==n)?1:R[i]+2;
  int rs = (i==n)? n : i+1;     /* start of R0 */
  no=0; for(int j=n-1;j>=rs;j--) push_front(R[j]);
  bonus_flag=0;
  if(n==0){ /* special: nextStack [] = turnBOut [] [] */ }
  steps += 1 + 2*(u128)eat + 3*(u128)cross;
  if(seg[0]>0){ seg[0]--; steps += 8; drain(seg,ns,c0+2); }
  else if(ns==1){ push_front(c0+2); steps += 8; /* not validated: ws empty */ }
  else { bonus_flag=1; seg[1]+=1; steps += 8; drain(seg+1,ns-1,c0+1); /* not validated */ }
  n=no; for(int j=0;j<no;j++) R[j]=out[no-1-j];
  return 0;
}

int main(int argc,char**argv){
  int dump=0; int a=1;
  if(argc>1 && !strcmp(argv[1],"--dump")){dump=1;a=2;}
  i64 E = (i64)atof(argv[a]); i64 rep = argc>a+1 ? (i64)atof(argv[a+1]) : E/20+1;
  n=1; R[0]=3; steps=0;   /* blank tape reaches [3]; its step offset is added by the caller */
  i64 bon=0, ends=0, maxlen=0, lenh[16]={0}, kturnh[8]={0}; i64 minkx=1LL<<62; i64 zeros=0;
  i64 crossh[16]={0}; i64 lastk=-1, lastke=0, dh[64]={0}; i64 dmaxk[64]; for(int j=0;j<64;j++) dmaxk[j]=-1; int trunkbad=0; i64 smallh[16]={0}; i64 lastsmall[16]={0};
  for(i64 e=1;e<=E;e++){
    if(era()){ char b[64]; print128(steps,b); printf("HALT at era %lld, steps after [3]: %s\n",(long long)e,b); return 3; }
    if(n==2 && R[0]>=8 && (R[0]-8)%72==0 && R[1]==(R[0]-8)/2+2){
      i64 k=(R[0]-8)/72;
      if(e!=27*k+2) trunkbad++;
      if(lastk>=0){ i64 d=k-lastk; if(d<0||d>63) trunkbad++; else { dh[d]++; if(dmaxk[d]<0) dmaxk[d]=lastk; } }
      lastk=k; lastke=e;
    }
    if(bonus_flag) bon++;
    if(st_end) ends++;
    if(n>maxlen) maxlen=n;
    lenh[n<15?n:15]++; crossh[st_cross<15?st_cross:15]++;
    if(st_cross>0){ if(st_kturn<minkx) minkx=st_kturn; if(st_kturn<16) kturnh[st_kturn/2]++; }
    for(int j=0;j<n;j++){ if(R[j]==0) zeros++; if(R[j]<16){smallh[R[j]]++; lastsmall[R[j]]=e;} }
    if(dump){ printf("%lld",(long long)e); for(int j=0;j<n;j++) printf(" %lld",(long long)R[j]); printf("\n"); }
    else if(e%rep==0 || e==E){
      char b[64]; print128(steps,b);
      i64 w=0; for(int j=0;j<n;j++) w+=R[j]+1;
      printf("era %lld steps %s weight %lld w%%2 %lld len %d R0 %lld | bonus %lld ends %lld zeros %lld maxlen %lld minK_after_cross %lld\n",
        (long long)e,b,(long long)w,(long long)(w&1),n,(long long)R[0],(long long)bon,(long long)ends,(long long)zeros,(long long)maxlen,(long long)minkx);
      fflush(stdout);
    }
  }
  if(!dump){
    printf("trunk C0(k)=[72k+8,36k+2]: last k %lld at era %lld; visits at era != 27k+2: %d\n",(long long)lastk,(long long)lastke,trunkbad);
    printf("trunk steps k->k+d (d: count, first k):"); for(int j=0;j<64;j++) if(dh[j]) printf(" %d:%lld,k=%lld",j,(long long)dh[j],(long long)dmaxk[j]); printf("\n");
    printf("len hist:"); for(int j=0;j<16;j++) if(lenh[j]) printf(" %d:%lld",j,(long long)lenh[j]); printf("\n");
    printf("blocks crossed hist:"); for(int j=0;j<16;j++) if(crossh[j]) printf(" %d:%lld",j,(long long)crossh[j]); printf("\n");
    printf("entries < 16 (count, last era):"); for(int j=0;j<16;j++) if(smallh[j]) printf(" %d:%lld@%lld",j,(long long)smallh[j],(long long)lastsmall[j]); printf("\n");
    printf("k at turn after a cross (0,2,4,..,14):"); for(int j=0;j<8;j++) printf(" %lld",(long long)kturnh[j]); printf("\n");
  }
  return 0;
}
