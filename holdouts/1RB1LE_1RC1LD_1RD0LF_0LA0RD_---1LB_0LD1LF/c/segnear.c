// segnear: seg.c plus, with NEAR=1 in the environment, a tally on stderr of the three cells left of the head
// (nearest first) each time F reads 0 or B reads 1 (the halting pattern is 010, holdouts .../lean/Halt.lean),
// and a CTX line with 40 cells of context for every F 011.
// seg TAPE ORG HEAD STATE B MAXEV [MAXSTEPS] [QUIET]
// cells: tape[i] is cell ORG+i. Runs T. Event: head comes to cell <= B from > B+3. END: F at new left end.
// Prints for each event (or only the last if QUIET): KIND STEPS STATE HEAD ORG TAPE  (ORG = cell of first char)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,1},{1,1},{1,0},{0,0},{-1,1},{0,1}};
static const int Dm[6][2]={{1,-1},{1,-1},{1,-1},{-1,1},{0,-1},{-1,-1}};
static const int Q[6][2]={{1,4},{2,3},{3,5},{0,3},{-1,1},{3,5}};
#define N (1<<25)
static unsigned char t[N];
long lo,hi,off;
static long long cnt[2][8]; static int near=0;
static void dump(void){ if(!near) return; for(int a=0;a<2;a++) for(int b=0;b<8;b++) if(cnt[a][b]) fprintf(stderr,"%c%d%d%d %lld\n",a?'B':'F',(b>>2)&1,(b>>1)&1,b&1,cnt[a][b]); }
void pr(long long k,int q,long h,const char*tag){
  long s=lo, e=hi; while(e>s&&!t[e]) e--; if(e<h) e=h;
  while(s<h && !t[s] && s<e) s++;
  printf("%s %lld %c %ld %ld ",tag,k,"ABCDEF"[q],h-off,s-off);
  for(long i=s;i<=e;i++) putchar('0'+t[i]); putchar('\n');
}
int main(int argc,char**argv){
  char*s=argv[1]; long org=atol(argv[2]); long hd=atol(argv[3]); int q=argv[4][0]-'A'; long B=atol(argv[5]); long maxev=atol(argv[6]);
  long long mx=argc>7?atoll(argv[7]):(1LL<<62); int quiet=argc>8?atoi(argv[8]):0;
  near=getenv("NEAR")!=0; atexit(dump);
  off=N/2; int L=strlen(s); for(int i=0;i<L;i++) t[off+org+i]=s[i]-'0';
  long h=off+hd; lo=off+org; hi=off+org+L-1; if(h<lo) lo=h; if(h>hi) hi=h;
  long long k=0; int inside=(hd<=B); long ev=0;
  while(k<mx){
    int r=t[h];
    if(near&&((q==5&&r==0)||(q==1&&r==1))) {int b=t[h-1]*4+t[h-2]*2+t[h-3]; cnt[q==1][b]++; if(q==5&&b==3){fprintf(stderr,"CTX%ld ",h-off); for(long i=h-40;i<=h+12;i++) fputc(i==h?'|':'0'+t[i],stderr); fputc('\n',stderr);}}
    if(q==4&&r==0){pr(k,q,h,"HALT");return 0;}
    t[h]=W[q][r]; int nq=Q[q][r]; h+=Dm[q][r]; q=nq; k++;
    if(h<lo){lo=h; if(q==5){pr(k,q,h,"END");return 0;}}
    if(h>hi) hi=h;
    long hp=h-off;
    if(hp<=B&&!inside){inside=1; ev++; if(!quiet||ev>=maxev) pr(k,q,h,"EV"); if(ev>=maxev) return 0;}
    if(hp>B+3) inside=0;
    if(h<=1||h>=N-2){printf("OVF\n");return 1;}
  }
  pr(k,q,h,"MAX"); return 0;
}
