// evrun TAPE HEAD STATE B MAXEV [MAXSTEPS]: run T; print an event line each time the head comes to cell <= B from > B+3,
// and an END line when F reaches the left end of the visited tape (head < lo). Prints step, state, tape.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,1},{1,1},{1,0},{0,0},{-1,1},{0,1}};
static const int Dm[6][2]={{1,-1},{1,-1},{1,-1},{-1,1},{0,-1},{-1,-1}};
static const int Q[6][2]={{1,4},{2,3},{3,5},{0,3},{-1,1},{3,5}};
#define N (1<<24)
static unsigned char t[N];
long lo,hi,off;
void pr(long long k,int q,long h,const char*tag){
  long e=hi; while(e>lo&&!t[e]) e--; if(e<h) e=h;
  printf("%s %lld %c %ld ",tag,k,"ABCDEF"[q],h-off);
  for(long i=off<lo?off:lo;i<=e;i++) putchar('0'+t[i]); putchar('\n');
}
int main(int argc,char**argv){
  char*s=argv[1]; long hd=atol(argv[2]); int q=argv[3][0]-'A'; long B=atol(argv[4]); long maxev=atol(argv[5]);
  long long mx=argc>6?atoll(argv[6]):(1LL<<62);
  off=N/2; int L=strlen(s); for(int i=0;i<L;i++) t[off+i]=s[i]-'0';
  long h=off+hd; lo=off; hi=off+L-1; long long k=0; int inside=(hd<=B); long ev=0;
  while(k<mx){
    int r=t[h]; if(q==4&&r==0){pr(k,q,h,"HALT");return 0;}
    t[h]=W[q][r]; int nq=Q[q][r]; h+=Dm[q][r]; q=nq; k++;
    if(h<lo){lo=h; if(q==5){pr(k,q,h,"END");return 0;}}
    if(h>hi) hi=h;
    long hp=h-off;
    if(hp<=B&&!inside){inside=1; pr(k,q,h,"EV"); if(++ev>=maxev) return 0;}
    if(hp>B+3) inside=0;
    if(h<=1||h>=N-2){printf("OVF\n");return 1;}
  }
  pr(k,q,h,"MAX"); return 0;
}
