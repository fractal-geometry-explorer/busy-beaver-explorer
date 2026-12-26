/* Look for restarts of the pass map near the widths where a small q can occur.
   usage: windows LO HI BITS [1]   octaves 2^LO..2^HI of N, chains up to BITS bits; with 1, list the states with q <= QM
          windows brute N [1]     the same list by following the map all the way (QM is an environment variable)
   gcc -O2 -o windows windows.c.  Slower than restarts.c but independent of its algebra. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef __int128 L;
static int v2(L n){ uint64_t a=(uint64_t)n; if(a) return __builtin_ctzll(a); return 64+__builtin_ctzll((uint64_t)(n>>64)); }
static void pr(L n){ char b[50]; int i=49; b[i]=0; if(!n)b[--i]='0'; while(n){b[--i]='0'+(int)(n%10);n/=10;} fputs(b+i,stdout); }
/* returns 1 at a restart */
static inline int nx(L*N,L*q){ L p=*N-2-*q; int j=v2(p); if(*q-j<-1) return 1; L T=(p>>j)+*q-j+2; int r=v2(T); *N+=2+r; *q=((T>>r)+5)/2; return 0; }
typedef struct{double t;int bits;uint64_t n;int s;}C; static C ch[4000000]; static int nc;
static int cc(const void*a,const void*b){ double x=((C*)a)->t,y=((C*)b)->t; return x<y?-1:x>y?1:((C*)a)->bits-((C*)b)->bits; }
static int BITS;
static void rec(uint64_t n,int s,int bits,int d){ while(!(n&1)){n>>=1;s--;} double t=(double)n/(double)(1ull<<s); ch[nc++]=(C){t,bits,n,s}; if(d>14||nc>3900000) return;
  for(int r=0;bits+r+1<BITS;r++){ int s1=s+r+1; if(s1>60||(1ull<<s1)<=n) continue; for(int j=1;bits+r+1+j+1<=BITS;j++) if(s1+j<=62) rec((1ull<<s1)-n+(n<<j),s1+j,bits+r+1+j+1,d+1); } }
static int cl(const void*a,const void*b){ L x=*(L*)a,y=*(L*)b; return (x>y)-(x<y); }
int main(int c,char**v){
  int QM=6; if(getenv("QM"))QM=atoi(getenv("QM"));
  if(!strcmp(v[1],"brute")){ L N=20,q=5,E=(L)atoll(v[2]); long cnt=0,n=0; while(N<E){ if(q<=QM){ if(c>3){pr(N);printf(" q=%d\n",(int)q);} cnt++; } n++; if(nx(&N,&q)){ L p=N-2-q; int j=v2(p); L u=p>>j; printf("restart N=");pr(N);printf(" q=%d j=%d buffer mod 3 = %d\n",(int)q,j,(int)(((((L)1<<((j-(int)q-1)&1))*(u%3))+1)%3)); q=N/3; N+=1; } } printf("small %ld passes %ld\n",cnt,n); return 0; }
  int lo=atoi(v[1]),hi=atoi(v[2]); BITS=atoi(v[3]); rec(1,0,0,0); qsort(ch,nc,sizeof(C),cc); int m=0; for(int i=0;i<nc;i++) if(!m||ch[i].t!=ch[m-1].t) ch[m++]=ch[i]; nc=m; fprintf(stderr,"chains %d\n",nc);
  int R=c>4?atoi(v[4]):0; /* list small q too */
  static L w[8000000];
  for(int o=lo;o<hi;o++){ long nw=0; L A=(L)1<<o,B=A*2;
    for(int i=0;i<nc;i++) for(int q=3;q<=(R?QM:40);q++){ if(!R&&ch[i].bits+q+2>BITS+5) break; int W=2*q-5; /* N = 2^r W / t in [A,B) */
        /* N = floor(W*2^k/n), scaled into [2^o,2^(o+1)) */
        uint64_t n=ch[i].n, rem=0; L N=0; { uint64_t a=W/n; rem=W%n; N=a; int guard=0; while(N<A&&guard++<250){ rem<<=1; N<<=1; if(rem>=n){rem-=n;N|=1;} } while(N>=B) N>>=1; }
        if(nw<7999999) w[nw++]=N; }
    qsort(w,nw,sizeof(L),cl); L N=0,q=0; long win=0;
    for(long i=0;i<nw;i++){ L s=w[i]-60-3*o, e=w[i]+60+6*o; if(s<N&&N) ; else { N=s-260; q=N/3; if(((N-2-q)&1)==0)q++; win++; }
      while(N<e){ if(R&&N>=A&&N<B&&q<=QM&&N>s){ pr(N);printf(" q=%d\n",(int)q); }
        L M=N,Q=q; if(nx(&N,&q)){ if(N>=s-20){ L p=M-2-Q; int j=v2(p); L u=p>>j; int md=(int)((((L)1<<((j-(int)Q-1)&1))*(u%3)+1)%3); printf("restart 2^%d N=",o);pr(M);printf(" q=%d j=%d buffer mod 3 = %d\n",(int)Q,j,md); fflush(stdout);} q=N/3;N+=1; if(((N-2-q)&1)==0)q++; } } }
    if(!R) fprintf(stderr,"octave %d: %ld windows\n",o,win); }
}
