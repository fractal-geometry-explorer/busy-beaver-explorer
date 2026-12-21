// midlog MAXSTEPS: run T from blank; at each D arrival at cell (epoch origin + n + 5) from the right, compute the
// list of lengths of runs of >=5 ones right of that cell; when it changes, print the previous and current tape.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,1},{1,1},{1,0},{0,0},{-1,1},{0,1}};
static const int Dm[6][2]={{1,-1},{1,-1},{1,-1},{-1,1},{0,-1},{-1,-1}};
static const int Q[6][2]={{1,4},{2,3},{3,5},{0,3},{-1,1},{3,5}};
#define N (1<<16)
static unsigned char t[N], prev[N];
long lo,hi; long plo,phi; long long pstep;
void rle(unsigned char*a,long s,long e,long mark){
  long i=s; while(i<=e){ long j=i; while(j<=e&&a[j]==a[i]) j++; long L=j-i;
    if(i<=mark&&mark<j) printf(" |"); if(L>1) printf(" %d^%ld",a[i],L); else printf(" %d",a[i]); i=j;}
  printf("\n");
}
int sig(long B,int*out){ int k=0; long i=B+1; while(i<=hi){ if(t[i]){long j=i; while(j<=hi&&t[j]) j++; if(j-i>=7&&k<64) out[k++]=j-i; i=j;} else i++;} return k;}
int main(int argc,char**argv){
  long long mx=atoll(argv[1]); long long K1=atoll(argv[2]); long h=N/2; lo=hi=h; int q=0; long long k=0;
  long org=h, B=h+1000000; int n=0; int inside=1; int ps[64],cs[64],pk=-1,ck; int ss[64],sk=-1,run=0; static unsigned char st0[N],st1[N]; long s0lo=0,s0hi=0,s1lo=0,s1hi=0; long long s0k=0,s1k=0; long long ev=0;
  while(k<mx){
    int r=t[h]; if(q==4&&r==0){printf("HALT %lld\n",k+1);return 0;}
    t[h]=W[q][r]; int nq=Q[q][r]; h+=Dm[q][r]; q=nq; k++;
    if(h<lo){lo=h; if(q==5){ org=h; long j=h+1; while(t[j]) j++; n=j-h-1; B=org+n+5; inside=0;
        printf("EPOCH %lld n=%d\n",k,n);}}
    if(h>hi) hi=h;
    if(h<=B&&!inside){inside=1; if(q==3){ ev++;
        if(k>=K1){printf("%lld:",k); rle(t,B-3,hi,B);} ck=sig(B,cs);
        int same_prev = (pk>=0 && ck==pk && !memcmp(cs,ps,ck*sizeof(int)));
        int same_stable = (sk>=0 && ck==sk && !memcmp(cs,ss,ck*sizeof(int)));
        if(same_stable){ run=0; memcpy(st0+lo,t+lo,hi-lo+1); s0lo=lo; s0hi=hi; s0k=k; }
        else {
          if(!same_prev){ run=1; memcpy(st1+lo,t+lo,hi-lo+1); s1lo=lo; s1hi=hi; s1k=k; } else run++;
          if(sk<0 || run>=16){
            if(sk>=0){ printf("CHANGE n=%d B=%ld\n before %lld:",n,B-org,s0k); rle(st0,org-3,s0hi,B);
              printf(" first  %lld:",s1k); rle(st1,org-3,s1hi,B);
              printf(" stable %lld:",k); rle(t,org-3,hi,B); fflush(stdout);}
            sk=ck; memcpy(ss,cs,ck*sizeof(int)); run=0; memcpy(st0+lo,t+lo,hi-lo+1); s0hi=hi; s0k=k; }
        }
        pk=ck; memcpy(ps,cs,ck*sizeof(int)); }}
    if(h>B+3) inside=0;
  }
  printf("RUNNING %lld\n",k); return 0;
}
