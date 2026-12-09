// per round: at left-going crossing of the middle, print left word and right word (periodic middle stripped)
#include <stdio.h>
#include <stdlib.h>
#define W (1<<24)
static unsigned char tp[W];
int main(int argc,char**argv){
  long long N=atoll(argv[1]); long every=argc>2?atol(argv[2]):1;
  int wr[6][2]={{1,0},{1,1},{1,0},{0,1},{0,1},{1,0}};
  int mv[6][2]={{1,1},{1,1},{-1,1},{-1,1},{0,-1},{1,-1}};
  int nx[6][2]={{1,2},{2,0},{3,0},{4,0},{-1,5},{1,5}};
  long p0=W/2+W/4, p=p0, lo=p,hi=p; int s=0; long long t; int side=1; long round=0;
  for(t=0;t<N;t++){
    int b=tp[p]; int n=nx[s][b]; if(n<0){printf("HALT %lld\n",t);return 0;}
    tp[p]=wr[s][b]; p+=mv[s][b]; s=n; if(p<lo)lo=p; if(p>hi)hi=p;
    if(hi-lo<200) continue;
    long c=(lo+hi)/2;
    if(side==1 && p<c-40){ side=0; round++;
      if(round%every==0){
      // right part: from p+12, periodic region
      long i=p+12; while(i+11<=hi && tp[i]==tp[i+11]) i++;
      // align start of right word to grid: positions ≡ p0 mod 11
      long j=i; while(((j-p0)%11+11)%11) j--;
      long kr=(j-(p+12))/11;
      long l=p-12; while(l-11>=lo && tp[l]==tp[l-11]) l--;
      long jl=l; while(((jl-p0)%11+11)%11!=10) jl++;
      long kl=(l>lo)?0:0; kl=(p-12-jl)/11;
      printf("%ld %lld lo=%ld hi=%ld kl=%ld kr=%ld L:",round,t+1,lo-p0,hi-p0,kl,kr);
      for(long q=lo;q<=jl;q++) putchar('0'+tp[q]);
      printf(" R:"); for(long q=j;q<=hi;q++) putchar('0'+tp[q]); putchar('\n'); }
    }
    if(side==0 && p>c+40) side=1;
  }
}
