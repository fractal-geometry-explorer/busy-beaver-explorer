// single-thread deficit word pass (same rules as piperun.c), logs the end of every round.
// per round: r, stop displacement d = F_r - F_{r-1} (absolute cells), junk flag, last K blocks: type,count
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define K 10
int main(int argc,char**argv){
  long R=atol(argv[1]); long WA=argc>2?atol(argv[2]):0, WB=argc>3?atol(argv[3]):-1; long N=1L<<28; uint8_t*T=calloc(N,1); long F0=N/2; T[F0]=1; long prevstop=F0; // word "1"
  long hist=0;
  for(long r=1;r<=R;r++){
    long F=F0-2*r; T[F]=1;T[F+1]=0;
    long p=F,e=0,c=0; char ty[64]; long cnt[64]; long ps[64]; int nb=0;
    for(;;){
      if(e<62&&c==(1L<<e))break;
      uint8_t*w=T+p; long n= e<40? (1L<<e)-c : -1;
      if(w[0]==0){ w[0]=1;c++; ty[nb%64]='z';cnt[nb%64]=n;ps[nb%64]=p;nb++; continue;}
      if(w[2]==0){ int b= e==0?0:!(c&1); w[0]=b;w[1]=0; ty[nb%64]=b?'B':'A';cnt[nb%64]=n;ps[nb%64]=p;nb++; if(e>0){e--;c/=2;} p+=3;}
      else if(w[1]==0&&w[3]==0){ ty[nb%64]='D';cnt[nb%64]=n;ps[nb%64]=p;nb++; e++;c*=2;p+=4;}
      else if(w[1]==0){ ty[nb%64]='x';cnt[nb%64]=n;ps[nb%64]=p;nb++; w[0]=0;w[2]=0;w[3]=1;c++; }
      else { printf("111 round %ld\n",r); return 0;}
    }
    // p is the stop cell (written 1)
    long d=p-prevstop; int junk=T[p+1]==1;
    hist++; int inw=r>=WA&&r<=WB; if(!inw && (d>0 && r%5000)) {prevstop=p; continue;} if(inw){printf("W ");for(long i=p-24;i<p+12;i++)putchar(i==prevstop?'[':' '),putchar('0'+T[i]);printf("\n");} printf("%ld %ld %d ",r,d,junk);
    int s=nb-K<0?0:nb-K; for(int i=s;i<nb;i++) printf("%c%ld@%ld ",ty[i%64],cnt[i%64],ps[i%64]-p); printf("\n");
    prevstop=p;
  }
}
