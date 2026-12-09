// Zone front of 1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA on the real orbit (README, "The zone front").
// Runs the bit model from the word 001 (8 bits a table lookup).  Front F = largest index, over all laps so far, of a bit
// that differs from the periodic block aligned with the word's end.  Per lap: advance a = growth of F; prints F/n, the
// largest catch-up max over windows of sum(a - 2) (bits the front gained on the word's end), the histogram of a, and the
// histogram of excursion heights of sum(a - 2) above its running minimum.
// Build: gcc -O3 -o frontrun frontrun.c     Run: ./frontrun 1000000   (13 minutes)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum{X,P,Y,Q};
static const unsigned char D[4][2]={{P,X},{X,Y},{X,Q},{Y,Y}}; static const unsigned char INV[4]={1,1,0,0};
static const int PAT[4]={0,1,1,0};
unsigned char TO[4][256], TS[4][256];
int main(int c,char**v){ long L=atol(v[1]);
  for(int s0=0;s0<4;s0++) for(int x=0;x<256;x++){int s=s0,o=0; for(int i=0;i<8;i++){int b=(x>>i)&1; o|=(b^INV[s])<<i; s=D[s][b];} TO[s0][x]=o; TS[s0][x]=s;}
  long cap=(4*L+64)/8+16; unsigned char*w=calloc(cap,1); long n=3; // bit j in byte j>>3, bit j&7
  #define GET(j) ((w[(j)>>3]>>((j)&7))&1)
  #define SET(j,b) do{ if(b) w[(j)>>3]|=1<<((j)&7); else w[(j)>>3]&=~(1<<((j)&7)); }while(0)
  SET(2,1);
  long F=0; long hist[8]={0}; double cur=0,best=0; long bl=0,cs=0; long ex[64]={0}; long S=0;
  for(long t=1;t<=L;t++){
    // bit 0 untouched: process bits 1..7 of byte 0 bitwise, then bytes
    int s=X; long nb=(n+7)>>3; unsigned char b0=w[0];
    for(int i=1;i<8 && i<n;i++){int b=(b0>>i)&1; if(b^INV[s]) b0|=1<<i; else b0&=~(1<<i); s=D[s][b];}
    w[0]=b0;
    long full=n>>3; // bytes fully inside
    for(long k=1;k<full;k++){ unsigned char x=w[k]; w[k]=TO[s][x]; s=TS[s][x]; }
    if(full>=1) for(long j=full*8;j<n;j++){int b=GET(j); SET(j,b^INV[s]); s=D[s][b];}
    if(s==X||s==Q){printf("HALT lap %ld\n",t);return 0;}
    if(s==P){SET(n,1);SET(n+1,0);n+=2;} else {SET(n,1);SET(n+1,1);SET(n+2,0);n+=3;}
    if(t<20) continue;
    long f=n-1; while(f>0 && GET(f)==PAT[(n-1-f)&3]) f--;
    long a=f>F?f-F:0; if(t==20)a=0; if(f>F)F=f; hist[a<7?a:7]++;
    S+=a-2;
    if(cur<0){cur=0;cs=t;} cur+=a-2; if(cur>best){best=cur;bl=t-cs+1;}
    // excursion heights above running min: record when a new min is set
    static long lastmin=0, exh=0; if(S<lastmin){ if(exh>0){ int e=exh/2; ex[e<63?e:63]++; } lastmin=S; exh=0;} else if(S-lastmin>exh) exh=S-lastmin;
    if((t&(t-1))==0||t%100000==0){ printf("lap %ld n=%ld F=%ld F/n=%.4f best_excess=%.0f over %ld laps\n",t,n,F,(double)F/n,best,bl); fflush(stdout);}
  }
  for(int i=0;i<8;i++) printf("a=%d %ld\n",i,hist[i]);
  printf("excursion height histogram (height/2: count)\n"); for(int i=0;i<64;i++) if(ex[i]) printf("%d %ld\n",2*i,ex[i]);
}
