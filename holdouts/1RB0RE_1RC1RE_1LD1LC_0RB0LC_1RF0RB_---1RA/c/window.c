// Zone front of 1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA (bit model), README section "The zone front".
//
// Window abstraction: keep only the K word bits ending at the front F (the last bit that differs from the periodic block
// aligned with the word's end) and the phase d = (n-1-F) mod 4; the block after F is clean; the state entering the
// window's first bit is an input chosen each lap.  One lap: run the pass over the window and 64 block bits, check that it
// is back in step with the block, new front F' = max(F, last differing bit), advance a = F' - F, slide the window.
// Every lap of the real model is a lap of this abstraction for some input, so a potential on window states that held
// for every input would bound the front.
//
//   window exact K IT        value iteration: largest mean advance per lap over all input sequences (K <= 16)
//   window input K L p0 p1 p2 p3   i.i.d. input with probabilities of X P Y Q (e.g. 1 0 0 0 for constant X)
//   window greedy K H L WARM  window heated by WARM laps of input X, then an adversary with H laps of lookahead
// Build: gcc -O2 -o window window.c
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum{X,P,Y,Q};
static const int D[4][2]={{P,X},{X,Y},{X,Q},{Y,Y}}; static const int INV[4]={1,1,0,0};
static const int PAT[4]={0,1,1,0};   // block bit at distance r (mod 4) from the word's last bit
#define M 64
#define KMAX 4096
static int K;
static int ex(int d,int j){return PAT[((d-j)%4+4)%4];}   // expected bit at column F+j when F is at distance d
typedef struct{ unsigned char b[KMAX]; int d; } W;      // b[i] = bit at column F-K+1+i
// one lap with input s; returns the advance, or -1 if the pass is not back in step with the block after the window
static int lap(W*w,int s){ static unsigned char b[KMAX+M], nb[KMAX+M];
  int r=X; for(int j=-K-200;j<=-K;j++) r=D[r][ex(w->d,j)];   // state a clean word would have here
  for(int i=0;i<K;i++) b[i]=w->b[i]; for(int j=1;j<=M;j++) b[K-1+j]=ex(w->d,j);
  int last=-1000000;
  for(int i=0;i<K+M;i++){ int col=i-K+1; nb[i]=b[i]^INV[s]; s=D[s][b[i]]; r=D[r][ex(w->d,col)]; if(nb[i]!=ex(w->d+2,col)) last=col; }
  if(s!=r||last>M-16) return -1;
  int a=last>0?last:0; w->d=((w->d+2-a)%4+4)%4; memcpy(w->b,nb+a,K); return a; }
static int lookahead(W*w,int H,int*arg){ if(!H) return 0; int bv=-1, o[4]={0,1,2,3};
  for(int i=3;i>0;i--){int j=rand()%(i+1),t=o[i];o[i]=o[j];o[j]=t;}
  for(int q=0;q<4;q++){ W c=*w; int a=lap(&c,o[q]); if(a<0) continue; int dm; a+=lookahead(&c,H-1,&dm); if(a>bv){bv=a;*arg=o[q];} }
  return bv; }
static void clean(W*w){ w->d=0; for(int i=0;i<K;i++) w->b[i]=ex(0,i-K+1); }
int main(int c,char**v){
  if(c<4){ fprintf(stderr,"usage: see header\n"); return 1; }
  K=atoi(v[2]); srand(12345);
  if(!strcmp(v[1],"exact")){ int IT=atoi(v[3]); long NN=4L<<K; int*succ=malloc(sizeof(int)*NN*4); signed char*adv=malloc(NN*4); int bad=0;
    for(long n=0;n<NN;n++) for(int s=0;s<4;s++){ W w; w.d=n&3; for(int i=0;i<K;i++) w.b[i]=(n>>(2+i))&1;
      int a=lap(&w,s); long o=0; for(int i=0;i<K;i++) o|=(long)w.b[i]<<(2+i); o|=w.d; if(a<0){bad++;a=0;o=n;} succ[n*4+s]=o; adv[n*4+s]=a; }
    double*h=calloc(NN,8),*h2=calloc(NN,8);
    for(int it=1;it<=IT;it++){ double mx=-1e18;
      for(long n=0;n<NN;n++){ double b=-1e18; for(int s=0;s<4;s++){ double x=adv[n*4+s]+h[succ[n*4+s]]; if(x>b)b=x; } h2[n]=b; if(b>mx)mx=b; }
      double*t=h;h=h2;h2=t; if(it==IT) printf("exact K=%d: best total advance in %d laps %.0f, mean %.4f per lap (not in step: %d)\n",K,IT,mx,mx/IT,bad); }
  } else if(!strcmp(v[1],"input")){ long L=atol(v[3]); double p[4]; for(int i=0;i<4;i++) p[i]=atof(v[4+i]);
    W w; clean(&w); long tot=0;
    for(long t=0;t<L;t++){ double u=rand()/(RAND_MAX+1.0); int s=0; while(s<3&&u>=p[s]){u-=p[s];s++;} int a=lap(&w,s); if(a<0){printf("not in step\n");return 1;} tot+=a; }
    printf("input K=%d p=(%g %g %g %g): mean advance %.4f per lap over %ld laps\n",K,p[0],p[1],p[2],p[3],(double)tot/L,L);
  } else if(!strcmp(v[1],"greedy")){ int H=atoi(v[3]); long L=atol(v[4]); long WARM=atol(v[5]); W w; clean(&w);
    for(long t=0;t<WARM;t++) lap(&w,X);
    long tot=0; for(long t=0;t<L;t++){ int s=X; lookahead(&w,H,&s); tot+=lap(&w,s); }
    printf("greedy K=%d H=%d (after %ld warm laps): mean advance %.4f per lap over %ld laps\n",K,H,WARM,(double)tot/L,L);
  }
  return 0; }
