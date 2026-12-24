// wallex: exhaustive version of wallfuzz. Wall = first NC cells of the real tape at the first right-end turn after T0.
// Right side = every binary word of length LEN (optionally 00-free), then blank. Head starts on first blank in turn state,
// or (mode 1) on the first cell right of the wall in each of the 6 states.  usage: wallex M T0 NC LEN STEPS free00 mode
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){ const char*m=argv[1]; long long T0=(long long)atof(argv[2]); long NC=atol(argv[3]); int LEN=atoi(argv[4]); long long ST=(long long)atof(argv[5]); int fr=atoi(argv[6]); int mode=atoi(argv[7]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1L<<26; unsigned char*tp=calloc(L,1); long p=L/2,lo=p,hi=p; int st=0;
  for(long long n=0;;n++){ int r=tp[p]; int d=D[st][r]; tp[p]=W[st][r]; st=S[st][r]; p+=d; if(p<lo)lo=p; if(p>hi){hi=p; if(n>=T0)break;} }
  static unsigned char wall[200000]; for(long i=0;i<NC;i++)wall[i]=tp[lo+i]; int st0=st;
  long M=400000; unsigned char*t=malloc(M); long halts=0,tot=0,nolimit=0;
  for(long w=0;w<(1L<<LEN);w++){ int ok=1; if(fr) for(int i=0;i+1<LEN;i++) if(!((w>>i)&1)&&!((w>>(i+1))&1)) ok=0; if(!ok)continue;
   for(int s0=0;s0<(mode?6:1);s0++){
    memset(t,0,M); long base=M/4; memcpy(t+base,wall,NC); for(int i=0;i<LEN;i++)t[base+NC+i]=(w>>i)&1;
    long pp= mode? base+NC : base+NC+LEN; int s= mode? s0: st0; int halted=0; long long n; long l2=base; tot++;
    for(n=0;n<ST;n++){ int r=t[pp]; if(H[s][r]){halted=1;break;} int d=D[s][r]; t[pp]=W[s][r]; s=S[s][r]; pp+=d; if(pp<l2)l2=pp; if(pp<1000||pp>M-1000)break; }
    if(halted && pp<base){ halts++; if(halts<=12){printf("HALT start %c after %lld steps edge moved %ld at cell %ld: ",'A'+(mode?s0:st0),n,base-l2,pp-base); for(int i=0;i<LEN;i++)putchar('0'+((w>>i)&1)); puts("");} }
   }}
  printf("%ld runs, %ld halts\n",tot,halts);
}
