// L alone: blank-left tape of 3-cell words, entered from the right in state B or D; count bounces per exit state run
#include <stdio.h>
#include <stdlib.h>
static const char *TT="1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC";
int W[6][2],Mv[6][2],Nx[6][2];
int main(int argc,char**argv){
  int w0=atoi(argv[1]); int entry=atoi(argv[2]); int maxw=atoi(argv[3]);
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*x=TT+7*s+3*b; if(x[0]=='-'){Nx[s][b]=-1;continue;} W[s][b]=x[0]-'0';Mv[s][b]=x[1]=='R'?1:-1;Nx[s][b]=x[2]-'A';}
  long N=1<<16; unsigned char*tp=calloc(N,1); long seam=N-10;
  // L at the flip: '11'+'01'*(w0-1)+'0' as words x01
  int len=2+2*(w0-1)+1; char*Ls=malloc(len+1); Ls[0]='1';Ls[1]='1'; for(int i=0;i<w0-1;i++){Ls[2+2*i]='0';Ls[3+2*i]='1';} Ls[len-1]='0';
  long a=seam-3*len; for(int i=0;i<len;i++){tp[a+3*i]=Ls[i]-'0';tp[a+3*i+1]=0;tp[a+3*i+2]=1;}
  int prev=0; long long run=0; int w=w0; int phase=0;
  while(1){
    long pos=seam-1; int st=entry; // head enters L
    while(1){ int b=tp[pos]; int nx=Nx[st][b]; if(nx<0){printf("HALT in L\n");return 0;} tp[pos]=W[st][b]; long q=pos+Mv[st][b]; if(q==seam){st=nx;break;} pos=q; st=nx; if(pos<5){printf("tape\n");return 1;} }
    run++;
    if(st!=prev && run>1){ printf("exit %c for %lld bounces\n",'A'+prev,run-1); fflush(stdout); run=1; if(++phase>2*(maxw-w0)+1) return 0; }
    if(st!=0&&st!=4){printf("exit state %c\n",'A'+st);return 0;}
    prev=st;
  }
}
