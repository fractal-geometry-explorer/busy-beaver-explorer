// zonelen: length of the live zone at the left edge: the cells, counted from the edge, on which some head state
// arriving leftward would end in a halt on never-visited tape.  Sampled every EVERY steps; prints a histogram, the
// maximum, and the largest zone seen at a turn of the head from right to left (the step B reads 0 and moves left... any R->L reversal).
// usage: zonelen M STEPS EVERY
#include <stdio.h>
#include <stdlib.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
unsigned char*tp; long lo,hi;
static int stepvec(int prev,int c,int visited){ int out=0; for(int s=0;s<6;s++){ int b; if(H[s][c]) b=visited?0:1; else b= D[s][c]<0 ? (prev>>S[s][c])&1 : 0; out|=b<<s; } return out; }
long zone(void){ int q=0; for(;;){ int n=stepvec(q,0,0); if(n==q)break; q=n; } long len=0; for(long x=lo;x<=hi;x++){ q=stepvec(q,tp[x],1); if(!q) break; len=x-lo+1; if(len>5000)break; } return len; }
int main(int argc,char**argv){ const char*m=argv[1]; long long N=(long long)atof(argv[2]); long EV=atol(argv[3]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1L<<27; tp=calloc(L,1); long p=L/2; lo=hi=p; int st=0; long hist[64]={0}; long mx=0; long long mxn=0; int pd=1; long mxt=0; long long mxtn=0; long mxtp=0;
  for(long long n=0;n<N;n++){ int r=tp[p]; int d=D[st][r]; tp[p]=W[st][r]; st=S[st][r]; p+=d; if(p<lo)lo=p; if(p>hi)hi=p;
    if(n%EV==0){ long z=zone(); hist[z>63?63:z]++; if(z>mx){mx=z;mxn=n;} }
    if(d<0&&pd>0&&p-lo<400){ long z=zone(); if(z>=p-lo && z>mxt){ mxt=z; mxtn=n; mxtp=p-lo; } }
    pd=d; }
  printf("max zone %ld at step %lld; largest zone reaching a right-to-left turn: %ld (turn at cell %ld, step %lld)\nhistogram:",mx,mxn,mxt,mxtp,mxtn); for(int i=0;i<64;i++) if(hist[i]) printf(" %d:%ld",i,hist[i]); puts(""); }
