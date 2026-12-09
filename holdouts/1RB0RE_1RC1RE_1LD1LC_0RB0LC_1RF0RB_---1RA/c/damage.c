// Damage spreading in the zone of 1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA (README, "The zone front").
// Runs the bit model from 001 for T0 laps, flips the bit J places behind the front, then runs both words T1 more laps
// and prints the fronts and the range of indices where the two words differ.
// Build: gcc -O2 -o damage damage.c     Run: ./damage 20000 20000 1000
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum{X,P,Y,Q};
static const unsigned char D[4][2]={{P,X},{X,Y},{X,Q},{Y,Y}}; static const unsigned char INV[4]={1,1,0,0};
static const int PAT[4]={0,1,1,0};
int lap(unsigned char*w,long*n){int s=X; for(long j=1;j<*n;j++){int b=w[j];w[j]=b^INV[s];s=D[s][b];}
  if(s==P){w[(*n)++]=1;w[(*n)++]=0;return 0;} if(s==Y){w[(*n)++]=1;w[(*n)++]=1;w[(*n)++]=0;return 0;} return 1;}
long front(unsigned char*w,long n){long f=n-1; while(f>0&&w[f]==PAT[(n-1-f)&3])f--; return f;}
int main(int c,char**v){ long T0=atol(v[1]),T1=atol(v[2]); long J=atol(v[3]);
  unsigned char*a=calloc(4*(T0+T1)+100,1),*b=calloc(4*(T0+T1)+100,1); long n=3; a[1]=0;a[2]=1;
  for(long t=0;t<T0;t++) lap(a,&n);
  long f=front(a,n); memcpy(b,a,n); long nb=n; b[f-J]^=1;
  long Fa=f,Fb=f;
  for(long t=1;t<=T1;t++){ int ha=lap(a,&n), hb=lap(b,&nb); if(hb){printf("copy b HALTS at +%ld\n",t);return 0;}
    long fa=front(a,n), fb=front(b,nb); if(fa>Fa)Fa=fa; if(fb>Fb)Fb=fb;
    long hi=-1,lo=-1; long m=n<nb?n:nb; for(long j=1;j<m;j++) if(a[j]!=b[j]){ if(lo<0)lo=j; hi=j; }
    if((t&(t-1))==0||t==T1) printf("+%ld: front %ld vs %ld, damage [%ld,%ld] (depth of right edge behind front %ld) n %ld %ld\n",t,Fa,Fb,lo,hi,Fa-hi,n,nb);
  }}
