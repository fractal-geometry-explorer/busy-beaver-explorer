// random-start lockstep: run M and T locked from random tape; at first break (halt of one or divergence), continue survivor(s)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct{int w,d,n;} tr;
static void P(const char*m,tr T[6][2]){for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=m+7*s+3*b; if(t[0]=='-')T[s][b].n=-1; else{T[s][b].w=t[0]-'0';T[s][b].d=t[1]=='R'?1:-1;T[s][b].n=t[2]-'A';}}}
#define W (1<<22)
unsigned char a[W],b[W];
long runalone(tr T[6][2],unsigned char*x,long h,int s,long lim){for(long t=0;t<lim;t++){tr y=T[s][x[h]]; if(y.n<0)return t; x[h]=y.w;h+=y.d;s=y.n; if(h<1||h>=W-1)return -2;} return -1;}
int main(int c,char**v){tr T1[6][2],T2[6][2];P(v[1],T1);P(v[2],T2);int trials=atoi(v[3]);int width=atoi(v[4]);long lim=atol(v[5]);srand(12345);
 long cnt[8]={0}; long hist[40]={0};
 for(int k=0;k<trials;k++){memset(a,0,W);for(int i=0;i<width;i++)a[W/2-width/2+i]=rand()&1; memcpy(b,a,W);
  long h=W/2; int s1=0,s2=0; long t; int kind=0;
  for(t=0;t<lim;t++){tr x=T1[s1][a[h]],y=T2[s2][a[h]];
    if(x.n<0&&y.n<0){kind=1;break;} if(x.n<0){kind=2;break;} if(y.n<0){kind=3;break;} if(x.w!=y.w||x.d!=y.d){kind=4;break;}
    a[h]=x.w;b[h]=y.w;h+=x.d;s1=x.n;s2=y.n; if(h<1||h>=W-1){kind=5;break;}}
  if(kind==0){cnt[0]++;continue;}
  long r1=-3,r2=-3;
  if(kind==2) r2=runalone(T2,b,h,s2,lim); else if(kind==3) r1=runalone(T1,a,h,s1,lim); else if(kind==4){r1=runalone(T1,a,h,s1,lim);r2=runalone(T2,b,h,s2,lim);}
  long r = kind==2? r2 : kind==3? r1 : -9;
  cnt[kind]++;
  if(kind==2||kind==3){ if(r==-1)cnt[6]++; else if(r==-2) cnt[7]++; else {int l=0; while((1L<<l)<=r && l<39)l++; hist[l]++;}}
  if(kind==4 && k<1000000) {static int shown=0; if(shown++<10) printf("diverge at %ld: then M %ld T %ld\n",t,r1,r2);}
 }
 printf("nobreak %ld bothhalt %ld Mhalt %ld Thalt %ld diverge %ld edge %ld | survivor: runs-on %ld offtape %ld\n",cnt[0],cnt[1],cnt[2],cnt[3],cnt[4],cnt[5],cnt[6],cnt[7]);
 printf("survivor halts after <2^l steps:"); for(int l=0;l<40;l++) if(hist[l]) printf(" %d:%ld",l,hist[l]); printf("\n");}
