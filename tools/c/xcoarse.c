/* xcoarse: crossing sequences of the coarse head path.  Head motion is cut into monotone segments by turning points
   with hysteresis H (every segment is >= H cells long, the zig-zags shorter than H are absorbed).  Each segment adds
   one crossing, labelled (direction, state at the segment's far end), to every boundary it covers.  Epochs as in
   xseq.c.  usage: xcoarse MACHINE STEPS SIDE H [MARGIN] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W (1<<24)
static unsigned char tape[W]; static uint64_t hsh[W]; static int cnt[W];
#define HS (1<<22)
static uint64_t set1[HS],set2[HS]; static long n1,n2,nnew;
static int ins(uint64_t*s,uint64_t h){if(!h)h=1;uint64_t i=(h*0x9E3779B97F4A7C15ULL)>>42;while(s[i]){if(s[i]==h)return 0;i=(i+1)&(HS-1);}s[i]=h;return 1;}
static int has(uint64_t*s,uint64_t h){if(!h)h=1;uint64_t i=(h*0x9E3779B97F4A7C15ULL)>>42;while(s[i]){if(s[i]==h)return 1;i=(i+1)&(HS-1);}return 0;}
int main(int argc,char**argv){const char*M=argv[1];long long T=atoll(argv[2]);int side=atoi(argv[3]);int H=atoi(argv[4]);long MARG=argc>5?atol(argv[5]):0;
 int wr[8][2],dr[8][2],nx[8][2];for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*x=M+7*s+3*r;wr[s][r]=x[0]-'0';dr[s][r]=x[1]=='R'?1:-1;nx[s][r]=(x[2]=='-')?-1:x[2]-'A';}
 static int emax[1<<20]; long epochs=0;
 for(int pass=0;pass<2;pass++){
  memset(tape,0,sizeof tape);memset(hsh,0,sizeof hsh);memset(cnt,0,sizeof cnt);
  long long p=W/2,lo=p,hi=p,mn=p,mx=p,ext=p,last=p;int st=0,saw=0,dir=1,est=0,curmax=0;long ep=0;
  for(long long k=0;k<T;k++){int r=tape[p];if(nx[st][r]<0){printf("%s HALT\n",M);return 0;}tape[p]=wr[st][r];p+=dr[st][r];st=nx[st][r];
   int seg=0; long long a=0,b=0; int sd=0,ss=0;
   if(dir>0){ if(p>ext){ext=p;est=st;} else if(p<=ext-H){ a=last;b=ext;sd=1;ss=est;seg=1; last=ext; ext=p; est=st; dir=-1;} }
   else { if(p<ext){ext=p;est=st;} else if(p>=ext+H){ a=ext;b=last;sd=0;ss=est;seg=1; last=ext; ext=p; est=st; dir=1;} }
   if(seg){ for(long long c=a;c<b;c++){ hsh[c]=hsh[c]*1000003ULL+(uint64_t)(ss*2+sd)+1; cnt[c]++; if(cnt[c]>curmax && c>lo+MARG && c<hi-MARG)curmax=cnt[c]; } }
   if(p<mn)mn=p;if(p>mx)mx=p;if(p<lo){lo=p;if(side==1&&mx>lo+20)saw=1;}if(p>hi){hi=p;if(side==0&&mn<hi-20)saw=1;}
   if(saw){saw=0;mn=mx=p;
    if(pass==0){ if(ep<(1<<20))emax[ep]=curmax; }
    else { long half=epochs/2; for(long long c=lo-1;c<=hi;c++){ if(cnt[c]&&c>lo+MARG&&c<hi-MARG){ if(ep<half){if(ins(set1,hsh[c]))n1++;} else if(ep<epochs){ if(ins(set2,hsh[c])){n2++; if(!has(set1,hsh[c]))nnew++;}} } } }
    for(long long c=lo-1;c<=hi;c++){hsh[c]=0;cnt[c]=0;} ep++;curmax=0;}
  }
  if(pass==0)epochs=ep;
 }
 int m1=0,m4=0;for(long e=0;e<epochs&&e<(1<<20);e++){if(emax[e]>m1)m1=emax[e];if(e>=epochs*3/4&&emax[e]>m4)m4=emax[e];}
 printf("side=%d H=%d %s epochs=%ld maxX=%d maxX_lastq=%d distinct1=%ld distinct2=%ld new2=%ld\n",side,H,M,epochs,m1,m4,n1,n2,nnew);}
