// gcc -O2 -o types types.c && ./types 1000000000 | sort -n   (piece types of the tape at new leftmost cells: first step, count, piece)
// types MAX : at every new leftmost cell, split the tape into pieces at "00"; record the first step and count of each distinct piece (t<k> for (01)^k 0, else the bits)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],Mv[6][2],Nx[6][2];
#define MAXT 100000
char *types[MAXT]; long long first[MAXT]; long long cnt[MAXT]; int nt=0;
int find(const char*s){for(int i=0;i<nt;i++) if(!strcmp(types[i],s)) return i; types[nt]=strdup(s); first[nt]=-1; cnt[nt]=0; return nt++;}
int main(int argc,char**v){char*m="1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA";for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*p=m+i*7+b*3;if(p[2]=='-'){Nx[i][b]=-1;}else{W[i][b]=p[0]-'0';Mv[i][b]=p[1]=='R'?1:-1;Nx[i][b]=p[2]-'A';}}
 long long max=atoll(v[1]); int SZ=1<<26; unsigned char*t=calloc(SZ,1); long h=SZ/2,lo=h,hi=h; int s=0; long long visits=0;
 char buf[200];
 for(long long k=1;k<=max;k++){int b=t[h]; if(Nx[s][b]<0){printf("HALT %lld\n",k);return 0;} t[h]=W[s][b]; h+=Mv[s][b]; s=Nx[s][b];
  int nw=0; if(h<lo){lo=h;nw=1;} if(h>hi){hi=h;}
  if(nw && (++visits%1==0)){
    long i=lo+1; // skip to first 1
    while(i<=hi && !t[i]) i++;
    while(i<=hi){ long j=i; while(j<hi && !(t[j]==0&&t[j+1]==0)) j++;
       // piece i..j ; normalise: if alternating 0101..0 of odd length -> "Tk"
       long L=j-i+1; int ok=1; for(long q=i;q<=j;q++) if(t[q]!=((q-i)%2==1)) ok=0;
       if(ok && L%2==1) sprintf(buf,"t%ld",(L-1)/2); else { int n=0; for(long q=i;q<=j&&n<64;q++) buf[n++]='0'+t[q]; buf[n]=0; if(L>64) strcat(buf,"..."); }
       int id=find(buf); if(first[id]<0) first[id]=k; cnt[id]++;
       i=j+1; while(i<=hi && !t[i]) i++; }
  }}
 for(int i=0;i<nt;i++) printf("%lld %lld %s\n",first[i],cnt[i],types[i]);
}
