// Round starts of 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD by direct simulation, for py/roundcheck.py.
// A round start is  W 1 B> 1 (01)^q 1^r 0^inf  reached after the head has been in the trailing ones since the last
// one.  Prints "step q r | W" with W as blocks P<c> = (01)^c, Z<c> = 0^c, 1 (right-to-left greedy parse), and
// "step LEFTEND A | ..." when the head reaches the left end in state A (ignored by the check).
// usage: gcc -O2 -o rtrace rtrace.c && ./rtrace MAXSTEPS [STATE]   (STATE 0 = A (default), 2 = C, 4 = E: the start state)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define N (1<<28)
static unsigned char t[N];
int W[6][2],Mv[6][2],Q[6][2];
const char*M="1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD";
char buf[1<<20];
int main(int argc,char**argv){
  long long maxs=atoll(argv[1]);
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[0]=='-'){Q[s][r]=-1;continue;} W[s][r]=p[0]-'0';Mv[s][r]=p[1]=='R'?1:-1;Q[s][r]=p[2]-'A';}
  long long pos=N/2,lo=pos,hi=pos-1,rz=pos-1; int q=argc>2?atoi(argv[2]):0; long long n=0; int flag=0;
  while(n<maxs){
    int c=t[pos];
    if(!flag){ if(pos>rz) flag=1; }
    else if(q==1&&c==1&&t[pos-1]==1){
      long long i=pos+1,a=0,b=0; while(i+1<=hi&&t[i]==0&&t[i+1]==1){a++;i+=2;} while(i<=hi&&t[i]==1){b++;i++;}
      if(i>hi){
        // tokens left of pos-1, parse right-to-left
        long long j=pos-2; buf[0]=0;
        // collect into array then print reversed
        static long long tk[1<<20]; static char tt[1<<20]; int nt=0;
        while(j>=lo){
          long long k=j,cnt=0; while(k-1>=lo&&t[k]==1&&t[k-1]==0){cnt++;k-=2;}
          if(cnt){tt[nt]='P';tk[nt++]=cnt;j=k;continue;}
          k=j;cnt=0; while(k>=lo&&t[k]==0){cnt++;k--;}
          if(cnt){ if(k<lo) break; tt[nt]='Z';tk[nt++]=cnt;j=k;continue;}
          tt[nt]='1';tk[nt++]=1;j--;
        }
        printf("%lld %lld %lld |",n,a,b);
        for(int u=nt-1;u>=0;u--){ if(tt[u]=='1') printf(" 1"); else printf(" %c%lld",tt[u],tk[u]); }
        printf("\n"); flag=0;
      }
    }
    if(Q[q][c]<0){printf("HALT %lld\n",n);return 0;}
    t[pos]=W[q][c];
    if(t[pos]){ if(pos>hi) hi=pos; if(pos==rz){ while(rz>=lo && t[rz]) rz--; } }
    else { if(pos==hi){ while(hi>=lo && !t[hi]) hi--; rz=hi; while(rz>=lo&&t[rz]) rz--; } else if(pos>rz && pos<hi) rz=pos; }
    pos+=Mv[q][c]; q=Q[q][c]; n++;
    if(pos<lo){lo=pos;}
    if(q==0 && pos<=lo){ // left end in A: print tape
      printf("%lld LEFTEND A |",n);
      long long i=pos; // print tape run-length in 01 tokens
      for(i=pos;i<=hi;){ if(i+1<=hi&&t[i]==0&&t[i+1]==1){long long c2=0; while(i+1<=hi&&t[i]==0&&t[i+1]==1){c2++;i+=2;} printf(" P%lld",c2);} else if(t[i]==1){long long c2=0; while(i<=hi&&t[i]==1&&!(0)){c2++;i++; if(i+1<=hi&&t[i]==0&&t[i+1]==1)break;} printf(" O%lld",c2);} else {long long c2=0; while(i<=hi&&t[i]==0&&!(i+1<=hi&&t[i+1]==1&&c2>=0&&0)){c2++;i++; if(i+1<=hi&&t[i]==0&&t[i+1]==1)break;} printf(" Z%lld",c2);} }
      printf("\n"); flag=0;
    }
  }
}
