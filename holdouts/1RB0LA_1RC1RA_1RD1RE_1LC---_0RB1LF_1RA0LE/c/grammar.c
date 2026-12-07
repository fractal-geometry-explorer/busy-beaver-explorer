#include <stdio.h>
#include <stdlib.h>
/* grammar.c: checks the side grammars of README "The parity law" on the run from blank tape, every 997 steps.
   Left (read from the far end): blocks of even length separated by single 0s.  Right (from the far end, head cell
   included): 0-runs of length 1 or even, 1-runs of length 1 or 2, a 2-run with a single 0 on each side, never 11 0 11.
   Prints the violations at distance > 0 from the head (none in 10^9 steps) and the count per state of all of them
   (the head-cell ones: A erasing next to an odd run, C/F on 111).   usage: ./grammar STEPS */
int N=1<<24; unsigned char*t;
// inward DFA tables: -1 dead
int R[9][2]={{0,1},{4,3},{4,-1},{7,-1},{5,1},{6,2},{5,-1},{-1,8},{4,-1}};
int L[4][2]={{0,1},{-1,2},{3,1},{-1,1}};
int main(int c,char**v){long long T=atoll(v[1]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long long badL[6]={0},badR[6]={0}; int shown=0;
 for(long long k=0;k<T;k++){int r=t[h];
  if(k%997==0||k<100000){
  int q=0; long i; long dist=-1; for(i=lo;i<h;i++){ q=L[q][t[i]]; if(q<0){dist=h-i;break;} }
  if(q<0){ badL[st]++; if(dist>0 && shown<6){shown++; printf("L viol k=%lld st=%c dist=%ld: ",k,'A'+st,dist); for(long j=h-30;j<h;j++)putchar('0'+t[j]); printf(" [%c]",'A'+st); for(long j=h;j<h+30;j++)putchar('0'+t[j]); printf("\n");}}
  q=0; dist=-1; for(i=hi;i>=h;i--){ q=R[q][t[i]]; if(q<0){dist=i-h;break;} }
  if(q<0){ badR[st]++; if(dist>0 && shown<40){shown++; printf("R viol k=%lld st=%c dist=%ld: ",k,'A'+st,dist); for(long j=h-30;j<h;j++)putchar('0'+t[j]); printf(" [%c]",'A'+st); for(long j=h;j<h+30;j++)putchar('0'+t[j]); printf("\n");}}
  }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 for(int s=0;s<6;s++) printf("%c badL %lld badR %lld\n",'A'+s,badL[s],badR[s]);
}
