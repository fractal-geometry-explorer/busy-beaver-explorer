/* xseq: are the round trips of a two-symbol machine finite transductions?  Counts per-epoch crossing sequences.

   usage: gcc -O2 -o xseq tools/c/xseq.c && ./xseq MACHINE STEPS [MARGIN] [SIDE]

   SIDE 0 (default): an epoch ends when the head makes a new rightmost cell after having been at least 20 cells left
   of the right end since the previous epoch ended; SIDE 1: the same at the left end.  For every cell boundary the
   program hashes the sequence of (state, direction) with which the head crosses it during the epoch.  If those
   sequences have bounded length and come from a finite set, each epoch is a two-way transducer with bounded
   crossings, so the map from one epoch's tape to the next is a rational transduction: the precondition of the
   crossing-history automaton in busycoq's verify/SpaghettiS16FAR.v (see
   holdouts/1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD/README.md).  Boundaries within MARGIN cells of an end are
   skipped.  Output: epochs, final width, the most crossings of one boundary in one epoch (whole run, last quarter),
   the number of distinct crossing sequences in the first and second halves of the epochs, and how many of the
   second-half ones never occurred in the first half (0 = the set looks closed).  Runs the machine twice (2 passes).
   It needs the tape to stay within 2^23 cells of the start. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W (1<<24)
static long MARG; static int side; static long long mn,mx;
static unsigned char tape[W];
static uint64_t hsh[W]; static unsigned short cnt[W];
#define HS (1<<22)
static uint64_t set1[HS], set2[HS]; static long n1,n2,nnew;
static int ins(uint64_t *s,uint64_t h){ if(!h)h=1; uint64_t i=(h*0x9E3779B97F4A7C15ULL)>>42; while(s[i]){ if(s[i]==h) return 0; i=(i+1)&(HS-1);} s[i]=h; return 1;}
static int has(uint64_t *s,uint64_t h){ if(!h)h=1; uint64_t i=(h*0x9E3779B97F4A7C15ULL)>>42; while(s[i]){ if(s[i]==h) return 1; i=(i+1)&(HS-1);} return 0;}
int main(int argc,char**argv){
  const char*M=argv[1]; long long T=atoll(argv[2]); side=argc>4?atoi(argv[4]):0; MARG=argc>3?atol(argv[3]):0; int ns=(strlen(M)+1)/7;
  int wr[8][2],dr[8][2],nx[8][2];
  for(int s=0;s<ns;s++)for(int r=0;r<2;r++){const char*x=M+7*s+3*r; wr[s][r]=x[0]-'0'; dr[s][r]=x[1]=='R'?1:-1; nx[s][r]=(x[2]=='-'||x[2]=='Z')?-1:x[2]-'A';}
  long long p=W/2,lo=p,hi=p; int st=0; long long k; int sawL=0; long epochs=0; long long elo=p,ehi=p;
  /* store per-epoch stats in arrays */
  static int emax[1<<20]; static long long estep[1<<20];
  int curmax=0;
  /* pass 1: run, collect per-epoch max; also sequences into set by epoch index half decided later: do two passes */
  for(int pass=0;pass<2;pass++){
    memset(tape,0,sizeof tape); memset(hsh,0,sizeof hsh); memset(cnt,0,sizeof cnt);
    p=W/2;lo=hi=p;st=0;sawL=0;mn=mx=p; long ep=0; elo=ehi=p; curmax=0;
    for(k=0;k<T;k++){
      int r=tape[p]; if(nx[st][r]<0){ printf("%s HALT %lld\n",M,k+1); return 0;}
      tape[p]=wr[st][r]; int d=dr[st][r]; int q=nx[st][r];
      long long b = d>0? p : p-1;  /* boundary between b and b+1 */
      hsh[b]=hsh[b]*1000003ULL+(uint64_t)(q*2+(d>0))+1; if(cnt[b]<65535)cnt[b]++; if(cnt[b]>curmax && b>lo+MARG && b<hi-MARG)curmax=cnt[b];
      p+=d; st=q;
      if(p<1||p>=W-1){ printf("%s TAPE\n",M); return 0;}
      if(p<mn)mn=p;
      if(p>mx)mx=p;
      if(p<lo){lo=p; if(side==1 && mx>lo+20){sawL=1;} }
      if(p>hi){hi=p; if(side==0 && mn<hi-20){sawL=1;} }
      if(sawL){ sawL=0; mn=mx=p; { /* epoch end */
          if(pass==0){ if(ep<(1<<20)){emax[ep]=curmax; estep[ep]=k;} }
          else { long half=epochs/2; for(long long c=lo-1;c<=hi;c++){ if(cnt[c] && c>lo+MARG && c<hi-MARG){ if(ep<half){ if(ins(set1,hsh[c]))n1++; } else if(ep<epochs){ if(ins(set2,hsh[c])){n2++; if(!has(set1,hsh[c]))nnew++;} } } } }
          for(long long c=lo-1;c<=hi;c++){hsh[c]=0;cnt[c]=0;}
          ep++; sawL=0; curmax=0; }}
    }
    if(pass==0) epochs=ep;
  }
  int m1=0,m4=0; for(long e=0;e<epochs&&e<(1<<20);e++){ if(emax[e]>m1)m1=emax[e]; if(e>=epochs*3/4 && emax[e]>m4)m4=emax[e]; }
  printf("%s epochs=%ld width=%lld maxX=%d maxX_lastq=%d distinct1=%ld distinct2=%ld new2=%ld\n",M,epochs,hi-lo+1,m1,m4,n1,n2,nnew);
  return 0;
}
