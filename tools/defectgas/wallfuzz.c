// wallfuzz: is the wall (edge + lattice + first TEETH comb teeth) safe against any right-hand side?
// Takes the real tape at the first right-end turn after step T0, keeps its first Ncells cells from the left edge
// (cut at a comb tooth boundary), and replaces the rest by random blocks (1^k 0, k in 1..3, weights given) of random
// total length, then blank.  The head starts at the right end as the machine does after a right-end turn, and runs
// STEPS steps.  Reports halts and the smallest number of comb teeth left.   usage: wallfuzz M T0 Ncells TRIALS STEPS seed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){ const char*m=argv[1]; long long T0=(long long)atof(argv[2]); long NC=atol(argv[3]); int TR=atoi(argv[4]); long long ST=(long long)atof(argv[5]); srand(atoi(argv[6]));
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1L<<26; unsigned char*tp=calloc(L,1); long p=L/2,lo=p,hi=p; int st=0;
  for(long long n=0;;n++){ int r=tp[p]; int d=D[st][r]; tp[p]=W[st][r]; st=S[st][r]; p+=d; if(p<lo)lo=p; if(p>hi){hi=p; if(n>=T0)break;} }
  static unsigned char wall[200000]; for(long i=0;i<NC;i++)wall[i]=tp[lo+i]; int st0=st;
  printf("wall ends: "); for(long i=NC-24;i<NC;i++)putchar('0'+wall[i]); printf("  start state %c\n",'A'+st0);
  long M=4000000; unsigned char*t=malloc(M); int halts=0; long long minreach=1L<<40;
  for(int tr=0;tr<TR;tr++){ memset(t,0,M); long base=M/4; memcpy(t+base,wall,NC); long x=base+NC; long len=20+rand()%600; int w2=rand()%4, w3=rand()%4;
    while(x<base+NC+len){ int q=rand()%10; int k= q<w3?3:(q<w3+w2?2:1); for(int i=0;i<k;i++)t[x++]=1; t[x++]=0; }
    // head: as after a right-end turn: state st0 standing on the first blank cell
    long pp=x; int s=st0; long l2=base,h2=x; int halted=0; long long n;
    for(n=0;n<ST;n++){ int r=t[pp]; if(H[s][r]){halted=1;break;} int d=D[s][r]; t[pp]=W[s][r]; s=S[s][r]; pp+=d; if(pp<l2)l2=pp; if(pp>h2)h2=pp; if(pp<1000||pp>M-1000)break; }
    if(halted){ halts++; if(halts<=5)printf("HALT trial %d after %lld steps, edge moved %ld, filler len %ld w2=%d w3=%d\n",tr,n,base-l2,len,w2,w3); }
  }
  printf("%d trials, %d halts\n",TR,halts);
}
