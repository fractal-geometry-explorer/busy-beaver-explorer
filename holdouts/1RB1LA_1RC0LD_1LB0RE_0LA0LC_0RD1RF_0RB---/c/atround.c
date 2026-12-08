/* Plain simulation of 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB--- from blank tape.  Prints, for each round number given
   (rounds counted as in py/levels: the head in E reaches a new rightmost cell), "round step tape" with the tape from
   its leftmost 1 to the cell left of the head.  usage: ./atround R1 R2 ... (increasing) */
#include <stdio.h>
#include <stdlib.h>
static const char *M="1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---";
int W[6][2],Dd[6][2],N[6][2];
int main(int argc,char**argv){
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*x=M+7*q+3*b; W[q][b]=x[0]-'0'; Dd[q][b]=x[1]=='R'?1:-1; N[q][b]=x[2]=='-'?-1:x[2]-'A';}
  long SZ=1L<<26; unsigned char*t=calloc(SZ,1); long p=SZ/2,hi=p,lo=p; int q=0; long rc=0; int ai=1;
  long long target=atoll(argv[ai]);
  for(long long s=0;;s++){
    int b=t[p]; int nq=N[q][b]; if(nq<0){printf("HALT %lld\n",s);return 0;}
    t[p]=W[q][b]; p+=Dd[q][b]; q=nq; if(p<lo)lo=p;
    if(p>hi){hi=p; if(q==4){ rc++;
      if(rc==target){ long l=lo; while(!t[l])l++; printf("%ld %lld ",rc,s+1); for(long i=l;i<p;i++)putchar('0'+t[i]); putchar('\n'); fflush(stdout);
        ai++; if(ai>=argc) return 0; target=atoll(argv[ai]); }}}
  }
}
