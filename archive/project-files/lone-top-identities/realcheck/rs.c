#include <stdio.h>
#include <stdlib.h>
// run from state A on 0^56 W (W given as run lengths on stdin: count then pairs bit len); print W after the K-th restart
static const char *TM="1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA";
int main(int argc,char**argv){
  int wr[6][2],mv[6][2],nx[6][2];
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*x=TM+q*7+3*b; if(x[0]=='-'){nx[q][b]=-1;continue;} wr[q][b]=x[0]-'0'; mv[q][b]=x[1]=='R'?1:-1; nx[q][b]=x[2]-'A';}
  int K=atoi(argv[1]); long maxs=atol(argv[2]);
  long N=80000000; unsigned char*t=calloc(N,1); long off=N/4, p=off, i=off+56;
  int cnt; scanf("%d",&cnt); for(int r=0;r<cnt;r++){int b; long l; scanf("%d %ld",&b,&l); for(long k=0;k<l;k++) t[i++]=b;}
  // restart pattern right of head (head on 0): 0^12 1^6 0^6 1^9 0 1^7 after the head cell
  static const char pat[]="0000000000001111110000001111111110"; // then 1^7
  int s=0, seen=0;
  for(long n=0;n<maxs;n++){
    if(s==2 && t[p]==0){ int ok=1; for(int k=0;pat[k];k++) if(t[p+1+k]!=pat[k]-'0'){ok=0;break;}
      if(ok){ for(int k=0;k<7;k++) if(t[p+35+k]!=1){ok=0;break;} }
      if(ok){ seen++; if(seen==K+1){ // print W: runs right of p+42
          long q=p+42, last=N-1; while(last>q && t[last]==0) last--; 
          long j=q; printf("step %ld W:",n); while(j<=last){int b=t[j]; long l=0; while(j<=last && t[j]==b){l++;j++;} printf(" %d:%ld",b,l);} printf("\n"); return 0; } } }
    int b=t[p]; if(nx[s][b]<0){printf("HALT %ld\n",n);return 0;} t[p]=wr[s][b]; p+=mv[s][b]; s=nx[s][b];
    if(p<10||p>N-10){printf("EDGE\n");return 0;} }
  printf("NOHALT-in-budget\n"); return 0;}
