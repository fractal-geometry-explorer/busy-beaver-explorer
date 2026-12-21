#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){const char*t=v[1];long N=atol(v[2]);long W=1L<<24;unsigned char*tp=calloc(W,1);long p=W/2,lo=p,hi=p;int s=0;
 int wr[6][2],mv[6][2],nx[6][2];
 for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*x=t+q*7+b*3;if(x[0]=='-'){nx[q][b]=-1;continue;}wr[q][b]=x[0]-'0';mv[q][b]=x[1]=='R'?1:-1;nx[q][b]=x[2]-'A';}
 for(long i=0;i<N;i++){int b=tp[p];tp[p]=wr[s][b];p+=mv[s][b];s=nx[s][b];if(p<lo)lo=p;if(p>hi)hi=p;}
 // print RLE of tape from lo to hi, mark head
 int cur=-1;long run=0; printf("state %c head at %ld (lo %ld hi %ld)\n","ABCDEF"[s],p-lo,0L,hi-lo);
 for(long k=lo;k<=hi+1;k++){int x=(k<=hi)?tp[k]:2; if(k==p){ if(run)printf("%d^%ld ",cur,run); printf("[H] "); run=0;cur=-1;}
   if(x==cur)run++; else { if(run)printf("%d^%ld ",cur,run); cur=x;run=1;} }
 printf("\n");}
