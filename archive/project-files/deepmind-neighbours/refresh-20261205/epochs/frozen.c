#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){const char*t=v[1];long N=atol(v[2]);long W=1L<<31;unsigned char*tp=calloc(W,1);long p=W/2;int s=0;
 int wr[6][2],mv[6][2],nx[6][2];
 for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*x=t+q*7+b*3;if(x[0]=='-'){nx[q][b]=-1;continue;}wr[q][b]=x[0]-'0';mv[q][b]=x[1]=='R'?1:-1;nx[q][b]=x[2]-'A';}
 long lo=p; long minafter=W; long T0=atol(v[3]);
 for(long i=0;i<N;i++){int b=tp[p];
  if(i==T0){ long q=lo; printf("at %ld leftmost visited %ld head %ld; cells from leftmost: ",i,lo-W/2,p-W/2); for(long k=lo;k<lo+16;k++)printf("%d",tp[k]); printf("\n"); }
  if(i>T0 && p<minafter){minafter=p; printf("step %ld new min head %ld (rel leftmost %ld) state %c reads %d\n",i,p-W/2,p-lo,'A'+s,b); fflush(stdout);}
  if(nx[s][b]<0){printf("HALT %ld\n",i);return 0;}
  tp[p]=wr[s][b];p+=mv[s][b];s=nx[s][b];if(p<lo)lo=p;if(p<2||p>W-2){printf("edge\n");return 0;}}
 printf("done; leftmost overall %ld\n",lo-W/2);}
