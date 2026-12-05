// full round trips: snapshot when head returns to left end after touching right end; report mean fraction of
// cells in the middle 80% of the span that changed during the trip, and number of trips
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c,char**v){char*s=v[1];long N=atol(v[2]);int mir=c>3;
 int W[6][2],M[6][2],S[6][2];
 for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*x=s+7*i+3*b;W[i][b]=x[0]-'0';M[i][b]=(x[1]=='R'?1:-1)*(mir?-1:1);S[i][b]=(x[2]=='-')?-1:x[2]-'A';}
 int L=1<<23;unsigned char*t=calloc(L,1),*prev=calloc(L,1);long p=L/2,lo=p,hi=p;int st=0;int touchedR=0;long trips=0;double acc=0;long cnt=0;
 for(long i=0;i<N;i++){int b=t[p];if(S[st][b]<0){printf("HALT %ld\n",i);return 0;}
  t[p]=W[st][b];p+=M[st][b];st=S[st][b];
  if(p<lo)lo=p; if(p>hi)hi=p;
  if(p>=hi-1) touchedR=1;
  if(p<=lo+1 && touchedR){touchedR=0;trips++;
    long a=lo+(hi-lo)/10,z=hi-(hi-lo)/10,d=0; for(long q=a;q<z;q++) d+=t[q]!=prev[q];
    if(i>N/2&&z>a){acc+=(double)d/(z-a);cnt++;}
    memcpy(prev+lo,t+lo,hi-lo+1);}
 }
 printf("trips %ld (2nd half %ld) span %ld mean changed frac %.4f\n",trips,cnt,hi-lo,cnt?acc/cnt:-1);
}
