// record macro turning points: track running extreme; a turn is registered when head moves > TH cells back from the extreme
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  long long N=atof(argv[1]), start=atof(argv[2]); int TH=atoi(argv[3]);
  long long SZ=1LL<<27; unsigned char*t=calloc(SZ,1); long long p=SZ/2; int q=0;
  int W[5][2]={{1,1},{1,0},{1,1},{1,0},{0,1}}; int M[5][2]={{1,1},{-1,1},{-1,-1},{1,-1},{-1,-1}};
  int Q[5][2]={{1,0},{2,3},{3,1},{0,4},{1,4}};
  int dir=1; long long ext=p, extn=0; long long lo=p,hi=p;
  for(long long n=0;n<N;n++){
    int c=t[p];
    if(q==3&&c==0&&t[p-1]==1){printf("HALT %lld\n",n);return 0;}
    t[p]=W[q][c]; p+=M[q][c]; q=Q[q][c];
    if(p<lo)lo=p; if(p>hi)hi=p;
    if(dir==1){ if(p>ext){ext=p;extn=n;} else if(ext-p>TH){ if(n>=start) printf("%lld R %lld %lld %lld\n",extn,ext-SZ/2,lo-SZ/2,hi-SZ/2); dir=-1; ext=p; extn=n;} }
    else { if(p<ext){ext=p;extn=n;} else if(p-ext>TH){ if(n>=start) printf("%lld L %lld %lld %lld\n",extn,ext-SZ/2,lo-SZ/2,hi-SZ/2); dir=1; ext=p; extn=n;} }
  }
}
