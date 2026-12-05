// direct simulator; at each K-config (B at new right edge, tape ending 000 (10)^b) print tape RLE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  const char*s=argv[1]; long long N=atoll(argv[2]); int start=argc>3?argv[3][0]-'A':0;
  int W[6][2],M[6][2],Q[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*x=s+7*i+3*b; if(x[2]=='-'){Q[i][b]=-1;continue;} W[i][b]=x[0]-'0';M[i][b]=x[1]=='R'?1:-1;Q[i][b]=x[2]-'A';}
  long long SZ=1<<26; unsigned char*t=calloc(SZ,1); long long p=SZ/2,lo=p,hi=p; int q=start;
  for(long long i=0;i<N;i++){
    int r=t[p];
    if(Q[q][r]<0){printf("HALT %lld\n",i);return 0;}
    if(q==1 && p>hi){
      // check ends with 000 (10)^b
      long long j=p-1; long long b=0; while(j-1>=lo && t[j]==0 && t[j-1]==1){b++;j-=2;}
      if(j-2>=lo && t[j]==0&&t[j-1]==0&&t[j-2]==0){
        printf("%lld K ",i);
        // print tape lo..p-1 as RLE of a=(10)
        long long k=lo; while(k<p && t[k]==0)k++;
        printf("L%lld: ",k-lo);
        while(k<p){ long long n=0; while(k+1<p && t[k]==1&&t[k+1]==0){n++;k+=2;}
          if(n>=1)printf("a%lld ",n); else {printf("%d ",t[k]);k++;}}
        printf("\n");
      }
    }
    t[p]=W[q][r]; if(p>hi)hi=p; if(p<lo)lo=p; p+=M[q][r]; q=Q[q][r];
    if(p<1||p>=SZ-1){printf("OOB\n");return 1;}
  }
}
