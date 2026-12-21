#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// usage: sim TM maxsteps
int main(int c,char**v){
  char*m=v[1]; long long maxs=atoll(v[2]);
  int W[6][2],Mv[6][2],N[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){char*t=m+7*s+3*b; if(t[2]=='-'){N[s][b]=-1;continue;} W[s][b]=t[0]-'0'; Mv[s][b]=t[1]=='R'?1:-1; N[s][b]=t[2]-'A';}
  int L=1<<24; unsigned char*tp=calloc(L,1); int p=L/2, lo=p, hi=p; int q=0;
  for(long long st=0;st<maxs;st++){
    if(q==2 && tp[p]==0 && tp[p+1]==1 && tp[p+2]==0 && ({int ok=1; for(int i=lo;i<p;i++) if(tp[i]){ok=0;break;} ok;})){
      printf("%lld ",st); for(int i=p+3;i<=hi;i++)putchar('0'+tp[i]); putchar('\n');
    }
    int b=tp[p]; if(N[q][b]<0){printf("HALT\n");return 0;}
    tp[p]=W[q][b]; if(tp[p]){ if(p<lo)lo=p; if(p>hi)hi=p;}
    p+=Mv[q][b]; q=N[q][b];
    if(p<2||p>L-3){printf("OOB\n");return 0;}
  }
}
