#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct{int w,d,n;} tr;
int main(int c,char**v){ const char*m=v[1]; long N=atol(v[2]); int ns=(strlen(m)+1)/7; tr T[8][2];
 for(int s=0;s<ns;s++)for(int b=0;b<2;b++){const char*t=m+7*s+3*b; if(t[0]=='-')T[s][b].n=-1; else{T[s][b].w=t[0]-'0';T[s][b].d=t[1]=='R'?1:-1;T[s][b].n=t[2]-'A';}}
 long W=1L<<27; unsigned char*a=calloc(W,1); long h=W/2,lo=h,hi=h; int s=0; long t;
 for(t=0;t<N;t++){ tr x=T[s][a[h]]; if(x.n<0){printf("HALT at step %ld state %c reading %d\n",t,'A'+s,a[h]);return 0;}
  a[h]=x.w; h+=x.d; s=x.n; if(h<=0||h>=W-1){printf("tape overflow at %ld\n",t);return 1;} if(h<lo)lo=h; if(h>hi)hi=h;}
 printf("no halt in %ld steps, span %ld\n",N,hi-lo+1); return 0;}
