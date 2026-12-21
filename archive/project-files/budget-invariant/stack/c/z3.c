#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int WR[6][2]={{1,0},{0,1},{1,1},{1,0},{0,0},{1,-1}},MV[6][2]={{1,-1},{1,1},{1,1},{-1,-1},{1,1},{1,0}},NX[6][2]={{1,3},{2,0},{3,4},{0,4},{0,5},{2,-1}};
#define N 4000000
unsigned char t[N];
int main(int c,char**v){long S=atol(v[1]);int h=N/2,q=0,lo=h,hi=h;long st;int best=0;
for(st=0;st<S;st++){int b=t[h];if(NX[q][b]<0){printf("HALT %ld\n",st);return 0;}
 t[h]=WR[q][b];int nq=NX[q][b];h+=MV[q][b];q=nq;if(h<lo)lo=h;if(h>hi)hi=h;if(h<1||h>=N-1){printf("EDGE\n");return 0;}
 if((st%atol(v[2]))==0){ /* scan internal zero runs */
  int L=lo,R=hi;while(L<R&&!t[L])L++;while(R>L&&!t[R])R--;int run=0,mx=0,pos=0;
  for(int i=L;i<=R;i++){if(!t[i]){run++;if(run>mx && abs(i-h)>6){mx=run;pos=i;}}else run=0;}
  if(mx>best){best=mx;printf("step %ld maxrun %d at %d (head %d, q %d, span %d..%d)\n",st,mx,pos,h,q,L,R);fflush(stdout);}
 }}
printf("done best %d\n",best);}
