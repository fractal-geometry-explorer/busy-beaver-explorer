/* rnd SEED COUNT STEPS: random stacks (blank right, head C at right end), direct simulation, report halts */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define SZ (1<<21)
static int WR[6][2]={{1,0},{0,1},{1,1},{1,0},{0,0},{1,-1}}, MV[6][2]={{1,-1},{1,1},{1,1},{-1,-1},{1,1},{1,0}}, NX[6][2]={{1,3},{2,0},{3,4},{0,4},{0,5},{2,-1}};
unsigned char t[SZ];
int main(int c,char**v){ srand(atoi(v[1])); long cnt=atol(v[2]); long steps=atol(v[3]); long halts=0, edge=0;
 for(long it=0;it<cnt;it++){ memset(t,0,SZ); int h=SZ/2, pos=h-1; int nl=1+rand()%12; char desc[4000]; int dl=0;
  for(int i=0;i<nl;i++){ int n,m; int k=rand()%10; if(k<5) n=2; else if(k<7) n=0; else n=rand()%9; m=rand()%10; if(rand()%4==0) m=rand()%40;
   dl+=sprintf(desc+dl,"(%d,%d)",n,m); if(i>0)t[pos--]=0; for(int j=0;j<m;j++){t[pos--]=1;t[pos--]=0;} for(int j=0;j<n;j++)t[pos--]=1; }
  int q=2; long s;
  for(s=0;s<steps;s++){ int r=t[h]; if(NX[q][r]<0){halts++; printf("HALT %s at %ld\n",desc,s); break;} t[h]=WR[q][r]; h+=MV[q][r]; q=NX[q][r]; if(h<2||h>SZ-3){edge++;break;} }
 }
 printf("runs %ld halts %ld edge %ld\n",cnt,halts,edge); }
