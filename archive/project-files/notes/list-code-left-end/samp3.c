#include <stdio.h>
#include <stdlib.h>
// samp3 MACHINE N EVERY NR: per sample: q | left runs (up to NR nearest, far->near, flag if starts at blank) | right runs (near->far reversed later)
int NS[6][2],WR[6][2],MV[6][2];
int main(int c,char**v){const char*s=v[1];long long N=atoll(v[2]),E=atoll(v[3]);int NR=atoi(v[4]);
for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
int SZ=1<<24;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0;static long long buf[100000];
for(long long i=0;i<N;i++){
 if(i%E==0){
  // left: runs from h-1 going left
  int n=0;long long x=h-1;while(x>=lo&&n<NR){int y=t[x];long long z=x;while(z>=lo&&t[z]==y)z--;buf[n++]=(x-z)*(y?1:-1);x=z;}
  int full=(x<lo);
  printf("%d L%d",q,full);for(int j=n-1;j>=0;j--)printf(" %lld",buf[j]);
  n=0;x=h+1;while(x<=hi&&n<NR){int y=t[x];long long z=x;while(z<=hi&&t[z]==y)z++;buf[n++]=(z-x)*(y?1:-1);x=z;}
  full=(x>hi);printf(" R%d",full);for(int j=n-1;j>=0;j--)printf(" %lld",buf[j]);printf("\n");}
 int y=t[h];int ns=NS[q][y];if(ns<0){printf("HALT %lld\n",i);return 0;}t[h]=WR[q][y];h+=MV[q][y];q=ns;if(h<lo)lo=h;if(h>hi)hi=h;}
}
