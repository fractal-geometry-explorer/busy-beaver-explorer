#include <stdio.h>
#include <stdlib.h>
// at D entries from B with triple 011/100/110/101: record run structure from p: runs list (first 4 runs) 
int NS[6][2],WR[6][2],MV[6][2];
int main(int c,char**v){const char*s=v[1];long long N=atoll(v[2]);int RS=v[3][0]-'A';int want=atoi(v[4]);
for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
int SZ=1<<25;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0,pq=-1;
for(long long i=0;i<N;i++){
 if(q==RS && pq==1){int tr=t[h]*4+t[h+1]*2+t[h+2]; if(tr==want){
   int tl=0; while(t[h-1-tl]) tl++; int g0=0; while(!t[h-1-tl-g0] && g0<50) g0++;
   printf("tailL=%d gapL=%d >",tl,g0); long long y=h; for(int k=0;k<5;k++){int b=t[y];long long z=y;while(t[z]==b&&z-y<200)z++;printf(" %c%lld",b?'1':'0',z-y);y=z;} printf("\n");}}
 int y=t[h];int ns=NS[q][y];if(ns<0){printf("HALT %lld\n",i);break;}t[h]=WR[q][y];h+=MV[q][y];pq=q;q=ns;if(h<lo)lo=h;if(h>hi)hi=h;}
}
