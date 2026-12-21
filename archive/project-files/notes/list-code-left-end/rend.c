#include <stdio.h>
#include <stdlib.h>
int NS[6][2],WR[6][2],MV[6][2];
int main(int c,char**v){const char*s=v[1];long long A=atoll(v[2]),B=atoll(v[3]);
for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
int SZ=1<<25;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0;
for(long long i=0;i<B;i++){
 if(i>=A){ long long a=lo; while(!t[a])a++; printf("%lld %c ph=%lld |",i,'A'+q,((h-a)%3+3)%3); for(long long z=h-25;z<=h+25;z++){ if(z==h)printf("[%d]",t[z]); else printf("%d",t[z]);} printf("\n"); }
 int y=t[h];int ns=NS[q][y];if(ns<0){printf("HALT %lld\n",i);break;}t[h]=WR[q][y];h+=MV[q][y];q=ns;if(h<lo)lo=h;if(h>hi)hi=h;}
}
