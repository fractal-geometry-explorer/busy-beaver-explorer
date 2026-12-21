#include <stdio.h>
#include <stdlib.h>
int NS[6][2],WR[6][2],MV[6][2];
int main(int c,char**v){const char*s=v[1];long long N=atoll(v[2]);int D=atoi(v[3]);
for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
int SZ=1<<25;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0;long long ev=0,evl=0;
for(long long i=0;i<N;i++){
 int y=t[h];int ns=NS[q][y];if(ns<0){printf("HALT %lld\n",i);break;}t[h]=WR[q][y];h+=MV[q][y];q=ns;if(h<lo)lo=h;if(h>hi)hi=h;
 if(MV[q==q?0:0][0]==0){} 
 long long x=h+D; if(t[x]==1&&t[x-1]==0&&t[x+1]==0){ev++; if(ev<=10){printf("step %lld state %c dist %d left-end-offset %lld:",i,'A'+q,D,h-lo);for(long long z=h-20;z<=h+12;z++){if(z==h)printf("[");printf("%d",t[z]);if(z==h)printf("]");}printf("\n");}}
 x=h-D; if(t[x]==1&&t[x-1]==0&&t[x+1]==0){evl++;}
}
printf("right lone at dist %d: %lld   left lone at dist %d: %lld\n",D,ev,D,evl);
}
