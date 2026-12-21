#include <stdio.h>
#include <stdlib.h>
int NS[6][2],WR[6][2],MV[6][2];
int main(int c,char**v){const char*s=v[1];long long N=atoll(v[2]);
for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
int SZ=1<<25;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0;
long long a=-1,ch[3]={0},chD[3]={0},lastDa=-1; int pq=-1; long long steps_mis=0; long long misD=0;
for(long long i=0;i<N;i++){
 int y=t[h];int ns=NS[q][y];if(ns<0){printf("HALT %lld\n",i);break;}t[h]=WR[q][y];
 if(h<=a+1||a<0){ long long b=lo; while(b<=hi&&!t[b])b++; if(b<=hi){ if(a>=0&&b!=a){ch[((a-b)%3+3)%3]++;} a=b; } }
 h+=MV[q][y];pq=q;q=ns;if(h<lo)lo=h;if(h>hi)hi=h;
 if(q==3&&pq==1){ if(lastDa>=0 && a!=lastDa) chD[((lastDa-a)%3+3)%3]++; lastDa=a; }
}
printf("anchor changes by delta mod3: %lld %lld %lld ; between D entries: %lld %lld %lld\n",ch[0],ch[1],ch[2],chD[0],chD[1],chD[2]);
}
