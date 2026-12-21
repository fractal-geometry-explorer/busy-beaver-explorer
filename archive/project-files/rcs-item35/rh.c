#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// random n-state machines halting in [lo,hi] steps from blank tape. usage: rh N COUNT LO HI SEED
int main(int c,char**v){int n=atoi(v[1]),cnt=atoi(v[2]);long lo=atol(v[3]),hi=atol(v[4]);srand(atoi(v[5]));
 static unsigned char t[1<<22]; int found=0; setvbuf(stdout,0,_IOLBF,0);
 while(found<cnt){int w[8][2],m[8][2],nx[8][2]; int hs=rand()%n,hy=rand()%2;
  for(int s=0;s<n;s++)for(int y=0;y<2;y++){w[s][y]=rand()%2;m[s][y]=rand()%2?1:-1;nx[s][y]=rand()%n;}
  w[0][0]=1;m[0][0]=1;nx[0][0]=1; if(hs==0&&hy==0)hy=1; nx[hs][hy]=-1;
  long h=1<<21; long lo2=h,hi2=h;  int st=0; long k; int ok=0;
  for(k=1;k<=hi;k++){int y=t[h]; if(nx[st][y]<0){ok=1;break;} t[h]=w[st][y]; h+=m[st][y]; st=nx[st][y]; if(h<lo2)lo2=h; if(h>hi2)hi2=h; if(h<2||h>(1<<22)-2)break;}
  memset(t+lo2-1,0,hi2-lo2+3); if(!ok||k<lo)continue; found++;
  for(int s=0;s<n;s++){if(s)putchar('_'); for(int y=0;y<2;y++){ if(nx[s][y]<0) printf("---"); else printf("%d%c%c",w[s][y],m[s][y]>0?'R':'L','A'+nx[s][y]);}}
  printf(" %ld\n",k);}
}
