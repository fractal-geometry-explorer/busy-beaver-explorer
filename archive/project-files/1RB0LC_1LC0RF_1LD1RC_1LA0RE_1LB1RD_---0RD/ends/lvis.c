#include <stdio.h>
#include <stdlib.h>
#define WW (1<<23)
static unsigned char t[WW];int ns[6][2],mv[6][2],wr[6][2];
int main(int c,char**v){char*tm=v[1];long long N=atoll(v[2]);int W=atoi(v[3]);
for(int s=0;s<6;s++)for(int q=0;q<2;q++){char*p=tm+s*7+q*3;if(p[0]=='-'){ns[s][q]=-1;continue;}wr[s][q]=p[0]-'0';mv[s][q]=p[1]=='R'?1:-1;ns[s][q]=p[2]-'A';}
long h=WW/2,lo=h,hi=h;int st=0,arm=0;
for(long long i=0;i<N;i++){int b=t[h],n=ns[st][b];t[h]=wr[st][b];h+=mv[st][b];st=n;if(h<lo)lo=h;if(h>hi)hi=h;
 if(h-lo>80)arm=1; if(arm&&h<=lo+6){arm=0;printf("%ld %c ",h-lo,'A'+st);for(int q=0;q<W;q++)putchar(48+t[lo+q]);putchar(10);}}
}
