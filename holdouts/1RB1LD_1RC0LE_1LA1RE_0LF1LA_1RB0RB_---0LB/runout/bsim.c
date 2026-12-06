// bit model of 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB within one era.
// usage: bsim INIT MAXTICKS   (INIT: fastturn-format file)  -> prints exit symbol and tick/turn
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static char buf[3000000]; static unsigned char bit[100000];
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); fscanf(f,"%s",buf); int hoff; char sc; long long N; fscanf(f,"%d %c %lld",&hoff,&sc,&N); fclose(f);
  long long maxt=atoll(argv[2]);
  int L=strlen(buf); int e=L; while(e>0&&buf[e-1]=='0')e--; int b=e-1; while(buf[b]=='1')b--; // W end 0 at b
  // blocks end at b-1
  int T=0; int st=b; // cells [..b-1]
  int nb=0; for(int i=b-3;i>=0;i-=3){ if(buf[i]=='0'&&buf[i+1]=='0'&&buf[i+2]=='0')break; if(buf[i+1]!='1'||buf[i+2]!='1'){printf("bad block at %d\n",i);return 1;} bit[nb++]=buf[i]=='1'; }
  T=nb-1; // LSB index 0
  // turns: inc happens in the turn that starts with N%6==1
  long long turn=0; int first = (N%6==1)?0:1; // turns until first inc
  int maxreach=0;
  for(long long tk=0;tk<maxt;tk++){
    int j=0;
    for(;;){
      while(j<=T&&bit[j]){bit[j]=0;j++;}
      if(j>T){printf("EXIT F tick %lld turn %lld\n",tk,first+2*tk+1);return 0;}
      bit[j]=1; int k=j+1; while(k<=T&&bit[k])k++;
      if(k>maxreach)maxreach=k;
      if(k>T){printf("EXIT %c tick %lld turn %lld\n",((k-j-1)%2)?'D':'A',tk,first+2*tk+1);return 0;}
      if(((k-j-1)%2)==0)break;
      j=k+1; if(j>T){printf("EXIT F2 tick %lld turn %lld\n",tk,first+2*tk+1);return 0;}
    }
  }
  printf("none maxreach %d T %d\n",maxreach,T);
}
