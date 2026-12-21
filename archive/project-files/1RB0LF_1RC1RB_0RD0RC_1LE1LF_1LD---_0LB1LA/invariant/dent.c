// histogram of zero-run lengths L entered by D (D reads 0, previous state not E), with distance from left end of tape
#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
unsigned char tape[N]; long long h[4096]; long long hmod[4];
int main(int argc,char**argv){ long long S=atoll(argv[1]);
 const char*m="1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA"; int nx[6][2],wr[6][2],mv[6][2];
 for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=m+s*7+b*3; if(p[2]=='-'){nx[s][b]=-1;continue;} wr[s][b]=p[0]-'0'; mv[s][b]=p[1]=='R'?1:-1; nx[s][b]=p[2]-'A';}
 long pos=N/2,lmin=pos; int s=0,ps=-1;
 for(long long t=0;t<S;t++){int b=tape[pos];
  if(s==3&&b==0&&ps!=4){ long L=0; while(pos-L>=lmin-1 && tape[pos-L]==0 && L<4000) L++; if(pos-L<lmin) L=4000+0; h[L<4095?L:4095]++; }
  if(nx[s][b]<0){printf("HALT %lld\n",t);break;}
  tape[pos]=wr[s][b]; pos+=mv[s][b]; ps=s; s=nx[s][b]; if(pos<lmin)lmin=pos;}
 for(int k=0;k<4096;k++) if(h[k]) printf("L=%d : %lld\n",k,h[k]);}
