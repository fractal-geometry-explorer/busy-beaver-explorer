#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include "pat.h"
// 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC
int W_[6][2]={{1,1},{1,0},{1,1},{1,0},{1,0},{-1,0}}; int M_[6][2]={{1,1},{-1,-1},{1,-1},{1,-1},{1,1},{0,1}}; int N_[6][2]={{1,5},{2,1},{4,3},{4,1},{0,4},{-1,2}};
int main(){ int SZ=1<<22; unsigned char*tp=calloc(SZ,1); long pos=SZ/2; int st=0; long nl=strlen(LP), nw=strlen(WP); long minp=pos,maxp=pos;
 for(long step=0; step<400000000L; step++){
  if(st==0 && pos-nl>=minp-1){ int ok=1; for(long i=0;i<nl&&ok;i++) if(tp[pos-1-i]!=LP[i]-'0') ok=0;
    if(ok) for(long i=nl;pos-1-i>=minp&&ok;i++) if(tp[pos-1-i]) ok=0;
    if(ok) for(long i=0;i<nw&&ok;i++) if(tp[pos+i]!=WP[i]-'0') ok=0;
    if(ok){ printf("step %ld\n",step); long e=maxp; while(e>pos && !tp[e])e--; printf("right len %ld: ",e-pos+1); for(long i=nw;i<=e-pos && i<nw+60;i++) putchar('0'+tp[pos+i]); printf("\n");
      long z=0; for(long i=nw+28;i+3<=e-pos;i+=4){ if(tp[pos+i]==0&&tp[pos+i+1]==1&&tp[pos+i+2]==1&&tp[pos+i+3]==0) z++; else {printf("nonzero word at %ld\n",i);break;} } printf("zero words after 7 digits: %ld\n",z); for(long i=e-pos-20;i<=e-pos+8;i++) putchar(48+tp[pos+i]); printf("\n"); return 0;} }
  int b=tp[pos]; int nx=N_[st][b]; if(nx<0){printf("halt\n");return 0;}
  tp[pos]=W_[st][b]; pos+=M_[st][b]; st=nx; if(pos<minp)minp=pos; if(pos>maxp)maxp=pos; }
 printf("not found\n"); }
