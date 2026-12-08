#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 400000
unsigned char tp[SZ];
int main(int argc,char**argv){
  long long steps=atoll(argv[2]); FILE*f=fopen(argv[1],"r"); int i; char st; static char s[200000];
  if(fscanf(f,"%d %c %s",&i,&st,s)!=3)return 1; int off=100000; int L=strlen(s);
  for(int k=0;k<L;k++) tp[off+k]=s[k]-'0';
  int pos=off+i, q=st-'A'; int minp=pos,maxp=pos; long long tmin=0;
  printf("start pos=%d\n",pos-off);
  for(long long t=0;t<steps;t++){
    int c=tp[pos]; if(q==5&&c==1){printf("HALT t=%lld\n",t);break;}
    if(q==2&&c==0&&tp[pos+1]&&tp[pos+2]){char b[9];for(int k=0;k<8;k++)b[k]='0'+tp[pos-8+k];b[8]=0;
      printf("P2 t=%lld pos=%d left=%s %s\n",t,pos-off,b,(tp[pos-1]==1&&tp[pos-2]==0&&tp[pos-3]==1)?"LONG":"");}
    if(q==4&&c==1)printf("E1 t=%lld pos=%d\n",t,pos-off);
    tp[pos]=W[q][c]; int nq=N[q][c]; pos+=M[q][c]; q=nq;
    if(pos<minp){minp=pos;printf("newmin t=%lld pos=%d\n",t,pos-off);}
    if(pos>maxp){maxp=pos; if((maxp-off)%200==0)printf("max t=%lld pos=%d\n",t,pos-off);}
  }
}
