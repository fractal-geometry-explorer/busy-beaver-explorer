#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 400000
unsigned char tp[SZ];
// from p2tape.txt format: "pos st t\n tape"; boundary b (tape index): count excursions into cells < b
int main(int argc,char**argv){
  long long steps=atoll(argv[2]); int b=atoi(argv[3]); FILE*f=fopen(argv[1],"r"); int i; char st; long long t0; static char s[200000];
  if(fscanf(f,"%d %c %lld %s",&i,&st,&t0,s)!=4)return 1; int off=1000; int L=strlen(s);
  for(int k=0;k<L;k++) tp[off+k]=s[k]-'0';
  int pos=off+i, q=st-'A'; b+=off;
  static long long cnt[6][6][2]; long long tin=0; int qin=-1; int depth=0,mind=0; long long hist[40]={0};
  int bounces=0;
  for(long long t=0;t<steps;t++){
    int c=tp[pos]; if(q==5&&c==1){printf("HALT\n");break;}
    tp[pos]=W[q][c]; int nq=N[q][c]; int np=pos+M[q][c];
    if(pos==b&&np==b-1){qin=nq;tin=t;mind=np;}
    if(qin>=0&&np<mind)mind=np;
    if(pos==b-1&&np==b&&qin>=0){int d=b-mind; int lg=0;while((1<<lg)<d)lg++; hist[lg]++; cnt[qin][nq][d>4]++; qin=-1;}
    pos=np;q=nq;
  }
  for(int a=0;a<6;a++)for(int z=0;z<6;z++)for(int d=0;d<2;d++)if(cnt[a][z][d])printf("enter %c exit %c %s: %lld\n",'A'+a,'A'+z,d?"deep":"shallow(<=4)",cnt[a][z][d]);
  for(int k=0;k<40;k++)if(hist[k])printf("depth<=2^%d: %lld\n",k,hist[k]);
}
