#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 400000
unsigned char tp[SZ];
// run until the first LONG P2 (or steps), dump tape (from index off-4) and head
int main(int argc,char**argv){
  long long steps=atoll(argv[2]); FILE*f=fopen(argv[1],"r"); int i; char st; static char s[200000];
  if(fscanf(f,"%d %c %s",&i,&st,s)!=3)return 1; int off=100000; int L=strlen(s);
  for(int k=0;k<L;k++) tp[off+k]=s[k]-'0';
  int pos=off+i, q=st-'A'; long long t;
  for(t=0;t<steps;t++){
    int c=tp[pos]; if(q==5&&c==1)break;
    if(q==2&&c==0&&tp[pos+1]&&tp[pos+2]&&tp[pos-1]==1&&tp[pos-2]==0&&tp[pos-3]==1&&tp[pos-4]==1)break;
    tp[pos]=W[q][c]; int nq=N[q][c]; pos+=M[q][c]; q=nq;
  }
  printf("%d %c %lld\n",pos-(off-4),'A'+q,t); for(int k=off-4;k<off+L+4;k++)putchar('0'+tp[k]); putchar('\n');
}
