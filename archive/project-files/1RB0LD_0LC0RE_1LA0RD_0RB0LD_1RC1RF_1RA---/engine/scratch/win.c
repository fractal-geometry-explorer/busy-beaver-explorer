// win.c FILE idx A B t1 t2 ...: print cells A..B (absolute) at given times, with head marker
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 200000
#define OFF 80000
unsigned char tp[SZ];
static char s[100000], tstr[5000];
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int idx=atoi(argv[2]); int A=atoi(argv[3]),B=atoi(argv[4]);
  char T[4],st[4]; int lo,pos; long long e1;
  for(int li=0; fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)==7; li++){
    if(li<idx)continue;
    int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
    int q=st[0]-'A'; int p=OFF+pos; long long t=0;
    for(int a=5;a<argc;a++){ long long tt=atoll(argv[a]);
      while(t<tt){int c=tp[p]; if(q==5&&c){printf("HALT\n");return 0;} tp[p]=W[q][c]; p+=M[q][c]; q=N[q][c]; t++;}
      printf("%9lld ",t); for(int k=OFF+A;k<=OFF+B;k++){ if(k==p)printf("%c>",'A'+q); putchar('0'+tp[k]);} if(p<OFF+A)printf(" (head %d %c)",p-OFF,'A'+q); if(p>OFF+B)printf(" (head %d %c)",p-OFF,'A'+q); printf("\n"); }
    break;
  }
}
