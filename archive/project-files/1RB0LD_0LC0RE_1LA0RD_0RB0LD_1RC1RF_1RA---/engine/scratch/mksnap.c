// mksnap.c FILE idx T: print S-line (tape) after T steps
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
  FILE*f=fopen(argv[1],"r"); int idx=atoi(argv[2]); long long TT=atoll(argv[3]); int stopq=argc>4?argv[4][0]-'A':-1; int stopp=argc>5?atoi(argv[5]):0;
  char T[4],st[4]; int lo,pos; long long e1;
  for(int li=0; fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)==7; li++){
    if(li<idx)continue;
    int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
    int q=st[0]-'A'; int p=OFF+pos; int mn=OFF+lo,mx=OFF+lo+L-1; long long t=0;
    for(;t<TT;t++){int c=tp[p]; if(q==5&&c){printf("HALT\n");return 0;} tp[p]=W[q][c]; p+=M[q][c]; q=N[q][c]; if(p<mn)mn=p; if(p>mx)mx=p;}
    if(stopq>=0) while(!(q==stopq&&p==OFF+stopp)){int c=tp[p]; tp[p]=W[q][c]; p+=M[q][c]; q=N[q][c]; if(p<mn)mn=p; if(p>mx)mx=p; t++;}
    printf("S %s+%lld %d %d %c 0 ",tstr,t,mn-OFF,p-OFF,'A'+q); for(int k=mn;k<=mx;k++)putchar('0'+tp[k]); printf("\n");
    break;
  }
}
