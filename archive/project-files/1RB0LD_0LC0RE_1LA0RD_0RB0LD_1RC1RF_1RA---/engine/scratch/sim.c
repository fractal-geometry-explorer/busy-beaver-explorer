// sim.c: read T-line from stdin-file, run N steps; report overflows (lo decreases), P2 windows (kind), engine (busiest A-cell per block)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 2000000
#define OFF 600000
unsigned char tp[SZ];
static char s[1000000];
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); long long steps=atoll(argv[2]); int every=argc>3?atoi(argv[3]):0;
  char T[4],tstr[3000],st[4]; int lo,pos; long long e1;
  if(fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)!=7){printf("bad\n");return 1;}
  int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
  int q=st[0]-'A'; int p=OFF+pos; int minp=OFF+lo, maxp=OFF+lo+L-1;
  printf("start lo=%d hi=%d pos=%d st=%c\n",lo,lo+L-1,pos,st[0]);
  for(long long t=0;t<steps;t++){
    int c=tp[p];
    if(q==5&&c==1){printf("HALT t=%lld\n",t);return 0;}
    if(q==2&&c==0&&tp[p+1]&&tp[p+2]){ // P2
      int lng=(tp[p-1]==1&&tp[p-2]==0&&tp[p-3]==1);
      printf("P2 t=%lld a=%d rel_lo=%d %s left=",t,p-OFF,p-minp,lng?"LONG":"short");
      for(int k=40;k>=1;k--)putchar('0'+tp[p-k]); printf("|"); for(int k=0;k<40;k++)putchar('0'+tp[p+k]); printf("\n");
    }
    tp[p]=W[q][c]; int np=p+M[q][c]; q=N[q][c]; p=np;
    if(p<minp){minp=p; printf("LEFT t=%lld lo=%d\n",t,p-OFF);}
    if(p>maxp){maxp=p; if(every) printf("RIGHT t=%lld hi=%d\n",t,p-OFF);}
  }
  printf("end pos=%d st=%c lo=%d hi=%d\n",p-OFF,'A'+q,minp-OFF,maxp-OFF);
  FILE*g=fopen("out.txt","w"); fprintf(g,"T 0 %d %d %c 0 ",minp-OFF,p-OFF,'A'+q); for(int k=minp;k<=maxp;k++)fputc('0'+tp[k],g); fprintf(g,"\n"); fclose(g);
}
