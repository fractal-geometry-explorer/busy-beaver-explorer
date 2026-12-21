// collect length-F factors of the left half (tape order, far end padded with F zeros, up to the cell left of head)
// and of the right half read inward (reversed: from far right padded zeros toward the head cell), at every sample.
#include <stdio.h>
#include <stdlib.h>
#define N (1<<23)
static unsigned char t[N]; static unsigned char FL[1<<20],FR[1<<20];
int main(int argc,char**argv){
  const char*m=argv[1]; long long T=atoll(argv[2]); long long every=atoll(argv[3]); int F=atoi(argv[4]); int q0=argc>5?argv[5][0]-65:0; long long dense=argc>6?atoll(argv[6]):0;
  int W[6][2],Mv[6][2],Nx[6][2];
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=m+7*q+3*b; if(p[2]=='-'){Nx[q][b]=-1;continue;} W[q][b]=p[0]-'0';Mv[q][b]=p[1]=='R'?1:-1;Nx[q][b]=p[2]-'A';}
  long long h=N/2,lo=h,hi=h; int q=q0; unsigned mask=(1u<<F)-1;
  for(long long s=1;s<=T;s++){
    int b=t[h]; if(Nx[q][b]<0){printf("HALT %lld\n",s);return 0;}
    t[h]=W[q][b]; h+=Mv[q][b]; q=Nx[q][b]; if(h<lo)lo=h; if(h>hi)hi=h;
    if(s<dense || s%every==0){
      unsigned v=0; for(long long i=lo-F;i<h;i++){v=((v<<1)|t[i])&mask; if(i>=lo-1)FL[v]=1;}
      v=0; for(long long i=hi+F;i>h;i--){v=((v<<1)|t[i])&mask; if(i<=hi+1)FR[v]=1;}
    }
  }
  int nl=0,nr=0; for(unsigned v=0;v<=mask;v++){nl+=FL[v];nr+=FR[v];}
  fprintf(stderr,"F=%d left %d right %d\n",F,nl,nr);
  for(unsigned v=0;v<=mask;v++) if(FL[v]) printf("L %u\n",v);
  for(unsigned v=0;v<=mask;v++) if(FR[v]) printf("R %u\n",v);
}
