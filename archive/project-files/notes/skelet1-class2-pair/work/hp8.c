#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],M[6][2],N[6][2];
const char*T="1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---";
#define SZ 4000000
unsigned char tp[SZ];
int main(int argc,char**argv){
  int trials=atoi(argv[1]); int maxd=atoi(argv[2]); srand(atoi(argv[3])); long maxk=atol(argv[4]); int mu=atoi(argv[5]);
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=T+s*7+r*3; if(p[2]=='-'){N[s][r]=-1;continue;} W[s][r]=p[0]-'0';M[s][r]=p[1]=='R'?1:-1;N[s][r]=p[2]-'A';}
  long halts=0,ok=0,out=0;
  for(int t=0;t<trials;t++){
    memset(tp,0,SZ); int pos=SZ/2; char desc[2000]; int dl=0;
    int n=1+rand()%maxd; 
    if(rand()&1){tp[pos++]=1;tp[pos++]=0;tp[pos++]=0;tp[pos++]=1; dl+=sprintf(desc+dl,"L0 ");}
    for(int i=0;i<n;i++){int k=rand()&1,u=rand()%mu,v=1+rand()%mu; dl+=sprintf(desc+dl,"(%d,%d,%d)",k,u,v);
      for(int j=0;j<u;j++){tp[pos++]=1;tp[pos++]=0;} tp[pos++]=0; if(!k){tp[pos++]=0;tp[pos++]=0;}
      for(int j=0;j<v-1;j++){tp[pos++]=1;tp[pos++]=0;} tp[pos++]=1;}
    int a=rand()%mu,b=rand()%mu; dl+=sprintf(desc+dl," a=%d b=%d",a,b);
    for(int j=0;j<a;j++){tp[pos++]=1;tp[pos++]=0;} pos+=3; for(int j=0;j<b;j++){tp[pos++]=1;tp[pos++]=0;}
    int st=1,h=pos; long k; int res=0;
    for(k=0;k<maxk;k++){int r=tp[h]; if(N[st][r]<0){res=1;break;} tp[h]=W[st][r]; int ns=N[st][r]; h+=M[st][r]; st=ns; if(h<2||h>SZ-2){res=3;break;}}
    if(res==1){halts++; if(halts<30) printf("HALT at %ld: %s\n",k,desc);} else if(res==3) out++; else ok++;
  }
  printf("halts %ld ok %ld out %ld\n",halts,ok,out);
}
