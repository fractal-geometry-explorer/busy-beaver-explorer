// m013 DeepMind step map, concrete. stdin: mode Ln L... Rn R... (top first), argv[1]=max steps
#include <stdio.h>
#include <stdlib.h>
enum {D,AR,CR,BR,AL,CL};
static unsigned char *L,*R; static long nl,nr,cap=1<<28;
int main(int argc,char**argv){
  long N=atol(argv[1]); L=malloc(cap); R=malloc(cap);
  int mode; long a,b; if(scanf("%d %ld",&mode,&a)!=2) return 1;
  int tmp[1<<16]; // not used
  long *buf=malloc(sizeof(long)*(a+1)); for(long i=0;i<a;i++) scanf("%ld",&buf[i]);
  nl=a; for(long i=0;i<a;i++) L[i]=buf[a-1-i]; // bottom at 0
  scanf("%ld",&b); buf=realloc(buf,sizeof(long)*(b+1)); for(long i=0;i<b;i++) scanf("%ld",&buf[i]);
  nr=b; for(long i=0;i<b;i++) R[i]=buf[b-1-i];
  for(long i=0;i<N;i++){
    switch(mode){
    case D:
      if(nl==0){mode=AR;break;}
      if(L[nl-1]==0){nl--;mode=AL;R[nr++]=2;break;}
      if(L[nl-1]==1){
        if(nl==1){L[0]=0;R[nr++]=2;break;}
        if(L[nl-2]==0){printf("HALT %ld\n",i);return 0;}
        if(L[nl-2]==1){ if(nl==2){nl=1;L[0]=0;} else {unsigned char k=L[nl-3]; nl-=3; L[nl++]=k+3; L[nl++]=0;} break;}
        {unsigned char k=L[nl-2]-2; nl-=2; L[nl++]=k+1; L[nl++]=0; R[nr++]=2; break;}
      }
      L[nl-1]-=2; mode=AR; break;
    case AR:
      if(nl==0){L[nl++]=2;mode=AL;R[nr++]=2;break;}
      if(L[nl-1]==0){nl--;mode=CR;break;}
      if(L[nl-1]==1){nl--;mode=D;R[nr++]=2;R[nr++]=2;break;}
      {unsigned char k=L[nl-1]-2; L[nl-1]=k; L[nl++]=2; mode=AL; R[nr++]=2; break;}
    case CR:
      if(nl==0){mode=AR;R[nr++]=2;break;}
      if(L[nl-1]==0){nl--;mode=BR;break;}
      L[nl-1]-=1; mode=AR; R[nr++]=2; break;
    case BR:
      if(nl==0){L[nl++]=2;mode=AR;break;}
      if(L[nl-1]==0){nl--;mode=D;R[nr++]=5;break;}
      {unsigned char k=L[nl-1]-1; L[nl-1]=k; L[nl++]=2; mode=AR; break;}
    case AL:
      while(nr&&R[nr-1]==5){nr--;L[nl++]=4;}
      if(nr==0){mode=D;R[nr++]=2;} else {nr--;mode=CL;}
      break;
    case CL:
      if(nr==0){L[nl++]=0;L[nl++]=2;mode=AL;}
      else if(R[nr-1]==2){nr--;L[nl++]=3;mode=AL;}
      else {nr--;L[nl++]=3;mode=AR;}
      break;
    }
    if(nl>cap-8||nr>cap-8){printf("OVERFLOW %ld\n",i);return 0;}
  }
  printf("NOHALT %ld\n",N); return 0;
}
