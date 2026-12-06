// track 111 windows; report: at each left-end visit and each E1, the number of 111 windows and their offsets from head
#include <stdio.h>
#include <stdlib.h>
#define N (1<<16)
unsigned char tape[N];
int main(int argc,char**argv){
  const char*m="1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---"; long long mx=atoll(argv[1]);
  int nw[6][2],mv[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[2]=='-'){ns[s][r]=-1;continue;} nw[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; ns[s][r]=p[2]-'A';}
  long pos=N/2,lo=pos; int st=0; long long t=0; long w[64]; int nwin=0; long long visits=0,vis111=0,e1=0,e1w=0, life=0, maxlife=0; long long born[64];
  while(t<mx){int r=tape[pos]; int s2=ns[st][r]; if(s2<0){printf("HALT %lld\n",t);return 0;}
    if(st==4&&r==1){ e1++; if(nwin){ e1w++; printf("E1 t=%lld with %d windows:",t,nwin); for(int i=0;i<nwin;i++)printf(" %ld",w[i]-pos); printf("\n"); } }
    int wv=nw[st][r]; tape[pos]=wv;
    if(wv!=r){ int k=0; long long bk[64]; for(int i=0;i<nwin;i++) if(w[i]<pos-2||w[i]>pos){bk[k]=born[i]; w[k++]=w[i];} 
      for(int i=0;i<nwin;i++) if(!(w[i]<pos-2||w[i]>pos)){ long long L=t-born[i]; if(L>maxlife){maxlife=L; printf("maxlife %lld (t=%lld)\n",L,t);} }
      nwin=k; for(int i=0;i<k;i++)born[i]=bk[i];
      for(long a=pos-2;a<=pos;a++) if(tape[a]&&tape[a+1]&&tape[a+2]) { if(nwin<64){ born[nwin]=t; w[nwin++]=a;} }
    }
    pos+=mv[st][r]; st=s2; t++;
    if(pos<lo){ lo=pos; visits++; if(nwin){vis111++; printf("visit t=%lld windows %d\n",t,nwin);} }
  }
  printf("END %lld visits %lld with111 %lld e1 %lld e1-with-window %lld maxlife %lld\n",t,visits,vis111,e1,e1w,maxlife);
}
