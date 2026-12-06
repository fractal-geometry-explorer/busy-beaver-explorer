// two-counter view data for 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---
// usage: gcc -O2 -o twocounter c/twocounter.c && ./twocounter 30000000000 > tc.txt   (3.6 min)
// then: python3 py/twocounter.py tc.txt > ../../pages/holdouts/<machine>/two-counters.json
// V t ev pos st lo tape      snapshot at an event (state A on cell 65), tape from left end lo to right end
// L t ev lo                  left-end visit (the tape grows to the left)
// E1 t ev pos lo tape        E reads 1 (the only way to F); the tape at that moment
// W born pos life            a 1 1 1 window that lived >= 32 steps (life -1: still alive at the end)
// P k born h1 h2_3 h4_31 h32_1023 h1024 maxlife atvisit atE1   per period k (between left-end visits): windows ended
#include <stdio.h>
#include <stdlib.h>
#define N (1<<16)
#define O (N/2)
unsigned char tape[N];
long lo=O,hi=O;
void dump(const char*tag,long long t,long long ev,long pos,int st){
  printf("%s %lld %lld %ld %d %ld ",tag,t,ev,pos-O,st,lo-O);
  for(long i=lo;i<=hi;i++)putchar('0'+tape[i]); putchar('\n');
}
long long hist[5],nborn,maxlife; int period=0; long long atvisit=0,atE1=0;
void endwin(long long life){ int b= life<=1?0: life<=3?1: life<=31?2: life<=1023?3:4; hist[b]++; if(life>maxlife)maxlife=life; }
void pflush(){ printf("P %d %lld %lld %lld %lld %lld %lld %lld %lld %lld\n",period,nborn,hist[0],hist[1],hist[2],hist[3],hist[4],maxlife,atvisit,atE1);
  for(int i=0;i<5;i++)hist[i]=0; nborn=maxlife=atvisit=atE1=0; }
int main(int argc,char**argv){
  const char*m="1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---"; long long mx=atoll(argv[1]);
  int nw[6][2],mv[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[2]=='-'){ns[s][r]=-1;continue;} nw[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; ns[s][r]=p[2]-'A';}
  long pos=O; int st=0; long long t=0, ev=0, nextlog=1;
  long win[256]; long long born[256]; int nwin=0;
  int post=0;
  while(t<mx){int r=tape[pos]; int s2=ns[st][r]; if(s2<0){printf("HALT %lld\n",t);return 0;}
    if(st==0 && pos==O+65){ ev++;
      int d=0;
      if(ev<=300) d=1;
      if(post>0){d=1;post--;}
      if(ev>=nextlog){d=1; nextlog=nextlog+nextlog/40+1;}
      if(d) dump("V",t,ev,pos,st);
    }
    if(st==4&&r==1){ atE1+=nwin; dump("E1",t,ev,pos,st); }
    int wv=nw[st][r]; tape[pos]=wv;
    if(wv!=r){ int k=0; for(int i=0;i<nwin;i++){ if(win[i]<pos-2||win[i]>pos){win[k]=win[i];born[k]=born[i];k++;} else { long long L=t-born[i]; endwin(L); if(L>=32) printf("W %lld %ld %lld\n",born[i],win[i]-O,L);} }
      nwin=k;
      for(long a=pos-2;a<=pos;a++) if(tape[a]&&tape[a+1]&&tape[a+2]) { if(nwin<256){ born[nwin]=t; win[nwin++]=a; nborn++;} }
    }
    pos+=mv[st][r]; st=s2; t++;
    if(pos>hi)hi=pos;
    if(pos<lo){ lo=pos; atvisit+=nwin; if(((O-lo)&1)==0){ pflush(); period++; } printf("L %lld %lld %ld\n",t,ev,lo-O); post=40; }
  }
  pflush();
  for(int i=0;i<nwin;i++) printf("W %lld %ld -1\n",born[i],win[i]-O);
  dump("END",t,ev,pos,st);
}
