// fastround.c: exact rounds of the D/E system of 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC with the block as a counter (both sweeps as jumps).
// usage: fastround Rfile rounds T    Rfile: a region dump of c/psim.c (bits, then "(k)"); prints per round "k depth" (T = 0)
// or "k depth last-T-bits" (T > 0); T = -1 prints only the end; T = -2 also
// counts losses in a row and the fall below the best so far, and prints every run of four or more losses.  Equal to c/psim.c at round 1,001,000 (k = 292,621, 831,866 pairs).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define CAP (1L<<28)
static char *L,W[1<<22]; static long ln; static int wn; static long kb;
static long minh;
static int round_(long k,long*kout){
  wn=0; kb=k; int st=0; long pos=-1,jn=0; minh=ln; int base=2; // base: '1','0' remaining under block
  for(;;){
    if(st==0){ if(!ln)return 1; char x=L[--ln]; if(ln<minh)minh=ln; if(pos>=0&&ln<pos){fprintf(stderr,"read M\n");exit(2);} if(x=='1')W[wn++]='1'; else {L[ln++]='1';st=1;} }
    else {
      if(wn==0){ if(kb>0){kb--;W[wn++]='b';W[wn++]='a';W[wn++]='a';W[wn++]='1';} else if(base==2){W[wn++]='0';W[wn++]='1';base=0;} else break; }
      if(wn==3&&kb>0&&W[2]=='a'&&W[1]=='a'&&W[0]=='b'){ // E> aab (1aab)^kb 1 0 -> (1001)^kb E> aab 1 0
        if(pos>=0){fprintf(stderr,"second jump\n");exit(2);}
        L[ln++]='1'; pos=ln; jn=kb-1; L[ln++]='0';L[ln++]='0';L[ln++]='1'; kb=0; continue; }
      char x=W[--wn];
      if(x=='a')L[ln++]='0'; else if(x=='0')L[ln++]='1';
      else if(x=='1'){ if(!ln)return 1; char y=L[--ln]; if(ln<minh)minh=ln; if(pos>=0&&ln<pos){fprintf(stderr,"read M\n");exit(2);} if(y=='1'){W[wn++]='a';W[wn++]='a';} else {W[wn++]='b';W[wn++]='1';} st=0; }
      else { if(wn==0){ if(kb>0){kb--;W[wn++]='b';W[wn++]='a';W[wn++]='a';W[wn++]='1';} else if(base==2){W[wn++]='0';W[wn++]='1';base=0;} }
        char y=wn?W[--wn]:'b'; if(y=='0')return 2; if(y=='a'){W[wn++]='b';W[wn++]='1';} else {W[wn++]='0';W[wn++]='1';} st=0; }
    }
  }
  long k2=0;
  for(;;){ if(pos>=0&&ln==pos){k2+=jn;pos=-1;continue;} if(pos<0&&ln>=4&&L[ln-4]=='0'&&L[ln-3]=='0'&&L[ln-2]=='1'&&L[ln-1]=='1'){ln-=4;k2++;} else if(pos>=0&&ln-pos>=4&&L[ln-4]=='0'&&L[ln-3]=='0'&&L[ln-2]=='1'&&L[ln-1]=='1'){ln-=4;k2++;} else break; }
  if(pos>=0){fprintf(stderr,"marker left inside: ln=%ld pos=%ld\n",ln,pos);exit(2);}
  *kout=k2; return 0;
}
int main(int argc,char**argv){ L=malloc(CAP); FILE*f=fopen(argv[1],"r"); long k=0; int c; ln=0;
  while((c=fgetc(f))!=EOF){ if(c=='0'||c=='1')L[ln++]=c; else if(c=='('){if(fscanf(f,"%ld",&k)!=1)return 1;break;} }
  long N=atol(argv[2]); int T=atoi(argv[3]); long run=0,best=k,runs[16]={0},fall[16]={0};
  for(long t=0;t<N;t++){ long k2; long before=ln; int r=round_(k,&k2); if(r){printf("STOP %d at %ld\n",r,t);return 0;} 
    if(T==-2){ if(k2<k){ run++; runs[run<15?run:15]++; if(run>=4){printf("%ld losses in a row, round +%ld, k=%ld, depth %ld\n",run,t+1,k2,before-minh);fflush(stdout);} } else run=0;
      if(k2>best)best=k2; fall[best-k2<15?best-k2:15]++; if((t+1)%30000000==0){printf("round +%ld k=%ld R=%ld; losses in a row",t+1,k2,ln);for(int i=1;i<8;i++)printf(" %ld",runs[i]);printf("; below the best");for(int i=0;i<8;i++)printf(" %ld",fall[i]);putchar('\n');fflush(stdout);} }
    k=k2;
    if(T>0){ printf("%ld %ld ",k,before-minh); fwrite(L+(ln>T?ln-T:0),1,ln>T?T:ln,stdout); putchar('\n'); } else if(T==0) printf("%ld %ld\n",k,before-minh); }
  fprintf(stderr,"end k=%ld ln=%ld\n",k,ln);
}
