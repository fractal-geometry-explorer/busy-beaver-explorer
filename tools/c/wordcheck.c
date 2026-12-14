// wordcheck MACHINE CHECKFILE: compares the snapshots that wordrun writes (CHECK=CHECKFILE wordrun MACHINE STEPS WORDS EVERY)
// with a plain single-step run: state, head offset and the tape between the outermost 1s must agree at every snapshot.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int W[6][2],M[6][2],T[6][2];
int main(int c,char**v){const char*m=v[1];for(int st=0;st<6;st++)for(int b=0;b<2;b++){const char*p=m+st*7+b*3;
 if(p[2]=='-'){T[st][b]=-1;} else {W[st][b]=p[0]-'0';M[st][b]=p[1]=='R'?1:-1;T[st][b]=p[2]-'A';}}
 long L=1L<<31; uint8_t*t=calloc(L,1);long h=L/2,lo=h,hi=h;int s=0; unsigned long long n=0;
 FILE*f=fopen(v[2],"r"); static char buf[1<<27]; unsigned long long want; char sc; int dirR; long hp; int ok=0,bad=0;
 while(fscanf(f,"%llu %c %d %ld %s",&want,&sc,&dirR,&hp,buf)==5){
  while(n<want){int b=t[h];int ns=T[s][b];if(ns<0){printf("plain HALT at %llu\n",n);return 1;}t[h]=W[s][b];h+=M[s][b];s=ns;n++;if(h<lo)lo=h;if(h>hi)hi=h;}
  // wordrun head cell index
  long hcell = dirR? hp : hp-1; long len=strlen(buf);
  long f1=-1; for(long i=0;i<len;i++) if(buf[i]=='1'){f1=i;break;}
  long g1=-1; for(long i=lo;i<=hi;i++) if(t[i]){g1=i;break;}
  int good = (sc=='A'+s);
  if(f1<0||g1<0) good = good && (f1<0)==(g1<0);
  else { if(hcell-f1 != h-g1) good=0;
    long l1=len-1; while(buf[l1]!='1')l1--; long g2=hi; while(!t[g2])g2--;
    if(l1-f1!=g2-g1) good=0; else for(long i=0;i<=l1-f1;i++) if(buf[f1+i]-'0'!=t[g1+i]){good=0;break;} }
  if(good) ok++; else {bad++; if(bad<5) printf("MISMATCH at step %llu (state %c vs %c)\n",want,sc,'A'+s);}
 }
 printf("%s: %d snapshots agree, %d differ, last step %llu\n",m,ok,bad,n); return bad!=0;
}
