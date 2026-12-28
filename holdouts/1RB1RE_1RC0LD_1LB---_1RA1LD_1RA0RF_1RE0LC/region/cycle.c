// cycle.c: checks that the end of the region repeats. The round is fastround.c's.
// usage: cycle Rfile A P    Rfile: a region dump of c/psim.c. Runs A rounds, keeps a copy of the region, runs P more and
// prints how many pairs at the end agree, how deep the P rounds read into the old region, and the smallest block.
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

int main(int c,char**v){ L=malloc(CAP); FILE*f=fopen(v[1],"r"); long k=0; int ch;
  while((ch=fgetc(f))!=EOF){ if(ch=='0'||ch=='1')L[ln++]=ch; else if(ch=='('){if(fscanf(f,"%ld",&k)!=1)return 1;break;} }
  long A=atol(v[2]),P=atol(v[3]),la=0,ka=0,lo=0,mk=0; char*s=0;
  for(long t=0;;t++){
    if(t==A){la=lo=ln;ka=mk=k;s=malloc(ln);memcpy(s,L,ln);}
    if(t==A+P){ long g=0; while(g<la&&g<ln&&s[la-1-g]==L[ln-1-g])g++;
      printf("round +%ld: k=%ld region=%ld\nround +%ld: k=%ld region=%ld, block gain %ld, last %ld pairs agree, deepest read %ld pairs, smallest k %ld\n%s\n",
        A,ka,la,t,k,ln,k-ka,g,la-lo,mk,(g>=la-lo&&mk>0&&k>=ka&&lo>0)?"REPEATS":"no repeat"); return 0; }
    long k2; int r=round_(k,&k2); if(r){printf("STOP %d at %ld\n",r,t);return 1;}
    k=k2; if(minh<lo)lo=minh; if(k<mk)mk=k; } }
