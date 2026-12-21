#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "rules.h"
#define CAP (1<<24)
static char *Ls,*Rs; static long nl,nr; static char cur;
/* left stack: Ls[0..nl) with top = symbol nearest cursor; right stack: Rs[0..nr) top = nearest cursor */
static int la[NR],lb_[NR];
static int apply(void){
  for(int i=0;i<NR;i++){struct R*r=&RL[i]; if(r->c!=cur)continue;
    int a=la[i],b=lb_[i]; if(nl<a||nr<b)continue; if(r->lb&&nl!=a)continue; if(r->rb&&nr!=b)continue;
    int ok=1; for(int k=0;k<a&&ok;k++) if(Ls[nl-a+k]!=r->a[k])ok=0;
    for(int k=0;k<b&&ok;k++) if(Rs[nr-1-k]!=r->b[k])ok=0;
    if(!ok)continue;
    nl-=a; nr-=b; int a2=strlen(r->a2),b2=strlen(r->b2);
    for(int k=0;k<a2;k++)Ls[nl++]=r->a2[k];
    for(int k=b2-1;k>=0;k--)Rs[nr++]=r->b2[k];
    cur=r->c2; return r->steps;}
  return -1;}
static void show(const char*tag,long long n,long long steps){
  long sum=0; for(long i=0;i<nr;i++)sum+=Rs[i]-'0'; long suml=0; for(long i=0;i<nl;i++)suml+=Ls[i]-'0';
  printf("%s rules=%lld steps=%lld |L|=%ld (cells %ld) |R|=%ld (cells %ld) left=",tag,n,steps,nl,suml,nr,sum);
  for(long i=0;i<nl&&i<40;i++)putchar(Ls[i]); printf(" %c ",cur);
  for(long i=0;i<60&&i<nr;i++)putchar(Rs[nr-1-i]); printf("...\n"); fflush(stdout);}
static char R0r[200000]; static long r0n;
int main(int argc,char**argv){ FILE*F=fopen("R0rev.txt","r"); r0n=fread(R0r,1,200000,F); fclose(F); int found=0;
  long long N=atoll(argv[1]); long long lo=atoll(argv[2]);
  Ls=malloc(CAP);Rs=malloc(CAP); for(int i=0;i<NR;i++){la[i]=strlen(RL[i].a);lb_[i]=strlen(RL[i].b);}
  Ls[0]='2';nl=1;cur='@';Rs[0]='4';nr=1; long long steps=35,n=0; int first=0; long long hits=0;
  for(;n<N;){int s=apply(); if(s<0){show("STUCK",n,steps);return 1;} steps+=s;n++;
    if(nl==4&&cur=='V'&&!memcmp(Ls,"2233",4)&&Rs[nr-1]=='3'){hits++;
      long k=0; while(nr-5-4*k>=0&&Rs[nr-2-4*k]=='2'&&Rs[nr-3-4*k]=='4'&&Rs[nr-4-4*k]=='4'&&Rs[nr-5-4*k]=='3')k++;
      if(!found&&nr>=r0n+1&&!memcmp(Rs,R0r,r0n)&&(nr-1-r0n)%4==0&&k==(nr-1-r0n)/4){found=1;printf("FIRST CYCLE ");show("",n,steps);return 0;}
      if(0){printf("hit#%lld L3V3P^%ld ",hits,k);show("",n,steps);first++;}}
    if(0&&nl==3&&cur=='@'&&!memcmp(Ls,"223",3)&&Rs[nr-1]=='4'&&first<6){show("L@4",n,steps);}
  }
  return 0;}
