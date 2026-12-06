// g(R) by running the counter tick by tick: the fixed top P above R zero bits, one F per tick.
// usage: gdirect R   (about 1.236^(R+28) ticks; R up to about 60). Checks gR.c.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char *Pmsb="aabbabbaabbbbaaaaaaaaaaaaaab";
unsigned char bit[2000];
int main(int argc,char**argv){ int R=atoi(argv[1]); int np=strlen(Pmsb); int T=R+np-1; memset(bit,0,sizeof bit);
 for(int i=0;i<np;i++) bit[R+i]=Pmsb[np-1-i]=='b';
 for(long long tk=1;;tk++){ int j=0;
  for(;;){ while(j<=T&&bit[j]){bit[j]=0;j++;}
   if(j>T){printf("R %d HALT(F) tick %lld\n",R,tk);return 0;}
   bit[j]=1; int k=j+1; while(k<=T&&bit[k])k++;
   if(k>T){printf("R %d %s tick %lld\n",R,(k-j-1)%2?"HALT(D)":"ERA",tk);return 0;}
   if((k-j-1)%2==0)break; j=k+1; if(j>T){printf("R %d HALT tick %lld\n",R,tk);return 0;}
 }}}
