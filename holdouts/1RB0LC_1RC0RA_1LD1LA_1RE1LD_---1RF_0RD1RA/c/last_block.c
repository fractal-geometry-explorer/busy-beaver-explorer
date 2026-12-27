// random visit tapes in V with x>=4: at each time the head is in A on a 1 with 1010 1^k 0 (10)^j blank on its right, k<=3, print the last blocks of the word
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char *M = "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA";
#define N 400000
static unsigned char t[N];
int main(int c,char**v){ int trials=atoi(v[1]); long lim=atol(v[2]); srand(atoi(v[3])); int xmax=atoi(v[4]);
 for(int T=0;T<trials;T++){ memset(t,0,N); int h=N/2,x0=0; int nb=rand()%7; 
  for(int i=0;i<nb;i++){int u=1+rand()%(rand()%3?4:12);while(u--)t[h++]=1;h++;}
  x0=4+rand()%(xmax-3); for(int i=0;i<x0;i++)t[h++]=1; h++;t[h++]=1;h++;t[h++]=1;t[h++]=1; int q=2,hi=h-1,walks=0;
  for(long s=0;s<lim;s++){ int y=t[h]; if(q==2&&!y&&h>hi&&s) break; 
   if(q==0&&!y){} if(q==5&&!y&&!t[h+1]&&0)walks++;
   if(q==0&&y&&!t[h-1]&&!t[h-2]) {int z=1;for(int i=h-1;i>h-40;i--)if(t[i])z=0; if(z)walks++;}
   if(q==0&&y&&t[h+1]&&!t[h+2]&&t[h+3]&&!t[h+4]){ int p=h+5,k=0; while(t[p]&&k<5){p++;k++;} if(k<=3&&!t[p]){ p++; int j=0; while(t[p]&&!t[p+1]){p+=2;j++;} int z=j>0; for(int i=p;i<p+30;i++)if(t[i])z=0;
      if(z){ printf("k%d w%d x%d r%d :",k,walks>2?2:walks,x0,(x0-2)%4); int i=h,n=0; static int b[4000]; while(n<4000&&(t[i]||t[i-1])){int u=0; while(t[i]){u++;i--;} b[n++]=u; i--; } for(int m=(n>14?13:n-1);m>=0;m--)printf(" %d",b[m]); puts(n>14?" ..":""); } } }
   const char*e=M+q*7+y*3; if(e[2]=='-'){printf("HALT\n");break;} t[h]=e[0]-'0'; if(t[h]&&h>hi)hi=h; h+=e[1]=='R'?1:-1;q=e[2]-'A'; if(h<100||h>N-100)break; }
 }}
