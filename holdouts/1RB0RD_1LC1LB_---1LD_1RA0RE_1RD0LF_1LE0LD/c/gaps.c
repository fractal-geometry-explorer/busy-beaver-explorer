/* gaps STEPS J [FLIP]: at every place where A meets 1100 (after step 1000), the distance from that 00 to the next wall (two equal neighbours) on the
 * right, and the tape at the last moment the head stood J cells to the right.  "lost": that moment is more than 65,534 steps back.  FLIP as in hunt.c. */
// for every A-on-1100: (1) parity of the next wall gap; (2) the configuration at the last time the head was at x+J (J cells right of the event cell), just before it went left for good
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned char u8;
#define W (1u<<20)
#define M (W-1)
#define T(x) t[(x)&M]
#define LOG (1u<<16)
static u8 t[W];static struct{unsigned h;u8 s,w;}lg[LOG];
static struct{char k[80];long n;}K[20000];static int nk;
int main(int c,char**v){long S=atof(v[1]);int J=atoi(v[2]);long fl=c>3?atol(v[3]):0;unsigned long h=W/2,hi=h;long k=0;int s=0;long g[80]={0},ev=0,lost=0;
while(k<S){ lg[k&(LOG-1)].h=h;lg[k&(LOG-1)].s=s;lg[k&(LOG-1)].w=T(h);
 switch(s){
  case 0: if(T(h)){ if(k>1000&&T(h+1)&&!T(h+2)&&!T(h+3)){ev++;int r=1;while(T(h+2+r)!=T(h+3+r)&&r<78)r++;g[r]++;
      // undo steps until the head stands at >= h+J
      static u8 b[4096];memset(b,0,0);unsigned long e=h;for(int q=0;q<4096;q++)b[q]=T(e-2048+q);long j=k;int ok=0;while(k-j<LOG-2){j--;unsigned p=lg[j&(LOG-1)].h;long d=(long)p-(long)e+2048;if(d<0||d>=4096)break;b[d]=lg[j&(LOG-1)].w;if(d>=2048+J){ok=1;break;}}
      if(!ok)lost++;else{char z[80];int n=0;int d=(int)(lg[j&(LOG-1)].h-e)+2048;for(int q=2048-10;q<=2048+J+12;q++){if(q==d){z[n++]='[';z[n++]='A'+lg[j&(LOG-1)].s;}z[n++]='0'+b[q];if(q==d)z[n++]=']';}z[n]=0;int i;for(i=0;i<nk;i++)if(!strcmp(K[i].k,z))break;if(i==nk&&nk<19999){strcpy(K[i].k,z);nk++;}K[i].n++;}}
     T(h)=0;h++;s=3;}else{T(h)=1;h++;s=1;}break;
  case 1: if(T(h)){h--;}else{T(h)=1;h--;s=2;}break;
  case 2: if(T(h)){h--;s=3;}else{puts("HALT");return 0;}break;
  case 3: if(T(h)){T(h)=0;h++;s=4;}else{T(h)=1;h++;s=0;}break;
  case 4: if(T(h)){T(h)=0;h--;s=5;}else{T(h)=1;h++;s=3;}break;
  case 5: if(T(h)){T(h)=0;h--;s=3;}else{T(h)=1;h--;s=4;}break;}
  if(fl&&k==100000000){T(hi-fl)^=1;fl=0;}
  k++;if(h>hi){hi=h;T(hi+90)=0;}}
printf("J %d events %ld lost %ld gaps:",J,ev,lost);for(int i=1;i<80;i++)if(g[i])printf(" %d:%ld",i,g[i]);printf("\nkinds %d\n",nk);
for(int r=0;r<14;r++){int b=-1;for(int i=0;i<nk;i++)if(K[i].n>0&&(b<0||K[i].n>K[b].n))b=i;if(b<0)break;printf("%6ld %s\n",K[b].n,K[b].k);K[b].n=0;}}
