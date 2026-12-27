/* pert BURN N STEPS RANGE SEED: run BURN steps from blank tape; then N times change one random cell among the last RANGE cells, run
 * STEPS more, and count the halts, split by whether the change wrote the halting word 110001 itself.  Every 50 trials the unchanged run moves on. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned char u8;
#define W (1u<<18)
#define M (W-1)
#define T(x) t[(x)&M]
static u8 t[W],sv[W];
static int run(unsigned long*ph,int*ps,unsigned long*phi,long S,long*used){unsigned long h=*ph,hi=*phi;int s=*ps;long k=0;int halt=0;
while(k<S){switch(s){
  case 0: if(T(h)){T(h)=0;h++;s=3;}else{T(h)=1;h++;s=1;}break;
  case 1: if(T(h)){h--;}else{T(h)=1;h--;s=2;}break;
  case 2: if(T(h)){h--;s=3;}else{halt=1;goto o;}break;
  case 3: if(T(h)){T(h)=0;h++;s=4;}else{T(h)=1;h++;s=0;}break;
  case 4: if(T(h)){T(h)=0;h--;s=5;}else{T(h)=1;h++;s=3;}break;
  case 5: if(T(h)){T(h)=0;h--;s=3;}else{T(h)=1;h--;s=4;}break;}
  k++;if(h>hi){hi=h;T(hi+20)=0;}}
o:*ph=h;*ps=s;*phi=hi;*used=k;return halt;}
int main(int c,char**v){long burn=atof(v[1]);int n=atoi(v[2]);long S=atof(v[3]);int range=atoi(v[4]);srand(atoi(v[5]));
unsigned long h=W/2,hi=h;int s=0;long u;run(&h,&s,&hi,burn,&u);long B[12]={0};int tot=0;
for(int i=0;i<n;i++){ if(i%50==0)run(&h,&s,&hi,1000003,&u);
 memcpy(sv,t,W);unsigned long h2=h,hi2=hi;int s2=s;int d=rand()%range;int st=T(hi-d);char ctx[24];for(int q=0;q<21;q++)ctx[q]=48+T(hi-d-10+q);ctx[21]=0;T(hi-d)^=1;int pl=0;for(int a=0;a<6;a++){int ok=1;const char*w="110001";for(int q=0;q<6;q++)ok&=T(hi-d-a+q)==w[q]-48;pl|=ok;}static int np,nph,nh;np+=pl;
 if(run(&h2,&s2,&hi2,S,&u)){tot++;nh+=!pl;nph+=pl;if(0)printf("flip %s at depth %d head %ld, halt after %ld\n",ctx,d,(long)(hi-h),u);int b=log10(u+1);B[b]++;}
 memcpy(t,sv,W);if(i==n-1)printf("planted %d, halted %d; not planted, halted %d\n",np,nph,nh);}
printf("trials %d horizon %ld range %d halts %d; by log10(time):",n,S,range,tot);for(int b=0;b<10;b++)printf(" %ld",B[b]);puts("");}
