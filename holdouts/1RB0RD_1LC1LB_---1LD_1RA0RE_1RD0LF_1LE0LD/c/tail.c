/* tail MACHINE STEPS BURN: excursions of the head behind the rightmost visited cell.
 * For each threshold x = j*1000 count the excursions reaching depth >= x (an excursion ends when the head sets a new rightmost cell). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define N (1L<<25)
static unsigned char t[N];static long cnt[200];
int main(int c,char**v){const char*m=v[1];long S=atof(v[2]),B=atof(v[3]);int nx[12],wr[12],mv[12];
for(int i=0;i<12;i++){const char*p=m+i/2*7+i%2*3;if(p[0]=='-'){nx[i]=-1;continue;}wr[i]=p[0]-'0';mv[i]=p[1]=='R'?1:-1;nx[i]=p[2]-'A';}
long h=N/8,hi=h,mn=h,k,ex=0,lb=0;int s=0;
for(k=0;k<S;k++){int i=s*2+t[h];if(nx[i]<0){puts("HALT");break;}t[h]=wr[i];h+=mv[i];s=nx[i];if(h<mn)mn=h;
 if(h>hi){if(k>B){ex++;long d=(hi-mn)/1000;for(long j=0;j<=d&&j<200;j++)cnt[j]++;}else lb=h;hi=h;mn=h;if(h>N-9){puts("full");break;}}}
printf("steps %ld excursions %ld front gained %ld\n",k,ex,hi-lb);
for(int j=0;j<200&&cnt[j];j++)printf("%d %ld %.2f\n",j,cnt[j],log((double)cnt[j]));}
