// Is the left part independent of the counter n? Run the machine; at the 50th trip start (F at cut, right = 0001 0^7 (1000)^n 101100), make a copy with n+K blocks;
// run both and compare the left parts (cells left of the cut) at every later trip start.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<23)
static unsigned char t[N],u[N];
int wr[12],mv[12],nx[12];
int istrip(unsigned char*T,int h,int s){static const char*p="0001000000010001000";if(s!=5)return 0;for(int i=0;i<19;i++)if(T[h+i]!=p[i]-'0')return 0;return 1;}
int main(int c,char**v){char*m="1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---";int K=atoi(v[1]);long S=atof(v[2]);
for(int s=0;s<6;s++)for(int b=0;b<2;b++){char*p=m+s*7+b*3;int i=s*2+b;if(p[0]=='-'){nx[i]=-1;continue;}wr[i]=p[0]-'0';mv[i]=p[1]=='R'?1:-1;nx[i]=p[2]-'A';}
int h=N/2,s=0,trips=0;long k=0;
for(;;k++){if(istrip(t,h,s)&&++trips==50)break;int i=s*2+t[h];t[h]=wr[i];h+=mv[i];s=nx[i];}
int cut=h;memcpy(u,t,N);int hi=cut;while(t[hi+1]||t[hi+2]||t[hi+3]||t[hi+4]||t[hi+5]||t[hi+6])hi++; // find the end
// insert K blocks 1000 right after 0001 0^7 in u
int ins=cut+11;memmove(u+ins+4*K,u+ins,hi+8-ins);for(int j=0;j<K;j++){u[ins+4*j]=1;u[ins+4*j+1]=0;u[ins+4*j+2]=0;u[ins+4*j+3]=0;}
int h2=h,s2=s;long tr1=0,tr2=0,same=0,diff=0;
// advance each to its next trip start and compare left parts
for(long r=0;r<S;r++){
 do{int i=s*2+t[h];if(nx[i]<0){puts("HALT1");return 0;}t[h]=wr[i];h+=mv[i];s=nx[i];k++;}while(!istrip(t,h,s));
 do{int i=s2*2+u[h2];if(nx[i]<0){puts("HALT2");return 0;}u[h2]=wr[i];h2+=mv[i];s2=nx[i];}while(!istrip(u,h2,s2));
 int lo=0;while(!t[lo]&&!u[lo])lo++;
 int eq=(h==h2)&&memcmp(t+lo,u+lo,h-lo)==0; if(eq)same++;else{diff++;if(diff<3)printf("differ at trip %ld (h %d vs %d)\n",r,h-cut,h2-cut);}
}
printf("K=%d: %ld later trips compared, left parts equal %ld, different %ld; step %.3g\n",K,S,same,diff,(double)k);}
