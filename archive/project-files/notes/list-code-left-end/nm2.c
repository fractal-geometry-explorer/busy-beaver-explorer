#include <stdio.h>
#include <stdlib.h>
// for each near miss (RS on 0, then 0 1 0): print the last RS-event (RS on 0 with 1 left) before it: its local pattern & distance
int NS[6][2],WR[6][2],MV[6][2];
typedef struct{long long cnt;char s[200];} E;
#include <string.h>
E tab[4000];int nt=0;
void loc(unsigned char*t,long long h,char*b){ // tail len, then 6 runs right
  int tl=0;while(t[h-1-tl])tl++; int n=sprintf(b,"t%d >",tl); long long y=h;
  // also mark if the run left of tail separator is blank-run (left end): count of runs to the left limited
  for(int k=0;k<5;k++){int c=t[y];long long z=y;while(t[z]==c&&z-y<100)z++;n+=sprintf(b+n," %c%lld",c?'1':'0',z-y);y=z;}
}
int main(int c,char**v){const char*s=v[1];long long N=atoll(v[2]);int RS=v[3][0]-'A';
for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
int SZ=1<<25;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0;char prev[200]="none",cur[300];long long prevp=0;
for(long long i=0;i<N;i++){
 if(q==RS && t[h]==0 && t[h-1]==1){
   if(t[h+1]==0&&t[h+2]==1&&t[h+3]==0){
     char key[400]; sprintf(key,"%s  d=%lld  NOW ",prev,h-prevp); loc(t,h,cur); strcat(key,cur);
     int f=-1; for(int j=0;j<nt;j++) if(!strcmp(tab[j].s,key)){f=j;break;}
     if(f<0&&nt<4000){f=nt++;strcpy(tab[f].s,key);tab[f].cnt=0;} if(f>=0)tab[f].cnt++;
   }
   loc(t,h,prev); prevp=h;
 }
 int y=t[h];int ns=NS[q][y];if(ns<0){printf("HALT %lld\n",i);break;}t[h]=WR[q][y];h+=MV[q][y];q=ns;if(h<lo)lo=h;if(h>hi)hi=h;}
for(int j=0;j<nt;j++) if(tab[j].cnt>=1) printf("%lld %s\n",tab[j].cnt,tab[j].s);
}
