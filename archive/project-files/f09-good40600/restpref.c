// record the prefix (runs between r0 and the first run >= G) each time the head arrives from the right at the
// first cell of that guard run (i.e. steps left onto the guard's first cell), cell simulator, table of 32883.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{1,0},{0,0},{1,1},{1,0},{1,-1}};
int D[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{1,-1},{-1,0}};
int Q[6][2]={{1,0},{2,4},{3,1},{0,5},{0,5},{2,-1}};
#define N 80000000
unsigned char t[N];
long lo,hi,p0,e0,gs; int G;
typedef struct {char key[160]; long cnt; long long first;} E;
#define TB 100000
E tab[TB]; int ne=0;
void add(char*k,long long s){ for(int i=0;i<ne;i++) if(!strcmp(tab[i].key,k)){tab[i].cnt++;return;} if(ne<TB){strcpy(tab[ne].key,k);tab[ne].cnt=1;tab[ne].first=s;ne++;} }
void rescan(){ p0=lo; while(p0<hi && !t[p0]) p0++; e0=p0; while(e0+1<=hi && t[e0+1]!=t[e0]) e0++; }
void scang(){ long i=e0+1; gs=-1; int k=0; while(i<=hi && k<20){ long j=i; while(j+1<=hi && t[j+1]!=t[j]) j++; if(j-i+1>=G){gs=i;return;} i=j+1;k++;} }
int main(int argc,char**argv){
  long long steps=atoll(argv[1]); int q=atoi(argv[2]); G=atoi(argv[3]);
  long h=N/2; lo=hi=h; rescan(); scang(); int dirty=0;
  for(long long s=0;s<steps;s++){
    int b=t[h]; if(Q[q][b]<0){printf("HALT %lld\n",s);break;}
    t[h]=W[q][b]; int d=D[q][b]; q=Q[q][b]; long ho=h; h+=d; if(h<lo)lo=h; if(h>hi)hi=h;
    if(d<0 && gs>=0 && !dirty && h==gs+3 && ho==gs+4){
      char key[160]; int n=0; long r0=e0-p0+1;
      n+=sprintf(key+n,"%c r0%s%ld |",'A'+q, r0>=G?"=L":"=", r0>=G? r0%4 : r0);
      long i=e0+1; while(i<gs){ long j=i; while(j+1<gs && t[j+1]!=t[j]) j++; n+=sprintf(key+n," %ld",j-i+1); i=j+1; }
      long j=gs; while(j+1<=hi && t[j+1]!=t[j]) j++;
      n+=sprintf(key+n," | L%ld",(j-gs+1)%4);
      add(key,s);
    }
    if(gs<0){ rescan(); scang(); dirty=(gs<0 || h<=gs+3); continue; }
    if(h<=gs+3) dirty=1;
    else if(dirty){ rescan(); scang(); dirty=0; }
  }
  for(int i=0;i<ne;i++) printf("%ld %lld %s\n",tab[i].cnt,tab[i].first,tab[i].key);
}
