#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// collect left-side suffixes where the LEFT dfa dies: word = cells [x-B, h-K-1], x = first dead cell; distinct words printed
static const int NS[6][2]={{1,5},{2,4},{3,-1},{4,3},{5,5},{0,1}};
static const int WR[6][2]={{1,0},{1,1},{0,1},{1,1},{1,0},{0,0}};
static const int MV[6][2]={{1,1},{1,1},{-1,1},{-1,-1},{1,1},{1,-1}};
#define N 8000000
unsigned char t[N]; int st[N]; int n0[100000],n1[100000];
#define HS (1<<22)
char *tab[HS];
int main(int c,char**v){FILE*f=fopen(v[1],"r");int n,s0;if(fscanf(f,"%d %d",&n,&s0)!=2)return 1;for(int i=0;i<n;i++)if(fscanf(f,"%d %d",&n0[i],&n1[i])!=2)return 1;
 int K=atoi(v[2]);long long T0=atoll(v[3]),T1=atoll(v[4]);int B=atoi(v[5]);long h=N/2,q=0;long valid=-1;long base=N/2-3000000;
 long long bad=0;int nw=0;
 for(long long i=0;i<T1;i++){int y=t[h];int ns=NS[q][y];if(ns<0){printf("halt\n");return 0;}t[h]=WR[q][y];if(h-1<valid)valid=h-1;h+=MV[q][y];q=ns;
  if(i<T0)continue;
  long target=h-K-1;
  if(valid<base){st[base]=n0[s0];valid=base;}
  while(valid<target){int p=st[valid];valid++;st[valid]=p<0?-1:(t[valid]?n1[p]:n0[p]);}
  if(st[target]<0){bad++; long x=target;while(st[x-1]<0)x--; char w[4096];int k=0;for(long y=x-B;y<=target&&k<4000;y++)w[k++]='0'+t[y];w[k]=0;
    unsigned long long H=1469598103934665603ULL;for(int j=0;j<k;j++)H=(H^w[j])*1099511628211ULL;unsigned s=H&(HS-1);
    while(tab[s]&&strcmp(tab[s],w))s=(s+1)&(HS-1); if(!tab[s]){tab[s]=strdup(w);nw++;puts(w);}}}
 fprintf(stderr,"bad %lld distinct %d\n",bad,nw);}
