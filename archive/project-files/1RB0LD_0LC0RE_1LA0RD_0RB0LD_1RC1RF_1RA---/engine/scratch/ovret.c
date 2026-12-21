// ovret.c FILE BSFILE i0 i1: for each preov line i (i>=1) with engine B = settled B of line i-1: run until the head first comes
// back to B from the left after the left end moved; print the return state, left-end cells before/after, and the first 12 excursions at B after that.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 200000
#define OFF 80000
unsigned char tp[SZ];
static char s[100000], tstr[5000];
int Bs[3000];
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); FILE*g=fopen(argv[2],"r"); int i0=atoi(argv[3]),i1=atoi(argv[4]);
  int a,b; for(int k=0;k<3000;k++)Bs[k]=-99999; while(fscanf(g,"%d %d",&a,&b)==2) Bs[a]=b;
  char T[4],st[4]; int lo,pos; long long e1;
  for(int li=0; fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)==7; li++){
    if(li<i0||li<1)continue; if(li>=i1)break;
    if(Bs[li-1]==-99999||Bs[li-1]==-80001){printf("%d no-engine\n",li);continue;}
    memset(tp,0,sizeof tp);
    int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
    int q=st[0]-'A'; int p=OFF+pos; int mn=OFF+lo; int B=OFF+Bs[li-1];
    char endb[8],enda[8]; for(int k=0;k<6;k++)endb[k]='0'+tp[OFF+lo+k]; endb[6]=0;
    int ov=0; long long t=0; int retst=-1; int printed=0;
    printf("%d e%d B=%d pos-B=%d endbefore=%s",li,(int)strlen(tstr)-1,B-OFF,p-B,endb);
    int side=0,ent=0,ext=0;
    for(t=0;t<3000000;t++){
      int c=tp[p]; if(q==5&&c){printf(" HALT");break;}
      if(q==2&&c==0&&tp[p+1]&&tp[p+2]&&tp[p-1]&&!tp[p-2]&&tp[p-3]) { if(printed<14){printf(" LP2@%+d",p-B);} }
      tp[p]=W[q][c]; int np=p+M[q][c]; int nq=N[q][c];
      if(np<mn){mn=np;ov=1;}
      if(ov && retst<0 && p==B-1 && np==B){ retst=nq; for(int k=0;k<6;k++)enda[k]='0'+tp[mn+k]; enda[6]=0; printf(" ret=%c endafter=%s lo=%d |",'A'+nq,enda,mn-OFF); }
      else if(retst>=0 && printed<14){
        if(side==0){ if(np<B){side=-1;ent=nq;ext=np;} else if(np>B){side=1;ent=nq;ext=np;} }
        else { if(side<0&&np<ext)ext=np; if(side>0&&np>ext)ext=np;
          if(np==B){ printf(" %c%c%c%d",side<0?'L':'R','A'+ent,'A'+nq,abs(ext-B)); printed++; side=0; } }
      }
      p=np;q=nq;
      if(printed>=14)break;
    }
    printf("\n");
  }
}
