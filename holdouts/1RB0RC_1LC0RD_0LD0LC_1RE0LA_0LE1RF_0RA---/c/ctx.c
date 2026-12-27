// Bounce contexts of 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---.  At each sample point (D reading 1, no 1 to its
// left) skip the blocks 1000 and the walls 10011 that the sweep crosses, as the right pass of lean/Sweep.lean does, and
// print the next K cells ('.' = blank tape from there on), with P if a block was crossed last and M if a wall was.
// usage: ctx STEPS K
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<25)
static unsigned char t[N];
int W[6][2]={{1,0},{1,0},{0,0},{1,0},{0,1},{0,0}};
int M[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{-1,1},{1,0}};
int S[6][2]={{1,2},{2,3},{3,2},{4,0},{4,5},{0,-1}};
typedef struct {char w[48]; long n; long long first; int g0; int lastgap;} CT;
CT ct[2000]; int nc=0;
int isblk(long i){return t[i]==1&&t[i+1]==0&&t[i+2]==0&&t[i+3]==0;}
int main(int argc,char**argv){
  long long maxs=atoll(argv[1]); int K=atoi(argv[2]);
  long h=N/2, hi=h; int s=0; long ol=0; long long st=0;
  while(st<maxs){
    int r=t[h];
    if(s==3 && r==1 && ol==0){
      long i=h; int g0=0, carried=0, lastgap=0;
      while(isblk(i)){i+=4;g0++;}
      lastgap=g0;
      // carry: "10011" then blocks
      while(t[i]==1&&t[i+1]==0&&t[i+2]==0&&t[i+3]==1&&t[i+4]==1){ i+=5; carried++; lastgap=0; while(isblk(i)){i+=4;lastgap++;} }
      long e=hi; while(e>h && !t[e]) e--;
      char w[40]; int L=0;
      for(long j=i;j<i+K;j++){ w[L++]= j>e+0 ? '.' : '0'+t[j]; }
      w[L]=0;
      // trim trailing dots to one
      char *d=strchr(w,'.'); if(d){d[1]=0;}
      char key[48]; sprintf(key,"%c %s", g0==0?'^': (lastgap>0?'P':'M'), w);
      int k; for(k=0;k<nc;k++) if(!strcmp(ct[k].w,key)) break;
      if(k==nc && nc<2000){ strcpy(ct[nc].w,key); ct[nc].n=0; ct[nc].first=st; ct[nc].g0=g0; ct[nc].lastgap=lastgap; nc++; }
      if(k<2000){ ct[k].n++; if(lastgap<ct[k].lastgap) ct[k].lastgap=lastgap; }
    }
    int w=W[s][r], m=M[s][r], n2=S[s][r];
    if(n2<0){ printf("HALT at %lld\n",st); return 0;}
    t[h]=w;
    if(m>0){ if(t[h]) ol++; h++; } else { h--; if(t[h]) ol--; }
    if(h>hi) hi=h;
    if(h<2||h>N-30){printf("tape\n");return 1;}
    s=n2; st++;
  }
  printf("steps %lld contexts %d\n",st,nc);
  for(int k=0;k<nc;k++) printf("%10ld  %-24s first %lld  min-left-gap %d\n",ct[k].n,ct[k].w,ct[k].first,ct[k].lastgap);
}
