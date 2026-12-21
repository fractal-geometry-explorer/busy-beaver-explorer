// rounds between consecutive D-turns (D reads 0): touched region and tokens before/after
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N=1<<24; unsigned char*t,*snap;
long snaplo,snaphi;
void rle(unsigned char*a,long l,long r,long h,char*out){ // runs of a[l..r], marking head
  int p=0; long i=l; while(i<=r){ int s=a[i]; long j=i; while(j<=r&&a[j]==s) j++; long L=j-i;
    if(h>=i&&h<j) p+=sprintf(out+p,"%s%d^%ld@%ld ",s?"":"",s,L,h-i); else p+=sprintf(out+p,"%d^%ld ",s,L); i=j;} out[p]=0; }
int main(int c,char**v){long long T=atoll(v[1]); long long show=atoll(v[2]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); snap=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long mn=h,mx=h; long h0=-1; long long nr=0;
 char b1[100000],b2[100000];
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==3&&r==0){
    if(h0>=0 && nr<show){ // region: extend to full runs touching [mn-1,mx+1]
      long l=mn-1, rr=mx+1;
      // extend to run boundaries in the snapshot and in current
      while(l>snaplo && (snap[l-1]==snap[l]) ) l--; while(l>snaplo && t[l-1]==t[l] ) l--; 
      while(rr<snaphi && (snap[rr+1]==snap[rr])) rr++; while(rr<hi && t[rr+1]==t[rr]) rr++;
      rle(snap,l,rr,h0,b1); rle(t,l,rr,h,b2); printf("%s => %s\n",b1,b2); }
    nr++;
    memcpy(snap+lo-2,t+lo-2,hi-lo+5); snaplo=lo; snaphi=hi; h0=h; mn=h; mx=h;
  }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h; if(h<mn)mn=h; if(h>mx)mx=h;
 }
}
