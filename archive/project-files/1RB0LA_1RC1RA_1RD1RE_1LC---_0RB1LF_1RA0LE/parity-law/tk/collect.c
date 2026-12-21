// collect token k-grams of both side streams. usage: collect STEPS K T FARSTRIDE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N=1<<25; unsigned char*t;
int K,T;
#define HS (1<<22)
char *keys[HS]; long long cnt[HS];
unsigned long hsh(const char*s){unsigned long h=1469598103934665603UL; while(*s){h^=(unsigned char)*s++; h*=1099511628211UL;} return h;}
void add(const char*s){ unsigned long h=hsh(s)&(HS-1); while(keys[h]&&strcmp(keys[h],s)) h=(h+1)&(HS-1); if(!keys[h]) keys[h]=strdup(s); cnt[h]++; }
char tokc(int s,long L){ if(s){ if(L<T) return 'a'+L-1; return L%2?'Y':'X'; } else { if(L<T) return '0'+L; return L%2?'O':'E'; } }
char tk[1<<20]; int nt;
// build tokens of a side from far to near: side 0 left stream (h-1 downwards), side 1 right stream (h upwards)
long lo,hi,h;
void build(int side){
  nt=0; tk[nt++]='$';
  if(side==0){ long e=lo; while(e<h && !t[e]) e++; long i=e; // far to near: from e up to h-1
    while(i<=h-1){ int s=t[i]; long L=0; while(i<=h-1&&t[i]==s){L++;i++;} tk[nt++]=tokc(s,L);} }
  else { long e=hi; while(e>h&&!t[e]) e--; long i=e; while(i>=h){ int s=t[i]; long L=0; while(i>=h&&t[i]==s){L++;i--;} tk[nt++]=tokc(s,L);} }
  // last token is the open run (may be partial). if the whole side is blank, nt=1
}
int main(int c,char**v){long long Tt=atoll(v[1]); K=atoi(v[2]); T=atoi(v[3]); long long FS=atoll(v[4]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); h=N/2;lo=h;hi=h; int st=0; char g[64];
 for(long long k=0;k<Tt;k++){int r=t[h];
  for(int side=0;side<2;side++){
    int full = (k%FS==0);
    // near: k-gram ending at the token adjacent to open run. cheap approach: build only near part when not full
    if(!full){ // build last K+1 tokens only
      nt=0; long i; char tmp[64]; int m=0;
      if(side==0){ long e=lo; while(e<h&&!t[e])e++; i=h-1; while(i>=e && m<K+1){ int s=t[i]; long L=0; while(i>=e&&t[i]==s){L++;i--;} tmp[m++]=tokc(s,L);} if(m<K+1) tmp[m++]='$'; }
      else { long e=hi; while(e>h&&!t[e])e--; i=h; while(i<=e && m<K+1){ int s=t[i]; long L=0; while(i<=e&&t[i]==s){L++;i++;} tmp[m++]=tokc(s,L);} if(m<K+1) tmp[m++]='$'; }
      // tmp is near-to-far: tmp[0] open run. pad
      while(m<K+1) tmp[m++]='$';
      // near gram = tokens tmp[K]..tmp[1] far->near
      int gi=0; g[gi++]=side?'R':'L'; g[gi++]='n'; g[gi++]=' '; for(int j=K;j>=1;j--) g[gi++]=tmp[j]; g[gi++]=' '; g[gi++]='+'; g[gi++]=tmp[0]; g[gi]=0; add(g);
    } else {
      build(side);
      // pad front with K-1 extra '$'
      char *full_t = malloc(nt+K+2); int q=0; for(int j=0;j<K-1;j++) full_t[q++]='$'; memcpy(full_t+q,tk,nt); q+=nt;
      // tokens indexes: last is open run (q-1). far grams end at index <= q-3, near gram ends at q-2
      for(int end=K-1; end<=q-2; end++){ int gi=0; g[gi++]=side?'R':'L'; g[gi++]= end==q-2?'n':'f'; g[gi++]=' '; for(int j=end-K+1;j<=end;j++) g[gi++]=full_t[j]; g[gi]=0;
        if(end==q-2){ g[gi++]=' '; g[gi++]='+'; g[gi++]=full_t[q-1]; g[gi]=0; } add(g); }
      free(full_t);
    }
  }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 for(long i=0;i<HS;i++) if(keys[i]) printf("%s %lld\n",keys[i],cnt[i]);
}
