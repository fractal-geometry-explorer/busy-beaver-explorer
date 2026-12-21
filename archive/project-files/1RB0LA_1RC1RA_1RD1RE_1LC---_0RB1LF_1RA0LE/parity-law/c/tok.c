#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N=1<<24; unsigned char*t;
// token n-grams of the right side beyond the head cell's run; tokens: a=1, b=11, z=single 0, E=even gap, O=odd gap>=3, $=end
char seen[1<<20][12]; int ns=0; long long cnts[1<<20];
int find(const char*s){ for(int i=0;i<ns;i++) if(!strcmp(seen[i],s)) return i; strcpy(seen[ns],s); return ns++; }
int main(int c,char**v){long long T=atoll(v[1]); int K=atoi(v[2]); int side=atoi(v[3]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; char tk[100000];
 for(long long k=0;k<T;k++){int r=t[h];
  if(k%17==0){
   int n=0;
   if(side==1){ long i=h+1; while(i<=hi && t[i]==t[h]) i++; // skip head's run
     long e=hi; while(e>h&&!t[e])e--;
     while(i<=e){ int s=t[i]; long L=0; while(i<=e&&t[i]==s){L++;i++;} char ch= s? (L==1?'a':L==2?'b':'X') : (L==1?'z':(L%2==0?'E':'O')); tk[n++]=ch; if(n>99990)break;}
   } else { long i=h-1; while(i>=lo && t[i]==t[h-1]) i--; long e=lo; while(e<h&&!t[e])e++;
     while(i>=e){ int s=t[i]; long L=0; while(i>=e&&t[i]==s){L++;i--;} char ch= s? (L%2?'o':'e') : (L==1?'z':(L%2==0?'E':'O')); tk[n++]=ch; if(n>99990)break;} }
   tk[n++]='$';
   for(int j=0;j+K<=n;j++){ char g[12]; memcpy(g,tk+j,K); g[K]=0; cnts[find(g)]++; }
  }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 for(int i=0;i<ns;i++) printf("%s %lld\n",seen[i],cnts[i]);
}
