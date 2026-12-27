// token rules; stdin lines: token string nearest-first (left stack; R empty, mode R). prints next landmark: R empty, L = (01)^4 1...
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 4000000
static signed char L[N],R[N];static long l,r;static char buf[N];
#define l0(i) (l>i?L[l-1-i]:-1)
#define r0(i) (r>i?R[r-1-i]:-1)
#define PL(x) L[l++]=x
#define PR(x) R[r++]=x
static void out(long st){ long i=l-1; printf("%ld ",st); int pc=0;long n=0;
 #define EM(c) {if(c==pc)n++;else{if(pc)printf("%c%ld ",pc,n);pc=c;n=1;}}
 int first=1;
 while(i>=0){ if(first){i-=8;first=0;continue;}
  if(L[i]==1&&i>=1&&L[i-1]==0){ if(i>=2&&L[i-2]==2){EM('A');i-=3;}else{EM('B');i-=2;} }
  else if(L[i]==1){EM('x');i--;} else if(L[i]==0){EM('z');i--;} else {EM('t');i--;} }
 if(pc)printf("%c%ld",pc,n); printf("\n"); }
int main(int c,char**v){ long max=c>1?atol(v[1]):2000000000; int many=c>2?atoi(v[2]):1;
 while(fgets(buf,N,stdin)){ l=r=0;long n=strcspn(buf,"\n");for(long i=n-1;i>=0;i--)L[l++]=buf[i]-'0'; int m='R';long t=0;int left=many;
  for(;t<max;t++){
   if(m=='R'&&!r&&t&&l>9){ int ok=1;for(int i=0;i<4&&ok;i++)ok=L[l-1-2*i]==0&&L[l-2-2*i]==1; if(ok&&L[l-9]==1){out(t);if(!--left)break;} }
   int a,b,d;
   if(m=='R'){a=r0(0);b=r0(1);
    if(a<0){PR(1);PR(1);m='B';}
    else if(a==0){ if(l0(0)!=0)goto st; if(b==1){r-=2;l--;PL(2);PL(0);}else if(b==0&&r0(2)==1){r-=3;PR(2);l--;PL(1);m='B';}else goto st;}
    else if(a==1){ if(b<0){r--;PL(0);m='B';}else if(b>2)goto st;else{r-=2;PR(b+1);PL(0);m='B';}}
    else if(a==2){r--;PL(1);PL(0);}
    else if(a==3){ if(b>2)goto st; if(b<0)r--;else{r-=2;PR(b+1);}PL(1);PL(0);m='A';}
    else {r--;PR(0);PR(1);PR(1);m='B';} }
   else if(m=='A'){a=l0(0);
    if(a==0)m='R'; else if(r0(0)!=2)goto st;
    else if(a<0){r--;PR(1);PR(1);PL(0);m='R';}
    else if(a==2){l--;r--;PR(1);PR(1);PR(1);m='B';}
    else if(a==1){b=l0(1);
     if(b==0){d=l0(2);r--;if(d<0){l-=2;PR(1);PR(0);PR(0);PR(1);PL(0);m='R';}else if(d==1){l-=3;PR(1);PR(0);PR(0);PR(1);PR(1);m='B';}else if(d==2){l-=3;PR(1);PR(0);PR(0);PR(1);PL(1);PL(0);m='R';}else goto st;}
     else if(b==1){l-=2;r--;PR(1);PR(0);PR(1);PR(1);m='B';}
     else if(b==2){l-=2;r--;PR(1);PR(0);PR(1);PL(1);PL(0);m='R';}else goto st;} else goto st;}
   else {a=l0(0);
    if(a==0){b=r0(0);if(b<0)l--;else if(b>=1&&b<=3){l--;R[r-1]++;}else goto st;m='A';}
    else if(a==1){b=l0(1);
     if(b==0){d=l0(2);if(d<0){l-=2;PR(0);PR(1);PL(0);m='R';}else if(d==1){l-=3;PR(0);PR(1);PR(1);}else if(d==2){l-=3;PR(0);PR(1);PL(1);PL(0);m='R';}else goto st;}
     else if(b==1){l-=2;PR(1);PR(1);}
     else if(b==2){l-=2;PR(1);PL(1);PL(0);m='R';}else goto st;}
    else if(a==2){printf("%ld HALT L=%ld R=%ld\n",t,l,r);goto next;} else goto st;}
   continue; st: printf("%ld STUCK %c l %d %d %d r %d %d %d\n",t,m,l0(0),l0(1),l0(2),r0(0),r0(1),r0(2));goto next; }
  if(t>=max)printf("%ld TIMEOUT\n",t);
  next: fflush(stdout); } }
