// at left records (every >= gap steps) print tape as words: Dn for 1^(2n+1)00, else raw run lengths; group repeats
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
char out[1<<24];
int main(int c,char**v){char*m=v[1];long N=atol(v[2]);long gap=atol(v[3]);int W[6][2],M[6][2],S[6][2];
for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=m+7*i+3*b;W[i][b]=t[0]-'0';M[i][b]=t[1]=='R'?1:-1;S[i][b]=t[2]=='-'?-1:t[2]-'A';}
long L=1L<<28;unsigned char*tp=calloc(L,1);long p=L/2,lo=p,hi=p;int s=0;long last=-gap;
for(long n=0;n<N;n++){int b=tp[p];
 int ns=S[s][b];if(ns<0){printf("halt %ld\n",n);return 0;}tp[p]=W[s][b];p+=M[s][b];s=ns;
 if(p<lo)lo=p; if(p>hi){hi=p; if(n-last>=gap){last=n;
   // tokens
   static char tok[1<<20][16]; int nt=0; long i=lo+1;
   while(i<=hi){ if(tp[i]){long j=i;while(tp[j])j++; long a=j-i; if(tp[j]==0&&tp[j+1]==0&&a%2==1){sprintf(tok[nt++],"D%ld",(a-1)/2); i=j+2;} else {sprintf(tok[nt++],"1^%ld",a); i=j;}} else {long j=i;while(j<=hi&&!tp[j])j++; sprintf(tok[nt++],"0^%ld",j-i); i=j;} if(nt>=(1<<20)-1)break;}
   // group: find repeats of period 1..4
   int o=0; o+=sprintf(out+o,"%ld %c [%ld..%ld] %d tok:",n,'A'+s,lo-L/2,hi-L/2,nt);
   int k=0; while(k<nt){ int best=0,bp=0; for(int per=1;per<=4;per++){int r=1; while(k+(r+1)*per<=nt){int ok=1;for(int x=0;x<per;x++) if(strcmp(tok[k+x],tok[k+r*per+x])){ok=0;break;} if(!ok)break; r++;} if(r>=3&&r*per>best){best=r*per;bp=per;}}
     if(best){ o+=sprintf(out+o," ("); for(int x=0;x<bp;x++) o+=sprintf(out+o,"%s%s",x?" ":"",tok[k+x]); o+=sprintf(out+o,")^%d",best/bp); k+=best;} else {o+=sprintf(out+o," %s",tok[k]); k++;}
     if(o>(1<<24)-1000)break;}
   puts(out); fflush(stdout);} }
 }
}
