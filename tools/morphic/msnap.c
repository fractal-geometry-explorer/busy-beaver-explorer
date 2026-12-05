// msnap MACHINE MAXSTEPS LMAX : simulate from blank; at every record event (head enters a never-visited cell)
// print "step state side tape" where tape = visited span with outer blanks stripped. Stops at LMAX span or MAXSTEPS.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c,char**v){char*m=v[1]; long long MAX=atoll(v[2]); long long LM=atoll(v[3]);
 int T[8][2][3],H[8][2];int q=0;char*p=m;
 while(*p){for(int b=0;b<2;b++){if(p[0]=='-'){H[q][b]=1;}else{H[q][b]=0;T[q][b][0]=p[0]-'0';T[q][b][1]=p[1]=='R'?1:-1;T[q][b][2]=p[2]-'A';}p+=3;}q++;if(*p=='_')p++;}
 long long S=4*LM+16; unsigned char*t=calloc(S,1); long long pos=S/2,lo=S/2,hi=S/2; q=0; long long n=0;
 char*buf=malloc(S+2);
 while(n<MAX){int b=t[pos]; if(H[q][b]){printf("HALT %lld\n",n+1);return 0;}
  t[pos]=T[q][b][0]; pos+=T[q][b][1]; q=T[q][b][2]; n++;
  int side=-1; if(pos<lo){lo=pos;side=0;} else if(pos>hi){hi=pos;side=1;}
  if(side>=0){ if(hi-lo+1>LM){printf("LMAX %lld\n",n);return 0;}
    long long a=lo,z=hi; while(a<=z&&!t[a])a++; while(z>=a&&!t[z])z--;
    int k=0; for(long long i=a;i<=z;i++) buf[k++]='0'+t[i]; buf[k]=0;
    printf("%lld %c %c %lld %s\n",n,'A'+q,side?'R':'L',(side?pos-a:a-pos),buf);}
 }
 printf("MAXSTEPS %lld\n",n); return 0;}
