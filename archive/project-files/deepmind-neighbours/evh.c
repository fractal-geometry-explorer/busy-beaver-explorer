#include <stdio.h>
#include <stdlib.h>
// evh MACHINE STEPS SLOT START: at each use of SLOT print step, pos, hash of tape (lo..hi trimmed)
int main(int c,char**v){const char*m=v[1];long N=atol(v[2]);int sl=(v[3][0]-'A')*2+(v[3][1]-'0');int st=v[4][0]-'A';
 int W[12],Mv[12],Nx[12];for(int i=0;i<12;i++){const char*t=m+(i/2)*7+(i%2)*3;if(t[0]=='-'){Nx[i]=-1;continue;}W[i]=t[0]-'0';Mv[i]=t[1]=='R'?1:-1;Nx[i]=t[2]-'A';}
 long L=1<<24;unsigned char*tp=calloc(L,1);long p=L/2,lo=p,hi=p;int q=st;long s;
 for(s=0;s<N;s++){int i=q*2+tp[p];if(Nx[i]<0){printf("HALT at %ld\n",s);break;}
  if(i==sl){long a=lo,b=hi;while(a<b&&!tp[a])a++;while(b>a&&!tp[b])b--;unsigned long h=1469598103934665603UL;for(long k=a;k<=b;k++)h=(h^tp[k])*1099511628211UL;printf("%ld %ld %ld %lx\n",s,p-a,b-a,h);}
  tp[p]=W[i];p+=Mv[i];q=Nx[i];if(p<lo)lo=p;if(p>hi)hi=p;}
}
