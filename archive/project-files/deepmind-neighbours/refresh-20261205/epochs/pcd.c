// find Pc-shaped configs: 0inf 1^R 0 [base D2] [digits w1..wk] [d0] 0 1 C> 0inf
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c,char**v){const char*t=v[1];long N=atol(v[2]);long W=1L<<30;unsigned char*tp=calloc(W,1);long p=W/2,lo=p,hi=p;int s=0;long ones=0;
 int wr[6][2],mv[6][2],nx[6][2];
 for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*x=t+q*7+b*3;if(x[0]=='-'){nx[q][b]=-1;continue;}wr[q][b]=x[0]-'0';mv[q][b]=x[1]=='R'?1:-1;nx[q][b]=x[2]-'A';}
 const char*names[]={"m","0","1","2","3"};
 for(long i=0;i<N;i++){int b=tp[p];
  if(s==2&&b==0&&tp[p-1]==1&&tp[p-2]==0){
    // right side blank?
    int ok=1; for(long k=p;k<=hi;k++) if(tp[k]){ok=0;break;}
    if(ok){ long q=p-3; int dg[4096]; int n=0; long onesin=1;
      while(1){ long a=0,bb=0; long q0=q; while(tp[q]==1){a++;q--;} if(a==0||tp[q]!=0)break; q--; while(tp[q]==1){bb++;q--;} if(bb==0||tp[q]!=0){q=q0;break;} q--;
        // outward reading: first run read is b-part? outward from head we read Rl d from its first element: Rl=1^a 0 1^b 0 read outward gives 1^a then 0 then 1^b then 0
        int d=-1; if(a==3&&bb==2)d=0; else if(a==2&&bb==2)d=1; else if(a==3&&bb==3)d=2; else if(a==2&&bb==3)d=3; else if(a==3&&bb==4)d=4; if(d<0){q=q0;break;}
        dg[n++]=d; onesin+=a+bb; if(n>=4096)break; }
      // q now at the extra base [0]? after last block we consumed its trailing 0; base has [0] then 1^R
      if(n>=2 && dg[n-1]==3 && tp[q]==0){ long R=0; long r=q-1; while(tp[r]==1){R++;r--;}
        static int lastn=-1; if(R>0 && n!=lastn){ lastn=n; printf("debris %ld ",ones-onesin-R); printf("step %ld R %ld digits(head-outward d0,wk..w1,base) ",i,R); for(int k=0;k<n;k++)printf("%s",names[dg[k]]); printf(" n=%d\n",n); fflush(stdout);} } } }
  if(nx[s][b]<0){printf("HALT %ld\n",i);return 0;}
  ones+= wr[s][b]-b; tp[p]=wr[s][b];p+=mv[s][b];s=nx[s][b];if(p<lo)lo=p;if(p>hi)hi=p;if(p<2||p>W-2){printf("edge %ld\n",i);return 0;}}
 printf("done\n");}
