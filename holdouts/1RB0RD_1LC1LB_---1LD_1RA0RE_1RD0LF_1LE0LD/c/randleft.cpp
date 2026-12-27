/* randleft SEED GAPS MAXGAP STEPS SECONDS: random left tapes (GAPS gaps of 1..MAXGAP), head in D at the right end; counts halts. */
#include <bits/stdc++.h>
using namespace std;const char*M="1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";
int main(int c,char**v){int seed=atoi(v[1]);int G=atoi(v[2]),X=atoi(v[3]);long S=atof(v[4]);double sec=atof(v[5]);mt19937 r(seed);int nx[12],wr[12],mv[12];for(int i=0;i<12;i++){const char*p=M+i/2*7+i%2*3;if(p[0]=='-'){nx[i]=-1;continue;}wr[i]=p[0]-'0';mv[i]=p[1]=='R'?1:-1;nx[i]=p[2]-'A';}
 const int N=1<<17;static unsigned char t[N];long tot=0,H=0,HT=0;auto t0=clock();
 while((double)(clock()-t0)/CLOCKS_PER_SEC<sec){memset(t,0,N);int n=G;int q=N/2-1,val=r()&1;string nm;bool even=r()&1;for(int i=0;i<n;i++){int g=1+r()%X;for(int j=0;j<g;j++){t[q--]=val;val^=1;}val^=1;nm+=to_string(g)+(val?"o ":"z ");}
  int p=N/2,s=3;long k,first=0;int lo=q;tot++;for(k=0;k<S;k++){int i=s*2+t[p];if(nx[i]<0){H++;HT+=k;if(H<=6)printf("HALT %ld at %d (list spans %d): %s\n",k,p-N/2,N/2-q,nm.c_str());break;}t[p]=wr[i];p+=mv[i];s=nx[i];if(p<5||p>N-9)break;}}
 printf("G%d X%d S%ld: trials %ld halts %ld\n",G,X,S,tot,H);}
