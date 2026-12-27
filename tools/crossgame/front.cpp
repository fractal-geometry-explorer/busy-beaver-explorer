// front M STEPS : at every edge visit, how many cells from the edge agree with the 23-cell lattice; checks the 87-round schedule.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
int W[6][2],D[6][2],N[6][2];
int main(int c,char**v){const char*m=v[1];for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=m+s*7+b*3;if(t[0]=='-'){N[s][b]=-1;continue;}W[s][b]=t[0]-'0';D[s][b]=t[1]=='R'?1:-1;N[s][b]=t[2]-'A';}
 double S=atof(v[2]);const long L=1<<24;std::vector<char> T(L);long p=L/2,lo=p,hi=p;int s=0;std::string P="1";for(int i=0;i<3000;i++)P+="10111011010111011101100";std::vector<long> F{0};
 for(double k=0;k<S;k++){if(p<lo){if(s==4){long n=0;while(p+1+n<=hi&&T[p+1+n]+'0'==P[n])n++;F.push_back(n);}lo=p;}if(p>hi)hi=p;int b=T[p];if(N[s][b]<0){puts("halt");return 1;}T[p]=W[s][b];p+=D[s][b];s=N[s][b];}
 long last=0,R=F.size()-1;for(long r=1;r+87<=R;r++)if(F[r+87]!=F[r]+23)last=r;long mn=1e9;for(long r=61;r<=R;r++)if(F[r]<mn)mn=F[r];
 printf("rounds %ld, tape %ld cells; F(r+87)=F(r)+23 holds for all r from %ld to %ld; smallest agreement from round 61: %ld, last %ld\n",R,hi-lo,last+1,R-87,mn,F[R]);}
