// snap M r1 r2 ... : tape at the given edge visits
#include <bits/stdc++.h>
using namespace std;int W[6][2],D[6][2],N[6][2];
int main(int c,char**v){const char*m=v[1];for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=m+s*7+b*3;if(t[0]=='-'){N[s][b]=-1;continue;}W[s][b]=t[0]-'0';D[s][b]=t[1]=='R'?1:-1;N[s][b]=t[2]-'A';}
 set<long> R;for(int i=2;i<c;i++)R.insert(atol(v[i]));const long L=1<<22;vector<char> T(L);long p=L/2,lo=p,hi=p,ep=0;int s=0;for(double st=0;;st++){if(p<lo){lo=p;if(s==4){ep++;if(R.count(ep)){string t;for(long i=p+1;i<=hi;i++)t+=char('0'+T[i]);printf("%ld %.0f %s\n",ep,st,t.c_str());fflush(stdout);if(ep>=*R.rbegin())return 0;}}}hi=max(hi,p);int b=T[p];T[p]=W[s][b];p+=D[s][b];s=N[s][b];}}
