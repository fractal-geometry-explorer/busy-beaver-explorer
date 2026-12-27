/* anyleft N: head in D at the right end, blank to the right, left tape unknown.  Branches each time an unknown cell is read; reports any halt with at most N cells read. */
// D at the right end (blank to the right), left tape unknown: branch when an unknown cell is read. any halt with <=N cells revealed?
#include <bits/stdc++.h>
using namespace std;const char*M="1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";int nx[12],wr[12],mv[12];const int O=2000;long nodes=0,halts=0,lim;int N;
struct St{unsigned char t[4200];};
void rec(vector<char> t,int p,int s,int lo,string rev,long k){while(1){if(p<lo){if((int)rev.size()>=N)return;nodes++;for(int x=0;x<2;x++){auto u=t;u[p]=x;string r2=rev+(char)('0'+x);/* continue */ rec(u,p,s,p,r2,k);}return;}
 int i=s*2+t[p];if(nx[i]<0){if(++halts<=15)printf("HALT step %ld reads (from the head outward) %s\n",k,rev.c_str());return;}t[p]=wr[i];p+=mv[i];s=nx[i];if(++k>3000000||p>4100){puts("long");return;}}}
int main(int c,char**v){N=atoi(v[1]);for(int i=0;i<12;i++){const char*p=M+i/2*7+i%2*3;if(p[0]=='-'){nx[i]=-1;continue;}wr[i]=p[0]-'0';mv[i]=p[1]=='R'?1:-1;nx[i]=p[2]-'A';}
 vector<char> t(4200,0);rec(t,O,3,O,"",0);printf("N %d nodes %ld halts %ld\n",N,nodes,halts);}
