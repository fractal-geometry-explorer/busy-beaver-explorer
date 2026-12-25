// Rows REAL u^N s u^12 with a random string s of L pairs: packets are fed until the left end is used up and the sweep is over.
// usage: behind "$(python3 -c 'import sys; sys.path.insert(0,"py"); import collapse as C; print(C.cells(C.REAL))')" L SEED ROWS
// P: a sweep left at the right end in E; s: 40 ordinary returns after the first visit to the left edge; H: halt; ?: step limit
#include <bits/stdc++.h>
using namespace std;static const char*TM[]={"1RB1LA","1RC1RE","1RD0RD","1LA1RC","1RF0LE","1RA---"};
static char t[400000];const int O=200000;string REAL;
char run(const string&w,long LIM){memset(t+O-40000,0,150000);int n=w.size();for(int i=0;i<n;i++)t[O+i]=w[i]-'0';memcpy(t+O+n,"\1\0\0\0\1\1\1\1\1\0",10);
 int p=O+n,q=4,end=O+n+10;int vis=0,aft=0;for(long s=0;s<LIM;s++){if(p<O-0)vis=1;if(p>=end){if(q!=3)return vis?'P':'p';if(vis&&++aft>40)return 's';if(end>O+100000)return '.';memcpy(t+end,"\1\0\0\0\1\1\1\1\1\0",10);p=end;end+=10;q=4;}if(p<O-39000)return '?';const char*r=TM[q]+3*t[p];if(r[0]=='-')return 'H';t[p]=r[0]-'0';p+=r[1]=='R'?1:-1;q=r[2]-'A';}return '?';}
string rep(int n){string x;while(n--)x+="101011";return x;}
int main(int c,char**v){REAL=v[1];
 int L=atoi(v[2]);mt19937 g(atoi(v[3]));int K=atoi(v[4]);map<char,long>pc;vector<string>ex;clock_t t0=clock();int tot=0;
 for(;tot<K&&clock()-t0<45*CLOCKS_PER_SEC;tot++){string s;for(int i=0;i<L;i++){s+='1';s+='0'+(g()>>9&1);}int N=9+g()%60;char r=run(REAL+rep(N)+s+rep(12),20000000);pc[r]++;if(r=='H')ex.push_back(to_string(N)+" "+s);}
 printf("random separators of %d pairs, %d rows:",L,tot);for(auto&x:pc)printf(" %c:%ld",x.first,x.second);puts("");for(int i=0;i<(int)ex.size()&&i<4;i++)puts(ex[i].c_str());}
