// direct cell-by-cell cascade: steps inside the first N cells at the moment the p-th letter leaves them; guesses to file gg
#include <bits/stdc++.h>
using namespace std;int main(int c,char**v){ifstream f(v[1]);string t,w;while(f>>t){w+=t[0]=='X'?"CACE":string(1,toupper(t[0]));}
 int N=1<<atoi(v[2]);vector<char> s(2,0);long st=0,p=0,e=0;ofstream gg("gg"),ev("ev");struct F{int i;string q;size_t k;};
 long li=0;for(char a0:w){li++;vector<F> S;auto enter=[&](int i,char x){if(i==N){p++;ev<<p<<" "<<st<<" "<<li<<"\n";}
   while((int)s.size()<i+2)s.push_back(0);char&z=s[i];string q;
   if(!z){q=x=='C'?"A":x=='D'?"CAC":"";if(x=='A'||x=='D'||x=='E')z=1;}
   else if(x=='A')q="AC";else if(x=='C')q="D",z=0;else if(x=='E')q="FC";else if(x=='D'){if(s[i+1])q="EC";else q="E",z=0;if(i==N-1){if(s[i+1])gg<<e<<" ";e++;}}else{puts("halt");exit(0);}
   S.push_back({i,q,0});};
  enter(0,a0);while(S.size()){F&f=S.back();if(f.i<N)st++;if(f.k<f.q.size()){int i=f.i;char x=f.q[f.k++];enter(i+1,x);}else S.pop_back();}}
 printf("%ld letters out\n",p);}
