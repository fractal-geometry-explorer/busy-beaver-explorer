// plaincheck MACHINE MAXSTEPS < tapes (runjump mode 2): checks that a plain cell-by-cell run passes through each tape in order.
// Tapes are compared by a hash modulo 2^61-1.
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <iostream>
typedef unsigned long u;typedef unsigned __int128 uu; static const u P=(1UL<<61)-1; static u mul(u a,u b){uu x=(uu)a*b;u r=(u)(x&P)+(u)(x>>61);return r>=P?r-P:r;} static u pw(u a,u e){u r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;}
int main(int ac,char**av){ const char*T=av[1]; double maxs=atof(av[2]); int W[6][2],D[6][2],N[6][2]; for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*x=T+q*7+b*3;W[q][b]=x[0]=='1';D[q][b]=x[1]=='R'?1:-1;N[q][b]=x[0]=='-'?-1:x[2]-'A';}
 const u B=123456789123457UL,I=pw(B,P-2); size_t S=1UL<<24; std::vector<unsigned char> t(S,0); long p=S/2; int q=0; // K = sum of cell(p+j) B^j, relative to the head
 u K=0; double n=0; std::string l; long ok=0;
 while(std::getline(std::cin,l)){ size_t c=l.find_first_of("[]"); if(c==std::string::npos)break; int tq=l[c+1]-'A'; long h=l[c]=='['?(long)c:(long)c-1; std::string s=l.substr(0,c)+l.substr(c+2); u H=0; for(long j=(long)s.size()-1;j>=0;j--)H=(mul(H,B)+(s[j]=='1'))%P; // sum s_j B^j
  if(h<0){H=mul(H,B);h=0;} H=mul(H,pw(I,h)); 
  while(!(K==H&&q==tq)){ int b=t[p]; if(N[q][b]<0){printf("plain run halts\n");return 1;} int w=W[q][b]; if(w!=b){ if(w)K=(K+1)%P;else K=(K+P-1)%P; t[p]=w;} if(D[q][b]>0){K=mul(K,I);p++;}else{K=mul(K,B);p--;} q=N[q][b]; n++; if(n>maxs){printf("not met: line %ld, %.0f matched so far\n",ok+1,(double)ok);return 1;} }
  ok++; }
 printf("%ld configurations match, last at step %.0f\n",ok,n); }
