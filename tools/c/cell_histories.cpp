// cell_histories.cpp: how many different cell histories (last 6, 10 and 14 visits, each a (state, bit read) pair) the run from blank
// tape has made after 10^5, 10^6, ... steps.   ./cell_histories MACHINE STEPS   prints  MACHINE n6/n10/n14 for each power of 10.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <unordered_set>
using namespace std;typedef unsigned long long u64;
struct Set{vector<u64>t;size_t n=0;Set():t(1<<16,0){}bool add(u64 x){x|=1ULL<<63;if(2*n>t.size()){vector<u64>o(t.size()*2,0);o.swap(t);n=0;for(u64 y:o)if(y)add(y);}size_t i=(x*0x9e3779b97f4a7c15ULL>>20)&(t.size()-1);while(t[i]){if(t[i]==x)return 0;i=(i+1)&(t.size()-1);}t[i]=x;n++;return 1;}};
int main(int c,char**a){int K[3]={6,10,14};const char*m=a[1];long N=atol(a[2]);size_t Z=1<<26;vector<u64>T(Z,0);long h=Z/2;int q=0;Set S[3];printf("%s",m);long nx=100000;
 for(long t=1;t<=N;t++){u64 x=T[h];int b=0; if(x){int e=(x&15)-1;b=m[(e>>1)*7+3*(e&1)]-'0';} const char*p=m+q*7+3*b;if(p[0]=='-')break;x=(x<<4)|(2*q+b+1);T[h]=x;for(int i=0;i<3;i++)if(S[i].n<3000000)S[i].add(x&((1ULL<<(4*K[i]))-1));h+=p[1]=='R'?1:-1;q=p[2]-'A';if(h<=0||h>=(long)Z)break;if(t==nx){printf(" %zu/%zu/%zu",S[0].n,S[1].n,S[2].n);nx*=10;}}
 puts("");}
