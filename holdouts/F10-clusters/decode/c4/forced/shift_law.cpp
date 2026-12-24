#include "forced.h"
// shift law: F_{m+3}(T+3) = F_m(T)+3 entry by entry, from matching flat starts
int main(){mt19937 g(5);long n=0,bad=0,ab=0;for(int m=12;m<=60;m+=3)for(int e=0;e<3;e++)for(int r=0;r<400;r++){vector<int>T(60),U,a,b;int w=1+g()%20;for(auto&t:T)t=m+e+g()%w;for(int t:T)U.push_back(t+3);int res=g()%10;bool x=runf(m+e,res,T,a),y=runf(m+e+3,res,U,b);if(!x||!y){ab++;continue;}
 // the higher queue is one block longer: compare b[i+1] with a[i]
 for(size_t i=1;i+1<a.size();i++){n++;if(b[i+1]!=a[i]+3)bad++;}}
 printf("shift law F(T+3)[i+1] = F(T)[i]+3: compared %ld bad %ld abnormal %ld\n",n,bad,ab);}
