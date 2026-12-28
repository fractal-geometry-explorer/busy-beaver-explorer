// list the hits at one cut: usage gaps MACHINE N mirror cut in out ; prints trip gaps between hits, times, context, width
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <set>
using namespace std;typedef long long ll;static unsigned char T[1<<22];int W[12],D[12],Q[12];
int main(int c,char**v){const char*m=v[1];ll N=atof(v[2]);int mir=atoi(v[3]),cut=atoi(v[4])+(1<<21),in=v[5][0]-'A',out=v[6][0]-'A';
 for(int i=0;i<12;i++){const char*s=m+(i/2)*7+(i%2)*3;if(s[0]=='-'){Q[i]=-1;continue;}W[i]=s[0]-'0';D[i]=(s[1]=='R')^mir?1:-1;Q[i]=s[2]-'A';}
 int p=1<<21,q=0,lo=p,hi=p,e=-1;ll tr=0,s;string ctx;vector<ll>tm,ix;vector<string>cx;set<string>dc;
 for(s=0;s<N;s++){int k=2*q+T[p];if(Q[k]<0){puts("HALT");break;}T[p]=W[k];int np=p+D[k];q=Q[k];if(np<lo)lo=np;if(np>hi)hi=np;if(lo<4||hi>(1<<22)-20)break;
  if(np==cut&&p==cut+1&&q==in){e=1;ctx="";for(int i=1;i<=16;i++)ctx+='0'+T[cut+i];}
  else if(np==cut&&p==cut+1)e=-1;
  if(p==cut&&np==cut+1&&e==1){tr++;e=-1;if(q!=out){tm.push_back(s);ix.push_back(tr);cx.push_back(ctx);dc.insert(ctx);}}
  p=np;}
 printf("%s N=%.1g width %d+%d trips %lld hits %zu contexts %zu\n  gaps(trips):",m,(double)N,(1<<21)-lo,hi-(1<<21),tr,ix.size(),dc.size());
 for(size_t i=ix.size()>400?ix.size()-400:1;i<ix.size();i++)printf(" %lld",ix[i]-ix[i-1]);printf("\n  times:");for(size_t i=ix.size()>6?ix.size()-6:0;i<ix.size();i++)printf(" %.3g",(double)tm[i]);
 printf("\n  ctx:");int z=0;for(auto&x:dc)if(z++<4)printf(" %s",x.c_str());puts("");}
