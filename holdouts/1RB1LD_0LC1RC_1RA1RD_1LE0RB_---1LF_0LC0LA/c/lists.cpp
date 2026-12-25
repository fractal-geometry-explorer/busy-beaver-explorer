// lists MAXCELLS: one visit to the left end from every block list of at most MAXCELLS cells.
//
// A list is 0^inf F>0 1^k1 0 1^k2 0 ... 1^kn 0^inf with k1..k(n-1) odd and at least 5 and kn even and at least 2. The program
// runs the machine from each list until the head is again in F on a fresh blank at the left end, and reports
// - the lists from which it halts first, and how many of them are themselves the result of a visit from another list
//   (a visit adds cells, so looking at the shorter lists is enough),
// - "notS": how many results are not lists of the same kind.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <unordered_set>
#include <string>
#include <map>
using namespace std;typedef vector<int> V;
static const char*M="1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA";int w[6][2],d[6][2],nx[6][2];
static unsigned char t[1<<16];int maxc;vector<V> H;unordered_set<string> img;long n=0;long notS=0;
string key(const V&v){return string(v.begin(),v.end());}
void visit(const V&l){n++;static int plo=1,phi=0;for(int i=plo;i<=phi;i++)t[i]=0;int base=1<<14,p=base;for(int k:l){for(int i=0;i<k;i++)t[p++]=1;p++;}
 int lo=base-1,hi=p;p=base-1;int s=5;for(;;){int b=t[p];if(nx[s][b]<0){H.push_back(l);break;}t[p]=w[s][b];p+=d[s][b];s=nx[s][b];if(p>hi)hi=p;if(p<lo){lo=p;if(s==5){int q=p;while(!t[q])q++;V o;int c=0;for(;q<=hi+1;q++){if(t[q])c++;else{if(!c&&q>=hi)break;o.push_back(c);c=0;}}
   while(o.size()&&o.back()==0)o.pop_back();
   bool ok=o.back()%2==0;int sum=o.size()-1;for(size_t i=0;i<o.size();i++){sum+=o[i];if(i+1<o.size()&&(o[i]<5||o[i]%2==0))ok=false;}if(!ok)notS++;if(sum<=maxc)img.insert(key(o));break;}}}
 plo=lo-3;phi=hi+3;}
void rec(int rem,V&v){if(rem>=2&&rem%2==0){v.push_back(rem);visit(v);v.pop_back();}for(int k=5;k+3<=rem;k+=2){v.push_back(k);rec(rem-k-1,v);v.pop_back();}}
int main(int c,char**a){maxc=atoi(a[1]);for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=M+s*7+b*3;if(*p=='-'){nx[s][b]=-1;continue;}w[s][b]=p[0]-'0';d[s][b]=p[1]=='R'?1:-1;nx[s][b]=p[2]-'A';}
 for(int i=2;i<=maxc;i+=2){V v;rec(i,v);}
 long hit=0;for(auto&h:H)if(img.count(key(h)))hit++;printf("lists %ld halting %zu, halting with a predecessor %ld, notS %ld image %zu\n",n,H.size(),hit,notS,img.size());
 puts("halting before the next visit:");for(auto&h:H){for(int x:h)printf("%d ",x);printf("; ");}puts("");}
