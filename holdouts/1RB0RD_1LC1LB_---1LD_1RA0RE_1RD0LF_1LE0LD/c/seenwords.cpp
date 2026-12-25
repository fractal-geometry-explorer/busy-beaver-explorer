/* seenwords STEPS C K 0: writes sz_C_K_0.txt, the input of backset.cpp */
// collect the top K runs (capped at C keeping parity) of the left and right half tapes at every push
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <unordered_set>
#include <string>
using namespace std;typedef unsigned long long u;
int main(int c,char**v){long S=atof(v[1]);int C=atoi(v[2]),K=atoi(v[3]);long fl=atol(v[4]);
const char*m="1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";int nx[12],wr[12],mv[12];for(int i=0;i<12;i++){const char*p=m+i/2*7+i%2*3;if(p[0]=='-'){nx[i]=-1;continue;}wr[i]=p[0]-'0';mv[i]=p[1]=='R';nx[i]=p[2]-'A';}
struct St{vector<int> r;int n;int v;};St X[2];const int Z=64;
for(int i=0;i<2;i++){X[i].r.assign(1<<26,1);X[i].n=0;X[i].v=0;}
vector<u> H[2];for(int i=0;i<2;i++)H[i].assign(1<<22,~0ull);size_t cnt[2]={0,0};
auto feat=[&](St&s){u f=s.v;for(int i=0;i<K;i++){if(i>=s.n){f=f<<5|(i==s.n?31:0);continue;}int r=s.r[s.n-1-i];if(r>C)r=C-((r-C)&1);f=f<<5|r;}return f;};
auto ins=[&](int d,u f){u h=(f*0x9E3779B97F4A7C15ull)>>42;while(H[d][h]!=~0ull){if(H[d][h]==f)return;h=(h+1)&((1<<22)-1);}H[d][h]=f;if(++cnt[d]>3500000){puts("full");exit(1);}};
int s=0,b=0;
for(long k=0;k<S;k++){int i=s*2+b;if(nx[i]<0){puts("HALT");break;}int w=wr[i];s=nx[i];int to=mv[i]?0:1;St&p=X[to];
 if(p.n==0||w==p.v){p.r[p.n++]=1;p.v=w;}else{p.r[p.n-1]++;p.v=w;}
 ins(to,feat(p));
 St&q=X[1-to];if(q.n==0)b=0;else{b=q.v;if(q.r[q.n-1]>1){q.r[q.n-1]--;q.v^=1;}else q.n--;}
 if(fl&&k>100000000&&to==0){/* change one far cell: split run number fl */ if(X[1].n-(long)fl>100&&X[1].r[X[1].n-fl]>6){X[1].r[X[1].n-fl]-=1;fl=0;}}
}
char f[60];sprintf(f,"sz_%d_%d_%s.txt",C,K,v[4]);FILE*o=fopen(f,"w");for(int d=0;d<2;d++)for(u x:H[d])if(x!=~0ull){fputc("LR"[d],o);fprintf(o," %d",(int)(x>>(5*K)));for(int i=K-1;i>=0;i--)fprintf(o," %d",(int)(x>>(5*i)&31));fputc('\n',o);}fclose(o);printf("C %d K %d fl %ld: L %zu R %zu\n",C,K,atol(v[4]),cnt[0],cnt[1]);}
