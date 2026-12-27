/* rightwords SECONDS C K SEED: random left tapes, head in D at the right end; stops at a halt, counts the steps, and appends to sr_C_K.txt the right-side words met (nearest K gaps capped at C, parity kept). */
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;
int main(int c,char**v){double sec=atof(v[1]);int C=atoi(v[2]),K=atoi(v[3]);mt19937 rg(atoi(v[4]));
const char*m="1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";int nx[12],wr[12],mv[12];for(int i=0;i<12;i++){const char*p=m+i/2*7+i%2*3;if(p[0]=='-'){nx[i]=-1;continue;}wr[i]=p[0]-'0';mv[i]=p[1]=='R';nx[i]=p[2]-'A';}
struct St{vector<int> r;int n;int v;};St X[2];for(int i=0;i<2;i++)X[i].r.assign(1<<16,1);
vector<u> H(1<<23,~0ull);size_t cnt=0,last=0;u steps=0;
auto feat=[&](St&s){u f=s.v;for(int i=0;i<K;i++){if(i>=s.n){f=f<<5|(i==s.n?31:0);continue;}int r=s.r[s.n-1-i];if(r>C)r=C-((r-C)&1);f=f<<5|r;}return f;};
auto ins=[&](u f){u h=(f*0x9E3779B97F4A7C15ull)>>41;while(H[h]!=~0ull){if(H[h]==f)return;h=(h+1)&((1<<23)-1);}H[h]=f;++cnt;};
auto t0=clock();while((double)(clock()-t0)/CLOCKS_PER_SEC<sec){int G=2000;int mode=rg()%3;for(int i=0;i<G;i++){int x=mode==0?3:mode==1?8:1+rg()%12;X[0].r[i]=1+rg()%x;}X[0].n=G;X[0].v=rg()&1;X[1].n=0;X[1].v=0;
int s=3,b=0;long S=rg()%4==0?1000000:30000;
for(long k=0;k<S;k++){int i=s*2+b;if(nx[i]<0){puts("HALT");exit(1);}int w=wr[i];s=nx[i];int to=mv[i]?0:1;St&p=X[to];
 if(p.n==0||w==p.v){p.r[p.n++]=1;p.v=w;if(p.n>65000)break;}else{p.r[p.n-1]++;p.v=w;}
 if(to)ins(feat(p));
 St&q=X[1-to];if(q.n==0){if(to)break;b=0;}else{b=q.v;if(q.r[q.n-1]>1){q.r[q.n-1]--;q.v^=1;}else q.n--;}
 steps++;}}
char f[60];sprintf(f,"sr_%d_%d.txt",C,K);FILE*o=fopen(f,"a");for(u x:H)if(x!=~0ull){fputc('R',o);fprintf(o," %d",(int)(x>>(5*K)));for(int i=K-1;i>=0;i--)fprintf(o," %d",(int)(x>>(5*i)&31));fputc('\n',o);}fclose(o);printf("C %d K %d steps %llu words %zu\n",C,K,steps,cnt);}
