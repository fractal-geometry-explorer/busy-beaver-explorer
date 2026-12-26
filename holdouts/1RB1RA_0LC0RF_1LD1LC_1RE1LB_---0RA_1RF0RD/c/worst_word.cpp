// The word W left of a run of ones without end, cell by cell: how far does the run ever fall below its first length?
//   ./worst_word all N VISITS                                every W of up to N cells
//   ./worst_word climb N VISITS SECONDS PATIENCE SEED        hill climb over W of N cells (a lower limit for the worst case)
//   ./worst_word rows L                                      u^m for every word u of up to L cells, m growing: does the loss grow with m?
#include <bits/stdc++.h>
using namespace std; typedef unsigned char u8;
static const int Tw[6][2]={{1,1},{0,0},{1,1},{1,1},{9,0},{1,0}},Tm[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{0,1},{1,1}},Tn[6][2]={{1,0},{2,5},{3,2},{4,1},{0,0},{5,3}};
const int OFF=3000,SZ=40000; static u8 t[SZ];
struct R{int d;long at;int fin;int left;};
R run(const char*w,int n,int vis){memset(t,0,OFF+n+1);for(int i=0;i<n;i++)t[OFF+i]=w[i]-'0';int f0=OFF+n+1;memset(t+f0,1,SZ-f0);t[f0-1]=0;int h=f0-1,q=2,fr=f0;R r{0,0,0,n};int v=0;long k=0,cap=200000L+vis*2000L;int lo=OFF+n;
 while(v<vis&&k++<cap){if(q==0&&h>=fr){v++;int f=h;while(t[f-1])f--;int val=v-(f-f0);r.fin=val;if(-(val-1)>r.d){r.d=-(val-1);r.at=v;}h=f-1;q=2;continue;}
  int c=t[h];if(Tw[q][c]==9){r.d=9999;return r;} if(h>=fr)fr=h+1; t[h]=Tw[q][c];h+=Tm[q][c];q=Tn[q][c];if(h<lo)lo=h;if(h<5||h>SZ-5)break;}
 r.left=OFF-lo;return r;}
void rows(int L){long tested=0,grow=0;for(int l=1;l<=L;l++)for(int x=0;x<(1<<l);x++){string u;for(int i=0;i<l;i++)u+='0'+(x>>(l-1-i)&1);
  bool prim=1;for(int p=1;p<l;p++)if(l%p==0){bool s=1;for(int i=p;i<l;i++)if(u[i]!=u[i-p])s=0;if(s)prim=0;}if(!prim)continue;
  for(string z:{"","0","1","01","10","11","00","010","011","101"}){int d[3],k=0;for(int N:{150,300,600}){string w;while((int)w.size()<N)w+=u;w+=z;d[k++]=run(w.c_str(),w.size(),N*2).d;}
   tested++;if(d[1]>d[0]+12&&d[2]>d[1]+25){grow++;printf("grows: %s + %s: %d %d %d\n",u.c_str(),z.c_str(),d[0],d[1],d[2]);}}}
 printf("%ld rows tested, %ld with a growing loss\n",tested,grow);}
int main(int c,char**v){string m=v[1];if(m=="rows"){rows(atoi(v[2]));return 0;}
 if(m=="all"){for(int n=1;n<=atoi(v[2]);n++){int B=-1;string bw;long ba=0,cnt[60]={0};int L=0;for(long x=0;x<(1L<<n);x++){char w[40];for(int i=0;i<n;i++)w[i]='0'+(x>>(n-1-i)&1);R r=run(w,n,atoi(v[3]));if(r.d>B){B=r.d;bw=string(w,n);ba=r.at;}L=max(L,r.left);}printf("n=%d worst %d at visit %ld W=%s left overflow %d\n",n,B,ba,bw.c_str(),L);fflush(stdout);}return 0;}
 int n=atoi(v[2]),vis=atoi(v[3]),secs=atoi(v[4]),ch=atoi(v[5]);mt19937_64 r(atoi(v[6]));auto t0=time(0);int B=-1;string bw;long ba=0;
 while(time(0)-t0<secs){string x(n,'0');for(auto&c:x)c='0'+r()%2;int f=run(x.c_str(),n,vis).d,fail=0;while(fail<ch&&time(0)-t0<secs){string y=x;int m=r()%4;if(m==0)y[r()%n]^=1;else if(m==1){int a=r()%n,b=r()%n,l=1+r()%(n/2);for(int i=0;i<l&&a+i<n&&b+i<n;i++)y[a+i]=x[b+i];}else if(m==2){y.erase(r()%n,1);y.insert(r()%n,1,'0'+r()%2);}else for(int k=1+r()%4;k--;)y[r()%n]^=1;
  R g=run(y.c_str(),n,vis);if(g.d>=f){if(g.d>f)fail=0;f=g.d;x=y;if(f>B){B=f;bw=y;ba=g.at;}}fail++;}}
 printf("n=%d vis=%d worst %d at visit %ld %s\n",n,vis,B,ba,bw.c_str());}
