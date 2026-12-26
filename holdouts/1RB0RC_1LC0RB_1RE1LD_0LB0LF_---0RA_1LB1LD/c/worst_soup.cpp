// How many copies of 101 does a soup of cells ever take from the clean zone, below the first length of the zone?  The tape is
// soup (101)^n0 T with blank tape on both sides; the zone is measured each time the head comes to the end word T from more than 24 cells away.
//   ./worst_soup random N STEPS SECONDS SEED     random soups of N cells, zone 400: histogram "copies lost : soups"
//   ./worst_soup row WORD END                    rows of WORD of 600 to 4800 cells, then END, zone 1500
#include <bits/stdc++.h>
using namespace std;typedef unsigned char u8;static const int Tw[6][2]={{1,0},{1,0},{1,1},{0,0},{9,0},{1,1}},Tm[6][2]={{1,1},{-1,1},{1,-1},{-1,-1},{0,1},{-1,-1}},Tn[6][2]={{1,2},{2,1},{4,3},{1,5},{0,0},{1,3}};
const string T="01101010101101";const int OFF=20000,SZ=120000;u8 t[SZ];
int run(const string&w,int n0,long S,long&at){memset(t,0,SZ);int n=w.size();for(int i=0;i<n;i++)t[OFF+i]=w[i]-'0';int z=OFF+n;for(int i=0;i<n0;i++){t[z+3*i]=1;t[z+3*i+2]=1;}int e=z+3*n0;for(int i=0;i<14;i++)t[e+i]=T[i]-'0';
 int h=z,q=0,best=0;int end=e;at=0; int base=-1;bool away=1;
 for(long k=0;k<S;k++){ if(h<end-24)away=1; if(away&&q==0&&h==end){away=0;int c=0;int p=h; /* zone crossed becomes 010 */ while(!t[p-1]&&t[p-2]&&!t[p-3]){c++;p-=3;} base=n0; if(base-c>best){best=base-c;at=k;if(c<8)return best;} end+=5;}
  int c=t[h];if(Tw[q][c]==9)return 9999;t[h]=Tw[q][c];h+=Tm[q][c];q=Tn[q][c];if(h<5||h>SZ-5)break;}
 return best;}
int main(int c,char**v){string m=v[1];long at;
 if(m=="row"){string u=v[2],e=c>3?v[3]:"";for(int N:{600,1200,2400,4800}){string w;while((int)w.size()<N)w+=u;w+=e;int d=run(w,1500,N*20000L,at);printf("%d cells: %d copies lost, at step %ld\n",N,d,at);}return 0;}
 int n=atoi(v[2]);long S=atof(v[3]);double T=atof(v[4]);mt19937_64 r(atoi(v[5]));auto t0=time(0);map<int,int>h;int N=0;
 while(time(0)-t0<T){string w(n,'0');int p=300+5*(r()%100);for(auto&x:w)x='0'+((int)(r()%1000)<p);h[run(w,400,S,at)]++;N++;}
 printf("%d soups of %d cells:",N,n);for(auto&[a,b]:h)printf(" %d:%d",a,b);puts("");}
