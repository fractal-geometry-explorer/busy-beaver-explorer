/* near STEPS: how close does 1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD come to halting?
 * State B is entered only from A reading 0; if the next cell is 0 the visit is harmless (C reads the 1 that A wrote), if it is 1
 * the head runs left over 1s to a 0 and C reads the cell before it.  So the machine halts exactly when A reads 0, the next
 * cell is 1, and the tape on its left ends in 0 0 1^k (k >= 0).  Prints every 8-cell left context seen at such a turn, and how
 * often A stands on a prefix of 110001 (one local way to make the halting context: A110001 -> 001[A 0]1 with k = 1). */
#include <stdio.h>
#include <stdlib.h>
#define N (1L<<24)
static unsigned char t[N];static long J[64],P[1<<14],H[1<<20];
int main(int c,char**v){const char*m="1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";long S=atof(v[1]);int nx[12],wr[12],mv[12];
for(int i=0;i<12;i++){const char*p=m+i/2*7+i%2*3;if(p[0]=='-'){nx[i]=-1;continue;}wr[i]=p[0]-'0';mv[i]=p[1]=='R'?1:-1;nx[i]=p[2]-'A';}
long h=N/8,k;int s=0;
for(k=0;k<S;k++){int i=s*2+t[h];
 if(s==0&&t[h]==0&&t[h+1]==1){ // A about to write 1 and B will turn: left context before
   J[0]++;int w=0;for(int q=8;q>=1;q--)w=w*2+t[h-q];P[w]++;}
 if(s==0||s==3){int w=0;for(int q=0;q<6;q++)w=w*2+t[h+q];if(s==0&&w==0b110001)H[1]++;if(s==0&&(w>>1)==0b11000)H[2]++;if(s==0&&(w>>2)==0b1100)H[3]++;if(s==0&&(w>>3)==0b110)H[4]++;if(s==0)H[5]++;}
 if(nx[i]<0){puts("HALT");break;}t[h]=wr[i];h+=mv[i];s=nx[i];if(h>N-20){puts("full");break;}}
printf("steps %ld turns A0,1: %ld ; A110001 %ld A11000 %ld A1100 %ld A110 %ld A %ld\n",k,J[0],H[1],H[2],H[3],H[4],H[5]);
for(int w=0;w<256;w++)if(P[w]){for(int q=7;q>=0;q--)putchar('0'+(w>>q&1));
 int z=0;while(z<8&&(w>>z&1))z++;printf(" [A 0]1  %ld %s\n",P[w],z<7&&!(w>>(z+1)&1)?"HALTS":"");}}
