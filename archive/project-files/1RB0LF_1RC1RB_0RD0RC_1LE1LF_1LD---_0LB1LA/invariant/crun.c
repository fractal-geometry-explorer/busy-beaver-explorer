// every C run: B writes 1 at j, C erases m ones, reads 0 at k, D at k+1 reads x. Histogram (m parity, x, len of 0-run at k+1..)
#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
unsigned char tape[N]; long long H[2][2][8]; long long mh[64][2];
int main(int argc,char**argv){ long long S=atoll(argv[1]);
 const char*m="1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA"; int nx[6][2],wr[6][2],mv[6][2];
 for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=m+s*7+b*3; if(p[2]=='-'){nx[s][b]=-1;continue;} wr[s][b]=p[0]-'0'; mv[s][b]=p[1]=='R'?1:-1; nx[s][b]=p[2]-'A';}
 long pos=N/2; int s=0;
 for(long long t=0;t<S;t++){int b=tape[pos];
  if(s==1&&b==0){ // B writes 1 here, C starts at pos+1
    long q=pos+1; while(tape[q]==1) q++; long mm=q-pos-1; // C erases mm ones, reads 0 at q
    int x=tape[q+1]; long z=0; while(tape[q+1+z]==0&&z<7) z++;
    H[mm&1][x][z]++; mh[mm<63?mm:63][x]++; }
  if(nx[s][b]<0){printf("HALT %lld\n",t);break;}
  tape[pos]=wr[s][b]; pos+=mv[s][b]; s=nx[s][b];}
 for(int a=0;a<2;a++)for(int x=0;x<2;x++)for(int z=0;z<8;z++) if(H[a][x][z]) printf("m%%2=%d next=%d zeros=%d : %lld\n",a,x,z,H[a][x][z]);
 for(int k=0;k<64;k++) if(mh[k][0]||mh[k][1]) printf("m=%d next0:%lld next1:%lld\n",k,mh[k][0],mh[k][1]);
}
