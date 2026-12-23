/* Program 3. EXACT integer counts: closed walks without reversal (also at the start) in Z^4 of length l<=20 from 0, by number c of corners:
   N[l][c], and Q[l][c]=sum of (area in the plane 12)^2. Arithmetic modulo 2^64, results below 2^63. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef int64_t I; typedef uint64_t U;
#define R 10
#define W 21
int id[W+2][W+2][W+2][W+2]; int X[20000][4],n=0;
int main(){ for(int a=0;a<W+2;a++)for(int b=0;b<W+2;b++)for(int c=0;c<W+2;c++)for(int d=0;d<W+2;d++){int x[4]={a-R-1,b-R-1,c-R-1,d-R-1};int s=0;for(int i=0;i<4;i++)s+=abs(x[i]);if(s<=R){id[a][b][c][d]=n;memcpy(X[n],x,16);n++;}else id[a][b][c][d]=-1;}
 int o=id[R+1][R+1][R+1][R+1]; int(*nb)[8]=malloc(n*32); for(int s=0;s<n;s++)for(int d=0;d<8;d++){int x[4];memcpy(x,X[s],16);x[d/2]+=d%2?-1:1;nb[s][d]=id[x[0]+R+1][x[1]+R+1][x[2]+R+1][x[3]+R+1];}
 long sz=(long)n*8*21*6; U*A=calloc(sz,8),*B=calloc(sz,8); fprintf(stderr,"sites %d\n",n);
#define P(p,s,d,c) (p+(((long)(s)*8+(d))*21+(c))*6)
 static U C[21][22],Q[21][22];
 for(int f=0;f<8;f+=4){ memset(A,0,sz*8); U*q=P(A,nb[o][f],f,0); q[0]=1; if(f==0){q[1]=1;q[2]=1;}
  for(int l=2;l<=20;l++){ memset(B,0,sz*8);
   for(int s=0;s<n;s++)for(int d=0;d<8;d++)for(int c=0;c<l&&c<21;c++){U*a=P(A,s,d,c); if(!(a[0]|a[1]|a[2]|a[3]|a[4]|a[5]))continue;
     for(int e=0;e<8;e++){ if(e==(d^1))continue; int t=nb[s][e]; if(t<0)continue; int cc=c+(e!=d); if(cc>20)continue; U*b=P(B,t,e,cc); U u=a[0],x=a[1],xx=a[2],ar=a[3],ax=a[4],aa=a[5]; U g=e%2?(U)-1:1;
      if(e<2){xx+=2*g*x+u;x+=g*u;ax+=g*ar;} else if(e<4){aa+=2*g*ax+xx;ax+=g*xx;ar+=g*x;}
      b[0]+=u;b[1]+=x;b[2]+=xx;b[3]+=ar;b[4]+=ax;b[5]+=aa; } }
   U*t=A;A=B;B=t;
   for(int d=0;d<8;d++){ if(d==(f^1))continue; for(int c=0;c<21;c++){int cc=c+(d!=f); U*a=P(A,o,d,c); C[l][cc]+=4*a[0]; Q[l][cc]+=4*a[5];}} } }
 for(int l=4;l<=20;l+=2)for(int c=0;c<=l;c++)if(C[l][c])printf("%d %d %lld %lld\n",l,c,(long long)C[l][c],(long long)Q[l][c]); return 0;}
