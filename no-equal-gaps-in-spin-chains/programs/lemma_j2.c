/* Second program for Proposition 7, written from its statement and not from lemma_j.c: plain triple loops, no bit tricks.
   Label j stands for the momentum pi j/N modulo 2N: grid I has j even, grid H j odd; for odd N > 21 only grid I, because k -> k + pi maps one grid to the other.
   All sign choices up to a common sign.   usage: lemma_j2 N1 N2 ... */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int N,n,z,nz[2],lab[40]; static unsigned char in[256];
static int bad(const int*M,int m,int i){int p=M[i],L=2*N;for(int a=0;a<m;a++)if(a!=i)for(int b=a+1;b<m;b++)if(b!=i){int r=(4*L-p-M[a]-M[b])%L;if(in[r]&&r!=p&&r!=M[a]&&r!=M[b])return 0;}return 1;}
static uint32_t badset(uint32_t s){int M[42],m=0,L=2*N;for(int i=0;i<n;i++)M[m++]=(s>>i&1)?L-lab[i]:lab[i];for(int i=0;i<z;i++)M[m++]=nz[i];memset(in,0,L);for(int i=0;i<m;i++)in[M[i]]=1;uint32_t o=0;for(int i=0;i<n;i++)if(bad(M,m,i))o|=1u<<i;return o;}
int main(int c,char**v){for(int x=1;x<c;x++){N=atoi(v[x]);for(int g=0;g<2;g++){n=z=0;for(int j=0;j<=N;j++)if(j%2==g){if(j==0||j==N)nz[z++]=j;else lab[n++]=j;}
 long w=0,f=0;for(uint32_t s=0;s<1u<<(n-1);s++){uint32_t b=badset(s);if(!b)continue;w++;for(uint32_t S=b;S;S=(S-1)&b)if((badset(s^S)&S)==S){f++;break;}}
 printf("N=%d %c pairs %d with bad %ld failures %ld\n",N,"IH"[g],n,w,f);fflush(stdout);if(N%2&&N>21)break;}}return 0;}
