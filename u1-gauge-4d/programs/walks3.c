/* Program 3. Closed walks without reversal on the torus (Z/N)^4, weight tau per corner, all in POSITION space with nonnegative
   weights: no phases, no subtraction in the count, so C_l and S have a proved relative rounding error <= (1+2^-53)^(6*l+20)-1.
   Moments 1,x,xx,a,ax,aa of a=int x1 dx2 (x1 unwrapped). usage: walks3 N L tau(hex)  -> l C_l A_l (hex doubles), S */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef double T; int N,L; long V;
#define F(p,m,d) (p+((long)(m)*8+(d))*V)
int main(int c,char**v){ N=atoi(v[1]);L=atoi(v[2]);T tau=strtod(v[3],0);V=(long)N*N*N*N; T*A=malloc(48*V*8),*B=malloc(48*V*8);
 int st[4]={1,N,N*N,N*N*N}; double C[202]={0},Ar[202]={0},S=0;
 for(int run=0;run<2;run++){int f=run?4:0; memset(A,0,48*V*8); long s0=st[f/2]; F(A,0,f)[s0]=1; if(!f){F(A,1,f)[s0]=1;F(A,2,f)[s0]=1;}
  for(int l=2;l<=L;l++){
   for(int m=0;m<6;m++){ T*a[8];for(int d=0;d<8;d++)a[d]=F(A,m,d); T*b[8];for(int d=0;d<8;d++)b[d]=F(B,m,d);
    for(long s=0;s<V;s++){ T q[4];for(int i=0;i<4;i++)q[i]=a[2*i][s]+a[2*i+1][s]; T q01=q[0]+q[1],q23=q[2]+q[3]; T p[4]={tau*(q[1]+q23),tau*(q[0]+q23),tau*(q01+q[3]),tau*(q01+q[2])};
     int x[4]={s%N,(s/N)%N,(s/N/N)%N,s/N/N/N};
     for(int i=0;i<4;i++){ long up=x[i]==N-1?s-(long)(N-1)*st[i]:s+st[i], dn=x[i]?s-st[i]:s+(long)(N-1)*st[i]; b[2*i][up]=p[i]+a[2*i][s]; b[2*i+1][dn]=p[i]+a[2*i+1][s]; } } }
   for(int g=0;g<2;g++){T e=g?-1:1; T*u=F(B,0,g),*x=F(B,1,g),*xx=F(B,2,g),*a=F(B,3,g),*ax=F(B,4,g); for(long s=0;s<V;s++){xx[s]+=2*e*x[s]+u[s]; x[s]+=e*u[s]; ax[s]+=e*a[s];}
     x=F(B,1,2+g);xx=F(B,2,2+g);a=F(B,3,2+g);ax=F(B,4,2+g);T*aa=F(B,5,2+g); for(long s=0;s<V;s++){aa[s]+=2*e*ax[s]+xx[s]; ax[s]+=e*xx[s]; a[s]+=e*x[s];}}
   T*t=A;A=B;B=t;
   for(int m=0;m<6;m+=5){ T r=0; for(int d=0;d<8;d++) if(d/2!=f/2) r+=F(A,m,d)[0]; r=tau*r+F(A,m,f)[0]; if(m)Ar[l]+=4*r; else C[l]+=4*r; }
   if(l==L/2&&!run){ double z=0; for(long s=0;s<V;s++){T q[4];for(int i=0;i<4;i++)q[i]=F(A,0,2*i)[s]+F(A,0,2*i+1)[s]; for(int i=0;i<4;i++){T p=0;for(int j=0;j<4;j++)if(j!=i)p+=q[j];p*=tau;for(int g=0;g<2;g++){T w=p+F(A,0,2*i+g)[s];z+=w*w;}}} S=8*z; }
  }}
 for(int l=2;l<=L;l++) printf("%d %a %a\n",l,C[l],Ar[l]); printf("S %a\n",S); return 0;}
