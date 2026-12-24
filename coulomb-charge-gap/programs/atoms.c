/* Lowest energy of electrons with spin on a line or a circle of S = M p points, by the Lanczos method with two vectors.
   M nuclei of charge 2, one in the middle of each piece of p points; all charges interact by 1/sqrt(r^2+1), r = distance in space;
   the kinetic energy is a hopping of strength T (environment variable) with 2T on the diagonal.
   usage: atoms geometry(0 line, 1 circle) M p Nup Ndown walls(0/1) hole(-1 none) steps
   walls = 1: nothing passes the walls of the balls |x-c| <= (p-1)/2, and every ball holds one electron of each spin
   (the crystal of confined atoms of the paper); hole = the ball in which the second electron is missing. Prints: energy, steps, dimension, memory. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <sys/resource.h>
#ifdef F32
typedef float R;
#else
typedef double R;
#endif
typedef unsigned u32; static double bin[40][40],V[32][32],ext[32],tb[32];static int G,M,p,S,cell[32];
static u32 nxt(u32 s){u32 c=s&-s,r=s+c;return (((r^s)>>2)/c)|r;}
static long rk(u32 s){long r=0;int k=0;while(s){int j=__builtin_ctz(s);s&=s-1;k++;r+=(long)bin[j][k];}return r;}
static double own(u32 s){int q[32],n=0;double d=0;while(s){int j=__builtin_ctz(s);s&=s-1;d+=ext[j];for(int i=0;i<n;i++)d+=V[q[i]][j];q[n++]=j;}return d;}
static int hops(u32 s,int N,long r,long*to,double*am){int n=0,k=0;u32 q=s;while(q){int j=__builtin_ctz(q);q&=q-1;k++;if(j+1<S&&!((s>>(j+1))&1)&&tb[j]!=0){to[n]=r+(long)bin[j][k-1];am[n++]=-tb[j];}}
  if(G&&tb[S-1]!=0&&((s>>(S-1))&1)&&!(s&1)){to[n]=rk((s^(1u<<(S-1)))|1);am[n++]=((N-1)&1)?tb[S-1]:-tb[S-1];}return n;}
static long A,B;static int Nu,Nd;
static void apply(R*v,R*w){u32 d=Nd?((1u<<Nd)-1):0;long to[32],tu[32];double am[32],au[32];
  for(long b=0;b<B;b++){double ph[32];for(int i=0;i<S;i++){ph[i]=0;for(int j=0;j<S;j++)if((d>>j)&1)ph[i]+=V[i][j];}double od=own(d);int nd=hops(d,Nd,b,to,am);
    u32 u=Nu?((1u<<Nu)-1):0;R*vb=v+b*A,*wb=w+b*A;
    for(long a=0;a<A;a++){double x=od+own(u);u32 q=u;while(q){int j=__builtin_ctz(q);q&=q-1;x+=ph[j];}x*=vb[a];
      int nu=hops(u,Nu,a,tu,au);for(int k=0;k<nu;k++){x+=au[k]*vb[tu[k]];wb[tu[k]]+=au[k]*vb[a];}wb[a]+=x;if(a+1<A)u=nxt(u);}
    for(int k=0;k<nd;k++){R*v2=v+to[k]*A,*w2=w+to[k]*A;R h=am[k];for(long a=0;a<A;a++){wb[a]+=h*v2[a];w2[a]+=h*vb[a];}}
    if(b+1<B)d=nxt(d);}}
static double tri(double*al,double*be,int n){double lo=1e9,hi=1e9;for(int i=0;i<n;i++){double x=al[i]-(i?fabs(be[i]):0)-(i<n-1?fabs(be[i+1]):0);if(x<lo)lo=x;if(al[i]<hi)hi=al[i];}
  for(int it=0;it<200;it++){double m=.5*(lo+hi),d=1;int c=0;for(int i=0;i<n;i++){d=al[i]-m-(i?be[i]*be[i]/d:0);if(d==0)d=1e-300;if(d<0){c=1;break;}}if(c)hi=m;else lo=m;}return .5*(lo+hi);}
int main(int c,char**a){G=atoi(a[1]);M=atoi(a[2]);p=atoi(a[3]);Nu=atoi(a[4]);Nd=atoi(a[5]);int cut=atoi(a[6]),hole=atoi(a[7]),st=atoi(a[8]);S=M*p;double T=getenv("T")?atof(getenv("T")):0.5;
  for(int i=0;i<40;i++){bin[i][0]=1;for(int k=1;k<40;k++)bin[i][k]=i?bin[i-1][k-1]+bin[i-1][k]:0;}
  double X[32][2],Y[32][2],pi=acos(-1);int b=(p-1)/2;double rad=S/(2*pi);
  for(int j=0;j<S;j++){X[j][0]=G?rad*cos(2*pi*j/S):j;X[j][1]=G?rad*sin(2*pi*j/S):0;cell[j]=-1;}
  for(int m=0;m<M;m++){int q=m*p+p/2;Y[m][0]=X[q][0];Y[m][1]=X[q][1];for(int j=q-b;j<=q+b;j++)cell[(j+S)%S]=m;}
  #define U(A,B) (1/sqrt((A[0]-B[0])*(A[0]-B[0])+(A[1]-B[1])*(A[1]-B[1])+1))
  double nuc=0;for(int m=0;m<M;m++)for(int l=0;l<m;l++)nuc+=4*U(Y[m],Y[l]);
  for(int i=0;i<S;i++){ext[i]=2*T;for(int m=0;m<M;m++)ext[i]-=2*U(X[i],Y[m]);for(int j=0;j<S;j++)V[i][j]=U(X[i],X[j]);}
  for(int j=0;j<S;j++){tb[j]=T;if(j==S-1&&!G)tb[j]=0;if(cut&&cell[j]!=cell[(j+1)%S])tb[j]=0;}
  A=(long)(bin[S][Nu]+.5);B=(long)(bin[S][Nd]+.5);long D=A*B;if(D*2.0*sizeof(R)>84e6){printf("toolarge 0 0 0MB\n");return 1;}
  R*v=calloc(D,sizeof(R)),*w=calloc(D,sizeof(R));double al[400],be[400],nn=0;unsigned rs=12345;
  char*okb=malloc(B),*oka=malloc(A);for(int z=0;z<2;z++){long L=z?B:A;int N=z?Nd:Nu;u32 s=N?((1u<<N)-1):0;for(long r=0;r<L;r++){int ok=1;if(cut){int o[32]={0};for(int j=0;j<S;j++)if(((s>>j)&1)&&cell[j]>=0)o[cell[j]]++;for(int m=0;m<M;m++)if(o[m]!=((z&&m==hole)?0:1))ok=0;}(z?okb:oka)[r]=ok;if(r+1<L)s=nxt(s);}}
  for(long y=0;y<B;y++)for(long x=0;x<A;x++){rs=rs*1103515245u+12345u;double q=okb[y]&&oka[x]?1+((rs>>16)&1023)/1024.0:0;v[y*A+x]=q;nn+=q*q;}
  nn=sqrt(nn);for(long r=0;r<D;r++)v[r]/=nn;be[0]=0;double e=0,old=1;int n;
  for(n=0;n<st;n++){apply(v,w);double x=0;for(long r=0;r<D;r++)x+=(double)v[r]*w[r];al[n]=x;double y=0;for(long r=0;r<D;r++){double t=w[r]-x*v[r];w[r]=t;y+=t*t;}y=sqrt(y);
    e=tri(al,be,n+1);if((n>8&&fabs(e-old)<(sizeof(R)==4?2e-7:1e-10))||y<1e-7)break;old=e;be[n+1]=y;for(long r=0;r<D;r++){double t=w[r]/y;w[r]=-y*v[r];v[r]=t;}}
  struct rusage u;getrusage(RUSAGE_SELF,&u);printf("%.9f %d %ld %.0fMB\n",e+nuc,n,D,u.ru_maxrss/1e6);return 0;}
