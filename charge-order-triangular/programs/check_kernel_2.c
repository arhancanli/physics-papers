/* Certificate check, program 2 (separate from program 1).  cc -O2 -o check_kernel_2 check_kernel_2.c -lm ; ./check_kernel_2 kernels/kernel_dX.txt [factor]
   Potential from the image charges with accelerated summation; v_M from the energies of one- and two-site configurations; own symmetrisation;
   direct trigonometric sums on a shifted 2000 x 2000 grid.  Double precision, safety term 1e-10. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <complex.h>
typedef double complex C; typedef __int128 L;
#define S 400
#define O 200
static long long P[S][S],Q[S][S]; static double v[S][S],G[S][S]; double d; int m,R0; long long den;
int nm(int i,int j){int a=abs(i),b=abs(j),c=abs(i+j);return a>b?(a>c?a:c):(b>c?b:c);}
double alt(double r){ /* sum_{k>=0} (-1)^k a_k, a_0=1/r , a_k=2/sqrt(r^2+4k^2d^2) */
  int n=44; double D=pow(3+sqrt(8),n);D=(D+1/D)/2;double b=-1,c=-D,s=0;
  for(int k=0;k<n;k++){double a=k?2/sqrt(r*r+4.0*k*k*d*d):1/r;c=b-c;s+=c*a;b=(double)(k+n)*(k-n)*b/((k+0.5)*(k+1));}
  return s/D;}
typedef struct{int x,y,up;}T; /* up: {x,x+e1,x+e2}; down: {x,x-e1,x-e2} */
int cont(int px,int py,T*t){int k=0;int A[3][2]={{0,0},{1,0},{0,1}};for(int a=0;a<3;a++){t[k++]=(T){px-A[a][0],py-A[a][1],1};t[k++]=(T){px+A[a][0],py+A[a][1],0};}return k;}
L M(T a,T b){ if(a.up==b.up)return P[b.x-a.x+O][b.y-a.y+O]; if(!a.up){T c=a;a=b;b=c;} return Q[b.x-a.x+O][b.y-a.y+O];}
L e4(T*a,int na,T*b,int nb){L s=0;for(int i=0;i<na;i++)for(int j=0;j<nb;j++)s+=M(a[i],b[j]);return s;} /* 4*E bilinear */
int main(int ac,char**av){FILE*f=fopen(av[1],"r");int N=2000,np,nq;double factor=ac>2?atof(av[2]):0.995;if(fscanf(f,"%lf %d %d %lld %d %d",&d,&m,&R0,&den,&np,&nq)!=6)return 1;
 for(int t=0;t<np+nq;t++){int i,j;long long c;if(fscanf(f,"%d %d %lld",&i,&j,&c)!=3)return 1;
  if(t<np){for(int k=0;k<6;k++){P[i+O][j+O]=c;P[j+O][i+O]=c;int a=-j,b=i+j;i=a;j=b;}}
  else{int V[3][2]={{i,j},{i-1,j},{i,j-1}};for(int k=0;k<6;k++){ /* move D_z by 120 degrees about the centre of {0,e1,e2}; mirror */
     for(int q=0;q<3;q++){int x=V[q][0],y=V[q][1],h=0;for(int p=0;p<3;p++)if((V[p][0]==x-1&&V[p][1]==y)||(V[p][0]==x&&V[p][1]==y-1))h++;if(h==2){Q[x+O][y+O]=c;}}
     for(int q=0;q<3;q++){int x=V[q][0],y=V[q][1];V[q][0]=-x-y+1;V[q][1]=x;}
     if(k==2)for(int q=0;q<3;q++){int x=V[q][0];V[q][0]=V[q][1];V[q][1]=x;}}}}
 double V1=alt(1);int R1=R0+(int)(9*d)+12;if(R1>195)R1=195;double v0=0,sum=0;
 for(int i=-R1;i<=R1;i++)for(int j=-R1;j<=R1;j++){int g=nm(i,j);if(!g||g>R1)continue;double x=alt(sqrt((double)i*i+i*j+j*j))/V1;v[i+O][j+O]=x;v0-=x*(((i-j)%3)?-0.5:1.0);sum+=x;}
 v[O][O]=v0; T a[6],b[6];cont(0,0,a);double tail=0,far2=0;L self=e4(a,6,a,6);
 double exM=0;
 for(int i=-R1;i<=R1;i++)for(int j=-R1;j<=R1;j++){int g=nm(i,j);if(g>R1)continue;double vm=0;if(g<=R0+2){cont(i,j,b);L c=e4(a,6,b,6)*2; /* E=<t,Mt>/4 : cross term */ vm=(double)c/4.0/den; if(!g)vm=(double)self*2/4.0/den;}
   G[i+O][j+O]=vm; exM+=vm*((i&1)?-1:1); double x=fabs(v[i+O][j+O]-vm);tail+=x*(g+1);far2+=x*(i*i+i*j+j*j);}
 tail*=3.75;double eps=far2/0.8;double c1=floor(exM*factor*1e6)/1e6,c=c1+eps+1e-9;
 /* A and B */
 int A3[3][2]={{0,0},{1,0},{0,1}};double p1=0,p2=0,Bs=0;
 for(int i=-R0-3;i<=R0+3;i++)for(int j=-R0-3;j<=R0+3;j++)for(int q=0;q<2;q++){long long w=q?Q[i+O][j+O]:P[i+O][j+O];if(!w)continue;int g=9999;
   for(int s=0;s<3;s++)for(int t=0;t<3;t++){int h=q?nm(i-A3[s][0]-A3[t][0],j-A3[s][1]-A3[t][1]):nm(i+A3[s][0]-A3[t][0],j+A3[s][1]-A3[t][1]);if(h<g)g=h;}
   double x=(double)w/den;if(g>m){p1+=x>0?2*x:-x;p2+=x>0?x:-2*x;}int w1=g-2*m-1,w2=g-2*m+1;Bs+=fabs(x)*((w1>0?w1:0)+(w2>0?w2:0));}
 double A=(p1>p2?p1:p2)/2,B=3*Bs;
 /* positivity of v_M - c |b|^2 */
 int nb[7][2]={{0,0},{1,0},{0,1},{-1,1},{-1,0},{0,-1},{1,-1}};for(int k=0;k<7;k++)G[nb[k][0]+O][nb[k][1]+O]-=c*(k?1:3);
 double dl=4*M_PI/3/N,T3=0,H2=0;int W=R0+3;double h3=sqrt(3)/2;
 for(int i=-W;i<=W;i++)for(int j=-W;j<=W;j++){double r=(double)i*i+i*j+j*j;T3+=fabs(G[i+O][j+O])*r*sqrt(r);H2+=fabs((double)P[i+O][j+O]/den)*r;double z1=i-2./3,z2=j-2./3;H2+=fabs((double)Q[i+O][j+O]/den)*(z1*z1+z1*z2+z2*z2);}
 long nK=0,nT=0,bad=0;C*r=malloc(sizeof(C)*12*(2*W+1));C*w=malloc(sizeof(C)*(2*W+1));double mn=1e9;
 for(int a1=0;a1<N;a1++){double k1=2*M_PI*(a1+0.5)/N;
  for(int j=-W;j<=W;j++){C*R=r+12*(j+W);for(int q=0;q<12;q++)R[q]=0;for(int i=-W;i<=W;i++){double g=G[i+O][j+O],p=(double)P[i+O][j+O]/den,u=(double)Q[i+O][j+O]/den;if(g==0&&p==0&&u==0)continue;
    C e=cexp(I*k1*i);double X=i+j*0.5,Y=j*h3,x=X-1,y=Y-h3*2/3;
    R[0]+=g*e;R[1]+=g*X*e;R[2]+=g*Y*e;R[3]+=g*X*X*e;R[4]+=g*Y*Y*e;R[5]+=g*X*Y*e;R[6]+=p*e;R[7]+=p*X*e;R[8]+=p*Y*e;R[9]+=u*e;R[10]+=u*x*e;R[11]+=u*y*e;}}
  for(int a2=0;a2<N;a2++){double k2=2*M_PI*(a2+0.5)/N;C z[12]={0};for(int j=-W;j<=W;j++)w[j+W]=cexp(I*k2*j);
   for(int j=0;j<=2*W;j++)for(int q=0;q<12;q++)z[q]+=r[12*j+q]*w[j];
   double g=creal(z[0]),gr=hypot(cimag(z[1]),cimag(z[2])),xx=creal(z[3]),yy=creal(z[4]),xy=creal(z[5]);double H=(fabs(xx+yy)+hypot(xx-yy,2*xy))/2;
   double lo=g-gr*dl-H*dl*dl/2-T3*dl*dl*dl/6-1e-10;
   double lk=creal(z[6])-cabs(z[9])-(hypot(cimag(z[7]),cimag(z[8]))+hypot(cabs(z[10]),cabs(z[11])))*dl-H2*dl*dl/2-c-1e-10;
   if(lk>0)nK++;else if(lo>0){nT++;if(lo<mn)mn=lo;}else bad++;}}
 int s=m+2;double ku=s*s+16.0*s/3-1,kR=4*(m+1)+64.0/6,al=3.0/11,kap=6+2*sqrt(kR/2)-0.5+2*sqrt(al*ku)-al,cc=c1/4-A-B-tail;
 double claim=d==1?.07862:d==1.5?.05728:d==2?.04875:d==3?.04155:d==4?.03822:d==5?.03616:9;int ok=!bad&&cc>=claim;
 printf("d/a=%g m=%d mu*/V=%.6f lambda/V=%.6f A=%.6f B=%.6f R=%.1e cbar/V=%.6f kappa=%.4f threshold t/V=1/%.1f\n",d,m,(sum-v0/2)/3,c1,A,B,tail,cc,kap,(kap+sqrt(18)-2)/cc);
 printf("  positivity: %ld cells, %ld not certified\nRESULT d/a=%g %s (claimed cbar/V=%.5f)\n",nK+nT+bad,bad,d,ok?"ACCEPTED":"REFUSED",claim);return !ok;}
