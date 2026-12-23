// Search for the boxes of program A in plain doubles.  No part of the proof.  usage: search_a 21.5 0.0125 12 W|F
// output: scheme rho1 rho2 y1 y2 e0 lam nu v value   (e0 = 1-t; in the box with rho1 = 0 everything is scaled by rho^(2/3); nu = 0 in scheme F, where it is not used)
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstdlib>
using namespace std;const int d=3;double US,ST;const double Y0=17./64;int K;long nb=0;
struct Pt{double om,w,W;};
double gm(double e,double nu,double a,double z1,double z2,int zsel){auto F=[&](double b){double k=2*sqrt(b*a),l=nu>1e8?e+b:2*nu-2*sqrt(max(0.,(nu-e)*(nu-b)));double z=zsel?z2:z1;double t=l-k*z;return b*z+(t>0?t*t/(4*k):0);};
 double lo=log(e*1e-3),hi=log(min(nu*.999999,e*300));const double gr=.6180339887;double x1=hi-gr*(hi-lo),x2=lo+gr*(hi-lo),f1=F(exp(x1)),f2=F(exp(x2));
 for(int i=0;i<14;i++){if(f1<f2){hi=x2;x2=x1;f2=f1;x1=hi-gr*(hi-lo);f1=F(exp(x1));}else{lo=x1;x1=x2;f1=f2;x2=lo+gr*(hi-lo);f2=F(exp(x2));}}return min(f1,f2);}
double val(bool win,double r1,double r2,double y1,double y2,double e0,double lam,double nu,double v){
 // integral over p in [0,P]^3 (or q), adaptively truncated at e>0
 bool sc=r1<=0;double f2=cbrt(r2);double P=M_PI;if(sc){P=0;while(true){P+=.05;if((1-cos(f2*P))/(f2*f2)/3>e0||f2*P>M_PI-.06)break;}}else{while(P>.06&&(1-cos(P-.05))/3>e0)P-=.05;}
 double kb=6*y2*r2*r2/US,b=1-r1*(2-v)+y2*r2/v;double Gu=r2*(1-r1)+y2*r2*r2;double M0,Mw;
 if(win){double m=min(4*Gu*Gu+9*kb,4*r2*r2);M0=2*Gu+r2*(1-2*r1)*(v+y2/v)+m+3*kb*b;Mw=(1-2*r1)*(1-2*r1);if(!sc)Mw-=0;}
 else{double q=(1-Y0)*v+(y2-Y0)/v+2*Y0-2+US/3;M0=(q>0?r2:r1)*q;Mw=1;} 
 if(sc)M0/=f2*f2;
 double z1=win?1-2*r2:1,z2=win?1-2*r1+3*kb:1;double J[2]={0,0};double h=P/K;static vector<double> nx,nw;static int nK=0;if(nK!=K){nK=K;nx.resize(K);nw.resize(K);for(int i=0;i<K;i++){double u=(i+.5)/K;nx[i]=pow(u,1.7);nw[i]=1.7*pow(u,.7);}double s=0;for(double q:nw)s+=q;for(double&q:nw)q*=K/s;}
 for(int i=0;i<K;i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){double m=(i==j&&j==k)?1:((i==j||j==k)?3:6);m*=nw[i]*nw[j]*nw[k];double p[3]={nx[i]*P,nx[j]*P,nx[k]*P};double om=0,oM=0,w=0;for(double q:p){if(sc){om+=(1-cos(f2*q))/(f2*f2)/3;oM+=q*q/6;w+=pow(sin(f2*q)/f2,2);}else{om+=(1-cos(q))/3;w+=pow(sin(q),2);}}if(!sc)oM=om;
  double e=e0-om;if(e<=0)continue;double M=6*(M0+Mw*oM-(win&&!sc?(min(4*Gu*Gu+9*kb,4*r2*r2))*om:0));if(M<1e-6)M=1e-6;for(int s=0;s<(win?2:1);s++)J[s]+=m*gm(e,win?nu:1e9,lam*w/M,z1,z2,s);}
 double vol=h*h*h/(M_PI*M_PI*M_PI);double Jm=max(J[0],J[1])*vol;
 double T;if(sc)T=e0-(1-y1)*f2-.75*lam*1-(win?2*nu*6*y2*r2/US:0)-Jm;else{T=1e9;for(double r:{r1,r2})for(double y:{y1,y2})T=min(T,e0-(1-y)*r-.75*lam*(1-r*(1-y))-(win?2*nu*6*y*r/US:0));T-=Jm/r1;}
 if(sc&&y2==1)T+=0;return T/e0;}
double search(bool win,double r1,double r2,double y1,double y2,double*x){double f=cbrt(r2),t=r1<=0?1:f*f;double bv=-1e9;double S[3][3]={{1.15,.33,2.2},{1.3,.45,1.5},{.9,.2,3.5}};double v=min(1.,win?sqrt(max(y2,.0004)):sqrt(max(y2-Y0,.0004)/(1-Y0)));
 for(int s=0;s<3;s++){double y[3]={S[s][0]*t,S[s][1]*t,S[s][2]*S[s][0]*t};y[0]=min(y[0],1.);double st[3]={.15*t,.06*t,.5*t};double g=val(win,r1,r2,y1,y2,y[0],y[1],y[2],v);
  for(int it=0;it<50;it++){bool im=false;for(int k=0;k<(win?3:2);k++)for(int sg=-1;sg<=1;sg+=2){double q[3]={y[0],y[1],y[2]};q[k]+=sg*st[k];if(q[0]<=.05*t||(r1>0&&q[0]>1)||q[1]<=.01*t||q[1]>1.33||q[2]<1.001*q[0])continue;double w=val(win,r1,r2,y1,y2,q[0],q[1],q[2],v);if(w>g+1e-7){g=w;y[k]=q[k];im=true;}}if(!im){for(int k=0;k<3;k++)st[k]*=.5;if(st[0]<.008*t)break;}}
  if(g>bv){bv=g;for(int k=0;k<3;k++)x[k]=y[k];}if(bv>ST*1.6)break;}
 x[3]=v;return bv;}
void rec(bool win,double r1,double r2,double y1,double y2,int dep){double x[4];double g=search(win,r1,r2,y1,y2,x);if(g>=ST){nb++;printf("%c %.17g %.17g %.17g %.17g %.8g %.8g %.8g %.8g %.5f\n",win?'W':'F',r1,r2,y1,y2,x[0],x[1],win?x[2]:0.,x[3],g);fflush(stdout);return;}
 if(dep>16){fprintf(stderr,"FAIL %d %g %g %g %g %g\n",win,r1,r2,y1,y2,g);return;}
 double a[4];double rm=r1>0?.5*(r1+r2):r2/2,ym=.5*(y1+y2);double gy=min(search(win,r1,r2,y1,ym,a),search(win,r1,r2,ym,y2,a)),gr=r1>0?min(search(win,r1,rm,y1,y2,a),search(win,rm,r2,y1,y2,a)):search(win,r1,rm,y1,y2,a);
 if(gy>=gr){rec(win,r1,r2,y1,ym,dep+1);rec(win,r1,r2,ym,y2,dep+1);}else{rec(win,r1,rm,y1,y2,dep+1);rec(win,rm,r2,y1,y2,dep+1);}}
int main(int c,char**v){if(c==3){US=21.3;char t;double r1,r2,y1,y2,a,b,n,vv,g;while(scanf(" %c %lf %lf %lf %lf %lf %lf %lf %lf %lf",&t,&r1,&r2,&y1,&y2,&a,&b,&n,&vv,&g)==10){printf("%c %g %g %.4f:",t,r1,y1,g);for(int k:{9,12,18,30,50}){K=k;printf(" %.5f",val(t=='W',r1,r2,y1,y2,a,b,n>0?n:1e9,vv));}printf("\n");}return 0;}US=atof(v[1]);ST=atof(v[2]);K=atoi(v[3]);bool win=v[4][0]=='W';double a[]={0,.001,.002,.004,.008,.016,.03,.06,.12,.25,.35,.44,.5};for(int i=0;i<12;i++)rec(win,a[i],a[i+1],win?0:Y0,1,0);fprintf(stderr,"%c boxes %ld\n",win?'W':'F',nb);}
