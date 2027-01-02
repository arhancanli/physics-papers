/* Monte Carlo in continuous imaginary time for one spin 1/2 coupled by J s.S to an orbital of free electrons, in infinite volume.
   J s.S = (J/2) sum X(s->s') c*_s c_s' - (J/4) n.  The potential -J/4 goes into the free part. J>0: vertices (J/2) c_s' c*_s, J<0: (|J|/2) c*_s c_s'.
   In the occupation basis of the Lanczos chain, ordered (...,up),(..,down), every term is >= 0, so the weight is |det up||det down|.
   usage: worldline_mc TABLE J steps seed ; TABLE: beta, f, M, then M+1 values of <c(tau)c*> on [0,beta]. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#define K 400
static double *g,beta,f0;static int M;static uint64_t x;
static double rnd(void){x^=x>>12;x^=x<<25;x^=x>>27;return ((x*2685821657736338717ULL)>>11)*(1.0/9007199254740992.0);}
static double G(double t){double s=1;if(t<0){t+=beta;s=-1;}double y=t/beta*M;int i=(int)y;if(i>=M)i=M-1;if(i<0)i=0;return s*(g[i]+(y-i)*(g[i+1]-g[i]));}
static int afm;static double A[K*K];
static double ldet(int k,const double*t,const int*s,int sp){ /* log |det| for the spin sp; s[i]: state after vertex i */
  static int a[K],b[K];int n=0,m=0;for(int i=0;i<k;i++){if(s[i]==sp)a[n++]=i;if(s[(i+k-1)%k]==sp)b[m++]=i;}
  if(n!=m){fprintf(stderr,"BAD\n");exit(3);}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i*n+j]=a[i]==b[j]?(afm?1-f0:-f0):G(t[a[i]]-t[b[j]]);
  double L=0;for(int c=0;c<n;c++){int p=c;for(int r=c+1;r<n;r++)if(fabs(A[r*n+c])>fabs(A[p*n+c]))p=r;double q=A[p*n+c];if(q==0)return -1e300;
    if(p!=c)for(int j=c;j<n;j++){double z=A[p*n+j];A[p*n+j]=A[c*n+j];A[c*n+j]=z;}
    L+=log(fabs(q));for(int r=c+1;r<n;r++){double z=A[r*n+c]/q;if(z!=0)for(int j=c+1;j<n;j++)A[r*n+j]-=z*A[c*n+j];}}
  return L;}
static double W(int k,const double*t,const int*s){return k?ldet(k,t,s,0)+ldet(k,t,s,1):0;}
static int at(double tau,int k,const double*t,const int*s,int s0){if(!k)return s0;int lo=-1,hi=k;while(hi-lo>1){int m=(lo+hi)/2;if(t[m]<=tau)lo=m;else hi=m;}return s[lo<0?k-1:lo];}
static int cmp(const void*p,const void*q){double a=*(double*)p,b=*(double*)q;return a<b?-1:a>b;}
int main(int c,char**v){FILE*F=fopen(v[1],"r");if(fscanf(F,"%lf %lf %d",&beta,&f0,&M)!=3)return 2;g=malloc(sizeof(double)*(M+1));for(int i=0;i<=M;i++)if(fscanf(F,"%lf",g+i)!=1)return 2;
  double J=atof(v[2]);long N=atol(v[3]);x=88172645463325252ULL^(atoll(v[4])*1099511628211ULL);afm=J>0;double y=fabs(J)/2;
  static double t[K],u[K];static int s[K],w[K];int k=0,s0=0;double L=0;
  enum{B=20};double c1[B]={0},c2[B]={0},kk=0;long cnt[B]={0},kn=0;long warm=N/10;
  for(long it=-warm;it<N;it++){double r=rnd();
    if(r<.35){if(k<K-1){double tau=rnd()*beta;int sp=at(tau,k,t,s,s0),i=0;while(i<k&&t[i]<tau)i++;
        for(int j=0;j<i;j++){u[j]=t[j];w[j]=s[j];}u[i]=tau;w[i]=sp;for(int j=i;j<k;j++){u[j+1]=t[j];w[j+1]=s[j];}
        int kd=0;for(int j=0;j<=k;j++)kd+=w[j]==w[(j+k)%(k+1)];double l=W(k+1,u,w);
        if(rnd()<y*beta/kd*exp(l-L)){k++;for(int j=0;j<k;j++){t[j]=u[j];s[j]=w[j];}L=l;}}}
    else if(r<.7){int kd=0;for(int j=0;j<k;j++)kd+=s[j]==s[(j+k-1)%k];if(kd){int q=(int)(rnd()*kd),i=0;for(;i<k;i++)if(s[i]==s[(i+k-1)%k]&&q--==0)break;
        int sp=s[i];for(int j=0;j<i;j++){u[j]=t[j];w[j]=s[j];}for(int j=i+1;j<k;j++){u[j-1]=t[j];w[j-1]=s[j];}double l=W(k-1,u,w);
        if(rnd()<kd/(y*beta)*exp(l-L)){k--;for(int j=0;j<k;j++){t[j]=u[j];s[j]=w[j];}if(!k)s0=sp;L=l;}}}
    else if(r<.95){if(k){int i=(int)(rnd()*k);s[i]^=1;double l=W(k,t,s);if(rnd()<exp(l-L))L=l;else s[i]^=1;}}
    else{s0^=1;for(int j=0;j<k;j++)s[j]^=1;}
    if(it>=0&&it%10==0){int b=(int)((double)it/N*B);double m=0;if(k){for(int j=0;j<k;j++){double e=(j+1<k?t[j+1]:t[0]+beta)-t[j];m+=s[j]?-e:e;}}else m=beta;
      c1[b]+=m*m/(4*beta);double z=0;{static double e[2*K+2];int ne=0;e[ne++]=0;for(int j=0;j<k;j++){e[ne++]=t[j];e[ne++]=fmod(t[j]+beta/2,beta);}e[ne++]=beta;qsort(e,ne,sizeof(double),cmp);
        for(int j=0;j+1<ne;j++){double m1=.5*(e[j]+e[j+1]);z+=(e[j+1]-e[j])*(at(m1,k,t,s,s0)==at(fmod(m1+beta/2,beta),k,t,s,s0)?1:-1);}}c2[b]+=z/(4*beta);cnt[b]++;kk+=k;kn++;}
  }
  double a=0,d=0,a2=0,d2=0;for(int b=0;b<B;b++){double p=c1[b]/cnt[b],q=c2[b]/cnt[b]*beta*beta;a+=p/B;a2+=p*p/B;d+=q/B;d2+=q*q/B;}
  printf("%.5g %.2g %.5g %.2g %.3g\n",a,sqrt(fabs(a2-a*a)/(B-1)),d,sqrt(fabs(d2-d*d)/(B-1)),kk/kn);return 0;}
