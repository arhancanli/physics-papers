/* M_k[b] += F_l(k) conj(Q_l[b]) Q_l[b+k] for all diagonals k = -(n-1)..n-1 and all b with b>=0, b+k>=0, 2b+k <= n-1; two tables */
#include <pthread.h>
typedef struct{long nl,n,id,nth;const double*q,*f,*g;double*m,*d;}job;
static void*work(void*p){job*j=p;long n=j->n,nd=2*n-1;
 for(long s=j->id;s<nd;s+=j->nth){long k=s-(n-1),b0=k<0?-k:0,b1=(n-1-k)/2; if(b1>n-1)b1=n-1;
  double*restrict mr=j->m+2*n*s,*restrict mi=mr+n,*restrict dr=j->d+2*n*s,*restrict di=dr+n;
  for(long l=0;l<j->nl;l++){const double*restrict qr=j->q+2*n*l,*restrict qi=qr+n;double fr=j->f[2*(l*nd+s)],fi=j->f[2*(l*nd+s)+1],gr=j->g[2*(l*nd+s)],gi=j->g[2*(l*nd+s)+1];
   for(long b=b0;b<=b1;b++){double r=qr[b]*qr[b+k]+qi[b]*qi[b+k],i=qr[b]*qi[b+k]-qi[b]*qr[b+k];
    mr[b]+=r*fr-i*fi;mi[b]+=r*fi+i*fr;dr[b]+=r*gr-i*gi;di[b]+=r*gi+i*gr;}}}
 return 0;}
void diag_add(long nl,long n,long nth,const double*q,const double*f,const double*g,double*m,double*d){pthread_t t[64];job j[64];
 for(long i=0;i<nth;i++){j[i]=(job){nl,n,i,nth,q,f,g,m,d};pthread_create(t+i,0,work,j+i);}for(long i=0;i<nth;i++)pthread_join(t[i],0);}
