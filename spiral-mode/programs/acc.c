/* accumulate M[b][a] += w conj(Q[l][b]) Q[l][a] F[l][a-b+off] for two tables F,F1; only b+a<=n-1 (persymmetry k(-a,-b)=k(b,a)) */
#include <pthread.h>
#include <stdlib.h>
typedef struct{int nl,n,id,nth;const double*Qr,*Qi,*Fr,*Fi,*Gr,*Gi;double*M;double w,cut;}job;
static void*run(void*p){job*j=p;int n=j->n,off=n-1;
 for(int b=j->id;b<n;b+=j->nth){double*restrict mr=j->M+4L*n*b,*restrict mi=mr+n,*restrict gr=mi+n,*restrict gi=gr+n;int top=n-b;
  for(int l=0;l<j->nl;l++){const double*restrict qr=j->Qr+(long)l*n,*restrict qi=j->Qi+(long)l*n;double cr=j->w*qr[b],ci=-j->w*qi[b];
   if(cr*cr+ci*ci<j->cut)continue;long o=(long)l*(2*n-1)+off-b;const double*restrict fr=j->Fr+o,*restrict fi=j->Fi+o,*restrict hr=j->Gr+o,*restrict hi=j->Gi+o;
   for(int a=0;a<top;a++){double r=cr*qr[a]-ci*qi[a],i=cr*qi[a]+ci*qr[a];mr[a]+=r*fr[a]-i*fi[a];mi[a]+=r*fi[a]+i*fr[a];gr[a]+=r*hr[a]-i*hi[a];gi[a]+=r*hi[a]+i*hr[a];}}}
 return 0;}
void acc(int nl,int n,int nth,const double*Qr,const double*Qi,const double*Fr,const double*Fi,const double*Gr,const double*Gi,double*M,double w,double cut){
 pthread_t t[16];job j[16];for(int k=0;k<nth;k++){j[k]=(job){nl,n,k,nth,Qr,Qi,Fr,Fi,Gr,Gi,M,w,cut};pthread_create(t+k,0,run,j+k);}for(int k=0;k<nth;k++)pthread_join(t[k],0);}
