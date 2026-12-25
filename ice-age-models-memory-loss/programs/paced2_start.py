# Paced model: bounds for all solutions started at any time between 50990 and 2000 ka from v in [0,10], in either state (uses the node values and cell ranges of paced2.py). usage: paced2_start.py TABLE.gz
import sys, numpy as np, gzip
src=open(sys.argv[0].replace('paced2_start','paced2')).read(); KM=50990
src=src.split("def solve(")[0].replace("START=2000; M=24","START=%d; M=8"%KM).replace("k>2600: break","k>%d: break"%(KM+2)).replace("m=mp.fsum(Wl)/2601; s=mp.sqrt(mp.fsum((x-m)**2 for x in Wl)/2601)","m=mp.fsum(Wl[:2601])/2601; s=mp.sqrt(mp.fsum((x-m)**2 for x in Wl[:2601])/2601)")
exec(src)
(tl,th),(gl,gh),(dl,dh),(i0l,i0h),(vl,vh)=(8.87,9.13),(29.6,30.4),(11.8,12.2),(-.015,.015),(4.94,5.07)
Al,Ah,Gl,Gh,Dl,Dh=1/th-1e-14,1/tl+1e-14,1/gh-1e-14,1/gl+1e-14,1/dh-1e-14,1/dl+1e-14
a,b,c,d=0.,10.,0.,10.; lo,hi=0.,10.
for k in range(N):
    if age(k)<2000: break
    a=min(a,0.);b=max(b,10.);c=min(c,0.);d=max(d,10.)          # new starts
    x,y=float(IL[k]),float(IU[k]); ag1=h*(Gl-max(Al*y,Ah*y)); ag2=h*(Gh-min(Al*x,Ah*x)); f1,f2=-h*max(Al*y,Ah*y),-h*min(Al*x,Ah*x)
    B=min(b,vh-x) if x>=i0h else b; g=(a+ag1,B+ag2) ; dn=(min(c,c*(1-Dh*h))+f1-1e-3*0,max(d*(1-Dl*h+(Dh*h)**2),0)+f2) ; w=Dh*h*h*Ah*max(abs(x),abs(y))
    G=[g]; D=[]
    if y>=i0l: D.append((min(dn[0],c)-w,dn[1]+w)); 
    if y>=i0l and b+y+abs(ag2)>vl: s0=max(a,vl-y-abs(ag2)); D.append((min(s0*(1-Dh*h),s0)+min(f1,0)-w,b+max(ag2,0)+w))
    if x<i0h: G.append((min(c,c*(1-Dh*h))+min(f1,ag1,0)-w,d+max(f2,ag2,0)+w))
    a,b=min(q[0] for q in G)-PAD,max(q[1] for q in G)+PAD
    if D: c,d=min(q[0] for q in D)-PAD,max(q[1] for q in D)+PAD
    else: c,d=1e9,-1e9
    lo,hi=min(lo,a,c),max(hi,b,d)
print('RESULT hull of all solutions started between %d and 2000 ka: [%.3f,%.3f] %s'%(KM,lo,hi,'PASS' if lo>-10 and hi<18 else 'FAIL'))
