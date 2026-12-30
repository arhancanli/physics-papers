#!/usr/bin/env python3
# Twist (det T < 0) and absence of resonances up to order 4 for EVERY exact linear trap (q_z=0) of the region, by adaptive bisection.
# usage: twist_region.py A|B OUT q_lo q_hi N_q kap_lo kap_hi N_a dmax part parts [seconds]    region: kap_lo q^2<=a_z<=kap_hi q^2, 0<=delta<=dmax q^2, a_x=-a_z/2+delta, a_y=-a_z/2-delta
# program A: floquet_iv.data + twist (second-order perturbation theory, 200 bits). program B: b_floquet + b_normal mode 1 (Lie transform, outward padded doubles).
# In both the only resonance of order <=4 that is left open is beta_x=beta_y; for q_z=0 it occurs exactly when delta=0 (beta is strictly increasing in a).
import sys, os, re, subprocess, time
from fractions import Fraction as Fr
os.environ["MODES"]="3"; sys.dont_write_bytecode=True
here=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,here)
from guard import guard; guard()
prog,out,ql,qh,Nq,kl,kh,Na,dm,part,parts=sys.argv[1:12]; Nq,Na,part,parts=map(int,(Nq,Na,part,parts)); limit=float(sys.argv[12]) if len(sys.argv)>12 else 1e9
kl,kh,dm=Fr(kl),Fr(kh),Fr(dm); HOLD=os.environ.get("STOPFILE") or "/nonexistent/stop"
if prog=="A": import floquet_iv as F; from flint import arb
else: import b_floquet as F; BIN=os.path.join(os.environ["BINDIR"],"b_normal")
def grid(a,b,N,dig):
    a,b=Fr(a),Fr(b); return [a]+[Fr(round((a+(b-a)*i/N)*10**dig),10**dig) for i in range(1,N)]+[b]
def pause(i):   # nothing is computed while the stop file exists or the load is high
    w=0
    while os.path.exists(HOLD) or os.getloadavg()[0]>=48:
        time.sleep(10); w+=1
        if w>360: print("STOPPED: stop file, block",i); sys.exit(75)
def dec(x): return "%.17g"%float(x)
def par(c):
    q0,q1,a0,a1,d0,d1=c; up=lambda x: float(x)*(1+1e-9)+1e-15
    azc=float((a0+a1)/2); azw=up(max(Fr(azc)-a0,a1-Fr(azc))/Fr(azc)); xc,yc=float(-(a0+a1)/4+(d0+d1)/2),float(-(a0+a1)/4-(d0+d1)/2); w=up((a1-a0)/4+(d1-d0)/2)
    qc=float((q0+q1)/2); qw=up(max(Fr(qc)-q0,q1-Fr(qc))/Fr(qc)); return [dec(x) for x in (azc,azw,xc,w,yc,w,qc,qw)]+["0"]
KS=[(i,j,l) for i in range(-4,5,2) for j in range(-4,5,2) for l in range(-4,5) if 0<abs(i)+abs(j)+abs(l)<=4]
def testA(c):
    try: a,rho,R=F.data(3,*par(c)); T,det,md=F.twist(3,a,rho,R)
    except AssertionError: return None
    if not det<0: return None
    m0=9.
    for k in KS:
        for m in range(-3,4):
            if m==0 and k[2]==0 and k[0]==-k[1]: continue
            v=sum((k[j]*R[j][0] for j in range(3)),arb(2*m))
            if v.contains(0): return None
            m0=min(m0,float(abs(v).lower())*(1-1e-12))
    return float(arb(det).upper()),m0
def testB(c):
    try: F.run(out+".in",*par(c),raw=True)
    except (AssertionError,RuntimeError): return None
    while True:
        r=subprocess.run([BIN,out+".in","4","3","1"],capture_output=True,text=True).stdout
        if "REFUSED" not in r: break
        pause(-1)   # the program refused: nothing was computed; same box again later
    if "RESULT b_normal twist OK" not in r: return None
    return -float(re.search(r"-det T' >= (\S+)",r).group(1)),float(re.search(r"beta_y\): (\S+)",r).group(1))
test=testA if prog=="A" else testB
def split(c):
    q0,q1,a0,a1,d0,d1=c; q=float(q0); w=(2.5*float(q1-q0)/q,3.75*float(a1-a0)/q**2+.5*float((a1-a0)/a0),2.5*float(d1-d0)/q**2); i=2*w.index(max(w)); m=(c[i]+c[i+1])/2; m=Fr(round(m*10**14),10**14)
    a=list(c); b=list(c); a[i+1]=m; b[i]=m; return tuple(a),tuple(b)
done=set()
if os.path.exists(out):
    for l in open(out):
        v=l.split()
        if v and v[0]=="BLOCK": done.add(tuple(v[1:7]))
f=open(out,"a"); t0=time.time(); Q=grid(ql,qh,Nq,6); blocks=[]
for q0,q1 in zip(Q,Q[1:]):
    A=grid(kl*q0*q0,kh*q1*q1,Na,9)
    for a0,a1 in zip(A,A[1:]): blocks.append((q0,q1,a0,a1,Fr(0),dm*q1*q1))
for i,bl in enumerate(blocks):
    if i%parts!=part or tuple(map(str,bl)) in done: continue
    st=[(bl,0)]; n=0; worst=-9.; md=9.
    while st:
        pause(i)
        if time.time()-t0>limit: print("TIME LIMIT in block",i,"leaves so far",n,"open",len(st)); sys.exit(3)
        c,dp=st.pop(); r=test(c)
        if r is None:
            if dp>40: f.write("FAIL "+" ".join(map(str,c))+"\n"); print("RESULT twist_region",prog,"FAIL at",list(map(float,c))); sys.exit(1)
            st+=[(x,dp+1) for x in split(c)]
        else: n+=1; worst=max(worst,r[0]); md=min(md,r[1])
    f.write("BLOCK %s leaves %d detT<= %.4g resonance_distance>= %.4g\n"%(" ".join(map(str,bl)),n,worst*(1-1e-3),md*(1-1e-3))); f.flush()
print("RESULT twist_region",prog,"part",part,"of",parts,"OK, %.0f s"%(time.time()-t0))
