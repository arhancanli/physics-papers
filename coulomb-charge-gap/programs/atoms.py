# Runs atoms.c (one process at a time). usage: python3 atoms.py FOLDER   (FOLDER holds the compiled programs atoms and atoms32)
# T = 0.3. Energies in the units of the model. I = E(1)-E(2), A = max((E(2)-E(n))/(n-2)) for one atom on 21 points.
import os, subprocess, sys
B=sys.argv[1]; os.environ['T']='0.3'; mem=0; ok=True
def E(G,M,p,N,walls=0,hole=-1):
    global mem
    u,d=((N+1)//2,N//2) if hole<0 else (M,M-1)
    for b in ('atoms','atoms32'):
        o=subprocess.run([os.path.join(B,b)]+[str(x) for x in (G,M,p,u,d,walls,hole,250)],capture_output=True,text=True).stdout.split()
        if o and o[0]!='toolarge': mem=max(mem,int(o[3][:-2])); return float(o[0])
    raise SystemExit('too large')
at=[0.]+[E(0,1,21,n) for n in (1,2,3,4)]; I=at[1]-at[2]; A=max(at[2]-at[3],(at[2]-at[4])/2,0.)
print('ATOM E(1..4) = %s, I = %.5f, A = %.5f'%(' '.join('%.5f'%x for x in at[1:]),I,A))
d=.2*(I-A); e1={}
for G,name in ((0,'line'),(1,'circle')):
    for p,Ms in ((3,(2,3,4)),(5,(2,3)),(7,(2,3)),(9,(2,3))):
        for M in Ms:
            if G and p==9: continue
            N0=2*M; e0=E(G,M,p,N0); c=E(G,M,p,N0,1); em=E(G,M,p,N0-1); ch=E(G,M,p,N0-1,1,M//2); q=p
            if q not in e1: e1[q]=(E(0,1,q,1),E(0,1,q,2,1))
            a1,a2=e1[q]; t=(c-e0)/M; ok&=t>0
            s='%-6s spacing %d atoms %d: tunnelling per atom %.2e, interaction per atom behind walls %+.2e; one electron missing: with tunnelling %+.5f, behind walls %+.5f'%(name,p,M,t,(c-M*a2)/M,em-e0-I,ch-c-(a1-a2))
            if M==2 or (M==3 and p<=5):
                X={N:E(G,M,p,N) for N in range(3*M+1)}; m=[min((X[N]-l*N)-(e0-l*N0) for N in X if N!=N0) for l in (-I+d,-A-d)]; s+='; margins %+.4f %+.4f'%tuple(m)
                if p>=5: ok&=min(m)>0
            print(s,flush=True)
print('RESULT','PASS' if ok else 'FAIL'); print('largest memory of one run %d MB'%mem,file=sys.stderr)
