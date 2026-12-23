# driver for worm: one process at a time; waits (at most 10 min) for load < 48 and free memory >= 35 % before each point. argv: binary plan
import subprocess,sys,time,re,os
b,plan=sys.argv[1:3]; t0=time.time(); print('START',time.ctime(),flush=True)
P={'check':[(1,3,6,1.5,2.0,1)],
 'd3':[(3,L,k*L,.3*L,r,1) for k in (4,8) for L in (4,6,8) for r in (4.7,4.9,5.1,5.3)],
 'd2':[(2,L,k*L,.4*L,r,1) for k in (4,8) for L in (6,10,16) for r in (2.7,2.85,3.0)],
 'd2b':[(2,L,6*L,.4*L,r,1) for L in (12,24) for r in (2.75,2.82,2.89)],
 'd3b':[(3,L,k*L,.3*L,r,1) for k in (6,) for L in (6,12) for r in (4.823,4.95,5.05)]}[plan]
def ok():
    f=int(re.search(r'(\d+)%',subprocess.run(['memory_pressure'],capture_output=True,text=True).stdout.splitlines()[-1]).group(1)); return os.getloadavg()[0]<48 and f>=35
for i,(d,L,M,be,r,s) in enumerate(P):
    w=time.time()
    while not ok():
        if time.time()-w>600: print('RESULT stopped: machine busy at point',i); sys.exit(1)
        time.sleep(15)
    print(subprocess.run([b,str(d),str(L),str(M),'%.6f'%be,str(r),str({'d3b':900_000_000,'d2b':1_600_000_000}.get(plan,400_000_000)),str(1000+i)],capture_output=True,text=True).stdout.strip(),flush=True)
print('RESULT done %.0f s'%(time.time()-t0))
