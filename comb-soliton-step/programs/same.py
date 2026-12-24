# Do the three programs speak about the same pulse?  For every point of program 3 and for one point of every interval of program 2 the distance to the
# approximate pulse of program 1 plus the certified radius is compared with the uniqueness radius of program 1 (norm |U|+|W| in l1). usage: same.py FOLDER POINTS.npz [B.npz POINT.npz]
import sys, os, json, glob, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
F=sys.argv[1]; big=len(sys.argv)>3
os.environ['NN']='430' if big else '180'; os.environ['MBMAX']='600'
if big: os.environ['FF']='6.8'
import step as S
def d2(a,b): m=max(len(a),len(b)); a=np.concatenate([a,np.zeros(m-len(a))]); b=np.concatenate([b,np.zeros(m-len(b))]); return 2*S.l1(a-b)*(1+1e-9)+1e-13
ok=True
def say(n,g,R):
    global ok; good=bool(g<=R); ok=ok and good; print('%-8s distance + radius %.2e  uniqueness radius %.2e  %s'%(n,g,R,'same pulse' if good else 'NOT DECIDED'))
if big:
    q=np.load(sys.argv[2]); p=np.load(sys.argv[3]); t=float(q['z_B'])-float(p['z0']); assert abs(t)<=float(p['h']); say('B',d2(S.polyeval(p['U'],t),q['u_B'])+float(q['r_B']),float(p['R']))
else:
    import arc as C
    T=[]
    for s in 'CDEABF':
        L=[json.loads(l) for l in open(F+'/logs/sweep_%s.jsonl'%s)]; q=np.load(F+'/data/sweep_%s.npz'%s); T+=[(t['z0'],t['h'],t['R'],U) for t,U in zip(L,q['U'])]
    a=np.load(F+'/data/arc_fold.npz'); O=[dict(U=a['U'][i],Z=a['Z'][i],h=float(a['h'][i]),R=float(a['R'][i]),t=a['t'][i],sign=int(a['sign'][i])) for i in range(len(a['h']))]
    def test(n,z,u,r,sg):
        if z<=9.625 and sg<=0 or z<5:
            t=[t for t in T if abs(z-t[0])<=t[1]][0]; say(n,d2(S.polyeval(t[3],z-t[0]),u)+r,t[2]); return
        u=np.concatenate([u,np.zeros(S.n,complex)])[:S.n]; b=[(C.glue(z,u,r,o),o) for o in O if o['sign']==(sg or -1)]; g,o=min(b,key=lambda x:x[0][2]/x[1]['R'] if abs(x[0][0])+x[0][1]<=x[1]['h']/2 else 9e9); say(n,g[2],o['R'])
    q=np.load(sys.argv[2])
    for k in q.files:
        if k[:2]=='z_': n=k[2:]; test(n,float(q[k]),q['u_'+n],float(q['r_'+n]),1 if n[0]=='u' else 0)
    if glob.glob(F+'/logs/lyap_*.jsonl'):
        os.environ['NN']='145'; os.environ['NU']='420'; import lyap as Y
        A0,B0=Y.pulse(6.)
        for f in sorted(glob.glob(F+'/logs/lyap_*.jsonl')):
            o=json.loads(open(f).readline()); z=o['z0']
            if o['sup']>6: continue                       # the interval at f=6.8
            A,B=A0,B0; m=int(abs(z-6)/.1)+1
            for i in range(1,m+1): A,B=Y.newton(A,B,6+(z-6)*i/m)
            test(os.path.basename(f)[5:-6],z,A+1j*B,2*o['supr'],0)
print('RESULT same','OK' if ok else 'FAIL')
