# reads the logs of one run, tests them, prints the table of Section 6 and the points of the figure; damaged runs must be refused
import os,re,sys,math
O=os.environ['OUT']; H=os.path.dirname(os.path.abspath(__file__)); rd=lambda n: open(os.path.join(O,n)).read(); bad=0
def ok(c,t):
    global bad
    print(('ok    ' if c else 'FAIL  ')+t); bad+=not c
S=1.5967256193112914593652429
def ivB(n): m=re.search(r's in \[([\d.]+), ([\d.]+)\]',rd(n)); return float(m[1]),float(m[2])
def ivA(n):
    m=re.search(r' s = \[([\d.]+) \+/- ([\d.e+-]+)\]',rd(n)); return (float(m[1]),float(m[2])) if m else None
b=ivB('cert_b.log'); ok(abs(b[0]-S)<1e-15 and abs(b[1]-S)<1e-15,'certificate B encloses s = %.16f'%S)
a=ivA('cert_a.log'); ok(a and abs(a[0]-S)<=a[1]+1e-15 and a[1]<1e-14,'certificate A: %s'%(a,)); ok('44 of 44' in rd('cert_a.log'),'44 shells of A and B equal as exact rationals')
def control(name,refused): 
    global bad
    print('CONTROL %s: %s'%(name,'refused' if refused else 'ACCEPTED')); bad+=not refused
control('exchange enlarged by one per cent',abs(ivB('c_exch.log')[0]-S)>1e-3)
control('one shell changed by 1e-6',abs(ivB('c_shell.log')[0]-S)>1e-3)
x=ivA('c_3j.log'); control('one wrong 3j weight',(x is None or abs(x[0]-S)>1e-3) and '1 of 30' in rd('c_3j.log'))
f=[float(v) for v in re.findall(r' s ([\d.]+)$',rd('shells.log'),re.M)]; ok(len(f)==6 and max(abs(v-S) for v in f)<1e-11,'third program: largest distance %.1e'%max(abs(v-S) for v in f))
g=re.search(r'direct ([\d.]+) exch ([\d.]+)',rd('shells.log')); D,X=float(g[1]),float(g[2]); control('exchange left out',abs(D-S)>1e-3); control('exchange counted for both spins',abs(D-2*X-S)>1e-3)
Q=lambda Z,om: Z-math.sqrt(om*8/3)                      # omega = (3/8)(Z-s)^2 hartree
hf={int(m[1]):(float(m[2]),float(m[3]),float(m[4])) for m in re.finditer(r'^Z (\d+) E (-[\d.]+) E/T (-[\d.]+) .*relaxed omega ([\d.]+)',rd('atoms.log'),re.M)}
ok(len(hf)==11 and all(abs(v[1]+1)<2e-5 for v in hf.values()),'Hartree-Fock: 11 atoms, virial ratio -1 within 2e-5')
sh={int(m[1]):float(m[2]) for m in re.finditer(r'^Z (\d+) LDA nonrel [\d.]+ shift KL3 ([\d.]+)',rd('shift.log'),re.M)}
ok(len(sh)==9,'relativistic shifts: 9 atoms')
er=[abs(float(v)) for v in re.findall(r'kappa -?\d error (\S+)',rd('shift.log'))]; ok(len(er)==3 and max(er)<1e-4,'Dirac levels of the ion Z = 29: largest error %.1e hartree'%max(er))
me={}
for l in open(os.path.join(H,'measured.txt')):
    if l[0]!='#' and l.strip(): z,e,t,v=l.split(); me[int(z)]=(e,float(v)/27.211386)
tf={int(m[1]):float(m[2]) for m in re.finditer(r'^Z= *(\d+) .* s\(Z\)=([\d.]+)',rd('tfmodel.log'),re.M)}; tq={z:z*(1-math.sqrt(1-2*v/z)) for z,v in tf.items()}
print('TABLE  Z  measured | measured minus relativity | Hartree-Fock | Hartree-Fock + shift - measured in units alpha^2 Z^3')
for z in sorted(sh):
    if z in me: print('TABLE %3d %s %.3f | %.3f | %s | %s'%(z,me[z][0],Q(z,me[z][1]),Q(z,me[z][1]-sh[z]),'%.3f'%Q(z,hf[z][2]) if z in hf else '-','%.2f'%((hf[z][2]+sh[z]-me[z][1])*137.036**2/z**3) if z in hf else '-'))
dd=[Q(z,me[z][1]-sh[z])-Q(z,hf[z][2]) for z in sh if z in hf and z in me and z<=29]; ok(max(map(abs,dd))<.03,'measured minus relativity against Hartree-Fock, Z <= 29: largest difference %.3f'%max(map(abs,dd)))
cr={int(m[1]):(float(m[2]),float(m[3])) for m in re.finditer(r'^Z (\d+) omega ([\d.]+) .* shift KL3 ([\d.]+)',rd('crosscheck.log'),re.M)}
e1=[abs(Q(z,cr[z][0])-Q(z,hf[z][2])) for z in cr]; e2=[abs(Q(z,me[z][1]-cr[z][1])-Q(z,me[z][1]-sh[z])) for z in cr if z in me and z in sh]
ok(len(e1)==5 and len(e2)==4 and max(e1)<.0015 and max(e2)<.003,'second program for finite Z: s differs by at most %.4f (Hartree-Fock) and %.4f (measured minus relativity)'%(max(e1),max(e2)))
h=[Q(z,hf[z][2]) for z in sorted(hf)]; ok(all(p<q for p,q in zip(h,h[1:])) and h[0]<1<h[1],'Hartree-Fock value grows with Z and passes 1 between Z = 10 and Z = 18')
t=[tq[z] for z in sorted(tq)]; ok(len(t)==8 and all(p<q for p,q in zip(t,t[1:])) and t[-1]<S,'Thomas-Fermi model grows with Z and stays below s')
c=lambda d: ' '.join('(%d,%.4f)'%(z,d[z]) for z in sorted(d))
print('FIG measured',c({z:Q(z,v[1]) for z,v in me.items()})); print('FIG corrected',c({z:Q(z,me[z][1]-sh[z]) for z in sh if z in me})); print('FIG hf',c({z:Q(z,v[2]) for z,v in hf.items()})); print('FIG tf',c(tq))
print('RESULT ok' if not bad else 'RESULT bad')
