"""compare.py REFERENCE_FOLDER NEW_FOLDER PART... : the new logs against the stored ones, independent of the machine. Times and memory are dropped; the words must agree;
two numbers agree if they differ by at most 0.5 per cent or 1e-9 (whole numbers, that is sizes and counts, exactly; the spectra, floating point, up to the sign of the imaginary part). Every run proves its own bounds; this is a test, not a part of the proof."""
import sys,re
num=re.compile(r'[-+]?\d+(?:\.\d+)?(?:e[-+]?\d+)?')
def lines(f):
    out=[]
    for x in open(f):
        x=re.sub(r'[ ,]*\bmem \d+','',x);x=re.sub(r'[ ,]*\[?\b\d+s\b','',x);x=re.sub(r'\s*\b\d+MB\b\]?','',x);x=re.sub(r'asym \S+','',x);x=re.sub(r'(form in the block above the slack:|doubling|residual|difference|last|bigger|applications|rounding|paired with the other side|pairs|G \{|\(phi_j,psi_i\)|off-diagonal|overlaps).*','',x)
        if x.strip() and not x.startswith(('PART','##','  tail modes')): out.append(x.strip())
    return out
bad=0
for p in sys.argv[3:]:
    a,b=lines('%s/%s.log'%(sys.argv[1],p)),lines('%s/%s.log'%(sys.argv[2],p));n=0;err=[]
    if len(a)!=len(b): err.append('%d lines instead of %d'%(len(b),len(a)))
    for x,y in zip(a,b):
        if x.startswith('##'): continue
        if num.sub('#',x)!=num.sub('#',y): err.append('text: '+y[:150]);continue
        for s,t in zip(num.findall(x),num.findall(y)):
            n+=1;u,v=float(s),float(t);u,v=(abs(u),abs(v)) if p.startswith('SPEC') else (u,v);tol=5e-3*abs(u)+1e-9
            if (u!=v) if s.lstrip('+-').isdigit() and 'rom' not in x else abs(u-v)>tol: err.append('%s instead of %s in: %s'%(t,s,y[:120]))
    print('%s compared with the stored log: %d numbers, %s'%(p,n,'agree' if not err else 'DIFFERENT'));[print('     ',e) for e in err[:6]];bad+=len(err)
sys.exit(1 if bad else 0)
