#!/usr/bin/env python3
"""The two points that fix the sign of Im w* in the region theorems: both programs certify the mode at a=0.99 for mu=0.42 (growth) and mu=0.449
(decay), and the mode lies in the disc of its cell in the data of F1 and F2 and in the disc |nu-nu_ref|<0.05 of program O."""
import json, os, points as P, region_f1 as R1, region_o as O
from flint import arb, acb, ctx
HERE=os.path.dirname(os.path.abspath(__file__)); cf=json.load(open(HERE+'/data/nu_ref.json'))['cf']; bad=0
for mu,sign in (('0.42',1),('0.449',-1)):
    z=P.find('0.99',mu,1); re,im=P.dec(z[0]),P.dec(z[1]); ok=[d('0.99',mu,1,re,im)[0] for d in (P.discW,P.discF)]; ctx.dps=50
    w=acb(arb(re),arb(im)); m=arb(mu); k=(m*m-w*w).sqrt(); nu=(2*w*w-m*m)/k; nu=complex(float(nu.real.mid()),float(nu.imag.mid())); b=(1-.99**2)**.5; Om=.99/2/(1+b); s=float(mu)/Om; res=[]
    for f in ('region_f1','region_f2'):
        row=[r for r in map(json.loads,open(HERE+'/data/%s.jsonl'%f)) if r['bL']<b<r['bR']][0]; C=[c for c in row['cells'] if abs(s-c['s'])<=.75*c['H'][1]]
        d=[abs(nu-R1.ref(c,b,s)) for c in C]; res.append(bool(C) and all(x+1e-6<c['rho'] for x,c in zip(d,C))); print('mu=%s %s: |nu-ref|=%s in discs of radius %s'%(mu,f,' '.join('%.1e'%x for x in d),' '.join('%.3f'%c['rho'] for c in C)))
    d=abs(nu-O.nu_ref(cf,float(mu),2*Om)); res.append(d+1e-6<.05); good=all(ok) and all(res) and float(im)*sign>0; bad+=not good
    print('a=0.99 mu=%s mu/Om=%.6f Im w=%.10e  W, F: %s, |nu-nu_ref|=%.1e, in the discs of F1, F2, O: %s'%(mu,s,float(im),ok,d,res))
print('RESULT signs %s'%('FAIL' if bad else 'OK'))
