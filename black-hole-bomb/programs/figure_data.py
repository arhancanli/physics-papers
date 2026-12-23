#!/usr/bin/env python3
"""coordinates of the figure from data/rate_polynomials.json: Im w*(a, s Om)=sum_j c_j T_j((s-s0)/h) on the piece |s-s0|<=h"""
import json, math, os
HERE=os.path.dirname(os.path.abspath(__file__)); D=json.load(open(HERE+'/data/rate_polynomials.json'))
def rate(a,s):
    p=[p for p in D[a] if abs(s-p['s0'])<=p['h']*(1+1e-6)][0]; x=max(-1,min(1,(s-p['s0'])/p['h'])); return sum(c*math.cos(j*math.acos(x)) for j,c in enumerate(p['cheb']))
Om=lambda a:a/(2*(1+math.sqrt(1-a*a)))
if __name__=='__main__':
    for a in ('0.9','0.95','0.99','0.997'): print(a,' '.join('(%.4f,%.4f)'%(s*Om(float(a)),1e7*rate(a,s)) for s in [.8+.0062*i for i in range(41)] if 1e7*rate(a,s)>-.9))
