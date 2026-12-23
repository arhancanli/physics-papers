"""usage: check_cover.py P1.jsonl P2.jsonl   Do the statements proved by BOTH programs cover everything Section 6 of the paper needs?"""
import json,sys
key=lambda d:(d['m'],d['K'],d['a'],d['b'],d['g'],d['neg'],d.get('rho'))
one={key(d) for d in map(json.loads,open(sys.argv[1])) if d.get('ok') is True}; two={key(d) for d in map(json.loads,open(sys.argv[2])) if d.get('ok2') is True}
S=one&two
def cov(m,n,a,b):
    x=a
    for lo,hi in sorted((k[2],k[3]) for k in S if k[0]==m and k[4]==0 and k[5]==n and k[6] is None):
        if lo<=x: x=max(x,hi)
    return x>=b
has=lambda *k:any((q[0],q[2],q[3],q[4],q[5],q[6])==k for q in S)
need={'m=1 decay':cov(1,0,0.,53.55859375),'m=1 growth':cov(1,1,53.56640625,66.),'square g=-1':has(1,51.5625,55.5625,-1.,1,2.),'square g=1':has(1,51.5625,55.5625,1.,0,2.),
 'upper point':has(1,54.0625,54.0625,.1015625,1,None),'lower point':has(1,53.0625,53.0625,-.1015625,0,None)}
need.update({'m=%d'%m:cov(m,0,0.,54.) for m in [0]+list(range(2,52))})
print('statements: program 1 %d, program 2 %d, both %d'%(len(one),len(two),len(S))); print('missing:',[k for k,v in need.items() if not v])
print('RESULT','theorem covered by both programs, OK' if all(need.values()) else 'NOT COVERED')
