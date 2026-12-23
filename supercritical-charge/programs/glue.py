"""gluing: the boxes of a program cover the whole range without gaps, neighbouring energy boxes overlap; constants per cell, rounded outward"""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys,glob,math; D=HERE+'/logs/'
END={'1sA':(169.70645,181.0,169.70646),'2pA':(182.62683,189.0,182.62685),'1sF':(169.68358,181.0,169.6836),'2pF':(182.15348,189.0,182.1535)}
START2={'1sA':169.74,'2pA':182.66,'1sF':169.72,'2pF':182.19}
def load(p,key):
    B=[]
    for f in sorted(glob.glob(f'{D}p{p}/{key}_*.boxes')):
        assert any(l.startswith('RESULT') for l in open(f[:-5]+'log')),f+' unfinished'
        B+=[l.split() for l in open(f)]
    return [[float(x) for x in b[:6]] for b in B]
bad=0; W={}
for p in (1,2):
    for key,(a,b,zc) in END.items():
        B=load(p,key); gaps=sum(B[i][1]!=B[i+1][0] for i in range(len(B)-1)); ov=sum(not(max(B[i][2],B[i+1][2])<min(B[i][3],B[i+1][3])) for i in range(len(B)-1))
        ok=gaps==0 and ov==0 and B[-1][1]==b and B[0][0]==(a if p==1 else START2[key]); bad+=not ok
        c1=math.floor(min(x[4] for x in B)*1e4)/1e4; c2=math.ceil(max(x[5] for x in B)*1e4)/1e4; W[p,key]=B
        print(f"program {p} {key}: Z from {B[0][0]} to {B[-1][1]}, boxes {len(B)}, gaps {gaps}, neighbouring energy boxes without overlap {ov}, {c1:.4f} <= -Im E*/T <= {c2:.4f} {'OK' if ok else 'BAD'}")
print("cells: Z from, program 1 c1 c2, program 2 c1 c2")
for key in END:
    cells={}
    for p in (1,2):
        for x in W[p,key]:
            for q in range(int(x[0]),math.ceil(x[1])):
                c=cells.setdefault(q,{}).setdefault(p,[9,0]); c[0]=min(c[0],x[4]); c[1]=max(c[1],x[5])
    for q in sorted(cells):
        s=[]
        for p in (1,2):
            if p in cells[q]: s.append(f"{math.floor(cells[q][p][0]*1e4)/1e4:.4f} {math.ceil(cells[q][p][1]*1e4)/1e4:.4f}")
        if len(cells[q])==2: ok=max(cells[q][1][0],cells[q][2][0])<min(cells[q][1][1],cells[q][2][1]); bad+=not ok
        print("CELL",key,q,' | '.join(s))
print("RESULT failures",bad)
