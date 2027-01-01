"""Rules for pairing states of two layers coupled by J (S1.S2 - n1 n2/4) on every rung, no exchange inside a layer.
A state is (X, Y, p).  X = site of the hole of layer 1.  p = dict: the spin of layer 1 on site a is joined in a singlet
with the spin of layer 2 on site p[a]; sites with p[a] = a (straight singlets) are not stored.
Two holes: Y = site of the hole of layer 2.  One hole: Y = site of the free spin of layer 2.
H - E0 acts as:  -t (sum of hops)  - (J/2) (sum of repairs)  + J cost."""
def clean(p): return {a: b for a, b in p.items() if a != b}
def hop1(s, y):                      # the electron of layer 1 on y moves to X and keeps its partner
    X, Y, p = s; q = dict(p); c = q.pop(y, y); q[X] = c
    return (y, Y, clean(q))
def hop2(s, z):                      # two holes only: the electron of layer 2 on z moves to Y and keeps its partner
    X, Y, p = s; q = dict(p); a = next((a for a, b in q.items() if b == z), z); q[a] = Y
    return (X, z, clean(q))
def repair(s, x, holes):             # projection of rung x on its singlet, times 2
    X, Y, p = s; q = dict(p); c = q.pop(x)
    if holes == 1 and x == Y: return (X, c, clean(q))
    a = next(a for a, b in p.items() if b == x); q[a] = c
    return (X, Y, clean(q))
def repairable(s, holes): return [x for x in s[2] if holes == 1 or x != s[1]]
def cost(s): return len(set(s[2]) | {s[0], s[1]})
