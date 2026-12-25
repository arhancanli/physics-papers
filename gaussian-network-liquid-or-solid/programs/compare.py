# compares short runs with the rows of the reference log that have the same density and size: difference below 4 standard errors
import re, sys
def read(f):
    out = {}
    for line in open(f):
        m = re.match(r'RESULT lambda=(\S+) .* L=(\S+) w=\S+ h=(\S+) .*\| G=([\d.]+)\(([\d.]+)\)', line)
        if m: out[m[1], m[2], m[3]] = (float(m[4]), float(m[5]))
    return out
a, b = read(sys.argv[1]), read(sys.argv[2]); ok = len(a) == 2
for k, (g, e) in a.items():
    G, E = b[k]; s = abs(g - G) / (e * e + E * E) ** .5; ok &= s < 4; print(f"lambda={k[0]} L={k[1]}: short run {g:.3f}({e:.3f}), table {G:.3f}({E:.3f}), difference {s:.1f} standard errors")
print("RESULT ok" if ok else "RESULT FAIL")
