"""inputs/table.txt must contain exactly the nodes of inputs/nodes.txt (and -1/4 in the column s = 1)"""
import sys
t = open(sys.argv[1]).read().split(); a, b = int(t[0]), int(t[1]); v = list(map(float, t[2:])); M, S, T = v[:a], v[a:a+b], v[a+b:]; N = {tuple(map(float, l.split()[1:3])): float(l.split()[3]) for l in open(sys.argv[2])}
ok = len(T) == a*b and all((T[i*b+k] == -.25) if s == 1 else (T[i*b+k] == N.get((s, m))) for i, m in enumerate(M) for k, s in enumerate(S)); print('table of the static chain: %d x %d nodes, equal to the list: %s' % (a, b, ok)); print('RESULT', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
