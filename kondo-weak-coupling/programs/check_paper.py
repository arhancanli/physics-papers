"""Compares the numbers of Section 11 of the paper with the logs. Usage: check_paper.py LOGDIR [control]
With "control" every number read from the logs is changed by 1 per cent; the comparison must then fail."""
import math
import os
import re
import sys

here = os.path.dirname(os.path.abspath(__file__))
logs, control = sys.argv[1], len(sys.argv) > 2
tex = " ".join(open(os.path.join(here, "..", "kondo-weak-coupling.tex")).read().split())
NUM = r"[-+]?\d+\.?\d*(?:e[+-]?\d+)?"
errors, count = [], 0


def read(name):
    text = open(os.path.join(logs, name + ".log")).read()
    if "RESULT OK" not in text or re.search("FAIL|Error|STOP", text):
        errors.append("%s: no RESULT OK" % name)
    return text


def find(text, pattern):
    """all numbers in the first group of all matches"""
    x = [float(y) for m in re.finditer(pattern, text) for y in re.findall(NUM, m.group(1))]
    if not x:
        errors.append("missing in the logs: " + pattern)
        return [0.0]
    return [y * 1.01 for y in x] if control else x


def expect(snippet):
    global count
    count += 1
    if snippet not in tex:
        errors.append("not in the paper: " + snippet)


def true(what, ok):
    global count
    count += 1
    if not ok:
        errors.append("not true: " + what)


def power(x):
    e = math.floor(math.log10(x))
    m = "%.2f" % (x / 10.0 ** e)
    return "$%s\\cdot10^{%d}$" % (m, e)


def table(text):
    rows = []
    for m in re.finditer(r"^ *(\d\.\d\d) T\*=(\S+) Jln\(1/T\*\)= *(\S+).*?chi0=(\S+) .*?T\*chi0=(\S+) \| h\*=(\S+)", text, re.M):
        J, T, a, chi, p, h = [float(x) * (1.01 if control and k else 1) for k, x in enumerate(m.groups())]
        c = "$%.3g$" % chi if chi < 1000 else power(chi)
        rows.append("$%.2f$ & %s & $%.2f$ & %s & $%.2f$ & %s\\\\" % (J, power(T), a, c, p, power(h)))
    return rows


if __name__ == "__main__":
    w = read("path_weights")
    expect("for $%d$ random cases ($4$ to $12$ sites" % round(find(w, r"Lemma 5: (\d+) random")[0]))
    true("log-gain above -1e-13", min(find(w, r"smallest log-gain \(i\) (\S+)") + find(w, r"\(ii\) (\S+)") + find(w, r"Lemma 5 (\S+);")) > -1e-13)
    const = [m.groups() for m in re.finditer(r"^(\S+) +(\d+) +(\S+) +(\S+) +\S+ \S+ +(\S+) ", w, re.M)]
    big = {}
    for t0, n, EF, J, c in const:
        if int(n) > 90:
            big.setdefault((t0, EF, J), []).append(float(c))
    true("amplitude constant within 1 per cent", len(big) == 6 and all(abs(a / b - 1) < 0.01 for a, b in big.values()))
    m = read("many_body")
    k = find(m, r"cases (\d+)")
    expect("for $%d$ random cases on $2$ and $3$ sites" % round(sum(k)))
    expect("and reaches $%d$" % round(max(find(m, r"largest (\d\S*)"))))
    true("quotient at least 1", min(find(m, r"smallest ratio (\S+)")) > 1 - 1e-6)
    expect("the deviation is $%.4f=" % find(m, r"crossing loops: deviation (\S+)")[0])
    o = read("one_loop").split("\n")[1]
    expect("$%.4f$ and $%.4f$ at $J=\\pm0.0125$, and $%.4f$ for the integral" % (find(o, r" 0\.0125: (\S+)")[0], find(o, r"-0\.0125: (\S+)")[0], find(o, r"one loop (\S+)")[0]))
    t = read("low_temperature")
    expect("gap of at least $%.2f/n$" % min(find(t, r"gap\*n=(\S+)")))
    expect("this error is at most $%.2f/n$" % max(find(t, r"error\*n=(\S+)")))
    true("constants of the kernel below 0.9", max(find(t, r"\|G\|=([0-9.]+),") + find(t, r"column sum ([0-9.]+)")) < 0.9)
    c = [x for x in read("cloud").split("\n") if x.startswith("L=9 J=0.2")][0]
    expect("the bound is $%.2f$ and the exact value $%.2f$" % (find(c, r"R=1: \S+ bound (\S+)")[0], find(c, r"chi_loc\(0\)=(\S+)")[0]))
    p = read("pair_inequality")
    expect("For $%d$ random paths" % round(find(p, r"total cases (\d+)")[0]))
    expect("The quotient is never below $%.1f$" % find(p, r"smallest ratio (\S+)\n")[0])
    r = read("renormalisation")
    rows = table(r)
    true("table has eight rows", len(rows) == 8)
    for x in rows:
        expect(x)
    s = find(r, r"slope (\S+)")
    expect("is between $%.2f$ and $%.2f$" % (min(s), max(s)))
    for x in errors[:20]:
        print("PROBLEM", x)
    print("%d statements compared, %d problems" % (count, len(errors)))
    sys.exit(1 if errors else 0)
