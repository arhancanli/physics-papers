"""Compares the tables and numbers of the paper with the logs. Usage: check_paper.py LOGDIR [control]
With "control" every number read from the logs is changed by 1 per cent; the comparison must then fail."""
import os
import re
import sys

here = os.path.dirname(os.path.abspath(__file__))
logs, control = sys.argv[1], len(sys.argv) > 2
tex = " ".join(open(os.path.join(here, "..", "kondo-bounded-susceptibilities.tex")).read().split())
NUM = r"-?\d+\.?\d*(?:e[+-]\d+)?"
errors, count = [], 0


def read(name):
    text = open(os.path.join(logs, name + ".log")).read()
    if "RESULT OK" not in text or "FAIL" in text:
        errors.append("%s: no RESULT OK" % name)
    return text


def numbers(text, pattern):
    m = re.search(pattern + r"(.*)", text)
    if not m:
        errors.append("missing in the logs: " + pattern)
        return []
    x = [float(y) for y in re.findall(NUM, m.group(1))]
    return [y * 1.01 for y in x] if control else x


def expect(snippet):
    global count
    count += 1
    if snippet not in tex:
        errors.append("not in the paper: " + snippet)


row = lambda x, f="%.3f": " & ".join("$" + f % y + "$" for y in x)
rings, ten = read("rings_4_6_8"), read("rings_10")
for L, text in ((6, rings), (8, rings), (10, ten)):
    for key in ("chi_loc", "chi_imp"):
        x = numbers(text, r"L=%2d J= 3.0 E_F=0.0 %s" % (L, key))
        expect("& " + row([x[i] for i in (0, 2, 4, 6, 7)]) + r"\\" if x else "?")
half = read("renormalisation").split("ring;")[0]


def short(x):
    s = "%.3g" % x
    return "%d" % float(s) if "e" in s else s


for J in ("2.00", "1.00", "0.65", "-1.00"):
    x = numbers(half, r"J= ?%s chi_loc" % J)
    expect("$J=%g$ & " % float(J) + " & ".join("$%s$" % short(y) for y in x) + r"\\")
x = numbers(half, r"J= 1.00 chi_loc.*\n\s+T chi_imp")
expect("it is $%.4f$ at $T=2\\cdot10^{-3}$ and $%.4f$ at $T=7\\cdot10^{-5}$" % (x[3], x[5]))
x = numbers(half, "lowest temperature:")
expect("falls from $%.2f$ (between $J=2$ and $1.4$) to $%.2f$" % (x[0], x[-1]))
chain = read("thermal_chain")
names = (("half chain, 20 sites, J=2, E_F=0:", r"half chain, $J=2$, $\EF=0$"), ("half chain, 20 sites, J=2, E_F=1.2:", r"half chain, $J=2$, $\EF=1.2$"),
         (r"ring \(even channel\), 20 sites, J=3, E_F=0:", r"ring, $J=3$, $\EF=0$"), ("control: half chain, 20 sites, J=-1, E_F=0:", r"control: half chain, $J=-1$, $\EF=0$"))
loc = []
for a, b in names:
    x = numbers(chain, a + r".*\n.*\n\s+chi_loc")
    loc.append(x[-1])
    expect(b + " & " + row(numbers(chain, a + r".*\n.*\n.*\n\s+beta\^2 C\(beta/2\)")) + r"\\")
expect(r"it gives $\chl=%.3f$ for the half chain with $J=2$ at half filling, $%.3f$ for the same chain with $\EF=1.2$, and $%.3f$ for the ring" % tuple(loc[:3]))
second = read("second_lemmas")
x = numbers(second, "controls that must fail:")
expect("fails by $%.2f$ (Kondo) and $%.2f$ (Anderson), and with $U<0$ by $%.2f$" % (-x[0], -x[1], -x[3]))
x = numbers(second, r"\|T\|\|Im G\|/2 <=")
expect("used up to $%.0f$ per cent" % (100 * x[0]))
x = numbers(read("second_variation"), "second derivative")
expect("$%.5f$ against $%.5f$" % (x[0], x[1]))
x = numbers(read("slow_fields_two"), "largest values:")
expect("is at most $%.3f$ and falls with $t$" % x[0])
expect("is at most $%.2f$ and tends to constants" % x[2])
read("slow_fields_one")
read("small_systems")
for e in errors[:8]:
    print(e)
print("%d statements of the paper compared, %d problems" % (count, len(errors)))
print("RESULT " + ("OK" if not errors else "FAIL"))
sys.exit(1 if errors else 0)
