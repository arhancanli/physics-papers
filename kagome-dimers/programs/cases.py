# The rows of Table 1: name, amplitudes t_3..t_6 and potentials v_3..v_6 as fractions. Shared data only; the two programs share no code.
from fractions import Fraction as Q
def powers(x): return [Q(1), x, x * x, x ** 3]
O = [Q(0)] * 4
ONE = [Q(1)] * 4
CASES = [("x=0.95", powers(Q(95, 100)), O), ("x=0.90", powers(Q(9, 10)), O), ("x=0.80", powers(Q(8, 10)), O), ("x=0.75", powers(Q(3, 4)), O),
         ("x=0.74", powers(Q(74, 100)), O), ("x=1.20", powers(Q(12, 10)), O), ("x=1.35", powers(Q(135, 100)), O),
         ("v3=+0.30", ONE, [Q(3, 10), Q(0), Q(0), Q(0)]), ("v3=-0.30", ONE, [Q(-3, 10), Q(0), Q(0), Q(0)]),
         ("v3=+0.65", ONE, [Q(65, 100), Q(0), Q(0), Q(0)]), ("v3=-0.65", ONE, [Q(-65, 100), Q(0), Q(0), Q(0)]),
         ("t=4321", [Q(4), Q(3), Q(2), Q(1)], O), ("t=4321,v3=0.15", [Q(4), Q(3), Q(2), Q(1)], [Q(15, 100), Q(0), Q(0), Q(0)])]
