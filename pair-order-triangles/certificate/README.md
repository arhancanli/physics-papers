# Certificate for one block of five sites

Statement (Proposition 3.2 of the paper): for the six parameter sets of Table 1 the levels E(4) and E(6) of the block are simple and equal, all other
1022 levels are higher by at least Gamma, J_0 > 0, Delta < 1 and c_Phi > 0. The equality E(4) = E(6) is a symmetry and holds for the whole family;
both programs check it for the given parameters.

`certificate_a.py` and `certificate_b.py` share no code. They use different bases and different algebra; the docstring of each program says what it does.
Both take exact arithmetic and ball arithmetic from the FLINT library.

Requirements: Python 3.10 or newer, numpy, python-flint. The reference logs were made with Python 3.12.13, numpy 2.5.4, python-flint 0.9.0 (FLINT 3.6.0).

    python3 -m pip install numpy==2.5.4 python-flint==0.9.0
    ./run_certificate.sh my_logs

This takes about three minutes on one core. The first twelve lines must end with `RESULT A OK` or `RESULT B OK`. The next fourteen are wrong inputs; each must end
with `REFUSED`. The last line compares the new logs with `reference_logs/` and program A with program B; it must say `26 logs compared, 0 differences`.
Set the variable `PYTHON` to use another interpreter.

One case alone: `python3 certificate_a.py 73/200 6/5 1/2` (arguments: t', U, omega_1).

What is rigorous. (H1): program A counts eigenvalues by an LDL^T decomposition in ball arithmetic; program B by Descartes' rule of signs on exact integer
characteristic polynomials whose roots are all real. The numbers J_0, Delta, c_Phi come with error bounds from residuals that are evaluated in balls (A) or in exact integers (B).
Floating point is used to guess vectors, shifts and approximate solutions, and in program B to convert the last error bounds to decimals.
