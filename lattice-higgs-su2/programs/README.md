# How to run the programs (this does not verify the proofs)

The proofs are in the paper and do not use any program. The programs test elementary inequalities on random fields and produce the numbers of
Section 10. All of them use floating-point arithmetic. A passed test means that no counterexample was found, nothing more.

| program | what it does | time, memory | log |
|---|---|---|---|
| `check_inequalities.py` | random tests of (3.3), (3.4), (4.1), (4.2), (8.5) and of the scalar form in Section 8.4 | seconds, 70 MB | `logs/check_inequalities.log` |
| `transfer_matrix.py` | Table 1: masses of the smallest system, without random numbers | seconds, 60 MB | `logs/transfer_matrix.log` |
| `mc_metropolis.cpp` | Table 2: simulation in d = 4 with all fields, no gauge fixing | about a minute per line, a few MB | `logs/mc_metropolis.log` |
| `mc_heatbath.cpp` | a second, separately written simulation in unitary gauge, fixed length only | about 20 seconds per line, a few MB | `logs/mc_heatbath.log` |
| `mc_unitary_quartic.cpp` | a third, separately written simulation in unitary gauge, variable length; second check of the scalar mass | about a minute per line, a few MB | `logs/mc_unitary_quartic.log` |

    python3 -m pip install numpy
    python3 check_inequalities.py
    python3 transfer_matrix.py
    c++ -O3 -std=c++17 -o mc_metropolis mc_metropolis.cpp
    ./mc_metropolis 16 0 1 0.25 6 12 60000 11      # beta beta' m^2 lambda L T sweeps seed; lambda < 0: fixed length
    c++ -O3 -std=c++17 -o mc_heatbath mc_heatbath.cpp
    ./mc_heatbath 16 1 6 12 20000 16               # beta m^2 L T sweeps seed
    c++ -O3 -std=c++17 -o mc_unitary_quartic mc_unitary_quartic.cpp
    ./mc_unitary_quartic 16 1 0.25 6 12 40000 4242 # beta m^2 lambda L T sweeps seed

The two Python programs end with a line `RESULT ok`. The last digits of the simulations can differ between compilers.

## The scalar mass that did not fit

An earlier version of `mc_metropolis.cpp` gave M(0,1) = 1.82(11) for the scalar mass at beta = 16, lambda = 0.25, against 1.317 at tree level.
The cause was the evaluation: the mean of |phi|^2 over each single configuration was subtracted instead of the mean over the run. The lines
`H old` in the log show this evaluation, `H` the correct one, and `tree old` what the wrong evaluation makes of the tree-level correlation (1.93).

    ./mc_metropolis 16 0 1 0.25 6 12 3000 2        # reproduces 1.82(11) in the line "H old"; correct evaluation of the same run: 1.17(5)

The separately written program `mc_unitary_quartic.cpp` gives 1.253(9) with the correct evaluation and 1.84(2) with the wrong one.
