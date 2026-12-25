# No pair order above the phonon frequency in the strongly coupled Holstein model

Paper: `no-pair-order-holstein.pdf` (source `no-pair-order-holstein.tex`, figure `figure1.pdf`). Author: Arhan Canli. Link: https://github.com/arhancanli/physics-papers/tree/main/no-pair-order-holstein.

**What is shown.** In the Holstein model (electrons coupled to one local lattice vibration of frequency Omega per site, no Coulomb repulsion), let U be the attraction energy and kappa = 2dt the hopping sum per site. For U >= 25 kappa the correlations between electron pairs decay exponentially at every temperature T >= Omega; for U >= 80 kappa at every T >= Omega/3; in every dimension and for every chemical potential. For arbitrary coupling a weaker bound of order Omega^(2/3), up to a logarithm, is proved in every dimension; on the square lattice that power was known (D. Rens, doi:10.5281/zenodo.24372238). The linear law had been stated as a conjecture by the same author (doi:10.5281/zenodo.24406996); it is proved here for strong coupling only.

**What is not shown.** This is a theorem about a model. The linear law is open for weak and intermediate coupling. There is no Coulomb repulsion. Nothing follows for a real material, and it is not a general bound for transition temperatures: other electron-phonon models can have an arbitrarily large ratio T_c/Omega (Hofmann et al., npj Quantum Materials 7, 83 (2022)).

The proofs, the programs and the text were made by AI systems; no human specialist has checked them.

## How to run the programs (this does not verify the proofs)

    ./verify.sh            # or: ./verify.sh /path/to/python

Needs Python 3.10 or newer, `python-flint` (cert_ball.py) and `numpy` (the two tests); `cert_sum.py` needs only the standard library.

| File | What it does |
|---|---|
| `code/cert_ball.py` | verifies the one-variable inequality behind the table of Theorem 1(i) in ball arithmetic (closed formula with the error function) |
| `code/cert_sum.py` | verifies the same inequality by another method: decimal arithmetic rounded upwards, upper sums, no error function |
| `code/kill_test.py` | floating-point test of Lemma 3 against one-site weights from the oscillator kernel; not a proof |
| `code/two_sites.py` | floating-point tests with two to four sites; not a proof |
| `code/figure.py` | draws Figure 1 (needs `matplotlib`) |
| `logs/` | output of these programs |

In the outputs `u` is U/T, `m` or `mu` the chemical potential, `kappa` the hopping sum per site; `two_sites.py` writes `W` for Omega. Checksums: `shasum -a 256 -c SHA256SUMS`.

License: CC BY 4.0 (see `LICENSE`).
