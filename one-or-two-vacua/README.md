# One or two vacua in lattice quantum electrodynamics in one space dimension at theta = pi

Paper: `one-or-two-vacua.pdf` (source `one-or-two-vacua.tex`).

**The question.** In one space dimension the electric field between two opposite charges is constant. With a background field of half a unit (theta = pi) the fields +1/2 and -1/2 have the same energy. Coleman argued in 1976: if the electron is heavy, the vacuum has to choose, and there are two vacua; if it is light, there is one. The model (Schwinger 1962) is a standard target for quantum simulators.

**What is proved**, for the Kogut-Susskind lattice model with electron mass m, charge g, lattice spacing a and no bound on the field:
- one vacuum for -g^2 a/4 <= m <= 0;
- two vacua for m >= 25 g, at every lattice spacing; they are exchanged by charge conjugation and a shift by one site, and their mean field lies between 0.478 g and 0.5 g;
- two vacua for m a >= 1.0374 with any charge, also when the field is cut off;
- for m >= 25 g, m a <= 1.75 and rings longer than 53/g the two lowest levels are exponentially close, and the gap above them and the energy of one more charge are at least 0.17 g;
- for m >= 25 g, m a <= 1.75 and shorter even rings, from length 1.5/g on (22 links or more), the two lowest levels differ by at most 0.008 g and the next one lies at least 1.49 g higher.

**What is not shown.** No continuum limit of the states; for small a nothing between m = 0 and 25 g, so neither the place (numerically 0.3336 g) nor the number nor the kind of the transition; only theta = pi, one kind of electron, temperature zero. The bounds on the gap are far below the expected values, and nothing is proved for even rings shorter than 1.5/g (22 links at the widest spacing). Nothing follows for the strong CP problem. That the two vacua exist has been accepted since 1976; the paper gives a proof with constants that do not depend on the spacing.

**Check it.** `./verify.sh` (Python 3 with numpy, scipy, mpmath and python-flint; some minutes, below 300 MB; `PYTHON=...` chooses the interpreter). `programs/certificate.py`: all constants and the table in interval arithmetic. `programs/certificate2.py`: the table, the mean field and two of the constants once more in other arithmetic, on the plan of the first program. `programs/certificate3.py`: constants, table, rule, gap and mean field again, written by another reader from the statements of the paper alone. `programs/rings.py`: exact rings of 8 to 12 links, with controls that must fail (theta = 0, negative mass, theta = 0.9 pi, light electrons, bosonic matter). `programs/rings2.py`: rings once more in other variables, with 20 and 21 links inside the range of the one-ring estimate. `programs/sea.py`: the lemmas on the free electron sea. `programs/rule_test.py`: the doubling rule on a solvable chain. The rings that can be computed are far shorter than 53/g; for long rings the theorem rests on the proof.

The proofs in this paper were made by AI systems; no human specialist has checked them.
