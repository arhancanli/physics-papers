# Order orthogonal to the field in the Heisenberg antiferromagnet on the cubic lattice, in sufficiently small uniform fields at zero temperature

Arhan Canli

| file | content |
|---|---|
| `order-in-a-small-field.pdf`, `order-in-a-small-field.tex` | the paper and its source |
| `programs/` | the programs; reference logs in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

Version 1, 24 December 2026.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.

## What the paper proves

Spin 1/2 on the cubic lattice at zero temperature. The couplings are 1 for the two components in a plane and D for the third; mu is a uniform field along the third axis (mu = 2h/J for the antiferromagnet).
D = 1 is the Heisenberg antiferromagnet, D = -1 (after a turn of every second spin) the Heisenberg ferromagnet.

1. There is a delta > 0 such that for all -delta <= D <= 1 and all |mu| <= delta the infinite system without source has a ground state with order orthogonal to the field.
   This contains the Heisenberg antiferromagnet in every sufficiently small uniform field.
2. Next to the ferromagnet, for -1 < D <= -1 + delta: the same at every density rho strictly between empty and full of the corresponding hard-core bosons (rho in [rho_1, 1-rho_1]; here delta depends on rho_1),
   with <S+_x S-_y> >= rho(1-rho) - eps, almost the largest possible value.
3. Both with a small source lambda >= 1/V, uniformly in the size V of periodic boxes; the size tends to infinity, and after that lambda to 0.
4. Explicit bounds at D = 1 with a staggered source h_s orthogonal to the field h (m = 1 is full order): m >= 0.433 - h^2/(12 J h_s) in every field, in the limit of infinite size;
   in very small fields a much weaker source is enough, for example h_s = 2.8e-11 J at h = J/1000 for m >= 0.1. These are sufficient conditions, not necessary ones.

## Limits

- "Sufficiently small" is meant literally. The proof gives no value for delta; by a rough count it is below 2^(-10^9). Nothing follows for a given material in a given field without a source.
- One ordered ground state is found; it is not claimed that every ground state is ordered.
- For D = 1 only small fields. Slightly below saturation the order is a theorem of Mishra and Senthilkumar; in between it is open.
- Zero temperature only; nothing about finite boxes without source, |D| > 1, frustrated lattices.
- The paper has not been reviewed by a specialist, and its proofs have not been checked by a proof assistant.

## What was known

Zero field: order for all 0 <= D <= 1 (Kennedy, Lieb and Shastry for D = 1; Kubo and Kishi; Ozeki, Nishimori and Tomita; see the review of Tasaki, arXiv:1807.05847, Section 3).
Near saturation, every D >= 0: A. Mishra and A. Senthilkumar, doi:10.5281/zenodo.25267559. Two dimensions, a neighbourhood of the whole segment 0 <= D <= 1 without the point D = 1, mu = 0,
there for every minimiser and with a formal proof: K. Misaki, doi:10.5281/zenodo.25539690. Section 2.5 of the paper says what was read and what was not.

## What it rests on

- The folder `near-xy-condensate` of the same collection: Corollary 4.4, Lemmas 4.5 and 4.7, Proposition 6.1 and the arguments of Sections 8 and 9.1, 9.2. They hold for all |D| <= 1.
  The two external inputs of that paper are not used here.
- Everything else is proved in the paper. Two numbers, J < 0.355 and S_0 > 1.1, are computed by two programs; they enter the explicit bounds only.

## Programs

| program | what it does | status |
|---|---|---|
| `certificate_1.py` | J by an upper sum over 400^3 cells; S_0 in exact integers with a trial vector that is symmetrised exactly | used in the explicit bounds |
| `certificate_2.py` | the same by separate methods: the law of a sum of rounded cosines; bit operations and exact fractions | used in the explicit bounds |
| `table.py` | the table of Section 2.3 | arithmetic |
| `tests_small.py` | the lemmas on systems with 2 to 8 sites, with four false variants that must be refuted | test, floating point |
| `tests_large.py` | written separately: the correlation inequality on random graphs and on systems with 11 and 12 sites; D < -1 as control | test, floating point |
| `verify_all.sh` | runs everything, with controls | |

J is computed in floating point with margins of 1e-3 and 2e-3, far above all rounding errors; it is not interval arithmetic. The tests say nothing about large scales.

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3      # about one minute, one thread, below 150 MB

The last line must be `ALL VERIFIED`. The programs run with `python3 -I`: numpy and scipy must be installed in that Python or in a virtual environment, not in the user's private folder.
