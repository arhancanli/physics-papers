# The half-life of the hydrogen ground state in a weak, slowly oscillating electric field: the static exponent 2/3 for most fields

Arhan Canli

| file | content |
|---|---|
| `half-life-hydrogen-slow-field.pdf`, `half-life-hydrogen-slow-field.tex`, `figure1.pdf` | the paper (version 1, 25 December 2026), its source and its figure |
| `programs/` | programs in floating point arithmetic; reference output in `programs/logs/` |
| `verify.sh` | runs the programs, and three controls that must fail |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/half-life-hydrogen-slow-field

The proofs, the programs and the text were made by AI systems; no human specialist has checked them.

## The question

An electric field tilts the potential in which the electron of a hydrogen atom is bound, and the electron can tunnel out. In a constant weak field F
(atomic units) this takes a time of the order exp(2/(3F)). How long does the atom keep its ground state when the field changes slowly, F cos(omega t)?
In every half cycle a small wave leaves the atom, and waves that come back could disturb each other.

## What the paper proves

One sentence: for the true three-dimensional hydrogen atom in the field F cos(omega t), the time after which the time-averaged probability to find the ground
state has fallen to one half is exp((2/3+o(1))/F), from above and from below, as F -> 0, omega/F -> 0 and F log(1/omega) -> 0, for all pairs
(F, omega) outside an exceptional set whose share tends to zero in every cell of the (F, omega) plane of relative size omega/F or more.

- Outside this set the averaged survival probability also stays below any number larger than 1/4 at all later times (Theorem 1.1, Corollary 1.2).
- Averaged over a short piece of a curve F^2/omega^3 = const (F and omega change together) the law holds without exceptional set (Corollary 1.3).
- For all pairs in this limit, without exception, only a weaker bound, which follows already from the paper tunnelling-hydrogen-slow-field (address below): the half-life is at least exp((1/3-o(1))/F) (Proposition 1.4). No upper bound is
  proved for all of them.

## What is not shown

- Nothing about a pair (F, omega) that is given in advance, or about a given sequence or curve of fields (one fixed frequency is such a curve). The exceptional set is not located. It is
  not known whether a single exceptional field exists.
- Leaving the ground state is not ionisation. When the electron is really free, and not in a highly excited level, is open.
- The averaged survival probability is not shown to fall below 1/4 on this time scale.
- No rate for the share of the exceptional set, and no prefactor. It is not computed how small F has to be.
- The question at https://github.com/OpenRSI-Foundation/physics-commons/issues/5761 (the half-life of hydrogen at a fixed ratio omega/F, for all
  small F) is not solved, and none of its partial questions is.
- The field is uniform in space (dipole approximation) and classical (no photons), the nucleus is fixed, there is one electron without spin, and relativity
  is left out.

Closest other work: for a one-dimensional zero-range atom the exponent of the half-life, for every ratio omega/F and all small F, was announced by Bai on
24 December 2026, before this paper, at https://github.com/OpenRSI-Foundation/physics-commons/issues/6851. The loss of hydrogen in one half cycle is
treated in https://github.com/arhancanli/physics-papers/tree/main/tunnelling-hydrogen-slow-field; the present paper uses its Section 3 and its method.
That the electron finally leaves every ball, for almost every field and without a time scale, is shown in
https://github.com/arhancanli/physics-papers/tree/main/almost-every-field-ionises-hydrogen.

## How to run the programs (this does not verify the proofs)

The proofs do not use a computer. All programs use floating point arithmetic without error bounds.

| program | what it does |
|---|---|
| `check_constants.py` | explicit numbers and inequalities between constants in Sections 2, 6 to 10 and 12 |
| `check_formulas.py` | single formulas: equation (7.3) for the packets, the commutator (4.4), the splitting (3.9), the exchange terms in Lemma 5.1 |
| `pencil_model.py` | a finite-dimensional model of Sections 6 and 10 with random couplings |
| `hydrogen_growth.py` | growth rates of three-dimensional hydrogen with complex charge over one half cycle (Lemma 5.2) |
| `floquet_rate.c` | decay rates of two ONE-dimensional atoms; its output for 818 runs is `logs/runs.log` |
| `rate_check.py` | repeats three of these runs with another method |
| `analyse.py`, `figure.py` | statistics of Section 13 and Figure 1 |

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify.sh                              # about two minutes, below 150 MB

`PY=/path/to/python3` selects the interpreter. Expected last line: `ALL PROGRAMS RAN AS EXPECTED (this does not verify the proofs)`. Three further runs
contain a deliberate mistake and must fail; `verify.sh` reports this as "fails, as it must". New output goes to a temporary folder; the reference logs are not
changed. `floquet_rate.c` uses the FFT of the macOS library Accelerate and is not run by `verify.sh`; example:

    cc -O3 -ffast-math -o floquet_rate programs/floquet_rate.c -framework Accelerate
    ./floquet_rate 1 0.08 1 70 0.4 0.1 8 0.93483 0.95924 0.99749

The arguments are: atom (1 = one level, 0 = soft Coulomb), F, charge, number of half cycles (40 to 90 in the log), step in x, step in t, half cycles for switching
on, and a list of values of omega/F. Used here: Python 3.12, numpy 2.5, scipy 1.18. The paper compiles with `tectonic half-life-hydrogen-slow-field.tex` or any
recent LaTeX.
