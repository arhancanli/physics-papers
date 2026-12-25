# Almost every monochromatic field ionises the hydrogen atom

Arhan Canli

| file | content |
|---|---|
| `almost-every-field-ionises-hydrogen.pdf`, `almost-every-field-ionises-hydrogen.tex`, `figure1.pdf` | the paper (version 1, 25 December 2026), its source and its figure |
| `programs/` | three programs in floating point arithmetic and the script for the figure |
| `logs/` | reference output of the programs |
| `verify.sh` | runs the programs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/almost-every-field-ionises-hydrogen

The proofs were made by AI systems; no human specialist has checked them.

## The question

An electron is bound to a proton, and an oscillating electric field shakes it. Does the electron leave in the end, also when the field is
strong? The model is the Schroedinger equation of one electron with the true Coulomb force of a fixed nucleus and the field F cos(Omega t),
uniform in space.

## What the paper proves

For almost every pair (F, Omega), without any smallness condition on F:

1. there is no bound Floquet state (a state that returns after every period up to a phase);
2. for every initial state the probability of finding the electron in a given ball tends to zero as time goes to infinity.

For all but countably many values of F/Omega^(3/2) at most countably many frequencies are exceptional.

## What is not shown

- The exceptional pairs form a set of measure zero that may be dense. For no single given pair (F, Omega) does the theorem decide anything.
- The statement for every strength and every frequency is open.
- No rate and no time scale.
- The field is classical, exactly monochromatic, linearly polarised, uniform in space (dipole approximation), and lasts forever; one electron without spin, fixed
  nucleus, no relativity.
- Of one earlier paper (Graffi and Yajima 1983, weak fields) only the abstract was read; the paper says so where it is compared.

## How to run the programs (this does not verify the proofs)

The proofs do not use a computer. The programs use floating point arithmetic without error bounds.

| program | what it does |
|---|---|
| `amplitude_limit.py` | compares the m-photon amplitude near the threshold with the closed formula (8.5), for nine cases and two contours |
| `floquet_matrix.py` | complex dilated Floquet matrix of hydrogen: identities of Section 5, widths for weak fields against the golden rule, data of Figure 1 |
| `toy_1d.py` | a one-dimensional toy model that the theorem does not cover; one case shows no clear decay (`toy_1d.py full` repeats all runs) |
| `figure.py` | Figure 1 |

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify.sh                              # about three minutes, below 150 MB; FULL=1 sh verify.sh repeats all runs of the toy

`PY=/path/to/python3` selects the interpreter. Expected last line: `ALL PROGRAMS RAN AS EXPECTED (this does not verify the proofs)`.
New output goes to a temporary folder; the reference logs are not changed. The paper compiles with
`tectonic almost-every-field-ionises-hydrogen.tex` or any recent LaTeX.
