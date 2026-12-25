# Computer-assisted proofs of memory loss in two conceptual ice-age models driven by the computed orbit of the Earth

Arhan Canli

| file | content |
|---|---|
| `ice-age-models-memory-loss.pdf`, `ice-age-models-memory-loss.tex` | the paper (version 1, 25 December 2026) and its source; `figure1.pdf` belongs to it; the numbers and tables that come from the programs were written by `programs/collect.py` |
| `programs/` | the programs of the proof and of the floating-point experiments |
| `logs/` | logs of the runs quoted in the paper |
| `verify.sh` | runs all programs again |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/ice-age-models-memory-loss

The proofs and programs were made by AI systems; no human specialist has checked them.

## The question

Conceptual models of the ice ages are small systems of equations driven by the summer sunshine that follows from the slow changes of the Earth's
orbit. Does the history of such a model depend on the state in which it was started, or is the start forgotten? Simulations have shown since 2006
that many models forget it (Tziperman and co-workers 2006; Mitsui and Aihara 2014, with 10,000 random starts of the oscillator model below; others are
cited in the paper). What is added here is a proof with rigorous error bounds for the insolation interpolated from the computed table of the orbit.

## What the paper proves

1. Theorem 3.2, oscillator model of Paillard and Parrenin (2004) in the form in which open sources state it, with the plain solstice insolation. This model
   oscillates by itself. An explicit set of states, at least 0.92 of the volume of a cube that no solution can leave, is mapped into one tiny box
   between 2140 and 1440 thousand years before present; from then on all these solutions switch in the same order, and at the present their ice
   volumes differ by at most 7.8e-6.
2. Theorem 5.1, paced model of Leloup and Paillard (2022): the same for all starts, all parameters within 0.5 per cent, and all insolation curves that
   are close to the interpolated table (Lemma 2.1 gives a sufficient condition: third derivative at most 0.1 per kyr^3; whether the orbital solution
   itself satisfies it between the points of the table is not proved, Remark 2.2).

## What is not shown

- Nothing about the climate of the Earth, and no prediction. The result is about the equations of two models.
- The dates are not evidence: the models were built to resemble the record, the age scale of the record is tuned to the orbit, and the agreement is
  partial. The oscillator model misses the terminations VI and I by 44 and 40 thousand years and has five deglaciations without counterpart, the paced
  model misses termination VI by 25 and has three without counterpart.
- In the oscillator model a part of the cube remains undecided, and the statement is for one set of parameters. For some other parameters the start is
  forgotten much more slowly (floating point, Remark 3.4).
- The paper of 2004 was not accessible to us; the model is taken from four open papers.

## How to run the programs (this does not verify the proofs)

The programs carry the computed part of the proofs. That they do what the paper says has to be checked by reading them.

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    PY=python3 JOBS=4 sh verify.sh            # needs a C and a C++ compiler, below 600 MB; about one hour with four processes

`verify.sh` downloads the table of the orbital elements (Laskar and co-workers 2004) from the public source package `palinsol` 1.0 on CRAN and
checks its SHA-256 sum. The table is not part of this folder and is not covered by its licence. New logs go to a new folder in `/tmp`; the logs
in `logs/` are not changed. Expected last line: `ALL PROGRAMS PASSED`. The default uses 18 halvings of the boxes; `DEPTH=24` repeats the largest run
of the paper (several hours). The paper compiles with `tectonic ice-age-models-memory-loss.tex` or any recent LaTeX.
