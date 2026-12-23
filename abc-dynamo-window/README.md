# The first dynamo window of the 1:1:1 ABC flow: a computer-assisted enclosure

Author: Arhan Canli

| file | content |
|---|---|
| `abc-dynamo-window.pdf`, `abc-dynamo-window.tex` | the paper and its source |
| `programs/` | two programs whose mathematical parts share no code, the lists of statements, controls, reference logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

The flow u = (sin z + cos y, sin x + cos z, sin y + cos x) is given and steady. A weak magnetic field B with the same period 2 pi obeys
dB/dt = curl(u x B) + (1/Rm) Laplace B, div B = 0. For all such fields, in all five symmetry classes and with a mean value allowed:

1. There is a number R1 in (8.933815795, 8.933817795) and a number R2 in (17.554539263, 17.554739263).
2. For 0 < Rm < R1 and for R2 < Rm <= 17.7 nothing grows.
3. For R1 < Rm < R2 exactly two modes grow. They are a complex conjugate pair on the whole interval.
4. The growth rate crosses zero once at R1 and once at R2, with non-zero speed.
5. The growth rate is enclosed at nine values of Rm between 8.7 and 18.

## Limits

- Only magnetic fields with the period of the flow are covered. Fields that vary on a longer scale may grow at smaller Rm.
- Nothing is proved about growth in all classes above Rm = 17.7, about the second window, or about Rm going to infinity (fast dynamo).
- The velocity is prescribed. The action of the field on the flow (saturation) is not in the model.
- The ABC flow is a model flow. Nothing follows for the Earth, the Sun or an experiment.
- The window itself has been known from numerical work since the 1980s. This is not the first proof that some smooth steady flow is a dynamo.
  A preprint of 14 December 2026 (doi 10.5281/zenodo.24900400), which we did not know when version 1 was written, states a computer-assisted proof of one growing mode on nearly the same window; it says nothing about other modes or about the absence of growth. We have read its abstract only. Several of the original papers were not accessible to us; the paper says which.
- The proof rests on IEEE 754 arithmetic, two short compiled loops (program 1) and the Arb library (program 2). No statement rests on the accuracy of a BLAS or LAPACK library.
- No human specialist has reviewed the paper or the programs.

## Checking it

`programs/verify_all.sh` repeats both programs, the controls and the assembly. It works in small parts and can be stopped and started again at any time.
Programs and data: https://github.com/arhancanli/physics-papers

## Use of AI

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
