# An enclosure of the critical magnetic Reynolds number of the Dudley-James s2t2 flow in a ball

Arhan Canli

| file | content |
|---|---|
| `ball-dynamo.pdf`, `ball-dynamo.tex`, `figures/` | the paper, its source and the data of the two figures |
| `programs/` | the two programs, the list of statements and the controls, with a README of their own |
| `logs/` | logs of the complete runs of both programs and of the controls |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The programs are at https://github.com/arhancanli/physics-papers.

## What the paper proves

The flow in the unit ball is u = curl(r^2 sin(pi r) P2(cos theta) r^) + 0.14 curl curl(r^2 sin(pi r) P2(cos theta) r^), with an insulator outside the ball. The magnetic field B obeys the induction equation with magnetic Reynolds number Rm (radius 1, magnetic diffusivity 1, velocity as written, maximal speed 0.94022).

1. 0 <= Rm <= 53.55859375: every magnetic field decays exponentially.
2. 53.56640625 <= Rm <= 54: there are exactly two eigenvalues with non-negative real part, one each in the classes exp(i phi) and exp(-i phi). They are equal, real and positive, so the field grows without oscillating.
3. 54 <= Rm <= 66: in each of these two classes there is exactly one such eigenvalue, real and positive.
4. Between 0 and 54 there is exactly one critical value. It lies between 53.55859375 and 53.56640625. In units of the maximal speed this is between 50.357 and 50.365, in units of the root mean square speed between 31.448 and 31.454. (The two speeds are enclosed by one program, `flow_speed.py`; everything else by two.)

## Limits

- The flow is prescribed and the magnetic field does not act back on it (kinematic problem). The flow slips along the wall.
- Nothing is proved for Rm > 66, for other flows, or for classes other than exp(+-i phi) between 54 and 66.
- Dynamo action in a ball was proved for other flows long ago (G. Backus 1958, A. Herzenberg 1958). For this smooth flow we know of numerical values only; the published value is 54.
- The paper of Dudley and James (1989) was not accessible to us except for its abstract; the flow above is the one we know from the later literature. The theorem does not depend on this.
- No statement about a planet, a star or an experiment.
- An AI system that had not taken part in the work checked the proofs and the programs for Rm up to 57; the paper says what it did. A second AI system read the final text and both programs and tested the range 57 to 66 in floating point with matrices of its own. No human specialist has reviewed this work.

## How to verify

Python 3.12 or newer (the listed versions of numpy and scipy need it). In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 reference       # do the logs of both programs cover the theorem? (one second)
    sh programs/verify_all.sh python3 speed p1-m1     # single parts, see programs/README.md
    sh programs/verify_all.sh python3                 # everything; about three and a half hours, can be interrupted and resumed

The programs prove the finite part, Proposition 6.1 of the paper. The rest of the proof is in the text and has to be read.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
