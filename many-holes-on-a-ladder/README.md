# Many holes on a two-leg t-J ladder: computer-assisted lower bounds for the share of holes in pairs

Paper: `many-holes-on-a-ladder.pdf` (source `many-holes-on-a-ladder.tex`), 1 January 2027.

**The question.** Take many electrons out of an antiferromagnetic ladder. Do the holes stand in pairs, each pair away from the other holes?

**The result.** For the standard two-leg t-J ladder (hopping t = 1 on the legs, t_r on the rungs, exchange with full spin flips J_l and J_r, the term -n n'/4 included), at zero temperature, in every ground state, at every doping 0 < x <= x_0 in the limit of infinite length:

| point | t_r, J_l, J_r | exactly one other hole in the window of 4 rungs: share at least, x_0 = 1/16 and 1/8 | and this hole is on the same or a neighbouring rung |
|---|---|---|---|
| P | 1, 0.4, 0.8 | 0.547, 0.504 | 0.459, 0.424 |
| Q | 0.6, 0.4, 1.0 | 0.749, 0.707 | 0.668, 0.630 |
| E (rounded from the experiment arXiv:2203.10027) | 0, 0.07, 1.4 | 0.775, 0.719 | 0.674, 0.626 |
| holes placed at random, any doping | | at most 0.397 | at most 0.284 |

The share is the mean over all holes and over the two windows of four rungs in which the hole stands on a middle rung. At point P, the only one with equal hopping on legs and rungs, the bound for close pairs is below one half: it is not shown that most holes are in close pairs there. Point E has only the couplings of the experiment, which had 7 rungs and a temperature of 0.77(2) J_r; no comparison with its data is made. A second theorem bounds the energy for every number of holes at once: E_L(n) >= E_L(0) - gamma n for every even L >= 8 and 1 <= n <= 2L, with gamma = 1.1472407 (P), 0.7789155 (Q), 0.6137286 (E).

**Not shown.** Superconductivity, motion or phase order of the pairs, a spin gap at finite doping, equal couplings or stronger legs (the ladder materials), four legs, the plane, the Hubbard model, any temperature above zero.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. Nothing is verified in a proof assistant.

## How to run the programs

    cd programs; PYTHON=python3 bash verify.sh LOGDIR

About 6 minutes on a laptop, below 300 MB; Python 3.10 or later with numpy, scipy and python-flint. The last lines must be `ALL AS EXPECTED` and the time. Damaged certificates inside the script must be refused. This checks the finite list of the paper (Section 5), not the parts proved on paper.

| file in `programs` | content |
|---|---|
| `checkc.py` | program C: one certificate in exact integer arithmetic, written from the statement in the paper; words `eps kappa ehat X Y` damage it |
| `checka.py`, `checkb.py` | programs A and B: the same in double precision with bounds for the rounding errors |
| `upperc.py` | the upper bound c as an exact rational number, and the exact check of e_low |
| `uppera.py`, `upperb.py` | the same in double precision, two different ways |
| `ringtest.py` | test of the counting on closed rings of 4 and 6 rungs, every number of holes, with three wrong variants |
| `table.py`, `verify.sh` | comparison, controls, table of the paper; complete run |
| `certs/*.npz`, `states/*.npz` | certificates and matrix product states: plain numeric arrays, read with `allow_pickle=False` |
| `tjw.py`, `mkcert.py`, `mps.py` | the search that found them (floating point; not part of the proof); `checka.py` and `uppera.py` take their local matrices from `tjw.py` |
| `figure.py` | Figure 1 |
| `logs` | outputs of a complete run |

Conventions of the certificates. Rung states: 0 empty; 1, 2 (c+_{1s} + c+_{2s})/sqrt 2 for s = up, down; 3, 4 the same with minus; 5 (c+_{1,up} c+_{2,down} - c+_{1,down} c+_{2,up})/sqrt 2; 6, 7, 8 the triplet with S^z = 1, 0, -1. `X_h_z_p` acts on k-1 rungs with h holes, 2S^z = z, leg parity p; `key_h_z_p` lists its basis, first rung = highest digit in base 9. `Y` acts on b rungs without holes, digits 5 to 8, counted from the hole outwards. Matrix product states: array `aNNN` belongs to rung NNN, indices (left, rung state, right).

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
