# Programs

`sh verify_all.sh [python] [processes at a time]` runs the pieces in `pieces.txt`, writes `out/NAME.log`, and lets `judge.py` compare the numbers
with conditions. It ends with `ALL VERIFIED` and exit status 0 only if every piece passes and all controls are refused. A piece that was
interrupted is run again at the next call; delete `out/` to start from the beginning. Largest memory: about 260 MB. Reference logs: `logs/`.

## Used by the proof
- `certificate.py`: Y(0.11) <= 0.2519932 and a_* >= 0.0256 (exact rational arithmetic). With the argument `control` it claims too much and must be refused.
- `constants.py`: Watson's constant, j, nu, a_1, model B (interval arithmetic, python-flint). With `control` it must be refused.
- `cert1.py`, `cert2.py` with the input `blockA.json`: the statement about block (IV) in Proposition 2.1 (levels for all numbers of electrons, J_0, alpha). Two programs
  without common code: floating matrices with bounds for all rounding errors; Cholesky factorisations and ball arithmetic (python-flint). `blockA.json` holds the
  numbers of the block times 64, as T_ij = -t_ij, in the order 01 02 03 11 22 33 12 15 13 16 23 26. Six controls must be refused for a stated reason:
  90 per cent of the repulsion (`U`, both programs), another contact orbital (`contact`, both), an error of 0.1 put into the coefficients (`noise`, program 1),
  and a block counted with a wrong factor 2 (`double`, program 2).
- Block (I): not here, but in the folder `pair-order-triangles`, `certificate/`.

## Tests, floating point, not part of the proof (`tests/`)
Five sets, written separately. No set uses code of another one.
- `one_*`: blocks; two coupled blocks; Section 4 directly, on a ring of four sites without spin; the feedback round by round; the regain feedback; the pair magnet with uniform flux; model B on a ring and on 4x2 sites
  (with and without the crystal signs).
- `two_*`: the complete chain on a ring of four one-orbital sites; the operator inequality with adversarial sources; model B; its controls; tori with L = 4, 6; block (III).
- `three_*`: block (III), all numbers of electrons; two blocks, the energy destroyed by a measurement; sizes in physical units (`three_scales`: a conversion of units, not a test).
- `four_*`: blocks (I) to (III); the constants again; the rotation and the limit alpha -> 1.
- `five_*` (new in version 2): `five_count`, the rough count behind the 10^(-1280), 10^(-6) U and 10^(-5) of the paper, for all four blocks; `five_window`, block (IV):
  levels, J_0, alpha, the range of the repulsion with a pair, and controls without site energies and without repulsion.

## Reading the comments of the test programs
The tests were written for a working text with another numbering and notation. `Dl` there is alpha in the paper, `lam` is lambda or the damping mu,
`q` or `u_x` the probability of an excited block, `[PS] (op)` is Theorem 5.3, `(3.1)` Proposition 14.1, `(4.2)` Lemma 7.1, `(4.3)` equation (8.2), `(4.4)` equation (8.5),
`(4.5)` the sum in Section 8.7, `(4.6)` Lemma 8.2, `Section 4` Sections 7 and 8, `Section 6` Section 6 and 8.6, `Lemma E` Lemma 10.1, `[XY]` the paper on hard-core bosons.
