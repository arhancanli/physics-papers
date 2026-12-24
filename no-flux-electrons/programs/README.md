# Programs

`sh verify_all.sh [python] [processes at a time]` runs the pieces in `pieces.txt`, writes `out/NAME.log`, and lets `judge.py` compare the numbers
with conditions. It ends with `ALL VERIFIED` and exit status 0 only if every piece passes and all controls are refused. A piece that was
interrupted is run again at the next call; delete `out/` to start from the beginning. 60 pieces, about 20 minutes one after the other. Largest memory: about 630 MB (`seven_three_blocks`; `seven_constants` 550 MB), all others
below 440 MB. Reference logs: `logs/`. The programs and logs of the 35 pieces of version 2 are unchanged; the 25 new pieces are at the end of `pieces.txt`.

## Used by the proof
- `certificate.py`: Y(0.11) <= 0.2519932 and a_* >= 0.0256 (exact rational arithmetic). With the argument `control` it claims too much and must be refused.
- `constants.py`: Watson's constant, j, nu, a_1, model B (interval arithmetic, python-flint). With `control` it must be refused.
- `cert1.py`, `cert2.py` with the input `blockA.json`: the statement about block (IV) in Proposition 2.1 (levels for all numbers of electrons, J_0, alpha). Two programs
  without common code: floating matrices with bounds for all rounding errors; Cholesky factorisations and ball arithmetic (python-flint). `blockA.json` holds the
  numbers of the block times 64, as T_ij = -t_ij, in the order 01 02 03 11 22 33 12 15 13 16 23 26. Six controls must be refused for a stated reason:
  90 per cent of the repulsion (`U`, both programs), another contact orbital (`contact`, both), an error of 0.1 put into the coefficients (`noise`, program 1),
  and a block counted with a wrong factor 2 (`double`, program 2).
- `block2_constants.py` with `blockII.json`: the constants of block (II) at t = U/8 for Theorem 2.6 (Table 2). It computes every entry again and confirms that the table is rounded outward. `d` in the file is d_0, ..., d_12 of
  Appendix A.2, `alpha` and `tau` are p(k/8) and q(k/4), `eo`, `ge` the lowest odd level and the gap, `z0` a lower bound of kappa/(4 J_0), `Im` = I(2), `d2pp` = d_*, `n0`, `cLE`, `cO`, `cR` = n, n_e, n_o, n_P, `tauP` = s_P, `ns`, `nsE` = s, s_e, `ne`, `nee`, `nE` = s_1, s_2, s_3.
  Controls that must be refused: another hopping (`hopping`, t = U/7), another contact orbital (`contact`), a table entry that is too small (`table`).
- `block2_sum.py`: the sum of Appendix A.8 in ball arithmetic, for the three pairs (lambda_1, a) of Theorem 2.6. Controls: a larger a (`control_sum_claim`), lambda = 1.3 * 10^(-4) U (`control_sum_hopping`), no feedback, c_1 = 0 (`control_sum_feedback`).
  Where double precision enters in these two programs is said in Section 15.1 of the paper.
- Block (I): not here, but in the folder `pair-order-triangles`, `certificate/`.

## Block (V), floating point, not part of the proof
- `block_v.py` (new in version 5; run it by itself, it is not one of the 60 pieces of `verify_all.sh`): levels of the block, J_0, alpha, the effective attraction, the range of the repulsion with a pair, other site energies, random changes of all numbers.
  It compares its results with the numbers quoted in Sections 2.3, 3.1 and 15.4 of the paper; log: `logs/block_v.log`. The proof for this block is formal, see `../lean`.

## Tests, floating point, not part of the proof (`tests/`)
Seven sets, written separately. No set uses code of another one.
- `one_*`: blocks; two coupled blocks; Section 4 directly, on a ring of four sites without spin; the feedback round by round; the regain feedback; the pair magnet with uniform flux; model B on a ring and on 4x2 sites
  (with and without the crystal signs).
- `two_*`: the complete chain on a ring of four one-orbital sites; the operator inequality with adversarial sources; model B; its controls; tori with L = 4, 6; block (III).
- `three_*`: block (III), all numbers of electrons; two blocks, the energy destroyed by a measurement; sizes in physical units (`three_scales`: a conversion of units, not a test).
- `four_*`: blocks (I) to (III); the constants again; the rotation and the limit alpha -> 1.
- `five_*` (new in version 2): `five_count`, the rough count behind the 10^(-1280), 10^(-6) U and 10^(-5) of the paper, for all four blocks; `five_window`, block (IV):
  levels, J_0, alpha, the range of the repulsion with a pair, and controls without site energies and without repulsion.

- `six_*` (new in version 3, written together with Appendix A): `six_sum`, the sum of Appendix A.8 by a second program, also with the best parameters for other lambda; `six_constants`, the constants by another route and other values of t/U;
  `six_identities`, the feedback, the noise bound, the generator on a bond, the star; `six_rings`, the inequality (A.7) on rings of hard-core bosons; `six_two_blocks`, two coupled blocks (II).
- `seven_*` (new in version 3, from a separate derivation, written before the programs of set six were read): `seven_constants`, `seven_sum`, the same once more (`tests/seven_constants.json` is the output of `seven_constants`, which writes it again to `out/`); `seven_clusters`, Lemma A.1 by enumeration; `seven_rings`, (A.7) in 72 random cases;
  `seven_plane`, the pair magnet on 4 x 4 sites; `seven_size`, smaller lambda, the best lambda, units, the size below which the quantisation of the flux is enough; `seven_margin`, the margin without errors, and block (IV);
  `seven_three_blocks`, an open chain of three blocks (II) against Lemma A.4; `seven_four_blocks`, a ring of four blocks (II) at lambda = 10^(-4) U, and (`_b`) at 0.1 U with and without the crystal signs. Without the signs a flux must lower the energy.

## Reading the comments of the test programs
The comments of sets six and seven use the numbers of version 3. In their output `a` is the coefficient a_0 of Appendix A.8, `PP` and `Q` the two parts of the error of the slot operator, `d1` to `d5` the disturbance of the terms of first to higher order,
`ro`, `re`, `roo` the bounds of Lemma A.4, `th1` theta_1, `dE` an energy difference. The tests of sets one to four were written for a working text with another numbering and notation. `Dl` there is alpha in the paper, `lam` is lambda or the damping mu,
`q` or `u_x` the probability of an excited block, `[PS] (op)` is Theorem 5.3, `(3.1)` Proposition 14.1, `(4.2)` Lemma 7.1, `(4.3)` equation (8.2), `(4.4)` equation (8.5),
`(4.5)` the sum in Section 8.7, `(4.6)` Lemma 8.2, `Section 4` Sections 7 and 8, `Section 6` Section 6 and 8.6, `Lemma E` Lemma 10.1, `[XY]` the paper on hard-core bosons.
