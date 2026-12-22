# Programs for "A uniform spectral gap in the Yao-Kivelson model throughout its phase with odd Chern number"

Requirements: Python 3.12 or newer with numpy, scipy and python-flint (`python3 -m pip install -r requirements.txt` gives the versions we used). `./run_all.sh python3` runs every certificate program, one after the other, and writes `output/*.txt`; `data/` holds the numbers that later programs read. Any program can also be started alone from this folder. The reference output in `output/` and the numbers in `data/` come from a run in a fresh copy of this folder, with up to three programs at the same time and `contents_a.py` split into three parts; `output/run_all.log` has the times and the memory. The output of `torus_3x3_all.py`, `alternating.py` and of `small_tori.py big`, `more` and `even` comes from earlier runs of the same programs. `SHA256SUMS` in the folder above lists all files (`shasum -a 256 -c SHA256SUMS`).

"Shares no code" means: no common function apart from numpy, scipy and python-flint.

## Constants used in the proofs

| paper | programs | output |
|---|---|---|
| Table 1, program A | `program_a.py` (with `star_patterns.py`) | `table1_A.txt` |
| Table 1, program B | `program_b.py`, `program_b_interval.py` | `table1_B.txt` |
| all 120 contents at x = 1, program A | `contents_a.py 56 0 1`, then `contents_a.py 56 merge` | `contents_A.txt`, `data/contents_a.json` |
| the same, program B | `contents_b.py 40` | `contents_B.txt`, `data/contents_b.json` |
| the same, program C | `contents_c.py` (with `common_c.py`) | `contents_C.txt`, `data/contents_c*.jsonl` |
| functional J(P) (called W in the code), first program | `weights_1.py`, `weights_1_geometry.py` | `weights_1.txt` |
| functional J(P), second program; Table 2; scalar constants for L = 850 | `weights_2.py`, `table_size.py` | `table_size.txt` |
| honeycomb pattern, kappa = 0, programs A and B | `honeycomb_a.py`, `honeycomb_b.py 45` | `honeycomb_A.txt`, `honeycomb_B.txt` |
| honeycomb pattern, small kappa, programs A, B and C | `kappa_vortex_ab.py`, `kappa_vortex_c.py` | `kappa_vortex_AB.txt`, `kappa_vortex_C.txt` |
| delta(kappa), three programs | `kappa_delta_1.py`, `kappa_delta_2.py`, `kappa_delta_3.py` | `kappa_delta_1.txt` and so on |
| fermion gap, two programs; Pfaffians; Chern number | `gap_grid.py`, `gap_boxes.py` | `gap_grid.txt`, `gap_boxes.txt` |

Programs A and C use double precision with error bounds or with margins that exceed the rounding errors by many orders of magnitude, as described in the appendix on the certificate programs. Program B uses integers, fractions and ball arithmetic.

## Machine-checked proof

`lean/TraceNormReflection.lean` proves the reflection inequality for trace norms (Lean 4.35.0, Mathlib commit 56a005855e). In a Lake project with this Mathlib: `lake env lean TraceNormReflection.lean`. Main statement: `trace_norm_reflection`.

## Numerical checks, not part of the proofs

| paper | programs | output |
|---|---|---|
| spins against fermions, 12 spins | `spin_check.py` | `spin_check.txt` |
| Table 3, row 3x3: all 2^28 combinations of flux pattern and boundary condition | `cc -O3 -shared -fPIC -o tracenorm.so tracenorm.c -framework Accelerate` (or `-llapack -lm`), then `torus_3x3_all.py 0.1 0.2 0.5 1 1.5 1.6 1.7` | `torus_3x3_all.txt` |
| Table 3, other rows (a search) | `small_tori.py table`, `small_tori.py big`, `small_tori.py more`; `small_tori_lowrank.py` | `small_tori_*.txt` |
| tori with L1 L2 even (a search) | `small_tori.py even` | `small_tori_even.txt` |
| alternating chirality, all vortex sets | `alternating.py 4 3 0.1 0.2 0.5 1 1.5 1.6 1.7`, the same for `5 3` | `alternating.txt` |
| 24 spins, Lanczos in the full spin space | `cc -O3 -o spins24 spins24_lanczos.c -lm`, then `./spins24 1 1 0`, `./spins24 1 1.6 0`, `./spins24 1 1 1 1` | `spins24.txt` |

The programs for the other numerical checks of the last appendix are not included.
