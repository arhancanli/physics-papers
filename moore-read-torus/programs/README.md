# Programs

`sh verify_all.sh PYTHON [part ...]` runs the parts below one after the other, writes full output to `work/` and compares the lines CHECK, VALUE and RESULT with `reference/`. Another version of a library may change a last printed digit; then compare the two files by eye.

| part | program | content |
|---|---|---|
| `planar_a`, `planar_b` | `planar_a.py`, `planar_b.py` | the 63 matrix inequalities (F1) of the planar certificate `data/cert_mr.json.gz`; both files are unchanged copies from https://github.com/arhancanli/moore-read-gap |
| `planar_refuse_a`, `planar_refuse_b` | `refuse_planar.py` | two altered certificates must be refused |
| `torus_a_14.5`, `torus_a_16`, `torus_b_14.5`, `torus_b_16` | `torus_a.py`, `torus_b.py` | the constants of Theorem 2.1 |
| `torus_a_refuse`, `torus_b_refuse` | same | period 13, and period 16 without the average over directions, must be refused |
| `lattice_a`, `lattice_b` | `lattice_a.py`, `lattice_b.py` | the lattice constants of Theorem 2.2 and Table 1, and altered constants that must be refused |
| `ed_1` to `ed_7` | `illustrate_a.py` | floating-point tests of single steps of the proof, and spectra on small tori |
| `spectra_count`, `spectra_allowed`, `spectra_allowed5`, `spectra_thin` | `illustrate_b.py` | floating-point spectra on tori of other shapes, on tori of the allowed size and on thin tori |

Programs `*_a` and `*_b` were written separately and use different arithmetic. `table.txt` contains the constants printed in the paper. Parts `ed_*` and `spectra_*` are illustrations and not part of the proof.

Measured on one laptop: all 23 parts take about 10 minutes. Part `ed_3` (an illustration) needs about 1.6 GB of memory for 20 seconds, every other part less than 0.6 GB.
