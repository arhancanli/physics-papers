# For every phonon spectrum the maximum of the Eliashberg gap function exceeds (pi/2) k T_c

A short paper with a computer-assisted proof, its programs and their output.

In one sentence: in isotropic one-band Eliashberg theory without Coulomb repulsion (mu* = 0), 2 max Delta(i omega) > pi k T_c for every phonon spectrum that ends at some frequency and every non-negative zero-temperature solution (existence assumed).

What it does not say: an experiment measures the gap edge at real frequencies, not Delta(i omega). That the edge is not smaller than Delta(i0), and that Delta(i omega) is largest at omega = 0, is numerical only.

- `gap-function-floor.pdf`, `.tex`: the paper.
- `programs/small.py`: phonon frequencies up to 0.1 (units 2 pi T_c). `programs/big.py`: 0.1 to 10000. `programs/tail.py`: the costs of the tail lemma.
- `programs/ball.py`: the explicit bounds again in ball arithmetic; up to 0.1 the whole bound with its own verdict.
- `programs/check.py`: random profiles, the quantities from their definition, no bound used. `programs/onemode.py`: the table on page one (floating point).
- `programs/run.sh`: `main`, `ball`, `control` (larger constants, must be refused), `test`, `onemode`. `programs/logs`: the output.
- `verify.sh`: checks `SHA256SUMS`, runs `main` and compares the output (about two minutes on a laptop). `verify.sh all` also runs `ball` (about eight minutes more).

Needed: Python 3 with numpy and python-flint; every process stays below 300 MB.

The proofs in this paper were made by AI systems; no human specialist has checked them.
