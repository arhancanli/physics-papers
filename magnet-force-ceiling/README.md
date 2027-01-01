# How hard can permanent magnets push? An upper limit for levitation over a superconductor

An upper limit for the force per area between permanent magnets and a superconductor (or a second magnet array) across a flat gap, for every arrangement of the magnets: proved for thickness/gap up to 16.387 (flat superconductor, two arrays) and 9.067 (superconductor of any shape below the gap, free of flux). A Halbach array of the right wavelength reaches it over a flat superconductor. With perfect pinning, cooled in the field of the same magnets no closer than the working gap, the limit is twice as high, and it is reached. Iron must be counted as a magnet of about 2.1 T.

* `magnet-force-ceiling.pdf`, `.tex`: the paper. The opening section holds the table for designers, the limits in practice and the list of what is not covered.
* `programs/threshold.py`: interval arithmetic for the two thresholds 16.387 and 9.067 (Lemma 3). 
* `programs/threshold_second.py`: the same two thresholds from another formula with other arithmetic (Python standard library only). These two are the only programs a proof depends on.
* `programs/second_check.py`: blocks in real space, relaxed optimum, stacked layers, iron, factors for losses, by other methods (floating point).
* `programs/tables.py`: the tables, the values beyond the threshold, one bearing, the motor (floating point).
* `programs/bem.py`: tests with shaped, pinned and lossy superconductors: `bem.py shapes`, `bem.py beyond`, `bem.py history` (floating point).
* `logs/`: the output of these runs.

Check: `PYTHON=python3 bash verify.sh` (about 20 seconds on a laptop; Python 3 with numpy and mpmath). It runs `threshold.py`, `threshold_second.py`, `second_check.py`, `tables.py` and `bem.py history`; `bem.py shapes` and `bem.py beyond` take a few minutes more and are run by hand.

The proofs in this paper were made by AI systems; no human specialist has checked them.
