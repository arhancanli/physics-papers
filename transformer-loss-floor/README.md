# How much can a new core shape save? A loss floor for transformers, and twelve catalogue cores compared with the best plain closed core

For given materials, frequency and power, the least loss of a transformer is set by one number of its shape and size (unit 1/length). The paper proves floors for this number and compares, by computation, twelve catalogue ferrite cores with the best plain closed core in the same outer box. Cooling, insulation distances and winding loss at high frequency are not in the comparison.

* `transformer-loss-floor.pdf`, `.tex`: the paper. Page one holds the table for designers.
* `fields/`: six stored fields; each proves one floor.
* `programs/ballcheck.py`: proves the six floors in ball arithmetic (rigorous, a few seconds). This is the only program on which a theorem rests.
* `programs/gridfield.py`, `makefield.py`: how the fields were found (proves nothing).
* `programs/pot2d.py`: round designs; `boxpot.py`: closed cores in rectangular boxes; `table.py`: the twelve catalogue rows (all in ordinary floating point).
* `logs/`: full outputs. `verify.sh`: checks the files, the proofs and two rows in about two minutes (Python 3 with numpy, scipy, mpmath, python-flint).

The proofs in this paper were made by AI systems; no human specialist has checked them. No transformer was built or measured.
