# Size ceilings for the photon lifetime of hollow metal cavities

How long a photon lives in a hollow metal cavity is limited by the size of the cavity and the quality of its surface. The paper gives ceilings that hold whatever the shape within a class: star-shaped cavities, pipes with metal rods in TM modes, and, in weaker form, re-entrant cavities. It also shows by computation that the star shape cannot simply be dropped.

* `hollow-cavity-ceiling.pdf`, `.tex`: the paper. Page one says what a builder of accelerating cavities, axion detectors and quantum memories reads off, and what is not covered.
* `programs/closed_forms.py`: exact modes of sphere and pipe against the identities and the ceilings.
* `programs/axisym.py`: accelerating cell, half ellipsoid, re-entrant posts.
* `programs/rods_sources.py`, `programs/rods_mesh.py`: two independent computations of the discs with rods that exceed the star-shape ceiling.
* `logs/`: output of the four programs.
* `verify.sh`: checks the file list and runs everything again (half a minute to two minutes, depending on the machine). `PYTHON=python3 bash verify.sh`; needs numpy and scipy.

The proofs in this paper were made by AI systems; no human specialist has checked them. The numbers are floating point.
