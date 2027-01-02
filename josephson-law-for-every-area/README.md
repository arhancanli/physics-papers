# Josephson's cosine law with one error bound for contacts of every area: lattice electrons with pair hopping, and arrays of rotors

Paper: `josephson-law-for-every-area.pdf` (source `josephson-law-for-every-area.tex`), 2 January 2027.

**The question.** Between two superconductors that touch weakly a current flows without voltage; it follows the sine of the difference of their phases, and the energy follows the cosine (Josephson 1962). The usual derivation expands in the coupling of the contact. For a large contact the total coupling is large, however weak each bond is. In mean-field models the current has been computed rigorously before (Lauwers and Verbeure 2004). Can one prove it from a Hamiltonian with interactions of short range, for contacts of every area, with one error bound?

**Answer 1, electrons.** Two banks of lattice electrons with on-site attraction of any strength, or of hard-core pairs: any finite graph, disorder, density and temperature. Pairs hop through N contact bonds with amplitude lambda, and a pair field h > 2 lambda acts at every site of the contact. Electrons whose phase is held only far from the contact are not covered. Then the free energy is -2 lambda (sum of m m') cos(phi) + const, with an error of at most 5.1 lambda^2 N/(h - 2 lambda). Here m and m' are the pair amplitudes of the two surfaces; the error is small compared with the main term only if they are not small and lambda is far below h. The pair field is what a large superconductor does to a thin film that lies on it: it imposes its phase.

**Answer 2, arrays of small islands (quantum rotors).** The phase is held only at the far faces, or by a flux through a ring; there is no field at the contact. The cosine law holds with one relative error for all areas, for all coupling strengths but countably many. How small lambda must be is not computed; where the surface order persists, it must shrink at least as fast as one over the thickness.

**What one reads off.** The critical current is (2e/hbar) times 2 lambda times the sum of m m': the product of the pair amplitudes at the two surfaces, not in the bulk. The second harmonic of the current has a ceiling of order lambda/h that does not grow with the area. Every contact site needs a pair field: in a small example with one site left out the main part fell to between 50 and 100 per cent of the rule, depending on the hopping inside the bank.

**What is not shown.** Electrons whose phase is held only far away; single electrons crossing the contact, as in ordinary tunnel junctions; a number for the largest lambda in answer 2; order of the plain attractive Hubbard model when the field goes to zero; voltage, time dependence and dissipation.

**What was known.** That the partition function of one superconductor in a pair field has no zeros near real fields is due to others: P. Sao (15 September 2026) and C. Rayudu, T. Misawa, A. Zhao, J. Takahashi (arXiv 2609.23942), for spins T. Asano (1970) and M. Suzuki, M. E. Fisher (1971). The paper proves the version that it needs.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, one to three minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `contact.py` tests the theorem for electrons and pairs, `rotors.py` the theorem for rotors, both on small systems and in floating-point arithmetic. Each has false versions that must fail. The programs are tests and not part of the proofs.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
