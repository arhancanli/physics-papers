# No free moment is left: a spin 1/2 coupled to the free electrons of a metal by an antiferromagnetic exchange of any strength

Paper: `no-free-moment-in-a-metal.pdf` (source `no-free-moment-in-a-metal.tex`), January 2027.

**The question.** A magnetic atom that stands alone responds to a weak field the more strongly the colder it is (Curie's law, 1/4T for a spin 1/2). In a metal the electrons exchange their spin with the atom. Is its moment then gone at low temperature, also if the exchange is very weak? This is the core of the Kondo effect (Kondo 1964; Anderson, Yuval, Hamann 1970; Wilson 1975).

**The answer.** Yes, in this sense: the response of the spin to a field that acts on it stays below a bound that is the same for all temperatures. This is proved for every strength, if the exchange is antiferromagnetic and the electrons of the metal do not interact with each other.

- One spin 1/2 is coupled by `J s.S`, `J > 0`, to one orbital. The lattice, its dimension and the number of bands are arbitrary. The only condition: near the Fermi energy the local density of states of this orbital is positive and five times continuously differentiable.
- Then, in infinite volume and for all temperatures `T <= 1`, the correlation of the spin in imaginary time is at most `C/(1+tau)^2` for `tau <= 1/(2T)`. So the susceptibility of the spin stays bounded as `T -> 0`.
- Simple cubic lattice: every Fermi energy inside the band (-6, 6) except -2 and 2. Square lattice: every one in (-4, 4) except 0.
- The same holds for the Anderson impurity with every repulsion `U >= 0`.
- If the density of states is also stationary at the Fermi energy (cubic lattice at half filling), the response of the impurity to a uniform field is bounded too.

**What is not shown.** The electrons of the metal do not interact with each other, and both spin directions see the same metal (no spin-orbit coupling, no magnetic order). No Kondo temperature: for small `J` the bound is `exp(C'/J^2)`, far above the expected `exp(1/(rho J))`. No limit `T -> 0`, no Wilson ratio, no minimum of the resistance. One impurity, spin 1/2, one channel only; for spin 1 or two channels the proof stops, as it must, and the paper names the line. Van Hove energies are excluded. Nothing new to measure follows.

**What was known.** Mattis 1967: the ground state in a finite metal is a singlet for `J > 0`. Hepp 1970 (abstract known through a web search only): analyticity in the coupling at positive temperature and bounds on the scattering amplitude that are uniform in the temperature. Andrei and Wiegmann 1980: exact solutions for a linear spectrum. Benfatto, Gallavotti and Jauslin 2015: a finite susceptibility in a hierarchical model. Our earlier paper (folder `kondo-bounded-susceptibilities`): the same bound for a uniform chain. New here: every lattice, through a smooth wave packet on an auxiliary chain. The paper says which texts were read.

**Check it.** `./verify.sh` (Python 3 with numpy, scipy and mpmath, and a C compiler `cc`; a few minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/ed_check.py` and `programs/measure_check.py` test the inequalities on small exact systems, `programs/packet_check.py` and `programs/hosts_check.py lemma` the estimates for slow fields, `programs/hosts_check.py nrg` computes susceptibilities by numerical renormalisation, `programs/mc_check.py` (with `programs/worldline_mc.c`) by a Monte Carlo method without a logarithmic grid. All contain controls that must fail. They are floating-point tests and no part of the proof. Nothing was checked by a proof assistant.

The proofs in this paper were made by AI systems; no human specialist has checked them.
