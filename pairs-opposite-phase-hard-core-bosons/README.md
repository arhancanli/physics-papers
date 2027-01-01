# Pairs of hard-core bosons outside the condensate have the opposite phase to the condensate: an exact sign for |V| <= 2t at every density

Preprint, 1 January 2027. Hard-core bosons with hopping t >= 0 and interaction |V| <= 2t on every pair of sites, on any finite graph,
with arbitrary site energies (equivalently easy-plane spin-1/2 magnets with unfrustrated coupling in the plane).

**What is proved.**
1. With a field that fixes the phase of the condensate (b -> positive mean): `<b(v)^2> <= <b(v)>^2` for every real mode v, at every density and
   temperature. In spins: the variance of S^x(v) is at most the variance of S^y(v), for every spatial mode, if the field points along x. Also for static susceptibilities.
   Sharper at equal times: `<b(v)^2> <= (1-1/m) <b(v)>^2` for v on m sites; so `<b_x b_y> <= <b_x><b_y>` for every pair of sites, and the component S^y of the total spin is never squeezed.
2. Without a field, for the ground state with N particles and grand canonical states on a torus: `<b*_0 b*_0 b_k b_(-k)> <= 0` for every k != 0, and the
   absolute values add up to `<b*_0 b*_0 b_0 b_0>`. The same sign for every real orbital orthogonal to the condensate orbital in a trap.
3. The range |V| <= 2t cannot be enlarged on either side: for two bosons on a torus with equal sides the sign is that of -(1 + (V/2t) gamma_k), for every V,
   with gamma_k the mean of cos k_i.

**What is an approximation.** Linear spin waves give the line 1 + (V/2t) gamma_k = 0 at every density inside the uniform superfluid. Near half filling
it does not describe small clusters beyond V = 2t (4x4 sites, 5 to 8 bosons).

**What is not proved.** That a condensate exists; anything beyond |V| = 2t for more than two bosons; fixed particle number at positive temperature; softer cores.

The proofs in this paper were made by AI systems; no human specialist has checked them.

## Files
- `pairs-opposite-phase-hard-core-bosons.pdf`, `.tex`: the paper
- `programs/field_test.py`: item 1 on random graphs, equal times (also the sharper form) and static susceptibilities, with two controls that must be violated
- `programs/times_and_temperature.py`: the inequality behind item 2 with operators at arbitrary imaginary times, with a control
- `programs/pairs_on_tori.py`: the pair amplitudes of item 2 on tori, and where they change sign
- `programs/two_bosons.py`: item 3 from the relative wave function; signature of the two-site gate
- `programs/near_half_filling.py`: the signs near half filling (separate run)
- `programs/verify.sh`: runs the other four; `programs/reference-output.txt`: its output here

All tests are in floating point on small systems. They illustrate the theorems and do not replace the proofs.

## Relation to earlier work
The opposite sign at weak coupling is part of Bogoliubov's theory (1947). The method is that of Lee and Yang (Suzuki and Fisher 1971, Newman 1975, Dunlop 1979,
Lieb and Sokal 1981, Borcea and Branden 2009). For the uniform mode in a uniform field the inequality between the longitudinal and the transverse susceptibility is a known
consequence of the Lee-Yang theorem; T. Miyao (arXiv:2605.30663, Remark 7.2) states it for the Heisenberg antiferromagnet in a staggered field.
For classical rotators F. Dunlop (1976) gives two-sided inequalities between parallel and transverse correlations.
Added here: all modes, equal times, and the sign of the pairs at every wave vector. K. Misaki (hexagonmath.org/abs/2612.06186) used the same class of polynomials on the square lattice.

## Searches (1 January 2027)
DataCite and Crossref, 12 queries (sign of the anomalous average; pair correlations at opposite momenta; fragmentation and exchange energy; stable polynomials and the XXZ model;
longitudinal and transverse fluctuations; Lee-Yang theorem and easy-plane magnets); titles of the arXiv listings cond-mat.quant-gas, math-ph and (by title words) cond-mat.str-el for November and December 2026, with three abstracts;
DataCite records since 30 October 2026 in four word groups, by title;
titles of hexagonmath.org preprints (December 2026 list, 13299 entries), two texts searched by words; GitHub repositories, issues and pull requests, 8 word groups, and two forums; nineteen web searches. HAL was not searched.
No statement of this kind was found. This is no proof that none exists.
