# Josephson coupling of two thin films of strongly bound lattice electrons: explicit two-sided bounds proportional to the contact area

Paper: `josephson-from-electrons.pdf` (source `josephson-from-electrons.tex`), 30 December 2026.

**The question.** Two superconductors joined by a weak contact exchange a current of electron pairs that depends on the difference of their phases (Josephson 1962). Can one prove this for electrons that hop one by one and attract each other only at short distance, without putting pairs or a mean field into the Hamiltonian?

**The result.** For one strongly simplified model, yes, as an inequality from both sides. Two films of two layers each are joined into a loop by two contacts of L x L bonds. Electrons hop with amplitude tau in the films and tau_w through the contacts, they attract each other with strength U on a site and V between neighbouring sites of a film, there is one electron per site, and the temperature is zero. phi = 2e Phi/hbar is the phase of the magnetic flux through the loop, q = 1 - |cos(phi/2)|, and E(phi) the lowest energy.
- For 0.9 <= V U/tau^2 <= 1, tau_w = 0.3 tau, tau/U <= 1/5000, every phi and all even L >= 1000:

      0.198 q - 0.0089  <=  (E(phi) - E(0)) / ((2 tau_w^2/U) L^2)  <=  2 q + 0.0088

  The paper has the formula for other parameters: V U/tau^2 down to 0.6, and down to 0.5 for tau_w <= tau/10, with smaller constants. So the coupling is proportional to the area of the contacts and to tau_w^2/U, uniformly in L.
- The largest current of the ground state is proportional to the area, with explicit bounds on both sides. The period is h/2e up to an error of order (tau/U)^2.
- Without the attraction V the coupling, to leading order in tau/U and divided by (2 tau_w^2/U) L^2, tends to zero for weak contacts: the films turn into a density wave that does not feel the flux. This is a limit without numbers; for a fixed contact strength it is not claimed that the coupling vanishes.
- If the flux is an added quantum variable with a capacitance, one constructed state with n flux quanta h/2e stays at least for a time that grows exponentially with L.

**What it does not say.**
- The films have only two layers. The errors in the comparison of electrons with pairs grow with the volume and do not cancel; they are harmless only because the volume is four times the area of a contact. For thick blocks there is a weaker statement without numbers.
- V must be tuned to a window next to tau^2/U, a tiny number compared with U.
- The pairs are bound on one site (tau/U about 1/1000 or less). Metals with large, weakly bound pairs are not covered. Exactly one electron per site; ground state only; no voltage, no temperature.
- The two bounds are a factor of about ten apart. This is not an exact cosine law. In the example the lower bound says nothing for |phi| below about 0.6.

**Earlier work.** D. Goel (26 December 2026, doi:10.5281/zenodo.25650132) proved, before this paper, two-sided bounds for the energy at every flux with period h/2e for electrons that hop one by one, in homogeneous crystals of small, weakly coupled cells and with a more accurate period. J. Lauwers and A. Verbeure (2004) computed the Josephson current rigorously for a mean-field model in which only pairs exist. What is added here is the contact: the proportionality to its area and to tau_w^2/U, with explicit numbers on both sides. We found no earlier theorem of this kind (searches of 30 December 2026; HAL was not searched).

**How it is proved.** (1) A local inequality for broken pairs, and a trial state of isolated broken pairs, compare the electrons with hard-core pairs, with an error of order (tau/U)^2 per site. (2) For the pairs, reflections in all planes and a weak measurement of the pair phase give the lower bound. Two programs bound the lattice sums. (3) The upper bound and the case V = 0 use the order parameter of one film.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing is verified in a proof assistant. The constants of Table 1 come from two separately written programs with outward rounding. The proofs use results of three other papers of this collection (folders `finite-twist`, `long-lived-currents`, `josephson-ring`), which were also made by AI systems and checked by no human specialist.

## How to run the programs (this does not verify the parts proved by hand)

    python3 -m pip install -r programs/requirements.txt
    bash programs/verify.sh python3 OUTFOLDER        # about five minutes, one thread, below 200 MB; last line RESULT ALL PASSED

| file in `programs` | content |
|---|---|
| `constants_a.py` | Table 1, interval arithmetic with one step outwards after every operation |
| `constants_b.py` | Table 1 again, written separately from the text, outward factors after every operation |
| `arithmetic.py` | the hand counts in exact fractions |
| `tests.py` | tests of the lemmas on 4 to 8 sites and four controls that must fail; floating point, not part of the proof |
| `verify.sh` | runs everything |
| `logs` | output of a complete run |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
