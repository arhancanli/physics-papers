# Occupation numbers and the averaged edge propagator of the Laughlin state: the exponent m

Paper: `laughlin-edge-exponent.pdf` (source `laughlin-edge-exponent.tex`), 31 December 2026.

**The question.** An electron that tunnels into the edge of a fractional quantum Hall liquid probes the electron propagator along the edge. Wen predicted in 1990, from an effective theory, that at filling 1/m this propagator falls with the power m of the distance: 3 at filling 1/3, while free electrons have 1. Does this exponent follow from the wave function that Laughlin proposed?

**The result.** Take the Laughlin state of N+1 particles, m = 1, 2, 3, ... Let n_l be the occupation of the orbital z^l and k = mN the highest occupied orbital.
- n_(k-j)/n_k = binom(m+j-1, j) (1 + O(N^(-1/8+4b+eps))) for all depths j <= N^b, for every b < 1/32; at all depths the ratio is at most a power of 1+j.
- Hence the electron propagator on the edge circle, divided by the part of the top orbital, converges to (1 - e^(i phi))^(-m) as a distribution in the angle, that is, for averages over arcs, also for arcs that shrink like N^(-c), c < 1/32.
- For the quasi-hole the exponent is 1/m.

**What it does not say.**
- It is a theorem on the ideal Laughlin wave function: no Coulomb interaction, no disorder, no reconstruction of the edge. It is not a derivation of the measured current.
- Pointwise convergence on the edge circle is open; only averages over arcs are controlled.
- The range N^(1/32) is theoretical: it reaches 10 only at N = 10^32, and the constants are not computed. The numbers for small N in Section 9 are shown separately and prove nothing about large N.
- With the usual model Hamiltonian the Laughlin state is the ground state only for a confinement of order 1/N (Proposition 2.1), so the window of voltages in which the law V^m is obtained shrinks to zero in units of the interaction. For m = 2 a sharper bound is due to F.-Y. Kuang (physics-commons issue 13989, 29 December 2026).

**What is new and what is not.** At fixed depth j the law for the occupations and the limits of the inner products of edge states are due to M. Kim (hexagonmath 2611.01496, version 1 of 30 November 2026, Section 8.1; version 2 of 14 December 2026). For m = 3 Kim also has the rate 1/N at fixed depth, which is better than ours. Version 1 also has the size n_k ~ N^(-(m-1)/2), stronger than our Lemma 8.1. New here are depths that grow with N, a uniform rate for every m without a spectral gap, a bound at all depths, and with them the propagator on the edge. The method, a loop equation and free energies of deformed droplets, is that of Bauerschmidt, Bourgade, Nikula, Yau and of Leblé, Serfaty. One published theorem is used as an input: the free energy expansion of Serfaty (arXiv 2003.11704). Where we searched is written in Section 1.3. HAL was not searched.

**How it is proved.** Newton's identity and a loop equation for the plasma that belongs to the wave function give the recursion j a_j = m (a_0 + ... + a_(j-1)) up to an error; without the error the solution is the binomial law. The error measures an anisotropy of the plasma. It is small except with a stretched-exponentially small probability, because the free energy hardly changes when the droplet is deformed by a flow that preserves areas.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs, which are done by hand)

    bash programs/verify.sh python3 OUTFOLDER

About four minutes, one thread, below 280 MB; numpy is needed. The last line must be `RESULT ALL PASSED`.

| file in `programs` | content |
|---|---|
| `exact.py` | occupations in exact rational numbers, in two ways up to N = 6 and in one way for N = 7, 8, for m = 2, 3; m = 1 as a control; damaged expansions must be refused |
| `identities.py` | single steps of the proofs, some with controls that must fail: the loop equation, the deformed droplet, the sign of one term in the quoted formula, the case m = 1, the largest confinement for which the Laughlin state is the ground state |
| `sample.py` | sampling with independent chains, N = 6 and 20 against exact values, N = 20 and 60 for Table 1 and the figures |
| `verify.sh` | runs everything and checks the controls |
| `logs` | outputs of a complete run (31 December 2026) |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
