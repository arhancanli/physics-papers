# Almost every uniform spin-1/2 chain of prime length at least five has no two equal energy gaps

Paper: `no-equal-gaps-in-spin-chains.pdf` (source `no-equal-gaps-in-spin-chains.tex`), 1 January 2027.

**The question.** Proofs that an isolated quantum system comes to rest use a condition: no two pairs of energy levels have the same distance. For uniform (translation invariant) chains with couplings of short range this was a conjecture (Huang and Harrow, arXiv 1907.13392, Conjecture 2; Pilatowsky-Cameo and Choi, arXiv 2409.07516, Conjecture S1): it should hold for all couplings except a set of measure zero.

**The answer.** It is true for rings of N qubits for every prime N >= 5 and every range k >= 2, and for rings with 2^m states per site (m >= 2) for every prime N >= 3. For qubits with couplings between neighbours only it fails on the rings N = 3 and N = 4 for all couplings. The theorems of the two papers concern large N and are untouched by these small exceptions.

**What follows.** Along prime lengths, for almost every uniform chain and every up-down start that is not constant, a local observable differs from its long-time mean by a time variance of at most 1/N, and for most starts this mean is close to the infinite-temperature value. No assumption on the spectrum is left.

**What is not shown.** No direction of time; no time scale; no statement that one given start reaches the infinite-temperature value (only most starts); the exceptional set of couplings is not identified, so nothing is claimed for a given chain; composite N (except N = 6, 8, and N = 4 with k >= 3), other numbers of states per site and higher dimensions stay open.

**Checks.** `./verify.sh` runs four programs (about a minute, below 300 MB, Python 3 with numpy and scipy). `mod_q.py` and `enclosure.py` decide the small rings with exact arithmetic in two different ways; they belong to the proof for N = 5 and for the small cases of the corollary. `second_order.py` compares the lemmas with their definitions, `variance.py` computes the table; both are floating point and not part of the proof. Cases that must fail are included and are refused.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`. Checksums: `SHA256SUMS`.
