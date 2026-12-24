# Half-odd-integer Heisenberg rings of even length have no gap above finitely many low levels

| file | content |
|---|---|
| `half-odd-rings.pdf`, `half-odd-rings.tex` | the paper (version 1) and its source |
| `programs/` | four test programs, the script that compares them with the paper, and reference logs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model: the nearest-neighbour Heisenberg antiferromagnet, the sum of S_j.S_(j+1), on a ring of even length n, with spin S at every site.
E_0 <= E_1 <= ... are the energy levels, in units of the exchange constant.

1. For every spin S the gap of the ring is at least 2/n. For S = 2 this was proved by Yuan, Li, Jiang and Ye (2026); the proof given here follows theirs.
2. For every spin S: if the number of levels within a distance D of the ground state stays bounded along a sequence of even lengths, then all averages of local
   quantities over the ring lose their fluctuations, and every limit of the ring ground states is a pure state of the infinite chain with a gap of at least D.
   So a phase with a gap above finitely many levels, in which the ring ground state is composed of finitely many ordered states as in spontaneous dimerisation,
   does not occur on even rings.
3. For half-odd-integer S = 1/2, 3/2, 5/2, ...: for every fixed k, E_k(n) - E_0(n) tends to 0 when n grows. So even rings have no gap above any finite number of levels.
   For k = 1 this is known since Lieb, Schultz and Mattis (1961) and Affleck and Lieb (1986).

The paper also shows which step fails for the chains of singlet projections (for S = 1 the pure biquadratic chain), which are known to be dimerised.

## What it does not prove

- That the infinite chain has no gap above its ground states. The statement is about even rings.
- That the ground state of the infinite chain is unique for S >= 3/2. An order parameter whose values fill an interval is not excluded.
- Any exponent, or the decay of correlations.
- The gap for integer S >= 3.
- Anything on odd rings, open chains or other couplings.

The proofs are on paper and use no computer. They have not been peer reviewed. The search for earlier work was limited.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3             # about ten seconds: runs everything again; last line: ALL VERIFIED

| program | what it does |
|---|---|
| `ring_levels.py` | sparse matrices: the order of the levels and the bound 2/n for S = 1/2 to 7/2 on 17 rings |
| `dense_tests.py` | full matrices, written separately: random fields, minors of the heat kernel, the local twist; control with second neighbours |
| `pairing_rings.py` | singlet projection chains in the space of non-crossing pairings (Table 1) |
| `level_order.py` | both families in the space of the spins (Table 2), and the pair used in Proposition 6.1 |
| `check_paper.py` | compares all numbers of the tables with the logs; with `control` it changes one number and must fail |

The programs use floating point. They look for mistakes and prove nothing. The paper was compiled with tectonic (`tectonic half-odd-rings.tex`).
