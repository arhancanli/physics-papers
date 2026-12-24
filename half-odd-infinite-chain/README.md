# Infinite-chain limits of the ground states of even Heisenberg rings with half-odd-integer spin have no spectral gap

| file | content |
|---|---|
| `half-odd-infinite-chain.pdf`, `half-odd-infinite-chain.tex` | the paper (version 1) and its source |
| `programs/` | two test programs, the script that compares them with the paper, and reference logs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers. Companion paper: folder `half-odd-rings` in the same repository.

## What the paper proves

The model: the nearest-neighbour Heisenberg antiferromagnetic chain, the sum of S_x.S_(x+1), with spin S at every site.
A "ring limit" is any limit, as n goes to infinity, of the ground states of rings with an even number n of sites. It is a ground state of the infinite chain.

1. Half-odd-integer S = 1/2, 3/2, 5/2, ...: every ring limit has no spectral gap (in its GNS representation), and it contains no gapped state with positive weight,
   dimerised or other, in whatever way it is decomposed. Almost every phase in it has infinitely many independent local excitations below every positive energy.
2. Every S: a ring limit that contains a gapped state with positive weight is equal to this state.
3. Every S: a gapped ground state of the infinite chain that is periodic has period 1 or 2 and is invariant under every reflection at a bond combined with time reversal.
4. Every S: a gapped ground state of period 2 with broken translation symmetry is not the only ground state with the largest dimerisation.

The idea: cut two chains in the same gapped state and reconnect them crosswise. In the infinite chain this costs exactly nothing. So the ground state of a ring has no walls
between a gapped pattern and anything else, and this contradicts the lower bound 2/n for the gap of the ring.

Results of others that are used: the split property of gapped ground states of chains (Matsui 2013, after the area law of Hastings 2007). The bound 2/n was proved for S = 2
by Yuan, Li, Jiang and Ye (2026); for every S it is proved in the companion paper, whose proof follows theirs.

## What it does not prove

- For half-odd-integer S the paper does not exclude every gapped ground state of the infinite chain. Open is a pair of gapped ground states of period two that coexists
  with the ring limits at exactly the same energy per site and that the ground states of even rings do not show.
- That the ring ground states converge to one state, or that the infinite chain has one ground state, for S >= 3/2.
- Any exponent, the decay of correlations, or anything at positive temperature.
- The gap for integer S >= 3.
- Anything on odd rings, open chains or other couplings.

The proofs are on paper and use no computer. They have not been peer reviewed. The search for earlier work was limited.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3             # some seconds: runs everything again; last line: ALL VERIFIED

| program | what it does |
|---|---|
| `ring_laws.py` | Table 1: gap of short rings, law of the dimerisation in the ground state, energy of a step function of it; the chain of Majumdar and Ghosh as a control |
| `identities.py` | written separately, full matrices: the exchange identity and its sign, reflections, the bound 2(1-s^2)/n with alternating couplings, insertion of a ring; with controls that must fail |
| `check_paper.py` | compares all numbers of the table with the logs; with `control` it changes one number and must fail |

The programs use floating point. They look for mistakes and prove nothing. The paper was compiled with tectonic (`tectonic half-odd-infinite-chain.tex`).
