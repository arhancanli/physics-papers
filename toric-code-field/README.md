# The toric code in a uniform field: fourfold degeneracy and gap up to the critical field of the dual Ising model

| file | content |
|---|---|
| `toric-code-field.pdf`, `toric-code-field.tex` | the paper (version 1) and its source |
| `programs/` | the programs and `verify_all.sh` |
| `logs/` | reference logs of all parts |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model is Kitaev's toric code on an L x L torus with a uniform field, H = - J sum A_s - J sum B_p - h sum Z_e, at zero temperature.
Let g_c be the critical field of the quantum Ising model on the square lattice and h_c = J/g_c; it is proved that 0.3077 < h_c/J < 0.3585.

- **For every h < h_c** and all large L there are four lowest levels, one in each loop sector, within C exp(-cL) of each other, and a gap above them. They cannot be told apart
  inside boxes of side (1 - eps) L, and loop operators obey a perimeter law.
- **Numbers for the gap** as L goes to infinity (computer-assisted): at least 3.0 J, 2.6 J, 1.918 J, 1.174 J, 0.506 J, 0.190 J, 0.00227 J for h/J up to 0.1, 1/7, 0.2, 0.25, 2/7, 0.3, 0.3077.
- **For every h > h_c** the three other loop sectors cost an energy proportional to L (even L), and loop operators obey an area law.

## Earlier work

For weak fields stability was known before (Klich 2010; Bravyi, Hastings and Michalakis 2010, no numbers). Grover (arXiv:2611.07400, 5 November 2026) proved the
four levels and a gap for 0 <= h/J <= 1/7 on all large tori with an even side, by another method, before this paper. Section 12 of the paper compares in detail.

## Limits

- The numbers for the gap are bounds for L to infinity. For a finite torus they become non-trivial only from sizes of roughly 200 (h/J = 0.2) to 600,000 (h/J = 0.3077); this is an estimate, and no size is proved.
- Zero temperature, one static, uniform field along one Pauli direction. This is not a decoding threshold and says nothing about thermal noise or the lifetime of a stored qubit.
- h_c is not known exactly. The value 0.3285 is numerical (Bloete and Deng 2002, through the duality).
- Between h/J = 0.3077 and h_c the proof uses the sharpness theorem of Bjoernberg and Grimmett (2009) and gives no number for the gap. The statement on boxes of side (1 - eps) L uses the spectral flow of Bachmann, Michalakis, Nachtergaele and Sims (2012).
- The checks use exact integers and rational numbers. They still depend on the compiler, the interpreter and the processor. Nothing is formally verified. No human specialist has read the paper.

## How to verify

Needs a C++17 compiler and `python3` with `numpy` and `scipy`. The certificate parts need at most 0.6 GB of memory, the tests and controls up to 1.1 GB, all at most two threads; run the parts one at a time.

```
cd programs
PYTHON=python3 bash verify_all.sh                   # all parts, one after the other
PYTHON=python3 bash verify_all.sh build p1a p2a     # or single parts
```

`PYTHON` and `CXX` choose the interpreter and the compiler, `OUT` the folder for the output (default `out`).

| part | what it does | time |
|---|---|---|
| `sums`, `build` | checksums, compilation with overflow traps | seconds |
| `tests` | duality, levels, all inequalities and both programs on small systems, by diagonalisation (not part of the proof) | 80 s |
| `p1a` to `p1g` | program 1: 5 x 5 cluster at J/h = 3.249, 10/3, 7/2, 4, 5, 7, 10; 128-bit integers, then rational arithmetic | 87 to 139 s each |
| `p2a` to `p2g` | program 2: the same seven fields with a different certificate | 216 to 304 s each |
| `table` | the table of the paper from the logs, rational arithmetic | seconds |
| `controls` | a missing bond, altered vectors, too large weights must be refused | 60 s |
| `controls25` | the field h/J = 0.32 on the 5 x 5 cluster must be refused by both programs | 239 s |

The times are from a laptop computer that was busy with other work. The mathematics that connects the runs with the theorems is in Sections 2 to 10 of the paper and has to be read.
