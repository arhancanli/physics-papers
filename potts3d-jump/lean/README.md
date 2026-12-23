# The jumps of the magnetisation and of the energy in the 3D Potts model for q >= 7, checked in Lean 4

This folder contains a complete formal proof of Theorem 1.1, both parts, of the paper "Jumps of the magnetisation and the energy in the
three-dimensional Potts model with at least six states", for q >= 7. The case q = 6 of the paper (its Appendix A) is not covered here.

Every point of the torus (Z/L)^3 has one of q colours. A colouring has the weight exp(beta * E + zeta * F), where E is the number of neighbouring
pairs of equal colour and F the number of points of one chosen colour, the favoured one. The pressure is p(beta, zeta) = lim L^-3 log Z, with
L = 2^k. The density theta(beta) is the right derivative of p in zeta at zeta = 0: the share of the favoured colour in the phase that favours it. The
derivative of p(beta, 0) in beta is the mean number of neighbouring pairs of equal colour per point, that is, up to its sign, the energy density.

    For every integer q >= 7 the pressure and theta exist, theta does not decrease in beta > 0, and there is a beta_* > 0 such that
      (1) theta(beta) <= 0.4702 for 0 < beta < beta_*   and   theta(beta) >= 0.5298 for beta >= beta_*;
      (2) the left derivative of p(beta, 0) at beta_* is smaller than the right derivative.
    For q >= 8 the two numbers in (1) are 0.4356 and 0.5644, for q >= 18 they are 0.3709 and 0.6291.

In Lean (`PT4Check.lean`, with notions of Mathlib only; 0.4702 = 1/2 - 149/5000):

```lean
theorem potts_three_dimensions_q_ge_7 (q : ℕ) (hq : 7 ≤ q) :
    ∃ (p : ℝ → ℝ → ℝ) (θ : ℝ → ℝ),
      (∀ β ζ : ℝ, Tendsto (fun k : ℕ =>
        Real.log (∑ s : (Fin 3 → ZMod (2 ^ k)) → Fin q,
          Real.exp (β * ((∑ x : Fin 3 → ZMod (2 ^ k), ∑ i : Fin 3, if s x = s (x + Pi.single i 1) then 1 else 0 : ℕ) : ℝ)
            + ζ * ((∑ x : Fin 3 → ZMod (2 ^ k), if (s x : ℕ) = 0 then 1 else 0 : ℕ) : ℝ))) / (((2 ^ k : ℕ) : ℝ)) ^ 3) atTop (𝓝 (p β ζ))) ∧
      (∀ β, 0 < β → Tendsto (fun ζ => (p β ζ - p β 0) / ζ) (𝓝[>] 0) (𝓝 (θ β))) ∧
      (∀ β₁ β₂, 0 < β₁ → β₁ ≤ β₂ → θ β₁ ≤ θ β₂) ∧
      ∃ β' : ℝ, 0 < β' ∧ (∀ β, 0 < β → β < β' → θ β ≤ 1 / 2 - 149 / 5000) ∧ (∀ β, β' ≤ β → 1 / 2 + 149 / 5000 ≤ θ β) ∧
        ∃ eL eR : ℝ, eL < eR ∧ HasDerivWithinAt (fun β => p β 0) eL (Set.Iio β') β' ∧ HasDerivWithinAt (fun β => p β 0) eR (Set.Ioi β') β'
```

**Not said by the theorem:**

* that beta_* is the critical point beta_c. The paper does not prove this either. Lean checks beta_* >= beta_c;
* a jump for q <= 6. This folder covers q >= 7 only;
* how large the jump of the energy is;
* anything about boxes with free boundary, about tori of other sides, or about measures on the infinite lattice.

The formal proof does not use the programs and certificates of the paper. It has certificates of its own. For part (2) it differs from Section 6 of the paper;
Section 8 of the paper describes the differences.

## Where to begin

Read the statement in `PT4Check.lean`. The same with names for the notions is `Potts.potts_full_7 : 7 ≤ q → FullJump q (149 / 5000)` in `PT4Final7.lean`; the definitions
`equalBonds`, `favoured`, `Z`, `press`, `IsPressure`, `IsDensity` are in `PTStatement.lean`, `FullJump` is in `PT4Energy.lean`; together about 35 lines.

The folder `Audit` says the same in other words, with definitions that were written separately from the proof:

* `Audit/Model.lean`: the nearest-neighbour graph on (Z/L)^3 as a `SimpleGraph` and the expected share of the favoured colour. `mono_eq`: for L >= 3 the bonds of the
  statement are the edges of this graph, each counted once. `order_parameter`: theta(beta) is the limit of the share, first L -> infinity, then zeta -> 0;
* `Audit/Theorem7.lean`: `theorem_1_1`, the whole theorem in these words, with right-continuity, theta >= 1/q, the left limit at beta_* and beta_* >= beta_c; for q >= 18 with
  the larger jump;
* `Audit/Theorem18.lean`: `audit_18`, part (1) for q >= 18. `full_not_two`: this statement is false for q = 2 (Ising model), as it must be;
* `Audit/Sanity.lean`: known cases: one colour, beta = 0, one site; and `not_two`, again for q = 2.

What follows `:= by` is proof and need not be read. Lean checks that the proofs prove the statements. That the statements say what the words above say has to be
checked by a reader.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).

With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with axioms.txt; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. `lake build`
also compiles the files, without the comparison, and may run several compilers at once.

Measured on a laptop (Apple M5 Pro): 26 minutes for the 60 files, one after the other, with two threads and other programs running; at most 3.8 GB of memory. `LEAN_OPTS="-j2 -M7500" sh build.sh` sets a limit of two threads and 7500 MB. The compiler prints warnings about style; they do not matter.

## Axioms

`Check.lean` prints the definitions, the statements and the axioms; `axioms.txt` is its output. For the theorem it says

    'potts_three_dimensions_q_ge_7' depends on axioms: [propext, Classical.choice, Quot.sound]

These are the three standard axioms of Lean and Mathlib; no other axiom occurs in the list. There is no `sorry` and no `native_decide`: the
large sums of integers and the certificates are evaluated by the kernel (`decide +kernel`). The options `Elab.async false` and `compiler.extract_closed false` in some of
the files only save memory.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above

replays all declarations of these files with `leanchecker`, a program that comes with Lean, one module per run. A single run over many modules needs more than 30 GB
of memory. It accepted all 60 modules, in 32 minutes on the same laptop.

The files were written by AI systems. Other AI systems, which had not written them, compared the formal statement with the model, read the proof, rebuilt the files in empty folders and had them replayed one by one by the kernel of Lean (in the last of three rounds, on part (2) and q = 7, 29 of 29 files passed). A second kernel, written in Rust, accepted the theorem with everything it uses, and false statements planted as controls were refused. Since then only comments in the files of the proof have been changed. This check does not cover Audit/Theorem7.lean, a later restatement of the theorem: Lean has compiled and replayed it, and another AI system has read its statement. No human specialist has checked the files.

## Files, in the order of the build

| file | content | place in the paper |
|---|---|---|
| `PTStatement` | the definitions and the statement of part (1) | Theorem 1.1 (1) |
| `PTMirror`, `PTTorus` | reflections, the chessboard estimate; the torus and its mirrors | Lemma 3.1 |
| `PTSpin`, `PTInfra` | Gaussian domination for one colour; the infrared bound | Lemmas 3.1, 3.2, Proposition 3.3 |
| `PTState`, `PTLocal`, `PTGreen` | the mean values on the torus; the local bound; the lattice Green function | Propositions 3.4, 3.5 |
| `PTLimit`, `PTGap` | calculus for the limit; the forbidden interval | Lemma 2.2, Proposition 3.5 |
| `PTNumber` | the lattice sum is at most 0.295 | J(0) |
| `PTFormula`, `PTPressure` | the closed formula; the pressure and the density exist | Proposition 4.2, Section 2 |
| `PTMain` | a weaker theorem for q >= 27; its parts are used later | |
| `PT2Mono` | the density does not decrease (Ginibre-type inequality, no random clusters) | Lemma 2.1 |
| `PT2Walk`, `PT2Heat`, `PT2Number` | the lattice sum is at most 0.25287 (closed walks, heat kernel) | J(0) |
| `PT2Main` | part (1) for q >= 18 | Theorem 1.1 (1) |
| `PT3Entropy`, `PT3Cube`, `PT3Limit` | the bound for the pressure with a cube of eight sites, on the torus and in the limit | in place of Lemma 5.1 |
| `PT3Excl`, `PT3Sym`, `PT3Pattern`, `PT3Six` | one certificate at one temperature gives the jump; symmetries, patterns of colours, six corners | in place of Proposition 5.3 |
| `PT3QA`, `PT3Main` | the ten certificates for q = 8 to 17; part (1) for q >= 8 | in place of Proposition 5.4 |
| `PT3Moves` | certificates on the whole cube for ranges of the density | Section 8 |
| `PT4Fk`, `PT4Three` | positive association by counting colourings; two inequalities for three points | Section 8, part (2) |
| `PT4Torus`, `PT4Walk`, `PT4Tail` | these on the torus; averages over walks; the remainder of the Green function | Section 8, part (2) |
| `PT4Energy`, `PT4Final` | the energy jumps where the density jumps; both parts for q >= 8 | Theorem 1.1 (2) |
| `PT4Fast` | a faster form of the check for q = 7 | |
| `PT4T1` to `PT4V4` | the four certificates for q = 7: tables (T), pieces of the check (W), result (V) | |
| `PT4All`, `PT4Final7`, `PT4Check` | part (1), then both parts for q >= 7; the statement written out | Theorem 1.1 |
| `Check` | prints definitions, statements, axioms | |

The certificates (`PT3QA`, `PT4T1` to `PT4V4`) were written by programs that searched in floating point. How they were found plays no role in the proof: Lean checks every inequality.
The part of `PTNumber.lean` in the namespace `Potts.LS` is a copy of a file of the paper "Condensate and insulator in one Hamiltonian",
<https://github.com/arhancanli/physics-papers/tree/main/bose-hubbard-two-phases/lean>. `logs/` holds the output of `build.sh` and `recheck.sh`, put together from several runs in the order of the build.

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
