# Pair order above zero temperature for K = 0: the proof in Lean 4

Lean 4.35.0 and Mathlib v4.35.0 (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json` fix the exact versions). 39 files, about 9000 lines.

**Read first:** `Heat/Statement.lean` (the electrons, the Hamiltonian, the pair operator, the thermal mean, the theorem), `PairOrder/Model.lean` (the anticommutation relations, `Electrons`), `Heat/StatementA.lean` (the infrared bound).

**Main theorems**

- `Heat.pairOrderAboveZero_zero : PairOrderAboveZero 0` (`Heat/Main.lean`): for all t > 0, J >= 40 t, 0 < T <= 2.5 t there are a number > 0 and a side L0 such that in every even cube with side L >= L0 the mean of <q_x* q_y> over all pairs of vertices is at least this number.
- `Heat.order_interval`: 3.2e-5 for t <= T <= 2.5 t and every even L >= 10^10. `Heat.order_explicit`: the constant for every T; it goes to zero like T^2.
- `Heat.fock` (`Heat/Sanity.lean`): the same for the Fock space, without an assumption on the operators.
- `Heat.infraredBound_zero : InfraredBound 0` (`Heat/StageOne.lean`): the infrared bound, Theorem 3 of the paper for K = 0. `Heat.torus_nonpos` (`Heat/Torus.lean`): Lemma 1 for networks of real numbers.

**Not proved here:** K > 0, the constant 9.3e-4 of the paper, a bound that stays positive as T -> 0, M other than 5, the absence of order at high temperature.

**Build**

    lake exe cache get        # compiled Mathlib, several GB
    lake build                # all 39 files
    lake env lean Check.lean  # the axioms of 30 statements; expected output: logs/axioms.txt

`lake` may compile several files at once, then their memory adds up. One file after the other, with the compiler called directly, the build of all 39 files took 40 minutes on a laptop computer; `Heat/Watson1.lean` needs 1.1 GB of memory of its own, every other file at most 0.54 GB (`logs/clean.log`). Second check of a compiled file by the kernel alone: `lake env leanchecker Heat.Main`. This was done for all 39 files (`logs/clean.log`). With `lake` itself only `lake build Heat.Statement` (the statement and its imports) was tried before the release; the source files are the same.

**Order of the files.** Infrared bound: `Jet`, `Max`, `Net`, `Torus` (the identity and the maximum), `Kernel`, `Trace`, `Discrete` (words on bonds, n time steps), `Trotter`, `Riemann`, `Approach`, `StageOne` (n to infinity), `Spin`. Electrons: `Local`, `Sector`, `Thermal`, `Signs`, `Signs2`, `Signs3`, `Symm` (from electrons to spins in a field of signs), `Tangent`, `Spectral`, `OrderA` (fixed signs), `Watson0` to `Watson3`, `Fourier` (the lattice sum), `OrderB`, `OrderC`, `OrderD`, `Numbers`, `Electron`, `Main`, `Sanity`.

The files were written by AI systems. An AI system that had not written them compared the statement with the paper; `../programs/formal.py` evaluates the definitions on small instances.
