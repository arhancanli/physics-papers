# A resonating state of singlet pairs with holes on 24 kagome sites: a circuit for 96 ion qubits, and the readings that tell it from simpler states

Paper: `resonating-pairs-with-holes-on-ion-qubits.pdf` (source `resonating-pairs-with-holes-on-ion-qubits.tex`), 2 January 2027.

**The question.** In 1987 Anderson proposed a liquid of singlet pairs that conducts without resistance when particles are removed. Can this state be made on a machine, with any density of holes, and which readings would show that it is this state and not something simpler?

**The answer, on paper and in simulation.**

- A circuit for a 98-qubit ion processor: 24 kagome sites, 96 qubits, 282 two-qubit gates, 24 layers, no reading before the end, every run used.
- A theorem: every result of reading the label qubits leaves a resonating pair state with known signs.
- A table of expected values for this state and nine states that imitate it, with the number of runs that separate them. At hole density 0.1, 130 + 130 runs exclude four simple states. Hybrids of bound pairs and single holes need two more readings: the product of six labels (130 runs without errors, about 900 with the largest errors considered) and the step of a single hole over a bond (90 and 130 runs).
- The weakest state that still passes when the errors are present: two separate coherent pieces of 12 sites. The experiment shows resonance around single hexagons, not one superposition over all 24 sites; a product of ten labels would exclude such pieces and needs about 17000 runs.
- Slow phase drift of the ions must be turned into random errors by random Pauli frames, compiled beforehand; without them two thirds of the pair signal are lost.
- A plan, step by step, with the expected numbers and with what counts as failure.

**What is not shown.** The state is designed: no material and no Hamiltonian chooses it here. A prepared state is not a ground state, and nothing here shows superconductivity. It can be calculated on an ordinary computer at this size. The particles are hard-core bosons, not electrons. There is no long-range order in the strict sense on 24 sites. The phase of the pairs is put in by the circuit. The numbers with errors are estimates; ions that leave the two levels of the qubit, and errors that add up in phase, are treated only roughly. A pair amplitude linear in the doping is, alone, no evidence for a spin liquid. The list of imitations is not complete. Nothing has been run on a machine.

**Check it.** `./verify.sh` (Python 3 with numpy, about three minutes, below 280 MB; `PYTHON=...` chooses the interpreter).

**Use it.** `programs/circuit24.qasm` is the circuit; `programs/evaluate.py FILE` evaluates readings, one line of 96 bits per run (format at the top of the file); `evaluate.py sample FILE 300 1` writes an example. `programs/near.py` simulates the two states nearest to passing and the two signals that find them.

The theorems are proved in the text; all numbers in the tables are floating-point results.

The proofs in this paper were made by AI systems; no human specialist has checked them.
