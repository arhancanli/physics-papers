# Add the four check values at one qubit: a sharp test for entangled groups and for short circuits

Paper: `four-check-values-at-one-qubit.pdf` (source `four-check-values-at-one-qubit.tex`), 1 January 2027.

**The question.** A quantum processor prepares a toric code state. Which few measured numbers show that no short circuit, and no collection of small entangled groups, can imitate it?

**The rule.** Add the mean values of the four checks that meet at one qubit (two products of X, two products of Z, two measurement settings).

| qubit | sum of its checks | entangled group of | circuit excluded |
|---|---|---|---|
| toric code, 4 checks | above 2 | 3 or more qubits | one layer, any pairs |
| toric code, 4 checks | above 3 | 5 or more | also two layers of gates directly between neighbouring code qubits; not proved with auxiliary qubits |
| boundary, 3 checks | above 2 | 3 or more | one layer, any pairs |
| boundary, 2 checks | above 1 | 2 or more | no gates at all |
| colour code, 6 checks | above 3 / 4 / 5 | 2 / 6 / 7 or more | no gates / one layer / one layer |

All bounds of the table are proved and attained. With check values of .9, about 110 shots per setting put the sum five standard deviations above 3.

**For deeper circuits.** Two loops B and W that cross twice satisfy |<B>| + |<W>| <= 1 if no input of the circuit influences both arcs of B and also W. On a torus of side at least 20 a mean violation of the checks below 1/112 excludes three layers of gates directly between neighbouring code qubits, below 1/198 four layers.

**What it does not show.** Not which order the state has, not a spin liquid, not a gap. The sum 2 alone is a statement about three qubits. States made with measurement and feed-forward pass the circuit test. Use raw values of all shots, without readout correction. The two-layer entry and the numbers 1/112 and 1/198 hold for gates directly between neighbouring code qubits. On a device that couples code qubits through auxiliary qubits use the column of entangled groups and the one-layer entries. The check values must come from measuring the code qubits, not from auxiliary qubits.

**Check it.** `./verify.sh` (Python 3 with numpy, about two minutes, below 100 MB; `PYTHON=...` chooses the interpreter). `programs/rules.py` tests the inequality, the proof for two layers and the group sizes; `programs/states.py` optimises circuits of one, two and three layers on nine qubits; `programs/loops.py` makes the finite check for three and four layers. Each has controls that must fail.

The proofs in this paper were made by AI systems; no human specialist has checked them.
