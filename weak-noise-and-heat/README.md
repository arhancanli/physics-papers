# How weak can the noise of a wire in local equilibrium be?

A short paper with proofs, two programs and their output.

- `weak-noise-and-heat.pdf`, `.tex`: the paper.
- `programs/device_numbers.py`, `.log`: all numbers for the published device, the error table, the joint reading of noise and resistance, the gold cross-check (which fails, see Section 5) and the proposed test device.
- `programs/network_check.py`, `.log`: random chains of heat-conducting resistors, solved without the formulas of the proofs; controls that must fail.
- `verify.sh`: checks `SHA256SUMS` and runs both programs (Python 3 with numpy).

In one sentence: a wire in local equilibrium that keeps its Joule heat until its ends cannot be quieter than a floor that contains only the voltage, the bath temperature and the largest Lorenz ratio. The published YbRh2Si2 nanowire is quieter than this floor at the Wiedemann-Franz value: heat is lost on the way (contacts included), or more heat than this value allows goes along the wire, or both in part, or there is no local equilibrium. Its noise and its resistance together do not fit a wire that heats as one piece. Whether quasiparticles exist is not decided.

The data are readings from published figures, made by eye. The proofs in this paper were made by AI systems; no human specialist has checked them.
