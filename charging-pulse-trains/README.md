# Repeating a charging pulse N times saves at most 12.3/N^2 per cent of the heat in a linear battery

Paper: `charging-pulse-trains.pdf` (source `charging-pulse-trains.tex`), 1 January 2027.

**The question.** Does pulse charging make less heat than constant current, at the same charge and in the same time?

**The answer, for a battery with linear response that starts at rest.** All irreversible heat is counted, also the part released while the cell relaxes after the end.
- *Any shape.* A current that repeats the same period N times, rests and reversals included, saves at most 12.231/N^2 per cent of the heat of constant current.
- *On-off pulses.* Equal rectangular pulses with duty cycle d save nothing. Their heat is larger by at least the fraction (1/d - 1) R0/Rc; R0 is the series resistance, Rc the resistance seen by constant current.
- *Three cells with published parameters.* Half-duty pulses with a period of 10 s make 24 to 68 per cent more heat than constant current. No program at all saves more than 1.7 to 4.8 per cent.

**What it does not say.** Nothing about ageing, lithium plating, charging time, voltage limits or peak temperature, which are common reasons for pulse charging. Cells with hysteresis, or with parameters that change during the charge, are not covered. No product or protocol is judged.

**Whose work this rests on.** The comparison for one relaxation time is due to Schmiedl and Seifert (2007). Alfonsi and Schied (2012) treated the best programs for general relaxing responses. Parvini and Vahidi (2015) solved the best charging program of a battery with one polarisation element.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant. HAL and the search page of Zenodo were not searched.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

Under a minute, one thread, below 280 MB; numpy and mpmath are needed. The last line must be `RESULT ALL PASSED`. Everything is floating point, except the interval proof in `certify.py`.

| file in `programs` | content |
|---|---|
| `pulses.py` | the theorems checked in the time domain for currents of any shape; 13 tests, 2 of them controls that must fail |
| `certify.py` | interval proof of the two inequalities in one variable; refuses two slightly smaller bounds |
| `cells.py` | the table of the three cells |
| `figure.py` | draws `pulses.pdf` (matplotlib) |
| `logs` | the logs of one run |
