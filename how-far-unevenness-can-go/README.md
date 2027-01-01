# How far unevenness can go: channel counts, nonlocal signals and four-wire readings

Paper: `how-far-unevenness-can-go.pdf` (source `how-far-unevenness-can-go.tex`), 1 January 2027.

**The question.** Real films are uneven. Which unusual transport readings can ohmic unevenness produce alone, and how uneven must the film be? Let c be the largest over the smallest local sheet conductance.

**The answers.**
- Channel counts from weak (anti)localisation or a ln T law, contacts across the full width: one channel reads as n only if c >= (sqrt n + sqrt(n-1))^2, that is 5.83 for two (proved). With side probes the limit fails: films were found that read two channels at c = 5 for probes one width apart and at c = 4 for probes half a width apart, and readings below 1 occur (computed).
- Nonlocal signals: a decay length l, kept to long distances, in a clear, insulated strip of width W between the two contact pairs needs c >= cot^2(W/4l): 3.35, 15.3, 63 for l = W/2, W, 2W. One distance is enough if the two-wire resistances are known: |R_NL| <= 2 sqrt(Ra Rb)/(exp(Lam L) - 1), Lam = (4/W) arctan(c^(-1/2)) (proved, also with Hall angle, changing width and side arms).
- Four wires: if local resistivities change by factors between A and B, the reading stays within (A+B)/2 R4 +- (B-A)/2 sqrt(Ra Rb), R4, Ra, Rb of the unchanged sample (proved). So unevenness below (g+1)/(g-1), g = sqrt(Ra Rb)/R4 calculated for the even sample of the same shape and contacts, gives neither a wrong sign nor a false residual thermal conductivity.

**What the rules cannot exclude.** Conduction through the bulk or along an edge, ballistic, thermal and spin signals, unevenness finer than the phase coherence length. A map coarser than the patches makes c too small and excludes unevenness wrongly. No measurement of any group is judged.

**Files.** `verify.sh` runs `programs/verify.py` (finite elements), `programs/second_check.py` (exact fractions, closed forms) and `programs/third_check.py` (searches that try to break the limits, on another grid): 59 checks, 15 of them controls that must be refused. Logs of the paper in `programs/logs`; a new run writes to `programs/rerun`. `programs/figure.py` draws the figure. Needs Python 3 with numpy and scipy, for the figure also matplotlib. Run time about two minutes, memory below 100 MB.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
