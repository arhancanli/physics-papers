# Tunnelling with friction: the exponent of the escape rate from a metastable well coupled to an exactly ohmic transmission line

Arhan Canli

| file | content |
|---|---|
| `tunnelling-with-friction.pdf`, `tunnelling-with-friction.tex` | the paper (version 1, 24 December 2026) and its source |
| `programs/` | numerical checks; reference logs in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The proofs were made by AI systems; no human specialist has checked them.

## What the paper proves

A particle sits in a metastable well. It is tied to the end of an elastic string (a transmission line of length l), which acts on it as exactly
ohmic friction with coefficient eta, at all frequencies. The temperature is zero. The joint ground state of particle and string is prepared while a lid closes the well, then
the lid is opened and a detector watches the exit region. This region begins under the barrier, at the height 2 eps above the bottom of the well, and the
detector reads the particle and n averages of the string next to it. P(t) is the probability that the detector clicks before time t.

1. Theorem 2.2: with eps' = C sqrt(eps), for all small hbar and all lengths l >= l_0,

       t exp(-(S_eta + eps')/hbar)  <=  P(t)  <=  t exp(-(S_eta - eps')/hbar)     for  exp(eps'/hbar) <= t <= exp((S_eta - eps')/hbar).

   S_eta is the action of the bounce with friction of Caldeira and Leggett (1981). The constants do not depend on l.
2. Corollary 2.3 and Proposition 2.4: S_eta appears only in this order of limits, hbar -> 0 and then eps -> 0. For a fixed detector the exponent is
   strictly smaller than S_eta.
3. Theorem 2.1: the bounce with friction exists, and S_eta is twice the least cost of a path up to its first hit of the set where the particle is
   beyond the top of the barrier and the energy of particle and string is back to zero.
4. Theorem 2.5: S_eta does not decrease when eta increases. For barriers of a simple shape S_eta >= S_0 + eta (q_b^2/4 pi) log(1 + 2/rho), with rho
   from the shape of the potential. The constant is far from sharp.

The exponent has been known in physics since 1981. What is added is a proof for this model.

## What is not shown

- That the well empties. The click probability guaranteed here stays exponentially small; the exponential decay law is not proved.
- A decay law for a particle that is not watched.
- Anything at positive temperature.
- The prefactor of the rate.
- The tilted washboard potential of a real circuit. The measurements on Josephson circuits are described in the introduction, but the theorems do not apply to them.
- A detector that sees the particle alone, or one that stands far outside.

Two related texts on tunnelling decay at positive temperature (Vasilijevic 2001, Sigal and Vasilijevic 2002) could not be opened. They are known to us only
from their reviews; according to these, an exponential law for the escape is proved there. Section 2.6 of the paper says exactly what was read.

## How to run the programs (this does not verify the proofs)

The proofs use no computer. The programs are numerical tests in floating point.

| program | what it does |
|---|---|
| `bounce_1.py` | the bounce with friction for two potentials, ten values of eta (Table 1); `bounce_1.py figure` prints the curves of Figure 2 |
| `bounce_2.py` | the same by a different method, written separately; compares the actions |
| `watched_decay.py` | one particle and one oscillator: click rates, their fitted exponent, and the least cost up to the detector (Table 2) |
| `inequalities.py` | tests formula (3.3) and the inequalities (3.1), (3.2), (3.4); two false variants must be refuted |
| `potentials.py` | the two potentials |
| `verify_all.sh` | runs everything |

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 logs    # looks at the reference logs only; last line LOGS COMPLETE
    sh programs/verify_all.sh python3         # about two minutes, one thread, below 100 MB; last line ALL CHECKS PASSED

The paper is compiled with `tectonic tunnelling-with-friction.tex`.
