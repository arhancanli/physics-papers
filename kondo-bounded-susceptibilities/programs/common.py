"""Helpers shared by the programs: memory guard and one-body free energies. Floating point, no error bounds."""
import resource
import sys
import numpy as np

LIMIT_MB = 95.0


def memory(stop=True):
    """Peak resident memory in MB; the program ends with RESULT FAIL when the limit is passed."""
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    m = m / 1e6 if sys.platform == "darwin" else m / 1e3
    if stop and m > LIMIT_MB:
        print("memory limit passed: %.0f MB" % m)
        print("RESULT FAIL")
        sys.exit(1)
    return m


def finish(bad):
    print("memory below the limit of %.0f MB: %s" % (LIMIT_MB, memory(stop=False) <= LIMIT_MB))
    print("RESULT " + ("OK" if not bad and memory(stop=False) <= LIMIT_MB else "FAIL"))
    sys.exit(1 if bad else 0)


def chain(hop, ef, pot=None):
    """One-body matrix -hop on the bonds, potential pot, minus the Fermi energy."""
    n = len(hop) + 1
    h = -np.diag(hop, 1) - np.diag(hop, -1) - ef * np.eye(n) if n > 1 else -ef * np.eye(1)
    return h if pot is None else h + np.diag(pot)


def log_free(h, b):
    """log det(1+exp(-b h)): grand canonical free electrons of one spin species."""
    return np.logaddexp(0, -b * np.linalg.eigvalsh(h)).sum()


def log_trace(M, b):
    e = np.linalg.eigvalsh(M)
    return -b * e[0] + np.log(np.exp(-b * (e - e[0])).sum())
