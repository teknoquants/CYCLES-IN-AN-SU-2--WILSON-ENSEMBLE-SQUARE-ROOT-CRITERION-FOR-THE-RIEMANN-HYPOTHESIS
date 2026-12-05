# Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis

GitHub https://github.com/teknoquants/CYCLES-IN-AN-SU-2--WILSON-ENSEMBLE-SQUARE-ROOT-CRITERION-FOR-THE-RIEMANN-HYPOTHESIS · DOI https://doi.org/10.5281/zenodo.24872028

Run from the project root using Python 3.12.

| Command | Verification scope |
| --- | --- |
| `python validation/replay.py` | Release hash manifest, all registered proof coordinates, frozen axiom queries, both finite suites and the PDF. |
| `python validation/replay.py --lean` | The same checks plus a fresh Lean build and all axiom queries. |
| `python validation/verify_tracking.py` | A sieve, prime powers, exact rational phases, certified log intervals and the maximum through 65,536 integer cutoffs. Prints the complete JSON. |
| `python validation/strip_windows.py` | Byte-for-byte 4,095-cell replay, comparison with the calibrated record, two 14-state determinants, 56 numerical radial checks, eleven windows and a negative control for sign sampling. |
| `python validation/proofs.py --lean` | Fresh live kernel evidence and comparison with the archived proof ledger. |
| `python validation/winding_figure.py` | Rational recurrence and the prime-two figure used to illustrate row cancellation. |

Use `python validation/figures.py` to rebuild the spanning-tree diagram and the strip certificate plot. The strip certificate uses rational enclosures. The angular moments are convergence diagnostics at two grid sizes. Six small windows also receive a separate enumeration of all sign configurations. The code uses the same random sign at each winding of one prime and independent signs between primes. For the rigorous infinite-range claims, read the paper and the corresponding Lean declarations.

Roger Cooperman and A.E. Petrunina V.V. (2026). **Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis**. XISOSIS, Vienna. MIT License.
