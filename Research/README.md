# Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis

GitHub https://github.com/teknoquants/CYCLES-IN-AN-SU-2--WILSON-ENSEMBLE-SQUARE-ROOT-CRITERION-FOR-THE-RIEMANN-HYPOTHESIS · DOI https://doi.org/10.5281/zenodo.24872028

## Lean development

The project uses Lean 4.36.0 and Mathlib v4.36.0. Build from the project root with `lake build`. Run `lake env lean Audit.lean` for the individual axiom reports.

| Module | Role |
| --- | --- |
| E2b.Transport through E2b.Transfer | Strip coordinates, normalized integrals, control models, arithmetic comparison. |
| E2b.Parent | Pole removal, centered Mellin continuation, zero exclusion and the RH necessity implication. |
| Research.Strip | Fibre and graph identities, gap counterexample, exterior moments and the cutoff-cell obstruction. |
| Research.Tracking | The calibrated square model, prime-row cancellation, half-unit bound and product law. |
| Research.Square | Four-frame gauge invariance, Gibbs weights and elementary contrasting configurations. |
| Research.Fluctuations | Two-state variance, actual product-law variance, finite budget and sampling tails. |
| Research.Windows | Comparison of arithmetic and tracking discrepancies, uniform window estimates and a worked interval. |
| Research.Analytic | Explicit arithmetic transfer, necessity and the two centering criteria. |
| Research.PredecessorAudit | The inherited set of 95 queries; the root audit covers the entire current edition. |

Use records/result-map.json to locate the proof for a result. The standard foundational axioms allowed by the audit are propext, Classical.choice and Quot.sound. The classical arithmetic input appears as an ordinary implication parameter. Every row in records/proof-index.json identifies the exact lines and hashes printed in the release.

Roger Cooperman and A.E. Petrunina V.V. (2026). **Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis**. XISOSIS, Vienna. MIT License.
