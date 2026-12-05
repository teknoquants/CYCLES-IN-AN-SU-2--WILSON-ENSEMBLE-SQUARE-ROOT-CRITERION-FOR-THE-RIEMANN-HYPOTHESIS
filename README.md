# Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis

Roger Cooperman and A.E. Petrunina V.V. · XISOSIS Institutional Research Paper · Vienna, 5 December 2026

GitHub https://github.com/teknoquants/CYCLES-IN-AN-SU-2--WILSON-ENSEMBLE-SQUARE-ROOT-CRITERION-FOR-THE-RIEMANN-HYPOTHESIS · DOI https://doi.org/10.5281/zenodo.24872028

## Read the paper

Open **Wilson-Board-White-Paper.pdf**. Page 3 contains the linked contents. Every numbered result points to its formal evidence, including the named Lean file, statement line, proof line range and a clickable destination in the printed appendix. The PDF embeds the complete Lean and Python sources, the manuscript and the proof ledger. Its supplement can be opened in a PDF viewer with attachment support, or read directly from this ZIP.

For all real cutoffs x ≥ 1, the ensemble mean G follows the prescribed prime-labelled sum S with absolute discrepancy at most (1 − 1/⌊x⌋)/2. Chapter 4 gives a variance formula for an individual field and bounds changes measured across a window. The all-exponent centering of G at x is equivalent to ordinary RH. The implication from centering to RH uses the included Mellin and holomorphic ODE proof. The opposite implication uses the published Chebyshev estimate under RH, exposed as a hypothesis of the Lean theorem. Prime labels and the calibrated weights are inputs of this constructed ensemble. The question of deriving comparable data from the dynamics of an interacting lattice field remains open.

## Reproduce the checks

Use Python 3.12 and the release of Lean specified in lean-toolchain. Run the following from the directory containing this README.

```sh
python -m pip install -r requirements.txt
python validation/replay.py
```

The default command checks the SHA-256 manifest, all published proof ranges and kernel reports, both finite numerical certificates, the inherited evidence, the internal PDF links, every code licence and the embedded source bytes. To run the kernel checks afresh, install elan and a C toolchain, retrieve the pinned Mathlib dependencies and cache, then run

```sh
lake exe cache get
python validation/replay.py --lean
```

The paper is laid out by Python. To regenerate a separate copy, run

```sh
python paper/build_paper.py --output rebuilt-paper.pdf
```

The build requires the pinned Python typesetting dependencies. Fonts come from the Matplotlib installation. The external manifest authenticates the released PDF bytes. PDF attachment metadata can differ between independent rebuilds.

## Find the evidence

| Path | Contents |
| --- | --- |
| Research/ | Calibrated ensemble, individual-field variance, windows, additional strip identities and the arithmetic criterion. |
| E2b/ | Inherited strip and analytic source, with its 95 protected statement-and-proof hashes. |
| Research.lean and Audit.lean | Aggregating import and one public kernel query per indexed declaration. |
| validation/ | Python finite checks and release replay. |
| records/proof-index.json | Exact coordinates and separate SHA-256 values for statements, proofs and combined source. |
| records/result-map.json | Each numbered result and its formal evidence. Scope in prose explains formal subclaims and published inputs. |
| records/lean-audit.txt | Fresh transcript of the release's public Lean declarations. |
| records/strip-cells.csv and records/strip-windows.json | 4,095 continuum cells, window statistics, algebraic determinant controls and radial diagnostics. |
| records/tracking.json | The 65,536-cutoff calibrated ensemble calculation. |
| records/predecessor-*.json and records/parent-source-map.json | Maps and reference data from the predecessor. Page numbers in historical maps belong to those editions. |
| paper/manuscript.json and figures/ | Exact prose, formulae and mathematical figures for this edition. |

The complete release fixes all dependency commits in lake-manifest.json. SHA256SUMS covers the files delivered in the archive except itself. The previous strip release is DOI 10.5281/zenodo.24723822. The parent dossier is DOI 10.5281/zenodo.24647933.

## Citation and licence

Roger Cooperman and A.E. Petrunina V.V. (2026). **Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis**. XISOSIS, Vienna. GitHub https://github.com/teknoquants/CYCLES-IN-AN-SU-2--WILSON-ENSEMBLE-SQUARE-ROOT-CRITERION-FOR-THE-RIEMANN-HYPOTHESIS. DOI https://doi.org/10.5281/zenodo.24872028.

MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. The complete notice is in LICENSE, the authors’ licence citation is in AUTHORS-LICENCE-CITATION.txt and both notices appear in each Lean and Python file. Previously released W2 material retains its attribution.
