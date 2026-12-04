# Euclidean Realizations and the Generalized Riemann Hypothesis: An Exact Falsification of Geometric Positivity Criteria

Published release v1.1.0 — Liju James, ORCID 0009-0000-2122-305X.

DOI: 10.5281/zenodo.24648249 (concept DOI, all versions: 10.5281/zenodo.24646024).
Record: https://zenodo.org/records/24648249. Preprint and Lean source together in one record.

Certified source: 2f04c60b353f3835383e423224853b3f2e3b5436.
Lean and Mathlib v4.34.0. Source license: AGPL-3.0-or-later; see LICENSE.
Verification: https://github.com/lijujames311/EuclideanVR/actions/runs/46212734037
103 named declarations audited (EuclideanVR project); standard foundations only. 19 linter warnings.
Companion Laguerre foundation adds 2 further kernel-audited declarations: finite Dirichlet mean-square invariance and arbitrary finite-section obstruction (Proposition 6.3); the combined publication inventory has 105 declarations.
The companion Hecke results are separately audited and referenced only; no companion source is distributed.

## Reproduce
Enter the EuclideanVR/ folder and run:
```sh
lake exe cache get
lake build
lake env lean AxiomAudit.lean > integrated-axioms.log 2>&1
python3 scripts/audit_integrated.py integrated-axioms.log
```
AxiomAudit.lean is the authoritative declaration inventory.
Verify archive integrity with sha256sum -c SHA256SUMS.
RH and GRH are not resolved. Synthetic counterexamples falsify geometric sufficiency, not GRH. Analytic extensions and conditional inputs are identified in the manuscript.
ChatGPT (OpenAI GPT-6.2) provided research and formalization assistance.
