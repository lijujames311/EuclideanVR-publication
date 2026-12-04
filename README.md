# Euclidean Realizations and the Generalized Riemann Hypothesis

**An Exact Falsification of Geometric Positivity Criteria**

*Hecke Arithmetic, Krein–Hodge Duality, Hilbert–Pólya-Type Spectral Operators and Conditional Zeta Zero-Free Regions in Lean 4*

Liju James — Jameson Machining Inc., Ontario, Canada — ORCID: [0009-0000-2122-305X](https://orcid.org/0009-0000-2122-305X)

## Published record

Preprint and Lean 4 source, together in one Zenodo record:

- Concept DOI (all versions): [10.5281/zenodo.24646024](https://doi.org/10.5281/zenodo.24646024)
- This version (1.0.0): [10.5281/zenodo.24648249](https://doi.org/10.5281/zenodo.24648249) — https://zenodo.org/records/24648249

## What this is

A Lean 4 / Mathlib framework linking Euclidean graph representations, spectral inertia, finite Hodge–Dirac algebra, and signed arithmetic moment models.

For finite nonempty simple graphs, the Gram matrices `I + A / (2n)` and an eigenvalue-aware variant realize adjacency through exact squared-distance thresholds. A bounded-degree construction extends the result to arbitrary vertex types in real `ℓ²`. The classical Cvetković inertia bound is formalized. A separately audited companion gives conditional prime-side Hecke polynomial independence.

The research extension verifies finite signed and positive Gram identities, exterior-coordinate Hodge duality, reflected moment identities, and explicit synthetic obstructions to arithmetic positivity. In particular, an exact reflection-symmetric polynomial has off-center zeros and a positive two-dimensional Toeplitz section but a negative four-dimensional section. A separate conditional theorem transfers a Laguerre coefficient-energy bound to a zero-free Cayley disk for the Riemann zeta function. The manuscript gives analytic arguments for the inputs to that theorem; they are not certified in Lean.

These results delimit, rather than resolve, the Riemann and generalized Riemann hypotheses. No claim of mathematical priority is made. The falsification concerns a geometric sufficiency principle on synthetic completions, not the generalized Riemann hypothesis itself.

## What is in this repository

- `manuscript.pdf` / `manuscript.tex` — the preprint (10 pages, release v1.1.0, 2 December 2026).
- `EuclideanVR/` — the audited Lean 4 / Mathlib source (21 Lean files: 5 root, 16 in `Research/`), plus `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `LICENSE`, `NOTICE`, `THIRD_PARTY_NOTICES.md`, and `scripts/audit_integrated.py`.
- `RELEASE_PUBLICATION.md` — release notes and verification record.
- `START_HERE.txt` — reading guide for reviewers.
- `SHA256SUMS` — checksums for every file in this package.
- `MANUSCRIPT_REVISION.txt`, `SOURCE_REVISION.txt`, `ZENODO_METADATA.json` — revision and deposit metadata.

## Reproduce

Enter the `EuclideanVR/` folder and run:

```sh
lake exe cache get
lake build
lake env lean AxiomAudit.lean > integrated-axioms.log 2>&1
python3 scripts/audit_integrated.py integrated-axioms.log
```

`AxiomAudit.lean` is the authoritative declaration inventory. Verify archive integrity with `sha256sum -c SHA256SUMS`.

## Verification status

- Certified source: `2f04c60b353f3835383e423224853b3f2e3b5436`.
- Lean / Mathlib v4.34.0.
- Two successful GitHub CI runs built the original EuclideanVR project and audited **103 named declarations**, with standard foundations only. Verification run: https://github.com/lijujames311/EuclideanVR/actions/runs/46212734037
- The companion Laguerre foundation adds **2 kernel-audited declarations**: `finite_dirichlet_mean_square_const` and `ExactFalsification.prop_6_3_combined_witness`, giving **105 declarations in the combined publication inventory**.
- Zero `sorry` / `admit` / `native_decide` / `axiom`. 19 linter warnings.
- The companion Hecke results are separately audited and referenced only; no companion source is distributed here.

## Scope — read this first

RH and GRH are **not** resolved. Synthetic counterexamples falsify geometric sufficiency, not GRH. Analytic extensions and conditional inputs are identified in the manuscript. A theorem with explicit hypotheses is not a proof of its hypotheses. Synthetic polynomials are not actual Dirichlet L-functions.

ChatGPT (OpenAI GPT-6.2) provided research and formalization assistance.

## License

Source license: AGPL-3.0-or-later; see `EuclideanVR/LICENSE`.
