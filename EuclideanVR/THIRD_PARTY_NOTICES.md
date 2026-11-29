# Third-Party Notices

## Direct Dependencies

### Mathlib v4.34.0
- **Repository**: https://github.com/leanprover-community/mathlib4
- **Commit**: 5ed2965256430c3649e86755f9576b54eca72435 (tag v4.34.0)
- **License**: Apache License 2.0 AND MIT License
- **License Files**: 
  - https://github.com/leanprover-community/mathlib4/blob/master/LICENSE-APACHE
  - https://github.com/leanprover-community/mathlib4/blob/master/LICENSE-MIT
- **Used Modules**: 
  - Analysis.Matrix.Order
  - Analysis.Matrix.PosDef
  - Analysis.InnerProductSpace.PiL2
  - Combinatorics.SimpleGraph.LapMatrix
  - Analysis.Matrix.Spectrum
  - Combinatorics.SimpleGraph.AdjMatrix
  - LinearAlgebra.QuadraticForm.Signature
  - Tactic

### Mathlib Transitive Dependencies (pinned by v4.34.0)
All of the following are dependencies of Mathlib v4.34.0 and are included via the official Mathlib cache:

- **aesop** (Apache-2.0): https://github.com/leanprover-community/aesop
- **batteries** (Apache-2.0): https://github.com/leanprover-community/batteries
- **importGraph** (Apache-2.0): https://github.com/leanprover-community/import-graph
- **LeanSearchClient** (Apache-2.0): https://github.com/leanprover-community/LeanSearchClient
- **plausible** (Apache-2.0): https://github.com/leanprover-community/plausible
- **proofwidgets** (Apache-2.0): https://github.com/leanprover-community/ProofWidgets4
- **Qq** (Apache-2.0): https://github.com/leanprover-community/quote4
- **Cli** (MIT): https://github.com/leanprover/lean4-cli

## Lean 4 Toolchain
- **Version**: 4.34.0
- **Repository**: https://github.com/leanprover/lean4
- **License**: Apache License 2.0
- **Commit**: 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b

## This Package
- **Code**: EuclideanVR.lean, InertiaBound.lean, GraphFormalizations.lean
- **License**: GNU Affero General Public License v3.0 or later (AGPL-3.0-or-later)
- **Full License Text**: Included in LICENSE file
- **Author**: Liju James (ORCID 0009-0000-2122-305X)
- **Copyright**: (c) 2026 Liju James / Jameson Machining Inc.

## License Compatibility Note

The AGPL-3.0-or-later license of this package is compatible with the Apache-2.0 and MIT licenses of its dependencies for the following reasons:

1. This package does not combine code from dependencies into a single work that would create license conflicts
2. The dependencies are used as libraries via Lean's module system
3. The AGPL-3.0-or-later permits linking with Apache-2.0 and MIT licensed libraries
4. Users who distribute this package must comply with AGPL-3.0-or-later for the package code and preserve the Apache-2.0/MIT notices for dependencies

## Attribution Requirements

When redistributing this package or derived works:

1. Include the full AGPL-3.0-or-later license text (provided in LICENSE)
2. Preserve all copyright notices in source files
3. Include this THIRD_PARTY_NOTICES.md file
4. For Mathlib dependencies, include or reference the Apache-2.0 and MIT license texts
5. For Lean 4 toolchain, include or reference the Apache-2.0 license

## No Other Third-Party Code

This package does not include:
- Code from the riemann-hypothesis / DirichletTheta project (separate compatibility build only)
- Code from TauCeti or other external Lean projects
- Any non-Mathlib mathematical libraries
- Any external computation oracles