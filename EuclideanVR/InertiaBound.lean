/-
Copyright (c) 2026 Liju James (ORCID 0009-0000-2122-305X). All rights reserved.
Released under the GNU Affero General Public License v3.0 or later (AGPL-3.0-or-later).
Official license text: https://www.gnu.org/licenses/agpl-3.0.html
Authors: Liju James
SPDX-License-Identifier: AGPL-3.0-or-later

# Cvetković's inertia bound — formalization

## Attribution

**The theorem is folklore**, due to **D. Ž. Cvetković (1971)**, and is standard in
spectral graph theory (see Cvetković–Doob–Sachs, *Spectra of Graphs*;
Abiad–Coutinho–Fiol; Kwan–Wigderson). It is **not** a new result.

**The formalization is by Liju James (2026).**

## The theorem

For a simple graph `G` with adjacency eigenvalues, let `n₊`, `n₋`, and `n₀`
be the multiplicities of its positive, negative, and zero eigenvalues. Every
independent set `S` satisfies

    |S| ≤ n₀ + min n₊ n₋.

The proof applies the inertia dimension argument to both signs of the
adjacency matrix and takes the stronger of the resulting bounds.
-/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic

noncomputable section

open Matrix LinearMap
open scoped BigOperators

namespace InertiaBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real adjacency matrix of a simple graph. -/
def adj (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ := G.adjMatrix ℝ

omit [Fintype V] [DecidableEq V] in
/-- The adjacency matrix is Hermitian (symmetric). -/
lemma adj_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (adj G).IsHermitian := by
  ext i j
  simp [adj, G.adj_comm]

/-- The number of nonnegative eigenvalues of a real Hermitian matrix. -/
def nonnegEigenvalues (A : Matrix V V ℝ) (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter (fun i : V => (0 : ℝ) ≤ hA.eigenvalues i)).card

/-- The number of negative eigenvalues of a real Hermitian matrix. -/
def negEigenvalues (A : Matrix V V ℝ) (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter (fun i : V => hA.eigenvalues i < (0 : ℝ))).card

def quadraticForm (A : Matrix V V ℝ) : QuadraticForm ℝ (V → ℝ) :=
  (-A).toBilin'.toQuadraticMap

def eigenbasis {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    Module.Basis V ℝ (V → ℝ) :=
  hA.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℝ (V → ℝ))

lemma eigenbasis_mulVec {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) :
    A *ᵥ eigenbasis hA i = hA.eigenvalues i • eigenbasis hA i := by
  simpa [eigenbasis] using hA.mulVec_eigenvectorBasis i

omit [Fintype V] [DecidableEq V] in
lemma neg_isSymm {A : Matrix V V ℝ} (hA : A.IsHermitian) : (-A).IsSymm := by
  change (-A)ᵀ = -A
  simpa [Matrix.IsHermitian] using hA.neg

lemma quadraticForm_associated {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (quadraticForm A).associated = (-A).toBilin' := by
  have hB : (-A).toBilin'.IsSymm :=
    (Matrix.isSymm_toBilin'_iff_isSymm).2 (neg_isSymm hA)
  have hsymm : ∀ x y, (-A).toBilin' x y = (-A).toBilin' y x := by
    intro x y
    simpa using hB.eq x y
  simpa [quadraticForm] using QuadraticMap.associated_left_inverse ℝ hsymm

lemma neg_mulVec_eigenbasis {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) :
    (-A) *ᵥ eigenbasis hA i = (-hA.eigenvalues i) • eigenbasis hA i := by
  rw [Matrix.neg_mulVec, eigenbasis_mulVec hA]
  simp

lemma eigenbasis_dot_self {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) :
    dotProduct (eigenbasis hA i) (eigenbasis hA i) = 1 := by
  have hnorm := hA.eigenvectorBasis.orthonormal.1 i
  have hinner : inner ℝ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    norm_num
  calc
    dotProduct (eigenbasis hA i) (eigenbasis hA i) =
        inner ℝ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [eigenbasis]
    _ = 1 := hinner

lemma eigenbasis_dot_orthogonal {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {i j : V} (hij : i ≠ j) : dotProduct (eigenbasis hA i) (eigenbasis hA j) = 0 := by
  have h := hA.eigenvectorBasis.orthonormal.2 hij
  calc
    dotProduct (eigenbasis hA i) (eigenbasis hA j) =
        inner ℝ (hA.eigenvectorBasis i) (hA.eigenvectorBasis j) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [eigenbasis, dotProduct_comm]
    _ = 0 := h

omit [DecidableEq V] in
lemma dotProduct_smul_right (x y : V → ℝ) (c : ℝ) :
    dotProduct x (c • y) = c * dotProduct x y := by
  simp [dotProduct, Pi.smul_apply, Finset.mul_sum, mul_left_comm]

lemma quadraticForm_eigenbasis_value {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) :
    quadraticForm A (eigenbasis hA i) = -hA.eigenvalues i := by
  rw [quadraticForm, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply']
  rw [neg_mulVec_eigenbasis hA]
  rw [dotProduct_smul_right, eigenbasis_dot_self hA i]
  ring

lemma quadraticForm_eigenbasis_ortho {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    LinearMap.IsOrthoᵢ (quadraticForm A).associated (eigenbasis hA) := by
  rw [LinearMap.isOrthoᵢ_def]
  intro i j hij
  rw [quadraticForm_associated hA, Matrix.toBilin'_apply', neg_mulVec_eigenbasis hA]
  rw [dotProduct_smul_right, eigenbasis_dot_orthogonal hA hij]
  ring

lemma sigPos_eq_negEigenvalues {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    sigPos (quadraticForm A) = negEigenvalues A hA := by
  have hrepr : (quadraticForm A).basisRepr (eigenbasis hA) =
      QuadraticMap.weightedSumSquares ℝ (fun i : V => -hA.eigenvalues i) := by
    rw [QuadraticMap.basisRepr_eq_of_iIsOrtho
      (quadraticForm A) (eigenbasis hA) (quadraticForm_eigenbasis_ortho hA)]
    congr 1
    funext i
    exact quadraticForm_eigenbasis_value hA i
  have hequiv : (quadraticForm A).Equivalent
      (QuadraticMap.weightedSumSquares ℝ (fun i : V => -hA.eigenvalues i)) := by
    rw [← hrepr]
    exact ⟨QuadraticMap.isometryEquivBasisRepr (quadraticForm A) (eigenbasis hA)⟩
  calc
    sigPos (quadraticForm A) =
        sigPos
          (QuadraticMap.weightedSumSquares ℝ (fun i : V => -hA.eigenvalues i)) :=
      hequiv.sigPos_eq
    _ = {i : V | 0 < -hA.eigenvalues i}.ncard :=
      QuadraticForm.sigPos_weightedSumSquares
    _ = negEigenvalues A hA := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      simp [negEigenvalues]

private lemma card_le_nonnegEigenvalues_of_zero_submatrix
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (S : Finset V)
    (hzero : ∀ i ∈ S, ∀ j ∈ S, A i j = 0) :
    S.card ≤ nonnegEigenvalues A hA := by
  change S.card ≤
    (Finset.univ.filter (fun i : V => (0 : ℝ) ≤ hA.eigenvalues i)).card
  let W : Submodule ℝ (V → ℝ) := Pi.spanSubset ℝ (S : Set V)
  have hnonpos : ∀ x ∈ W, quadraticForm A x ≤ 0 := by
    intro x hx
    have hxS := Pi.mem_spanSubset_iff.mp hx
    rw [quadraticForm, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply]
    have hsum : ∑ i, ∑ j, x i * (-A i j) * x j = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      by_cases hxi : i ∈ S
      · by_cases hxj : j ∈ S
        · simp [hzero i hxi j hxj]
        · simp [hxS j hxj]
      · simp [hxS i hxi]
    exact le_of_eq hsum
  have hdim :
      sigPos (quadraticForm A) + S.card ≤ Fintype.card V := by
    simpa [W, Module.finrank_fintype_fun_eq_card] using
      (QuadraticForm.sigPos_add_finrank_le_of_nonpos
        (Q := quadraticForm A) (V := W) hnonpos)
  have hSig :
      sigPos (quadraticForm A) = negEigenvalues A hA := by
    exact sigPos_eq_negEigenvalues hA
  have hpartition :
      negEigenvalues A hA +
        (Finset.univ.filter (fun i : V => 0 ≤ hA.eigenvalues i)).card =
          Fintype.card V := by
    have hcover :
        (Finset.univ.filter (fun i : V => hA.eigenvalues i < 0)) ∪
            (Finset.univ.filter (fun i : V => 0 ≤ hA.eigenvalues i)) =
          Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _
        trivial
      · intro _
        exact lt_or_ge _ _
    have hdisjoint :
        Disjoint (Finset.univ.filter (fun i : V => hA.eigenvalues i < 0))
          (Finset.univ.filter (fun i : V => 0 ≤ hA.eigenvalues i)) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact (not_le_of_gt hi) hj
    change (Finset.univ.filter (fun i : V => hA.eigenvalues i < 0)).card +
        (Finset.univ.filter (fun i : V => 0 ≤ hA.eigenvalues i)).card =
          Fintype.card V
    rw [← Finset.card_union_of_disjoint hdisjoint, hcover]
    simp
  have hdim' : negEigenvalues A hA + S.card ≤ Fintype.card V := by
    simpa [hSig] using hdim
  omega

/-- **Cvetković's inertia bound (1971).** Every independent set is bounded by
the smaller of the numbers of nonnegative and nonpositive adjacency eigenvalues. -/
theorem cvetkovic_inertiaBound (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ G.Adj i j) :
    S.card ≤ min
      (nonnegEigenvalues (adj G) (adj_isHermitian G))
      (nonnegEigenvalues (-(adj G)) (adj_isHermitian G).neg) := by
  let hA := adj_isHermitian G
  have hzero : ∀ i ∈ S, ∀ j ∈ S, adj G i j = 0 := by
    intro i hi j hj
    by_cases hij : i = j
    · simp [adj, hij, SimpleGraph.adjMatrix_apply]
    · simp [adj, SimpleGraph.adjMatrix_apply, hS i hi j hj hij]
  have hzero_neg : ∀ i ∈ S, ∀ j ∈ S, (-adj G) i j = 0 := by
    intro i hi j hj
    simp [hzero i hi j hj]
  exact (Nat.le_min).2 ⟨
    card_le_nonnegEigenvalues_of_zero_submatrix hA S hzero,
    card_le_nonnegEigenvalues_of_zero_submatrix hA.neg S hzero_neg⟩

end InertiaBound
