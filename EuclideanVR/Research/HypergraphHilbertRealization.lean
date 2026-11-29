/-
Research attribution: Liju James, ORCID 0009-0000-2122-305X
Jameson Machining Inc.
Integration candidate; kernel replay required.
-/
import Mathlib

open Matrix
open scoped MatrixOrder
namespace EuclideanVR.Research

theorem finite_hypergraph_gram {V E : Type*} [Fintype E]
    (B : Matrix V E ℝ) :
    ∃ p : V → EuclideanSpace ℝ E,
      ∀ i j, inner ℝ (p i) (p j) = (B * B.transpose) i j := by
  refine ⟨fun i => WithLp.toLp 2 (B i),?_⟩
  intro i j
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.mul_apply, dotProduct, Matrix.transpose_apply, mul_comm]

theorem finite_psd_gram {V : Type*} [Fintype V] [DecidableEq V]
    (K : Matrix V V ℝ) (hK : 0 ≤ K) :
    ∃ p : V → EuclideanSpace ℝ V,
      ∀ i j, inner ℝ (p i) (p j) = K i j := by
  classical
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK
  refine ⟨fun i => WithLp.toLp 2 (Bᵀ i),?_⟩
  intro i j
  rw [inner_matrix_col_col, ← Matrix.star_eq_conjTranspose]
  rw [← hB]

theorem negative_energy_excludes_features {E : Type*} [Fintype E]
    (f : E → ℝ) (q : ℝ) (hq : q < 0) : q ≠ ∑ e, (f e)^2 := by
  intro he
  have h : 0 ≤ ∑ e, (f e)^2 := Finset.sum_nonneg fun e _ => sq_nonneg (f e)
  linarith

#print axioms finite_hypergraph_gram
#print axioms finite_psd_gram
#print axioms negative_energy_excludes_features
end EuclideanVR.Research
