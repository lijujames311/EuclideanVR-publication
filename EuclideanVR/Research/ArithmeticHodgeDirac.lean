/-
Research attribution: Liju James, ORCID 0009-0000-2122-305X
Jameson Machining Inc.
Integration candidate; kernel replay required.
-/
import Mathlib

open Matrix
namespace EuclideanVR.Research

noncomputable def hodgeDirac {V E : Type*} (B : Matrix V E ℝ) :
    Matrix (V ⊕ E) (V ⊕ E) ℝ :=
  Matrix.fromBlocks 0 B B.transpose 0

theorem hodgeDirac_symmetric {V E : Type*} (B : Matrix V E ℝ) :
    (hodgeDirac B).transpose = hodgeDirac B := by
  simp [hodgeDirac, Matrix.fromBlocks_transpose]

theorem hodgeDirac_square {V E : Type*} [Fintype V] [Fintype E]
    (B : Matrix V E ℝ) :
    hodgeDirac B * hodgeDirac B =
      Matrix.fromBlocks (B*B.transpose) 0 0 (B.transpose*B) := by
  simp [hodgeDirac, Matrix.fromBlocks_multiply]

theorem cayley_hodge_scalar (l h : ℝ) (hl : 0 < l)
    (hrel : l*h^2 = (9/4 : ℝ)*(4-l)) :
    h^2 = (9/4 : ℝ)*(4/l-1) := by
  have hne : l ≠ 0 := ne_of_gt hl
  field_simp [hne] <;> nlinarith [hrel]

#print axioms hodgeDirac_symmetric
#print axioms hodgeDirac_square
#print axioms cayley_hodge_scalar
end EuclideanVR.Research
