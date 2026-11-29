/-
Research attribution: Liju James, ORCID 0009-0000-2122-305X
Jameson Machining Inc.
SPDX-License-Identifier: AGPL-3.0-or-later
Complex matrix Hodge algebra and scalar Cayley identities.
-/
import Mathlib

open Matrix
namespace EuclideanVR.Research
variable {V : Type*} [Fintype V] [DecidableEq V]

def complexDirac (d : Matrix V V ℂ) := d + d.conjTranspose

theorem complexDirac_hermitian (d : Matrix V V ℂ) :
    (complexDirac d).conjTranspose = complexDirac d := by
  simp [complexDirac, add_comm]

theorem complexDirac_square (d : Matrix V V ℂ) (hd : d*d=0) :
    complexDirac d * complexDirac d =
      d*d.conjTranspose + d.conjTranspose*d := by
  have ht : d.conjTranspose*d.conjTranspose=0 := by
    have h := congrArg Matrix.conjTranspose hd
    simpa [Matrix.conjTranspose_mul] using h
  simp [complexDirac, add_mul, mul_add, hd, ht, add_comm]

theorem cayley_radial_comparison (a x y : ℝ) :
    (x+a)^2+y^2-((x-a)^2+y^2)=4*a*x := by ring

theorem complex_cayley_weight (a q m : ℂ)
    (h₁ : a-q ≠ 0) (h₂ : q-a ≠ 0) (h₃ : a^2-q^2 ≠ 0) :
    (a*m/(a^2-q^2))*((q+a)/(q-a)) = -a*m/(a-q)^2 := by
  field_simp [h₁,h₂,h₃] <;> ring

theorem complex_cayley_reciprocal (a q : ℂ)
    (h₁ : q-a ≠ 0) (h₂ : -q-a ≠ 0) :
    ((q+a)/(q-a))*((-q+a)/(-q-a))=1 := by
  field_simp [h₁,h₂] <;> ring

#print axioms complexDirac_hermitian
#print axioms complexDirac_square
#print axioms cayley_radial_comparison
#print axioms complex_cayley_weight
#print axioms complex_cayley_reciprocal
end EuclideanVR.Research
