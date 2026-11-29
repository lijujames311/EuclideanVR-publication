/-
Research attribution: Liju James
ORCID: https://orcid.org/0009-0000-2122-305X
Jameson Machining Inc.
-/

import Mathlib

/-! Finite real Toeplitz and centered-moment consequences.
These are unconditional algebraic lemmas, not assertions about zeta coefficients. -/
namespace MacMahonHecke.HilbertPolya

def twoPointForm (c d x y : ℝ) : ℝ :=
  c * (x^2 + y^2) + 2*d*x*y

theorem two_point_nonnegative_iff (c d : ℝ) :
    (∀ x y : ℝ, 0 ≤ twoPointForm c d x y) ↔ |d| ≤ c := by
  constructor
  · intro h
    have h₁ := h 1 1
    have h₂ := h 1 (-1)
    unfold twoPointForm at h₁ h₂
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · intro h x y
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    have h₃ := mul_nonneg (show 0 ≤ c+d by linarith) (sq_nonneg (x+y))
    have h₄ := mul_nonneg (show 0 ≤ c-d by linarith) (sq_nonneg (x-y))
    unfold twoPointForm
    nlinarith

theorem two_point_negative_witness (c d : ℝ) (h : c < |d|) :
    ∃ x y : ℝ, twoPointForm c d x y < 0 := by
  by_contra! hn
  exact (not_le_of_gt h) ((two_point_nonnegative_iff c d).mp hn)

theorem centered_moment_bound (D n tr tr₂ e h : ℝ)
    (hD : 0 < D) (hn : 0 ≤ n)
    (htr : (1-e)*n ≤ tr)
    (htr₂ : tr₂ ≤ (1+h)*n^2/D) :
    tr₂-2*(n/D)*tr+D*(n/D)^2 ≤ (h+2*e)*n^2/D := by
  have hmul := mul_le_mul_of_nonneg_left htr
    (show 0 ≤ 2*(n/D) by positivity)
  have heq : D*(n/D)^2 = n^2/D := by
    field_simp [ne_of_gt hD] <;> ring
  rw [heq]
  calc
    tr₂ - 2*(n/D)*tr + n^2/D
      ≤ (1+h)*n^2/D - 2*(n/D)*((1-e)*n) + n^2/D := by linarith
    _ = (h+2*e)*n^2/D := by ring

theorem nineteen_error (x : ℝ) :
    9*x+2*(5*x)=19*x := by ring

-- The realification dimension comparison is represented by its actual
-- dimension and energy inequalities; the spectral theorem bridge is separate.
theorem exclusion_threshold (k C mu t : ℝ)
    (ht : t < mu) (h : k*(mu-t)^2 ≤ C) :
    k ≤ C/(mu-t)^2 := by
  exact (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ht))).mpr h

#print axioms two_point_nonnegative_iff
#print axioms two_point_negative_witness
#print axioms centered_moment_bound
#print axioms nineteen_error
#print axioms exclusion_threshold
end MacMahonHecke.HilbertPolya
