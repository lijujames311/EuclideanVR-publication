/-
Research attribution: Liju James, ORCID 0009-0000-2122-305X
Jameson Machining Inc.
SPDX-License-Identifier: AGPL-3.0-or-later
Analytic-to-spectral bridge: local pole expansion and abstract reflected moments.
The global Hadamard expansion for a completed L-function is a separate obligation.
-/
import Research.ComplexHodge

open scoped BigOperators
namespace EuclideanVR.Research

theorem centered_reflection_zero_iff (F : ℂ → ℂ) (eps q : ℂ)
    (heps : eps ≠ 0) (hF : ∀ x, F (-star x) = eps * star (F x)) :
    F (-star q) = 0 ↔ F q = 0 := by
  rw [hF q]
  simp [heps]

theorem cayley_pole_split (a q m w : ℂ)
    (h₁ : a-q ≠ 0) (h₂ : a-q+(a+q)*w ≠ 0) :
    m*(1-w)/(a-q+(a+q)*w) =
      m/(a-q) - 2*a*m*w/((a-q)*(a-q+(a+q)*w)) := by
  generalize hD : a-q+(a+q)*w = D at h₂ ⊢
  field_simp [h₁,h₂] <;> rw [← hD] <;> ring

theorem cayley_pole_geometric (A z w : ℂ) (h : ‖z*w‖ < 1) :
    HasSum (fun n : ℕ => (2*A*(z*w))*(z*w)^n)
      (2*A*(z*w)/(1-z*w)) := by
  simpa only [div_eq_mul_inv] using
    (hasSum_geometric_of_norm_lt_one h).mul_left (2*A*(z*w))

theorem cayley_pole_coeff_factor (A z w : ℂ) (n : ℕ) :
    (2*A*(z*w))*(z*w)^n = 2*A*z^(n+1)*w^(n+1) := by
  rw [mul_pow, pow_succ, pow_succ]
  ring

section Reflected
variable {I : Type*}

theorem moment_term_norm_summable (A z : I → ℂ) (M : ℝ)
    (hA : Summable (fun r => ‖A r‖)) (hz : ∀ r, ‖z r‖ ≤ M) (k : ℕ) :
    Summable (fun r => ‖A r * z r ^ k‖) := by
  apply (hA.mul_right (M^k)).of_norm_bounded
  intro r
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hz r) k) (norm_nonneg _)

def reflectedForm [Fintype I] (R : I → I) (A f g : I → ℂ) : ℂ :=
  ∑ r, star (f (R r)) * A r * g r

theorem reflected_form_hermitian [Fintype I] (R : I ≃ I)
    (A f g : I → ℂ) (hR : ∀ r, R (R r) = r)
    (hA : ∀ r, star (A (R r)) = A r) :
    star (reflectedForm R A f g) = reflectedForm R A g f := by
  classical
  calc
    _ = ∑ r, star (g r) * star (A r) * f (R r) := by
      unfold reflectedForm
      rw [star_sum]
      apply Finset.sum_congr rfl
      intro r _
      simp only [star_mul, star_star]
      ring
    _ = ∑ r, star (g (R r)) * star (A (R r)) * f (R (R r)) :=
      (Equiv.sum_comp R (fun r => star (g r) * star (A r) * f (R r))).symm
    _ = _ := by
      simp only [hA, hR, reflectedForm]

theorem reflected_moment_point (A z : I → ℂ) (R : I → I)
    (hz : ∀ r, star (z (R r))*z r=1) (r : I) (i k : ℕ) :
    star (z (R r)^i)*A r*z r^(i+k) = A r*z r^k := by
  calc
    _ = A r*(star (z (R r))*z r)^i*z r^k := by
      rw [star_pow, pow_add, mul_pow]
      ring
    _ = _ := by rw [hz r, one_pow, mul_one]

theorem finite_reflected_gram_toeplitz [Fintype I] (A z : I → ℂ)
    (R : I → I) (hz : ∀ r, star (z (R r))*z r=1) (i k : ℕ) :
    reflectedForm R A (fun r => z r^i) (fun r => z r^(i+k)) =
      ∑ r, A r*z r^k := by
  unfold reflectedForm
  apply Finset.sum_congr rfl
  intro r _
  exact reflected_moment_point A z R hz r i k

theorem infinite_reflected_gram_toeplitz (A z : I → ℂ) (R : I → I)
    (hz : ∀ r, star (z (R r))*z r=1) (i k : ℕ) :
    (∑' r, star (z (R r)^i)*A r*z r^(i+k)) = ∑' r, A r*z r^k := by
  exact tsum_congr (fun r => reflected_moment_point A z R hz r i k)

theorem reflected_multiplier_adjoint [Fintype I] (R : I → I)
    (A lam f g : I → ℂ) (h : ∀ r, star (lam (R r)) = lam r) :
    reflectedForm R A (fun r => lam r*f r) g =
      reflectedForm R A f (fun r => lam r*g r) := by
  unfold reflectedForm
  apply Finset.sum_congr rfl
  intro r _
  simp only [star_mul, h]
  ring
end Reflected

#print axioms centered_reflection_zero_iff
#print axioms cayley_pole_split
#print axioms cayley_pole_geometric
#print axioms cayley_pole_coeff_factor
#print axioms moment_term_norm_summable
#print axioms reflected_form_hermitian
#print axioms reflected_moment_point
#print axioms finite_reflected_gram_toeplitz
#print axioms infinite_reflected_gram_toeplitz
#print axioms reflected_multiplier_adjoint
end EuclideanVR.Research
