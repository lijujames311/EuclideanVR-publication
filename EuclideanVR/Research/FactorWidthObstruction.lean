/-
Research attribution: Liju James, ORCID 0009-0000-2122-305X
Jameson Machining Inc.
Integration candidate; kernel replay required.
-/
import Mathlib

open scoped BigOperators
namespace EuclideanVR.Research

theorem support_cauchy {V : Type*} [Fintype V] (s : Finset V)
    (b x : V → ℝ) (r : ℕ) (hs : s.card ≤ r)
    (hz : ∀ i ∉ s, b i = 0) :
    (∑ i, b i*x i)^2 ≤ (r : ℝ) * ∑ i, (b i*x i)^2 := by
  classical
  have h₁ : (∑ i ∈ s, b i*x i) = ∑ i, b i*x i := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    simp [hz i hi]
  have h₂ : (∑ i ∈ s, (b i*x i)^2) = ∑ i, (b i*x i)^2 := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    simp [hz i hi]
  have hc : (∑ i ∈ s, b i*x i)^2 ≤
      (s.card : ℝ) * ∑ i ∈ s, (b i*x i)^2 := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => b i*x i))
  rw [h₁,h₂] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
    (Finset.sum_nonneg fun i _ => sq_nonneg (b i*x i)))

theorem factor_width_energy {V E : Type*} [Fintype V] [Fintype E]
    (B : V → E → ℝ) (S : E → Finset V) (r : ℕ) (c : ℝ)
    (hs : ∀ e, (S e).card ≤ r) (hz : ∀ e i, i ∉ S e → B i e = 0)
    (hd : ∀ i, ∑ e, (B i e)^2 = c) (x : V → ℝ) :
    (∑ e, (∑ i, B i e*x i)^2) ≤ (r : ℝ)*c*∑ i, (x i)^2 := by
  classical
  have hsum : (∑ e, ∑ i, (B i e*x i)^2) = c * ∑ i, (x i)^2 := by
    calc
      _ = ∑ i, ∑ e, (B i e*x i)^2 := Finset.sum_comm
      _ = ∑ i, (∑ e, (B i e)^2)*(x i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = _ := by simp_rw [hd]; rw [Finset.mul_sum]
  calc
    _ ≤ ∑ e, (r : ℝ)*∑ i, (B i e*x i)^2 := by
      apply Finset.sum_le_sum
      intro e _
      exact support_cauchy (S e) (fun i => B i e) x r (hs e) (hz e)
    _ = _ := by rw [← Finset.mul_sum, hsum]; ring

theorem linear_support_lower_bound (a c N r : ℝ) (hc : 0 < c)
    (h : N*a ≤ r*c) : N*a/c ≤ r := by
  exact (div_le_iff₀ hc).2 h

#print axioms support_cauchy
#print axioms factor_width_energy
#print axioms linear_support_lower_bound
end EuclideanVR.Research
