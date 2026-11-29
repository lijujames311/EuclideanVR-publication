/-
Research attribution: Liju James (ORCID 0009-0000-2122-305X)
Jameson Machining Inc.
Project: EuclideanVR — https://github.com/lijujames311/EuclideanVR
SPDX-License-Identifier: AGPL-3.0-or-later
Laguerre energy to Cayley zero-free radius. Analytic inputs explicit.
Candidate pending kernel replay.
-/
import Mathlib

open scoped BigOperators
open Filter
namespace EuclideanVR.Research

-- Uniform strict budget for the closed disk of radius 7/10.
theorem radius_budget_seven_tenths (r : ℝ)
    (hr : 0 ≤ r) (hR : r ≤ 7/10) :
    (87/1000 : ℝ)*(1+2*r)^2 < 1-r^2 := by
  have h1 : 0 ≤ (7/10-r)*(7/10+r) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (7/5-2*r)*(17/5+2*r) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

-- A finite evaluation estimate from two squared-energy budgets.
theorem finite_laguerre_evaluation (a : ℕ → ℂ) (w : ℂ)
    (N : ℕ) (B G : ℝ)
    (hB : 0 ≤ B) (hG : 0 ≤ G)
    (ha : ∑ n ∈ Finset.range N, ‖a n‖^2 ≤ B)
    (hg : ∑ n ∈ Finset.range N, (‖w‖^n)^2 ≤ G) :
    ‖∑ n ∈ Finset.range N, a n*w^n‖^2 ≤ B*G := by
  have htri :
      ‖∑ n ∈ Finset.range N, a n*w^n‖ ≤
        ∑ n ∈ Finset.range N, ‖a n‖*‖w‖^n := by
    simpa only [norm_mul, norm_pow] using
      (norm_sum_le (Finset.range N) (fun n => a n*w^n))
  have hsum : 0 ≤ ∑ n ∈ Finset.range N, ‖a n‖*‖w‖^n :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
  have hsq : ‖∑ n ∈ Finset.range N, a n*w^n‖^2 ≤
      (∑ n ∈ Finset.range N, ‖a n‖*‖w‖^n)^2 := by
    nlinarith [mul_nonneg
      (sub_nonneg.mpr htri)
      (add_nonneg hsum (norm_nonneg (∑ n ∈ Finset.range N, a n*w^n)))]
  calc
    _ ≤ _ := hsq
    _ ≤ (∑ n ∈ Finset.range N, ‖a n‖^2) *
        (∑ n ∈ Finset.range N, (‖w‖^n)^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ B*G := mul_le_mul ha hg
      (Finset.sum_nonneg (fun n _ => sq_nonneg _)) hB

-- The geometric budget follows by induction without division of series.
theorem finite_geometric_energy (r : ℝ) (hr : 0 ≤ r) (hR : r < 1)
    (N : ℕ) :
    (∑ n ∈ Finset.range N, (r^n)^2) ≤ 1/(1-r^2) := by
  have hd : 0 < 1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hR) (show 0 < 1+r by linarith)]
  have he : (1-r^2)*(∑ n ∈ Finset.range N, (r^n)^2) = 1-(r^N)^2 := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  apply (le_div_iff₀ hd).2
  rw [mul_comm, he]
  nlinarith [sq_nonneg (r^N)]

theorem laguerre_limit_evaluation (a : ℕ → ℂ) (w A : ℂ)
    (hr : ‖w‖ < 1)
    (ha : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖a n‖^2 ≤ 87/1000)
    (hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n*w^n)
      atTop (nhds A)) :
    ‖A‖^2 ≤ (87/1000)/(1-‖w‖^2) := by
  have hd : 0 < 1-‖w‖^2 := by
    nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < 1+‖w‖ by positivity)]
  apply le_of_tendsto (((continuous_norm.tendsto A).comp hlim).pow 2)
  exact Filter.Eventually.of_forall (fun N => by
    have h := finite_laguerre_evaluation a w N (87/1000)
      (1/(1-‖w‖^2)) (by norm_num) (by positivity)
      (ha N) (finite_geometric_energy ‖w‖ (norm_nonneg _) hr N)
    simpa only [Function.comp_apply, div_eq_mul_inv, one_mul] using h)

-- Norm budget alone excludes zeros in the smaller closed disk.
theorem laguerre_radius_nonzero (w A : ℂ)
    (hr : ‖w‖ ≤ 7/10)
    (hA : ‖A‖^2 ≤ (87/1000)/(1-‖w‖^2)) :
    1-(1+2*w)*A ≠ 0 := by
  have hd : 0 < 1-‖w‖^2 := by
    nlinarith [mul_pos (show 0 < 1-‖w‖ by linarith)
      (show 0 < 1+‖w‖ by positivity)]
  have hB := (le_div_iff₀ hd).1 hA
  have ht : ‖(1:ℂ)+2*w‖ ≤ 1+2*‖w‖ := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖(2:ℂ)*w‖ := norm_add_le _ _
      _ = _ := by simp [norm_mul]
  have hs : ‖(1:ℂ)+2*w‖^2 ≤ (1+2*‖w‖)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ (1+2*‖w‖)+‖(1:ℂ)+2*w‖ by positivity)]
  intro hz
  have hz' : (1+2*w)*A = 1 := by
    exact (sub_eq_zero.mp hz).symm
  have hp : ‖(1:ℂ)+2*w‖^2 * ‖A‖^2 = 1 := by
    rw [← mul_pow, ← norm_mul, hz']
    norm_num
  have hprod := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖A‖)
  have hone : 1 ≤ (1+2*‖w‖)^2*‖A‖^2 := by linarith
  have hleft := mul_le_mul_of_nonneg_right hone hd.le
  have hright := mul_le_mul_of_nonneg_left hB (sq_nonneg (1+2*‖w‖))
  have hbudget := radius_budget_seven_tenths ‖w‖ (norm_nonneg _) hr
  nlinarith only [hleft, hright, hbudget]

theorem laguerre_radius_from_partial_sums (a : ℕ → ℂ) (w A : ℂ)
    (hr : ‖w‖ ≤ 7/10)
    (ha : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖a n‖^2 ≤ 87/1000)
    (hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n*w^n)
      atTop (nhds A)) :
    1-(1+2*w)*A ≠ 0 :=
  laguerre_radius_nonzero w A hr
    (laguerre_limit_evaluation a w A (by linarith) ha hlim)

-- Transfer to actual Mathlib zeta, only after supplying the analytic identity.
theorem zeta_cayley_radius_conditional (a : ℕ → ℂ) (w A : ℂ)
    (hr : ‖w‖ ≤ 7/10)
    (_hpole : (2+w)/(1-w) ≠ 1)
    (ha : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖a n‖^2 ≤ 87/1000)
    (hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n*w^n)
      atTop (nhds A))
    (hidentity : ((2+w)/(1-w)-1)/((2+w)/(1-w)) *
      riemannZeta ((2+w)/(1-w)) = 1-(1+2*w)*A) :
    riemannZeta ((2+w)/(1-w)) ≠ 0 := by
  intro hz
  rw [hz, mul_zero] at hidentity
  exact laguerre_radius_from_partial_sums a w A hr ha hlim hidentity.symm

#print axioms radius_budget_seven_tenths
#print axioms finite_laguerre_evaluation
#print axioms finite_geometric_energy
#print axioms laguerre_limit_evaluation
#print axioms laguerre_radius_nonzero
#print axioms laguerre_radius_from_partial_sums
#print axioms zeta_cayley_radius_conditional
end EuclideanVR.Research
