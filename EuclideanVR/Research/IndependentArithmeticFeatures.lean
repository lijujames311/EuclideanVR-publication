/-
Research attribution: Liju James, ORCID 0009-0000-2122-305X
Jameson Machining Inc.
SPDX-License-Identifier: AGPL-3.0-or-later
Scalar candidate lemmas only; the analytic arguments are not formalized here.
-/
import Mathlib

namespace EuclideanVR.Research

theorem shifted_arithmetic_margin (pole digamma logpi prime : ℝ)
    (hp : 0 ≤ pole) (hd : 29/20 ≤ digamma)
    (hl : logpi ≤ 7/5) (hpr : prime ≤ 1/96) :
    7/480 ≤ pole + digamma/2 - logpi/2 - prime := by
  linarith

theorem negative_prime_mean (m w : ℝ) (hm : 0 < m) (hw : 0 < w) :
    -(m*w) < 0 := neg_neg_of_pos (mul_pos hm hw)

theorem local_pole_spike (m e t err : ℝ)
    (hm : 0 < m) (he : 0 < e) (ht : |t| ≤ e)
    (herr : |err| ≤ m/(4*e)) :
    m/(4*e) ≤ m*e/(e^2+t^2)+err := by
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  have hp : 0 ≤ (e-t)*(e+t) :=
    mul_nonneg (by linarith) (by linarith)
  have htSq : t^2 ≤ e^2 := by nlinarith
  have hden : 0 < e^2+t^2 := by
    positivity
  have htwo : 0 < 2*e := by positivity
  have hfrac : m/(2*e) ≤ m*e/(e^2+t^2) := by
    apply (div_le_div_iff₀ htwo hden).2
    have hh := mul_le_mul_of_nonneg_left htSq hm.le
    nlinarith
  have heq : m/(2*e) = 2*(m/(4*e)) := by
    field_simp [ne_of_gt he] <;> ring
  have hlower := (abs_le.mp herr).1
  linarith

#print axioms shifted_arithmetic_margin
#print axioms negative_prime_mean
#print axioms local_pole_spike
end EuclideanVR.Research
