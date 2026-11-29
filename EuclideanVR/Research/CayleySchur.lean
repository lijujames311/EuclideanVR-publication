/-
Research attribution: Liju James
ORCID: https://orcid.org/0009-0000-2122-305X
Jameson Machining Inc.
-/

import Mathlib

/-! Cayley pole geometry and exact Schur sign implication.
The identities here do not assume or conclude the Riemann hypothesis. -/
namespace MacMahonHecke.HilbertPolya

theorem cayley_inside_disk_iff (beta gamma : ℝ) :
    (beta-2)^2+gamma^2 < (beta+1)^2+gamma^2 ↔ (1/2 : ℝ) < beta := by
  constructor <;> intro h <;> nlinarith

theorem cayley_boundary_iff (beta gamma : ℝ) :
    (beta-2)^2+gamma^2 = (beta+1)^2+gamma^2 ↔ beta = (1/2 : ℝ) := by
  constructor <;> intro h <;> nlinarith

theorem schur_positive (p d r next : ℝ) (hp : 0 < p) (hd : 0 < d)
    (hr : |r| < d) (hrec : p*next = d^2-r^2) : 0 < next := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hr
  have hh := mul_pos (show 0 < d-r by linarith) (show 0 < d+r by linarith)
  have hprod : 0 < p*next := by nlinarith
  by_contra! hn
  have hnn := mul_nonpos_of_nonneg_of_nonpos hp.le hn
  linarith

theorem schur_negative (p d r next : ℝ) (hp : 0 < p) (hd : 0 < d)
    (hr : d < |r|) (hrec : p*next = d^2-r^2) : next < 0 := by
  have hh : d^2 < r^2 := by
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h] at hr
      nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < r+d by linarith)]
    · rw [abs_of_nonpos h] at hr
      nlinarith [mul_pos (show 0 < -r-d by linarith) (show 0 < -r+d by linarith)]
  by_contra! hn
  have hnn := mul_nonneg hp.le hn
  linarith

-- Exact small controls; no native execution is used.
example : (3 : ℤ)^2 - 4^2 = -7 := by decide
example : (3 : ℤ)^2 - 2^2 = 5 := by decide

#print axioms cayley_inside_disk_iff
#print axioms cayley_boundary_iff
#print axioms schur_positive
#print axioms schur_negative
end MacMahonHecke.HilbertPolya
