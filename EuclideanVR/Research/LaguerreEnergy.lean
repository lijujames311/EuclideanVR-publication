/-
Research attribution: Liju James
ORCID: https://orcid.org/0009-0000-2122-305X
Jameson Machining Inc.
-/

import Mathlib

/-! Algebraic consequences of the Laguerre coefficient recurrence.
The analytic identity itself, the Herglotz theorem and the prime-error energy
estimate are separate analytic obligations; none is introduced as a global assumption. -/
namespace MacMahonHecke.HilbertPolya

def LaguerreRecurrence (a j B : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, a (k+1) = j (k+1) - 2*B (k+1) - B k

theorem recurrence_forward (a j B : ℕ → ℝ) (J M : ℝ)
    (hrec : LaguerreRecurrence a j B)
    (hj : ∀ k, |j k| ≤ J) (hB : ∀ k, |B k| ≤ M) :
    ∀ k, |a (k+1)| ≤ J+3*M := by
  intro k
  have h₁ := abs_le.mp (hj (k+1))
  have h₂ := abs_le.mp (hB (k+1))
  have h₃ := abs_le.mp (hB k)
  rw [hrec k]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem recurrence_reverse (a j B : ℕ → ℝ) (C J M : ℝ)
    (hrec : LaguerreRecurrence a j B)
    (ha : ∀ k, |a (k+1)| ≤ C) (hj : ∀ k, |j k| ≤ J)
    (hbase : |B 0| ≤ M) (hbudget : C+J ≤ M) :
    ∀ k, |B k| ≤ M := by
  intro k
  induction k with
  | zero => exact hbase
  | succ k ih =>
    have h₁ := abs_le.mp (ha k)
    have h₂ := abs_le.mp (hj (k+1))
    have h₃ := abs_le.mp ih
    have h₄ := hrec k
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem recurrence_bounded_iff (a j B : ℕ → ℝ)
    (hrec : LaguerreRecurrence a j B)
    (hj : ∃ J : ℝ, ∀ k, |j k| ≤ J) :
    (∃ C : ℝ, ∀ k, |a (k+1)| ≤ C) ↔
      (∃ M : ℝ, ∀ k, |B k| ≤ M) := by
  obtain ⟨J,hJ⟩ := hj
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨max |B 0| (C+J), recurrence_reverse a j B C J _
      hrec hC hJ (le_max_left _ _) (le_max_right _ _)⟩
  · rintro ⟨M,hM⟩
    exact ⟨J+3*M, recurrence_forward a j B J M hrec hJ hM⟩

-- A positive-residue pole cannot be bounded along its approach.
theorem pole_exceeds_bound (m C K : ℝ) (hm : 0 < m) :
    ∃ t : ℝ, 0 < t ∧ K < m/t-C := by
  let t := m/(|K|+|C|+1)
  have hp : 0 < |K|+|C|+1 := by positivity
  have ht : 0 < t := div_pos hm hp
  refine ⟨t,ht,?_⟩
  have he : m/t = |K|+|C|+1 := by
    dsimp [t]
    field_simp
  rw [he]
  linarith [le_abs_self K, le_abs_self C]

#print axioms recurrence_forward
#print axioms recurrence_reverse
#print axioms recurrence_bounded_iff
#print axioms pole_exceeds_bound
end MacMahonHecke.HilbertPolya
