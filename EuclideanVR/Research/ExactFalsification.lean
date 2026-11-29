/-
Research attribution: Liju James (ORCID 0009-0000-2122-305X)
Jameson Machining Inc.
Project: EuclideanVR — https://github.com/lijujames311/EuclideanVR
SPDX-License-Identifier: AGPL-3.0-or-later
Exact synthetic controls, not zeros of an actual L-function.
Candidate pending kernel replay.
-/
import Mathlib

open scoped BigOperators
namespace EuclideanVR.Research

noncomputable def syntheticReflectionPair (s : ℂ) : ℂ :=
  (s - 1/2)^2 - 1/16

theorem synthetic_pair_reflection (s : ℂ) :
    syntheticReflectionPair (1-s) = syntheticReflectionPair s := by
  unfold syntheticReflectionPair
  ring

theorem synthetic_pair_roots (s : ℂ) :
    syntheticReflectionPair s = 0 ↔ s = 1/4 ∨ s = 3/4 := by
  have h : syntheticReflectionPair s = (s-1/4)*(s-3/4) := by
    unfold syntheticReflectionPair
    ring
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

noncomputable def syntheticPairMoment (n : ℕ) : ℝ :=
  ((3/2)/((3/2)^2-(1/4)^2)) *
    (((1/4+3/2)/(1/4-3/2))^n +
     (((-1/4)+3/2)/((-1/4)-3/2))^n)

theorem synthetic_pair_moments :
    syntheticPairMoment 0 = 48/35 ∧
    syntheticPairMoment 1 = -1776/1225 := by
  norm_num [syntheticPairMoment]

noncomputable def twoPointEnergy (a b x y : ℝ) : ℝ :=
  a*x^2 + 2*b*x*y + a*y^2

theorem synthetic_pair_negative :
    twoPointEnergy (syntheticPairMoment 0) (syntheticPairMoment 1) 1 1 =
      -192/1225 := by
  norm_num [twoPointEnergy, syntheticPairMoment]

theorem synthetic_pair_negative_strict :
    twoPointEnergy (syntheticPairMoment 0) (syntheticPairMoment 1) 1 1 < 0 := by
  rw [synthetic_pair_negative]
  norm_num

-- Add two on-line roots with centered coordinates ±(3/2)i.
-- Their Cayley images are ±i, each with weight 1/3.
noncomputable def syntheticOnLineMoment (n : ℕ) : ℝ :=
  if n % 4 = 0 then 2/3 else if n % 4 = 2 then -2/3 else 0

noncomputable def syntheticAugmentedMoment (n : ℕ) : ℝ :=
  syntheticPairMoment n + syntheticOnLineMoment n

noncomputable def syntheticAugmentedPolynomial (s : ℂ) : ℂ :=
  syntheticReflectionPair s * ((s-1/2)^2 + (3/2)^2)

theorem synthetic_augmented_reflection (s : ℂ) :
    syntheticAugmentedPolynomial (1-s) = syntheticAugmentedPolynomial s := by
  unfold syntheticAugmentedPolynomial syntheticReflectionPair
  ring

theorem synthetic_augmented_has_offline_root :
    ∃ s : ℂ, syntheticAugmentedPolynomial s = 0 ∧ s.re ≠ 1/2 := by
  refine ⟨(↑(1/4 : ℝ) : ℂ), ?_, ?_⟩
  · have hz : syntheticReflectionPair (↑(1/4 : ℝ) : ℂ) = 0 := by
      apply (synthetic_pair_roots _).2
      left
      norm_num
    unfold syntheticAugmentedPolynomial
    rw [hz, zero_mul]
  · norm_num

theorem synthetic_augmented_two_positive (x y : ℝ)
    (h : x ≠ 0 ∨ y ≠ 0) :
    0 < twoPointEnergy (syntheticAugmentedMoment 0)
      (syntheticAugmentedMoment 1) x y := by
  have he : twoPointEnergy (syntheticAugmentedMoment 0)
      (syntheticAugmentedMoment 1) x y =
      (1081/3675)*(x+y)^2+(6409/3675)*(x-y)^2 := by
    norm_num [twoPointEnergy, syntheticAugmentedMoment,
      syntheticPairMoment, syntheticOnLineMoment] <;> ring
  rw [he]
  by_cases hp : x+y = 0
  · have hm : x-y ≠ 0 := by
      intro hm
      have hx : x = 0 := by linarith
      have hy : y = 0 := by linarith
      exact h.elim (fun hn => hn hx) (fun hn => hn hy)
    rw [hp]
    have hpos := sq_pos_of_ne_zero hm
    nlinarith
  · have hpos := sq_pos_of_ne_zero hp
    have hnon := sq_nonneg (x-y)
    nlinarith

-- Energy of the all-ones vector in the 4 × 4 Toeplitz section.
theorem synthetic_augmented_four_energy :
    4*syntheticAugmentedMoment 0 + 6*syntheticAugmentedMoment 1 +
    4*syntheticAugmentedMoment 2 + 2*syntheticAugmentedMoment 3 =
      -1051392/1500625 := by
  norm_num [syntheticAugmentedMoment, syntheticPairMoment, syntheticOnLineMoment]

theorem synthetic_augmented_four_negative :
    (∑ i : Fin 4, ∑ j : Fin 4,
      syntheticAugmentedMoment (i.val-j.val+(j.val-i.val))) < 0 := by
  norm_num [Fin.sum_univ_succ, syntheticAugmentedMoment,
    syntheticPairMoment, syntheticOnLineMoment]

#print axioms synthetic_pair_reflection
#print axioms synthetic_pair_roots
#print axioms synthetic_pair_moments
#print axioms synthetic_pair_negative
#print axioms synthetic_pair_negative_strict
#print axioms synthetic_augmented_reflection
#print axioms synthetic_augmented_has_offline_root
#print axioms synthetic_augmented_two_positive
#print axioms synthetic_augmented_four_energy
#print axioms synthetic_augmented_four_negative
end EuclideanVR.Research
