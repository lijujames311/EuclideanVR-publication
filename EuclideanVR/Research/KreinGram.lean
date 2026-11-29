/-
Research attribution: Liju James, ORCID 0009-0000-2122-305X
Jameson Machining Inc.
SPDX-License-Identifier: AGPL-3.0-or-later
Finite scalar controls for indefinite Gram geometry.
-/
import Mathlib

namespace EuclideanVR.Research

def reflectionPairForm (ar ai xr xi yr yi : ℝ) : ℝ :=
  2*(ar*(xr*yr+xi*yi)-ai*(xi*yr-xr*yi))

theorem reflection_pair_diagonal (ar ai xr xi yr yi : ℝ) :
    reflectionPairForm ar ai xr xi yr yi =
      ((ar*xr-ai*xi+yr)^2+(ai*xr+ar*xi+yi)^2
      -(ar*xr-ai*xi-yr)^2-(ai*xr+ar*xi-yi)^2)/2 := by
  unfold reflectionPairForm
  ring

theorem reflection_pair_positive_negative (ar ai : ℝ)
    (h : 0 < ar^2+ai^2) :
    (∃ xr xi yr yi : ℝ, 0 < reflectionPairForm ar ai xr xi yr yi) ∧
    (∃ xr xi yr yi : ℝ, reflectionPairForm ar ai xr xi yr yi < 0) := by
  constructor
  · refine ⟨ar,-ai,1,0,?_⟩
    unfold reflectionPairForm
    nlinarith
  · refine ⟨ar,-ai,-1,0,?_⟩
    unfold reflectionPairForm
    nlinarith

theorem reciprocal_pair_negative_two_point (r : ℝ)
    (hr : 0 < r) (hn : r ≠ 1) :
    4 - 2*(r+1/r) < 0 := by
  have hs : 0 < (r-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  have he : r+1/r-2 = (r-1)^2/r := by
    field_simp [ne_of_gt hr] <;> ring
  have hp := div_pos hs hr
  linarith

#print axioms reflection_pair_diagonal
#print axioms reflection_pair_positive_negative
#print axioms reciprocal_pair_negative_two_point
end EuclideanVR.Research
