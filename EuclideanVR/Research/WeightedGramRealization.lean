/-
Research attribution: Liju James, ORCID 0009-0000-2122-305X
Jameson Machining Inc.
Integration candidate; kernel replay required.
-/
import Mathlib

namespace EuclideanVR.Research

theorem signed_edge_coordinates (w : ℝ) :
    ∃ a b : ℝ, a^2 = |w| ∧ b^2 = |w| ∧ a*b = w := by
  let a := Real.sqrt |w|
  have ha : a^2 = |w| := Real.sq_sqrt (abs_nonneg w)
  by_cases hw : 0 ≤ w
  · refine ⟨a,a,ha,ha,?_⟩
    calc
      a*a = a^2 := by ring
      _ = |w| := ha
      _ = w := abs_of_nonneg hw
  · refine ⟨a,-a,ha,?_,?_⟩
    · calc
        (-a)^2 = a^2 := by ring
        _ = |w| := ha
    · calc
        a*(-a) = -(a^2) := by ring
        _ = -|w| := by rw [ha]
        _ = w := by rw [abs_of_neg (lt_of_not_ge hw)]; ring

theorem signed_edge_energy (w x y : ℝ) :
    0 ≤ |w| * (x^2+y^2)+2*w*x*y := by
  obtain ⟨a,b,ha,hb,hab⟩ := signed_edge_coordinates w
  have he : (a*x+b*y)^2 = |w| * (x^2+y^2)+2*w*x*y := by
    calc
      _ = a^2*x^2+b^2*y^2+2*(a*b)*x*y := by ring
      _ = _ := by rw [ha,hb,hab]; ring
  rw [← he]
  exact sq_nonneg _

theorem private_coordinate (d s : ℝ) (h : s ≤ d) :
    ∃ q : ℝ, q^2+s=d := by
  refine ⟨Real.sqrt (d-s),?_⟩
  rw [Real.sq_sqrt (sub_nonneg.mpr h)]
  ring

theorem variable_degree_budget (k : ℕ) : (k : ℝ)/(k+1) < 1 := by
  apply (div_lt_iff₀ (by positivity : 0 < (k:ℝ)+1)).2
  linarith

#print axioms signed_edge_coordinates
#print axioms signed_edge_energy
#print axioms private_coordinate
#print axioms variable_degree_budget
end EuclideanVR.Research
