/-
Research attribution: Liju James, ORCID 0009-0000-2122-305X
Jameson Machining Inc.
SPDX-License-Identifier: AGPL-3.0-or-later
Finite Euclidean energy and exact signed counterexample.
-/
import Research.GeneralEuclideanHodge

open scoped BigOperators
open Matrix
namespace EuclideanVR.Research

variable {V : Type*} [Fintype V] [DecidableEq V]

def coordinateAction (d : Matrix V V ℝ) (x : V → ℝ) (i : V) : ℝ :=
  ∑ j, d i j * x j

def coordinatePair (x y : V → ℝ) : ℝ := ∑ i, x i * y i

theorem coordinate_transpose_adjoint (d : Matrix V V ℝ) (x y : V → ℝ) :
    coordinatePair x (coordinateAction d y) =
      coordinatePair (coordinateAction d.transpose x) y := by
  unfold coordinatePair coordinateAction
  calc
    (∑ i, x i * ∑ j, d i j * y j) =
        ∑ i, ∑ j, x i * (d i j * y j) := by
      simp only [Finset.mul_sum]
    _ = ∑ j, ∑ i, x i * (d i j * y j) := Finset.sum_comm
    _ = ∑ j, (∑ i, d.transpose j i * x i) * y j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.transpose_apply]
      ring

theorem coordinate_compose (d e : Matrix V V ℝ) (x : V → ℝ) :
    coordinateAction (d*e) x = coordinateAction d (coordinateAction e x) := by
  funext i
  unfold coordinateAction
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem coordinate_add (d e : Matrix V V ℝ) (x : V → ℝ) :
    coordinateAction (d+e) x = coordinateAction d x + coordinateAction e x := by
  funext i
  simp [coordinateAction, add_mul, Finset.sum_add_distrib]

theorem hodge_energy_identity (d : Matrix V V ℝ) (x : V → ℝ) :
    coordinatePair x (coordinateAction (d*d.transpose+d.transpose*d) x) =
      (∑ i, (coordinateAction d.transpose x i)^2) +
      (∑ i, (coordinateAction d x i)^2) := by
  rw [coordinate_add, coordinate_compose, coordinate_compose]
  have hp : ∀ y z : V → ℝ, coordinatePair x (y+z) =
      coordinatePair x y + coordinatePair x z := by
    intro y z
    simp [coordinatePair, mul_add, Finset.sum_add_distrib]
  rw [hp, coordinate_transpose_adjoint d x (coordinateAction d.transpose x),
    coordinate_transpose_adjoint d.transpose x (coordinateAction d x)]
  simp only [Matrix.transpose_transpose, coordinatePair, pow_two]

theorem hodge_energy_nonnegative (d : Matrix V V ℝ) (x : V → ℝ) :
    0 ≤ coordinatePair x (coordinateAction (d*d.transpose+d.transpose*d) x) := by
  rw [hodge_energy_identity]
  exact add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) 
    (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem hodge_energy_zero_iff (d : Matrix V V ℝ) (x : V → ℝ) :
    coordinatePair x (coordinateAction (d*d.transpose+d.transpose*d) x) = 0 ↔
      (∀ i, coordinateAction d.transpose x i = 0) ∧
      (∀ i, coordinateAction d x i = 0) := by
  classical
  rw [hodge_energy_identity]
  constructor
  · intro h
    have h₁ : 0 ≤ ∑ i, (coordinateAction d.transpose x i)^2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have h₂ : 0 ≤ ∑ i, (coordinateAction d x i)^2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    constructor
    · intro i
      have hb : (coordinateAction d.transpose x i)^2 ≤
          ∑ j, (coordinateAction d.transpose x j)^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [sq_nonneg (coordinateAction d.transpose x i)]
    · intro i
      have hb : (coordinateAction d x i)^2 ≤
          ∑ j, (coordinateAction d x j)^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [sq_nonneg (coordinateAction d x i)]
  · rintro ⟨h₁,h₂⟩
    simp [h₁,h₂]

-- Exact real two-dimensional control: d^2=0 and signed Dirac squared=-I.
theorem signed_hodge_negative_control :
    let d : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;0,0]
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,-1]
    d*d=0 ∧ J.transpose=J ∧ J*J=1 ∧
      signedDirac J d * signedDirac J d = -1 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;>
    ext i j <;>
    simp only [signedDirac, signedAdjoint, Matrix.mul_apply, Matrix.add_apply,
      Matrix.transpose_apply, Fin.sum_univ_two] <;>
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

#print axioms coordinate_transpose_adjoint
#print axioms coordinate_compose
#print axioms coordinate_add
#print axioms hodge_energy_identity
#print axioms hodge_energy_nonnegative
#print axioms hodge_energy_zero_iff
#print axioms signed_hodge_negative_control
end EuclideanVR.Research
