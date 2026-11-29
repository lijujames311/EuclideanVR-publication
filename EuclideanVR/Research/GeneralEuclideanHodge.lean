/-
Research attribution: Liju James, ORCID 0009-0000-2122-305X
Jameson Machining Inc.
SPDX-License-Identifier: AGPL-3.0-or-later
General Euclidean matrix Hodge algebra; finite dimensions.
-/
import Mathlib

open Matrix
namespace EuclideanVR.Research
variable {V : Type*} [Fintype V] [DecidableEq V]

def euclideanDirac (d : Matrix V V ℝ) := d + d.transpose

theorem euclideanDirac_symmetric (d : Matrix V V ℝ) :
    (euclideanDirac d).transpose = euclideanDirac d := by
  simp [euclideanDirac, add_comm]

theorem euclideanDirac_square (d : Matrix V V ℝ) (hd : d*d=0) :
    euclideanDirac d * euclideanDirac d =
      d*d.transpose + d.transpose*d := by
  have ht : d.transpose*d.transpose=0 := by
    have h := congrArg Matrix.transpose hd
    simpa [Matrix.transpose_mul] using h
  simp [euclideanDirac, add_mul, mul_add, hd, ht, add_comm]

def signedAdjoint (J d : Matrix V V ℝ) := J*d.transpose*J

theorem signedAdjoint_involution (J d : Matrix V V ℝ)
    (hJs : J.transpose=J) (hJ : J*J=1) :
    signedAdjoint J (signedAdjoint J d) = d := by
  unfold signedAdjoint
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJs]
  calc
    J*(J*(d*J))*J = (J*J)*d*(J*J) := by noncomm_ring
    _ = d := by rw [hJ]; simp

theorem signedAdjoint_nilpotent (J d : Matrix V V ℝ)
    (hJ : J*J=1) (hd : d*d=0) :
    signedAdjoint J d * signedAdjoint J d = 0 := by
  have ht : d.transpose*d.transpose=0 := by
    have h := congrArg Matrix.transpose hd
    simpa [Matrix.transpose_mul] using h
  unfold signedAdjoint
  calc
    J*d.transpose*J*(J*d.transpose*J) =
        J*d.transpose*(J*J)*d.transpose*J := by noncomm_ring
    _ = 0 := by rw [hJ, mul_one, mul_assoc J d.transpose d.transpose, ht]; simp

def signedDirac (J d : Matrix V V ℝ) := d + signedAdjoint J d

theorem signedDirac_selfadjoint (J d : Matrix V V ℝ)
    (hJs : J.transpose=J) (hJ : J*J=1) :
    signedAdjoint J (signedDirac J d) = signedDirac J d := by
  have h := signedAdjoint_involution J d hJs hJ
  unfold signedDirac
  calc
    signedAdjoint J (d + signedAdjoint J d) =
        signedAdjoint J d + signedAdjoint J (signedAdjoint J d) := by
      simp [signedAdjoint, Matrix.transpose_add, mul_add, add_mul]
    _ = d + signedAdjoint J d := by rw [h]; exact add_comm _ _

theorem signedDirac_square (J d : Matrix V V ℝ)
    (hJ : J*J=1) (hd : d*d=0) :
    signedDirac J d * signedDirac J d =
      d*signedAdjoint J d + signedAdjoint J d*d := by
  have ht := signedAdjoint_nilpotent J d hJ hd
  simp [signedDirac, add_mul, mul_add, hd, ht, add_comm]

#print axioms euclideanDirac_symmetric
#print axioms euclideanDirac_square
#print axioms signedAdjoint_involution
#print axioms signedAdjoint_nilpotent
#print axioms signedDirac_selfadjoint
#print axioms signedDirac_square
end EuclideanVR.Research
