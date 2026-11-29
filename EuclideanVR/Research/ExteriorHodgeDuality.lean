/-
Research attribution: Liju James, ORCID 0009-0000-2122-305X
Jameson Machining Inc.
SPDX-License-Identifier: AGPL-3.0-or-later
Oriented orthonormal exterior coordinates and compatible Laplacian duality.
-/
import Research.HodgeEnergy

open scoped BigOperators
open Matrix
namespace EuclideanVR.Research

abbrev ExteriorIndex (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

def exteriorInversions {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  ∑ i ∈ s, ∑ j ∈ sᶜ, if j < i then 1 else 0

def exteriorSign {n : ℕ} (s : Finset (Fin n)) : ℝ :=
  (-1)^exteriorInversions s

theorem exterior_sign_square {n : ℕ} (s : Finset (Fin n)) :
    exteriorSign s ^ 2 = 1 := by
  rw [exteriorSign, pow_two, ← mul_pow]
  norm_num

theorem exterior_inversions_complement {n : ℕ} (s : Finset (Fin n)) :
    exteriorInversions s + exteriorInversions sᶜ = s.card * sᶜ.card := by
  classical
  unfold exteriorInversions
  rw [compl_compl]
  have hswap :
      (∑ j ∈ sᶜ, ∑ i ∈ s, if i < j then (1 : ℕ) else 0) =
        ∑ i ∈ s, ∑ j ∈ sᶜ, if i < j then (1 : ℕ) else 0 :=
    Finset.sum_comm
  rw [hswap]
  simp only [← Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ sᶜ, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hne : i ≠ j := by
        intro he
        subst j
        exact (Finset.mem_compl.mp hj) hi
      by_cases h : j < i
      · simp [h, not_lt_of_ge (le_of_lt h)]
      · have hij : i < j := lt_of_le_of_ne (le_of_not_gt h) hne
        simp [h,hij]
    _ = _ := by simp [Nat.mul_comm]

theorem exterior_sign_complement {n : ℕ} (s : Finset (Fin n)) :
    exteriorSign s * exteriorSign sᶜ =
      (-1 : ℝ)^(s.card*(n-s.card)) := by
  rw [exteriorSign, exteriorSign, ← pow_add, exterior_inversions_complement,
    Finset.card_compl, Fintype.card_fin]

def exteriorDegreeComplement (n k : ℕ) (hk : k ≤ n) :
    ExteriorIndex n k ≃ ExteriorIndex n (n-k) where
  toFun s := ⟨s.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.property]⟩
  invFun s := ⟨s.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.property]; omega⟩
  left_inv s := Subtype.ext (by change (s.valᶜ)ᶜ = s.val; simp)
  right_inv s := Subtype.ext (by change (s.valᶜ)ᶜ = s.val; simp)

def signedCoordinateDual {I K : Type*} (e : I ≃ K) (s : I → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) : (I → ℝ) ≃ₗ[ℝ] (K → ℝ) where
  toFun x j := s (e.symm j) * x (e.symm j)
  invFun y i := s i * y (e i)
  left_inv x := by
    funext i
    change s i * (s (e.symm (e i)) * x (e.symm (e i))) = x i
    rw [e.symm_apply_apply, ← mul_assoc, ← pow_two, hs, one_mul]
  right_inv y := by
    funext j
    change s (e.symm j) * (s (e.symm j) * y (e (e.symm j))) = y j
    rw [e.apply_symm_apply, ← mul_assoc, ← pow_two, hs, one_mul]
  map_add' x y := by
    funext j
    change s (e.symm j) * (x (e.symm j) + y (e.symm j)) =
      s (e.symm j)*x (e.symm j) + s (e.symm j)*y (e.symm j)
    ring
  map_smul' r x := by
    funext j
    change s (e.symm j) * (r * x (e.symm j)) =
      r * (s (e.symm j)*x (e.symm j))
    ring

theorem signed_coordinate_dual_pair {I K : Type*} [Fintype I] [Fintype K]
    (e : I ≃ K) (s : I → ℝ) (hs : ∀ i, s i ^ 2 = 1) (x y : I → ℝ) :
    (∑ j, signedCoordinateDual e s hs x j * signedCoordinateDual e s hs y j) =
      ∑ i, x i*y i := by
  classical
  change (∑ j, (s (e.symm j)*x (e.symm j))*(s (e.symm j)*y (e.symm j))) = _
  calc
    _ = ∑ i, (s i*x i)*(s i*y i) :=
      Equiv.sum_comp e.symm (fun i => (s i*x i)*(s i*y i))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = s i^2*(x i*y i) := by ring
        _ = _ := by rw [hs, one_mul]

def exteriorDegreeStar (n k : ℕ) (hk : k ≤ n) :
    (ExteriorIndex n k → ℝ) ≃ₗ[ℝ] (ExteriorIndex n (n-k) → ℝ) :=
  signedCoordinateDual (exteriorDegreeComplement n k hk)
    (fun s => exteriorSign s.val) (fun s => exterior_sign_square s.val)

theorem exterior_degree_star_pair (n k : ℕ) (hk : k ≤ n)
    (x y : ExteriorIndex n k → ℝ) :
    (∑ j, exteriorDegreeStar n k hk x j * exteriorDegreeStar n k hk y j) =
      ∑ i, x i*y i := by
  exact signed_coordinate_dual_pair (exteriorDegreeComplement n k hk)
    (fun s => exteriorSign s.val) (fun s => exterior_sign_square s.val) x y

def exteriorStarAll {n : ℕ} (x : Finset (Fin n) → ℝ) (s : Finset (Fin n)) : ℝ :=
  exteriorSign sᶜ * x sᶜ

theorem exterior_star_double {n : ℕ} (x : Finset (Fin n) → ℝ) (s : Finset (Fin n)) :
    exteriorStarAll (exteriorStarAll x) s = (-1 : ℝ)^(s.card*(n-s.card))*x s := by
  unfold exteriorStarAll
  rw [compl_compl, ← mul_assoc, mul_comm (exteriorSign sᶜ) (exteriorSign s),
    exterior_sign_complement]

section Laplacian
variable {L M R Ld Md Rd : Type*}
variable [Fintype L] [Fintype M] [Fintype R] [Fintype Ld] [Fintype Md] [Fintype Rd]

theorem dual_laplacian_intertwining
    (A : Matrix M L ℝ) (B : Matrix R M ℝ)
    (Ad : Matrix Md Rd ℝ) (Bd : Matrix Ld Md ℝ)
    (U : Matrix Md M ℝ) (V : Matrix Ld L ℝ) (W : Matrix Rd R ℝ)
    (h1 : U*A = Bd.transpose*V) (h2 : V*A.transpose = Bd*U)
    (h3 : U*B.transpose = Ad*W) (h4 : W*B = Ad.transpose*U) :
    U*(A*A.transpose+B.transpose*B) = (Ad*Ad.transpose+Bd.transpose*Bd)*U := by
  have ha : U*(A*A.transpose) = (Bd.transpose*Bd)*U := by
    calc
      _ = (U*A)*A.transpose := (Matrix.mul_assoc _ _ _).symm
      _ = (Bd.transpose*V)*A.transpose := by rw [h1]
      _ = Bd.transpose*(V*A.transpose) := Matrix.mul_assoc _ _ _
      _ = Bd.transpose*(Bd*U) := by rw [h2]
      _ = _ := (Matrix.mul_assoc _ _ _).symm
  have hb : U*(B.transpose*B) = (Ad*Ad.transpose)*U := by
    calc
      _ = (U*B.transpose)*B := (Matrix.mul_assoc _ _ _).symm
      _ = (Ad*W)*B := by rw [h3]
      _ = Ad*(W*B) := Matrix.mul_assoc _ _ _
      _ = Ad*(Ad.transpose*U) := by rw [h4]
      _ = _ := (Matrix.mul_assoc _ _ _).symm
  rw [Matrix.mul_add, ha, hb, Matrix.add_mul, add_comm]
end Laplacian

theorem dual_eigenvector_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (U : E ≃ₗ[ℝ] F)
    (L : E →ₗ[ℝ] E) (M : F →ₗ[ℝ] F)
    (h : ∀ x, U (L x) = M (U x)) (lam : ℝ) (x : E) :
    L x = lam • x ↔ M (U x) = lam • U x := by
  constructor
  · intro hx
    rw [← h x, hx, map_smul]
  · intro hx
    apply U.injective
    rw [h x, map_smul]
    exact hx

theorem dual_harmonic_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (U : E ≃ₗ[ℝ] F)
    (L : E →ₗ[ℝ] E) (M : F →ₗ[ℝ] F)
    (h : ∀ x, U (L x) = M (U x)) (x : E) :
    L x = 0 ↔ M (U x) = 0 := by
  simpa using dual_eigenvector_iff U L M h 0 x

#print axioms exterior_sign_square
#print axioms exterior_inversions_complement
#print axioms exterior_sign_complement
#print axioms exteriorDegreeComplement
#print axioms signedCoordinateDual
#print axioms signed_coordinate_dual_pair
#print axioms exteriorDegreeStar
#print axioms exterior_degree_star_pair
#print axioms exterior_star_double
#print axioms dual_laplacian_intertwining
#print axioms dual_eigenvector_iff
#print axioms dual_harmonic_iff
end EuclideanVR.Research
