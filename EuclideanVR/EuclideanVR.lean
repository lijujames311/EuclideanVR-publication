-- cspell:ignore Liju ORCID Mathlib Finset Fintype Symm Semidef congr funext hcard hdelta hform hquad hsum hterm nlinarith noncomputable nonneg nsmul smul symm
module

/-
Copyright (c) 2026 Liju James (ORCID 0009-0000-2122-305X). All rights reserved.
Released under the GNU Affero General Public License v3.0 or later (AGPL-3.0-or-later).
Official license text: https://www.gnu.org/licenses/agpl-3.0.html
Authors: Liju James
SPDX-License-Identifier: AGPL-3.0-or-later
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Euclidean representations of finite simple graphs

Every finite simple graph with at least one vertex admits a Euclidean
representation whose squared-distance threshold recovers adjacency. The
universal construction uses a positive-definite Gram matrix built from the
adjacency matrix; an eigenvalue-aware scale also yields a unit-norm
representation with an explicit margin.
-/

open Matrix
open scoped MatrixOrder

namespace EuclideanVR

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A positive-definite Gram matrix built from a finite graph's adjacency matrix. -/
public noncomputable def gramMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  1 + (1 / (2 * (Fintype.card V : ℝ))) • G.adjMatrix ℝ

omit [DecidableEq V] in
public theorem adjacency_quadratic_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) :
    -((Fintype.card V : ℝ) * ∑ i, (x i) ^ 2) ≤
      star x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  have hterm (i j : V) :
      -((x i) ^ 2 + (x j) ^ 2) / 2 ≤
        x i * ((G.adjMatrix ℝ) i j * x j) := by
    rw [G.adjMatrix_apply]
    split_ifs <;> nlinarith [sq_nonneg (x i + x j), sq_nonneg (x i), sq_nonneg (x j)]
  have hsum :
      ∑ i, ∑ j, -((x i) ^ 2 + (x j) ^ 2) / 2 =
        -((Fintype.card V : ℝ) * ∑ i, (x i) ^ 2) := by
    simp_rw [show ∀ i j : V,
        -((x i) ^ 2 + (x j) ^ 2) / 2 =
          (-1 / 2) * (x i) ^ 2 + (-1 / 2) * (x j) ^ 2 by intro i j; ring]
    simp [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    calc
      _ = ∑ i, ((Fintype.card V : ℝ) * ((-1 / 2) * (x i) ^ 2) +
          (Fintype.card V : ℝ) * ((-1 / 2) * (x i) ^ 2)) := by
        rw [← Finset.sum_add_distrib]
      _ = ∑ i, -((Fintype.card V : ℝ) * (x i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = -∑ i, (Fintype.card V : ℝ) * (x i) ^ 2 := by
        rw [← Finset.sum_neg_distrib]
  calc
    -((Fintype.card V : ℝ) * ∑ i, (x i) ^ 2) =
        ∑ i, ∑ j, -((x i) ^ 2 + (x j) ^ 2) / 2 := hsum.symm
    _ ≤ ∑ i, ∑ j, x i * ((G.adjMatrix ℝ) i j * x j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = star x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
      simp [dotProduct, mulVec, Finset.mul_sum]

omit [DecidableEq V] in
private theorem adjacency_quadratic_strict_lower_bound (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) (hx : x ≠ 0) :
    -((Fintype.card V : ℝ) * ∑ i, (x i) ^ 2) <
      star x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    apply hx
    funext i
    exact not_not.mp (not_exists.mp h i)
  have hterm (i j : V) :
      -((x i) ^ 2 + (x j) ^ 2) / 2 ≤
        x i * ((G.adjMatrix ℝ) i j * x j) := by
    rw [G.adjMatrix_apply]
    split_ifs <;> nlinarith [sq_nonneg (x i + x j), sq_nonneg (x i), sq_nonneg (x j)]
  have hdiag :
      -((x i₀) ^ 2 + (x i₀) ^ 2) / 2 <
        x i₀ * ((G.adjMatrix ℝ) i₀ i₀ * x i₀) := by
    simp
    nlinarith [sq_pos_of_ne_zero hi₀]
  have hrows (i : V) :
      ∑ j, -((x i) ^ 2 + (x j) ^ 2) / 2 ≤
        ∑ j, x i * ((G.adjMatrix ℝ) i j * x j) :=
    Finset.sum_le_sum fun j _ => hterm i j
  have hrow₀ :
      ∑ j, -((x i₀) ^ 2 + (x j) ^ 2) / 2 <
        ∑ j, x i₀ * ((G.adjMatrix ℝ) i₀ j * x j) := by
    apply Finset.sum_lt_sum
    · intro j hj
      exact hterm i₀ j
    · exact ⟨i₀, Finset.mem_univ _, hdiag⟩
  have hsum_strict :
      ∑ i, ∑ j, -((x i) ^ 2 + (x j) ^ 2) / 2 <
        ∑ i, ∑ j, x i * ((G.adjMatrix ℝ) i j * x j) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact hrows i
    · exact ⟨i₀, Finset.mem_univ _, hrow₀⟩
  have hsum :
      ∑ i, ∑ j, -((x i) ^ 2 + (x j) ^ 2) / 2 =
        -((Fintype.card V : ℝ) * ∑ i, (x i) ^ 2) := by
    simp_rw [show ∀ i j : V,
        -((x i) ^ 2 + (x j) ^ 2) / 2 =
          (-1 / 2) * (x i) ^ 2 + (-1 / 2) * (x j) ^ 2 by intro i j; ring]
    simp [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    calc
      _ = ∑ i, ((Fintype.card V : ℝ) * ((-1 / 2) * (x i) ^ 2) +
          (Fintype.card V : ℝ) * ((-1 / 2) * (x i) ^ 2)) := by
        rw [← Finset.sum_add_distrib]
      _ = ∑ i, -((Fintype.card V : ℝ) * (x i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = -∑ i, (Fintype.card V : ℝ) * (x i) ^ 2 := by
        rw [← Finset.sum_neg_distrib]
  calc
    -((Fintype.card V : ℝ) * ∑ i, (x i) ^ 2) =
        ∑ i, ∑ j, -((x i) ^ 2 + (x j) ^ 2) / 2 := hsum.symm
    _ < ∑ i, ∑ j, x i * ((G.adjMatrix ℝ) i j * x j) := hsum_strict
    _ = star x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
      simp [dotProduct, mulVec, Finset.mul_sum]

public theorem gramMatrix_posDef (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V) : (gramMatrix G).PosDef := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
  have hdelta : 0 < 1 / (2 * (Fintype.card V : ℝ)) := by positivity
  have hdelta_card : 1 / (2 * (Fintype.card V : ℝ)) *
      (Fintype.card V : ℝ) = 1 / 2 := by field_simp
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · have hA := G.isHermitian_adjMatrix ℝ
    rw [Matrix.isHermitian_iff_isSymm]
    simp [gramMatrix, Matrix.IsSymm]
  · intro x hx
    have hs : 0 < ∑ i, (x i) ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra h
        apply hx
        funext i
        exact not_not.mp (not_exists.mp h i)
      exact Finset.sum_pos' (fun i _ => sq_nonneg (x i))
        ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
    have hquad := adjacency_quadratic_lower_bound G x
    have hscaled := mul_le_mul_of_nonneg_left hquad hdelta.le
    have hform :
        star x ⬝ᵥ (gramMatrix G *ᵥ x) =
          ∑ i, (x i) ^ 2 +
            (1 / (2 * (Fintype.card V : ℝ))) *
              (star x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) := by
      change star x ⬝ᵥ
        ((1 + (1 / (2 * (Fintype.card V : ℝ))) • G.adjMatrix ℝ) *ᵥ x) = _
      rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
      simp [dotProduct, star_trivial, pow_two]
    rw [hform]
    nlinarith [hscaled, hdelta_card, hs]

/-- The smallest eigenvalue of the real adjacency matrix, counted with
multiplicity. -/
public noncomputable def smallestAdjacencyEigenvalue (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) : ℝ := by
  classical
  let hA : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix ℝ
  let hV : Nonempty V := Fintype.card_pos_iff.mp hn
  exact (Finset.univ.image hA.eigenvalues).min'
    ⟨hA.eigenvalues (Classical.choice hV),
      Finset.mem_image.mpr ⟨Classical.choice hV, Finset.mem_univ _, rfl⟩⟩

public theorem smallestAdjacencyEigenvalue_le (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) (i : V) :
    smallestAdjacencyEigenvalue G hn ≤ (G.isHermitian_adjMatrix ℝ).eigenvalues i := by
  classical
  unfold smallestAdjacencyEigenvalue
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

omit [DecidableEq V] in
private lemma dotProduct_smul_right (x y : V → ℝ) (c : ℝ) :
    dotProduct x (c • y) = c * dotProduct x y := by
  simp [dotProduct, Pi.smul_apply, Finset.mul_sum, mul_left_comm]

private theorem adjacency_eigenvalue_lower_bound (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) :
    -(Fintype.card V : ℝ) < (G.isHermitian_adjMatrix ℝ).eigenvalues i := by
  classical
  let hA := G.isHermitian_adjMatrix ℝ
  let x : V → ℝ := ⇑(hA.eigenvectorBasis i)
  have hnorm : dotProduct x x = 1 := by
    have hunit : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hinner : inner ℝ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hunit]
      norm_num
    calc
      dotProduct x x = inner ℝ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [x]
      _ = 1 := hinner
  have hmul : G.adjMatrix ℝ *ᵥ x = hA.eigenvalues i • x := by
    simpa [x] using hA.mulVec_eigenvectorBasis i
  have hquad : dotProduct x (G.adjMatrix ℝ *ᵥ x) = hA.eigenvalues i := by
    rw [hmul, dotProduct_smul_right, hnorm]
    ring
  have hsquares : ∑ j, (x j) ^ 2 = 1 := by
    simpa [dotProduct, pow_two] using hnorm
  have hx : x ≠ 0 := by
    intro h
    have hzero : dotProduct x x = 0 := by simp [h]
    rw [hzero] at hnorm
    norm_num at hnorm
  have hbound := adjacency_quadratic_strict_lower_bound G x hx
  have hstar : star x = x := by
    ext j
    simp
  rw [hstar, hquad, hsquares] at hbound
  simpa using hbound

public theorem smallestAdjacencyEigenvalue_gt_neg_card (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    -(Fintype.card V : ℝ) < smallestAdjacencyEigenvalue G hn := by
  classical
  let hA : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix ℝ
  have hmem : smallestAdjacencyEigenvalue G hn ∈ Finset.univ.image hA.eigenvalues := by
    unfold smallestAdjacencyEigenvalue
    exact Finset.min'_mem _ _
  obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp hmem
  rw [← hEq]
  exact adjacency_eigenvalue_lower_bound G i

public theorem smallestAdjacencyEigenvalue_ge_neg_card (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    -(Fintype.card V : ℝ) ≤ smallestAdjacencyEigenvalue G hn := by
  exact le_of_lt (smallestAdjacencyEigenvalue_gt_neg_card G hn)

/-- Use half the reciprocal of the magnitude of the least adjacency eigenvalue
when it is negative; otherwise retain the universal scale. -/
public noncomputable def graphSpecificScale (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) : ℝ :=
  if smallestAdjacencyEigenvalue G hn < 0 then
    1 / (2 * -smallestAdjacencyEigenvalue G hn)
  else 1 / (2 * (Fintype.card V : ℝ))

public theorem graphSpecificScale_ge_conservative (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    1 / (2 * (Fintype.card V : ℝ)) ≤ graphSpecificScale G hn := by
  classical
  let μ := smallestAdjacencyEigenvalue G hn
  by_cases hμ : μ < 0
  · have hden1 : 0 < 2 * (Fintype.card V : ℝ) := by positivity
    have hden2 : 0 < 2 * -μ := mul_pos (by norm_num) (neg_pos.mpr hμ)
    have hμbound := smallestAdjacencyEigenvalue_ge_neg_card G hn
    have hscale : graphSpecificScale G hn = 1 / (2 * -μ) := by
      simp [graphSpecificScale, μ, hμ]
    rw [hscale, div_le_div_iff₀ hden1 hden2]
    dsimp [μ] at hμbound ⊢
    nlinarith
  · have hscale : graphSpecificScale G hn =
        1 / (2 * (Fintype.card V : ℝ)) := by
      simp [graphSpecificScale, μ, hμ]
    rw [hscale]

public theorem graphSpecificScale_pos (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    0 < graphSpecificScale G hn := by
  classical
  unfold graphSpecificScale
  split_ifs with h
  · exact one_div_pos.mpr (mul_pos (by norm_num) (neg_pos.mpr h))
  · positivity

public theorem graphSpecificScale_gt_conservative_of_negative_smallestEigenvalue
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hμneg : smallestAdjacencyEigenvalue G hn < 0) :
    1 / (2 * (Fintype.card V : ℝ)) < graphSpecificScale G hn := by
  classical
  let μ := smallestAdjacencyEigenvalue G hn
  have hden1 : 0 < 2 * (Fintype.card V : ℝ) := by positivity
  have hden2 : 0 < 2 * -μ := mul_pos (by norm_num) (neg_pos.mpr hμneg)
  have hμlower := smallestAdjacencyEigenvalue_gt_neg_card G hn
  have hscale : graphSpecificScale G hn = 1 / (2 * -μ) := by
    simp [graphSpecificScale, μ, hμneg]
  rw [hscale, div_lt_div_iff₀ hden1 hden2]
  dsimp [μ] at hμlower ⊢
  nlinarith

private theorem one_add_smul_posDef_of_min_eigenvalue
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (μ : ℝ)
    (hμ : μ < 0) (hμle : ∀ i, μ ≤ hA.eigenvalues i) :
    (1 + (1 / (2 * -μ)) • A).PosDef := by
  classical
  let c : ℝ := 1 / (2 * -μ)
  let u := hA.eigenvectorUnitary
  let U : Matrix V V ℝ := u
  let D : V → ℝ := fun i => 1 + c * hA.eigenvalues i
  have hc : 0 < c := by
    dsimp [c]
    exact one_div_pos.mpr (mul_pos (by norm_num) (neg_pos.mpr hμ))
  have hcμ : c * μ = -1 / 2 := by
    dsimp [c]
    field_simp [ne_of_lt hμ]
  have hD : (diagonal D).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    have hmul := mul_le_mul_of_nonneg_left (hμle i) hc.le
    dsimp [D]
    nlinarith
  have hU : IsUnit U := by
    rw [isUnit_iff_exists]
    refine ⟨star U, ?_, ?_⟩
    · simp [U]
    · simp [U]
  let φ := Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) u
  have hSpec : A = φ (diagonal hA.eigenvalues) := by
    simpa [φ] using hA.spectral_theorem
  have hdiag : diagonal D = 1 + c • diagonal hA.eigenvalues := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij, smul_eq_mul]
  have hEq : 1 + c • A = U * diagonal D * star U := by
    calc
      1 + c • A = 1 + c • φ (diagonal hA.eigenvalues) := by
        exact congrArg (fun M : Matrix V V ℝ => 1 + c • M) hSpec
      _ = φ (1 + c • diagonal hA.eigenvalues) := by
        rw [map_add, map_smul, map_one]
      _ = U * diagonal D * star U := by
        rw [Unitary.conjStarAlgAut_apply, ← hdiag]
  rw [hEq]
  exact hU.posDef_star_right_conjugate_iff.mpr hD

/-- A unit-diagonal Gram matrix using the graph-specific adjacency scale. -/
public noncomputable def graphSpecificGramMatrix (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) : Matrix V V ℝ :=
  1 + graphSpecificScale G hn • G.adjMatrix ℝ

public theorem graphSpecificGramMatrix_posDef (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    (graphSpecificGramMatrix G hn).PosDef := by
  classical
  let μ := smallestAdjacencyEigenvalue G hn
  by_cases hμ : μ < 0
  · have hscale : graphSpecificScale G hn = 1 / (2 * -μ) := by
      simp [graphSpecificScale, μ, hμ]
    rw [graphSpecificGramMatrix, hscale]
    exact one_add_smul_posDef_of_min_eigenvalue (G.isHermitian_adjMatrix ℝ) μ hμ
      (fun i => smallestAdjacencyEigenvalue_le G hn i)
  · have hbase := gramMatrix_posDef G hn
    simpa [graphSpecificGramMatrix, graphSpecificScale, μ, hμ, gramMatrix] using hbase

private theorem exists_euclidean_points_of_nonneg_gram (K : Matrix V V ℝ)
    (hK : 0 ≤ K) :
    ∃ points : V → EuclideanSpace ℝ V,
      ∀ i j, inner ℝ (points i) (points j) = K i j := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK
  refine ⟨fun i => WithLp.toLp 2 (Bᵀ i), ?_⟩
  intro i j
  rw [inner_matrix_col_col, ← Matrix.star_eq_conjTranspose]
  rw [← hB]

public theorem exists_euclidean_points_with_gram (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V) :
    ∃ points : V → EuclideanSpace ℝ V,
      ∀ i j, inner ℝ (points i) (points j) = gramMatrix G i j := by
  have hK : 0 ≤ gramMatrix G := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact (gramMatrix_posDef G hn).posSemidef
  exact exists_euclidean_points_of_nonneg_gram (gramMatrix G) hK

public theorem exists_euclidean_points_with_graphSpecific_gram (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    ∃ points : V → EuclideanSpace ℝ V,
      ∀ i j, inner ℝ (points i) (points j) = graphSpecificGramMatrix G hn i j := by
  have hK : 0 ≤ graphSpecificGramMatrix G hn := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact (graphSpecificGramMatrix_posDef G hn).posSemidef
  exact exists_euclidean_points_of_nonneg_gram (graphSpecificGramMatrix G hn) hK

public theorem squared_distance_graphSpecific_gram (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) (points : V → EuclideanSpace ℝ V)
    (hpoints : ∀ i j,
      inner ℝ (points i) (points j) = graphSpecificGramMatrix G hn i j) :
    ∀ i j, i ≠ j →
      ‖points i - points j‖ ^ 2 =
        if G.Adj i j then 2 - 2 * graphSpecificScale G hn else 2 := by
  have hdiag (i : V) : ‖points i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hpoints i i]
    simp [graphSpecificGramMatrix]
  have hoffdiag (i j : V) (hij : i ≠ j) :
      graphSpecificGramMatrix G hn i j =
        if G.Adj i j then graphSpecificScale G hn else 0 := by
    simp [graphSpecificGramMatrix, hij]
  intro i j hij
  rw [norm_sub_sq_real, hdiag i, hdiag j, hpoints i j, hoffdiag i j hij]
  by_cases hadj : G.Adj i j <;> simp [hadj] <;> ring

/-- In the graph-specific Gram realization, adjacency is detected by the
midpoint of the edge and non-edge squared distances. -/
public theorem squared_distance_graphSpecific_threshold_iff_adj (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) (points : V → EuclideanSpace ℝ V)
    (hpoints : ∀ i j,
      inner ℝ (points i) (points j) = graphSpecificGramMatrix G hn i j) :
    ∀ i j, i ≠ j →
      (G.Adj i j ↔
        ‖points i - points j‖ ^ 2 < 2 - graphSpecificScale G hn) := by
  have hdelta : 0 < graphSpecificScale G hn := graphSpecificScale_pos G hn
  have hdiag (i : V) : ‖points i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hpoints i i]
    simp [graphSpecificGramMatrix]
  have hoffdiag (i j : V) (hij : i ≠ j) :
      graphSpecificGramMatrix G hn i j =
        if G.Adj i j then graphSpecificScale G hn else 0 := by
    simp [graphSpecificGramMatrix, hij]
  intro i j hij
  rw [norm_sub_sq_real, hdiag i, hdiag j, hpoints i j, hoffdiag i j hij]
  by_cases hadj : G.Adj i j <;> simp [hadj] <;> nlinarith [hdelta]

/-- In the Gram realization, adjacency is equivalent to being below this
squared-distance threshold. -/
public theorem squared_distance_threshold_iff_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V) (points : V → EuclideanSpace ℝ V)
    (hpoints : ∀ i j, inner ℝ (points i) (points j) = gramMatrix G i j) :
    ∀ i j, i ≠ j →
      (G.Adj i j ↔
        ‖points i - points j‖ ^ 2 < 2 - 1 / (2 * (Fintype.card V : ℝ))) := by
  have hdelta : 0 < (Fintype.card V : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by positivity
  have hdiag (i : V) : ‖points i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hpoints i i]
    simp [gramMatrix]
  have hoffdiag (i j : V) (hij : i ≠ j) :
      gramMatrix G i j =
        if G.Adj i j then 1 / (2 * (Fintype.card V : ℝ)) else 0 := by
    simp [gramMatrix, hij]
  intro i j hij
  rw [norm_sub_sq_real, hdiag i, hdiag j, hpoints i j, hoffdiag i j hij]
  by_cases hadj : G.Adj i j <;> simp [hadj] <;> nlinarith [hdelta]

/-- For the construction's fixed edge and non-edge squared distances, the
midpoint threshold uniquely maximizes the minimum separation margin. -/
public theorem squared_distance_threshold_max_margin (n : ℕ) (hn : 0 < n) :
    let edgeSquaredDistance : ℝ := 2 - 1 / (n : ℝ)
    let nonedgeSquaredDistance : ℝ := 2
    let threshold : ℝ := 2 - 1 / (2 * (n : ℝ))
    let margin : ℝ := 1 / (2 * (n : ℝ))
    min (threshold - edgeSquaredDistance) (nonedgeSquaredDistance - threshold) = margin ∧
      (∀ t : ℝ, min (t - edgeSquaredDistance) (nonedgeSquaredDistance - t) ≤ margin) ∧
      ∀ t : ℝ,
        min (t - edgeSquaredDistance) (nonedgeSquaredDistance - t) = margin →
          t = threshold := by
  dsimp
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have h2nR : 2 * (n : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hnR
  have hmargin_edge :
      (2 - 1 / (2 * (n : ℝ))) - (2 - 1 / (n : ℝ)) =
        1 / (2 * (n : ℝ)) := by
    field_simp [hnR, h2nR]
    ring
  have hmargin_nonedge :
      2 - (2 - 1 / (2 * (n : ℝ))) = 1 / (2 * (n : ℝ)) := by
    ring
  have hdenom :
      1 / (n : ℝ) = 2 * (1 / (2 * (n : ℝ))) := by
    field_simp [hnR, h2nR]
  constructor
  · rw [hmargin_edge, hmargin_nonedge, min_self]
  constructor
  · intro t
    have hsum : (t - (2 - 1 / (n : ℝ))) + (2 - t) = 1 / (n : ℝ) := by ring
    rcases le_total (t - (2 - 1 / (n : ℝ))) (2 - t) with h | h
    · rw [min_eq_left h]
      nlinarith [hsum, hdenom]
    · rw [min_eq_right h]
      nlinarith [hsum, hdenom]
  · intro t ht
    have hsum : (t - (2 - 1 / (n : ℝ))) + (2 - t) = 1 / (n : ℝ) := by ring
    have hleft : 1 / (2 * (n : ℝ)) ≤ t - (2 - 1 / (n : ℝ)) := by
      rw [← ht]
      exact min_le_left _ _
    have hright : 1 / (2 * (n : ℝ)) ≤ 2 - t := by
      rw [← ht]
      exact min_le_right _ _
    nlinarith [hsum, hdenom]

/-- The spectral scale gives the largest possible threshold margin for its
prescribed edge and non-edge squared distances. -/
public theorem graphSpecific_squared_distance_threshold_max_margin (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    let c := graphSpecificScale G hn
    min ((2 - c) - (2 - 2 * c)) (2 - (2 - c)) = c ∧
      (∀ t : ℝ, min (t - (2 - 2 * c)) (2 - t) ≤ c) ∧
      ∀ t : ℝ, min (t - (2 - 2 * c)) (2 - t) = c → t = 2 - c := by
  dsimp
  have hc : 0 < graphSpecificScale G hn := graphSpecificScale_pos G hn
  constructor
  · rw [show (2 - graphSpecificScale G hn) - (2 - 2 * graphSpecificScale G hn) =
        graphSpecificScale G hn by ring,
      show 2 - (2 - graphSpecificScale G hn) = graphSpecificScale G hn by ring,
      min_self]
  constructor
  · intro t
    have hsum : (t - (2 - 2 * graphSpecificScale G hn)) + (2 - t) =
        2 * graphSpecificScale G hn := by ring
    rcases le_total (t - (2 - 2 * graphSpecificScale G hn)) (2 - t) with h | h
    · rw [min_eq_left h]
      nlinarith [hsum]
    · rw [min_eq_right h]
      nlinarith [hsum]
  · intro t ht
    have hsum : (t - (2 - 2 * graphSpecificScale G hn)) + (2 - t) =
        2 * graphSpecificScale G hn := by ring
    have hleft : graphSpecificScale G hn ≤ t - (2 - 2 * graphSpecificScale G hn) := by
      calc
        graphSpecificScale G hn =
            min (t - (2 - 2 * graphSpecificScale G hn)) (2 - t) := ht.symm
        _ ≤ t - (2 - 2 * graphSpecificScale G hn) := min_le_left _ _
    have hright : graphSpecificScale G hn ≤ 2 - t := by
      calc
        graphSpecificScale G hn =
            min (t - (2 - 2 * graphSpecificScale G hn)) (2 - t) := ht.symm
        _ ≤ 2 - t := min_le_right _ _
    nlinarith [hsum]

/-- A unit-norm representation of the path on three vertices has margin `1`,
exceeding the Gram construction's margin `1/6` at `n = 3`. -/
public theorem unit_norm_path_three_margin_counterexample :
    ∃ (p0 p1 p2 : EuclideanSpace ℝ (Fin 2)),
      ‖p0‖ = 1 ∧ ‖p1‖ = 1 ∧ ‖p2‖ = 1 ∧
      ‖p0 - p1‖ ^ 2 = 2 ∧ ‖p1 - p2‖ ^ 2 = 2 ∧ ‖p0 - p2‖ ^ 2 = 4 ∧
      min (min (3 - ‖p0 - p1‖ ^ 2) (3 - ‖p1 - p2‖ ^ 2))
          (‖p0 - p2‖ ^ 2 - 3) = 1 ∧
      (1 / 6 : ℝ) <
        min (min (3 - ‖p0 - p1‖ ^ 2) (3 - ‖p1 - p2‖ ^ 2))
          (‖p0 - p2‖ ^ 2 - 3) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hnorm0 : ‖e0‖ = 1 := by simp [e0]
  have hnorm1 : ‖e1‖ = 1 := by simp [e1]
  have hdist01 : ‖e0 - e1‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real]
    simp [e0, e1, EuclideanSpace.inner_single_left]
    norm_num
  have hdist12 : ‖e1 - (-e0)‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real]
    simp [e0, e1, EuclideanSpace.inner_single_left]
    norm_num
  have hdist02 : ‖e0 - (-e0)‖ ^ 2 = 4 := by
    rw [norm_sub_sq_real]
    simp [e0]
    norm_num
  refine ⟨e0, e1, -e0, hnorm0, hnorm1, ?_, hdist01, hdist12, hdist02, ?_, ?_⟩
  · simpa only [norm_neg] using hnorm0
  · rw [hdist01, hdist12, hdist02]
    norm_num
  · rw [hdist01, hdist12, hdist02]
    norm_num

/-- Every finite nonempty simple graph has a Euclidean representation whose
squared-distance threshold exactly detects adjacency. -/
public theorem exists_euclidean_points_with_threshold (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    ∃ points : V → EuclideanSpace ℝ V,
      (∀ i j, inner ℝ (points i) (points j) = gramMatrix G i j) ∧
      ∀ i j, i ≠ j →
        (G.Adj i j ↔
          ‖points i - points j‖ ^ 2 < 2 - 1 / (2 * (Fintype.card V : ℝ))) := by
  obtain ⟨points, hpoints⟩ := exists_euclidean_points_with_gram G hn
  exact ⟨points, hpoints, squared_distance_threshold_iff_adj G hn points hpoints⟩

public theorem exists_euclidean_points_with_graphSpecific_threshold (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    ∃ points : V → EuclideanSpace ℝ V,
      (∀ i, ‖points i‖ = 1) ∧
      (∀ i j, i ≠ j →
        ‖points i - points j‖ ^ 2 =
          if G.Adj i j then 2 - 2 * graphSpecificScale G hn else 2) ∧
      ∀ i j, i ≠ j →
        (G.Adj i j ↔
          ‖points i - points j‖ ^ 2 < 2 - graphSpecificScale G hn) := by
  obtain ⟨points, hpoints⟩ := exists_euclidean_points_with_graphSpecific_gram G hn
  have hnorm (i : V) : ‖points i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hpoints i i]
    simp [graphSpecificGramMatrix]
  have hunit (i : V) : ‖points i‖ = 1 := by
    nlinarith [hnorm i, norm_nonneg (points i)]
  exact ⟨points, hunit, squared_distance_graphSpecific_gram G hn points hpoints,
    squared_distance_graphSpecific_threshold_iff_adj G hn points hpoints⟩

end EuclideanVR
