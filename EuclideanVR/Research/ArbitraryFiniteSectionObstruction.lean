/-
Copyright (c) 2026 Liju James (ORCID 0009-0000-2122-305X).
Released under the GNU Affero General Public License v3.0 or later (AGPL-3.0-or-later).
Official license text: https://www.gnu.org/licenses/agpl-3.0.html
Authors: Liju James
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Compactness.Compact

open Complex Real Filter Topology BigOperators

noncomputable section

namespace ExactFalsification

/-- Parameter used in the Cayley transform for Proposition 6.3. -/
def aParam : ℝ := 3 / 2

lemma aParam_pos : 0 < aParam := by norm_num [aParam]

/-- Cayley image `z(q) = (q + a) / (q - a)`. -/
def cayleyZ (q : ℂ) : ℂ :=
  (q + (aParam : ℂ)) / (q - (aParam : ℂ))

/-- Spectral weight `A(q) = a / (a² - q²)`. -/
def weightA (q : ℂ) : ℂ :=
  (aParam : ℂ) / ((aParam : ℂ) ^ 2 - q ^ 2)

/-- Upper roots: the first `N` imaginary roots and a pair at height `N + 1`. -/
def prop63UpperRoots (N : ℕ) (δ : ℝ) : List ℂ :=
  (List.range N).map (fun j => I * ((j + 1 : ℕ) : ℂ)) ++
    [ (δ : ℂ) + I * ((N + 1 : ℕ) : ℂ),
      -(δ : ℂ) + I * ((N + 1 : ℕ) : ℂ) ]

/-- Even polynomial with the on-axis roots and the perturbed off-axis pair. -/
def prop63PolynomialReal (N : ℕ) (δ : ℝ) : Polynomial ℝ :=
  Finset.prod (Finset.range N) (fun j =>
      Polynomial.X ^ 2 + Polynomial.C (((j + 1 : ℕ) : ℝ) ^ 2)) *
    (((Polynomial.X - Polynomial.C δ) ^ 2 +
          Polynomial.C (((N + 1 : ℕ) : ℝ) ^ 2)) *
      ((Polynomial.X + Polynomial.C δ) ^ 2 +
          Polynomial.C (((N + 1 : ℕ) : ℝ) ^ 2)))

def prop63Polynomial (N : ℕ) (δ : ℝ) : Polynomial ℂ :=
  Finset.prod (Finset.range N) (fun j =>
      Polynomial.X ^ 2 + Polynomial.C (((j + 1 : ℕ) ^ 2 : ℕ) : ℂ)) *
    (((Polynomial.X - Polynomial.C (δ : ℂ)) ^ 2 +
          Polynomial.C (((N + 1 : ℕ) ^ 2 : ℕ) : ℂ)) *
      ((Polynomial.X + Polynomial.C (δ : ℂ)) ^ 2 +
          Polynomial.C (((N + 1 : ℕ) ^ 2 : ℕ) : ℂ)))

lemma prop63Polynomial_eq_map_real (N : ℕ) (δ : ℝ) :
    prop63Polynomial N δ =
      (prop63PolynomialReal N δ).map (algebraMap ℝ ℂ) := by
  simp [prop63Polynomial, prop63PolynomialReal, Polynomial.map_prod,
    Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]

lemma prop63Polynomial_coeff_real (N : ℕ) (δ : ℝ) (n : ℕ) :
    ∃ r : ℝ, (prop63Polynomial N δ).coeff n = (r : ℂ) := by
  refine ⟨(prop63PolynomialReal N δ).coeff n, ?_⟩
  rw [prop63Polynomial_eq_map_real, Polynomial.coeff_map]
  rfl

/-- The witness polynomial in the manuscript variable `s`, with
`q = s - 1/2`. -/
def prop63Poly (N : ℕ) (δ : ℝ) : Polynomial ℝ :=
  (prop63PolynomialReal N δ).comp
    (Polynomial.X - Polynomial.C (1 / 2 : ℝ))

lemma prop63Polynomial_reflection (N : ℕ) (δ : ℝ) (s : ℂ) :
    (prop63Polynomial N δ).eval (-s) =
      (prop63Polynomial N δ).eval s := by
  simp only [prop63Polynomial, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    ring
  · ring

lemma prop63Poly_reflection (N : ℕ) (δ : ℝ) (s : ℂ) :
    Polynomial.aeval (1 - s) (prop63Poly N δ) =
      Polynomial.aeval s (prop63Poly N δ) := by
  have heval (z : ℂ) :
      Polynomial.aeval z (prop63PolynomialReal N δ) =
        (prop63Polynomial N δ).eval z := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      ← prop63Polynomial_eq_map_real]
  rw [prop63Poly, Polynomial.aeval_comp, Polynomial.aeval_comp]
  have hleft :
      Polynomial.aeval (1 - s) (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) =
        -(s - (1 / 2 : ℂ)) := by
    calc
      _ = (1 - s) - (1 / 2 : ℂ) := by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        norm_num
      _ = -(s - (1 / 2 : ℂ)) := by ring
  have hright :
      Polynomial.aeval s (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) =
        s - (1 / 2 : ℂ) := by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    norm_num
  rw [hleft, hright, heval, heval]
  exact prop63Polynomial_reflection N δ (s - (1 / 2 : ℂ))

lemma prop63Polynomial_root_pos (N : ℕ) (δ : ℝ) :
    Polynomial.IsRoot (prop63Polynomial N δ)
      ((δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)) := by
  rw [Polynomial.IsRoot]
  have hroot :
      (((δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)) - (δ : ℂ)) ^ 2 +
          (((N + 1 : ℕ) : ℂ) ^ 2) = 0 := by
    have hsub :
        ((δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)) - (δ : ℂ) =
          I * ((N + 1 : ℕ) : ℂ) := by ring
    rw [hsub, mul_pow, Complex.I_sq]
    push_cast
    ring
  have hroot' :
      (((δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)) - (δ : ℂ)) ^ 2 +
          (((N + 1 : ℕ) ^ 2 : ℕ) : ℂ) = 0 := by
    simpa [Nat.cast_pow] using hroot
  simp only [prop63Polynomial, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [hroot']
  ring

lemma prop63Polynomial_root_neg (N : ℕ) (δ : ℝ) :
    Polynomial.IsRoot (prop63Polynomial N δ)
      (-(δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)) := by
  rw [Polynomial.IsRoot]
  have hroot :
      ((-(δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)) + (δ : ℂ)) ^ 2 +
          (((N + 1 : ℕ) : ℂ) ^ 2) = 0 := by
    have hadd :
        (-(δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)) + (δ : ℂ) =
          I * ((N + 1 : ℕ) : ℂ) := by ring
    rw [hadd, mul_pow, Complex.I_sq]
    push_cast
    ring
  have hroot' :
      ((-(δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)) + (δ : ℂ)) ^ 2 +
          (((N + 1 : ℕ) ^ 2 : ℕ) : ℂ) = 0 := by
    simpa [Nat.cast_pow] using hroot
  simp only [prop63Polynomial, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [hroot']
  ring

lemma prop63Polynomial_root_axis (N j : ℕ) (δ : ℝ) (hj : j < N) :
    Polynomial.IsRoot (prop63Polynomial N δ)
      (I * ((j + 1 : ℕ) : ℂ)) := by
  rw [Polynomial.IsRoot]
  have hfactor :
      (I * ((j + 1 : ℕ) : ℂ)) ^ 2 +
          (((j + 1 : ℕ) ^ 2 : ℕ) : ℂ) = 0 := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  simp only [prop63Polynomial, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  apply mul_eq_zero_of_left
  apply Finset.prod_eq_zero_iff.mpr
  exact ⟨j, Finset.mem_range.mpr hj, hfactor⟩

lemma prop63UpperRoots_are_roots (N : ℕ) (δ : ℝ) (q : ℂ)
    (hq : q ∈ prop63UpperRoots N δ) :
    Polynomial.IsRoot (prop63Polynomial N δ) q := by
  simp only [prop63UpperRoots, List.mem_append] at hq
  rcases hq with hbase | hpair
  · rcases List.mem_map.mp hbase with ⟨j, hj, hq⟩
    subst q
    exact prop63Polynomial_root_axis N j δ (List.mem_range.mp hj)
  · simp only [List.mem_cons] at hpair
    rcases hpair with hq | hq | hq
    · subst q
      exact prop63Polynomial_root_pos N δ
    · subst q
      exact prop63Polynomial_root_neg N δ
    · contradiction

lemma prop63Poly_upper_root (N : ℕ) (δ : ℝ) (q : ℂ)
    (hq : q ∈ prop63UpperRoots N δ) :
    Polynomial.aeval ((1 / 2 : ℂ) + q) (prop63Poly N δ) = 0 ∧
      Polynomial.aeval ((1 / 2 : ℂ) + starRingEnd ℂ q)
        (prop63Poly N δ) = 0 := by
  have hqroot : Polynomial.IsRoot (prop63Polynomial N δ) q :=
    prop63UpperRoots_are_roots N δ q hq
  change (prop63Polynomial N δ).eval q = 0 at hqroot
  have hreal :
      Polynomial.aeval q (prop63PolynomialReal N δ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      ← prop63Polynomial_eq_map_real]
    exact hqroot
  have hreal_conj :
      Polynomial.aeval (starRingEnd ℂ q) (prop63PolynomialReal N δ) = 0 := by
    rw [Polynomial.aeval_conj, hreal]
    simp
  constructor
  · rw [prop63Poly, Polynomial.aeval_comp]
    have hshift :
        Polynomial.aeval ((1 / 2 : ℂ) + q)
            (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) = q := by
      simp
    rw [hshift]
    exact hreal
  · rw [prop63Poly, Polynomial.aeval_comp]
    have hshift :
        Polynomial.aeval ((1 / 2 : ℂ) + starRingEnd ℂ q)
            (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) =
          starRingEnd ℂ q := by
      simp
    rw [hshift]
    exact hreal_conj

/-- Real reflected moment `C_k(δ) = ∑q 2 Re(A(q) z(q)^k)`. -/
def momentC (N : ℕ) (δ : ℝ) (k : ℤ) : ℝ :=
  ((prop63UpperRoots N δ).map fun q => 2 * (weightA q * (cayleyZ q) ^ k).re).sum

/-- Toeplitz quadratic form associated with the reflected moments. -/
def toeplitzQuad (N : ℕ) (δ : ℝ) (x : Fin N → ℂ) : ℂ :=
  ∑ i : Fin N, ∑ j : Fin N,
    starRingEnd ℂ (x i) * (momentC N δ ((j : ℤ) - (i : ℤ)) : ℂ) * x j

/-- Quadratic-form contribution of one root. -/
def singleRootQuad (N : ℕ) (q : ℂ) (x : Fin N → ℂ) : ℂ :=
  ∑ i : Fin N, ∑ j : Fin N,
    starRingEnd ℂ (x i) *
      ((2 * (weightA q * (cayleyZ q) ^ ((j : ℤ) - (i : ℤ))).re : ℝ) : ℂ) *
        x j

/-- Same finite section, with the finite root sum left outside. -/
def rootwiseQuad (N : ℕ) (δ : ℝ) (x : Fin N → ℂ) : ℂ :=
  ((prop63UpperRoots N δ).map fun q => singleRootQuad N q x).sum

lemma list_roots_matrix_identity (N : ℕ) (roots : List ℂ) (x : Fin N → ℂ) :
    (∑ i : Fin N, ∑ j : Fin N,
      starRingEnd ℂ (x i) *
        ((roots.map fun q => 2 * (weightA q *
          (cayleyZ q) ^ ((j : ℤ) - (i : ℤ))).re).sum : ℂ) * x j) =
      (roots.map fun q => ∑ i : Fin N, ∑ j : Fin N,
        starRingEnd ℂ (x i) *
          ((2 * (weightA q * (cayleyZ q) ^ ((j : ℤ) - (i : ℤ))).re : ℝ) : ℂ) *
            x j).sum := by
  induction roots with
  | nil => simp [List.sum]
  | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, Complex.ofReal_add,
        mul_add, add_mul, Finset.sum_add_distrib]
      rw [ih]

lemma re_list_sum (l : List ℂ) :
    l.sum.re = (l.map Complex.re).sum := by
  induction l with
  | nil => simp
  | cons z l ih => simp [List.sum_cons, Complex.add_re, ih]

lemma toeplitzQuad_eq_rootwiseQuad (N : ℕ) (δ : ℝ) (x : Fin N → ℂ) :
    toeplitzQuad N δ x = rootwiseQuad N δ x := by
  classical
  unfold toeplitzQuad rootwiseQuad momentC singleRootQuad
  exact list_roots_matrix_identity N (prop63UpperRoots N δ) x

lemma toeplitzQuad_real_smul (N : ℕ) (δ r : ℝ) (x : Fin N → ℂ) :
    toeplitzQuad N δ (fun i => (r : ℂ) * x i) =
      (r ^ 2 : ℝ) * toeplitzQuad N δ x := by
  unfold toeplitzQuad
  simp_rw [map_mul, Complex.conj_ofReal]
  calc
    (∑ i : Fin N, ∑ j : Fin N,
      ((r : ℂ) * starRingEnd ℂ (x i)) *
        (momentC N δ ((j : ℤ) - (i : ℤ)) : ℂ) * ((r : ℂ) * x j)) =
      ∑ i : Fin N, ∑ j : Fin N,
        ((r ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (x i) *
            (momentC N δ ((j : ℤ) - (i : ℤ)) : ℂ) * x j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
    _ = ((r ^ 2 : ℝ) : ℂ) *
        ∑ i : Fin N, ∑ j : Fin N,
          starRingEnd ℂ (x i) *
            (momentC N δ ((j : ℤ) - (i : ℤ)) : ℂ) * x j := by
        calc
          _ = ∑ i : Fin N, ((r ^ 2 : ℝ) : ℂ) *
              ∑ j : Fin N, starRingEnd ℂ (x i) *
                (momentC N δ ((j : ℤ) - (i : ℤ)) : ℂ) * x j := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.mul_sum]
          _ = _ := by rw [← Finset.mul_sum]

/-- If `|Re q| ≤ 1/2`, neither Cayley denominator vanishes. -/
lemma denom_ne_zero_of_abs_re_le {q : ℂ} (hq : |q.re| ≤ 1 / 2) :
    q - (aParam : ℂ) ≠ 0 ∧ (aParam : ℂ) ^ 2 - q ^ 2 ≠ 0 := by
  have h1 : q - (aParam : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp only [sub_re, ofReal_re, zero_re, sub_eq_zero, aParam] at hre
    linarith [abs_le.mp hq]
  have h2 : q + (aParam : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp only [add_re, ofReal_re, zero_re, aParam] at hre
    linarith [abs_le.mp hq]
  refine ⟨h1, ?_⟩
  have hfac : (aParam : ℂ) ^ 2 - q ^ 2 =
      -((q - (aParam : ℂ)) * (q + (aParam : ℂ))) := by ring
  rw [hfac]
  exact neg_ne_zero.mpr (mul_ne_zero h1 h2)

/-- A root moment depends continuously on a root that stays off the real axis. -/
lemma continuous_root_moment (q : ℝ → ℂ) (hq : Continuous q)
    (him : ∀ t, (q t).im ≠ 0) (k : ℤ) :
    Continuous (fun t => 2 * (weightA (q t) * (cayleyZ (q t)) ^ k).re) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hqa : q t - (aParam : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    exact (him t) (by simpa using this)
  have hqplus : q t + (aParam : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    exact (him t) (by simpa using this)
  have hden : (aParam : ℂ) ^ 2 - (q t) ^ 2 ≠ 0 := by
    have hfactor :
        (aParam : ℂ) ^ 2 - (q t) ^ 2 =
          -((q t - (aParam : ℂ)) * (q t + (aParam : ℂ))) := by ring
    rw [hfactor]
    exact neg_ne_zero.mpr (mul_ne_zero hqa hqplus)
  have hz : cayleyZ (q t) ≠ 0 := by
    unfold cayleyZ
    exact div_ne_zero hqplus hqa
  have hq_at : ContinuousAt q t := hq.continuousAt
  have hden_cont : ContinuousAt (fun s => (aParam : ℂ) ^ 2 - (q s) ^ 2) t := by
    fun_prop
  have hweight : ContinuousAt (fun s => weightA (q s)) t := by
    unfold weightA
    exact continuousAt_const.div hden_cont hden
  have hz_cont : ContinuousAt (fun s => cayleyZ (q s)) t := by
    unfold cayleyZ
    exact (hq_at.add continuousAt_const).div
      (hq_at.sub continuousAt_const) hqa
  have hzpow : ContinuousAt (fun s => cayleyZ (q s) ^ k) t :=
    hz_cont.zpow₀ k (Or.inl hz)
  have hprod : ContinuousAt (fun s => weightA (q s) * cayleyZ (q s) ^ k) t :=
    hweight.mul hzpow
  have hre : ContinuousAt
      (fun s => (weightA (q s) * cayleyZ (q s) ^ k).re) t :=
    Complex.continuous_re.continuousAt.comp hprod
  exact continuousAt_const.mul hre

/-- Root curves for the finite polynomial family in Proposition 6.3. -/
def prop63RootCurves (N : ℕ) : List (ℝ → ℂ) :=
  (List.range N).map (fun j => fun (_ : ℝ) =>
    I * ((j + 1 : ℕ) : ℂ)) ++
    [ (fun (δ : ℝ) => (δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)),
      (fun (δ : ℝ) => -(δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)) ]

lemma prop63UpperRoots_eq_rootCurves (N : ℕ) (δ : ℝ) :
    prop63UpperRoots N δ = (prop63RootCurves N).map (fun q => q δ) := by
  simp [prop63UpperRoots, prop63RootCurves, List.map_map]

lemma prop63RootCurves_continuous_im (N : ℕ) (q : ℝ → ℂ)
    (hq : q ∈ prop63RootCurves N) :
    Continuous q ∧ ∀ δ, (q δ).im ≠ 0 := by
  change q ∈ ((List.range N).map (fun j => fun (_ : ℝ) =>
    I * ((j + 1 : ℕ) : ℂ)) ++
    [ (fun (δ : ℝ) => (δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)),
      (fun (δ : ℝ) => -(δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)) ]) at hq
  rcases List.mem_append.mp hq with hleft | hright
  · rcases List.mem_map.mp hleft with ⟨j, hj, rfl⟩
    constructor
    · fun_prop
    · intro δ
      have him : (I * ((j + 1 : ℕ) : ℂ)).im = ((j + 1 : ℕ) : ℝ) := by simp
      rw [him]
      exact ne_of_gt (by positivity)
  · simp only [List.mem_cons] at hright
    rcases hright with hq | hq | hq
    · subst q
      constructor
      · fun_prop
      · intro δ
        have him :
            ((δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)).im = ((N + 1 : ℕ) : ℝ) := by simp
        rw [him]
        exact ne_of_gt (by positivity)
    · subst q
      constructor
      · fun_prop
      · intro δ
        have him :
            (-(δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)).im = ((N + 1 : ℕ) : ℝ) := by simp
        rw [him]
        exact ne_of_gt (by positivity)
    · simp at hq

lemma continuous_list_sum_eval (l : List (ℝ → ℝ))
    (hl : ∀ f ∈ l, Continuous f) :
    Continuous (fun t => (l.map fun f => f t).sum) := by
  induction l with
  | nil => exact continuous_const
  | cons f l ih =>
      simp only [List.map_cons, List.sum_cons]
      apply (hl f (by simp)).add
      apply ih
      intro g hg
      exact hl g (by simp [hg])

lemma continuous_momentC (N : ℕ) (k : ℤ) :
    Continuous (fun δ : ℝ => momentC N δ k) := by
  let L : List (ℝ → ℝ) := (prop63RootCurves N).map
    (fun (q : ℝ → ℂ) => fun (t : ℝ) =>
      2 * (weightA (q t) * (cayleyZ (q t)) ^ k).re)
  have heq : (fun δ : ℝ => momentC N δ k) =
      (fun δ => (L.map fun f => f δ).sum) := by
    funext δ
    change ((prop63UpperRoots N δ).map
      (fun q => 2 * (weightA q * (cayleyZ q) ^ k).re)).sum =
      ((L.map fun f => f δ).sum)
    rw [prop63UpperRoots_eq_rootCurves]
    simp only [L, List.map_map]
    rfl
  rw [heq]
  apply continuous_list_sum_eval L
  intro f hf
  change f ∈ (prop63RootCurves N).map
    (fun (q : ℝ → ℂ) => fun (t : ℝ) =>
      2 * (weightA (q t) * (cayleyZ (q t)) ^ k).re) at hf
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
  obtain ⟨hqcont, hqim⟩ := prop63RootCurves_continuous_im N q hq
  exact continuous_root_moment q hqcont hqim k

lemma continuous_toeplitzQuad_re (N : ℕ) :
    Continuous (fun p : ℝ × (Fin N → ℂ) =>
      (toeplitzQuad N p.1 p.2).re) := by
  unfold toeplitzQuad
  apply Complex.continuous_re.comp
  refine continuous_finsetSum Finset.univ fun i hi => ?_
  refine continuous_finsetSum Finset.univ fun j hj => ?_
  have hleft : Continuous fun p : ℝ × (Fin N → ℂ) =>
      starRingEnd ℂ (p.2 i) := by fun_prop
  have hmoment : Continuous fun p : ℝ × (Fin N → ℂ) =>
      (momentC N p.1 ((j : ℤ) - (i : ℤ)) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((continuous_momentC N ((j : ℤ) - (i : ℤ))).comp continuous_fst)
  have hright : Continuous fun p : ℝ × (Fin N → ℂ) => p.2 j := by fun_prop
  exact (hleft.mul hmoment).mul hright

lemma imag_denom_ne_zero (y : ℝ) : I * (y : ℂ) - (aParam : ℂ) ≠ 0 :=
  (denom_ne_zero_of_abs_re_le (by simp)).1

lemma imag_weight_eq (y : ℝ) :
    weightA (I * (y : ℂ)) = ((aParam / (aParam ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  unfold weightA
  have hsq : (I * (y : ℂ)) ^ 2 = -((y : ℂ) ^ 2) := by
    calc
      (I * (y : ℂ)) ^ 2 = I ^ 2 * (y : ℂ) ^ 2 := mul_pow I _ 2
      _ = (-1) * (y : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = -((y : ℂ) ^ 2) := by ring
  rw [hsq, sub_neg_eq_add]
  push_cast
  rfl

lemma imag_weight_pos (y : ℝ) : 0 < aParam / (aParam ^ 2 + y ^ 2) := by
  apply div_pos aParam_pos
  have hy : 0 ≤ y ^ 2 := sq_nonneg y
  have ha : 0 < aParam ^ 2 := sq_pos_of_pos aParam_pos
  linarith

/-- On the imaginary axis, the Cayley image has norm one. -/
lemma norm_cayleyZ_imag (y : ℝ) : ‖cayleyZ (I * (y : ℂ))‖ = 1 := by
  unfold cayleyZ
  rw [norm_div]
  have h1 : ‖I * (y : ℂ) + (aParam : ℂ)‖ =
      ‖I * (y : ℂ) - (aParam : ℂ)‖ := by
    have hconj : starRingEnd ℂ (I * (y : ℂ) + (aParam : ℂ)) =
        -(I * (y : ℂ) - (aParam : ℂ)) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [← Complex.norm_conj, hconj, norm_neg]
  rw [h1, div_self]
  exact norm_ne_zero_iff.mpr (imag_denom_ne_zero y)

/-- The Cayley map is injective on the imaginary axis. -/
lemma cayleyZ_imag_injective : Function.Injective (fun y : ℝ => cayleyZ (I * (y : ℂ))) := by
  intro y₁ y₂ h
  unfold cayleyZ at h
  have hd₁ : I * (y₁ : ℂ) - (aParam : ℂ) ≠ 0 := imag_denom_ne_zero y₁
  have hd₂ : I * (y₂ : ℂ) - (aParam : ℂ) ≠ 0 := imag_denom_ne_zero y₂
  rw [div_eq_div_iff hd₁ hd₂] at h
  have him := congrArg Complex.im h
  have hy : y₁ = y₂ := by
    norm_num [Complex.mul_im, Complex.add_im, Complex.sub_im, aParam] at him
    nlinarith
  exact hy

/-- Cayley nodes corresponding to the first `N` positive integer heights. -/
def baseCayleyNodes (N : ℕ) : Fin N → ℂ :=
  fun i => cayleyZ (I * (((i.val + 1 : ℕ) : ℝ) : ℂ))

lemma baseCayleyNodes_injective (N : ℕ) :
    Function.Injective (baseCayleyNodes N) := by
  intro i j hij
  let yi : ℝ := (i.val + 1 : ℕ)
  let yj : ℝ := (j.val + 1 : ℕ)
  have hnodes : cayleyZ (I * (yi : ℂ)) = cayleyZ (I * (yj : ℂ)) := by
    simpa [baseCayleyNodes, yi, yj] using hij
  have hy := cayleyZ_imag_injective hnodes
  have hreal : ((i.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) := by
    simpa [yi, yj] using hy
  have hval : i.val + 1 = j.val + 1 := by exact_mod_cast hreal
  apply Fin.ext
  exact Nat.add_right_cancel hval

/-- Vanishing at all `N` distinct Cayley nodes forces a coefficient vector of
length `N` to vanish. -/
lemma coeff_eq_zero_of_baseCayley_evals_zero (N : ℕ) (x : Fin N → ℂ)
    (heval : ∀ i : Fin N, ∑ j : Fin N, x j * (baseCayleyNodes N i) ^ (j : ℕ) = 0) :
    x = 0 := by
  exact Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (baseCayleyNodes_injective N) heval

/-- A nonzero coefficient vector has a nonzero evaluation at some base node. -/
lemma exists_nonzero_baseCayley_eval (N : ℕ) (x : Fin N → ℂ) (hx : x ≠ 0) :
    ∃ i : Fin N, ∑ j : Fin N, x j * (baseCayleyNodes N i) ^ (j : ℕ) ≠ 0 := by
  by_contra h
  push Not at h
  apply hx
  apply coeff_eq_zero_of_baseCayley_evals_zero
  intro i
  exact h i

/-- A single imaginary root contributes two positive rank-one quadratic forms. -/
lemma imag_axis_quad (N : ℕ) (y : ℝ) (x : Fin N → ℂ) :
    (∑ i : Fin N, ∑ j : Fin N,
      starRingEnd ℂ (x i) *
        ((2 * (weightA (I * (y : ℂ)) *
          (cayleyZ (I * (y : ℂ))) ^ ((j : ℤ) - (i : ℤ))).re : ℝ) : ℂ) *
        x j).re =
    (aParam / (aParam ^ 2 + y ^ 2)) *
      (‖∑ j : Fin N, x j * (cayleyZ (I * (y : ℂ))) ^ (j : ℕ)‖ ^ 2 +
       ‖∑ j : Fin N, x j * starRingEnd ℂ
          ((cayleyZ (I * (y : ℂ))) ^ (j : ℕ))‖ ^ 2) := by
  set z := cayleyZ (I * (y : ℂ))
  set w := aParam / (aParam ^ 2 + y ^ 2)
  have hz_norm : ‖z‖ = 1 := norm_cayleyZ_imag y
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
  have hz_inv : z⁻¹ = starRingEnd ℂ z := by
    have hmul : z * starRingEnd ℂ z = 1 := by
      have hnorm : (Complex.normSq z : ℂ) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hz_norm]
        norm_num
      rw [Complex.normSq_eq_conj_mul_self] at hnorm
      calc
        z * starRingEnd ℂ z = starRingEnd ℂ z * z := mul_comm _ _
        _ = 1 := hnorm
    exact inv_eq_of_mul_eq_one_right hmul
  have hw_eq : weightA (I * (y : ℂ)) = (w : ℂ) := imag_weight_eq y
  have h2re : ∀ i j : Fin N,
      ((2 * (weightA (I * (y : ℂ)) * z ^ ((j : ℤ) - (i : ℤ))).re : ℝ) : ℂ) =
      (w : ℂ) *
        (starRingEnd ℂ (z ^ (i : ℕ)) * z ^ (j : ℕ) +
         starRingEnd ℂ (z ^ (j : ℕ)) * z ^ (i : ℕ)) := by
    intro i j
    have hz_pow : z ^ ((j : ℤ) - (i : ℤ)) =
        starRingEnd ℂ (z ^ (i : ℕ)) * z ^ (j : ℕ) := by
      rw [zpow_sub₀ hz_ne, zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow,
        hz_inv, ← map_pow, mul_comm]
    rw [hw_eq, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.re_eq_add_conj]
    rw [hz_pow]
    simp only [map_mul, map_pow, Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  have hsum_eq :
      ∑ i : Fin N, ∑ j : Fin N,
        starRingEnd ℂ (x i) *
          ((2 * (weightA (I * (y : ℂ)) *
            z ^ ((j : ℤ) - (i : ℤ))).re : ℝ) : ℂ) * x j =
      (w : ℂ) *
        ((starRingEnd ℂ (∑ j : Fin N, x j * z ^ (j : ℕ)) *
          (∑ j : Fin N, x j * z ^ (j : ℕ))) +
         (starRingEnd ℂ (∑ j : Fin N, x j * starRingEnd ℂ (z ^ (j : ℕ))) *
          (∑ j : Fin N, x j * starRingEnd ℂ (z ^ (j : ℕ))))) := by
    simp_rw [h2re]
    have h1 :
        ∑ i : Fin N, ∑ j : Fin N,
          starRingEnd ℂ (x i) *
            ((w : ℂ) * (starRingEnd ℂ (z ^ (i : ℕ)) * z ^ (j : ℕ))) * x j =
        (w : ℂ) *
          (starRingEnd ℂ (∑ i : Fin N, x i * z ^ (i : ℕ)) *
           (∑ j : Fin N, x j * z ^ (j : ℕ))) := by
      simp only [map_sum, map_mul]
      rw [Fintype.sum_mul_sum]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ac_rfl
    have h2 :
        ∑ i : Fin N, ∑ j : Fin N,
          starRingEnd ℂ (x i) *
            ((w : ℂ) * (starRingEnd ℂ (z ^ (j : ℕ)) * z ^ (i : ℕ))) * x j =
        (w : ℂ) *
            (starRingEnd ℂ (∑ j : Fin N, x j * starRingEnd ℂ (z ^ (j : ℕ))) *
             (∑ i : Fin N, x i * starRingEnd ℂ (z ^ (i : ℕ)))) := by
        simp only [map_sum, map_mul, starRingEnd_self_apply]
        rw [Fintype.sum_mul_sum]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ac_rfl
    have hsplit_sum :
        ∑ i : Fin N, ∑ j : Fin N,
          starRingEnd ℂ (x i) *
            ((w : ℂ) *
              (starRingEnd ℂ (z ^ (i : ℕ)) * z ^ (j : ℕ) +
               starRingEnd ℂ (z ^ (j : ℕ)) * z ^ (i : ℕ))) * x j =
        (∑ i : Fin N, ∑ j : Fin N,
          starRingEnd ℂ (x i) *
            ((w : ℂ) * (starRingEnd ℂ (z ^ (i : ℕ)) * z ^ (j : ℕ))) * x j) +
        (∑ i : Fin N, ∑ j : Fin N,
          starRingEnd ℂ (x i) *
            ((w : ℂ) * (starRingEnd ℂ (z ^ (j : ℕ)) * z ^ (i : ℕ))) * x j) := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib]
    rw [hsplit_sum, h1, h2]
    ring
  rw [hsum_eq]
  have hnorm1 (S : ℂ) :
      starRingEnd ℂ S * S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
    calc
      starRingEnd ℂ S * S = (Complex.normSq S : ℂ) := by
        rw [Complex.normSq_eq_conj_mul_self]
      _ = ((‖S‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.normSq_eq_norm_sq]
  have hnorm2 (S : ℂ) :
      starRingEnd ℂ S * S = ((‖S‖ ^ 2 : ℝ) : ℂ) := hnorm1 S
  rw [hnorm1, hnorm2]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re]

/-- The quadratic-form contribution of an imaginary-axis root is nonnegative. -/
lemma imag_axis_quad_nonneg (N : ℕ) (y : ℝ) (x : Fin N → ℂ) :
    0 ≤
      (∑ i : Fin N, ∑ j : Fin N,
        starRingEnd ℂ (x i) *
          ((2 * (weightA (I * (y : ℂ)) *
            (cayleyZ (I * (y : ℂ))) ^ ((j : ℤ) - (i : ℤ))).re : ℝ) : ℂ) *
          x j).re := by
  rw [imag_axis_quad]
  positivity [imag_weight_pos y]

/-- The contribution is strict whenever the associated evaluation is nonzero. -/
lemma imag_axis_quad_pos_of_eval_ne_zero (N : ℕ) (y : ℝ) (x : Fin N → ℂ)
    (hS : (∑ j : Fin N, x j * (cayleyZ (I * (y : ℂ))) ^ (j : ℕ)) ≠ 0) :
    0 <
      (∑ i : Fin N, ∑ j : Fin N,
        starRingEnd ℂ (x i) *
          ((2 * (weightA (I * (y : ℂ)) *
            (cayleyZ (I * (y : ℂ))) ^ ((j : ℤ) - (i : ℤ))).re : ℝ) : ℂ) *
          x j).re := by
  rw [imag_axis_quad]
  apply mul_pos (imag_weight_pos y)
  have hnorm : 0 < ‖∑ j : Fin N, x j * (cayleyZ (I * (y : ℂ))) ^ (j : ℕ)‖ :=
    norm_pos_iff.mpr hS
  positivity

/-- Sum of the quadratic-form contributions from the first `N` imaginary roots. -/
def baseAxisEnergy (N : ℕ) (x : Fin N → ℂ) : ℝ :=
  ∑ i : Fin N,
    (∑ r : Fin N, ∑ s : Fin N,
      starRingEnd ℂ (x r) *
        ((2 * (weightA (I * (((i.val + 1 : ℕ) : ℝ) : ℂ)) *
          (cayleyZ (I * (((i.val + 1 : ℕ) : ℝ) : ℂ))) ^
            ((s : ℤ) - (r : ℤ))).re : ℝ) : ℂ) *
          x s).re

/-- The first `N` imaginary roots already give a positive-definite section. -/
lemma baseAxisEnergy_pos {N : ℕ} (x : Fin N → ℂ) (hx : x ≠ 0) :
    0 < baseAxisEnergy N x := by
  obtain ⟨i₀, hi₀⟩ := exists_nonzero_baseCayley_eval N x hx
  apply Finset.sum_pos'
  · intro i hi
    exact imag_axis_quad_nonneg N ((i.val + 1 : ℕ) : ℝ) x
  · refine ⟨i₀, Finset.mem_univ _, ?_⟩
    apply imag_axis_quad_pos_of_eval_ne_zero N ((i₀.val + 1 : ℕ) : ℝ) x
    simpa [baseCayleyNodes] using hi₀

lemma list_sum_nonneg_of_forall (l : List ℝ)
    (h : ∀ a ∈ l, 0 ≤ a) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.sum_cons]
      have ha := h a (by simp)
      have hl : ∀ b ∈ l, 0 ≤ b := by
        intro b hb
        exact h b (by simp [hb])
      linarith [ih hl]

lemma list_sum_pos_of_forall (l : List ℝ)
    (hnonneg : ∀ a ∈ l, 0 ≤ a)
    (hpos : ∃ a ∈ l, 0 < a) : 0 < l.sum := by
  induction l with
  | nil =>
      rcases hpos with ⟨a, ha, _⟩
      simp at ha
  | cons a l ih =>
      simp only [List.sum_cons]
      have ha_nonneg := hnonneg a (by simp)
      have htail_nonneg : ∀ b ∈ l, 0 ≤ b := by
        intro b hb
        exact hnonneg b (by simp [hb])
      by_cases ha_pos : 0 < a
      · linarith [list_sum_nonneg_of_forall l htail_nonneg]
      · have ha_zero : a = 0 := le_antisymm (le_of_not_gt ha_pos) ha_nonneg
        subst a
        rcases hpos with ⟨b, hb, hbpos⟩
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · linarith
        · simpa using ih htail_nonneg ⟨b, hb, hbpos⟩

lemma prop63UpperRoots_zero_imag (N : ℕ) {q : ℂ}
    (hq : q ∈ prop63UpperRoots N 0) :
    ∃ y : ℝ, q = I * (y : ℂ) := by
  simp only [prop63UpperRoots, List.mem_append] at hq
  rcases hq with hleft | hright
  · rcases List.mem_map.mp hleft with ⟨j, hj, hq⟩
    refine ⟨((j + 1 : ℕ) : ℝ), ?_⟩
    simpa using hq.symm
  · rcases List.mem_cons.mp hright with hq | htail
    · refine ⟨((N + 1 : ℕ) : ℝ), ?_⟩
      simpa using hq
    · have hq := List.mem_singleton.mp htail
      refine ⟨((N + 1 : ℕ) : ℝ), ?_⟩
      simpa using hq

lemma singleRootQuad_axis_nonneg (N : ℕ) (y : ℝ) (x : Fin N → ℂ) :
    0 ≤ (singleRootQuad N (I * (y : ℂ)) x).re := by
  simpa [singleRootQuad] using imag_axis_quad_nonneg N y x

lemma singleRootQuad_axis_pos_of_eval_ne_zero (N : ℕ) (y : ℝ)
    (x : Fin N → ℂ)
    (hS : (∑ j : Fin N, x j * (cayleyZ (I * (y : ℂ))) ^ (j : ℕ)) ≠ 0) :
    0 < (singleRootQuad N (I * (y : ℂ)) x).re := by
  simpa [singleRootQuad] using
    imag_axis_quad_pos_of_eval_ne_zero N y x hS

/-- At zero displacement the moment-defined Toeplitz section is positive
definite. The first `N` roots suffice; the repeated additional root contributes
nonnegatively. -/
theorem toeplitzQuad_zero_pos {N : ℕ} (x : Fin N → ℂ) (hx : x ≠ 0) :
    0 < (toeplitzQuad N 0 x).re := by
  rw [toeplitzQuad_eq_rootwiseQuad]
  have hRe :
      (rootwiseQuad N 0 x).re =
        ((prop63UpperRoots N 0).map fun q => (singleRootQuad N q x).re).sum := by
    unfold rootwiseQuad
    rw [re_list_sum]
    rw [List.map_map]
    rfl
  rw [hRe]
  apply list_sum_pos_of_forall
  · intro r hr
    rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
    obtain ⟨y, rfl⟩ := prop63UpperRoots_zero_imag N hq
    exact singleRootQuad_axis_nonneg N y x
  · obtain ⟨i, hi⟩ := exists_nonzero_baseCayley_eval N x hx
    let y : ℝ := ((i.val + 1 : ℕ) : ℝ)
    have hroot : I * ((i.val + 1 : ℕ) : ℂ) ∈ prop63UpperRoots N 0 := by
      apply List.mem_append.mpr
      left
      apply List.mem_map.mpr
      exact ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    have heval :
        (∑ j : Fin N, x j * (cayleyZ (I * (y : ℂ))) ^ (j : ℕ)) ≠ 0 := by
      simpa [y, baseCayleyNodes] using hi
    refine ⟨(singleRootQuad N (I * ((i.val + 1 : ℕ) : ℂ)) x).re,
      List.mem_map.mpr ⟨I * ((i.val + 1 : ℕ) : ℂ), hroot, rfl⟩, ?_⟩
    simpa [y] using singleRootQuad_axis_pos_of_eval_ne_zero N y x heval

/-- Strict positivity on the unit sphere persists under a sufficiently small
continuous parameter perturbation. -/
theorem exists_positive_radius_of_continuous_on_sphere
    (N : ℕ) (F : ℝ → (Fin N → ℂ) → ℝ)
    (hF : Continuous (fun p : ℝ × (Fin N → ℂ) => F p.1 p.2))
    (hF₀ : ∀ x : Fin N → ℂ, ‖x‖ = 1 → 0 < F 0 x) :
    ∃ ε > 0, ∀ δ : ℝ, |δ| < ε →
      ∀ x : Fin N → ℂ, ‖x‖ = 1 → 0 < F δ x := by
  let S : Set (Fin N → ℂ) := {x | ‖x‖ = 1}
  have hScompact : IsCompact S := by
    simpa [S, Metric.sphere, dist_eq_norm] using
      (isCompact_sphere (0 : Fin N → ℂ) 1)
  let P : Set (ℝ × (Fin N → ℂ)) := {p | 0 < F p.1 p.2}
  have hPopen : IsOpen P := by
    exact isOpen_Ioi.preimage
      (hF.comp (continuous_fst.prodMk continuous_snd))
  have hbase : ({0} : Set ℝ) ×ˢ S ⊆ P := by
    rintro ⟨δ, x⟩ ⟨hδ, hx⟩
    have : δ = 0 := by simpa using hδ
    subst δ
    exact hF₀ x hx
  obtain ⟨u, v, hu, hv, h0u, hSv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hScompact hPopen hbase
  have h0_mem : (0 : ℝ) ∈ u := h0u (Set.mem_singleton _)
  have hu_nhds : u ∈ 𝓝 (0 : ℝ) := hu.mem_nhds h0_mem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu_nhds
  refine ⟨ε, hε, ?_⟩
  intro δ hδε x hx
  have hδu : δ ∈ u := hball (by simpa [Real.dist_eq] using hδε)
  have hxv : x ∈ v := hSv hx
  have hP : (δ, x) ∈ P := huv (Set.mk_mem_prod hδu hxv)
  exact hP

/-- Every fixed finite section remains positive on its unit sphere for a
sufficiently small nonzero displacement of the off-center root pair. -/
theorem prop63_exists_offline_unit_positive_section (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ x : Fin N → ℂ, ‖x‖ = 1 → 0 < (toeplitzQuad N δ x).re := by
  let F : ℝ → (Fin N → ℂ) → ℝ :=
    fun δ x => (toeplitzQuad N δ x).re
  have hF : Continuous (fun p : ℝ × (Fin N → ℂ) => F p.1 p.2) := by
    exact continuous_toeplitzQuad_re N
  have hF₀ : ∀ x : Fin N → ℂ, ‖x‖ = 1 → 0 < F 0 x := by
    intro x hx
    apply toeplitzQuad_zero_pos x
    intro hzero
    have : ‖x‖ = 0 := by rw [hzero]; simp
    rw [hx] at this
    norm_num at this
  obtain ⟨ε, hε, hstable⟩ :=
    exists_positive_radius_of_continuous_on_sphere N F hF hF₀
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := by
    exact lt_min (by positivity) (by norm_num)
  have hδ_lt_half : δ < 1 / 2 := by
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_lt_ε : δ < ε := by
    apply lt_of_le_of_lt (min_le_left _ _)
    linarith
  refine ⟨δ, hδ_pos, hδ_lt_half, ?_⟩
  intro x hx
  apply hstable
  · rw [abs_of_pos hδ_pos]
    exact hδ_lt_ε
  · exact hx

/-- Homogeneity upgrades unit-sphere positivity to positive definiteness on
every nonzero coefficient vector. -/
theorem prop63_exists_offline_positive_definite (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ x : Fin N → ℂ, x ≠ 0 → 0 < (toeplitzQuad N δ x).re := by
  obtain ⟨δ, hδ, hδ_lt_half, hunit⟩ :=
    prop63_exists_offline_unit_positive_section N
  refine ⟨δ, hδ, hδ_lt_half, ?_⟩
  intro x hx
  let r : ℝ := ‖x‖⁻¹
  let y : Fin N → ℂ := fun i => (r : ℂ) * x i
  have hr : 0 < r := by
    apply inv_pos.mpr
    exact norm_pos_iff.mpr hx
  have hy_eq : y = (r : ℂ) • x := by
    funext i
    simp [y, Pi.smul_apply]
  have hy_norm : ‖y‖ = 1 := by
    rw [hy_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    simpa [r] using inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  have hy_pos := hunit y hy_norm
  have hscale := toeplitzQuad_real_smul N δ r x
  have hscale_re :
      (toeplitzQuad N δ y).re =
        r ^ 2 * (toeplitzQuad N δ x).re := by
    have h := congrArg Complex.re hscale
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at h
    simpa [y] using h
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  rw [hscale_re] at hy_pos
  exact (mul_pos_iff_of_pos_left hr2).mp hy_pos

/-- For every finite section size, the explicit even polynomial has an
off-center zero while its associated moment section is positive definite. -/
theorem prop63_polynomial_finite_section_obstruction (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ x : Fin N → ℂ, x ≠ 0 → 0 < (toeplitzQuad N δ x).re) ∧
      ∃ q : ℂ, Polynomial.IsRoot (prop63Polynomial N δ) q ∧ q.re ≠ 0 := by
  obtain ⟨δ, hδ, -, hpositive⟩ := prop63_exists_offline_positive_definite N
  refine ⟨δ, hδ, hpositive, ?_⟩
  let q : ℂ := (δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)
  refine ⟨q, ?_, ?_⟩
  · simpa [q] using prop63Polynomial_root_pos N δ
  · have hqre : q.re = δ := by simp [q]
    rw [hqre]
    exact ne_of_gt hδ

/-- Combined witness theorem for Proposition 6.3 in the manuscript variable
`s`: a real polynomial symmetric about `1/2`, with an off-center zero, whose
associated finite Toeplitz section is nevertheless positive definite. -/
theorem prop_6_3_combined_witness (N : ℕ) :
    ∃ (δ : ℝ) (s₀ : ℂ),
      0 < δ ∧ δ < 1 / 2 ∧
      (∀ s : ℂ,
        Polynomial.aeval (1 - s) (prop63Poly N δ) =
          Polynomial.aeval s (prop63Poly N δ)) ∧
      Polynomial.aeval s₀ (prop63Poly N δ) = 0 ∧
      s₀.re ≠ 1 / 2 ∧
      (∀ q ∈ prop63UpperRoots N δ,
        Polynomial.aeval ((1 / 2 : ℂ) + q) (prop63Poly N δ) = 0 ∧
        Polynomial.aeval ((1 / 2 : ℂ) + starRingEnd ℂ q)
          (prop63Poly N δ) = 0) ∧
      (∀ x : Fin N → ℂ, x ≠ 0 →
        0 < (toeplitzQuad N δ x).re) := by
  obtain ⟨δ, hδ_pos, hδ_lt_half, hpositive⟩ :=
    prop63_exists_offline_positive_definite N
  let q₀ : ℂ := (δ : ℂ) + I * ((N + 1 : ℕ) : ℂ)
  let s₀ : ℂ := (1 / 2 : ℂ) + q₀
  have hq₀_mem : q₀ ∈ prop63UpperRoots N δ := by
    simp [prop63UpperRoots, q₀]
  refine ⟨δ, s₀, hδ_pos, hδ_lt_half, ?_, ?_, ?_, ?_, hpositive⟩
  · intro s
    exact prop63Poly_reflection N δ s
  · exact (prop63Poly_upper_root N δ q₀ hq₀_mem).1
  · have hs₀_re : s₀.re = 1 / 2 + δ := by
      simp [s₀, q₀]
    rw [hs₀_re]
    exact ne_of_gt (by linarith)
  · intro q hq
    exact prop63Poly_upper_root N δ q hq

end ExactFalsification
