/-
Copyright (c) 2026 Liju James (ORCID 0009-0000-2122-305X).
Released under the GNU Affero General Public License v3.0 or later (AGPL-3.0-or-later).
Official license text: https://www.gnu.org/licenses/agpl-3.0.html
Authors: Liju James
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Complex Real Filter Topology MeasureTheory ArithmeticFunction BigOperators

noncomputable section

/-- Truncated Möbius Dirichlet polynomial on the critical line Re(s) = 1/2. -/
def Z (N : ℕ) (τ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    (moebius n : ℂ) / (Real.sqrt n : ℂ) * Complex.exp (-I * τ * Real.log n)

/-- Diagonal mean-square energy constant c_N = ∑_{1 ≤ n ≤ N} μ(n)² / n. -/
def c (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℝ) ^ 2) / (n : ℝ)

/-- Time-averaged energy k_N(t) = lim_{T → ∞} (1/T) ∫_t^{t+T} ‖Z_N(τ)‖² dτ. -/
def k (N : ℕ) (t : ℝ) : ℝ :=
  limUnder atTop (fun T : ℝ => (1 / T) * ∫ τ in t..(t + T), ‖Z N τ‖ ^ 2)

/-- Helper 1: For m ≠ n (with m, n ≥ 1), the frequency ω = log m - log n is nonzero. -/
lemma log_sub_log_ne_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n) :
    Real.log m - Real.log n ≠ 0 := by
  intro h
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hlog : Real.log m = Real.log n := sub_eq_zero.mp h
  have hcast : (m : ℝ) = (n : ℝ) := (Real.log_injOn_pos hm_pos hn_pos) hlog
  exact hmn (Nat.cast_injective hcast)

/-- Helper 2: Exact evaluation of ∫_t^{t+T} exp(i * τ * ω) dτ via FTC. -/
lemma integral_exp_I_mul (t T ω : ℝ) (hω : ω ≠ 0) :
    (∫ τ in t..(t + T), Complex.exp (I * (τ : ℂ) * (ω : ℂ))) =
      (Complex.exp (I * ((t + T : ℝ) : ℂ) * (ω : ℂ)) -
       Complex.exp (I * (t : ℂ) * (ω : ℂ))) / (I * (ω : ℂ)) := by
  let F : ℝ → ℂ := fun τ => Complex.exp (I * (τ : ℂ) * (ω : ℂ)) / (I * (ω : ℂ))
  have hderiv : ∀ τ ∈ Set.uIcc t (t + T),
      HasDerivAt F (Complex.exp (I * (τ : ℂ) * (ω : ℂ))) τ := by
    intro τ _
    have h1 : HasDerivAt (fun x : ℝ => I * (x : ℂ) * (ω : ℂ)) (I * 1 * (ω : ℂ)) τ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul I).mul_const (ω : ℂ)
    have h2 := (Complex.hasDerivAt_exp _).comp τ h1
    have hne : I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    convert h2.div_const (I * (ω : ℂ)) using 1 <;> simp [F, hne]
  have hint : IntervalIntegrable (fun τ : ℝ => Complex.exp (I * (τ : ℂ) * (ω : ℂ))) volume t (t + T) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_div]

/-- Helper 3: Off-diagonal time averages vanish as T → ∞. -/
lemma off_diagonal_tendsto_zero (t : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n) :
    Tendsto (fun T : ℝ =>
      ((1 / T : ℝ) : ℂ) * ∫ τ in t..(t + T),
        Complex.exp (I * (τ : ℂ) * ((Real.log m - Real.log n : ℝ) : ℂ))) atTop (𝓝 0) := by
  set ω : ℝ := Real.log m - Real.log n
  have hω : ω ≠ 0 := log_sub_log_ne_zero hm hn hmn
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ T : ℝ in atTop,
      ‖((1 / T : ℝ) : ℂ) * ∫ τ in t..(t + T), Complex.exp (I * (τ : ℂ) * (ω : ℂ))‖ ≤
        (1 / T) * (2 / |ω|) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [integral_exp_I_mul t T ω hω, norm_mul, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hT), norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    have hnum : ‖Complex.exp (I * ((t + T : ℝ) : ℂ) * (ω : ℂ)) -
                 Complex.exp (I * (t : ℂ) * (ω : ℂ))‖ ≤ 2 := by
      have h1 : ‖Complex.exp (I * ((t + T : ℝ) : ℂ) * (ω : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        simp [mul_assoc]
      have h2 : ‖Complex.exp (I * (t : ℂ) * (ω : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        simp [mul_assoc]
      calc ‖Complex.exp (I * ((t + T : ℝ) : ℂ) * (ω : ℂ)) -
            Complex.exp (I * (t : ℂ) * (ω : ℂ))‖
        _ ≤ ‖Complex.exp (I * ((t + T : ℝ) : ℂ) * (ω : ℂ))‖ +
            ‖Complex.exp (I * (t : ℂ) * (ω : ℂ))‖ := norm_sub_le _ _
        _ = 2 := by rw [h1, h2]; norm_num
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hnum (abs_nonneg ω))
      (le_of_lt (one_div_pos.mpr hT))
  have hlim : Tendsto (fun T : ℝ => (1 / T) * (2 / |ω|)) atTop (𝓝 0) := by
    simpa [one_div, mul_comm] using tendsto_inv_atTop_zero.mul_const (2 / |ω|)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

/-- Helper 4: Algebraic expansion of ‖Z_N(τ)‖² into diagonal c_N + off-diagonal waves. -/
lemma norm_sq_Z_eq (N : ℕ) (τ : ℝ) :
    (‖Z N τ‖ ^ 2 : ℂ) = (c N : ℂ) +
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ (Finset.Icc 1 N).erase n,
        ((moebius n : ℂ) * (moebius m : ℂ) /
          ((Real.sqrt n : ℂ) * (Real.sqrt m : ℂ))) *
          Complex.exp (I * (τ : ℂ) * ((Real.log m - Real.log n : ℝ) : ℂ)) := by
  have hnorm : (‖Z N τ‖ ^ 2 : ℂ) = starRingEnd ℂ (Z N τ) * Z N τ := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self]
  rw [hnorm]
  simp only [Z, map_sum, map_mul, map_div₀, map_intCast, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_conj, neg_mul, map_neg, neg_neg]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsplit : ∀ n ∈ Finset.Icc 1 N,
      (∑ m ∈ Finset.Icc 1 N,
        ((moebius m : ℂ) / (Real.sqrt m : ℂ) * Complex.exp (I * (τ : ℂ) * (Real.log m : ℂ))) *
        ((moebius n : ℂ) / (Real.sqrt n : ℂ) * Complex.exp (-(I * (τ : ℂ) * (Real.log n : ℂ))))) =
      (((moebius n : ℝ) ^ 2) / (n : ℝ) : ℂ) +
      ∑ m ∈ (Finset.Icc 1 N).erase n,
        ((moebius n : ℂ) * (moebius m : ℂ) /
          ((Real.sqrt n : ℂ) * (Real.sqrt m : ℂ))) *
          Complex.exp (I * (τ : ℂ) * ((Real.log m - Real.log n : ℝ) : ℂ)) := by
    intro n hn
    rw [← Finset.add_sum_erase _ _ hn]
    congr 1
    · have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hsq : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hn_nonneg
      calc ((moebius n : ℂ) / (Real.sqrt n : ℂ) * Complex.exp (I * (τ : ℂ) * (Real.log n : ℂ))) *
           ((moebius n : ℂ) / (Real.sqrt n : ℂ) * Complex.exp (-(I * (τ : ℂ) * (Real.log n : ℂ))))
        _ = ((moebius n : ℂ) * (moebius n : ℂ)) / ((Real.sqrt n : ℂ) * (Real.sqrt n : ℂ)) *
            (Complex.exp (I * (τ : ℂ) * (Real.log n : ℂ)) *
             Complex.exp (-(I * (τ : ℂ) * (Real.log n : ℂ)))) := by ring
        _ = (((moebius n : ℝ) ^ 2) / (n : ℝ) : ℂ) := by
            rw [hsq, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
            push_cast
            ring
    · refine Finset.sum_congr rfl fun m _ => ?_
      calc ((moebius m : ℂ) / (Real.sqrt m : ℂ) * Complex.exp (I * (τ : ℂ) * (Real.log m : ℂ))) *
           ((moebius n : ℂ) / (Real.sqrt n : ℂ) * Complex.exp (-(I * (τ : ℂ) * (Real.log n : ℂ))))
        _ = ((moebius n : ℂ) * (moebius m : ℂ) / ((Real.sqrt n : ℂ) * (Real.sqrt m : ℂ))) *
            (Complex.exp (I * (τ : ℂ) * (Real.log m : ℂ)) *
             Complex.exp (-(I * (τ : ℂ) * (Real.log n : ℂ)))) := by ring
        _ = ((moebius n : ℂ) * (moebius m : ℂ) / ((Real.sqrt n : ℂ) * (Real.sqrt m : ℂ))) *
            Complex.exp (I * (τ : ℂ) * ((Real.log m - Real.log n : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  simp only [c, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_intCast, Complex.ofReal_natCast]

/-- Main Theorem: For any fixed finite N, the time-averaged energy k_N(t) = c_N. -/
theorem finite_dirichlet_mean_square_const (N : ℕ) (t : ℝ) : k N t = c N := by
  have h_tendsto_C : Tendsto (fun T : ℝ =>
      ((1 / T : ℝ) : ℂ) * ∫ τ in t..(t + T), (‖Z N τ‖ ^ 2 : ℂ)) atTop (𝓝 (c N : ℂ)) := by
    have h_eq : ∀ᶠ T : ℝ in atTop,
        ((1 / T : ℝ) : ℂ) * ∫ τ in t..(t + T), (‖Z N τ‖ ^ 2 : ℂ) =
        (c N : ℂ) + ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ (Finset.Icc 1 N).erase n,
          ((moebius n : ℂ) * (moebius m : ℂ) / ((Real.sqrt n : ℂ) * (Real.sqrt m : ℂ))) *
            (((1 / T : ℝ) : ℂ) * ∫ τ in t..(t + T),
              Complex.exp (I * (τ : ℂ) * ((Real.log m - Real.log n : ℝ) : ℂ))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      simp_rw [norm_sq_Z_eq]
      have hint_const : IntervalIntegrable (fun _ : ℝ => (c N : ℂ)) volume t (t + T) :=
        continuous_const.intervalIntegrable t (t + T)
      have hint_sum : IntervalIntegrable (fun τ : ℝ =>
          ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ (Finset.Icc 1 N).erase n,
            ((moebius n : ℂ) * (moebius m : ℂ) / ((Real.sqrt n : ℂ) * (Real.sqrt m : ℂ))) *
              Complex.exp (I * (τ : ℂ) * ((Real.log m - Real.log n : ℝ) : ℂ))) volume t (t + T) := by
        apply Continuous.intervalIntegrable
        fun_prop
      rw [intervalIntegral.integral_add hint_const hint_sum, intervalIntegral.integral_const,
          add_sub_cancel_left, Complex.real_smul, mul_add]
      congr 1
      · have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
        push_cast
        field_simp [hT_ne]
      · rw [intervalIntegral.integral_finsetSum]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [intervalIntegral.integral_const_mul]
            ring
          · intro m _
            apply Continuous.intervalIntegrable
            fun_prop
        · intro n _
          apply Continuous.intervalIntegrable
          fun_prop
    rw [tendsto_congr' h_eq]
    have h_off : Tendsto (fun T : ℝ =>
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ (Finset.Icc 1 N).erase n,
          ((moebius n : ℂ) * (moebius m : ℂ) / ((Real.sqrt n : ℂ) * (Real.sqrt m : ℂ))) *
            (((1 / T : ℝ) : ℂ) * ∫ τ in t..(t + T),
              Complex.exp (I * (τ : ℂ) * ((Real.log m - Real.log n : ℝ) : ℂ)))) atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero]
      refine tendsto_finsetSum _ fun n hn => ?_
      rw [← Finset.sum_const_zero]
      refine tendsto_finsetSum _ fun m hm => ?_
      rw [← mul_zero ((moebius n : ℂ) * (moebius m : ℂ) / ((Real.sqrt n : ℂ) * (Real.sqrt m : ℂ)))]
      exact tendsto_const_nhds.mul
        (off_diagonal_tendsto_zero t
          (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hm)).1
          (Finset.mem_Icc.mp hn).1
          (Finset.ne_of_mem_erase hm))
    simpa using tendsto_const_nhds.add h_off
  have h_tendsto_R : Tendsto (fun T : ℝ => (1 / T) * ∫ τ in t..(t + T), ‖Z N τ‖ ^ 2)
      atTop (𝓝 (c N)) := by
    have h_re := (Complex.continuous_re.tendsto (c N : ℂ)).comp h_tendsto_C
    have h_fun : (Complex.re ∘ fun T : ℝ =>
        ((1 / T : ℝ) : ℂ) * ∫ τ in t..(t + T), (‖Z N τ‖ : ℂ) ^ 2) =
        (fun T : ℝ => (1 / T) * ∫ τ in t..(t + T), ‖Z N τ‖ ^ 2) := by
      ext T
      simp only [Function.comp_apply, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      congr 1
      have h_int : (∫ τ in t..(t + T), (‖Z N τ‖ : ℂ) ^ 2) =
          ((∫ τ in t..(t + T), ‖Z N τ‖ ^ 2 : ℝ) : ℂ) :=
        by simpa only [← Complex.ofReal_pow] using
          (intervalIntegral.integral_ofReal (f := fun τ : ℝ => ‖Z N τ‖ ^ 2)
            (a := t) (b := t + T))
      rw [h_int, Complex.ofReal_re]
    rwa [h_fun, Complex.ofReal_re] at h_re
  exact h_tendsto_R.limUnder_eq