module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Euclidean representations of bounded-degree simple graphs

Locally finite simple graphs with a uniform finite degree bound admit
unit-norm representations in a real Hilbert space with an exact
squared-distance threshold for adjacency.
-/

open scoped lp

namespace InfiniteEuclideanVR

public abbrev CoordinateIndex (V : Type*) := V × V

public abbrev GraphHilbertSpace (V : Type*) :=
  lp (fun _ : CoordinateIndex V => ℝ) 2

variable {V : Type*} [DecidableEq V]

private noncomputable def edgePart (G : SimpleGraph V) [DecidableRel G.Adj]
    [G.LocallyFinite] (v : V) : GraphHilbertSpace V :=
  ∑ w ∈ G.neighborFinset v,
    (lp.single 2 (v, w) (1 : ℝ) + lp.single 2 (w, v) (1 : ℝ))

private noncomputable def rawPoint (G : SimpleGraph V) [DecidableRel G.Adj]
    [G.LocallyFinite] (D : ℕ) (v : V) : GraphHilbertSpace V :=
  edgePart G v +
    Real.sqrt ((2 * (D + 1 : ℕ) : ℝ) - 2 * (G.degree v : ℝ)) •
      lp.single 2 (v, v) (1 : ℝ)

public noncomputable def graphPoint (G : SimpleGraph V) [DecidableRel G.Adj]
    [G.LocallyFinite] (D : ℕ) (v : V) : GraphHilbertSpace V :=
  Real.sqrt (1 / (2 * (D + 1 : ℕ) : ℝ)) • rawPoint G D v

private theorem inner_single_basis (i j : CoordinateIndex V) :
    inner ℝ
      (lp.single (E := fun _ : CoordinateIndex V => ℝ) 2 i (1 : ℝ))
      (lp.single (E := fun _ : CoordinateIndex V => ℝ) 2 j (1 : ℝ)) =
      if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp
  · simp [lp.inner_single_left, lp.single_apply, h]

private theorem edgePart_inner (G : SimpleGraph V) [DecidableRel G.Adj]
    [G.LocallyFinite] (u v : V) :
    inner ℝ (edgePart G u) (edgePart G v) =
      if u = v then 2 * (G.degree u : ℝ)
      else if G.Adj u v then 2 else 0 := by
  classical
  simp only [edgePart, inner_sum, sum_inner, inner_add_left, inner_add_right,
    inner_single_basis, Finset.sum_add_distrib]
  by_cases huv : u = v
  · subst v
    let N := G.neighborFinset u
    have hAdj : {x ∈ N | G.Adj u x} = N := by
      ext x
      simp [N, G.mem_neighborFinset]
    have hCross₁ (x : V) : {i ∈ N | i = u ∧ u = x} = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty]
      constructor
      · rintro ⟨hi, hEq, _⟩
        subst i
        exact G.notMem_neighborFinset_self u hi
      · simp
    have hCross₂ (x : V) : {i ∈ N | u = x ∧ i = u} = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty]
      constructor
      · rintro ⟨hi, _, hEq⟩
        subst i
        exact G.notMem_neighborFinset_self u hi
      · simp
    simp [N, hAdj, hCross₁, hCross₂]
    ring
  · by_cases hadj : G.Adj u v
    · have hvu : G.Adj v u := G.adj_symm hadj
      have hv_mem : v ∈ G.neighborFinset u :=
        (G.mem_neighborFinset u v).2 hadj
      have hCross₁ (x : V) :
          ({i ∈ G.neighborFinset u | i = v ∧ u = x}.card : ℝ) =
            if u = x then 1 else 0 := by
        by_cases hx : u = x
        · subst x
          have hfilter : {i ∈ G.neighborFinset u | i = v} = {v} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨_, rfl⟩
              rfl
            · intro h
              subst i
              exact ⟨hv_mem, rfl⟩
          simp [hfilter]
        · simp [hx]
      have hCross₂ (x : V) :
          ({i ∈ G.neighborFinset u | u = x ∧ i = v}.card : ℝ) =
            if u = x then 1 else 0 := by
        by_cases hx : u = x
        · subst x
          have hfilter : {i ∈ G.neighborFinset u | i = v} = {v} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨_, rfl⟩
              rfl
            · intro h
              subst i
              exact ⟨hv_mem, rfl⟩
          simp [hfilter]
        · simp [hx]
      simp [huv, hadj, hvu, G.mem_neighborFinset, hCross₁, hCross₂]
      ring
    · have hvu : ¬ G.Adj v u := fun h => hadj (G.adj_symm h)
      have hv_not_mem : v ∉ G.neighborFinset u := by
        intro h
        have hAdj : G.Adj u v := (G.mem_neighborFinset u v).mp h
        exact hadj hAdj
      have hCross₁ (x : V) :
          ({i ∈ G.neighborFinset u | i = v ∧ u = x}.card : ℝ) = 0 := by
        by_cases hx : u = x
        · subst x
          have hfilter : {i ∈ G.neighborFinset u | i = v} = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.notMem_empty]
            constructor
            · rintro ⟨hi, rfl⟩
              exact hv_not_mem hi
            · simp
          simp [hfilter]
        · have hfilter : {i ∈ G.neighborFinset u | i = v ∧ u = x} = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.notMem_empty]
            simp [hx]
          simp [hfilter]
      have hCross₂ (x : V) :
          ({i ∈ G.neighborFinset u | u = x ∧ i = v}.card : ℝ) = 0 := by
        by_cases hx : u = x
        · subst x
          have hfilter : {i ∈ G.neighborFinset u | i = v} = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.notMem_empty]
            constructor
            · rintro ⟨hi, rfl⟩
              exact hv_not_mem hi
            · simp
          simp [hfilter]
        · have hfilter : {i ∈ G.neighborFinset u | u = x ∧ i = v} = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.notMem_empty]
            simp [hx]
          simp [hfilter]
      simp [huv, hadj, hCross₁, hCross₂]

private theorem edgePart_private_inner (G : SimpleGraph V) [DecidableRel G.Adj]
    [G.LocallyFinite] (u v : V) :
    inner ℝ (edgePart G u)
      (lp.single (E := fun _ : CoordinateIndex V => ℝ) 2 (v, v) (1 : ℝ)) = 0 := by
  classical
  by_cases huv : u = v
  · subst v
    simp only [edgePart, sum_inner, inner_add_left, inner_single_basis,
      Prod.mk.injEq]
    apply Finset.sum_eq_zero
    intro w hw
    have hwu : w ≠ u := by
      intro h
      subst w
      exact G.notMem_neighborFinset_self u hw
    simp [hwu]
  · simp [edgePart, sum_inner, inner_add_left,
      inner_single_basis, huv]

private theorem private_inner_edgePart (G : SimpleGraph V) [DecidableRel G.Adj]
    [G.LocallyFinite] (u v : V) :
    inner ℝ
      (lp.single (E := fun _ : CoordinateIndex V => ℝ) 2 (u, u) (1 : ℝ))
      (edgePart G v) = 0 := by
  rw [inner_eq_zero_symm]
  exact edgePart_private_inner G v u

private theorem rawPoint_inner (G : SimpleGraph V) [DecidableRel G.Adj]
    [G.LocallyFinite] (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (u v : V) :
    inner ℝ (rawPoint G D u) (rawPoint G D v) =
      if u = v then 2 * (D + 1 : ℕ)
      else if G.Adj u v then 2 else 0 := by
  classical
  have hdeg (w : V) : (G.degree w : ℝ) ≤ D := by
    exact_mod_cast hD w
  have hrad (w : V) :
      0 ≤ (2 * (D + 1 : ℕ) : ℝ) - 2 * (G.degree w : ℝ) := by
    push_cast
    nlinarith [hdeg w]
  have hinner :
      inner ℝ (rawPoint G D u) (rawPoint G D v) =
        inner ℝ (edgePart G u) (edgePart G v) +
          Real.sqrt ((2 * (D + 1 : ℕ) : ℝ) - 2 * (G.degree u : ℝ)) *
            Real.sqrt ((2 * (D + 1 : ℕ) : ℝ) - 2 * (G.degree v : ℝ)) *
              (if u = v then 1 else 0) := by
    simp only [rawPoint, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, edgePart_private_inner, private_inner_edgePart,
      inner_single_basis, Prod.mk.injEq, and_self]
    ring
  by_cases huv : u = v
  · subst v
    rw [hinner, edgePart_inner]
    simp only [Real.mul_self_sqrt (hrad u)]
    push_cast
    ring
  · rw [hinner, edgePart_inner]
    simp [huv]

private theorem graphPoint_inner (G : SimpleGraph V) [DecidableRel G.Adj]
    [G.LocallyFinite] (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (u v : V) :
    inner ℝ (graphPoint G D u) (graphPoint G D v) =
      if u = v then 1 else if G.Adj u v then 1 / (D + 1 : ℝ) else 0 := by
  classical
  let B : ℝ := (D + 1 : ℕ)
  let a : ℝ := Real.sqrt (1 / (2 * B))
  have hscale : a * a = 1 / (2 * B) := by
    dsimp [a]
    exact Real.mul_self_sqrt (by positivity)
  have hB : B ≠ 0 := by positivity
  have hBadd : (D : ℝ) + 1 = B := by simp [B]
  change inner ℝ (a • rawPoint G D u) (a • rawPoint G D v) = _
  rw [real_inner_smul_left, real_inner_smul_right, rawPoint_inner G D hD]
  by_cases huv : u = v
  · subst v
    simp only [ite_true]
    push_cast
    rw [hBadd]
    change a * (a * (2 * B)) = 1
    calc
      _ = (a * a) * (2 * B) := by ring
      _ = (1 / (2 * B)) * (2 * B) := by rw [hscale]
      _ = 1 := by field_simp [hB]
  · simp only [ite_eq_right huv]
    by_cases hadj : G.Adj u v
    · simp only [ite_eq_left hadj]
      push_cast
      rw [hBadd]
      change a * (a * 2) = 1 / B
      calc
        _ = (a * a) * 2 := by ring
        _ = (1 / (2 * B)) * 2 := by rw [hscale]
        _ = 1 / B := by field_simp [hB]
    · simp only [ite_eq_right hadj]
      ring

public theorem graphPoint_unit_norm (G : SimpleGraph V) [DecidableRel G.Adj]
    [G.LocallyFinite] (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (v : V) :
    ‖graphPoint G D v‖ = 1 := by
  have hsq : ‖graphPoint G D v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, graphPoint_inner G D hD]
    simp
  nlinarith [norm_nonneg (graphPoint G D v)]

public theorem graphPoint_squared_distance (G : SimpleGraph V)
    [DecidableRel G.Adj] [G.LocallyFinite] (D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) (u v : V) (huv : u ≠ v) :
    ‖graphPoint G D u - graphPoint G D v‖ ^ 2 =
      if G.Adj u v then 2 - 2 / (D + 1 : ℝ) else 2 := by
  rw [norm_sub_sq_real, graphPoint_unit_norm G D hD u,
    graphPoint_unit_norm G D hD v, graphPoint_inner G D hD]
  simp only [huv, ite_false]
  by_cases hadj : G.Adj u v
  · simp [hadj]
    ring
  · simp [hadj]
    ring

public theorem graphPoint_threshold_iff_adj (G : SimpleGraph V)
    [DecidableRel G.Adj] [G.LocallyFinite] (D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) (u v : V) (huv : u ≠ v) :
    (G.Adj u v ↔
      ‖graphPoint G D u - graphPoint G D v‖ ^ 2 < 2 - 1 / (D + 1 : ℝ)) := by
  rw [graphPoint_squared_distance G D hD u v huv]
  have hpos : 0 < 1 / (D + 1 : ℝ) := by positivity
  by_cases hadj : G.Adj u v
  · simp only [hadj, ite_true]
    have hdiv : (D + 1 : ℝ)⁻¹ < 2 * (D + 1 : ℝ)⁻¹ := by
      calc
        _ < _ + _ := lt_add_of_pos_right _ (by positivity)
        _ = _ := by ring
    have hdist : 2 - 2 * (D + 1 : ℝ)⁻¹ < 2 - (D + 1 : ℝ)⁻¹ :=
      sub_lt_sub_left hdiv 2
    simpa [div_eq_mul_inv] using hdist
  · simp only [hadj, ite_false]
    have hlt : 2 - 1 / (D + 1 : ℝ) < 2 := sub_lt_self _ hpos
    exact ⟨False.elim, not_lt_of_ge hlt.le⟩

public theorem bounded_degree_squared_distance_threshold_max_margin (D : ℕ) :
    let edgeSquaredDistance : ℝ := 2 - 2 / (D + 1 : ℝ)
    let nonedgeSquaredDistance : ℝ := 2
    let threshold : ℝ := 2 - 1 / (D + 1 : ℝ)
    let margin : ℝ := 1 / (D + 1 : ℝ)
    min (threshold - edgeSquaredDistance) (nonedgeSquaredDistance - threshold) =
        margin ∧
      (∀ t : ℝ, min (t - edgeSquaredDistance) (nonedgeSquaredDistance - t) ≤ margin) ∧
      ∀ t : ℝ,
        min (t - edgeSquaredDistance) (nonedgeSquaredDistance - t) = margin →
          t = threshold := by
  dsimp
  constructor
  · rw [show (2 - 1 / (D + 1 : ℝ)) - (2 - 2 / (D + 1 : ℝ)) =
        1 / (D + 1 : ℝ) by ring,
      show 2 - (2 - 1 / (D + 1 : ℝ)) = 1 / (D + 1 : ℝ) by ring,
      min_self]
  constructor
  · intro t
    have hsum' : (t - (2 - 2 / (D + 1 : ℝ))) + (2 - t) =
        2 * (1 / (D + 1 : ℝ)) := by ring
    rcases le_total (t - (2 - 2 / (D + 1 : ℝ))) (2 - t) with h | h
    · rw [min_eq_left h]
      nlinarith [hsum']
    · rw [min_eq_right h]
      nlinarith [hsum']
  · intro t ht
    have hsum' : (t - (2 - 2 / (D + 1 : ℝ))) + (2 - t) =
        2 * (1 / (D + 1 : ℝ)) := by ring
    have hleft : 1 / (D + 1 : ℝ) ≤ t - (2 - 2 / (D + 1 : ℝ)) := by
      rw [← ht]
      exact min_le_left _ _
    have hright : 1 / (D + 1 : ℝ) ≤ 2 - t := by
      rw [← ht]
      exact min_le_right _ _
    nlinarith [hsum']

public theorem exists_bounded_degree_euclidean_representation (G : SimpleGraph V)
    [DecidableRel G.Adj] [G.LocallyFinite] (D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) :
    ∃ points : V → GraphHilbertSpace V,
      (∀ v, ‖points v‖ = 1) ∧
      ∀ u v, u ≠ v →
        (G.Adj u v ↔ ‖points u - points v‖ ^ 2 < 2 - 1 / (D + 1 : ℝ)) := by
  refine ⟨graphPoint G D, ?_, ?_⟩
  · exact graphPoint_unit_norm G D hD
  · intro u v huv
    exact graphPoint_threshold_iff_adj G D hD u v huv

private instance bottomGraphLocallyFinite :
    (⊥ : SimpleGraph ℕ).LocallyFinite := by
  intro v
  rw [SimpleGraph.neighborSet_bot]
  infer_instance

example :
    ∃ points : ℕ → GraphHilbertSpace ℕ,
      (∀ v, ‖points v‖ = 1) ∧
      ∀ u v, u ≠ v →
        ((⊥ : SimpleGraph ℕ).Adj u v ↔
          ‖points u - points v‖ ^ 2 < 2 - 1 / (0 + 1 : ℝ)) := by
  let G : SimpleGraph ℕ := ⊥
  have hD : ∀ v, G.degree v ≤ 0 := by
    intro v
    simp [G, SimpleGraph.degree]
  simpa [G] using
    (exists_bounded_degree_euclidean_representation (G := G) 0 hD)

end InfiniteEuclideanVR
