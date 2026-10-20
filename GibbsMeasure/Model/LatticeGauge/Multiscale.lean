/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Torus
public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Cayley
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.WeightedMetric
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Dist

/-!
# Multiscale geometry: nested domains, layers and the layer distance

Let `G` be a finite connected graph, the fine lattice (unit spacing), and let
`Ω 1 ⊇ Ω 2 ⊇ ⋯ ⊇ Ω k` be nested domains. The **layer** of a site is
`layer k Ω x = max {j ≤ k : x ∈ Ω j}`, and `0` outside `Ω 1` (`LatticeGauge.Multiscale.layer`):
the layer regions are `Λ_j = Ω_j ∖ Ω_{j+1}` for `1 ≤ j < k`, `Λ_k = Ω_k` and `Λ_0 = Ω_1ᶜ`. For a
blocking factor `L ≥ 1` a bond `(x, y)` costs `L ^ -max (j(x), j(y))` (`layerCost`), and the
**layer distance** `layerDist G L k Ω` is the weighted path metric of these costs
(`SimpleGraph.weightedDist`): a path pays `L ^ -j` per bond of layer `j`, so it measures lengths
in units of the local block size `L ^ j`. This is Bałaban's multiscale distance, CMP 96 (1984)
(2.46), on the fine lattice with `η = 1`; it is a pseudometric (`layerDist_triangle`,
`layerDist_comm`, `layerDist_self`).

The **separation** of the domains, CMP 96 (2.2) with `ϱ = R M`, is the hypothesis
`ϱ L ^ j < d_G(x, y)` for `x ∉ Ω j`, `y ∈ Ω (j + 1)`, `1 ≤ j < k`. Under it:

* `mul_sub_one_le_layerDist` (crossing layers, (2.60)):
  `(ϱ - 1) (|j(x) - j(y)| - 1)₊ ≤ d(x, y)`; every intermediate layer costs at least `ϱ - 1`. The
  proof is by the lower-bound principle (`SimpleGraph.Reachable.sub_le_weightedDist`) with the
  saturated distances to the complements `Ω_mᶜ` as test functions.
* `dist_le_of_layerDist_lt` (local comparison with the graph distance, the content of (2.48)):
  `d(x, z) < T` forces `d_G(x, z) ≤ T L ^ (j(x) + 1 + ⌊T / (ϱ - 1)⌋)`.
* `sum_filter_layerDist_lt_le` (volume of balls): if the graph has polynomial growth,
  `#{z : d_G(x, z) ≤ R} ≤ (2R + 1) ^ d`, and `2 d log L ≤ (a / 2) (ϱ - 1)`, then the ball
  `d(x, z) < T`, `T ≥ 1`, weighted by the inverse block volume `L ^ (-d j(z))`, has volume at most
  `(3T) ^ d L ^ (2d) exp (a T / 2)`.
* `sum_inv_pow_mul_exp_neg_layerDist_le` (Lemma 2.1, (2.61), fine-site form):
  `sup_x ∑_z L ^ (-d j(z)) exp (-a d(x, z)) ≤ C(d, L, a)`, uniformly in the volume, in `k` and in
  the domains, with `C(d, L, a) = 3 ^ d L ^ (2d) e ^ a ∑_n n ^ d e ^ (-a n / 2)`.
* `pow_apply_le` ((2.62), (2.63)): the chain sums of the kernel
  `K_b(x, z) = L ^ (-d j(z)) exp (-b d(x, z))`, `b ≥ a`, are entries of powers and obey
  `(K_b ^ n)(x, z) ≤ C(d, L, a) ^ n exp (-(b - a) d(x, z))`; `b = a` is (2.62).
* On the discrete torus `(ℤ/N)^ι` with its nearest-neighbour graph:
  `sum_inv_pow_mul_exp_neg_layerDist_le_torus`, with `d = #ι`.

Choices (where CMP 96 is not explicit, recorded): the contours of (2.46) are all
nearest-neighbour walks of the fine lattice, and a bond between two layers costs the smaller of
the two layer costs (`L ^ -max`); the distance lives on fine sites, the block labels of (2.46)
being its restriction to block representatives; the counting is by balls of the layer distance
instead of interface crossings, so the condition (2.59) becomes `2 d log L ≤ (a / 2) (ϱ - 1)` and
the constant `12 c₀(α / 2) ^ d` of (2.61) becomes `C(d, L, a)`. Only nestedness and separation
of the domains are used; that each `Ω_j` is a union of `j`-blocks is not needed here.
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal

namespace LatticeGauge.Multiscale

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {L ϱ : ℝ} {k : ℕ} {Ω : ℕ → Finset V}

/-! ### Layers and the layer distance -/

/-- The **layer** of a site for nested domains `Ω 1 ⊇ ⋯ ⊇ Ω k`: the largest `j ≤ k` with
`x ∈ Ω j`, and `0` if there is none (outside `Ω 1`). -/
def layer (k : ℕ) (Ω : ℕ → Finset V) (x : V) : ℕ :=
  Nat.findGreatest (fun j ↦ x ∈ Ω j) k

/-- The cost `L ^ -max (j(x), j(y))` of a bond between the layers of `x` and `y`. -/
noncomputable def layerCost (L : ℝ) (k : ℕ) (Ω : ℕ → Finset V) (x y : V) : ℝ :=
  L⁻¹ ^ max (layer k Ω x) (layer k Ω y)

variable (G) in
/-- The **layer distance** (multiscale distance): the weighted path metric of the bond costs
`L ^ -max (j(x), j(y))`. -/
noncomputable def layerDist (L : ℝ) (k : ℕ) (Ω : ℕ → Finset V) (x y : V) : ℝ :=
  G.weightedDist (layerCost L k Ω) x y

theorem layer_le (k : ℕ) (Ω : ℕ → Finset V) (x : V) : layer k Ω x ≤ k :=
  Nat.findGreatest_le k

theorem not_mem_of_layer_lt {x : V} {j : ℕ} (hj : layer k Ω x < j) (hjk : j ≤ k) : x ∉ Ω j :=
  Nat.findGreatest_is_greatest hj hjk

theorem mem_of_le_layer (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) {x : V} {j : ℕ}
    (hj : 1 ≤ j) (hjx : j ≤ layer k Ω x) : x ∈ Ω j := by
  have hk := layer_le k Ω x
  have hx : x ∈ Ω (layer k Ω x) := Nat.findGreatest_of_ne_zero (m := layer k Ω x) rfl (by omega)
  suffices ∀ t j, 1 ≤ j → j + t = layer k Ω x → x ∈ Ω j from
    this _ j hj (Nat.add_sub_cancel' hjx)
  intro t
  induction t with
  | zero => intro j _ hjt; rw [← hjt] at hx; simpa using hx
  | succ t ih =>
    intro j hj hjt
    exact hΩ j hj (by omega) (ih (j + 1) (by omega) (by omega))

/-- For nested domains, `x ∈ Ω j ↔ j ≤ layer k Ω x` for `1 ≤ j ≤ k`. -/
theorem mem_iff_le_layer (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) {x : V} {j : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) : x ∈ Ω j ↔ j ≤ layer k Ω x :=
  ⟨fun h ↦ Nat.le_findGreatest hjk h, mem_of_le_layer hΩ hj⟩

theorem layerCost_nonneg (hL : 0 ≤ L) (x y : V) : 0 ≤ layerCost L k Ω x y :=
  pow_nonneg (inv_nonneg.2 hL) _

theorem layerCost_comm (x y : V) : layerCost L k Ω x y = layerCost L k Ω y x := by
  simp [layerCost, max_comm]

theorem layerDist_nonneg (hL : 0 ≤ L) (x y : V) : 0 ≤ layerDist G L k Ω x y :=
  weightedDist_nonneg (layerCost_nonneg hL) x y

@[simp]
theorem layerDist_self (hL : 0 ≤ L) (x : V) : layerDist G L k Ω x x = 0 :=
  weightedDist_self (layerCost_nonneg hL) x

theorem layerDist_comm (hL : 0 ≤ L) (x y : V) :
    layerDist G L k Ω x y = layerDist G L k Ω y x :=
  weightedDist_comm (layerCost_nonneg hL) layerCost_comm x y

/-- **The triangle inequality** for the layer distance. -/
theorem layerDist_triangle (hG : G.Connected) (hL : 0 ≤ L) (x y z : V) :
    layerDist G L k Ω x z ≤ layerDist G L k Ω x y + layerDist G L k Ω y z :=
  hG.weightedDist_triangle (layerCost_nonneg hL) x y z

/-! ### Crossing layers -/

/-- **Crossing layers costs at least `ϱ - 1` per intermediate layer** (CMP 96 (2.60)): under the
separation `ϱ L ^ j < d_G(x, y)` for `x ∉ Ω j`, `y ∈ Ω (j + 1)`, `1 ≤ j < k`, with `ϱ, L ≥ 1`,
`(ϱ - 1) (|j(x) - j(y)| - 1)₊ ≤ d(x, y)`. -/
theorem mul_sub_one_le_layerDist (hG : G.Connected) (hL : 1 ≤ L) (hϱ : 1 ≤ ϱ)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * L ^ j < G.dist x y)
    (x y : V) :
    (ϱ - 1) * ((Nat.dist (layer k Ω x) (layer k Ω y) - 1 : ℕ) : ℝ) ≤ layerDist G L k Ω x y := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hLi0 : 0 ≤ L⁻¹ := inv_nonneg.2 hL0.le
  have hLi1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  -- the graph distance to the complement of `Ω m`
  let ρ : ℕ → V → ℕ := fun m v ↦ sInf ((G.dist v) '' {w | w ∉ Ω m})
  have hρ_le : ∀ m v w, w ∉ Ω m → ρ m v ≤ G.dist v w := fun m v w hw ↦ Nat.sInf_le ⟨w, hw, rfl⟩
  have hρ_mem : ∀ m v, (∃ w, w ∉ Ω m) → ∃ w, w ∉ Ω m ∧ ρ m v = G.dist v w := by
    rintro m v ⟨w, hw⟩
    obtain ⟨w', hw', h⟩ := Nat.sInf_mem (⟨_, w, hw, rfl⟩ : ((G.dist v) '' {w | w ∉ Ω m}).Nonempty)
    exact ⟨w', hw', h.symm⟩
  have hρ_empty : ∀ m v, (∀ w, w ∈ Ω m) → ρ m v = 0 := fun m v h ↦ by
    have : {w | w ∉ Ω m} = ∅ := Set.eq_empty_of_forall_notMem fun w hw ↦ hw (h w)
    simp only [ρ, this, Set.image_empty, Nat.sInf_empty]
  have hρ_zero : ∀ m v, v ∉ Ω m → ρ m v = 0 := fun m v hv ↦
    Nat.eq_zero_of_le_zero ((hρ_le m v v hv).trans_eq dist_self)
  have hρ_adj : ∀ m a b, G.Adj a b → ρ m a ≤ ρ m b + 1 := fun m a b hab ↦ by
    by_cases hne : ∃ w, w ∉ Ω m
    · obtain ⟨w, hw, hρw⟩ := hρ_mem m b hne
      calc ρ m a ≤ G.dist a w := hρ_le m a w hw
        _ ≤ G.dist a b + G.dist b w := hG.dist_triangle
        _ = ρ m b + 1 := by rw [dist_eq_one_iff_adj.2 hab, hρw, add_comm]
    · push Not at hne
      rw [hρ_empty m a hne]
      omega
  -- the saturated test functions
  let φ : ℕ → V → ℝ := fun m v ↦ min (ϱ - 1) (L⁻¹ ^ m * ρ m v)
  have hφ0 : ∀ m v, 0 ≤ φ m v := fun m v ↦ le_min (by linarith) (by positivity)
  have hφ1 : ∀ m v, φ m v ≤ ϱ - 1 := fun m v ↦ min_le_left _ _
  have hφ_out : ∀ m v, v ∉ Ω m → φ m v = 0 := fun m v hv ↦ by
    simp only [φ, hρ_zero m v hv, Nat.cast_zero, mul_zero]
    exact min_eq_right (by linarith)
  have hφ_empty : ∀ m v, (∀ w, w ∈ Ω m) → φ m v = 0 := fun m v h ↦ by
    simp only [φ, hρ_empty m v h, Nat.cast_zero, mul_zero]
    exact min_eq_right (by linarith)
  -- points of `Ω (m + 1)` and their neighbours are saturated for `φ m`
  have hφ_deep : ∀ m, 1 ≤ m → m < k → (∃ w, w ∉ Ω m) → ∀ v b, b ∈ Ω (m + 1) →
      (v = b ∨ G.Adj b v) → φ m v = ϱ - 1 := by
    intro m hm1 hmk hne v b hb hvb
    obtain ⟨w, hw, hρw⟩ := hρ_mem m b hne
    have hsepb : ϱ * L ^ m < ρ m b := by
      rw [hρw, SimpleGraph.dist_comm]
      exact_mod_cast hsep m hm1 hmk w hw b hb
    have hvb' : (ρ m b : ℝ) ≤ ρ m v + 1 := by
      rcases hvb with rfl | hbv
      · linarith
      · exact_mod_cast hρ_adj m b v hbv
    have hpow : L⁻¹ ^ m * L ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hL0.ne', one_pow]
    have hA1 : L⁻¹ ^ m ≤ 1 := pow_le_one₀ hLi0 hLi1
    have hA0 : 0 ≤ L⁻¹ ^ m := pow_nonneg hLi0 m
    refine min_eq_left ?_
    have : L⁻¹ ^ m * (ϱ * L ^ m - 1) ≤ L⁻¹ ^ m * ρ m v :=
      mul_le_mul_of_nonneg_left (by linarith) hA0
    have e : L⁻¹ ^ m * (ϱ * L ^ m - 1) = ϱ - L⁻¹ ^ m := by
      rw [mul_sub, mul_left_comm, hpow, mul_one, mul_one]
    linarith
  -- the test function and its Lipschitz property
  let F : V → ℝ := fun v ↦ ∑ m ∈ Icc 1 k, φ m v
  have hF : ∀ a b, G.Adj a b → F b - F a ≤ layerCost L k Ω a b := by
    intro a b hab
    set q := max (layer k Ω a) (layer k Ω b) with hq
    have hqk : q ≤ k := max_le (layer_le k Ω a) (layer_le k Ω b)
    have heq : ∀ m ∈ Icc 1 k, m ≠ q → φ m b - φ m a = 0 := by
      intro m hm hmq
      rw [mem_Icc] at hm
      rcases lt_or_gt_of_ne hmq with hlt | hgt
      · -- `m < q`: both ends are saturated (or `Ω m` is everything)
        by_cases hne : ∃ w, w ∉ Ω m
        · have hmk : m < k := hlt.trans_le hqk
          rcases le_max_iff.1 (show m + 1 ≤ q by omega) with ha | hb
          · have ha' := mem_of_le_layer hΩ (by omega) ha
            rw [hφ_deep m hm.1 hmk hne b a ha' (Or.inr hab),
              hφ_deep m hm.1 hmk hne a a ha' (Or.inl rfl), sub_self]
          · have hb' := mem_of_le_layer hΩ (by omega) hb
            rw [hφ_deep m hm.1 hmk hne b b hb' (Or.inl rfl),
              hφ_deep m hm.1 hmk hne a b hb' (Or.inr hab.symm), sub_self]
        · push Not at hne
          rw [hφ_empty m a hne, hφ_empty m b hne, sub_self]
      · -- `m > q`: both ends lie outside `Ω m`
        rw [hφ_out m a (not_mem_of_layer_lt (lt_of_le_of_lt (le_max_left _ _) hgt) hm.2),
          hφ_out m b (not_mem_of_layer_lt (lt_of_le_of_lt (le_max_right _ _) hgt) hm.2),
          sub_self]
    have hsum : F b - F a = ∑ m ∈ Icc 1 k, (φ m b - φ m a) := (sum_sub_distrib _ _).symm
    have hq_term : φ q b - φ q a ≤ L⁻¹ ^ q := by
      have h1 : |φ q b - φ q a| ≤ |L⁻¹ ^ q * ρ q b - L⁻¹ ^ q * ρ q a| := by
        have := abs_min_sub_min_le_max (ϱ - 1) (L⁻¹ ^ q * ρ q b) (ϱ - 1) (L⁻¹ ^ q * ρ q a)
        rwa [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at this
      have h2 : |(ρ q b : ℝ) - ρ q a| ≤ 1 := by
        rw [abs_le]
        have := hρ_adj q a b hab
        have := hρ_adj q b a hab.symm
        constructor
        · have : (ρ q a : ℝ) ≤ ρ q b + 1 := by exact_mod_cast hρ_adj q a b hab
          linarith
        · have : (ρ q b : ℝ) ≤ ρ q a + 1 := by exact_mod_cast hρ_adj q b a hab.symm
          linarith
      rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hLi0 q)] at h1
      calc φ q b - φ q a ≤ |φ q b - φ q a| := le_abs_self _
        _ ≤ L⁻¹ ^ q * |(ρ q b : ℝ) - ρ q a| := h1
        _ ≤ L⁻¹ ^ q * 1 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hLi0 q)
        _ = L⁻¹ ^ q := mul_one _
    rw [hsum, layerCost]
    by_cases hqm : q ∈ Icc 1 k
    · rw [sum_eq_single_of_mem q hqm heq]
      exact hq_term
    · rw [sum_eq_zero fun m hm ↦ heq m hm fun h ↦ hqm (h ▸ hm)]
      exact pow_nonneg hLi0 _
  -- the bound for `layer u ≤ layer v`
  have key : ∀ u v, layer k Ω u ≤ layer k Ω v →
      (ϱ - 1) * ((layer k Ω v - layer k Ω u - 1 : ℕ) : ℝ) ≤ layerDist G L k Ω u v := by
    intro u v huv
    set i := layer k Ω u
    set j := layer k Ω v
    have hjk : j ≤ k := layer_le k Ω v
    by_cases hij : i + 1 < j
    · refine le_trans ?_ ((hG u v).sub_le_weightedDist hF)
      have hterm_in : ∀ m ∈ Ioo i j, φ m v - φ m u = ϱ - 1 := by
        intro m hm
        rw [mem_Ioo] at hm
        have hu : u ∉ Ω m := not_mem_of_layer_lt hm.1 (by omega)
        rw [hφ_out m u hu, sub_zero,
          hφ_deep m (by omega) (by omega) ⟨u, hu⟩ v v
            (mem_of_le_layer hΩ (by omega) (by omega)) (Or.inl rfl)]
      have hterm_out : ∀ m ∈ Icc 1 k, m ∉ Ioo i j → 0 ≤ φ m v - φ m u := by
        intro m hm hmn
        rw [mem_Icc] at hm
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hmn
        rcases hmn with hmi | hjm
        · by_cases hne : ∃ w, w ∉ Ω m
          · rw [hφ_deep m hm.1 (by omega) hne v v (mem_of_le_layer hΩ (by omega) (by omega))
              (Or.inl rfl)]
            linarith [hφ1 m u]
          · push Not at hne
            rw [hφ_empty m u hne, hφ_empty m v hne, sub_self]
        · rw [hφ_out m u (not_mem_of_layer_lt (by omega) hm.2), sub_zero]
          exact hφ0 m v
      have hsub : Ioo i j ⊆ Icc 1 k := fun m hm ↦ by
        rw [mem_Ioo] at hm
        rw [mem_Icc]
        omega
      calc (ϱ - 1) * ((j - i - 1 : ℕ) : ℝ) = ∑ m ∈ Ioo i j, (φ m v - φ m u) := by
            rw [sum_congr rfl hterm_in, sum_const, Nat.card_Ioo, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ m ∈ Icc 1 k, (φ m v - φ m u) := sum_le_sum_of_subset_of_nonneg hsub hterm_out
        _ = F v - F u := sum_sub_distrib _ _
    · have : j - i - 1 = 0 := by omega
      rw [this, Nat.cast_zero, mul_zero]
      exact layerDist_nonneg hL0.le u v
  rcases le_total (layer k Ω x) (layer k Ω y) with hxy | hyx
  · rw [Nat.dist_eq_sub_of_le hxy]
    exact key x y hxy
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hyx, layerDist_comm hL0.le]
    exact key y x hyx

/-- **Sites within layer distance `T` lie within `1 + ⌊T / (ϱ - 1)⌋` layers.** -/
theorem natDist_layer_le_of_layerDist_lt (hG : G.Connected) (hL : 1 ≤ L) (hϱ : 1 < ϱ)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * L ^ j < G.dist x y)
    {x z : V} {T : ℝ} (hT : layerDist G L k Ω x z < T) :
    Nat.dist (layer k Ω x) (layer k Ω z) ≤ 1 + ⌊T / (ϱ - 1)⌋₊ := by
  have h := (mul_sub_one_le_layerDist hG hL hϱ.le hΩ hsep x z).trans_lt hT
  have hr : 0 < ϱ - 1 := by linarith
  have h' : ((Nat.dist (layer k Ω x) (layer k Ω z) - 1 : ℕ) : ℝ) ≤ T / (ϱ - 1) := by
    rw [le_div_iff₀ hr]
    linarith
  have := Nat.le_floor h'
  omega

/-- **Local comparison with the graph distance** (the content of CMP 96 (2.48)): if
`d(x, z) < T` then `d_G(x, z) ≤ T L ^ (j(x) + 1 + ⌊T / (ϱ - 1)⌋)`; a cheap path cannot reach
layers coarser than `j(x) + 1 + ⌊T / (ϱ - 1)⌋`. -/
theorem dist_le_of_layerDist_lt (hG : G.Connected) (hL : 1 ≤ L) (hϱ : 1 < ϱ)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * L ^ j < G.dist x y)
    {x z : V} {T : ℝ} (hT : layerDist G L k Ω x z < T) :
    (G.dist x z : ℝ) ≤ T * L ^ (layer k Ω x + 1 + ⌊T / (ϱ - 1)⌋₊) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hLi0 : 0 ≤ L⁻¹ := inv_nonneg.2 hL0.le
  have hLi1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  set M := layer k Ω x + 1 + ⌊T / (ϱ - 1)⌋₊
  obtain ⟨p, hp⟩ := (hG x z).exists_walk_weightedLength_lt hT
  have hsupp : ∀ v ∈ p.support, layer k Ω v ≤ M := fun v hv ↦ by
    have h := natDist_layer_le_of_layerDist_lt hG hL hϱ hΩ hsep
      ((weightedDist_le_weightedLength_of_mem_support (layerCost_nonneg hL0.le) p hv).trans_lt hp)
    simp only [Nat.dist] at h
    omega
  have hcost : ∀ d ∈ p.darts, L⁻¹ ^ M ≤ layerCost L k Ω d.fst d.snd := fun d hd ↦
    pow_le_pow_of_le_one hLi0 hLi1 (max_le (hsupp _ (p.dart_fst_mem_support_of_mem_darts hd))
      (hsupp _ (p.dart_snd_mem_support_of_mem_darts hd)))
  have hlen := (p.mul_length_le_weightedLength hcost).trans hp.le
  have hLM : 0 < L ^ M := pow_pos hL0 M
  calc (G.dist x z : ℝ) ≤ p.length := by exact_mod_cast dist_le p
    _ = L⁻¹ ^ M * p.length * L ^ M := by
        rw [mul_comm (L⁻¹ ^ M), mul_assoc, ← mul_pow, inv_mul_cancel₀ hL0.ne', one_pow, mul_one]
    _ ≤ T * L ^ M := mul_le_mul_of_nonneg_right hlen hLM.le

/-! ### Volumes of balls and the summation lemma -/

variable [Fintype V]

/-- **Volume of the balls of the layer distance.** If the graph has polynomial growth,
`#{z : d_G(x, z) ≤ R} ≤ (2R + 1) ^ d`, and `2 d log L ≤ (a / 2) (ϱ - 1)`, then for `T ≥ 1` the ball
`d(x, z) < T` weighted by the inverse block volume `L ^ (-d j(z))` has volume at most
`(3T) ^ d L ^ (2d) exp (a T / 2)`. -/
theorem sum_filter_layerDist_lt_le (hG : G.Connected) (hL : 1 ≤ L) (hϱ : 1 < ϱ)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * L ^ j < G.dist x y) {d : ℕ}
    (hgrowth : ∀ x (R : ℕ), (univ.filter fun z ↦ G.dist x z ≤ R).card ≤ (2 * R + 1) ^ d)
    {a : ℝ} (hcond : 2 * d * Real.log L ≤ a / 2 * (ϱ - 1)) (x : V) {T : ℝ} (hT : 1 ≤ T) :
    ∑ z ∈ univ.filter (fun z ↦ layerDist G L k Ω x z < T), (L ^ (d * layer k Ω z))⁻¹ ≤
      (3 * T) ^ d * L ^ (2 * d) * Real.exp (a / 2 * T) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hr : 0 < ϱ - 1 := by linarith
  set j := layer k Ω x
  set q := ⌊T / (ϱ - 1)⌋₊
  set M := j + 1 + q
  set jlo := j - (1 + q)
  set R := ⌊T * L ^ M⌋₊
  set S := univ.filter (fun z ↦ layerDist G L k Ω x z < T)
  have hS : ∀ z ∈ S, G.dist x z ≤ R ∧ jlo ≤ layer k Ω z := fun z hz ↦ by
    rw [mem_filter] at hz
    refine ⟨Nat.le_floor (dist_le_of_layerDist_lt hG hL hϱ hΩ hsep hz.2), ?_⟩
    have h := natDist_layer_le_of_layerDist_lt hG hL hϱ hΩ hsep hz.2
    simp only [Nat.dist] at h
    omega
  have hcard : (S.card : ℝ) ≤ (2 * R + 1) ^ d := by
    have : S.card ≤ (univ.filter fun z ↦ G.dist x z ≤ R).card :=
      card_le_card fun z hz ↦ mem_filter.2 ⟨mem_univ z, (hS z hz).1⟩
    exact_mod_cast this.trans (hgrowth x R)
  have hw : ∀ z ∈ S, (L ^ (d * layer k Ω z))⁻¹ ≤ (L ^ (d * jlo))⁻¹ := fun z hz ↦
    inv_anti₀ (pow_pos hL0 _) (pow_le_pow_right₀ hL (Nat.mul_le_mul_left d (hS z hz).2))
  have hTL : 1 ≤ T * L ^ M := one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ hL)
  have hR : (2 * R + 1 : ℝ) ≤ 3 * (T * L ^ M) := by
    have : (R : ℝ) ≤ T * L ^ M := Nat.floor_le (by linarith)
    linarith
  have hM : M ≤ jlo + (2 + 2 * q) := by omega
  have hq : (q : ℝ) ≤ T / (ϱ - 1) := Nat.floor_le (div_nonneg (by linarith) hr.le)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hexp : L ^ (2 * q * d) ≤ Real.exp (a / 2 * T) := by
    rw [← Real.exp_log (pow_pos hL0 _), Real.log_pow, Real.exp_le_exp]
    push_cast
    calc 2 * (q : ℝ) * d * Real.log L = (2 * d * Real.log L) * q := by ring
      _ ≤ (2 * d * Real.log L) * (T / (ϱ - 1)) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ (a / 2 * (ϱ - 1)) * (T / (ϱ - 1)) :=
          mul_le_mul_of_nonneg_right hcond (div_nonneg (by linarith) hr.le)
      _ = a / 2 * T := by field_simp
  calc ∑ z ∈ S, (L ^ (d * layer k Ω z))⁻¹ ≤ ∑ _z ∈ S, (L ^ (d * jlo))⁻¹ := sum_le_sum hw
    _ = S.card * (L ^ (d * jlo))⁻¹ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (3 * (T * L ^ M)) ^ d * (L ^ (d * jlo))⁻¹ := by
        gcongr
        exact hcard.trans (pow_le_pow_left₀ (by positivity) hR d)
    _ = (3 * T) ^ d * (L ^ (d * M) * (L ^ (d * jlo))⁻¹) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm M d]
        ring
    _ ≤ (3 * T) ^ d * L ^ (d * (2 + 2 * q)) := by
        gcongr
        rw [mul_inv_le_iff₀ (pow_pos hL0 _), ← pow_add]
        exact pow_le_pow_right₀ hL ((Nat.mul_le_mul_left d hM).trans_eq (by ring))
    _ = (3 * T) ^ d * L ^ (2 * d) * L ^ (2 * q * d) := by
        rw [mul_assoc, ← pow_add]
        congr 2
        ring
    _ ≤ (3 * T) ^ d * L ^ (2 * d) * Real.exp (a / 2 * T) := by gcongr

/-- **The summation lemma of the layer distance** (CMP 96 Lemma 2.1, (2.61), fine-site form).
If the graph has polynomial growth, `#{z : d_G(x, z) ≤ R} ≤ (2R + 1) ^ d`, the domains are nested
and separated with `ϱ > 1`, `L ≥ 1`, `a > 0` and `2 d log L ≤ (a / 2) (ϱ - 1)`, then
`∑_z L ^ (-d j(z)) exp (-a d(x, z)) ≤ 3 ^ d L ^ (2d) e ^ a ∑_n n ^ d e ^ (-a n / 2)` for every `x`,
uniformly in the volume, the number of layers and the domains. -/
theorem sum_inv_pow_mul_exp_neg_layerDist_le (hG : G.Connected) (hL : 1 ≤ L) (hϱ : 1 < ϱ)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * L ^ j < G.dist x y) {d : ℕ}
    (hgrowth : ∀ x (R : ℕ), (univ.filter fun z ↦ G.dist x z ≤ R).card ≤ (2 * R + 1) ^ d)
    {a : ℝ} (ha : 0 < a) (hcond : 2 * d * Real.log L ≤ a / 2 * (ϱ - 1)) (x : V) :
    ∑ z, (L ^ (d * layer k Ω z))⁻¹ * Real.exp (-(a * layerDist G L k Ω x z)) ≤
      3 ^ d * L ^ (2 * d) * Real.exp a * ∑' n : ℕ, (n : ℝ) ^ d * Real.exp (-(a / 2) * n) := by
  have hL0 : (0 : ℝ) < L := by linarith
  set D := fun z ↦ layerDist G L k Ω x z
  set N : V → ℕ := fun z ↦ ⌊D z⌋₊ + 1
  set C₀ := 3 ^ d * L ^ (2 * d) * Real.exp a
  set g : ℕ → ℝ := fun n ↦ (n : ℝ) ^ d * Real.exp (-(a / 2) * n)
  have hg : Summable g := Real.summable_pow_mul_exp_neg_nat_mul d (by linarith)
  have hg0 : ∀ n, 0 ≤ g n := fun n ↦ by positivity
  have hfib := sum_fiberwise_of_maps_to (s := univ) (t := univ.image N) (g := N)
    (fun z _ ↦ mem_image_of_mem N (mem_univ z))
    (fun z ↦ (L ^ (d * layer k Ω z))⁻¹ * Real.exp (-(a * D z)))
  rw [← hfib]
  have hN1 : ∀ z, D z < (N z : ℝ) := fun z ↦ by
    change D z < ((⌊D z⌋₊ + 1 : ℕ) : ℝ)
    push_cast
    exact Nat.lt_floor_add_one _
  have hN2 : ∀ z, (N z : ℝ) - 1 ≤ D z := fun z ↦ by
    change ((⌊D z⌋₊ + 1 : ℕ) : ℝ) - 1 ≤ D z
    push_cast
    rw [add_sub_cancel_right]
    exact Nat.floor_le (layerDist_nonneg hL0.le x z)
  have hshell : ∀ n ∈ univ.image N, ∑ z ∈ univ with N z = n,
      (L ^ (d * layer k Ω z))⁻¹ * Real.exp (-(a * D z)) ≤ C₀ * g n := by
    intro n hn
    obtain ⟨z₀, -, hz₀⟩ := mem_image.1 hn
    have hn1' : 1 ≤ n := hz₀ ▸ Nat.le_add_left 1 _
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1'
    calc ∑ z ∈ univ with N z = n, (L ^ (d * layer k Ω z))⁻¹ * Real.exp (-(a * D z))
        ≤ ∑ z ∈ univ with N z = n, (L ^ (d * layer k Ω z))⁻¹ * Real.exp (-(a * (n - 1))) := by
          refine sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
            (inv_nonneg.2 (pow_pos hL0 _).le)
          rw [mem_filter] at hz
          have := hN2 z
          rw [hz.2] at this
          nlinarith
      _ = (∑ z ∈ univ with N z = n, (L ^ (d * layer k Ω z))⁻¹) * Real.exp (-(a * (n - 1))) :=
          (sum_mul _ _ _).symm
      _ ≤ (∑ z ∈ univ.filter (fun z ↦ D z < n), (L ^ (d * layer k Ω z))⁻¹) *
            Real.exp (-(a * (n - 1))) := by
          refine mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ ↦
            inv_nonneg.2 (pow_pos hL0 _).le) (Real.exp_pos _).le
          intro z hz
          rw [mem_filter] at hz ⊢
          refine ⟨hz.1, ?_⟩
          have := hN1 z
          rwa [hz.2] at this
      _ ≤ (3 * n) ^ d * L ^ (2 * d) * Real.exp (a / 2 * n) * Real.exp (-(a * (n - 1))) :=
          mul_le_mul_of_nonneg_right
            (sum_filter_layerDist_lt_le hG hL hϱ hΩ hsep hgrowth hcond x hn1) (Real.exp_pos _).le
      _ = C₀ * g n := by
          change _ = 3 ^ d * L ^ (2 * d) * Real.exp a * ((n : ℝ) ^ d * Real.exp (-(a / 2) * n))
          have he : Real.exp (a / 2 * n) * Real.exp (-(a * (n - 1))) =
              Real.exp a * Real.exp (-(a / 2) * n) := by
            rw [← Real.exp_add, ← Real.exp_add]
            ring_nf
          rw [mul_pow, mul_assoc _ (Real.exp (a / 2 * n)), he]
          ring
  calc ∑ n ∈ univ.image N, ∑ z ∈ univ with N z = n,
        (L ^ (d * layer k Ω z))⁻¹ * Real.exp (-(a * D z))
      ≤ ∑ n ∈ univ.image N, C₀ * g n := sum_le_sum hshell
    _ = C₀ * ∑ n ∈ univ.image N, g n := (mul_sum _ _ _).symm
    _ ≤ C₀ * ∑' n, g n :=
        mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ fun n _ ↦ hg0 n) (by positivity)

/-! ### Chain sums -/

/-- **Chain sums of the layer kernel** (CMP 96 (2.62), (2.63)). Under the hypotheses of
`sum_inv_pow_mul_exp_neg_layerDist_le` with rate `a`, for `b ≥ a` the kernel
`K_b(x, z) = L ^ (-d j(z)) exp (-b d(x, z))` has `n`-fold chain sums
`(K_b ^ n)(x, z) ≤ C(d, L, a) ^ n exp (-(b - a) d(x, z))`; `b = a` gives
`(K_a ^ n)(x, z) ≤ C ^ n`. -/
theorem pow_apply_le (hG : G.Connected) (hL : 1 ≤ L) (hϱ : 1 < ϱ)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * L ^ j < G.dist x y) {d : ℕ}
    (hgrowth : ∀ x (R : ℕ), (univ.filter fun z ↦ G.dist x z ≤ R).card ≤ (2 * R + 1) ^ d)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hcond : 2 * d * Real.log L ≤ a / 2 * (ϱ - 1)) (n : ℕ)
    (x z : V) :
    ((Matrix.of fun x z ↦ (L ^ (d * layer k Ω z))⁻¹ *
        Real.exp (-(b * layerDist G L k Ω x z))) ^ n) x z ≤
      (3 ^ d * L ^ (2 * d) * Real.exp a * ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(a / 2) * m)) ^ n *
        Real.exp (-((b - a) * layerDist G L k Ω x z)) := by
  have hL0 : (0 : ℝ) < L := by linarith
  set C := 3 ^ d * L ^ (2 * d) * Real.exp a * ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(a / 2) * m)
  have hC : 0 ≤ C := by
    have : 0 ≤ ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(a / 2) * m) :=
      tsum_nonneg fun m ↦ by positivity
    positivity
  set K : Matrix V V ℝ := Matrix.of fun x z ↦ (L ^ (d * layer k Ω z))⁻¹ *
    Real.exp (-(b * layerDist G L k Ω x z)) with hK_def
  set w := Matrix.expWeight (b - a) (layerDist G L k Ω)
  have hrow : Matrix.weightedRowNorm w K ≤ C.toNNReal := by
    refine Matrix.weightedRowNorm_le_iff.2 fun y ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ hC]
    refine le_trans (le_of_eq (sum_congr rfl fun u _ ↦ ?_))
      (sum_inv_pow_mul_exp_neg_layerDist_le hG hL hϱ hΩ hsep hgrowth ha hcond y)
    rw [NNReal.coe_mul, Matrix.coe_expWeight, coe_nnnorm, Real.norm_eq_abs, hK_def,
      Matrix.of_apply,
      abs_of_nonneg (by positivity), mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hw1 : ∀ y, w y y ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, Matrix.coe_expWeight, layerDist_self hL0.le, mul_zero,
      Real.exp_zero, NNReal.coe_one]
  have hwmul : ∀ y u v, w y v ≤ w y u * w u v :=
    Matrix.expWeight_le_mul (by linarith) (layerDist_triangle hG hL0.le)
  have hpow := (Matrix.weightedRowNorm_pow_le hw1 hwmul K n).trans
    (pow_le_pow_left₀ zero_le hrow n)
  have hent := (Matrix.nnnorm_le_weightedRowNorm_div x z (Matrix.expWeight_ne_zero _ _ x z)
    (A := K ^ n)).trans (div_le_div_of_nonneg_right hpow zero_le)
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_div, NNReal.coe_pow, Real.coe_toNNReal _ hC,
    Matrix.coe_expWeight] at hent
  calc (K ^ n) x z ≤ ‖(K ^ n) x z‖ := Real.le_norm_self _
    _ ≤ C ^ n / Real.exp ((b - a) * layerDist G L k Ω x z) := hent
    _ = C ^ n * Real.exp (-((b - a) * layerDist G L k Ω x z)) := by
        rw [Real.exp_neg, div_eq_mul_inv]

/-! ### The discrete torus -/

/-- **The summation lemma on the discrete torus** `(ℤ/N)^ι` with its nearest-neighbour graph:
for nested separated domains, `ϱ > 1`, `L ≥ 1`, `a > 0` and `2 #ι log L ≤ (a / 2) (ϱ - 1)`,
`∑_z L ^ (-#ι j(z)) exp (-a d(x, z)) ≤ 3 ^ #ι L ^ (2 #ι) e ^ a ∑_n n ^ #ι e ^ (-a n / 2)`, uniformly
in `N`. -/
theorem sum_inv_pow_mul_exp_neg_layerDist_le_torus {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} [NeZero N] {Ω : ℕ → Finset (ι → ZMod N)} (hL : 1 ≤ L) (hϱ : 1 < ϱ)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * L ^ j < (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod N))).dist x y)
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 2 * (ϱ - 1))
    (x : ι → ZMod N) :
    ∑ z, (L ^ (Fintype.card ι * layer k Ω z))⁻¹ * Real.exp (-(a *
        layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod N))) L k Ω x z)) ≤
      3 ^ Fintype.card ι * L ^ (2 * Fintype.card ι) * Real.exp a *
        ∑' n : ℕ, (n : ℝ) ^ Fintype.card ι * Real.exp (-(a / 2) * n) := by
  have hG := addCayley_connected (CubicalCochain.closure_range_single_zmod fun _ : ι ↦ N)
  exact sum_inv_pow_mul_exp_neg_layerDist_le hG hL hϱ hΩ hsep
    (fun y R ↦ card_filter_dist_le_addCayley hG y R) ha hcond x

end LatticeGauge.Multiscale
