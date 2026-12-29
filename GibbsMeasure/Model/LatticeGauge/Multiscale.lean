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
public import GibbsMeasure.Model.LatticeGauge.Block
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
* On the discrete torus `(ℤ/n)^ι` with its nearest-neighbour graph:
  `sum_inv_pow_mul_exp_neg_layerDist_le_torus`, with `d = #ι`.

**Blocks** (CMP 96 (2.1)–(2.4)). On the torus, the block of side `L ^ j` of `x` is recorded by its
corner `blockCorner L j x` (coordinates rounded down to multiples of `L ^ j`); these are the
blocks of `torusBlockIndex` (`blockCorner_eq_iff_torusBlockIndex_eq`). If each `Ω j` is a union
of blocks of side `L ^ j`, the layer is constant on the block of side `L ^ j(x)` of `x`
(`layer_eq_of_blockCorner_eq`): the layer regions are unions of blocks of their own size, the
block labels of layer `j` being the representatives `layerCorner L k Ω y = y`. Each such block has
`(L ^ j) ^ #ι` sites when `L ^ j ∣ n` (`card_filter_blockCorner_eq`) and lies within layer
distance `#ι` of its label (`layerDist_layerCorner_le`). Hence the block-label form of (2.61):
`sum_exp_neg_layerDist_layerCorner_le`, `∑_{y label} exp (-a d(x, y)) ≤ e ^ (a #ι) C(#ι, L, a)`.

**The finest scale** (research note rs100 §4.2a): every bond costs at least `L ^ -k`, so
`L ^ -k d_G ≤ d` (`pow_mul_dist_le_layerDist`), and on block labels of the torus
`L ^ -k d_𝕋(x, y) - 2 #ι ≤ d(r(x), r(y))` (`pow_mul_dist_sub_le_layerDist_layerCorner`, (4.5a)).

Choices (where CMP 96 is not explicit, recorded): the contours of (2.46) are all
nearest-neighbour walks of the fine lattice, and a bond between two layers costs the smaller of
the two layer costs (`L ^ -max`); the distance lives on fine sites and the block labels are block
corners (CMP 96 does not fix centre or corner); the counting is by balls of the layer distance
instead of interface crossings, so the condition (2.59) becomes `2 d log L ≤ (a / 2) (ϱ - 1)` and
the constant `12 c₀(α / 2) ^ d` of (2.61) becomes `C(d, L, a)` (times `e ^ (a #ι)` for labels).
The fine-site results use only nestedness and separation of the domains; the block-label form
also uses that each `Ω j` is a union of blocks of side `L ^ j` and that `L ^ k ∣ n`. The
condition that `Ω_j^{(j)}` is a union of big blocks of side `M` in (2.2) is not used.
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal

namespace LatticeGauge.Multiscale

section Graph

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

/-- **The layer distance dominates the finest-scale graph distance**: for `L ≥ 1` every bond costs
at least `L ^ -k`, so `L ^ -k d_G(x, y) ≤ d(x, y)`; with the fine mesh `ξ = L ^ -k` this is
`d ≥ ξ d_G` (research note rs100 §4.2a). -/
theorem pow_mul_dist_le_layerDist (hL : 1 ≤ L) (x y : V) :
    L⁻¹ ^ k * G.dist x y ≤ layerDist G L k Ω x y := by
  have hLi : 0 ≤ L⁻¹ := inv_nonneg.2 (by linarith)
  refine mul_dist_le_weightedDist (c := layerCost L k Ω) (m := L⁻¹ ^ k) (pow_nonneg hLi k)
    (fun u v _ ↦ ?_) x y
  exact pow_le_pow_of_le_one hLi (inv_le_one_of_one_le₀ hL)
    (max_le (layer_le k Ω u) (layer_le k Ω v))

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

end Graph

/-! ### The discrete torus -/

section Torus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {ϱ : ℝ} {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The summation lemma on the discrete torus** `(ℤ/n)^ι` with its nearest-neighbour graph:
for nested separated domains, `ϱ > 1`, `L ≥ 1`, `a > 0` and `2 #ι log L ≤ (a / 2) (ϱ - 1)`,
`∑_z L ^ (-#ι j(z)) exp (-a d(x, z)) ≤ 3 ^ #ι L ^ (2 #ι) e ^ a ∑_n n ^ #ι e ^ (-a n / 2)`, uniformly
in `n`. -/
theorem sum_inv_pow_mul_exp_neg_layerDist_le_torus {L : ℝ} (hL : 1 ≤ L) (hϱ : 1 < ϱ)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * L ^ j < (𝕋).dist x y)
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 2 * (ϱ - 1))
    (x : ι → ZMod n) :
    ∑ z, (L ^ (Fintype.card ι * layer k Ω z))⁻¹ * Real.exp (-(a * layerDist 𝕋 L k Ω x z)) ≤
      3 ^ Fintype.card ι * L ^ (2 * Fintype.card ι) * Real.exp a *
        ∑' m : ℕ, (m : ℝ) ^ Fintype.card ι * Real.exp (-(a / 2) * m) := by
  have hG := addCayley_connected (CubicalCochain.closure_range_single_zmod fun _ : ι ↦ n)
  exact sum_inv_pow_mul_exp_neg_layerDist_le hG hL hϱ hΩ hsep
    (fun y R ↦ card_filter_dist_le_addCayley hG y R) ha hcond x

/-! ### Blocks of the torus and the block-label form of the summation lemma -/

/-- The **corner of the `j`-block** of `x` on the torus `(ℤ/n)^ι`: the coordinates rounded down to
multiples of `L ^ j`. Two sites lie in the same block of side `L ^ j` iff their corners agree
(`blockCorner_eq_iff`, and `blockCorner_eq_iff_torusBlockIndex_eq` for `torusBlockIndex`). -/
def blockCorner (L j : ℕ) (x : ι → ZMod n) : ι → ZMod n :=
  fun μ ↦ (((x μ).val / L ^ j * L ^ j : ℕ) : ZMod n)

omit [Fintype ι] [DecidableEq ι] in
theorem val_blockCorner (L j : ℕ) (x : ι → ZMod n) (μ : ι) :
    (blockCorner L j x μ).val = (x μ).val / L ^ j * L ^ j :=
  ZMod.val_natCast_of_lt ((Nat.div_mul_le_self _ _).trans_lt (ZMod.val_lt _))

omit [Fintype ι] [DecidableEq ι] in
theorem blockCorner_eq_iff {L j : ℕ} (hL : 0 < L) {x y : ι → ZMod n} :
    blockCorner L j x = blockCorner L j y ↔ ∀ μ, (x μ).val / L ^ j = (y μ).val / L ^ j := by
  constructor
  · intro h μ
    have := congrArg ZMod.val (congrFun h μ)
    rw [val_blockCorner, val_blockCorner] at this
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hL j) this
  · intro h
    funext μ
    simp only [blockCorner, h μ]

omit [Fintype ι] [DecidableEq ι] in
theorem blockCorner_blockCorner {L : ℕ} (hL : 0 < L) (j : ℕ) (x : ι → ZMod n) :
    blockCorner L j (blockCorner L j x) = blockCorner L j x := by
  rw [blockCorner_eq_iff hL]
  intro μ
  rw [val_blockCorner, Nat.mul_div_cancel _ (pow_pos hL j)]

omit [Fintype ι] [DecidableEq ι] in
/-- Sites in the same block of side `L ^ j` lie in the same block of side `L ^ i`, `j ≤ i`. -/
theorem blockCorner_eq_of_le {L : ℕ} (hL : 0 < L) {i j : ℕ} (hji : j ≤ i) {x y : ι → ZMod n}
    (h : blockCorner L j x = blockCorner L j y) : blockCorner L i x = blockCorner L i y := by
  rw [blockCorner_eq_iff hL] at h ⊢
  intro μ
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hji
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h μ]

omit [Fintype ι] [DecidableEq ι] in
/-- **The blocks are those of `torusBlockIndex`**: on `(ℤ/(L ^ j N))^ι`, two sites have the same
`j`-block corner iff they have the same block index of side `L ^ j`. -/
theorem blockCorner_eq_iff_torusBlockIndex_eq {L j N : ℕ} (hL : 0 < L) [NeZero N]
    {x y : ι → ZMod (L ^ j * N)} :
    blockCorner L j x = blockCorner L j y ↔
      torusBlockIndex (L ^ j) N x = torusBlockIndex (L ^ j) N y := by
  have : NeZero (L ^ j) := ⟨(pow_pos hL j).ne'⟩
  rw [blockCorner_eq_iff hL, funext_iff]
  refine forall_congr' fun μ ↦ ?_
  rw [← (ZMod.val_injective N).eq_iff, val_torusBlockIndex, val_torusBlockIndex]

omit [DecidableEq ι] in
/-- **Layers are constant on blocks of their own size.** If the domains are nested and each `Ω j`,
`1 ≤ j ≤ k`, is a union of blocks of side `L ^ j`, every site of the `j(x)`-block of `x` has
layer `j(x)`. -/
theorem layer_eq_of_blockCorner_eq {L : ℕ} (hL : 0 < L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) {x y : ι → ZMod n}
    (h : blockCorner L (layer k Ω x) x = blockCorner L (layer k Ω x) y) :
    layer k Ω y = layer k Ω x := by
  set j := layer k Ω x
  have hjk : j ≤ k := layer_le k Ω x
  have hout : ∀ i, j < i → i ≤ k → y ∉ Ω i := fun i hji hik hy ↦ not_mem_of_layer_lt hji hik
    (hblock i (by omega) hik y x (blockCorner_eq_of_le hL hji.le h).symm hy)
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    exact hout _ hlt (layer_le k Ω y) (mem_of_le_layer hΩ (by omega) le_rfl)
  · rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]
      exact Nat.zero_le _
    · exact Nat.le_findGreatest hjk (hblock j hpos hjk x y h (mem_of_le_layer hΩ hpos le_rfl))

/-- The **block representative** of `x`: the corner of its block of the size of its own layer,
`L ^ j(x)`. -/
def layerCorner (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (x : ι → ZMod n) : ι → ZMod n :=
  blockCorner L (layer k Ω x) x

omit [DecidableEq ι] in
theorem layer_layerCorner {L : ℕ} (hL : 0 < L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) (x : ι → ZMod n) :
    layer k Ω (layerCorner L k Ω x) = layer k Ω x :=
  layer_eq_of_blockCorner_eq hL hΩ hblock (blockCorner_blockCorner hL _ x).symm

omit [DecidableEq ι] in
theorem layerCorner_layerCorner {L : ℕ} (hL : 0 < L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) (x : ι → ZMod n) :
    layerCorner L k Ω (layerCorner L k Ω x) = layerCorner L k Ω x := by
  rw [layerCorner, layer_layerCorner hL hΩ hblock, layerCorner, blockCorner_blockCorner hL]

omit [DecidableEq ι] in
/-- The block of a representative `y` is the set of sites represented by `y`. -/
theorem layerCorner_eq_iff {L : ℕ} (hL : 0 < L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) {x y : ι → ZMod n} (hy : layerCorner L k Ω y = y) :
    layerCorner L k Ω x = y ↔ blockCorner L (layer k Ω y) x = blockCorner L (layer k Ω y) y := by
  constructor
  · rintro rfl
    rw [layer_layerCorner hL hΩ hblock, layerCorner, blockCorner_blockCorner hL]
  · intro h
    have hlx := layer_eq_of_blockCorner_eq hL hΩ hblock h.symm
    rw [layerCorner, hlx, h]
    exact hy

/-- **A block of side `L ^ j` has `(L ^ j) ^ #ι` sites** when `L ^ j` divides the side `n`. -/
theorem card_filter_blockCorner_eq {L j : ℕ} (hL : 0 < L) (hLn : L ^ j ∣ n) (c : ι → ZMod n) :
    (univ.filter fun x ↦ blockCorner L j x = blockCorner L j c).card =
      (L ^ j) ^ Fintype.card ι := by
  have hb : 0 < L ^ j := pow_pos hL j
  have hcoord : ∀ μ, (univ.filter fun v : ZMod n ↦ v.val / L ^ j = (c μ).val / L ^ j).card =
      L ^ j := by
    intro μ
    set q := (c μ).val / L ^ j
    set B := q * L ^ j
    have hqn : B + L ^ j ≤ n := by
      obtain ⟨r, hr⟩ := hLn
      have h1 : B < L ^ j * r := by
        have := Nat.div_mul_le_self (c μ).val (L ^ j)
        have := ZMod.val_lt (c μ)
        simp only [B, q]
        omega
      have h2 : q < r := by
        rw [mul_comm] at h1
        exact Nat.lt_of_mul_lt_mul_right h1
      calc B + L ^ j = (q + 1) * L ^ j := by simp only [B]; ring
        _ ≤ r * L ^ j := Nat.mul_le_mul_right _ h2
        _ = n := by rw [hr, mul_comm]
    have hS : (univ.filter fun v : ZMod n ↦ v.val / L ^ j = q) =
        (Ico B (B + L ^ j)).image (fun m : ℕ ↦ (m : ZMod n)) := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_Ico]
      constructor
      · intro hv
        refine ⟨v.val, ?_, ZMod.natCast_zmod_val v⟩
        rw [Nat.div_eq_iff hb] at hv
        simp only [B]
        omega
      · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
        rw [ZMod.val_natCast_of_lt (by omega), Nat.div_eq_iff hb]
        simp only [B] at hm1 hm2
        omega
    rw [hS, card_image_of_injOn, Nat.card_Ico, Nat.add_sub_cancel_left]
    intro m hm m' hm' hmm'
    rw [coe_Ico, Set.mem_Ico] at hm hm'
    have := congrArg ZMod.val hmm'
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have hpi : (univ.filter fun x ↦ blockCorner L j x = blockCorner L j c) =
      Fintype.piFinset fun μ ↦ univ.filter fun v : ZMod n ↦ v.val / L ^ j = (c μ).val / L ^ j := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, blockCorner_eq_iff hL]
  rw [hpi, Fintype.card_piFinset, prod_congr rfl fun μ _ ↦ hcoord μ, prod_const, card_univ]

/-- **Inside a block of its own layer, a site is within layer distance `#ι` of the
representative.** -/
theorem layerDist_layerCorner_le {L : ℕ} (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) (x : ι → ZMod n) :
    layerDist 𝕋 L k Ω (layerCorner L k Ω x) x ≤ Fintype.card ι := by
  have hL0 : 0 < L := hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  set j := layer k Ω x
  set y := layerCorner L k Ω x
  set b := L ^ j
  have hb : 0 < b := pow_pos hL0 j
  have hyv : ∀ μ, (y μ).val = (x μ).val / b * b := fun μ ↦ val_blockCorner L j x μ
  set t : ι → ℕ := fun μ ↦ (x μ).val - (y μ).val
  have ht : ∀ μ, (y μ).val + t μ = (x μ).val := fun μ ↦ by
    have := Nat.div_mul_le_self (x μ).val b
    simp only [t, hyv]
    omega
  have htb : ∀ μ, t μ < b := fun μ ↦ by
    have := Nat.lt_div_mul_add (a := (x μ).val) hb
    simp only [t, hyv]
    omega
  -- the sites `y + s`, `s ≤ t`, stay in the block of `x`
  set q : (ι → ℕ) → (ι → ZMod n) := fun s ↦ y + fun μ ↦ ((s μ : ℕ) : ZMod n)
  have hqval : ∀ s : ι → ℕ, (∀ μ, s μ ≤ t μ) → ∀ μ, (q s μ).val = (y μ).val + s μ := by
    intro s hs μ
    have hlt : (y μ).val + s μ < n := by
      have := ht μ
      have := hs μ
      have := ZMod.val_lt (x μ)
      omega
    simp only [q, Pi.add_apply]
    rw [ZMod.val_add_of_lt, ZMod.val_natCast_of_lt (by omega)]
    rwa [ZMod.val_natCast_of_lt (by omega)]
  have hqlayer : ∀ s : ι → ℕ, (∀ μ, s μ ≤ t μ) → layer k Ω (q s) = j := by
    intro s hs
    refine layer_eq_of_blockCorner_eq hL0 hΩ hblock ?_
    rw [blockCorner_eq_iff hL0]
    intro μ
    change (x μ).val / b = (q s μ).val / b
    rw [hqval s hs μ, hyv μ, add_comm, Nat.add_mul_div_right _ _ hb,
      Nat.div_eq_of_lt ((hs μ).trans_lt (htb μ)), zero_add]
  have hcost : (0 : ℝ) ≤ (L : ℝ)⁻¹ ^ j := by positivity
  -- one step along `e_μ` inside the block costs `L ^ -j`
  have hstep : ∀ s : ι → ℕ, ∀ μ, (∀ ν, (s + Pi.single μ 1 : ι → ℕ) ν ≤ t ν) →
      layerDist 𝕋 L k Ω (q s) (q (s + Pi.single μ 1)) ≤ (L : ℝ)⁻¹ ^ j := by
    intro s μ hs
    have hs' : ∀ ν, s ν ≤ t ν := fun ν ↦ (Nat.le_add_right _ _).trans (hs ν)
    have hqs : q (s + Pi.single μ 1) = q s + Pi.single μ 1 := by
      funext ν
      simp only [q, Pi.add_apply]
      by_cases hνμ : ν = μ
      · subst hνμ
        simp only [Pi.single_eq_same]
        push_cast
        ring
      · simp only [Pi.single_eq_of_ne hνμ, add_zero]
    have hcostq : layerCost (L : ℝ) k Ω (q s) (q s + Pi.single μ 1) = (L : ℝ)⁻¹ ^ j := by
      rw [layerCost, ← hqs, hqlayer s hs', hqlayer _ hs, max_self]
    rw [hqs]
    by_cases heq : q s + Pi.single μ 1 = q s
    · rw [heq, layerDist_self (by positivity)]
      exact hcost
    · have hadj : (𝕋).Adj (q s) (q s + Pi.single μ 1) := by
        rw [addCayley_adj]
        exact ⟨Ne.symm heq, Or.inl ⟨μ, by abel⟩⟩
      exact (weightedDist_le_of_adj (layerCost_nonneg (by positivity)) hadj).trans_eq hcostq
  -- induction on the number of steps
  have key : ∀ N : ℕ, ∀ s : ι → ℕ, (∀ μ, s μ ≤ t μ) → ∑ μ, s μ = N →
      layerDist 𝕋 L k Ω y (q s) ≤ N * (L : ℝ)⁻¹ ^ j := by
    intro N
    induction N with
    | zero =>
      intro s _ hs0
      have : s = 0 := funext fun μ ↦ (sum_eq_zero_iff.1 hs0) μ (mem_univ μ)
      subst this
      have : q 0 = y := by
        funext μ
        simp [q]
      rw [this, layerDist_self (by positivity)]
      simp
    | succ N ih =>
      intro s hst hsN
      obtain ⟨μ, hμ⟩ : ∃ μ, 0 < s μ := by
        by_contra hcon
        push Not at hcon
        have : ∑ μ, s μ = 0 := sum_eq_zero fun μ _ ↦ Nat.le_zero.1 (hcon μ)
        omega
      set s' : ι → ℕ := s - Pi.single μ 1
      have hss' : s = s' + Pi.single μ 1 := by
        funext ν
        simp only [s', Pi.add_apply, Pi.sub_apply]
        by_cases hνμ : ν = μ
        · subst hνμ
          simp only [Pi.single_eq_same]
          omega
        · simp only [Pi.single_eq_of_ne hνμ, Nat.sub_zero, add_zero]
      have hs' : ∀ ν, s' ν ≤ t ν := fun ν ↦ by
        have := hst ν
        simp only [s', Pi.sub_apply]
        omega
      have hsum' : ∑ ν, s' ν = N := by
        have h1 : ∑ ν, s ν = ∑ ν, s' ν + ∑ ν, (Pi.single μ 1 : ι → ℕ) ν := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun ν _ ↦ congrFun hss' ν
        rw [Finset.sum_pi_single'] at h1
        simp only [mem_univ, ite_true] at h1
        omega
      calc layerDist 𝕋 L k Ω y (q s)
          ≤ layerDist 𝕋 L k Ω y (q s') + layerDist 𝕋 L k Ω (q s') (q s) :=
            layerDist_triangle (addCayley_connected
              (CubicalCochain.closure_range_single_zmod fun _ : ι ↦ n)) (by positivity) _ _ _
        _ ≤ N * (L : ℝ)⁻¹ ^ j + (L : ℝ)⁻¹ ^ j := by
            refine add_le_add (ih s' hs' hsum') ?_
            rw [hss']
            exact hstep s' μ (hss' ▸ hst)
        _ = ((N + 1 : ℕ) : ℝ) * (L : ℝ)⁻¹ ^ j := by push_cast; ring
  have hqt : q t = x := by
    funext μ
    apply ZMod.val_injective n
    rw [hqval t (fun _ ↦ le_rfl) μ, ht μ]
  have hD := key _ t (fun _ ↦ le_rfl) rfl
  rw [hqt] at hD
  refine hD.trans ?_
  rw [Nat.cast_sum, sum_mul]
  calc ∑ μ, (t μ : ℝ) * (L : ℝ)⁻¹ ^ j ≤ ∑ _μ : ι, (1 : ℝ) := sum_le_sum fun μ _ ↦ by
        have : (t μ : ℝ) ≤ (L : ℝ) ^ j := by exact_mod_cast (htb μ).le
        rw [inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos hLr j)]
        exact this
    _ = Fintype.card ι := by simp

/-- **The native metric bound on block labels** (research note rs100 (4.5a)): the labels of the
blocks of `x` and `y` are at layer distance at least `L ^ -k d_𝕋(x, y) - 2 #ι`, `d_𝕋` the graph
distance of the torus: the layer distance dominates `L ^ -k d_𝕋` (`pow_mul_dist_le_layerDist`)
and each site is within `#ι` of its label (`layerDist_layerCorner_le`). -/
theorem pow_mul_dist_sub_le_layerDist_layerCorner {L : ℕ} (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) (x y : ι → ZMod n) :
    (L : ℝ)⁻¹ ^ k * (𝕋).dist x y - 2 * Fintype.card ι ≤
      layerDist 𝕋 L k Ω (layerCorner L k Ω x) (layerCorner L k Ω y) := by
  have hG := addCayley_connected (CubicalCochain.closure_range_single_zmod fun _ : ι ↦ n)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) ≤ L := zero_le_one.trans hL'
  have h1 := pow_mul_dist_le_layerDist (G := 𝕋) (Ω := Ω) (k := k) hL' x y
  have hx := layerDist_layerCorner_le hL hΩ hblock x
  have hy := layerDist_layerCorner_le hL hΩ hblock y
  have t1 := layerDist_triangle (k := k) (Ω := Ω) hG hL0 x (layerCorner L k Ω x) y
  have t2 := layerDist_triangle (k := k) (Ω := Ω) hG hL0 (layerCorner L k Ω x)
    (layerCorner L k Ω y) y
  rw [layerDist_comm hL0 (layerCorner L k Ω x) x] at hx
  linarith

/-- **The summation lemma over block labels** (CMP 96 Lemma 2.1, (2.61)). On the torus
`(ℤ/n)^ι` with `L ^ k ∣ n`, let the domains be nested, separated, and let each `Ω j` be a union of
blocks of side `L ^ j`; the block labels are the representatives `y = layerCorner L k Ω y`, one
for each block of side `L ^ j(y)` of the layer regions. If `ϱ > 1`, `L ≥ 1`, `a > 0` and
`2 #ι log L ≤ (a / 2) (ϱ - 1)`, then for every site `x`
`∑_{y label} exp (-a d(x, y)) ≤ e ^ (a #ι) C(#ι, L, a)`, uniformly in `n`, `k` and the domains. -/
theorem sum_exp_neg_layerDist_layerCorner_le {L : ℕ} (hL : 1 ≤ L) (hLn : L ^ k ∣ n)
    (hϱ : 1 < ϱ) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 2 * (ϱ - 1))
    (x : ι → ZMod n) :
    ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = y),
        Real.exp (-(a * layerDist 𝕋 L k Ω x y)) ≤
      Real.exp (a * Fintype.card ι) * (3 ^ Fintype.card ι * (L : ℝ) ^ (2 * Fintype.card ι) *
        Real.exp a * ∑' m : ℕ, (m : ℝ) ^ Fintype.card ι * Real.exp (-(a / 2) * m)) := by
  have hL0 : 0 < L := hL
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLr0 : (0 : ℝ) < L := by linarith
  have hG := addCayley_connected (CubicalCochain.closure_range_single_zmod fun _ : ι ↦ n)
  set d := Fintype.card ι
  set 𝔅 := univ.filter (fun y ↦ layerCorner L k Ω y = y)
  set w : (ι → ZMod n) → ℝ := fun z ↦ ((L : ℝ) ^ (d * layer k Ω z))⁻¹
  set D := fun z ↦ layerDist 𝕋 L k Ω x z
  -- each block carries total weight one
  have hone : ∀ y ∈ 𝔅, ∑ z ∈ univ with layerCorner L k Ω z = y, w z = 1 := by
    intro y hy
    rw [mem_filter] at hy
    set j := layer k Ω y
    have hj : ∀ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = y), w z = ((L : ℝ) ^ (d * j))⁻¹ :=
      fun z hz ↦ by
        rw [mem_filter] at hz
        have hlz : layer k Ω z = j := by
          rw [show j = layer k Ω y from rfl, ← hz.2, layer_layerCorner hL0 hΩ hblock]
        simp only [w, hlz]
    rw [sum_congr rfl hj, sum_const, nsmul_eq_mul]
    have hfilt : (univ.filter fun z ↦ layerCorner L k Ω z = y) =
        univ.filter fun z ↦ blockCorner L j z = blockCorner L j y := by
      ext z
      simp only [mem_filter, mem_univ, true_and]
      exact layerCorner_eq_iff hL0 hΩ hblock hy.2
    have hjn : L ^ j ∣ n := (pow_dvd_pow L (layer_le k Ω y)).trans hLn
    rw [hfilt, card_filter_blockCorner_eq hL0 hjn]
    push_cast
    rw [← pow_mul, mul_comm j d, mul_inv_cancel₀ (pow_pos hLr0 _).ne']
  -- moving to the representative costs at most `#ι` in the distance
  have hmove : ∀ z, Real.exp (-(a * D (layerCorner L k Ω z))) ≤
      Real.exp (a * d) * Real.exp (-(a * D z)) := fun z ↦ by
    have h1 := layerDist_triangle (k := k) (Ω := Ω) hG hLr0.le x (layerCorner L k Ω z) z
    have h2 := layerDist_layerCorner_le hL hΩ hblock z
    rw [← Real.exp_add, Real.exp_le_exp]
    simp only [D]
    nlinarith
  have hmaps : ∀ z ∈ (univ : Finset (ι → ZMod n)), layerCorner L k Ω z ∈ 𝔅 := fun z _ ↦
    mem_filter.2 ⟨mem_univ _, layerCorner_layerCorner hL0 hΩ hblock z⟩
  calc ∑ y ∈ 𝔅, Real.exp (-(a * D y))
      = ∑ y ∈ 𝔅, ∑ z ∈ univ with layerCorner L k Ω z = y, w z * Real.exp (-(a * D y)) := by
        refine sum_congr rfl fun y hy ↦ ?_
        rw [← sum_mul, hone y hy, one_mul]
    _ = ∑ y ∈ 𝔅, ∑ z ∈ univ with layerCorner L k Ω z = y,
          w z * Real.exp (-(a * D (layerCorner L k Ω z))) := by
        refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z hz ↦ ?_
        rw [(mem_filter.1 hz).2]
    _ = ∑ z, w z * Real.exp (-(a * D (layerCorner L k Ω z))) :=
        sum_fiberwise_of_maps_to hmaps _
    _ ≤ ∑ z, w z * (Real.exp (a * d) * Real.exp (-(a * D z))) :=
        sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hmove z) (by positivity)
    _ = Real.exp (a * d) * ∑ z, w z * Real.exp (-(a * D z)) := by
        rw [mul_sum]
        refine sum_congr rfl fun z _ ↦ ?_
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_inv_pow_mul_exp_neg_layerDist_le_torus hLr hϱ hΩ hsep ha hcond x) (by positivity)

end Torus

end LatticeGauge.Multiscale
