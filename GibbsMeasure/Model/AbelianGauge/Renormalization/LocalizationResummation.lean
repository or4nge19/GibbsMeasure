/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerGeometry
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.FaceJoin
public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscLocalization
public import GibbsMeasure.Mathlib.Analysis.Complex.Localize
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PrimitiveRows
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEvenAnalytic
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.RowSubstitution
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FiniteActivity

/-!
# The resummation of the localization

NLM1 Lemma 5.2 (`lem:rgnl-resummation`, eq:rgnl-resummation-bound) on the torus `(ℤ/n)³` of
partition `M`-cubes: each parameter `q` meets the cubes `N q`, `P₀(X)` is the set of parameters
whose cubes lie in `X` and `Y'(X, P) = X ∪ ⋃_{q ∈ P} N q`. The polymers are the wall-connected sets
of cubes, with the free-net size `d_M` (`AbelianGauge.Polymer.size`) and RNM1's constants
`c_X = 54`, `κ₀ = 54 log 72`, `K₀ = e^{κ₀}/36` (`AbelianGauge.Polymer.sizeConst`, `decay₀`,
`count₀`).

* `AbelianGauge.Polymer.norm_localize_cells_le` (Lemma 5.2): if `#N q ≤ N_c`, each parameter has a
  home cube in `N q` with at most `c_p` parameters per home cube, the family is separately
  holomorphic on the polydisc of radius `R` with `‖G(s, X)‖ ≤ B₀ e^{-κ' d_M(X)}`, `κ₀ ≤ κ' ≤ κ`
  and NLM1's radius condition `R - 1 ≥ e^{N_c κ + log (2 c_p c_X)}` (`inv_sub_one_le_of_exp_le`),
  then
  `‖Loc G (Y)‖ ≤ 4 c_X K₀ B₀ e^{-(κ' - κ₀ - 1) d_M(Y)}` on every wall-connected `Y` (the first
  localization is `norm_localize_weakeningCells_le` in `FirstLocalization`);
* `AbelianGauge.Polymer.weightedCoeffNorm_localize_secondFamily_le` (NLM1 eq:rgnl-F-bound from its
  inputs): the localization of `G_{≤3}^W + G₄ + G₅` with `W^#(s'')` holomorphic and of columns at
  most `C_W` on the polydisc, inputs `‖E_{≤3}(X)‖_{w₁} ≤ A₃ e^{-a d_M(X)}`,
  `‖I(X)‖_{w₂} ≤ A_I e^{-a d_M(X)}`, `w_t + C_W ≤ w₁`, `w_t + r C_W ≤ w₂`, has
  `‖F(Y)‖_{(w_t; w_W)} ≤ 4 c_X K₀ (A₃ + 2 A_I / r) e^{-(a - κ₀ - 1) d_M(Y)}`;
* `AbelianGauge.Polymer.weightedCoeffNorm_localize_secondFamily_le_Hcl` (eq:rgnl-F-bound): at
  NLM1's inputs `A₃ = 8 c_X K₀ e^{1/4-5ε}`, `A_I = 12 e^{1/4-7ε} + 32 M³ e^{1/4-8ε}`, `r = r₄`,
  `a = κ - κ₀ - 1`, `‖F(Y)‖ ≤ H_cl e^{-(κ - 2κ₀ - 2) d_M(Y)}`, `H_cl = 36 c_X² K₀² e^{1/4-5ε}`;
* `AbelianGauge.Polymer.norm_localize_union_le`: the second localization, whose parameters are the
  partition cubes `π_k` themselves (`N q = {q}`, `P₀(X) = X`, `Y'(X, P) = X ∪ P`, `N_c = c_p = 1`).

The geometric input is `d_M(Y) ≤ d_M(X) + |Y \ X|` (`torusFreeTreeLength_le_add_card_sdiff`, the
cost-one face join of NLM1), `|Y \ X| ≤ N_c |P|`, at most `c_p` parameters per cube of `Y`, the
polymer count and `|Y|_M ≤ 27 (d_M(Y) + 1) ≤ c_X (d_M(Y) + 1)`.

## References

* NLM1 (*The nonlinear renormalization step*), §5.1, Lemma 5.2 `lem:rgnl-resummation`.
* RNM1, App. B: `c_X`, `κ₀`, `K₀`.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace Localization

namespace AbelianGauge.Polymer

variable {n : ℕ} [NeZero n]

/-- `27 (2 log 6 + 1) ≤ κ₀ = 54 log 72`. -/
theorem free_decay_le_decay₀ : 27 * (2 * Real.log 6 + 1) ≤ decay₀ := by
  rw [decay₀]
  have h72 : Real.log 72 = Real.log 6 + Real.log 12 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h12 : 1 ≤ Real.log 12 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  rw [h72]
  linarith

/-- `κ₀ ≥ 0`. -/
theorem decay₀_nonneg : 0 ≤ decay₀ := by
  have h := free_decay_le_decay₀
  have h6 := Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num)
  linarith

/-- **NLM1's radius condition** (Theorem A (iii), `R - 1 ≥ e^{N_c κ + log (2 c_p c_X)}`, with
`2 c_p = 6` in the paper) gives the per-parameter factor of the resummation,
`(R - 1)⁻¹ ≤ e^{-(κ' - κ₀) N_c} / (2 c_p c_X)`, for `κ' ≤ κ`. -/
theorem inv_sub_one_le_of_exp_le {N_c c_p R κ κ' : ℝ} (hN : 0 ≤ N_c) (hcp : 0 < c_p)
    (hκ' : κ' ≤ κ) (hR' : Real.exp (N_c * κ + Real.log (2 * c_p * sizeConst)) ≤ R - 1) :
    (R - 1)⁻¹ ≤ Real.exp (-((κ' - decay₀) * N_c)) / (2 * c_p * sizeConst) := by
  have hc : 0 < 2 * c_p * sizeConst := by rw [sizeConst]; positivity
  rw [Real.exp_add, Real.exp_log hc] at hR'
  have hpos := Real.exp_pos (N_c * κ)
  have h0 := decay₀_nonneg
  calc (R - 1)⁻¹ ≤ (Real.exp (N_c * κ) * (2 * c_p * sizeConst))⁻¹ :=
        inv_anti₀ (by positivity) hR'
    _ = Real.exp (-(N_c * κ)) / (2 * c_p * sizeConst) := by
        rw [Real.exp_neg, mul_inv, div_eq_mul_inv]
    _ ≤ Real.exp (-((κ' - decay₀) * N_c)) / (2 * c_p * sizeConst) :=
        (div_le_div_iff_of_pos_right hc).2 (Real.exp_le_exp.2 (by nlinarith))

/-- **NLM1 Lemma 5.2 for parameters meeting several cubes** (eq:rgnl-resummation-bound). Each
parameter `q` meets the cubes `N q`, `#N q ≤ N_c`, and has a home cube `home q ∈ N q`, with at most
`c_p` parameters per home cube. For wall-connected polymers `X ∈ 𝒳`, `P₀(X)` the parameters whose
cubes lie in `X` and `Y'(X, P) = X ∪ ⋃_{q ∈ P} N q`, a separately holomorphic family on the
polydisc of radius `R` with `‖G(s, X)‖ ≤ B₀ e^{-κ' d_M(X)}` there, `κ₀ ≤ κ' ≤ κ` and NLM1's
radius condition `R - 1 ≥ e^{N_c κ + log (2 c_p c_X)}` has, on every wall-connected `Y`,
`‖Loc G (Y)‖ ≤ 4 c_X K₀ B₀ e^{-(κ' - κ₀ - 1) d_M(Y)}`. -/
theorem norm_localize_cells_le {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (𝒳 : Finset (Finset (Fin 3 → ZMod n)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod n)).induce (X : Set (Fin 3 → ZMod n))).Connected)
    (N : ι → Finset (Fin 3 → ZMod n)) {N_c : ℕ} (hN : ∀ q, #(N q) ≤ N_c)
    (home : ι → Fin 3 → ZMod n) (hhome : ∀ q, home q ∈ N q) {c_p : ℕ} (hcp : 0 < c_p)
    (hfib : ∀ x, #({q | home q = x} : Finset ι) ≤ c_p)
    (G : Finset (Fin 3 → ZMod n) → (ι → ℂ) → E) {R : ℝ}
    (hGd : ∀ X ∈ 𝒳, ∀ z ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R), ∀ i,
      DifferentiableOn ℂ (fun t ↦ G X (Function.update z i t)) (Metric.ball 0 R))
    {B₀ κ' κ : ℝ} (hB₀ : 0 ≤ B₀)
    (hG : ∀ X ∈ 𝒳, ∀ z ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R),
      ‖G X z‖ ≤ B₀ * Real.exp (-κ' * (torusFreeTreeLength n X).toReal))
    (hκ : decay₀ ≤ κ') (hκ' : κ' ≤ κ)
    (hR' : Real.exp (N_c * κ + Real.log (2 * c_p * sizeConst)) ≤ R - 1)
    (Y : Finset (Fin 3 → ZMod n))
    (hY : ((cubeWallGraph (Fin 3) (ZMod n)).induce (Y : Set (Fin 3 → ZMod n))).Connected) :
    ‖∑ X ∈ 𝒳, ∑ P ∈ (univ \ ({q | N q ⊆ X} : Finset ι)).powerset with X ∪ P.biUnion N = Y,
        interpolate ({q | N q ⊆ X} : Finset ι) P (G X)‖ ≤
      4 * sizeConst * count₀ * B₀ *
        Real.exp (-(κ' - decay₀ - 1) * (torusFreeTreeLength n Y).toReal) := by
  classical
  have hR : 1 < R := by linarith [Real.exp_pos (N_c * κ + Real.log (2 * c_p * sizeConst))]
  refine norm_localize_le 𝒳 (fun X ↦ ({q | N q ⊆ X} : Finset ι)) (fun X P ↦ X ∪ P.biUnion N) G
    hR hGd (fun X ↦ (torusFreeTreeLength n X).toReal) hG (fun Y ↦ ({q | N q ⊆ Y} : Finset ι)) Y
    (fun X hX P _ hXP ↦ ⟨hXP ▸ subset_union_left, fun q hq ↦ mem_filter.2 ⟨mem_univ _,
      hXP ▸ (subset_biUnion_of_mem N hq).trans subset_union_right⟩, ?_⟩) ?_ ?_ ?_ hκ
    (by exact_mod_cast hcp) (by rw [sizeConst]; norm_num) hB₀ ?_
    (inv_sub_one_le_of_exp_le (Nat.cast_nonneg _) (by exact_mod_cast hcp) hκ' hR')
  · -- the size of the grown polymer
    have hXfin := torusFreeTreeLength_ne_top (h𝒳 X hX).2
    have h := torusFreeTreeLength_le_add_card_sdiff (h𝒳 X hX).2 hY (hXP ▸ subset_union_left)
    have hcard : (Y \ X).card ≤ N_c * P.card := by
      calc (Y \ X).card ≤ (P.biUnion N).card := card_le_card fun x hx ↦ by
            rw [← hXP, mem_sdiff, mem_union] at hx
            exact hx.1.resolve_left hx.2
        _ ≤ ∑ q ∈ P, (N q).card := card_biUnion_le
        _ ≤ ∑ _q ∈ P, N_c := sum_le_sum fun q _ ↦ hN q
        _ = N_c * P.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hXfin, ENNReal.natCast_ne_top _⟩) h
    rw [ENNReal.toReal_add hXfin (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast] at h'
    have hc : ((Y \ X).card : ℝ) ≤ N_c * P.card := by exact_mod_cast hcard
    linarith
  · -- at most `c_p` parameters per cube of `Y`
    have h := card_le_mul_card_image_of_maps_to (s := ({q | N q ⊆ Y} : Finset ι)) (t := Y)
      (f := home) (fun q hq ↦ (mem_filter.1 hq).2 (hhome q)) c_p fun x _ ↦
        (card_le_card fun q hq ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2⟩).trans (hfib x)
    exact_mod_cast h
  · -- the polymer count
    refine sum_exp_neg_mul_size_le_mul_card Y _ (fun X hX ↦ ?_) le_rfl
    obtain ⟨hX𝒳, hXY⟩ := mem_filter.1 hX
    exact ⟨hXY, (h𝒳 X hX𝒳).1, (h𝒳 X hX𝒳).2⟩
  · -- the volume bound
    have h := card_le_three_pow_mul_toReal_torusFreeTreeLength_add_one hY
    rw [Fintype.card_fin] at h
    have h0 : 0 ≤ (torusFreeTreeLength n Y).toReal + 1 := by positivity
    rw [sizeConst]
    nlinarith
  · rw [count₀]
    positivity

/-- **NLM1 Lemma 5.2 for the partition cubes** (eq:rgnl-resummation-bound, second localization):
for wall-connected polymers `X ∈ 𝒳`, parameters `P₀(X) = X` and block sets `Y'(X, P) = X ∪ P`, a
family holomorphic on the polydisc of radius `R` with `‖G(s, X)‖ ≤ B₀ e^{-κ' d_M(X)}` there,
`κ₀ ≤ κ' ≤ κ`, and `R - 1 ≥ e^{κ + log (2 c_X)}` has, on every wall-connected `Y`,
`‖Loc G (Y)‖ ≤ 4 c_X K₀ B₀ e^{-(κ' - κ₀ - 1) d_M(Y)}`: `norm_localize_cells_le` with
`N q = {q}`. -/
theorem norm_localize_union_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (𝒳 : Finset (Finset (Fin 3 → ZMod n)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod n)).induce (X : Set (Fin 3 → ZMod n))).Connected)
    (G : Finset (Fin 3 → ZMod n) → ((Fin 3 → ZMod n) → ℂ) → E) {R : ℝ}
    (hGd : ∀ X ∈ 𝒳, ∀ z ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R), ∀ i,
      DifferentiableOn ℂ (fun t ↦ G X (Function.update z i t)) (Metric.ball 0 R))
    {B₀ κ' κ : ℝ} (hB₀ : 0 ≤ B₀)
    (hG : ∀ X ∈ 𝒳, ∀ z ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R),
      ‖G X z‖ ≤ B₀ * Real.exp (-κ' * (torusFreeTreeLength n X).toReal))
    (hκ : decay₀ ≤ κ') (hκ' : κ' ≤ κ) (hR' : Real.exp (κ + Real.log (2 * sizeConst)) ≤ R - 1)
    (Y : Finset (Fin 3 → ZMod n))
    (hY : ((cubeWallGraph (Fin 3) (ZMod n)).induce (Y : Set (Fin 3 → ZMod n))).Connected) :
    ‖∑ X ∈ 𝒳, ∑ P ∈ (univ \ X).powerset with X ∪ P = Y, interpolate X P (G X)‖ ≤
      4 * sizeConst * count₀ * B₀ *
        Real.exp (-(κ' - decay₀ - 1) * (torusFreeTreeLength n Y).toReal) := by
  classical
  have h := norm_localize_cells_le 𝒳 h𝒳 (fun q ↦ {q}) (N_c := 1) (fun q ↦ (card_singleton q).le)
    id (fun q ↦ mem_singleton_self q) one_pos
    (fun x ↦ card_le_one.2 fun a ha b hb ↦ (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
    G hGd hB₀ hG hκ hκ' (by simpa using hR') Y hY
  have e : ∀ X : Finset (Fin 3 → ZMod n),
      ({q | ({q} : Finset (Fin 3 → ZMod n)) ⊆ X} : Finset (Fin 3 → ZMod n)) = X := fun X ↦ by
    ext; simp
  simpa only [e, biUnion_singleton_eq_self] using h

open ExteriorAlgebra in
/-- **The bound on `F` from its inputs** (NLM1 Proposition 5.4, eq:rgnl-F-bound, the second
localization). The fluctuation generators `V` come first (the order of `fieldGaussianIntegral`)
with weight `w_W`, the old generators `κ` second with weights `w_t`. Let the fields `W^#(s)`,
`W̄^#(s)` of the old generators have entries holomorphic and columns at most `C_W` on the polydisc
of radius `R`, let the inputs `y₃(X) = E_{≤3}(X)`, `y_I(X) = I(X)` be even with
`‖y₃(X)‖_{w₁} ≤ A₃ e^{-a d_M(X)}`, `‖y_I(X)‖_{w₂} ≤ A_I e^{-a d_M(X)}`, and `w_t + C_W ≤ w₁`,
`w_t + r C_W ≤ w₂`, `r > 1`. Then on every wall-connected `Y` the localization `F(Y)` of
`y₃(ψ + W^#) + (y_I(ψ + W^#) - y_I(ψ))` (`secondFamily` with the shift
`ExteriorAlgebra.fluctuationShift`, the inputs embedded by `map inr`) has
`‖F(Y)‖_{(w_t; w_W)} ≤ 4 c_X K₀ (A₃ + 2 A_I / r) e^{-(a - κ₀ - 1) d_M(Y)}`, provided
`κ₀ ≤ a ≤ κ'` and `R - 1 ≥ e^{κ' + log (2 c_X)}`. -/
theorem weightedCoeffNorm_localize_secondFamily_le {κ V : Type*} [Fintype κ] [LinearOrder κ]
    [Fintype V] [LinearOrder V] {wW : ℝ} {wt w₁ w₂ : κ ×ₗ Fin 2 → ℝ}
    [Fact (∀ q, 0 < Sum.elim (fun _ : V ×ₗ Fin 2 ↦ wW) wt (ofLex q))]
    (hwW : 0 ≤ wW) (hwt : 0 ≤ wt)
    (𝒳 : Finset (Finset (Fin 3 → ZMod n)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod n)).induce (X : Set (Fin 3 → ZMod n))).Connected)
    (W Wb : ((Fin 3 → ZMod n) → ℂ) → Matrix V κ ℂ) {R CW r A₃ AI a : ℝ}
    (hWd : ∀ k i, DifferentiableOn ℂ (fun s ↦ W s k i) (Set.univ.pi fun _ ↦ Metric.ball 0 R))
    (hWbd : ∀ k i, DifferentiableOn ℂ (fun s ↦ Wb s k i) (Set.univ.pi fun _ ↦ Metric.ball 0 R))
    (hW : ∀ s ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R), ∀ i, wW * ∑ k, ‖W s k i‖ ≤ CW)
    (hWb : ∀ s ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R), ∀ i, wW * ∑ k, ‖Wb s k i‖ ≤ CW)
    (h₁ : ∀ q, wt q + 1 * CW ≤ w₁ q) (h₂ : ∀ q, wt q + r * CW ≤ w₂ q) (hr : 1 < r)
    (y₃ yI : Finset (Fin 3 → ZMod n) → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
    (hy₃e : ∀ X, y₃ X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    (hyIe : ∀ X, yI X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    (hy₃ : ∀ X ∈ 𝒳, weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w₁ (y₃ X) ≤
      A₃ * Real.exp (-a * (torusFreeTreeLength n X).toReal))
    (hyI : ∀ X ∈ 𝒳, weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w₂ (yI X) ≤
      AI * Real.exp (-a * (torusFreeTreeLength n X).toReal))
    (hA₃ : 0 ≤ A₃) (hAI : 0 ≤ AI)
    (hκ : decay₀ ≤ a) {κ' : ℝ} (ha : a ≤ κ')
    (hR' : Real.exp (κ' + Real.log (2 * sizeConst)) ≤ R - 1)
    (Y : Finset (Fin 3 → ZMod n))
    (hY : ((cubeWallGraph (Fin 3) (ZMod n)).induce (Y : Set (Fin 3 → ZMod n))).Connected) :
    weightedCoeffNorm (((Pi.basisFun ℂ (V ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (κ ×ₗ Fin 2))).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) wt (ofLex q))
      (localize 𝒳 (fun X ↦ X) (fun X P ↦ X ∪ P) (secondFamily
        (fun s ↦ (fluctuationShift (pairMap (W s) (Wb s))).toLinearMap)
        (fun X ↦ map (LinearMap.inr ℂ (V ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ)) (y₃ X))
        (fun X ↦ map (LinearMap.inr ℂ (V ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ)) (yI X))) Y) ≤
      4 * sizeConst * count₀ * (A₃ + 2 * AI / r) *
        Real.exp (-(a - decay₀ - 1) * (torusFreeTreeLength n Y).toReal) := by
  classical
  have hfam : secondFamily (fun s ↦ (fluctuationShift (pairMap (W s) (Wb s))).toLinearMap)
      (fun X ↦ map (LinearMap.inr ℂ (V ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ)) (y₃ X))
      (fun X ↦ map (LinearMap.inr ℂ (V ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ)) (yI X)) =
      fun X s ↦ map (LinearMap.inr ℂ _ _ + LinearMap.inl ℂ _ _ ∘ₗ pairMap (W s) (Wb s)) (y₃ X) +
        (map (LinearMap.inr ℂ _ _ + LinearMap.inl ℂ _ _ ∘ₗ pairMap (W s) (Wb s)) (yI X) -
          map (LinearMap.inr ℂ (V ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ)) (yI X)) := by
    funext X s
    rw [secondFamily, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      fluctuationShift_map_inr, fluctuationShift_map_inr]
  rw [hfam, localize]
  set B := ((Pi.basisFun ℂ (V ×ₗ Fin 2)).prod (Pi.basisFun ℂ (κ ×ₗ Fin 2))).reindex toLex
  set wF : (V ×ₗ Fin 2) ⊕ₗ (κ ×ₗ Fin 2) → ℝ := fun q ↦ Sum.elim (fun _ ↦ wW) wt (ofLex q)
  set φ : ((Fin 3 → ZMod n) → ℂ) → (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (V ×ₗ Fin 2 → ℂ) × (κ ×ₗ Fin 2 → ℂ) :=
    fun s ↦ LinearMap.inr ℂ _ _ + LinearMap.inl ℂ _ _ ∘ₗ pairMap (W s) (Wb s)
  set e : Finset (Fin 3 → ZMod n) → ((Fin 3 → ZMod n) → ℂ) →
      ExteriorAlgebra ℂ ((V ×ₗ Fin 2 → ℂ) × (κ ×ₗ Fin 2 → ℂ)) :=
    fun X s ↦ map (φ s) (y₃ X) + (map (φ s) (yI X) -
      map (LinearMap.inr ℂ (V ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ)) (yI X))
  have heven : ∀ X s, e X s ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((V ×ₗ Fin 2 → ℂ) × (κ ×ₗ Fin 2 → ℂ))) := fun X s ↦
    add_mem (map_mem_even _ (hy₃e X)) (sub_mem (map_mem_even _ (hyIe X))
      (map_mem_even _ (hyIe X)))
  set G : Finset (Fin 3 → ZMod n) → ((Fin 3 → ZMod n) → ℂ) → WeightedEven B wF :=
    fun X s ↦ ⟨e X s, heven X s⟩
  have hval : ∀ X s, WeightedEven.val B wF (G X s) = e X s := fun _ _ ↦ rfl
  -- the holomorphy of the family
  have hφ : ∀ m j, DifferentiableOn ℂ (fun s ↦ B.repr (φ s m) j)
      (Set.univ.pi fun _ ↦ Metric.ball (0 : ℂ) R) := by
    intro m j
    obtain ⟨j | j, rfl⟩ := toLex.surjective j
    · simp only [B, φ, Module.Basis.repr_reindex_apply, LinearMap.add_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.inr_apply, LinearMap.inl_apply]
      simp only [Equiv.symm_apply_apply, Module.Basis.prod_repr_inl, Prod.fst_add, zero_add,
        Pi.basisFun_repr]
      exact differentiableOn_pairMap_apply hWd hWbd m j
    · simp only [B, φ, Module.Basis.repr_reindex_apply, LinearMap.add_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.inr_apply, LinearMap.inl_apply]
      simp only [Equiv.symm_apply_apply, Module.Basis.prod_repr_inr, Prod.snd_add, add_zero,
        Pi.basisFun_repr]
      exact differentiableOn_const _
  have hGd : ∀ X ∈ 𝒳, DifferentiableOn ℂ (G X) (Set.univ.pi fun _ ↦ Metric.ball 0 R) := by
    intro X _
    refine WeightedEven.differentiableOn_of_repr B wF fun S ↦ ?_
    simp only [hval, e, map_add, map_sub, Finsupp.add_apply, Finsupp.sub_apply]
    exact (differentiableOn_repr_map B φ hφ (y₃ X) S).add
      ((differentiableOn_repr_map B φ hφ (yI X) S).sub (differentiableOn_const _))
  -- the bound of the family
  have hG : ∀ X ∈ 𝒳, ∀ z ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R),
      ‖G X z‖ ≤ (A₃ + 2 * AI / r) * Real.exp (-a * (torusFreeTreeLength n X).toReal) := by
    intro X hX z hz
    rw [WeightedEven.norm_def, hval]
    have hb := weightedCoeffNorm_secondFamily_le (W z) (Wb z) hwW hwt (hW z hz) (hWb z hz) h₁ h₂
      hr (y₃ X) (yI X)
    refine hb.trans ?_
    have hr0 : 0 < r := by linarith
    have h3 := hy₃ X hX
    have hI := hyI X hX
    have hIr : 2 * weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w₂ (yI X) / r ≤
        2 * (AI * Real.exp (-a * (torusFreeTreeLength n X).toReal)) / r := by gcongr
    calc _ ≤ A₃ * Real.exp (-a * (torusFreeTreeLength n X).toReal) +
          2 * (AI * Real.exp (-a * (torusFreeTreeLength n X).toReal)) / r := add_le_add h3 hIr
      _ = _ := by ring
  have hmain := norm_localize_union_le 𝒳 h𝒳 G (fun X hX z hz i ↦ (hGd X hX).comp_update hz i)
    (by positivity) hG hκ ha hR' Y hY
  have hsum : WeightedEven.val B wF (∑ X ∈ 𝒳, ∑ P ∈ (univ \ X).powerset with X ∪ P = Y,
      interpolate X P (G X)) = ∑ X ∈ 𝒳, ∑ P ∈ (univ \ X).powerset with X ∪ P = Y,
      interpolate X P (e X) := by
    simp only [map_sum]
    refine sum_congr rfl fun X _ ↦ sum_congr rfl fun P _ ↦ ?_
    exact map_interpolate (WeightedEven.val B wF).toAddMonoidHom X P (G X)
  rw [WeightedEven.norm_def, hsum] at hmain
  exact hmain

/-- `c_X K₀ ≥ 1`. -/
theorem one_le_sizeConst_mul_count₀ : 1 ≤ sizeConst * count₀ := by
  have h : 1 ≤ Real.exp decay₀ := Real.one_le_exp (by rw [decay₀]; positivity)
  rw [sizeConst, count₀]
  linarith

open ExteriorAlgebra in
/-- **NLM1 eq:rgnl-F-bound**: `‖F(Y)‖_{(w_t; w_W)} ≤ H_cl e^{-a₂ d_M(Y)}` with
`H_cl = 36 c_X² K₀² e^{1/4-5ε}` and `a₂ = κ - 2κ₀ - 2`, for inputs with
`‖E_{≤3}(X)‖_{w₁} ≤ 8 c_X K₀ e^{1/4-5ε} e^{-a₁ d_M(X)}` (eq:rgnl-E3-bound,
`weightedCoeffNorm_firstActivity_le`) and `‖I(X)‖_{w₂} ≤ (12 e^{1/4-7ε} + 32 M³ e^{1/4-8ε})
e^{-a₁ d_M(X)}` (`AbelianGauge.weightedCoeffNorm_localInteraction_le`), `a₁ = κ - κ₀ - 1`, the
contour radius `r₄ = e^{-1/4+3ε}` (`w_t + r₄ C_W ≤ w₂`) and the small-charge condition
`88 M³ e^{1/4-6ε} ≤ 1` (`AbelianGauge.secondFamily_inputs_le`). -/
theorem weightedCoeffNorm_localize_secondFamily_le_Hcl {κ V : Type*} [Fintype κ]
    [LinearOrder κ] [Fintype V] [LinearOrder V] {wW : ℝ} {wt w₁ w₂ : κ ×ₗ Fin 2 → ℝ}
    [Fact (∀ q, 0 < Sum.elim (fun _ : V ×ₗ Fin 2 ↦ wW) wt (ofLex q))]
    (hwW : 0 ≤ wW) (hwt : 0 ≤ wt) {e ε M κ' : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 200) (hM : 1 ≤ M) (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (𝒳 : Finset (Finset (Fin 3 → ZMod n)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod n)).induce (X : Set (Fin 3 → ZMod n))).Connected)
    (W Wb : ((Fin 3 → ZMod n) → ℂ) → Matrix V κ ℂ) {R CW : ℝ}
    (hWd : ∀ k i, DifferentiableOn ℂ (fun s ↦ W s k i) (Set.univ.pi fun _ ↦ Metric.ball 0 R))
    (hWbd : ∀ k i, DifferentiableOn ℂ (fun s ↦ Wb s k i) (Set.univ.pi fun _ ↦ Metric.ball 0 R))
    (hW : ∀ s ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R), ∀ i, wW * ∑ k, ‖W s k i‖ ≤ CW)
    (hWb : ∀ s ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R), ∀ i, wW * ∑ k, ‖Wb s k i‖ ≤ CW)
    (h₁ : ∀ q, wt q + 1 * CW ≤ w₁ q) (h₂ : ∀ q, wt q + AbelianGauge.contourRadius₄ e ε * CW ≤ w₂ q)
    (y₃ yI : Finset (Fin 3 → ZMod n) → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
    (hy₃e : ∀ X, y₃ X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    (hyIe : ∀ X, yI X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    (hy₃ : ∀ X ∈ 𝒳, weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w₁ (y₃ X) ≤
      8 * sizeConst * count₀ * e ^ (1 / 4 - 5 * ε) *
        Real.exp (-(κ' - decay₀ - 1) * (torusFreeTreeLength n X).toReal))
    (hyI : ∀ X ∈ 𝒳, weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w₂ (yI X) ≤
      (12 * e ^ (1 / 4 - 7 * ε) + 32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) *
        Real.exp (-(κ' - decay₀ - 1) * (torusFreeTreeLength n X).toReal))
    (hκ : decay₀ ≤ κ' - decay₀ - 1)
    {L : ℕ} (hR' : Real.exp ((2 * L + 1) ^ 3 * κ' + Real.log (6 * sizeConst)) ≤ R - 1)
    (Y : Finset (Fin 3 → ZMod n))
    (hY : ((cubeWallGraph (Fin 3) (ZMod n)).induce (Y : Set (Fin 3 → ZMod n))).Connected) :
    weightedCoeffNorm (((Pi.basisFun ℂ (V ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (κ ×ₗ Fin 2))).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) wt (ofLex q))
      (localize 𝒳 (fun X ↦ X) (fun X P ↦ X ∪ P) (secondFamily
        (fun s ↦ (fluctuationShift (pairMap (W s) (Wb s))).toLinearMap)
        (fun X ↦ map (LinearMap.inr ℂ (V ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ)) (y₃ X))
        (fun X ↦ map (LinearMap.inr ℂ (V ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ)) (yI X))) Y) ≤
      36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
        Real.exp (-(κ' - 2 * decay₀ - 2) * (torusFreeTreeLength n Y).toReal) := by
  obtain ⟨h88, -, -, -⟩ := AbelianGauge.contourRadii_le he he1 hε hε' hM hsmall
  have hr : 1 < AbelianGauge.contourRadius₄ e ε := by linarith
  have hc := one_le_sizeConst_mul_count₀
  have hx : 0 < e ^ (1 / 4 - 5 * ε) := Real.rpow_pos_of_pos he _
  have hA₃ : 0 ≤ 8 * sizeConst * count₀ * e ^ (1 / 4 - 5 * ε) := by
    rw [sizeConst, count₀]
    positivity
  have hAI : 0 ≤ 12 * e ^ (1 / 4 - 7 * ε) + 32 * M ^ 3 * e ^ (1 / 4 - 8 * ε) := by
    have := Real.rpow_pos_of_pos he (1 / 4 - 7 * ε)
    have := Real.rpow_pos_of_pos he (1 / 4 - 8 * ε)
    positivity
  have h0 := decay₀_nonneg
  have hR2 : Real.exp (κ' + Real.log (2 * sizeConst)) ≤ R - 1 := by
    refine (Real.exp_le_exp.2 ?_).trans hR'
    have hL : (1 : ℝ) ≤ (2 * L + 1) ^ 3 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
    have hlog : Real.log (2 * sizeConst) ≤ Real.log (6 * sizeConst) :=
      Real.log_le_log (by rw [sizeConst]; norm_num) (by rw [sizeConst]; norm_num)
    nlinarith
  have hmain := weightedCoeffNorm_localize_secondFamily_le hwW hwt 𝒳 h𝒳 W Wb hWd hWbd hW hWb
    h₁ h₂ hr y₃ yI hy₃e hyIe (by simpa only [mul_assoc] using hy₃) hyI hA₃ hAI hκ
    (by linarith) hR2 Y hY
  have hnum := AbelianGauge.secondFamily_inputs_le he he1 hε hM hsmall hc
  refine hmain.trans ?_
  have e1 : -(κ' - decay₀ - 1 - decay₀ - 1) = -(κ' - 2 * decay₀ - 2) := by ring
  rw [e1]
  have hK : 0 ≤ 4 * sizeConst * count₀ := by
    rw [sizeConst, count₀]
    positivity
  calc 4 * sizeConst * count₀ * (8 * sizeConst * count₀ * e ^ (1 / 4 - 5 * ε) +
        2 * (12 * e ^ (1 / 4 - 7 * ε) + 32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) /
          AbelianGauge.contourRadius₄ e ε) *
        Real.exp (-(κ' - 2 * decay₀ - 2) * (torusFreeTreeLength n Y).toReal)
      ≤ 4 * sizeConst * count₀ * (9 * (sizeConst * count₀) * e ^ (1 / 4 - 5 * ε)) *
        Real.exp (-(κ' - 2 * decay₀ - 2) * (torusFreeTreeLength n Y).toReal) := by
        gcongr
        simpa only [mul_assoc] using hnum
    _ = _ := by ring

end AbelianGauge.Polymer
