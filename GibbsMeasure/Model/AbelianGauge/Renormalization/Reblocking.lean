/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerGeometry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Activity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallPolymerRepresentative

/-!
# Reblocking and the contraction of the activity norm

[RN1, eq:rg-reblocking-definition]: the reblocked family
`(𝓛 F)(Y; ζ) = ∑_{X : X̄ᴸ = LY} S_L F(X; ζ_L)` sums the scaled activities of the fine polymers
whose blocks of side `L` form the coarse polymer `Y`. The scaling `S_L` is the substitution
`map f` of a generator map `f`; the connection scaling is a map `scale : D' → D`.

* `reblockFamily`: the reblocked family over a finite set `𝒳` of fine polymers and a class map
  `cls` (on the torus, `cls X = X.image (torusCoarse L N')`, the blocks met by `X`).
* `sum_reblockFamily` ([RN1, eq:rg-reblocked-sum]): each fine polymer lies in exactly one class,
  so `∑_Y (𝓛 F)(Y; ζ) = S_L ∑_X F(X; ζ_L)`.
* `activityNorm_reblockFamily_le`: a bound `∑_{X ∈ class Y} ‖S_L F(X; ζ_L)‖ ≤ B e^{-κ d(Y)}`
  bounds the activity norm of `𝓛 F` by `B`.
* `sum_le_reblock` ([RN1, eq:polymer-reblock-sum] applied): per-polymer bounds
  `‖S_L F(X; ζ_L)‖ ≤ a e^{-κ' d_M(X)}` at a rate `κ' ≥ κ₀` with `κ ≤ L (κ' - κ₀ - 1)` sum over the
  class of `Y` to `c_rb L³ a e^{-κ d_M(Y)}`, `c_rb = c_X K₀`; `sum_le_reblock_of_le_sub_one` is
  the same under `κ ≤ L (κ' - κ₀) - 1`, the rate condition of [NL1, prop:rgnl-scaled-correction].
* `activityNorm_reblockFamily_le_contraction` ([RN1, eq:rg-contraction-norm], the reblock sums
  of the proof of prop:rg-activity-contraction): with the small-polymer bound
  `‖S_L E(X; ζ_L)‖ ≤ 3 L^{-13/4+3ε/2} · 20 B e^{-κ d_M(X)}`
  (`weightedCoeffNorm_map_le_of_smallPolymer_scaled` with the adjusted polymer bound
  eq:rg-adjusted-polymer-bound) and, on the large polymers (`d_M(X) ≥ L`), the bound
  `‖E(X; ζ)‖ ≤ B e^{-κ d_M(X)}` and a scaling that does not inflate the generators,
  `‖𝓛 E‖ ≤ 61 c_rb L^{-1/4+3ε/2} B` when `κ - 1 ≥ κ₀`, `L (κ - κ₀ - 2) ≥ κ` and
  `L^{1/8-3/400} ≥ 2400`.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §4 (eq:rg-reblocking-definition), §6 (prop:rg-activity-contraction,
  eq:rg-contraction-norm, eq:rg-reblocked-sum), App. B (eq:polymer-reblock-sum).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge.Extraction

section Reblock

variable {C C' D D' G J : Type*} [DecidableEq C'] [Fintype G] [LinearOrder G] [Fintype J]
  [LinearOrder J]

/-- **The reblocked family** ([RN1, eq:rg-reblocking-definition]):
`(𝓛 F)(Y; ζ) = ∑_{X ∈ 𝒳, cls X = Y} S_L F(X; ζ_L)`, with `S_L = map f` and `ζ_L = scale ζ`. -/
def reblockFamily (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C')
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (scale : D' → D)
    (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) :
    Finset C' → D' → ExteriorAlgebra ℂ (J → ℂ) :=
  fun Y ζ ↦ ∑ X ∈ 𝒳 with cls X = Y, map f (E X (scale ζ))

omit [Fintype G] [LinearOrder G] [Fintype J] [LinearOrder J] in
/-- **The reblocked sum** ([RN1, eq:rg-reblocked-sum]): every polymer lies in exactly one class,
so `∑_Y (𝓛 F)(Y; ζ) = S_L ∑_X F(X; ζ_L)`. -/
theorem sum_reblockFamily (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C')
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (scale : D' → D)
    (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) {𝒴 : Finset (Finset C')}
    (h𝒴 : ∀ X ∈ 𝒳, cls X ∈ 𝒴) (ζ : D') :
    ∑ Y ∈ 𝒴, reblockFamily 𝒳 cls f scale E Y ζ = map f (∑ X ∈ 𝒳, E X (scale ζ)) := by
  simp only [reblockFamily]
  rw [sum_fiberwise_of_maps_to h𝒴, map_sum]

omit [Fintype G] [LinearOrder G] in
/-- **A bound on the reblock sums bounds the activity norm of `𝓛 F`.** -/
theorem activityNorm_reblockFamily_le [NormedAddCommGroup D'] [NormedSpace ℂ D']
    (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C') (f : (G → ℂ) →ₗ[ℂ] (J → ℂ))
    (scale : D' → D) (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) {w' : J → ℝ}
    (hw' : 0 ≤ w') {κ B : ℝ} (hB : 0 ≤ B) {d' : Finset C' → ℝ} {dom' : Set D'}
    (h : ∀ Y, ∀ ζ ∈ dom', ∑ X ∈ 𝒳 with cls X = Y,
      weightedCoeffNorm (Pi.basisFun ℂ J) w' (map f (E X (scale ζ))) ≤ B * Real.exp (-κ * d' Y)) :
    activityNorm w' κ d' dom' (reblockFamily 𝒳 cls f scale E) ≤ ENNReal.ofReal B :=
  (activityNorm_le_iff hB).2 fun Y ζ hζ ↦
    (weightedCoeffNorm_sum_le hw' _ _).trans (h Y ζ hζ)

end Reblock

section Torus

open Polymer SimpleGraph EuclideanSpace

variable {D D' G J : Type*} [Fintype G] [LinearOrder G] [Fintype J] [LinearOrder J]
  {L N' : ℕ} [NeZero L] [NeZero N']

/-- **The reblock sum of exponentially decaying terms at the rate `L(κ' - κ₀) - 1`** (the proof
of [NL1, prop:rgnl-scaled-correction]): if the terms of the wall-connected fine polymers decay like
`a e^{-κ' d_M(X)}` with `κ' ≥ κ₀` and `κ ≤ L (κ' - κ₀) - 1`, their sum over the class of `Y` is
at most `c_X K₀ L³ a e^{-κ d_M(Y)}` (`Polymer.sum_exp_neg_mul_size_coarse_le_sub_one`). -/
theorem sum_le_reblock_of_le_sub_one {𝒳 : Finset (Finset (Fin 3 → ZMod (L * N')))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce
      (X : Set (Fin 3 → ZMod (L * N')))).Connected)
    (Y : Finset (Fin 3 → ZMod N')) {t : Finset (Fin 3 → ZMod (L * N')) → ℝ} {a κ κ' : ℝ}
    (ha : 0 ≤ a) (hκ' : decay₀ ≤ κ') (hκ : κ ≤ L * (κ' - decay₀) - 1)
    (ht : ∀ X ∈ 𝒳, X.image (torusCoarse L N') = Y → t X ≤ a * Real.exp (-κ' * size (L * N') X)) :
    ∑ X ∈ 𝒳 with X.image (torusCoarse L N') = Y, t X ≤
      sizeConst * count₀ * L ^ 3 * a * Real.exp (-κ * size N' Y) := by
  have hc : 0 ≤ sizeConst * count₀ * (L : ℝ) ^ 3 := by
    rw [sizeConst, count₀]
    positivity
  calc ∑ X ∈ 𝒳 with X.image (torusCoarse L N') = Y, t X
      ≤ ∑ X ∈ 𝒳 with X.image (torusCoarse L N') = Y,
          a * Real.exp (-κ' * size (L * N') X) :=
        sum_le_sum fun X hX ↦ ht X (mem_filter.1 hX).1 (mem_filter.1 hX).2
    _ = a * ∑ X ∈ 𝒳 with X.image (torusCoarse L N') = Y, Real.exp (-κ' * size (L * N') X) :=
        (mul_sum _ _ _).symm
    _ ≤ a * (sizeConst * count₀ * L ^ 3 *
          Real.exp (-(L * (κ' - decay₀) - 1) * size N' Y)) :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_mul_size_coarse_le_sub_one Y _
          (fun X hX ↦ ⟨(mem_filter.1 hX).2, h𝒳 X (mem_filter.1 hX).1⟩) hκ') ha
    _ ≤ a * (sizeConst * count₀ * L ^ 3 * Real.exp (-κ * size N' Y)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc) ha
        have := size_nonneg (N := N') Y
        nlinarith
    _ = sizeConst * count₀ * L ^ 3 * a * Real.exp (-κ * size N' Y) := by ring

/-- **The reblock sum of exponentially decaying terms** ([RN1, eq:polymer-reblock-sum]): if the
terms of the wall-connected fine polymers decay like `a e^{-κ' d_M(X)}` with `κ' ≥ κ₀` and
`κ ≤ L (κ' - κ₀ - 1)`, their sum over the class of `Y` is at most `c_X K₀ L³ a e^{-κ d_M(Y)}`. -/
theorem sum_le_reblock {𝒳 : Finset (Finset (Fin 3 → ZMod (L * N')))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce
      (X : Set (Fin 3 → ZMod (L * N')))).Connected)
    (Y : Finset (Fin 3 → ZMod N')) {t : Finset (Fin 3 → ZMod (L * N')) → ℝ} {a κ κ' : ℝ}
    (ha : 0 ≤ a) (hκ' : decay₀ ≤ κ') (hκ : κ ≤ L * (κ' - decay₀ - 1))
    (ht : ∀ X ∈ 𝒳, X.image (torusCoarse L N') = Y → t X ≤ a * Real.exp (-κ' * size (L * N') X)) :
    ∑ X ∈ 𝒳 with X.image (torusCoarse L N') = Y, t X ≤
      sizeConst * count₀ * L ^ 3 * a * Real.exp (-κ * size N' Y) := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  exact sum_le_reblock_of_le_sub_one h𝒳 Y ha hκ' (by nlinarith) ht

/-- `L³ e^{-L} ≤ L^{-1/4}` for `L ≥ 120`. -/
theorem pow_three_mul_exp_neg_le {x : ℝ} (hx : 120 ≤ x) :
    x ^ 3 * Real.exp (-x) ≤ x ^ (-(1 / 4 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have h5 := Real.pow_div_factorial_le_exp (x := x) hx0.le 5
  have hf : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hf] at h5
  have hinv : x ^ (-(1 / 4 : ℝ)) ≥ x ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_neg_one] at hinv
  have he : Real.exp (-x) ≤ 120 / x ^ 5 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (by positivity), inv_div]
    exact h5
  calc x ^ 3 * Real.exp (-x) ≤ x ^ 3 * (120 / x ^ 5) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = 120 / x ^ 2 := by field_simp
    _ ≤ x⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hx0]
        nlinarith
    _ ≤ x ^ (-(1 / 4 : ℝ)) := hinv

/-- **The contraction of the activity norm by reblocking** ([RN1, eq:rg-contraction-norm]; the
reblock sums of the proof of prop:rg-activity-contraction). Let `𝒳` be wall-connected fine
polymers and `𝒮 ⊆ 𝒳` the small ones; the large ones have `d_M(X) ≥ L`. If the scaled small
activities satisfy `‖S_L E(X; ζ_L)‖ ≤ 3 L^{-13/4+3ε/2} · 20 B e^{-κ d_M(X)}`
(eq:rg-small-polymer-contraction with eq:rg-adjusted-polymer-bound), the large activities
`‖E(X; ζ)‖ ≤ B e^{-κ d_M(X)}` on the fine domain, and the scaling does not inflate the
generators, then `‖𝓛 E‖ ≤ 61 c_rb L^{-1/4+3ε/2} B`, `c_rb = c_X K₀`, for `κ - 1 ≥ κ₀`,
`L (κ - κ₀ - 2) ≥ κ` and `L^{1/8-3/400} ≥ 2400`. -/
theorem activityNorm_reblockFamily_le_contraction [NormedAddCommGroup D'] [NormedSpace ℂ D']
    {𝒳 𝒮 : Finset (Finset (Fin 3 → ZMod (L * N')))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce
      (X : Set (Fin 3 → ZMod (L * N')))).Connected)
    {f : (G → ℂ) →ₗ[ℂ] (J → ℂ)} {w : G → ℝ} {w' : J → ℝ} (hw' : 0 ≤ w')
    (hf : ∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w' (ι ℂ (f (Pi.basisFun ℂ G g))) ≤ w g)
    {scale : D' → D} {dom : Set D} {dom' : Set D'} (hdom : ∀ ζ ∈ dom', scale ζ ∈ dom)
    {E : Finset (Fin 3 → ZMod (L * N')) → D → ExteriorAlgebra ℂ (G → ℂ)} {κ B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400))
    (hκ : decay₀ + 1 ≤ κ) (hLκ : κ ≤ L * (κ - decay₀ - 2))
    (hsmall : ∀ X ∈ 𝒳, X ∈ 𝒮 → ∀ ζ ∈ dom',
      weightedCoeffNorm (Pi.basisFun ℂ J) w' (map f (E X (scale ζ))) ≤
        3 * (L : ℝ) ^ (-(13 / 4 - 3 * ε / 2)) * (20 * B * Real.exp (-κ * size (L * N') X)))
    (hlargeL : ∀ X ∈ 𝒳, X ∉ 𝒮 → (L : ℝ) ≤ size (L * N') X)
    (hlarge : ∀ X ∈ 𝒳, X ∉ 𝒮 → ∀ ζ ∈ dom,
      weightedCoeffNorm (Pi.basisFun ℂ G) w (E X ζ) ≤ B * Real.exp (-κ * size (L * N') X)) :
    activityNorm w' κ (size N') dom'
        (reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L N')) f scale E) ≤
      ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2) * B) := by
  have hL2400 : (2400 : ℝ) ≤ L := le_of_le_rpow_large hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hc : 0 ≤ sizeConst * count₀ := by
    rw [sizeConst, count₀]
    positivity
  have hpow : (L : ℝ) ^ (-(13 / 4 - 3 * ε / 2)) * L ^ 3 = L ^ (-(1 / 4 : ℝ) + 3 * ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
    norm_num
    ring_nf
  have hq : (L : ℝ) ^ (-(1 / 4 : ℝ)) ≤ L ^ (-(1 / 4 : ℝ) + 3 * ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hL3 := pow_three_mul_exp_neg_le (x := L) (by linarith)
  refine activityNorm_reblockFamily_le _ _ f scale E hw' (by positivity) fun Y ζ hζ ↦ ?_
  rw [← sum_filter_add_sum_filter_not _ (· ∈ 𝒮), filter_filter, filter_filter]
  -- the small polymers, at the rate `κ`
  have hS := sum_le_reblock (𝒳 := 𝒳.filter (· ∈ 𝒮)) (fun X hX ↦ h𝒳 X (mem_filter.1 hX).1) Y
    (t := fun X ↦ weightedCoeffNorm (Pi.basisFun ℂ J) w' (map f (E X (scale ζ))))
    (a := 3 * (L : ℝ) ^ (-(13 / 4 - 3 * ε / 2)) * (20 * B)) (κ := κ) (κ' := κ) (by positivity)
    (by linarith) (by nlinarith) (fun X hX _ ↦ by
      have h := hsmall X (mem_filter.1 hX).1 (mem_filter.1 hX).2 ζ hζ
      linarith)
  -- the large polymers, at the rate `κ - 1`
  have hLg := sum_le_reblock (𝒳 := 𝒳.filter (· ∉ 𝒮)) (fun X hX ↦ h𝒳 X (mem_filter.1 hX).1) Y
    (t := fun X ↦ weightedCoeffNorm (Pi.basisFun ℂ J) w' (map f (E X (scale ζ))))
    (a := B * Real.exp (-L)) (κ := κ) (κ' := κ - 1) (by positivity) (by linarith)
    (by nlinarith)
    (fun X hX _ ↦ by
      have hX𝒳 := (mem_filter.1 hX).1
      have hX𝒮 := (mem_filter.1 hX).2
      refine (weightedCoeffNorm_map_le hw' hf _).trans ((hlarge X hX𝒳 hX𝒮 _ (hdom ζ hζ)).trans ?_)
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
      nlinarith [hlargeL X hX𝒳 hX𝒮])
  simp only [filter_filter] at hS hLg
  have hS' : ∀ X, (X ∈ 𝒮 ∧ X.image (torusCoarse L N') = Y) ↔
      (X.image (torusCoarse L N') = Y ∧ X ∈ 𝒮) := fun X ↦ and_comm
  have hLg' : ∀ X, (X ∉ 𝒮 ∧ X.image (torusCoarse L N') = Y) ↔
      (X.image (torusCoarse L N') = Y ∧ X ∉ 𝒮) := fun X ↦ and_comm
  simp only [hS', hLg'] at hS hLg
  have he := Real.exp_pos (-κ * size N' Y)
  calc _ ≤ sizeConst * count₀ * L ^ 3 * (3 * (L : ℝ) ^ (-(13 / 4 - 3 * ε / 2)) * (20 * B)) *
          Real.exp (-κ * size N' Y) +
        sizeConst * count₀ * L ^ 3 * (B * Real.exp (-L)) * Real.exp (-κ * size N' Y) :=
      add_le_add hS hLg
    _ = sizeConst * count₀ * (60 * ((L : ℝ) ^ (-(13 / 4 - 3 * ε / 2)) * L ^ 3) +
          L ^ 3 * Real.exp (-L)) * B * Real.exp (-κ * size N' Y) := by ring
    _ ≤ sizeConst * count₀ * (60 * L ^ (-(1 / 4 : ℝ) + 3 * ε / 2) +
          L ^ (-(1 / 4 : ℝ) + 3 * ε / 2)) * B * Real.exp (-κ * size N' Y) := by
        rw [hpow]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hc) hB) he.le
    _ = 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2) * B *
          Real.exp (-κ * size N' Y) := by ring

end Torus

end AbelianGauge.Extraction
