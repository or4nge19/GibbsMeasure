/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauBound

/-!
# The weighted multiscale sum at the observation scale

T. Bałaban, CMP 102 (1985), 277, Sect. F, (161)–(162), through CMP 96 (1984) Lemma 2.1; research
note rs17 §3 (RS14 (3.12)). With the physical scale `s(x) = η ℓ(x)` of a site (`layerScale`):

* `layerScale_div_le_mul_exp`: `s(x) / s(c) ≤ L e^{b d(x, c)}` for a cell corner `c` and
  `log L ≤ b (ϱ - 1)` (rs17 (3.2));
* `sum_layerScale_div_mul_exp_le` (rs17 (3.3)): over the cell corners,
  `∑_c (s(x) / s(c)) (d(x, c) + 1) e^{-a d(x, c)} ≤ L (1 + 2 / a) C(d, L, a / 4)` for
  `2 d log L ≤ (a / 8) (ϱ - 1)`, uniformly in the volume, the depth, the domains **and the site
  `x`**;
* `sum_inv_mul_exp_le_of_le_layerScale` (rs17 (3.4)): hence at observation points of scale at
  least `σ`, `∑_c (d(x, c) + 1) e^{-a d(x, c)} s(c)⁻¹ ≤ σ⁻¹ L (1 + 2 / a) C(d, L, a / 4)`; in
  Sect. F the observation cube lies in the last two layers, `σ = L⁻¹` in the units `L^k η = 1`.

**Not claimed.** The bound with the supremum over all sites in physical units,
`sup_x ∑_c (d + 1) e^{-a d} (L^{j(c)} η)⁻¹ ≤ C(d, L)`, is false (rs17 §3.1: at a corner `x = c` of
layer `0` the term `c = x` is `η⁻¹`); `sum_cornerIndex_add_one_mul_exp_le` (`MultiscaleWeight`) is
its fine-unit form, `ℓ(c)⁻¹ ≤ 1`.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {L : ℕ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **Scales across layers** (rs17 (3.2)): `ℓ(x) / ℓ(c) ≤ L e^{b d(x, c)}` for a cell corner `c`
and `log L ≤ b (ϱ - 1)`. -/
theorem layerScale_div_le_mul_exp (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (hϱ : 1 < ϱ) {b : ℝ} (hb : 0 ≤ b) (hq : Real.log L ≤ b * (ϱ - 1))
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) (x : ι → ZMod n) :
    layerScale L k Ω x / layerScale L k Ω c ≤
      L * Real.exp (b * layerDist 𝕋 (L : ℝ) k Ω x c) := by
  have hpos := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le c
  have h := layerScale_pow_le_mul_exp hgeom hsep hϱ hb 1 (by simpa using hq) hc x
  simp only [pow_one] at h
  have hρ := infLayerDist_cellSites_le hc x
  rw [div_le_iff₀ hpos]
  refine h.trans ?_
  rw [mul_comm (layerScale L k Ω c)]
  gcongr

/-- **The weighted multiscale sum at the observation scale** (rs17 (3.3); T. Bałaban, CMP 102
(1985), 277, (161)–(162); CMP 96 Lemma 2.1): over the cell corners,
`∑_c (ℓ(x) / ℓ(c)) (d(x, c) + 1) e^{-a d(x, c)} ≤ L (1 + 2 / a) C(d, L, a / 4)` for
`2 d log L ≤ (a / 8) (ϱ - 1)`, uniformly in the volume, the depth, the domains and `x`. -/
theorem sum_layerScale_div_mul_exp_le [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    (x : ι → ZMod n) :
    ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
        layerScale L k Ω x / layerScale L k Ω c * ((layerDist 𝕋 (L : ℝ) k Ω x c + 1) *
          Real.exp (-(a * layerDist 𝕋 (L : ℝ) k Ω x c))) ≤
      L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4) := by
  have hlog : Real.log L ≤ a / 4 * (ϱ - 1) := by
    have hL0 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hgeom.one_le)
    have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have h1 : Real.log L ≤ 2 * Fintype.card ι * Real.log L := by nlinarith
    have h2 : a / 4 / 2 * (ϱ - 1) ≤ a / 4 * (ϱ - 1) := by nlinarith
    linarith
  have hterm : ∀ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
      layerScale L k Ω x / layerScale L k Ω c * ((layerDist 𝕋 (L : ℝ) k Ω x c + 1) *
        Real.exp (-(a * layerDist 𝕋 (L : ℝ) k Ω x c))) ≤
        L * (1 + 2 / a) * Real.exp (-(a / 4 * layerDist 𝕋 (L : ℝ) k Ω x c)) := fun c hc ↦ by
    have hc' : layerCorner L k Ω c = c := (mem_filter.1 hc).2
    set t := layerDist 𝕋 (L : ℝ) k Ω x c
    have ht : 0 ≤ t := layerDist_nonneg (Nat.cast_nonneg L) x c
    have hs := layerScale_div_le_mul_exp hgeom hsep hϱ (by positivity) hlog hc' x
    have hpoly : t + 1 ≤ (1 + 2 / a) * Real.exp (a / 2 * t) := by
      have h1 := Real.add_one_le_exp (a / 2 * t)
      have h2 : t + 1 ≤ (1 + 2 / a) * (a / 2 * t + 1) := by
        have : (2 / a) * (a / 2 * t) = t := by field_simp
        nlinarith [mul_nonneg (div_nonneg zero_le_two ha.le) zero_le_one]
      exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have hsplit : Real.exp (a / 4 * t) * (Real.exp (a / 2 * t) * Real.exp (-(a * t))) =
        Real.exp (-(a / 4 * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    calc layerScale L k Ω x / layerScale L k Ω c * ((t + 1) * Real.exp (-(a * t)))
        ≤ (L * Real.exp (a / 4 * t)) * (((1 + 2 / a) * Real.exp (a / 2 * t)) *
            Real.exp (-(a * t))) := by
          gcongr
      _ = L * (1 + 2 / a) * (Real.exp (a / 4 * t) * (Real.exp (a / 2 * t) *
            Real.exp (-(a * t)))) := by ring
      _ = L * (1 + 2 / a) * Real.exp (-(a / 4 * t)) := by rw [hsplit]
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  gcongr
  exact sum_exp_neg_layerDist_layerCorner_le hgeom.one_le hgeom.pow_dvd hϱ hgeom.nested
    hgeom.block hsep (by positivity) hcond x

/-- **The absolute-scale corollary** (rs17 (3.4)): at a site of scale `ℓ(x) ≥ σ > 0`,
`∑_c (d(x, c) + 1) e^{-a d(x, c)} ℓ(c)⁻¹ ≤ σ⁻¹ L (1 + 2 / a) C(d, L, a / 4)`. In CMP 102b
Sect. F the observation cube lies in the last two layers, `σ = L⁻¹` in the units `L^k η = 1`. -/
theorem sum_inv_mul_exp_le_of_le_layerScale [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    {σ : ℝ} (hσ : 0 < σ) {x : ι → ZMod n}
    (hx : σ ≤ layerScale L k Ω x) :
    ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
        (layerScale L k Ω c)⁻¹ * ((layerDist 𝕋 (L : ℝ) k Ω x c + 1) *
          Real.exp (-(a * layerDist 𝕋 (L : ℝ) k Ω x c))) ≤
      σ⁻¹ * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4)) := by
  have h := sum_layerScale_div_mul_exp_le hgeom hϱ hsep ha hcond x
  have hxpos : 0 < layerScale L k Ω x := hσ.trans_le hx
  rw [le_inv_mul_iff₀ hσ, mul_sum]
  refine le_trans (sum_le_sum fun c _ ↦ ?_) h
  have hcpos := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le c
  have hnn : 0 ≤ (layerDist 𝕋 (L : ℝ) k Ω x c + 1) *
      Real.exp (-(a * layerDist 𝕋 (L : ℝ) k Ω x c)) :=
    mul_nonneg (by linarith [layerDist_nonneg (Nat.cast_nonneg L) (G := 𝕋) (k := k) (Ω := Ω) x c])
      (Real.exp_pos _).le
  set P := (layerDist 𝕋 (L : ℝ) k Ω x c + 1) * Real.exp (-(a * layerDist 𝕋 (L : ℝ) k Ω x c))
  have e₁ : σ * ((layerScale L k Ω c)⁻¹ * P) = (layerScale L k Ω c)⁻¹ * (σ * P) := by ring
  have e₂ : layerScale L k Ω x / layerScale L k Ω c * P =
      (layerScale L k Ω c)⁻¹ * (layerScale L k Ω x * P) := by ring
  rw [e₁, e₂]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hnn) (inv_nonneg.2 hcpos.le)

end LatticeGauge.Multiscale
