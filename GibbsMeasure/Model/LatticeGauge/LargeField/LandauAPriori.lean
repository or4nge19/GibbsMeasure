/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatBasicEstimateSource
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.ConstrainedGreenApriori
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowChain
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCovariantHolder

/-!
# The a priori estimate of the normalised Landau gauge

T. Bałaban, CMP 99 (1985), 75, Proposition 3, (1.55)–(1.64): at a regular background `U₀`, a
twist `e^{iY} U₀` whose `D⋆∂` is small has `D⋆_{U₀} D_{U₀} Y = J` with `J` bounded by (1.55); a
constrained Green operator and a lift of the constraint data then bound `Y` (1.58)–(1.62)
(`Submodule.le_of_constrainedGreen_of_lift_of_absorb`), and the bound closes the induction on the
depth at fixed constants (1.61)–(1.64).

## Main results

* `norm_curlAdjointCurl_le_of_twistField_layer_of_regular`: (1.55) at a regular background, with
  the stencil factor `L³` (a stencil site in the layer below carries one more factor `L`).
* `norm_curlAdjointCurl_le_of_mem_domainRegularSet`: the same for `U₀` and `e^{iY} U₀` in the class.
* `le_of_constrainedGreen_of_lift_of_curlBound`: the a priori estimate as a reduction to the bounds
  of the constrained Green operator and of a variational lift.
* `le_of_aPrioriBound_of_small`, `exists_le_of_aPrioriBound_of_step`: the a priori inequality gives
  `X ≤ 5 d L B₀ ε` under three smallness conditions on `ε`, so the induction on the depth closes
  at fixed constants (a reduction to its step).
* `exists_hasFDerivAt_towerNewCoord_apply_of_mem_domainRegularSet`: in the class, the rows
  `D Q_j(U, ·)(0)` are the block-sum averages, for every choice of contours.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]

variable (ι) in
/-- **CMP 99a (1.55) at a regular background, with the stencil factor `L³`** (T. Bałaban, CMP 99
(1985), 75, (1.55); weaker than the print by `L³` on the last three terms, as the flat case
`norm_curlAdjointCurl_le_of_twistField_layer`, which it extends): for domains separated by
`ϱ ≥ 4 L`, a background with `|U₀(∂p) - 1| ≤ αₚ ℓ(p₋)⁻²` on every plaquette and a field `Y` with
`|Y(l')| ≤ b ℓ(l'₋)⁻¹`, `|∇_{U₀} Y(l')| ≤ G ℓ(l'₋)⁻²` on every link, if `|D⋆∂U₀(l)|` and
`|D⋆∂(e^{iY} U₀)(l)|` are at most `α₀ ℓ(l₋)⁻³`, then
`|D⋆_{U₀} D_{U₀} Y(l)| ≤ (2 α₀ + d L³ (36 b G + 50 b³ + 10 b αₚ)) ℓ(l₋)⁻³`. -/
theorem norm_curlAdjointCurl_le_of_twistField_layer_of_regular {L k : ℕ} (hL : 1 ≤ L)
    {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (A : Type*) [CStarAlgebra A]
    (U₀ : LatticeLink (ι → ZMod n) ι → unitary A) (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    {α₀ αₚ b G : ℝ} (hαₚ : 0 ≤ αₚ) (hb : 0 ≤ b) (hG : 0 ≤ G)
    (hP : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) U₀ p : unitary A) : A) - 1‖ ≤
        αₚ * (layerScale L k Ω p.site ^ 2)⁻¹)
    (hY : ∀ l : LatticeLink (ι → ZMod n) ι, ‖(Y l : A)‖ ≤ b * (layerScale L k Ω l.site)⁻¹)
    (hg : ∀ (ν : ι) (l : LatticeLink (ι → ZMod n) ι),
      ‖covariantGrad (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 U₀ (fun l ↦ (Y l : A)) ν l‖ ≤
        G * (layerScale L k Ω l.site ^ 2)⁻¹)
    (l : LatticeLink (ι → ZMod n) ι)
    (hD₀ : ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 U₀ l‖ ≤
      α₀ * (layerScale L k Ω l.site ^ 3)⁻¹)
    (hD : ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 (twistField U₀ Y) l‖ ≤
      α₀ * (layerScale L k Ω l.site ^ 3)⁻¹) :
    ‖curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) U₀ 1 (fun l ↦ (Y l : A)) l‖ ≤
      (2 * α₀ + Fintype.card ι * (L : ℝ) ^ 3 * (36 * b * G + 50 * b ^ 3 + 10 * b * αₚ)) *
        (layerScale L k Ω l.site ^ 3)⁻¹ := by
  have hpos (z : ι → ZMod n) : 0 < layerScale L k Ω z := layerScale_pos (by omega) z
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (layerScale L k Ω l.site)⁻¹ := ⟨_, rfl⟩
  have hΞ : ∀ ν, l.site ∈ {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} ∧
      l.site + (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) l.dir ∈
        {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} ∧
      l.site + (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) ν ∈
        {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} ∧
      l.site - (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) ν ∈
        {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} ∧
      l.site + (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) l.dir -
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) ν ∈
        {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} := by
    intro ν
    obtain ⟨d0, d1, d2, d3, d4⟩ := torusDist_stencil_le_two l.site l.dir ν
    exact ⟨layerScale_le_mul_of_torusDist_le_two hL hΩ hsep hϱ d0,
      layerScale_le_mul_of_torusDist_le_two hL hΩ hsep hϱ d1,
      layerScale_le_mul_of_torusDist_le_two hL hΩ hsep hϱ d2,
      layerScale_le_mul_of_torusDist_le_two hL hΩ hsep hϱ d3,
      layerScale_le_mul_of_torusDist_le_two hL hΩ hsep hϱ d4⟩
  have hinv : ∀ z : ι → ZMod n, layerScale L k Ω l.site ≤ L * layerScale L k Ω z →
      (layerScale L k Ω z)⁻¹ ≤ L * t := fun z hz ↦ by
    rw [ht]
    exact inv_le_mul_inv_of_le_mul (hpos _) (hpos _) hz
  have hsq : ∀ z : ι → ZMod n, layerScale L k Ω l.site ≤ L * layerScale L k Ω z →
      (layerScale L k Ω z ^ 2)⁻¹ ≤ (L * t) ^ 2 := fun z hz ↦ by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_pos.2 (hpos _)).le (hinv _ hz) 2
  have hY' : ∀ l' : LatticeLink (ι → ZMod n) ι,
      l'.site ∈ {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} →
      ‖(Y l' : A)‖ ≤ b * (L * t) := fun l' hl' ↦
    (hY l').trans (mul_le_mul_of_nonneg_left (hinv _ hl') hb)
  have hg' : ∀ (ν : ι) (l' : LatticeLink (ι → ZMod n) ι),
      l'.site ∈ {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} →
      |(1 : ℝ)| * ‖covariantGrad (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 U₀
        (fun l ↦ (Y l : A)) ν l'‖ ≤ G * (L * t) ^ 2 := fun ν l' hl' ↦ by
    rw [abs_one, one_mul]
    exact (hg ν l').trans (mul_le_mul_of_nonneg_left (hsq _ hl') hG)
  have hW' : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.site ∈ {z | layerScale L k Ω l.site ≤ L * layerScale L k Ω z} →
      ‖((plaquetteHolonomy (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) U₀ p : unitary A) : A) - 1‖ ≤
        αₚ * (L * t) ^ 2 := fun p hp ↦
    (hP p).trans (mul_le_mul_of_nonneg_left (hsq _ hp) hαₚ)
  have key := norm_plaquetteDivergence_twistField_sub_sub_le
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) U₀ Y one_pos l hΞ
    (mul_nonneg hαₚ (sq_nonneg _)) hY' hg' hW'
  have e1 : (1 : ℝ)⁻¹ * (Fintype.card ι * (36 * (b * (L * t)) * (G * (L * t) ^ 2) +
      50 * (b * (L * t)) ^ 3 + 10 * (b * (L * t)) * (αₚ * (L * t) ^ 2))) =
      Fintype.card ι * (L : ℝ) ^ 3 * (36 * b * G + 50 * b ^ 3 + 10 * b * αₚ) *
        (layerScale L k Ω l.site ^ 3)⁻¹ := by
    rw [← inv_pow, ← ht]
    ring
  have hI : ‖curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) U₀ 1
        (fun l ↦ (Y l : A)) l‖ =
      ‖Complex.I • (((1 : ℝ) ^ 2) • curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) U₀ 1
        (fun l ↦ (Y l : A)) l)‖ := by
    rw [norm_smul, Complex.norm_I, one_mul, one_pow, one_smul]
  have htri := norm_sub_le
    (plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 (twistField U₀ Y) l -
      plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 U₀ l)
    (plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 (twistField U₀ Y) l -
      plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 U₀ l -
      Complex.I • (((1 : ℝ) ^ 2) • curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) U₀ 1
        (fun l ↦ (Y l : A)) l))
  rw [sub_sub_cancel] at htri
  have htri2 := norm_sub_le
    (plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 (twistField U₀ Y) l)
    (plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 U₀ l)
  have hsplit : (2 * α₀ + Fintype.card ι * (L : ℝ) ^ 3 * (36 * b * G + 50 * b ^ 3 + 10 * b * αₚ)) *
      (layerScale L k Ω l.site ^ 3)⁻¹ = α₀ * (layerScale L k Ω l.site ^ 3)⁻¹ +
      α₀ * (layerScale L k Ω l.site ^ 3)⁻¹ +
      Fintype.card ι * (L : ℝ) ^ 3 * (36 * b * G + 50 * b ^ 3 + 10 * b * αₚ) *
        (layerScale L k Ω l.site ^ 3)⁻¹ := by ring
  rw [hI, hsplit]
  exact htri.trans (add_le_add (htri2.trans (add_le_add hD hD₀)) (key.trans_eq e1))

/-- **The arithmetic of the induction on the depth** (T. Bałaban, CMP 99 (1985), 75, (1.61)–(1.64),
with the stencil factor `L³` of (1.55) at a regular background): let `d, L ≥ 1`,
`B₁ = 5 d L B₀`, `ε = α₀ + α₁` and `0 ≤ α₂ ≤ C₁' B₁ ε`, with `72 d L³ B₀ C₁' B₁ ε ≤ 1`,
`50 d L³ C₁' B₁ ε ≤ 1` and `((20 d L³ + 2 C_E) C₁' B₁ + 2 (1 + C₂) C₁'² B₁²) ε ≤ 1`. If `0 ≤ X`
satisfies the a priori inequality
`X ≤ B₀ (2 α₀ + d L³ (36 α₂ X + 50 α₂³ + 10 α₂ α₀) + C_E α₂ α₀ + 2 d L α₁ + C₂ α₂²)`
((1.55), (1.56), (1.58) with `‖B‖ ≤ 2 d L α₁`; `C_E α₂ α₀` bounds a Hessian part of the form beyond
the curl, `C_E = 0` for the curl form itself), then `X ≤ B₁ ε`. -/
theorem le_of_aPrioriBound_of_small {d L B₀ C₂ C₁' C_E α₀ α₁ α₂ X : ℝ} (hd : 1 ≤ d)
    (hL : 1 ≤ L) (hB₀ : 0 ≤ B₀) (hC₂ : 0 ≤ C₂) (hC₁' : 0 ≤ C₁') (hC_E : 0 ≤ C_E) (hα₀ : 0 ≤ α₀)
    (hα₁ : 0 ≤ α₁)
    (hα₂ : 0 ≤ α₂) (hX0 : 0 ≤ X)
    (h₁ : 72 * d * L ^ 3 * B₀ * C₁' * (5 * d * L * B₀) * (α₀ + α₁) ≤ 1)
    (h₂ : 50 * d * L ^ 3 * C₁' * (5 * d * L * B₀) * (α₀ + α₁) ≤ 1)
    (h₃ : ((20 * d * L ^ 3 + 2 * C_E) * C₁' * (5 * d * L * B₀) +
      2 * (1 + C₂) * C₁' ^ 2 * (5 * d * L * B₀) ^ 2) * (α₀ + α₁) ≤ 1)
    (hα₂ε : α₂ ≤ C₁' * (5 * d * L * B₀) * (α₀ + α₁))
    (hX : X ≤ B₀ * (2 * α₀ + d * L ^ 3 * (36 * α₂ * X + 50 * α₂ ^ 3 + 10 * α₂ * α₀) +
      C_E * α₂ * α₀ + 2 * d * L * α₁ + C₂ * α₂ ^ 2)) :
    X ≤ 5 * d * L * B₀ * (α₀ + α₁) := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hdL : 1 ≤ d * L := one_le_mul_of_one_le_of_one_le hd hL
  have hε : 0 ≤ α₀ + α₁ := add_nonneg hα₀ hα₁
  have hs : 0 ≤ C₁' * (5 * d * L * B₀) * (α₀ + α₁) := by positivity
  have hk : 0 ≤ d * L ^ 3 := by positivity
  have ha₁ : 36 * d * L ^ 3 * B₀ * α₂ ≤
      36 * d * L ^ 3 * B₀ * (C₁' * (5 * d * L * B₀) * (α₀ + α₁)) :=
    mul_le_mul_of_nonneg_left hα₂ε (by positivity)
  have ha : 36 * d * L ^ 3 * B₀ * α₂ ≤ 1 / 2 := by linarith only [ha₁, h₁]
  have hXa : 36 * d * L ^ 3 * B₀ * α₂ * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right ha hX0
  have hb : X ≤ 2 * B₀ * (2 * α₀ + d * L ^ 3 * (50 * α₂ ^ 3 + 10 * α₂ * α₀) + C_E * α₂ * α₀ +
      2 * d * L * α₁ + C₂ * α₂ ^ 2) := by linarith only [hX, hXa]
  have hc₁ : 50 * d * L ^ 3 * α₂ ≤ 50 * d * L ^ 3 * (C₁' * (5 * d * L * B₀) * (α₀ + α₁)) :=
    mul_le_mul_of_nonneg_left hα₂ε (by positivity)
  have hc₂ : 50 * d * L ^ 3 * α₂ ≤ 1 := by linarith only [hc₁, h₂]
  have hc : 50 * d * L ^ 3 * α₂ * α₂ ^ 2 ≤ 1 * α₂ ^ 2 :=
    mul_le_mul_of_nonneg_right hc₂ (sq_nonneg _)
  have hq₁ : α₂ ^ 2 ≤ (C₁' * (5 * d * L * B₀) * (α₀ + α₁)) ^ 2 := pow_le_pow_left₀ hα₂ hα₂ε 2
  have hq₂ : α₀ * α₂ ≤ (α₀ + α₁) * (C₁' * (5 * d * L * B₀) * (α₀ + α₁)) :=
    mul_le_mul (by linarith only [hα₁]) hα₂ε hα₂ hε
  have hq₃ : 2 * (1 + C₂) * α₂ ^ 2 ≤ 2 * (1 + C₂) * (C₁' * (5 * d * L * B₀) * (α₀ + α₁)) ^ 2 :=
    mul_le_mul_of_nonneg_left hq₁ (by positivity)
  have hq₄ : (20 * d * L ^ 3 + 2 * C_E) * (α₀ * α₂) ≤
      (20 * d * L ^ 3 + 2 * C_E) * ((α₀ + α₁) * (C₁' * (5 * d * L * B₀) * (α₀ + α₁))) :=
    mul_le_mul_of_nonneg_left hq₂ (by positivity)
  have hq₅ := mul_le_mul_of_nonneg_right h₃ hε
  have hq : 2 * (1 + C₂) * α₂ ^ 2 + (20 * d * L ^ 3 + 2 * C_E) * (α₀ * α₂) ≤ α₀ + α₁ := by
    nlinarith only [hq₃, hq₄, hq₅]
  have g₁ := mul_le_mul_of_nonneg_left hc hB₀
  have g₂ := mul_le_mul_of_nonneg_left hq hB₀
  have f₁ : 0 ≤ B₀ * α₀ * (d * L - 1) := mul_nonneg (mul_nonneg hB₀ hα₀) (by linarith only [hdL])
  have f₂ : 0 ≤ B₀ * α₁ * (d * L - 1) := mul_nonneg (mul_nonneg hB₀ hα₁) (by linarith only [hdL])
  nlinarith only [hb, g₁, g₂, f₁, f₂]

omit [NeZero n] in
open scoped Matrix.Norms.L2Operator in
/-- **Witness**: the premises of `norm_curlAdjointCurl_le_of_twistField_layer_of_regular` hold
together at depth `0` (`ℓ = 1`; nesting and separation are void), `ϱ = 4 L`, `A` the `2 × 2`
matrices, a curved background `U₀` (its plaquette in the plane `(μ₀, ν₀)` is not `1` at any site)
and the field `Y = 1 ≠ 0`, with `αₚ = 2`, `b = 1`, `G = 0` and `α₀ = 4 d`.
Exercises: (i) premise satisfiability, jointly; (iii) the background is curved and `Y` is nonzero,
stated in the same example. Not (ii): `Y` is central, so `∇_{U₀} Y = 0`. -/
theorem norm_curlAdjointCurl_le_of_twistField_layer_of_regular_curved_witness {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) (L : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) :
    ∃ (U₀ : LatticeLink (ι → ZMod n) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ x, plaquetteHolonomy (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) U₀ ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ l, Y l ≠ 0) ∧ (∀ j, 1 ≤ j → j < 0 → Ω (j + 1) ⊆ Ω j) ∧
      (∀ j, 1 ≤ j → j < 0 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), 4 * (L : ℝ) * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
          ℝ)) ∧
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) U₀ p : unitary _) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 * (layerScale L 0 Ω p.site ^ 2)⁻¹) ∧
      (∀ l, ‖(Y l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 * (layerScale L 0 Ω l.site)⁻¹) ∧
      (∀ (ν : ι) (l : LatticeLink (ι → ZMod n) ι),
        ‖covariantGrad (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 U₀
          (fun l ↦ (Y l : Matrix (Fin 2) (Fin 2) ℂ)) ν l‖ ≤ 0 * (layerScale L 0 Ω l.site ^ 2)⁻¹) ∧
      (∀ l, ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 U₀ l‖ ≤
        4 * Fintype.card ι * (layerScale L 0 Ω l.site ^ 3)⁻¹) ∧
      ∀ l, ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 (twistField U₀ Y) l‖ ≤
        4 * Fintype.card ι * (layerScale L 0 Ω l.site ^ 3)⁻¹ := by
  obtain ⟨U₀, hU₀, -, hcurv⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) hμν (η := 2) two_pos
  have hls : ∀ x, layerScale L 0 Ω x = 1 := fun x ↦ by
    simp [layerScale, layer, Nat.findGreatest_zero]
  have hu : ∀ u : unitary (Matrix (Fin 2) (Fin 2) ℂ), ‖(u : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 :=
    fun u ↦ (norm_sub_le _ _).trans (by rw [CStarRing.norm_coe_unitary, norm_one]; norm_num)
  have hD : ∀ (W : LatticeLink (ι → ZMod n) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)) l,
      ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 W l‖ ≤
        4 * Fintype.card ι * (layerScale L 0 Ω l.site ^ 3)⁻¹ := fun W l ↦ by
    rw [hls, one_pow, inv_one, mul_one]
    have h := LargeField.norm_plaquetteDivergence_le_of_meets (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
      zero_le_two W l fun p _ _ ↦ hu _
    linarith only [h]
  refine ⟨U₀, fun _ ↦ 1, hcurv, fun _ h ↦ by simpa using congrArg Subtype.val h,
    fun j h1 h0 ↦ absurd h0 (by omega), fun j h1 h0 ↦ absurd h0 (by omega), fun p ↦ ?_,
    fun l ↦ ?_, fun ν l ↦ ?_, hD U₀, hD _⟩
  · rw [hls, one_pow, inv_one, mul_one]
    exact hU₀ p
  · rw [hls, inv_one, mul_one]
    simp
  · rw [zero_mul, norm_le_zero_iff, covariantGrad_apply]
    simp [Unitary.mul_star_self_of_mem (U₀ ⟨l.site, ν⟩).2]

/-- **Witness**: the premises of `le_of_aPrioriBound_of_small` hold together at
`d = L = B₀ = C₁' = C_E = 1`, `C₂ = 0`, `α₀ = α₁ = 10⁻³`, `α₂ = 10⁻²` and `X = 4 ⋅ 10⁻³`.
Exercises: (i) premise satisfiability, jointly, at nonzero `ε`, `α₂` and `X`. Not (ii). -/
theorem le_of_aPrioriBound_of_small_witness :
    ∃ d L B₀ C₂ C₁' C_E α₀ α₁ α₂ X : ℝ, 1 ≤ d ∧ 1 ≤ L ∧ 0 ≤ B₀ ∧ 0 ≤ C₂ ∧ 0 ≤ C₁' ∧
      0 ≤ C_E ∧ 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ X ∧
      72 * d * L ^ 3 * B₀ * C₁' * (5 * d * L * B₀) * (α₀ + α₁) ≤ 1 ∧
      50 * d * L ^ 3 * C₁' * (5 * d * L * B₀) * (α₀ + α₁) ≤ 1 ∧
      ((20 * d * L ^ 3 + 2 * C_E) * C₁' * (5 * d * L * B₀) +
        2 * (1 + C₂) * C₁' ^ 2 * (5 * d * L * B₀) ^ 2) * (α₀ + α₁) ≤ 1 ∧
      α₂ ≤ C₁' * (5 * d * L * B₀) * (α₀ + α₁) ∧
      X ≤ B₀ * (2 * α₀ + d * L ^ 3 * (36 * α₂ * X + 50 * α₂ ^ 3 + 10 * α₂ * α₀) +
        C_E * α₂ * α₀ + 2 * d * L * α₁ + C₂ * α₂ ^ 2) ∧
      0 < α₀ + α₁ ∧ 0 < α₂ ∧ 0 < X := by
  refine ⟨1, 1, 1, 0, 1, 1, 1 / 1000, 1 / 1000, 1 / 100, 1 / 250, ?_⟩
  norm_num

variable (ι) in
/-- **(1.55) in the class of a regular background**: if `U₀` and `e^{iY} U₀` lie in the class
`domainRegularSet` at `α₀` on the torus (plaquettes and `D⋆∂` at the layer weights), the bound of
`norm_curlAdjointCurl_le_of_twistField_layer_of_regular` holds with `αₚ = α₀`. -/
theorem norm_curlAdjointCurl_le_of_mem_domainRegularSet {L k : ℕ} (hL : 1 ≤ L)
    {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (A : Type*) [CStarAlgebra A]
    (U₀ : LatticeLink (ι → ZMod n) ι → unitary A) (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    {α₀ b G : ℝ} (hα₀ : 0 ≤ α₀) (hb : 0 ≤ b) (hG : 0 ≤ G)
    (hU₀ : U₀ ∈ domainRegularSet (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
      (plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) L (fun _ ↦ α₀)
        (fun _ ↦ α₀) Ω k Set.univ)
    (hW : twistField U₀ Y ∈ domainRegularSet (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
      (plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) L (fun _ ↦ α₀)
        (fun _ ↦ α₀) Ω k Set.univ)
    (hY : ∀ l : LatticeLink (ι → ZMod n) ι, ‖(Y l : A)‖ ≤ b * (layerScale L k Ω l.site)⁻¹)
    (hg : ∀ (ν : ι) (l : LatticeLink (ι → ZMod n) ι),
      ‖covariantGrad (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 U₀ (fun l ↦ (Y l : A)) ν l‖ ≤
        G * (layerScale L k Ω l.site ^ 2)⁻¹)
    (l : LatticeLink (ι → ZMod n) ι) :
    ‖curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) U₀ 1 (fun l ↦ (Y l : A)) l‖ ≤
      (2 * α₀ + Fintype.card ι * (L : ℝ) ^ 3 * (36 * b * G + 50 * b ^ 3 + 10 * b * α₀)) *
        (layerScale L k Ω l.site ^ 3)⁻¹ := by
  have hsp : ∀ (x : ι → ZMod n) (j m : ℕ), layer k Ω x ≤ j →
      levelSpacing L j ^ m ≤ (layerScale L k Ω x ^ m)⁻¹ := fun x j m h ↦ by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (levelSpacing_nonneg L j) (levelSpacing_anti hL h) m
  refine norm_curlAdjointCurl_le_of_twistField_layer_of_regular ι hL hΩ hsep hϱ A U₀ Y hα₀ hb hG
    (fun p ↦ ?_) hY hg l ?_ ?_
  · exact (hU₀.1 p (LatticePlaquette.meets_univ _ p)).le.trans
      (mul_le_mul_of_nonneg_left (hsp _ _ 2 ((le_max_left _ _).trans (le_max_left _ _))) hα₀)
  · exact (hU₀.2 l (Or.inl (Set.mem_univ _))).le.trans
      (mul_le_mul_of_nonneg_left (hsp _ _ 3 (le_max_left _ _)) hα₀)
  · exact (hW.2 l (Or.inl (Set.mem_univ _))).le.trans
      (mul_le_mul_of_nonneg_left (hsp _ _ 3 (le_max_left _ _)) hα₀)

/-- **The induction on the depth closes at fixed constants** (T. Bałaban, CMP 99 (1985), 75,
Theorem 4, the induction (1.61)–(1.64)): REDUCTION of the induction to its step and the a priori
bound. Let `good k c` be the clauses at depth `k`, `X k c` the norm and `S k c` the value bound of a
configuration `c`. If depth `0` has a good `c` with `X ≤ B₁ ε`, every good `c` at depth `k` with
`X ≤ B₁ ε` yields a good `c'` at depth `k + 1` with `S ≤ C₁' B₁ ε` (the perturbative step), and
every such `c'` satisfies the a priori inequality of `le_of_aPrioriBound_of_small` at `α₂ = S`,
then every depth has a good `c` with `X ≤ B₁ ε`, `B₁ = 5 d L B₀`, `ε = α₀ + α₁`. -/
theorem exists_le_of_aPrioriBound_of_step {Cfg : ℕ → Type*} {good : ∀ k, Cfg k → Prop}
    {X S : ∀ k, Cfg k → ℝ} {d L B₀ C₂ C₁' C_E α₀ α₁ : ℝ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hB₀ : 0 ≤ B₀) (hC₂ : 0 ≤ C₂) (hC₁' : 0 ≤ C₁') (hC_E : 0 ≤ C_E) (hα₀ : 0 ≤ α₀)
    (hα₁ : 0 ≤ α₁)
    (h₁ : 72 * d * L ^ 3 * B₀ * C₁' * (5 * d * L * B₀) * (α₀ + α₁) ≤ 1)
    (h₂ : 50 * d * L ^ 3 * C₁' * (5 * d * L * B₀) * (α₀ + α₁) ≤ 1)
    (h₃ : ((20 * d * L ^ 3 + 2 * C_E) * C₁' * (5 * d * L * B₀) +
      2 * (1 + C₂) * C₁' ^ 2 * (5 * d * L * B₀) ^ 2) * (α₀ + α₁) ≤ 1)
    (hX0 : ∀ k c, 0 ≤ X k c) (hS0 : ∀ k c, 0 ≤ S k c)
    (hbase : ∃ c, good 0 c ∧ X 0 c ≤ 5 * d * L * B₀ * (α₀ + α₁))
    (hstep : ∀ k c, good k c → X k c ≤ 5 * d * L * B₀ * (α₀ + α₁) →
      ∃ c', good (k + 1) c' ∧ S (k + 1) c' ≤ C₁' * (5 * d * L * B₀) * (α₀ + α₁))
    (hapr : ∀ k c', good (k + 1) c' → S (k + 1) c' ≤ C₁' * (5 * d * L * B₀) * (α₀ + α₁) →
      X (k + 1) c' ≤ B₀ * (2 * α₀ + d * L ^ 3 * (36 * S (k + 1) c' * X (k + 1) c' +
        50 * S (k + 1) c' ^ 3 + 10 * S (k + 1) c' * α₀) + C_E * S (k + 1) c' * α₀ +
        2 * d * L * α₁ + C₂ * S (k + 1) c' ^ 2)) :
    ∀ k, ∃ c, good k c ∧ X k c ≤ 5 * d * L * B₀ * (α₀ + α₁) := by
  intro k
  induction k with
  | zero => exact hbase
  | succ k ih =>
    obtain ⟨c, hc, hXc⟩ := ih
    obtain ⟨c', hc', hS⟩ := hstep k c hc hXc
    exact ⟨c', hc', le_of_aPrioriBound_of_small hd hL hB₀ hC₂ hC₁' hC_E hα₀ hα₁ (hS0 _ _)
      (hX0 _ _) h₁ h₂ h₃ hS (hapr k c' hc' hS)⟩

section Abstract

variable {V R S : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup R] [Module ℝ R] [AddCommGroup S] [Module ℝ S]

open scoped InnerProductSpace in
/-- **The a priori estimate, abstract form** (T. Bałaban, CMP 99 (1985), 75, Proposition 3,
(1.55)–(1.62), with the stencil factor `L³` of (1.55)): REDUCTION of the estimate to its inputs.
For `T` positive on `Z = ker q ⊓ ker P`, a variational lift `ℋ` and a subadditive `X` with
`X (𝔊 f) ≤ B₀ Y f` and `X (ℋ b) ≤ B₀ N b` ((G), (H)), if `P A = 0`, `⟪z, T A⟫ = ⟪z, J⟫` on `Z`,
`Y J ≤ 2 α₀ + d L³ (36 α₂ X A + 50 α₂³ + 10 α₂ α₀)` ((1.55)), `N (q A) ≤ β₁ + C₂ α₂²` ((1.56)),
`36 d L³ B₀ α₂ ≤ 1 / 2` and `50 d L³ α₂ ≤ 1`, then
`X A ≤ B₀ (4 α₀ + 2 β₁ + 2 (1 + C₂) α₂² + 20 d L³ α₀ α₂)`. -/
theorem le_of_constrainedGreen_of_lift_of_curlBound {T : V →ₗ[ℝ] V} {q : V →ₗ[ℝ] R}
    {P : V →ₗ[ℝ] S} (hpos : (LinearMap.ker q ⊓ LinearMap.ker P).IsPosOn T)
    {ℋ : R →ₗ[ℝ] V} (hq : ∀ b, q (ℋ b) = b) (hP : ∀ b, P (ℋ b) = 0)
    (hvar : ∀ b, ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T (ℋ b)⟫_ℝ = 0)
    {X Y : V → ℝ} {Nb : R → ℝ} {B₀ : ℝ} (hX : ∀ u v, X (u + v) ≤ X u + X v)
    (hG : ∀ f, X ((LinearMap.ker q ⊓ LinearMap.ker P).constrainedGreen T hpos f : V) ≤ B₀ * Y f)
    (hH : ∀ b, X (ℋ b) ≤ B₀ * Nb b) {A J : V} (hA : P A = 0)
    (hJ : ∀ z ∈ LinearMap.ker q ⊓ LinearMap.ker P, ⟪z, T A⟫_ℝ = ⟪z, J⟫_ℝ)
    (hX0 : 0 ≤ X A) (hB₀ : 0 ≤ B₀) {d L α₀ α₂ β₁ C₂ : ℝ}
    (hY : Y J ≤ 2 * α₀ + d * L ^ 3 * (36 * α₂ * X A + 50 * α₂ ^ 3 + 10 * α₂ * α₀))
    (hN : Nb (q A) ≤ β₁ + C₂ * α₂ ^ 2) (h36 : 36 * d * L ^ 3 * B₀ * α₂ ≤ 1 / 2)
    (h50 : 50 * d * L ^ 3 * α₂ ≤ 1) :
    X A ≤ B₀ * (4 * α₀ + 2 * β₁ + 2 * (1 + C₂) * α₂ ^ 2 + 20 * d * L ^ 3 * α₀ * α₂) := by
  have h1 := Submodule.le_of_constrainedGreen_of_lift_of_absorb hpos hq hP hvar hX hG hH hA hJ
    hX0 hB₀ (y₀ := 2 * α₀ + d * L ^ 3 * (50 * α₂ ^ 3 + 10 * α₂ * α₀))
    (c := 36 * d * L ^ 3 * α₂) (by linarith only [hY]) hN (by linarith only [h36])
  have h2 : 50 * d * L ^ 3 * α₂ * α₂ ^ 2 ≤ 1 * α₂ ^ 2 :=
    mul_le_mul_of_nonneg_right h50 (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 hB₀
  nlinarith only [h1, h3]

end Abstract

open scoped InnerProductSpace in
/-- **Witness**: the premises of `le_of_constrainedGreen_of_lift_of_curlBound` hold together at
`V = ℂ` (a real inner product space), `q = Re`, `P = 0`, `T = 1`, the real embedding as the lift,
`X = Y = N = ‖·‖`, `B₀ = 1` (there `𝔊 f = (Im f) i`), the field `A = J = 1 + i`,
`d = L = α₀ = β₁ = 1`, `C₂ = 0` and `α₂ = 10⁻²`.
Exercises: (i) premise satisfiability, jointly; (iii) the field, the data, `α₂` and the Green
operator are nonzero, stated in the same example. Not (ii). -/
theorem le_of_constrainedGreen_of_lift_of_curlBound_witness :
    ∃ hpos : (LinearMap.ker Complex.reLm ⊓ LinearMap.ker (0 : ℂ →ₗ[ℝ] ℝ)).IsPosOn
        (LinearMap.id : ℂ →ₗ[ℝ] ℂ),
      (∀ b, Complex.reLm (Complex.ofRealCLM.toLinearMap b) = b) ∧
      (∀ b, (0 : ℂ →ₗ[ℝ] ℝ) (Complex.ofRealCLM.toLinearMap b) = 0) ∧
      (∀ b, ∀ z ∈ LinearMap.ker Complex.reLm ⊓ LinearMap.ker (0 : ℂ →ₗ[ℝ] ℝ),
        ⟪z, (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (Complex.ofRealCLM.toLinearMap b)⟫_ℝ = 0) ∧
      (∀ u v : ℂ, ‖u + v‖ ≤ ‖u‖ + ‖v‖) ∧
      (∀ f, ‖((LinearMap.ker Complex.reLm ⊓ LinearMap.ker (0 : ℂ →ₗ[ℝ] ℝ)).constrainedGreen
        LinearMap.id hpos f : ℂ)‖ ≤ 1 * ‖f‖) ∧
      (∀ b : ℝ, ‖Complex.ofRealCLM.toLinearMap b‖ ≤ 1 * ‖b‖) ∧
      (0 : ℂ →ₗ[ℝ] ℝ) (1 + Complex.I) = 0 ∧
      (∀ z ∈ LinearMap.ker Complex.reLm ⊓ LinearMap.ker (0 : ℂ →ₗ[ℝ] ℝ),
        ⟪z, (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (1 + Complex.I)⟫_ℝ = ⟪z, 1 + Complex.I⟫_ℝ) ∧
      0 ≤ ‖(1 : ℂ) + Complex.I‖ ∧ (0 : ℝ) ≤ 1 ∧
      ‖(1 : ℂ) + Complex.I‖ ≤ 2 * 1 + 1 * 1 ^ 3 * (36 * (1 / 100) * ‖(1 : ℂ) + Complex.I‖ +
        50 * (1 / 100) ^ 3 + 10 * (1 / 100) * 1) ∧
      ‖Complex.reLm (1 + Complex.I)‖ ≤ 1 + 0 * (1 / 100) ^ 2 ∧
      36 * 1 * (1 : ℝ) ^ 3 * 1 * (1 / 100) ≤ 1 / 2 ∧ 50 * 1 * (1 : ℝ) ^ 3 * (1 / 100) ≤ 1 ∧
      (1 : ℂ) + Complex.I ≠ 0 ∧
      (LinearMap.ker Complex.reLm ⊓ LinearMap.ker (0 : ℂ →ₗ[ℝ] ℝ)).constrainedGreen
        LinearMap.id hpos (1 + Complex.I) ≠ 0 := by
  obtain ⟨hpos, hq, hP, hvar, hA, -, hG1⟩ := Submodule.sub_lift_eq_constrainedGreen_witness
  have hGf : ∀ f : ℂ, ((LinearMap.ker Complex.reLm ⊓ LinearMap.ker (0 : ℂ →ₗ[ℝ] ℝ)).constrainedGreen
      LinearMap.id hpos f : ℂ) = (f.im : ℂ) * Complex.I := fun f ↦ by
    refine Submodule.constrainedGreen_eq hpos (Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 ?_,
      LinearMap.mem_ker.2 (LinearMap.zero_apply _)⟩) fun z hz ↦ ?_
    · simp
    · have hre : z.re = 0 := by simpa using LinearMap.mem_ker.1 (Submodule.mem_inf.1 hz).1
      simp [Complex.inner, Complex.mul_re, Complex.mul_im, hre]
  have h2 : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
  refine ⟨hpos, hq, hP, hvar, norm_add_le, fun f ↦ ?_, fun b ↦ by simp, hA, fun _ _ ↦ rfl,
    norm_nonneg _, zero_le_one, by nlinarith [norm_nonneg ((1 : ℂ) + Complex.I)], by simp,
    by norm_num, by norm_num, fun h ↦ by simpa using congrArg Complex.re h, fun h ↦ ?_⟩
  · rw [hGf, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact Complex.abs_im_le_norm f
  · have h' := congrArg Subtype.val h
    rw [hG1] at h'
    exact Complex.I_ne_zero h'

/-- **Witness**: the premises of `exists_le_of_aPrioriBound_of_step` hold together at one
configuration per depth (`Cfg k = Unit`), every clause true, the norm `X = 4 ⋅ 10⁻³` and the value
bound `S = 10⁻²` at every depth, with the constants of `le_of_aPrioriBound_of_small_witness`.
Exercises: (i) premise satisfiability, jointly, at nonzero norms and `ε`. Not (ii), not (iii):
the configurations are abstract. -/
theorem exists_le_of_aPrioriBound_of_step_witness :
    ∃ d L B₀ C₂ C₁' C_E α₀ α₁ : ℝ, 1 ≤ d ∧ 1 ≤ L ∧ 0 ≤ B₀ ∧ 0 ≤ C₂ ∧ 0 ≤ C₁' ∧ 0 ≤ C_E ∧
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧
      72 * d * L ^ 3 * B₀ * C₁' * (5 * d * L * B₀) * (α₀ + α₁) ≤ 1 ∧
      50 * d * L ^ 3 * C₁' * (5 * d * L * B₀) * (α₀ + α₁) ≤ 1 ∧
      ((20 * d * L ^ 3 + 2 * C_E) * C₁' * (5 * d * L * B₀) +
        2 * (1 + C₂) * C₁' ^ 2 * (5 * d * L * B₀) ^ 2) * (α₀ + α₁) ≤ 1 ∧
      (∃ _ : Unit, True ∧ (1 / 250 : ℝ) ≤ 5 * d * L * B₀ * (α₀ + α₁)) ∧
      (∀ (_ : ℕ) (_ : Unit), True → (1 / 250 : ℝ) ≤ 5 * d * L * B₀ * (α₀ + α₁) →
        ∃ _ : Unit, True ∧ (1 / 100 : ℝ) ≤ C₁' * (5 * d * L * B₀) * (α₀ + α₁)) ∧
      (∀ (_ : ℕ) (_ : Unit), True → (1 / 100 : ℝ) ≤ C₁' * (5 * d * L * B₀) * (α₀ + α₁) →
        (1 / 250 : ℝ) ≤ B₀ * (2 * α₀ + d * L ^ 3 * (36 * (1 / 100) * (1 / 250) +
          50 * (1 / 100) ^ 3 + 10 * (1 / 100) * α₀) + C_E * (1 / 100) * α₀ +
          2 * d * L * α₁ + C₂ * (1 / 100) ^ 2)) ∧ 0 < α₀ + α₁ := by
  refine ⟨1, 1, 1, 0, 1, 1, 1 / 1000, 1 / 1000, ?_⟩
  norm_num

omit [NeZero n] in
open scoped Matrix.Norms.L2Operator in
/-- **Witness**: the premises of `norm_curlAdjointCurl_le_of_mem_domainRegularSet` hold together at
depth `0`, `ϱ = 4 L`, `A` the `2 × 2` matrices, a curved background `U₀` (its plaquette in the
plane `(μ₀, ν₀)` is not `1` at any site) and the field `Y = 1 ≠ 0`, both `U₀` and `e^{iY} U₀` in
the class at `α₀ = 4 d + 3`, with `b = 1` and `G = 0`.
Exercises: (i) premise satisfiability, jointly; (iii) the background is curved and `Y` is nonzero,
stated in the same example. Not (ii). -/
theorem norm_curlAdjointCurl_le_of_mem_domainRegularSet_curved_witness {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) (L : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) :
    ∃ (U₀ : LatticeLink (ι → ZMod n) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ x, plaquetteHolonomy (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) U₀ ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ l, Y l ≠ 0) ∧ (∀ j, 1 ≤ j → j < 0 → Ω (j + 1) ⊆ Ω j) ∧
      (∀ j, 1 ≤ j → j < 0 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), 4 * (L : ℝ) * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
          ℝ)) ∧
      U₀ ∈ domainRegularSet (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) L
        (fun _ ↦ 4 * Fintype.card ι + 3) (fun _ ↦ 4 * Fintype.card ι + 3) Ω 0 Set.univ ∧
      twistField U₀ Y ∈ domainRegularSet (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) L
        (fun _ ↦ 4 * Fintype.card ι + 3) (fun _ ↦ 4 * Fintype.card ι + 3) Ω 0 Set.univ ∧
      (∀ l, ‖(Y l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 * (layerScale L 0 Ω l.site)⁻¹) ∧
      ∀ (ν : ι) (l : LatticeLink (ι → ZMod n) ι),
        ‖covariantGrad (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 U₀
          (fun l ↦ (Y l : Matrix (Fin 2) (Fin 2) ℂ)) ν l‖ ≤
          0 * (layerScale L 0 Ω l.site ^ 2)⁻¹ := by
  obtain ⟨U₀, Y, hcurv, hY0, hΩ, hsep, hP, hY, hg, hD₀, hD⟩ :=
    norm_curlAdjointCurl_le_of_twistField_layer_of_regular_curved_witness hμν L Ω
  have hls : ∀ x, layerScale L 0 Ω x = 1 := fun x ↦ by
    simp [layerScale, layer, Nat.findGreatest_zero]
  have hsp : ∀ j, j ≤ 0 → levelSpacing L j = 1 := fun j hj ↦ by
    rw [Nat.le_zero.1 hj]
    simp [levelSpacing]
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hcl : ∀ W : LatticeLink (ι → ZMod n) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ l, ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 W l‖ ≤
        4 * Fintype.card ι * (layerScale L 0 Ω l.site ^ 3)⁻¹) →
      W ∈ domainRegularSet (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) L
        (fun _ ↦ 4 * Fintype.card ι + 3) (fun _ ↦ 4 * Fintype.card ι + 3) Ω 0 Set.univ := by
    intro W hW
    refine ⟨fun p _ ↦ ?_, fun l _ ↦ ?_⟩
    · change ‖_‖ < (4 * (Fintype.card ι : ℝ) + 3) * levelSpacing L
        (plaquetteLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 0 Ω p) ^ 2
      rw [hsp _ (plaquetteLayer_le _ _ _ p), one_pow, mul_one]
      have h := (norm_sub_le _ _).trans (show ‖((plaquetteHolonomy
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ)‖ +
          ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 by
        rw [CStarRing.norm_coe_unitary, norm_one]; norm_num)
      linarith only [h, hd]
    · change ‖_‖ < (4 * (Fintype.card ι : ℝ) + 3) * levelSpacing L
        (linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 0 Ω l) ^ 3
      rw [hsp _ (linkLayer_le _ _ _ l), one_pow, mul_one]
      have h := hW l
      rw [hls, one_pow, inv_one, mul_one] at h
      linarith only [h]
  exact ⟨U₀, Y, hcurv, hY0, hΩ, hsep, hcl U₀ hD₀, hcl _ hD, hY, hg⟩

open scoped Real in
/-- **The rows at a background of the class are the block-sum averages**: the derivative
identification `exists_hasFDerivAt_towerNewCoord_apply_of_layer` at every background in a class
`domainRegularSet` at `α₀` on the torus (any link observable), through `ε₀ = L² α₀`, for
separations `ϱ ≥ 2 (d + 1) (3 s + 5 L + 2) L`: at a link `c` of a level `i` of the layer of its
corner, for every choice of contours `F`, `Y ↦ Q_{K-i}(U, Y)(c)` has derivative at `0` the row `c`
of the block-sum average `Q^B_i(U)`. -/
theorem exists_hasFDerivAt_towerNewCoord_apply_of_mem_domainRegularSet {A : Type*}
    [CStarAlgebra A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
    IsMultiscaleGeometry L k Ω → ∀ {ϱ : ℝ}, (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ {s : ℕ}, Fintype.card ι + 1 ≤ s →
    2 * ((Fintype.card ι + 1) * (3 * s + 5 * L + 2) : ℝ) * L ≤ ϱ →
    ∀ (S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (εl : ℕ → ℝ)
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α₀ : ℝ}, 0 ≤ α₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ((L : ℝ) ^ 2 * α₀) ≤
      1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * α₀) < r →
    U ∈ domainRegularSet (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) S L
      (fun _ ↦ α₀) εl Ω k Set.univ →
    ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    ∃ f : FineField ι A L N K →L[ℝ] selfAdjoint A,
      HasFDerivAt (fun Y ↦ towerNewCoord F U i Y c) f 0 ∧
        ∀ Y, f Y = towerBlockSumAverage F U i Y c := by
  obtain ⟨r, hr, H⟩ := exists_hasFDerivAt_towerNewCoord_apply_of_layer (ι := ι) (A := A) hL
  refine ⟨r, hr, fun N K _ hN k hkK Ω hgeom ϱ hsep s hs hϱ S εl U α₀ hα₀ hC hεr hU F hF i hiK c
    hji ↦ H N K hN hkK Ω U (by positivity) hC hεr hF hiK c hji hs fun p hp ↦ ?_⟩
  have hpos : ∀ z, 0 < layerScale L k Ω z := fun z ↦ layerScale_pos (by omega) z
  have h1 := (hU.1 p (LatticePlaquette.meets_univ _ p)).le
  have h2 : levelSpacing L (plaquetteLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
      k Ω p) ^ 2 ≤ (layerScale L k Ω p.site ^ 2)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (levelSpacing_nonneg L _)
      (levelSpacing_anti hgeom.one_le ((le_max_left _ _).trans (le_max_left _ _))) 2
  have h3 : layerScale L k Ω (towerCorner L N K i c.site) ≤ L * layerScale L k Ω p.site :=
    layerScale_le_mul_layerScale_of_torusDist_le hgeom hsep (by positivity) hϱ
      ((torusDist_comm _ _).trans_le hp)
  have h5 : layerScale L k Ω (towerCorner L N K i c.site) ^ 2 ≤
      ((L : ℝ) * layerScale L k Ω p.site) ^ 2 := pow_le_pow_left₀ (hpos _).le h3 2
  have h6 : (layerScale L k Ω p.site ^ 2)⁻¹ =
      (L : ℝ) ^ 2 / ((L : ℝ) * layerScale L k Ω p.site) ^ 2 := by
    have hp0 := (hpos p.site).ne'
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    field_simp
  have h4 : (layerScale L k Ω p.site ^ 2)⁻¹ ≤
      (L : ℝ) ^ 2 / layerScale L k Ω (towerCorner L N K i c.site) ^ 2 :=
    h6.trans_le (div_le_div_of_nonneg_left (by positivity) (pow_pos (hpos _) 2) h5)
  calc ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖
      ≤ α₀ * (layerScale L k Ω p.site ^ 2)⁻¹ := h1.trans (mul_le_mul_of_nonneg_left h2 hα₀)
    _ ≤ α₀ * ((L : ℝ) ^ 2 / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) :=
        mul_le_mul_of_nonneg_left h4 hα₀
    _ = (L : ℝ) ^ 2 * α₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2 := by ring

open scoped Real Matrix.Norms.L2Operator in
/-- **Witness**: the premises of `exists_hasFDerivAt_towerNewCoord_apply_of_mem_domainRegularSet`
hold together for every `r > 0` at depth `0` (`Ω = ∅`; nesting, separation and the corner condition
are void there), `N = 2 ((2 d + 3) L + 1)`, `A` the `2 × 2` matrices, the zero link observable and
a curved background (its plaquette in the plane `(μ₀, ν₀)` is not `1` at any site) in the class at
a positive `α₀` below both smallness bounds.
Exercises: (i) premise satisfiability, jointly, at every `r > 0`; (iii) the background is curved,
stated in the same example. Not (ii). -/
theorem hasFDerivAt_towerNewCoord_of_mem_domainRegularSet_curved_witness {L : ℕ}
    [NeZero L] {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {r : ℝ} (hr : 0 < r) :
    ∃ (N : ℕ) (_ : NeZero N) (α₀ : ℝ)
      (U : LatticeLink (ι → ZMod (towerSize L N 0)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N ∧
      IsMultiscaleGeometry L 0 (fun _ ↦ (∅ : Finset (ι → ZMod (towerSize L N 0)))) ∧ 0 < α₀ ∧
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ((L : ℝ) ^ 2 * α₀) ≤
        1 / 3 ∧
      8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * α₀) < r ∧
      U ∈ domainRegularSet (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 0)))
        (fun _ _ ↦ 0) L (fun _ ↦ α₀) (fun _ ↦ 1) (fun _ ↦ ∅) 0 Set.univ ∧
      ∀ x, plaquetteHolonomy (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 0))) U
        ⟨x, μ₀, ν₀, hμν⟩ ≠ 1 := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hD0 : 0 < 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := by
    positivity
  have hd0 : (0 : ℝ) < 8 * (Fintype.card ι + 1) ^ 2 := by positivity
  have hL0' := hL0.ne'
  have hD0' := hD0.ne'
  have hd0' := hd0.ne'
  obtain ⟨α₀, hα₀, h1, h2⟩ : ∃ α₀ : ℝ, 0 < α₀ ∧
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ((L : ℝ) ^ 2 * α₀) ≤
        1 / 3 ∧ 8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * α₀) < r := by
    refine ⟨min (1 / (3 * (432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
      (L : ℝ) ^ 2)) (r / (2 * (8 * (Fintype.card ι + 1) ^ 2) * (L : ℝ) ^ 2)),
      lt_min (by positivity) (by positivity), ?_, ?_⟩
    · calc 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ((L : ℝ) ^ 2 *
            min (1 / (3 * (432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
              (L : ℝ) ^ 2)) (r / (2 * (8 * (Fintype.card ι + 1) ^ 2) * (L : ℝ) ^ 2)))
          ≤ 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ((L : ℝ) ^ 2 *
            (1 / (3 * (432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
              (L : ℝ) ^ 2))) := by gcongr; exact min_le_left _ _
        _ = 1 / 3 := by field_simp
    · calc 8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 *
            min (1 / (3 * (432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
              (L : ℝ) ^ 2)) (r / (2 * (8 * (Fintype.card ι + 1) ^ 2) * (L : ℝ) ^ 2)))
          ≤ 8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 *
            (r / (2 * (8 * (Fintype.card ι + 1) ^ 2) * (L : ℝ) ^ 2))) := by
            gcongr; exact min_le_right _ _
        _ = r / 2 := by field_simp
        _ < r := by linarith
  have : NeZero (2 * ((2 * Fintype.card ι + 3) * L + 1)) := ⟨by positivity⟩
  obtain ⟨U, hU, -, hcurv⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (2 * ((2 * Fintype.card ι + 3) * L + 1)) 0)))
    hμν (η := α₀ / 2) (by positivity)
  refine ⟨2 * ((2 * Fintype.card ι + 3) * L + 1), inferInstance, α₀, U,
    Nat.le_mul_of_pos_left _ (NeZero.pos L),
    ⟨NeZero.one_le, by simp, fun j _ h0 ↦ absurd h0 (by omega),
      fun j h1 h0 ↦ absurd h0 (by omega)⟩, hα₀, h1, h2, ⟨fun p _ ↦ ?_, fun l _ ↦ ?_⟩, hcurv⟩
  · change ‖_‖ < α₀ * levelSpacing L (plaquetteLayer
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (2 * ((2 * Fintype.card ι + 3) * L + 1)) 0)))
        0 (fun _ ↦ ∅) p) ^ 2
    rw [Nat.le_zero.1 (plaquetteLayer_le _ _ _ p)]
    simp only [levelSpacing, pow_zero, inv_one, one_pow, mul_one]
    linarith only [hU p, hα₀]
  · change ‖(0 : Matrix (Fin 2) (Fin 2) ℂ)‖ < 1 * levelSpacing L (linkLayer
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (2 * ((2 * Fintype.card ι + 3) * L + 1)) 0)))
        0 (fun _ ↦ ∅) l) ^ 3
    rw [norm_zero]
    exact mul_pos one_pos (pow_pos (levelSpacing_pos (NeZero.pos L) _) 3)

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_curlAdjointCurl_le_of_twistField_layer_of_regular'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_curlAdjointCurl_le_of_twistField_layer_of_regular

/-- info:
'LatticeGauge.Multiscale.le_of_aPrioriBound_of_small'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_of_aPrioriBound_of_small

/-- info:
'LatticeGauge.Multiscale.norm_curlAdjointCurl_le_of_twistField_layer_of_regular_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_curlAdjointCurl_le_of_twistField_layer_of_regular_curved_witness

/-- info:
'LatticeGauge.Multiscale.le_of_aPrioriBound_of_small_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_of_aPrioriBound_of_small_witness

/-- info:
'LatticeGauge.Multiscale.norm_curlAdjointCurl_le_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_curlAdjointCurl_le_of_mem_domainRegularSet

/-- info:
'LatticeGauge.Multiscale.exists_le_of_aPrioriBound_of_step'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_le_of_aPrioriBound_of_step

/-- info:
'LatticeGauge.Multiscale.le_of_constrainedGreen_of_lift_of_curlBound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_of_constrainedGreen_of_lift_of_curlBound

/-- info:
'LatticeGauge.Multiscale.le_of_constrainedGreen_of_lift_of_curlBound_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_of_constrainedGreen_of_lift_of_curlBound_witness

/-- info:
'LatticeGauge.Multiscale.exists_le_of_aPrioriBound_of_step_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_le_of_aPrioriBound_of_step_witness

/-- info:
'LatticeGauge.Multiscale.norm_curlAdjointCurl_le_of_mem_domainRegularSet_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_curlAdjointCurl_le_of_mem_domainRegularSet_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_hasFDerivAt_towerNewCoord_apply_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_hasFDerivAt_towerNewCoord_apply_of_mem_domainRegularSet

/-- info:
'LatticeGauge.Multiscale.hasFDerivAt_towerNewCoord_of_mem_domainRegularSet_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.hasFDerivAt_towerNewCoord_of_mem_domainRegularSet_curved_witness
