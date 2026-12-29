/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletWardCorrection
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectSecondJetHolder

/-!
# The transported Hölder bound of the adjoint gauge defect with Dirichlet conditions

T. Bałaban, CMP 99 (1985), 389, pp. 417–419 and (3.128)–(3.133), on `S = Ω₀` with Dirichlet
conditions: the covariant differences and the transported Hölder bounds of the adjoint gauge defect
`𝒲_Sᴴ = R_S G′_S ((H - Ξ)_S D_S)ᴴ` on the `1`-forms of the links with an end point in `S`, and of
the solutions of `t = s + Θ_S t`, at one geometry (the class forms are in
`MultiscaleDirichletWardCorrectionHolder`).

## Main statements

* `Multiscale.norm_euclideanField_torusDiff_extend_projection_conjTranspose_le_of_cells`:
  `D R_S G′ Kᴴ : X_q → X_{q-2}` at one geometry.
* `Multiscale.norm_pathHolonomy_extend_projection_conjTranspose_sub_le_of_cells`,
  `Multiscale.norm_pathHolonomy_extend_projection_inv_conjTranspose_sub_le_of_cells`: the
  transported Hölder bounds of `R_S G′ Kᴴ` and of `R_S G′ Dᴴ` on `X_q` at one geometry.
* `Multiscale.norm_pathHolonomy_extend_gaugeDefect_on_conjTranspose_sub_le_of_cells`: the
  transported Hölder bound of `𝒲_Sᴴ` on `X_q` at one geometry.
* `Multiscale.norm_map_euclideanField_sub_le_of_eq_add_extend_sub`,
  `Multiscale.norm_euclideanField_extend_sub_le_add`: differences of extensions by zero.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The covariant differences of `R_S G′ Kᴴ` with Dirichlet conditions, `X_q → X_{q-2}`, at one
geometry** (the form of `norm_euclideanField_torusDiffMatrix_projection_conjTranspose_le_of_cells`
for a matrix `R_S` on the site fields of a domain `S`, read through the extension by zero): if
`G′ f` vanishes off `S` for every `f` (as `G′_S` extended by zero does), `G′` and `D G′` have the
cell bounds of CMP 99 (3.42) and `D (1 - R_S) : Y_{q-1} → X_{q-2}` at the norm `C_P`, then a
`1`-form with `‖a(x, μ)‖ ≤ A ℓ(x)^q e^{-λ D(x, c₀)}` gives
`‖(D R_S G′ Kᴴ a)(z, μ)‖ ≤ (1 + C_P) C_G C_K A ℓ(z)^{q-2} e^{-λ D(z, c₀)}` with the constants of the
torus. Proof: `R_S v|_S = v|_S - (1 - R_S) v|_S` and `v = G′ Kᴴ a` is its own extension. -/
theorem norm_euclideanField_torusDiff_extend_projection_conjTranspose_le_of_cells
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (hsupp : ∀ (f : (ι → ZMod n) × κ → ℂ) (y : (ι → ZMod n) × κ), y.1 ∉ S → (G' *ᵥ f) y = 0)
    {B₁ δ' : ℝ} (hB₁ : 0 ≤ B₁)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField (G' *ᵥ f) x‖ ≤ B₁ * layerScale L k Ω x ^ 2 *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ (G' *ᵥ f)) (x, μ)‖ ≤ B₁ * layerScale L k Ω x *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (K : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hK : ∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 * ‖K j y‖ ≤
      E₀ * ((if j.1.1 = y.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)))
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)
    (q : ℤ) {lam lam₀ b CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hb : 0 < b)
    (hCP : 0 ≤ CP) (hrate : ((q - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (hP : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y μ, ‖euclideanField (torusDiffMatrix U *ᵥ Function.extend Subtype.val
        ((1 - R) *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ t z.1) 0) (y, μ)‖ ≤
          CP * A' * layerScale L k Ω y ^ (q - 2) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (a : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ l : (ι → ZMod n) × ι, ‖euclideanField a l‖ ≤
      A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (z : ι → ZMod n) (μ : ι) :
    ‖euclideanField (torusDiffMatrix U *ᵥ Function.extend
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
      (R *ᵥ fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (G' *ᵥ (Kᴴ *ᵥ a)) y.1) 0) (z, μ)‖ ≤
      (1 + CP) * (B₁ * (L : ℝ) ^ (q - 3).natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam₀)) * A *
        layerScale L k Ω z ^ (q - 2) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have hK1 := norm_euclideanField_conjTranspose_mulVec_le_of_entry_adjacent hgeom hϱ hsep K hE₀
    hK q hlam c₀ a hA ha
  have hA₁ : 0 ≤ 2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ *
      (L : ℝ) ^ (q - 1).natAbs * Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) * A :=
    by positivity
  have hTv : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ x : ι → ZMod n,
        ‖(euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin) g x‖ ≤
          B₁ * layerScale L k Ω x ^ (2 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m := fun c hc g m hgc hgm x ↦ by
    have h := hG c hc g m hgc hgm x
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, zpow_ofNat] using h
  have hTd : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ l : (ι → ZMod n) × ι,
        ‖(euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ
          (torusDiffMatrix U * G').mulVecLin) g l‖ ≤
          B₁ * layerScale L k Ω l.1 ^ (1 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              l.1)) * m := fun c hc g m hgc hgm l ↦ by
    have h := hD c hc g m hgc hgm l.1 l.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, zpow_one, Prod.mk.eta] using h
  have hrate' : ((q - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) :=
    hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hv := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ
    (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin) (fun x ↦ x) hB₁ hTv (q - 3) hlam hb
    hrate' hsum c₀ (Kᴴ *ᵥ a) hA₁ hK1
  have hd := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ
    (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U * G').mulVecLin)
    Prod.fst hB₁ hTd (q - 3) hlam hb hrate' hsum c₀ (Kᴴ *ᵥ a) hA₁ hK1 (z, μ)
  have e3 : q - 3 + 2 = q - 1 := by ring
  have e2 : q - 3 + 1 = q - 2 := by ring
  rw [e2] at hd
  simp only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
    Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hd
  have hGt : ∀ y, ‖euclideanField (G' *ᵥ (Kᴴ *ᵥ a)) y‖ ≤
      B₁ * (L : ℝ) ^ (q - 3).natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) * A) *
        layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) :=
    fun y ↦ by
      have h := hv y
      rw [e3] at h
      simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
        Matrix.mulVecLin_apply] using h
  have hPt := hP _ _ hGt z μ
  have ht : Function.extend
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
      (R *ᵥ fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (G' *ᵥ (Kᴴ *ᵥ a)) y.1) 0 =
      (G' *ᵥ (Kᴴ *ᵥ a)) - Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
        ((1 - R) *ᵥ fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (G' *ᵥ (Kᴴ *ᵥ a)) y.1) 0 := by
    funext w
    by_cases hw : w.1 ∈ S
    · obtain ⟨w', rfl⟩ : ∃ w' : {x : (ι → ZMod n) × κ // x.1 ∈ S}, w'.1 = w := ⟨⟨w, hw⟩, rfl⟩
      simp only [Pi.sub_apply, Subtype.val_injective.extend_apply, sub_mulVec, one_mulVec,
        sub_sub_cancel]
    · have hn : ¬∃ w' : {x : (ι → ZMod n) × κ // x.1 ∈ S}, w'.1 = w :=
        fun ⟨w', hw'⟩ ↦ hw (hw' ▸ w'.2)
      rw [Pi.sub_apply, Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn,
        hsupp _ w hw, Pi.zero_apply, sub_zero]
  have he : ∀ u v : ((ι → ZMod n) × ι) × κ → ℂ,
      euclideanField (u - v) (z, μ) = euclideanField u (z, μ) - euclideanField v (z, μ) :=
    fun u v ↦ by
      ext i
      rfl
  rw [ht, mulVec_sub, he]
  refine ((norm_sub_le _ _).trans (add_le_add hd hPt)).trans ?_
  have hz := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z
  calc _ = (1 + CP) * (B₁ * (L : ℝ) ^ (q - 3).natAbs *
        Real.exp ((2 * lam + b) * Fintype.card ι) * layerSumConst (Fintype.card ι) L b) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam)) * A *
        layerScale L k Ω z ^ (q - 2) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
        ring
    _ ≤ _ := by gcongr

/-- **The transported Hölder bound of `R_S G′ Kᴴ` with Dirichlet conditions on `X_q`, at one
geometry**: under the hypotheses of
`norm_euclideanField_torusDiff_extend_projection_conjTranspose_le_of_cells` and `ϱ ≥ 2 L`, for every
word `w` from `x` of length at most `ℓ(x)` and `β ≤ 1`, `u = R_S G′ Kᴴ a` extended by zero has
`‖T_w u(x_w) - u(x)‖ ≤ (1 + C_P) C_G C_K L^{|q-2|} e^{λ₀ L} A ℓ(x)^{q-1} (|w| / ℓ(x))^β
e^{-λ D(x, c₀)}` (`norm_pathHolonomy_apply_sub_le_zpow_of_covariantDiff_le`). -/
theorem norm_pathHolonomy_extend_projection_conjTranspose_sub_le_of_cells
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ) (hϱL : 2 * (L : ℝ) ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (hsupp : ∀ (f : (ι → ZMod n) × κ → ℂ) (y : (ι → ZMod n) × κ), y.1 ∉ S → (G' *ᵥ f) y = 0)
    {B₁ δ' : ℝ} (hB₁ : 0 ≤ B₁)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField (G' *ᵥ f) x‖ ≤ B₁ * layerScale L k Ω x ^ 2 *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ (G' *ᵥ f)) (x, μ)‖ ≤ B₁ * layerScale L k Ω x *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (K : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hK : ∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 * ‖K j y‖ ≤
      E₀ * ((if j.1.1 = y.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)))
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)
    (q : ℤ) {lam lam₀ b CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hb : 0 < b)
    (hCP : 0 ≤ CP) (hrate : ((q - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (hP : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y μ, ‖euclideanField (torusDiffMatrix U *ᵥ Function.extend Subtype.val
        ((1 - R) *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ t z.1) 0) (y, μ)‖ ≤
          CP * A' * layerScale L k Ω y ^ (q - 2) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (a : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ l : (ι → ZMod n) × ι, ‖euclideanField a l‖ ≤
      A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (x : ι → ZMod n) (w : List (ι × Bool)) (hw : (w.length : ℝ) ≤ layerScale L k Ω x) {β : ℝ}
    (hβ : β ≤ 1) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (euclideanField (Function.extend
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
          (R *ᵥ fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (G' *ᵥ (Kᴴ *ᵥ a)) y.1) 0)
          (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
      euclideanField (Function.extend
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
          (R *ᵥ fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (G' *ᵥ (Kᴴ *ᵥ a)) y.1) 0) x‖ ≤
      (1 + CP) * (B₁ * (L : ℝ) ^ (q - 3).natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam₀)) *
        ((L : ℝ) ^ (q - 2).natAbs * Real.exp (lam₀ * (1 * L))) * A *
        layerScale L k Ω x ^ (q - 1) * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have hd := fun z μ ↦ norm_euclideanField_torusDiff_extend_projection_conjTranspose_le_of_cells
    hgeom hϱ hsep S U G' hsupp hB₁ hG hD K hE₀ hK R q hlam hlam₀ hb hCP hrate hsum c₀ hP a hA ha
    z μ
  have hC : 0 ≤ (1 + CP) * (B₁ * (L : ℝ) ^ (q - 3).natAbs *
      Real.exp ((2 * lam₀ + b) * Fintype.card ι) * layerSumConst (Fintype.card ι) L b) *
      (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
        Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam₀)) * A := by positivity
  have h := norm_pathHolonomy_apply_sub_le_zpow_of_covariantDiff_le hgeom hsep hϱL U _ (q - 1)
    hlam hC hβ c₀ (fun z μ ↦ (hd z μ).trans_eq (by rw [show q - 1 - 1 = q - 2 by ring])) x w hw
  rw [show q - 1 - 1 = q - 2 by ring] at h
  refine h.trans ?_
  have hx := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hr : 0 ≤ ((w.length : ℝ) / layerScale L k Ω x) ^ β :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hx.le) β
  have hE : Real.exp (lam * (1 * L)) ≤ Real.exp (lam₀ * (1 * L)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlam₀ (by positivity))
  calc _ ≤ (1 + CP) * (B₁ * (L : ℝ) ^ (q - 3).natAbs *
        Real.exp ((2 * lam₀ + b) * Fintype.card ι) * layerSumConst (Fintype.card ι) L b) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam₀)) * A *
        ((L : ℝ) ^ (q - 2).natAbs * Real.exp (lam₀ * (1 * L))) * layerScale L k Ω x ^ (q - 1) *
        ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by gcongr
    _ = _ := by ring

/-- **The transported Hölder bound of `R_S G′ Dᴴ` with Dirichlet conditions on `X_q`, at one
geometry** (the one-geometry step of
`IsUniformAveragingFrame.exists_norm_pathHolonomy_landau_inv_conjTranspose_sub_zpow_le` for a matrix
`R_S` on the site fields of a domain `S`, read through the extension by zero): if `G′ f` vanishes
off `S`, `G′ Dᴴ` has the cell bound `B_V ℓ(x) e^{-δ_V ρ_c(x)} m₀` and the cell Hölder bound
`B_H ℓ(x) (|w| / ℓ(x))^β e^{-δ_H ρ_c(x)} m₀` (the first entry of CMP 99 (3.43)) on the bond fields
read on one cell, and `D (1 - R_S) : Y_{q+1} → X_q` at the norm `C_P`, then for a bond field of
size `A ℓ(y)^q e^{-λ D(y, c₀)}`, `u = R_S G′ Dᴴ J` extended by zero, every word `w` from `x` of
length at most `ℓ(x)` and `β ≤ 1`: `‖T_w u(x_w) - u(x)‖ ≤ (C_H + C_P C_V L^{|q|} e^{λ L})
ℓ(x)^{q+1} (|w| / ℓ(x))^β e^{-λ D(x, c₀)}`, `C_• = B_• L^{|q|} e^{(2λ + b_•) d} S(d, L, b_•) √d A`.
-/
theorem norm_pathHolonomy_extend_projection_inv_conjTranspose_sub_le_of_cells
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ) (hϱL : 2 * (L : ℝ) ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Dm : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (hsupp : ∀ (f : (ι → ZMod n) × κ → ℂ) (y : (ι → ZMod n) × κ), y.1 ∉ S → (G' *ᵥ f) y = 0)
    {BV δV BH δH β : ℝ} (hBV : 0 ≤ BV) (hBH : 0 ≤ BH) (hβ : β ≤ 1)
    (hV : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (J : ((ι → ZMod n) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ l, J l ≠ 0 → layerCorner L k Ω l.1.1 = c) → (∀ l, ‖euclideanField J l‖ ≤ m₀) →
      ∀ x, ‖euclideanField (G' *ᵥ (Dmᴴ *ᵥ J)) x‖ ≤ BV * layerScale L k Ω x *
        Real.exp (-(δV * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (hH : ∀ (x : ι → ZMod n) (w : List (ι × Bool)), (w.length : ℝ) ≤ layerScale L k Ω x →
      ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (J : ((ι → ZMod n) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ l, J l ≠ 0 → layerCorner L k Ω l.1.1 = c) → (∀ l, ‖euclideanField J l‖ ≤ m₀) →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField (G' *ᵥ (Dmᴴ *ᵥ J)) (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
        euclideanField (G' *ᵥ (Dmᴴ *ᵥ J)) x‖ ≤
        BH * layerScale L k Ω x * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(δH * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀)
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)
    (q : ℤ) {lam bV bH CP : ℝ} (hlam : 0 ≤ lam) (hbV : 0 < bV) (hbH : 0 < bH) (hCP : 0 ≤ CP)
    (hrateV : (q.natAbs : ℝ) * Real.log L ≤ (δV - lam - bV) * (ϱ - 1))
    (hsumV : 2 * Fintype.card ι * Real.log L ≤ bV / 2 * (ϱ - 1))
    (hrateH : (q.natAbs : ℝ) * Real.log L ≤ (δH - lam - bH) * (ϱ - 1))
    (hsumH : 2 * Fintype.card ι * Real.log L ≤ bH / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (hP : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (q + 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y μ, ‖euclideanField (torusDiffMatrix U *ᵥ Function.extend Subtype.val
        ((1 - R) *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ t z.1) 0) (y, μ)‖ ≤
          CP * A' * layerScale L k Ω y ^ (q + 1 - 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (J : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ l : (ι → ZMod n) × ι, ‖euclideanField J l‖ ≤
      A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (x : ι → ZMod n) (w : List (ι × Bool)) (hw : (w.length : ℝ) ≤ layerScale L k Ω x) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (euclideanField (Function.extend
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
          (R *ᵥ fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (G' *ᵥ (Dmᴴ *ᵥ J)) y.1) 0)
          (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
      euclideanField (Function.extend
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
          (R *ᵥ fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (G' *ᵥ (Dmᴴ *ᵥ J)) y.1) 0) x‖ ≤
      (BH * (L : ℝ) ^ q.natAbs * Real.exp ((2 * lam + bH) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L bH * (√(Fintype.card ι) * A) +
        CP * (BV * (L : ℝ) ^ q.natAbs * Real.exp ((2 * lam + bV) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L bV * (√(Fintype.card ι) * A)) *
          ((L : ℝ) ^ (q + 1 - 1).natAbs * Real.exp (lam * (1 * L)))) *
        layerScale L k Ω x ^ (q + 1) * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hSV := layerSumConst_nonneg (Fintype.card ι) L bV
  have hv := fun y ↦ norm_euclideanField_inv_conjTranspose_mulVec_le_of_cells hgeom hϱ hsep Dm G'
    hBV hV q hlam hbV hrateV hsumV c₀ J hA hJ y
  have hs := fun (y : ι → ZMod n) (w' : List (ι × Bool))
      (hw' : (w'.length : ℝ) ≤ layerScale L k Ω y) ↦
    norm_pathHolonomy_inv_conjTranspose_mulVec_sub_le_of_cells hgeom hϱ hsep U Dm G' y w' hBH
      (hH y w' hw') q hlam hbH hrateH hsumH c₀ J hA hJ
  have hself : Function.extend
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
      (fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (G' *ᵥ (Dmᴴ *ᵥ J)) y.1) 0 =
      G' *ᵥ (Dmᴴ *ᵥ J) := by
    funext w'
    by_cases hw' : w'.1 ∈ S
    · exact Subtype.val_injective.extend_apply _ _ ⟨w', hw'⟩
    · have hn : ¬∃ y : {x : (ι → ZMod n) × κ // x.1 ∈ S}, y.1 = w' :=
        fun ⟨y, hy⟩ ↦ hw' (hy ▸ y.2)
      rw [Function.extend_apply' _ _ _ hn, Pi.zero_apply, hsupp _ w' hw']
  have ht : ∀ z, euclideanField (Function.extend
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
      (R *ᵥ fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (G' *ᵥ (Dmᴴ *ᵥ J)) y.1) 0) z =
      euclideanField (G' *ᵥ (Dmᴴ *ᵥ J)) z - euclideanField (Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
        ((1 - R) *ᵥ fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (G' *ᵥ (Dmᴴ *ᵥ J)) y.1) 0)
          z := fun z ↦ by
    rw [extend_mulVec_restrict_eq_sub S R (G' *ᵥ (Dmᴴ *ᵥ J)), hself]
    ext i
    rfl
  have hA' : 0 ≤ CP * (BV * (L : ℝ) ^ q.natAbs * Real.exp ((2 * lam + bV) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L bV * (√(Fintype.card ι) * A)) := by positivity
  exact norm_pathHolonomy_apply_sub_le_zpow_of_eq_sub hgeom hsep hϱL U (G' *ᵥ (Dmᴴ *ᵥ J)) _ _ ht
    (q + 1) hlam hA' hβ c₀ hs (hP _ _ hv) x w hw

/-- **The transported Hölder bound of the adjoint gauge defect with Dirichlet conditions,
`𝒲_Sᴴ = R_S G′_S ((H - Ξ)_S D_S)ᴴ`, on `X_q`, at one geometry** (CMP 99 (1985), 389,
(3.128)–(3.133), on `Ω₀ = S`): under the hypotheses of
`norm_euclideanField_extend_gaugeDefect_on_conjTranspose_le_of_cells` (except the value bound of
`1 - R_S`), `ϱ ≥ 2 L`, the cell Hölder
bound `B_H ℓ(x)^{1-β} |w|^β e^{-δ_H ρ_c(x)}` of `G′_S Dᴴ` (the first entry of CMP 99 (3.43)) and
`D (1 - R_S) : Y_{q-1} → X_{q-2}` at the norm `C_P`, a `1`-form `a` on the links of `S` of size
`A ℓ^q e^{-λ D(·, c₀)}` (extended by zero) gives, for every word `w` from `x` of length at most
`ℓ(x)` and `β ≤ 1`, `‖T_w u(x_w) - u(x)‖ ≤ (C_H + C_Ξ e) A ℓ(x)^{q-1} (|w| / ℓ(x))^β
e^{-λ D(x, c₀)}` for `u = 𝒲_Sᴴ a` extended by zero. The proof splits
`((H - Ξ) D)ᴴ = (H D)ᴴ - Dᴴ Ξ`. -/
theorem norm_pathHolonomy_extend_gaugeDefect_on_conjTranspose_sub_le_of_cells [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ) (hϱL : 2 * (L : ℝ) ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) {B₁ δ' Bc δ BH δH β : ℝ}
    (hB₁ : 0 ≤ B₁) (hBc : 0 ≤ Bc) (hδ : 0 < δ) (hδ' : 0 < δ') (hBH : 0 ≤ BH) (hδH : 0 < δH)
    (hβ : β ≤ 1)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField (dirichletSolution S L k Ω U Q a f) x‖ ≤
          B₁ * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ dirichletSolution S L k Ω U Q a f)
          (x, μ)‖ ≤
        B₁ * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀)
    (hGD : ∀ (c : ι → ZMod n) (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
      (J : ((ι → ZMod n) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
      (∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c) → (∀ b, ‖euclideanField J b‖ ≤ H) →
      ∀ x : ι → ZMod n,
        ‖euclideanField (Function.extend Subtype.val
          (((multiscaleOperatorW U Q (cellWeight L k Ω a)).submatrix Subtype.val Subtype.val :
            Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
            (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
          Bc * layerScale L k Ω x *
            Real.exp (-(δ * infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC
              x)) * H)
    (hGH : ∀ (x : ι → ZMod n) (w : List (ι × Bool)), (w.length : ℝ) ≤ layerScale L k Ω x →
      ∀ (c : ι → ZMod n) (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
        (J : ((ι → ZMod n) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
        (∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c) → (∀ b, ‖euclideanField J b‖ ≤ H) →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField (Function.extend Subtype.val
              (((multiscaleOperatorW U Q (cellWeight L k Ω a)).submatrix Subtype.val Subtype.val :
                Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S}
                  {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
                (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
          euclideanField (Function.extend Subtype.val
              (((multiscaleOperatorW U Q (cellWeight L k Ω a)).submatrix Subtype.val Subtype.val :
                Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S}
                  {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
                (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
          BH * layerScale L k Ω x ^ (1 - β) * (w.length : ℝ) ^ β *
            Real.exp (-(δH * infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC
              x)) * H)
    (Hs Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) (hΞh : Ξ.IsHermitian)
    {E₀ e r : ℝ} (hE₀ : 0 ≤ E₀) (he : 0 ≤ e) (hr : 0 ≤ r) (hϱr : 2 * r * L ≤ ϱ)
    (hK : ∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 *
      ‖(Hs * torusDiffMatrix U) j y‖ ≤ E₀ * ((if j.1.1 = y.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)))
    (hΞ : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι // ((𝕋).dist y.1 x.1 : ℝ) ≤ r * layerScale L k Ω x.1},
          ‖euclideanField v y.1‖)
    (q : ℤ) {lam lam₀ CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hCP : 0 ≤ CP)
    (hrateK : ((q - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ - 1))
    (hsumK : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ - 1))
    (hrateD : ((q - 2).natAbs : ℝ) * Real.log L ≤ (δ - lam₀ - δ / 4) * (ϱ - 1))
    (hsumD : 2 * Fintype.card ι * Real.log L ≤ δ / 4 / 2 * (ϱ - 1))
    (hrateDH : ((q - 2).natAbs : ℝ) * Real.log L ≤ (δH - lam₀ - δH / 4) * (ϱ - 1))
    (hsumDH : 2 * Fintype.card ι * Real.log L ≤ δH / 4 / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (hP' : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y μ, ‖euclideanField (torusDiffMatrix U *ᵥ Function.extend Subtype.val
        ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
          fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ t z.1) 0) (y, μ)‖ ≤
          CP * A' * layerScale L k Ω y ^ (q - 1 - 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (a' : BondOn S κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (ha' : ∀ l : (ι → ZMod n) × ι, ‖euclideanField
      (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) a' 0) l‖ ≤
        A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (x : ι → ZMod n) (w : List (ι × Bool)) (hw : (w.length : ℝ) ≤ layerScale L k Ω x) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (euclideanField (Function.extend
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
          (multiscaleLandauProjection S L k Ω U Q a *ᵥ
            ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
              (((Hs - Ξ).submatrix (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _))ᴴ *ᵥ a'))) 0)
          (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
      euclideanField (Function.extend
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
          (multiscaleLandauProjection S L k Ω U Q a *ᵥ
            ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
              (((Hs - Ξ).submatrix (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _))ᴴ *ᵥ a'))) 0) x‖ ≤
      ((1 + CP) * (B₁ * (L : ℝ) ^ (q - 3).natAbs *
          Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
            layerSumConst (Fintype.card ι) L (δ' / 4)) *
          (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
            Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam₀)) *
          ((L : ℝ) ^ (q - 2).natAbs * Real.exp (lam₀ * (1 * L))) +
        (BH * (L : ℝ) ^ (q - 2).natAbs * Real.exp ((2 * lam₀ + δH / 4) * Fintype.card ι) *
            layerSumConst (Fintype.card ι) L (δH / 4) +
          CP * (Bc * (L : ℝ) ^ (q - 2).natAbs * Real.exp ((2 * lam₀ + δ / 4) * Fintype.card ι) *
            layerSumConst (Fintype.card ι) L (δ / 4)) *
            ((L : ℝ) ^ (q - 2).natAbs * Real.exp (lam₀ * (1 * L)))) *
          √(Fintype.card ι) * ((L : ℝ) ^ q.natAbs * Real.exp (lam₀ * (r * L))) * e) * A *
        layerScale L k Ω x ^ (q - 1) * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hS₁ := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  have hS₂ := layerSumConst_nonneg (Fintype.card ι) L (δ / 4)
  have hS₃ := layerSumConst_nonneg (Fintype.card ι) L (δH / 4)
  have hx := layerScale_pos (k := k) (Ω := Ω) hL1 x
  obtain ⟨Gm, hGm⟩ : ∃ Gm : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ,
      ∀ g, Gm *ᵥ g = dirichletSolution S L k Ω U Q a g :=
    ⟨LinearMap.toMatrix' (Function.ExtendByZero.linearMap ℂ ℂ
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) ∘ₗ
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹).mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)),
      fun g ↦ LinearMap.toMatrix'_mulVec _ g⟩
  have hG1 : ∀ f : (ι → ZMod n) × κ → ℂ,
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ f y.1) =
        fun y ↦ (Gm *ᵥ f) y.1 := fun f ↦ by
    funext y
    rw [hGm, dirichletSolution, Subtype.val_injective.extend_apply]
  obtain ⟨v, hv⟩ : ∃ v : ((ι → ZMod n) × ι) × κ → ℂ,
      v = Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) a' 0 := ⟨_, rfl⟩
  have hav : ∀ l : (ι → ZMod n) × ι, ‖euclideanField v l‖ ≤
      A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)) := by
    rw [hv]
    exact ha'
  have hid : (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
      (((Hs - Ξ).submatrix (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
        (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _))ᴴ *ᵥ a') =
      (fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
        (Gm *ᵥ ((Hs * torusDiffMatrix U)ᴴ *ᵥ v)) y.1) -
      fun y ↦ (Gm *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ (Ξ *ᵥ v))) y.1 := by
    rw [submatrix_mul_torusDiffMatrix_submatrix_bondOn_eq]
    have h1 : (((Hs - Ξ) * torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _))ᴴ *ᵥ a' =
        fun y ↦ (((Hs - Ξ) * torusDiffMatrix U)ᴴ *ᵥ v) y.1 := by
      funext y
      rw [hv]
      exact conjTranspose_submatrix_bondOn_mulVec_apply S _ a' y
    have h2 : ((Hs - Ξ) * torusDiffMatrix U)ᴴ *ᵥ v =
        (Hs * torusDiffMatrix U)ᴴ *ᵥ v - (torusDiffMatrix U)ᴴ *ᵥ (Ξ *ᵥ v) := by
      rw [Matrix.sub_mul, conjTranspose_sub, Matrix.sub_mulVec,
        conjTranspose_mul Ξ (torusDiffMatrix U), hΞh.eq, ← mulVec_mulVec]
    rw [h1, h2, ← hG1 ((Hs * torusDiffMatrix U)ᴴ *ᵥ v),
      ← hG1 ((torusDiffMatrix U)ᴴ *ᵥ (Ξ *ᵥ v))]
    exact mulVec_sub _ _ _
  have hsupp : ∀ (f : (ι → ZMod n) × κ → ℂ) (y : (ι → ZMod n) × κ), y.1 ∉ S →
      (Gm *ᵥ f) y = 0 := by
    intro f y hy
    rw [hGm, dirichletSolution]
    exact Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hy (hz ▸ z.2)
  have hPa : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y μ, ‖euclideanField (torusDiffMatrix U *ᵥ Function.extend Subtype.val
        ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
          fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ t z.1) 0) (y, μ)‖ ≤
          CP * A' * layerScale L k Ω y ^ (q - 2) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
    rw [show q - 2 = q - 1 - 1 by ring]
    exact hP'
  have hHp := norm_pathHolonomy_extend_projection_conjTranspose_sub_le_of_cells hgeom hϱ hϱL hsep
    S U Gm hsupp hB₁ (fun c hc f m₀ h1 h2 x ↦ by rw [hGm]; exact (hG c hc f m₀ h1 h2 x).1)
    (fun c hc f m₀ h1 h2 x μ ↦ by rw [hGm]; exact (hG c hc f m₀ h1 h2 x).2 μ)
    (Hs * torusDiffMatrix U) hE₀ hK (multiscaleLandauProjection S L k Ω U Q a) q hlam hlam₀
    (by positivity : (0 : ℝ) < δ' / 4) hCP hrateK hsumK c₀ hPa v hA hav x w hw hβ
  have hV : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (J : ((ι → ZMod n) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ l, J l ≠ 0 → layerCorner L k Ω l.1.1 = c) → (∀ l, ‖euclideanField J l‖ ≤ m₀) →
      ∀ x, ‖euclideanField (Gm *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ J)) x‖ ≤ Bc * layerScale L k Ω x *
        Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀ := fun c hc J m₀ hJc hJm x ↦ by
    rw [hGm]
    exact hGD c (cellSites_nonempty hc) J m₀
      ((norm_nonneg _).trans (hJm (c, Classical.arbitrary ι))) hJc hJm x
  have hH : ∀ (x' : ι → ZMod n) (w' : List (ι × Bool)),
      (w'.length : ℝ) ≤ layerScale L k Ω x' →
      ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (J : ((ι → ZMod n) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ l, J l ≠ 0 → layerCorner L k Ω l.1.1 = c) → (∀ l, ‖euclideanField J l‖ ≤ m₀) →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x' w' :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField (Gm *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ J))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x' w')) -
        euclideanField (Gm *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ J)) x'‖ ≤
        BH * layerScale L k Ω x' * ((w'.length : ℝ) / layerScale L k Ω x') ^ β *
          Real.exp (-(δH * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x')) *
            m₀ := fun x' w' hw' c hc J m₀ hJc hJm ↦ by
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hJm (c, Classical.arbitrary ι))
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL1 x'
    have e5 : ∀ E m : ℝ, BH * layerScale L k Ω x' ^ (1 - β) * (w'.length : ℝ) ^ β * E * m =
        BH * layerScale L k Ω x' * ((w'.length : ℝ) / layerScale L k Ω x') ^ β * E * m :=
      fun E m ↦ by
        rw [Real.div_rpow (Nat.cast_nonneg _) hℓ.le, Real.rpow_sub hℓ, Real.rpow_one]
        ring
    rw [hGm]
    exact (hGH x' w' hw' c (cellSites_nonempty hc) J m₀ hm0 hJc hJm).trans_eq (e5 _ _)
  have hJ := norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup hgeom hsep hr hϱr he Ξ hΞ q hlam
    c₀ v hA hav
  have hPc : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (q - 2 + 1) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y μ, ‖euclideanField (torusDiffMatrix U *ᵥ Function.extend Subtype.val
        ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
          fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ t z.1) 0) (y, μ)‖ ≤
          CP * A' * layerScale L k Ω y ^ (q - 2 + 1 - 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
    rw [show q - 2 + 1 = q - 1 by ring]
    exact hP'
  have hrateD' : ((q - 2).natAbs : ℝ) * Real.log L ≤ (δ - lam - δ / 4) * (ϱ - 1) :=
    hrateD.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hrateDH' : ((q - 2).natAbs : ℝ) * Real.log L ≤ (δH - lam - δH / 4) * (ϱ - 1) :=
    hrateDH.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hΞp := norm_pathHolonomy_extend_projection_inv_conjTranspose_sub_le_of_cells hgeom hϱ hϱL
    hsep S U (torusDiffMatrix U) Gm hsupp hBc hBH hβ hV hH
    (multiscaleLandauProjection S L k Ω U Q a) (q - 2) hlam (by positivity : (0 : ℝ) < δ / 4)
    (by positivity : (0 : ℝ) < δH / 4) hCP hrateD' hsumD hrateDH' hsumDH c₀ hPc (Ξ *ᵥ v)
    (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ q.natAbs * Real.exp (lam * (r * L)) * e * A) hJ x w hw
  rw [show q - 2 + 1 = q - 1 by ring, show q - 1 - 1 = q - 2 by ring] at hΞp
  have hextf : Function.extend
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
          (multiscaleLandauProjection S L k Ω U Q a *ᵥ
            ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
              (((Hs - Ξ).submatrix (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _))ᴴ *ᵥ a'))) 0 =
      Function.extend Subtype.val (multiscaleLandauProjection S L k Ω U Q a *ᵥ
          fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
            (Gm *ᵥ ((Hs * torusDiffMatrix U)ᴴ *ᵥ v)) y.1) 0 -
        Function.extend Subtype.val (multiscaleLandauProjection S L k Ω U Q a *ᵥ
          fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
            (Gm *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ (Ξ *ᵥ v))) y.1) 0 := by
    rw [hid, mulVec_sub]
    exact map_sub (Function.ExtendByZero.linearMap ℂ ℂ
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)) _ _
  have hef : ∀ (f g : (ι → ZMod n) × κ → ℂ) (y : ι → ZMod n),
      euclideanField (f - g) y = euclideanField f y - euclideanField g y := fun f g y ↦ by
    ext i
    rfl
  rw [hextf, hef, hef, map_sub]
  have e4 : ∀ a₁ b₁ c₁ d₁ : EuclideanSpace ℂ κ, (a₁ - b₁) - (c₁ - d₁) = (a₁ - c₁) - (b₁ - d₁) :=
    fun _ _ _ _ ↦ by abel
  rw [e4]
  refine (norm_sub_le _ _).trans ((add_le_add hHp hΞp).trans ?_)
  have hr0 : 0 ≤ ((w.length : ℝ) / layerScale L k Ω x) ^ β :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hx.le) β
  calc _ ≤ (1 + CP) * (B₁ * (L : ℝ) ^ (q - 3).natAbs *
        Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ' / 4)) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam₀)) *
        ((L : ℝ) ^ (q - 2).natAbs * Real.exp (lam₀ * (1 * L))) * A *
        layerScale L k Ω x ^ (q - 1) * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) +
      (BH * (L : ℝ) ^ (q - 2).natAbs * Real.exp ((2 * lam₀ + δH / 4) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δH / 4) *
          (√(Fintype.card ι) * ((L : ℝ) ^ q.natAbs * Real.exp (lam₀ * (r * L)) * e * A)) +
        CP * (Bc * (L : ℝ) ^ (q - 2).natAbs * Real.exp ((2 * lam₀ + δ / 4) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ / 4) *
          (√(Fintype.card ι) * ((L : ℝ) ^ q.natAbs * Real.exp (lam₀ * (r * L)) * e * A))) *
          ((L : ℝ) ^ (q - 2).natAbs * Real.exp (lam₀ * (1 * L)))) *
        layerScale L k Ω x ^ (q - 1) * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by gcongr
    _ = _ := by ring

/-- **The transported difference of `t = s + (P a - P b)`, `P v = R G (M v)` extended by zero**: it
is at most the transported differences of `s` and of `P (a - b)` (the form of
`norm_map_euclideanField_sub_le_of_eq_add_landau_sub` for fields on a subset read through `e`). -/
theorem norm_map_euclideanField_sub_le_of_eq_add_extend_sub {X σ κ β : Type*} [Fintype σ]
    [Fintype κ] [Fintype β] (e : σ → X × κ) (R G : Matrix σ σ ℂ) (M : Matrix σ β ℂ)
    (a b : β → ℂ) (t s : X × κ → ℂ)
    (ht : t = s + Function.extend e (R *ᵥ (G *ᵥ (M *ᵥ a)) - R *ᵥ (G *ᵥ (M *ᵥ b))) 0)
    (T : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (z₁ z₂ : X) :
    ‖T (euclideanField t z₁) - euclideanField t z₂‖ ≤
      ‖T (euclideanField s z₁) - euclideanField s z₂‖ +
        ‖T (euclideanField (Function.extend e (R *ᵥ (G *ᵥ (M *ᵥ (a - b)))) 0) z₁) -
          euclideanField (Function.extend e (R *ᵥ (G *ᵥ (M *ᵥ (a - b)))) 0) z₂‖ := by
  have e1 : R *ᵥ (G *ᵥ (M *ᵥ a)) - R *ᵥ (G *ᵥ (M *ᵥ b)) = R *ᵥ (G *ᵥ (M *ᵥ (a - b))) := by
    rw [mulVec_sub, mulVec_sub, mulVec_sub]
  have hQ : ∀ z, euclideanField t z = euclideanField s z +
      euclideanField (Function.extend e (R *ᵥ (G *ᵥ (M *ᵥ (a - b)))) 0) z := fun z ↦ by
    rw [ht, e1]
    ext i
    rfl
  have e2 : ∀ a₁ b₁ c₁ d₁ : EuclideanSpace ℂ κ, (a₁ + b₁) - (c₁ + d₁) = (a₁ - c₁) + (b₁ - d₁) :=
    fun _ _ _ _ ↦ by abel
  rw [hQ, hQ, map_add, e2]
  exact norm_add_le _ _

/-- The norm of the extension by zero of a difference at one point is at most the sum of the two
bounds. -/
theorem norm_euclideanField_extend_sub_le_add {Y σ κ : Type*} [Fintype κ] (e : σ → Y × κ)
    (a b : σ → ℂ) (l : Y) {A₁ A₂ X E : ℝ}
    (h₁ : ‖euclideanField (Function.extend e a 0) l‖ ≤ A₁ * X * E)
    (h₂ : ‖euclideanField (Function.extend e b 0) l‖ ≤ A₂ * X * E) :
    ‖euclideanField (Function.extend e (a - b) 0) l‖ ≤ (A₁ + A₂) * X * E := by
  have h : Function.extend e (a - b) (0 : Y × κ → ℂ) =
      Function.extend e a 0 - Function.extend e b 0 := by
    have h0 := Function.extend_sub e a b (0 : Y × κ → ℂ) 0
    rwa [sub_zero] at h0
  rw [h]
  exact norm_euclideanField_sub_le_add _ _ l h₁ h₂

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_torusDiff_extend_projection_conjTranspose_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_torusDiff_extend_projection_conjTranspose_le_of_cells

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_extend_projection_conjTranspose_sub_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_extend_projection_conjTranspose_sub_le_of_cells

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_extend_projection_inv_conjTranspose_sub_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_extend_projection_inv_conjTranspose_sub_le_of_cells

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_extend_gaugeDefect_on_conjTranspose_sub_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_extend_gaugeDefect_on_conjTranspose_sub_le_of_cells

/-- info:
'LatticeGauge.Multiscale.norm_map_euclideanField_sub_le_of_eq_add_extend_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_map_euclideanField_sub_le_of_eq_add_extend_sub

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_sub_le_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_sub_le_add
