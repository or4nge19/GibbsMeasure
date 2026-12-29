/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletGaugeDefectAdjointDiffSup

/-!
# The contraction `Θ_S` with Dirichlet conditions in weighted sup norms

T. Bałaban, CMP 99 (1985), 389, pp. 418–419, on `S = Ω₀` with Dirichlet conditions: with the gauge
defect `𝒲_S = (H - Ξ)_S D_S G′_S R_S`, its adjoint `𝒲_Sᴴ`, `A_S = D_S G′_S R_S` and a map `G` of the
`1`-forms on the links with an end point in `S`, the contraction `Θ_S = 𝒲_Sᴴ A_S - 𝒲_Sᴴ G 𝒲_S`
sends `Y_p` to `Y_p`. The bound of `G` (the Green function of the `1`-forms of `S` and its
constrained form) is a named premise in the cell-weighted form; its constant enters the norm of
`Θ_S` linearly.

## Main statements

* `Multiscale.norm_euclideanField_extend_bondOn_mulVec_le_of_layerCorner`: a map of the `1`-forms
  on the links of `S` from the cell-weighted to the site-weighted sup norms.
* `Multiscale.norm_euclideanField_extend_gaugeDefect_on_sub_le_of_cells`: `Θ_S` at one geometry.
* `IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_sub_zpow_le`: the class bound of `Θ_S`
  on `Y_p`, a reduction on the bound of `G`.
* `IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_extend_gaugeDefect_on_sub`: the a priori
  bound `‖t‖ ≤ 2 ‖s‖` for `t = s + Θ_S t`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [DecidableEq κ] in
/-- **A map of the `1`-forms on the links of `S`, from the cell-weighted to the site-weighted sup
norms**: if a matrix `T` on `BondOn S κ` sends every `f` with
`‖f(z, ν)‖ ≤ B ℓ(z)^p e^{-r₁ D(r(z), c)}` at a rate `r₁ ≥ r₀` to a field with
`‖(T f)(x, ν)‖ ≤ C B ℓ(x)^{p+2} e^{-r₀ D(r(x), c)}` (both extended by zero, `r(z)` the corner of
the cell of `z`), then `T` sends every `w` with `‖w(z, ν)‖ ≤ A ℓ(z)^p e^{-λ D(z, c)}`, `λ ≥ r₀`, to
`‖(T w)(x, ν)‖ ≤ e^{(λ + r₀) d} C A ℓ(x)^{p+2} e^{-r₀ D(x, c)}`, `d = |ι|`. -/
theorem norm_euclideanField_extend_bondOn_mulVec_le_of_layerCorner
    (hgeom : IsMultiscaleGeometry L k Ω) (S : Finset (ι → ZMod n))
    (T : Matrix (BondOn S κ) (BondOn S κ) ℂ) (p : ℤ) {C r₀ : ℝ} (hC : 0 ≤ C) (hr₀ : 0 ≤ r₀)
    (c : ι → ZMod n)
    (hT : ∀ (f : BondOn S κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
      (∀ (z : ι → ZMod n) (ν : ι), ‖euclideanField
        (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) f 0) (z, ν)‖ ≤
          B * layerScale L k Ω z ^ p *
            Real.exp (-(r₁ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ (x : ι → ZMod n) (ν : ι), ‖euclideanField
        (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) (T *ᵥ f) 0)
          (x, ν)‖ ≤
        C * B * layerScale L k Ω x ^ (p + 2) *
          Real.exp (-(r₀ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)))
    (w : BondOn S κ → ℂ) {A lam : ℝ} (hA : 0 ≤ A) (hlam : r₀ ≤ lam)
    (hw : ∀ l : (ι → ZMod n) × ι, ‖euclideanField
      (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) w 0) l‖ ≤
        A * layerScale L k Ω l.1 ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField
      (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) (T *ᵥ w) 0) (x, ν)‖ ≤
      Real.exp ((lam + r₀) * Fintype.card ι) * C * A * layerScale L k Ω x ^ (p + 2) *
        Real.exp (-(r₀ * layerDist 𝕋 (L : ℝ) k Ω x c)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hlam0 : 0 ≤ lam := hr₀.trans hlam
  have hf : ∀ (z : ι → ZMod n) (ν' : ι), ‖euclideanField
      (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) w 0) (z, ν')‖ ≤
      Real.exp (lam * Fintype.card ι) * A * layerScale L k Ω z ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z ν'
    have h := hw (z, ν')
    have hw' := (exp_layerDist_layerCorner_le_mul hgeom (-lam) c z).2
    simp only [abs_neg, abs_of_nonneg hlam0, neg_mul] at hw'
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL1 z
    calc _ ≤ A * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c)) := h
      _ ≤ A * layerScale L k Ω z ^ p * (Real.exp (lam * Fintype.card ι) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) :=
        mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = _ := by ring
  have hT1 := hT w (Real.exp (lam * Fintype.card ι) * A) lam hlam hf x ν
  have hw' := (exp_layerDist_layerCorner_le_mul hgeom (-r₀) c x).1
  simp only [abs_neg, abs_of_nonneg hr₀, neg_mul] at hw'
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL1 x
  refine hT1.trans ?_
  calc C * (Real.exp (lam * Fintype.card ι) * A) * layerScale L k Ω x ^ (p + 2) *
        Real.exp (-(r₀ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ≤
      C * (Real.exp (lam * Fintype.card ι) * A) * layerScale L k Ω x ^ (p + 2) *
        (Real.exp (r₀ * Fintype.card ι) * Real.exp (-(r₀ * layerDist 𝕋 (L : ℝ) k Ω x c))) :=
      mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = _ := by
      rw [show (lam + r₀) * (Fintype.card ι : ℝ) = lam * Fintype.card ι + r₀ * Fintype.card ι by
        ring, Real.exp_add]
      ring

/-- **The contraction `Θ_S = 𝒲_Sᴴ A_S - 𝒲_Sᴴ G 𝒲_S` on `Y_p`, at one geometry** (T. Bałaban,
CMP 99 (1985), 389, pp. 418–419, on `Ω₀ = S` with Dirichlet conditions): under the hypotheses of
`norm_euclideanField_extend_gaugeDefect_on_conjTranspose_diff_le_of_cells` and for a map `G` of the
`1`-forms on the links of `S` with `G : X_{p-1} → X_{p+1}` at the norm `C_G` (extended by zero, the
rate `λ`), a source with `‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` gives
`‖(Θ_S s)(z)‖ ≤ (1 + C_P)² K₁ C_A (1 + C_G K_𝒲) A ℓ(z)^p e^{-λ D(z, c₀)}`, with `K₁` the norm of
`𝒲_Sᴴ : X_{p+1} → Y_p`, `C_A` that of `D G′ : Y_p → X_{p+1}` and `K_𝒲` the factor of `𝒲_S`
(`norm_euclideanField_extend_gaugeDefect_on_le_of_cells`). VALUE norms only. -/
theorem norm_euclideanField_extend_gaugeDefect_on_sub_le_of_cells [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) {B₁ δ' Bc δ : ℝ}
    (hB₁ : 0 ≤ B₁) (hBc : 0 ≤ Bc) (hδ : 0 < δ) (hδ' : 0 < δ')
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
    (Hs Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) (hΞh : Ξ.IsHermitian)
    {E₀ e r : ℝ} (hE₀ : 0 ≤ E₀) (he : 0 ≤ e) (hr : 0 ≤ r) (hϱr : 2 * r * L ≤ ϱ)
    (hK : ∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 *
      ‖(Hs * torusDiffMatrix U) j y‖ ≤ E₀ * ((if j.1.1 = y.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)))
    (hΞ : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι // ((𝕋).dist y.1 x.1 : ℝ) ≤ r * layerScale L k Ω x.1},
          ‖euclideanField v y.1‖)
    (p : ℤ) {lam lam₀ CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hCP : 0 ≤ CP)
    (hrateA : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ - 1))
    (hrateK : ((p - 2).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ - 1))
    (hsumK : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ - 1))
    (hrateD : ((p - 1).natAbs : ℝ) * Real.log L ≤ (δ - lam₀ - δ / 4) * (ϱ - 1))
    (hsumD : 2 * Fintype.card ι * Real.log L ≤ δ / 4 / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (hP : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y, ‖euclideanField (Function.extend Subtype.val
        ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
          fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ t z.1) 0) y‖ ≤
          CP * A' * layerScale L k Ω y ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (Gop : (BondOn S κ → ℂ) → BondOn S κ → ℂ) {CG : ℝ} (hCG : 0 ≤ CG)
    (hGop : ∀ (w : BondOn S κ → ℂ) (A' : ℝ), 0 ≤ A' →
      (∀ l : (ι → ZMod n) × ι, ‖euclideanField
        (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) w 0) l‖ ≤
          A' * layerScale L k Ω l.1 ^ (p - 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀))) →
      ∀ l : (ι → ZMod n) × ι, ‖euclideanField
        (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) (Gop w) 0) l‖ ≤
          CG * A' * layerScale L k Ω l.1 ^ (p + 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (s : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ y, ‖euclideanField s y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (z : ι → ZMod n) :
    ‖euclideanField (Function.extend
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
      (multiscaleLandauProjection S L k Ω U Q a *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
            (((Hs - Ξ).submatrix (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
              (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
                (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
              ((torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
                (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) *ᵥ
                ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
                  (multiscaleLandauProjection S L k Ω U Q a *ᵥ
                    fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s y.1))))) -
        multiscaleLandauProjection S L k Ω U Q a *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
            (((Hs - Ξ).submatrix (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
              (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
                (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
              Gop (((Hs - Ξ).submatrix (Subtype.val : BondOn S κ → _)
                  (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _)) *ᵥ
                ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
                  (multiscaleLandauProjection S L k Ω U Q a *ᵥ
                    fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s y.1)))))) 0) z‖ ≤
      (1 + CP) ^ 2 * (B₁ * (L : ℝ) ^ (p - 2).natAbs *
          Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
            layerSumConst (Fintype.card ι) L (δ' / 4) *
          (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
            Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀)) +
        Bc * (L : ℝ) ^ (p - 1).natAbs * Real.exp ((2 * lam₀ + δ / 4) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ / 4) * √(Fintype.card ι) *
          ((L : ℝ) ^ (p + 1).natAbs * Real.exp (lam₀ * (r * L))) * e) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ' / 4)) *
        (1 + CG * (2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
            Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) +
          (L : ℝ) ^ (p + 1).natAbs * Real.exp (lam₀ * (r * L)) * e)) * A *
        layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
  have hS₁ := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  have h1 := norm_euclideanField_extend_gaugeDefect_on_conjTranspose_diff_le_of_cells hgeom hϱ hsep
    S U Q a hB₁ hBc hδ hδ' hG hGD Hs Ξ hΞh hE₀ he hr hϱr hK hΞ p hlam hlam₀ hCP hrateA hrateK
    hsumK hrateD hsumD c₀ hP s hA hs z
  have hW : ∀ l : (ι → ZMod n) × ι, ‖euclideanField (Function.extend
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
      (((Hs - Ξ).submatrix (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
          (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _)) *ᵥ
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (multiscaleLandauProjection S L k Ω U Q a *ᵥ
            fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s y.1))) 0) l‖ ≤
      (2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
          Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) +
        (L : ℝ) ^ (p + 1).natAbs * Real.exp (lam₀ * (r * L)) * e) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ' / 4)) * (1 + CP) * A *
        layerScale L k Ω l.1 ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)) :=
    fun l ↦ norm_euclideanField_extend_gaugeDefect_on_le_of_cells hgeom hϱ hsep S U Q a hB₁
      hG Hs Ξ hE₀ he hr hϱr hK hΞ p hlam hlam₀ (by positivity : (0 : ℝ) < δ' / 4) hCP hrateA
      hsumK c₀ s hA hs (hP s A hs) l.1 l.2
  have hA' : 0 ≤ (2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
          Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) +
        (L : ℝ) ^ (p + 1).natAbs * Real.exp (lam₀ * (r * L)) * e) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ' / 4)) * (1 + CP) * A := by positivity
  have hGW := hGop _ _ hA' hW
  have e1 : p + 1 - 1 = p := by ring
  have e2 : p + 1 - 2 = p - 1 := by ring
  have e3 : p + 1 - 3 = p - 2 := by ring
  have h2 := norm_euclideanField_extend_gaugeDefect_on_conjTranspose_le_of_cells hgeom hϱ hsep S
    U Q a hB₁ hBc hδ hδ' hG hGD Hs Ξ hΞh hE₀ he hr hϱr hK hΞ (p + 1) hlam hlam₀ hCP
    (by rw [e3]; exact hrateK) hsumK (by rw [e2]; exact hrateD) hsumD c₀ (by rw [e1]; exact hP) _
    (mul_nonneg hCG hA') hGW z
  rw [e3, e1, e2] at h2
  have hext : ∀ X Y : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      euclideanField (Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) (X - Y) 0) z =
      euclideanField (Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) X 0) z -
      euclideanField (Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) Y 0) z := by
    intro X Y
    have h := Function.extend_sub
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) X Y
      (0 : (ι → ZMod n) × κ → ℂ) 0
    rw [sub_zero] at h
    rw [h]
    ext i
    simp [euclideanField]
  refine (congrArg norm (hext _ _)).trans_le ((norm_sub_le _ _).trans ?_)
  refine (add_le_add h1 h2).trans_eq ?_
  ring

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The contraction `Θ_S = 𝒲_Sᴴ A_S - 𝒲_Sᴴ G 𝒲_S : Y_p → Y_p` with Dirichlet conditions, at
every uniformly averaging frame family of the adjoint representation, for every map `G` of the
`1`-forms on the links of `S` with the cell-weighted bounds** (T. Bałaban, CMP 99 (1985), 389,
pp. 418–419, on `Ω₀ = S`; the Dirichlet form of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le` at `H - Ξ`). REDUCTION on the bound of
`G`: a matrix `G` on `BondOn S κ` that sends the cell-weighted `X_{p-1}` at every rate `r₁ ≥ r₀` to
the cell-weighted `X_{p+1}` at the rate `r₀` with the norm `C_G` (extended by zero; on the torus
this is the form of the conclusions of
`IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows` for the Green
function of the `1`-forms and its constrained form; their twins on `S` are not proved here). For
`L ≥ 2`, `a > 0`, `r ≥ 0` and every integer `p` there are `C₁, C₁Ξ, C₂, C₂Ξ ≥ 0`, `λ₀ > 0`, `ϱ₀`,
`ε₂ > 0` and `ν₀` such that, under the premises of
`IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_conjTranspose_diff_zpow_le`, for every
such `G` at a rate `0 ≤ r₀ ≤ λ₀` every source with `‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` has
`‖(Θ_S s)(z)‖ ≤ (C₁ ε_J + C₁Ξ e) (1 + (C₂ ε_J + C₂Ξ e) e^{2 r₀ d} C_G) A ℓ(z)^p e^{-r₀ D(z, c₀)}`
at every site (extended by zero). VALUE norms only. -/
theorem IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_sub_zpow_le
    [NeZero L] (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a)
    {r : ℝ} (hr : 0 ≤ r) (p : ℤ) :
    ∃ C₁ C₁Ξ C₂ C₂Ξ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₁Ξ ∧ 0 ≤ C₂ ∧ 0 ≤ C₂Ξ ∧ 0 < lam₀ ∧
      0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      ∀ (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), Ξ.IsHermitian → 0 ≤ e →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 :
              ℝ) ≤ r * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (Tm : Matrix (BondOn S κ) (BondOn S κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn S κ → ℂ) (B' r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) f 0) (z, ν)‖ ≤
            B' * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) (Tm *ᵥ f) 0)
            (x, ν)‖ ≤
            CG * B' * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀))) →
      ∀ (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField (Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)
        (multiscaleLandauProjection S L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
            ((multiscaleOperatorOn S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *ᵥ
                  ((multiscaleOperatorOn S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ s y.1))))) -
          multiscaleLandauProjection S L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
            ((multiscaleOperatorOn S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                (Tm *ᵥ (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                    (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                  (torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                    (Subtype.val : BondOn S κ → _)
                    (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)) *ᵥ
                  ((multiscaleOperatorOn S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦
                        s y.1)))))))
          0) z‖ ≤
        (C₁ * εJ + C₁Ξ * e) *
          (1 + (C₂ * εJ + C₂Ξ * e) * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) * A *
          layerScale L k Ω z ^ p *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  classical
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨C₇, lam₇, ϱ₇, ε₇, ν₇, hC₇, hlam₇, hε₇, H7⟩ :=
    hΦ.exists_norm_extend_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₁, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_dirichletSolution_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨Bc, δ, ϱe, hBc, hδ, HE⟩ :=
    hΦ.exists_norm_inv_multiscaleOperatorW_on_conjTranspose_le_cell ha.le hγ (le_refl a)
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max (max ϱ₇ ϱ₁) (max ϱ ϱe))
      (max (2 + (2 * p.natAbs + 2 * (p - 2).natAbs + 16 * Fintype.card ι) * Real.log L / δ')
        (max (2 + (2 * (p - 1).natAbs + 16 * Fintype.card ι) * Real.log L / δ) (2 * r * L))) :=
    ⟨_, rfl⟩
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀ : ℝ, lam₀ = min lam₇ (min (δ' / 4) (δ / 4)) := ⟨_, rfl⟩
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1R
  have hϱ₇ϱ₀ : ϱ₇ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hϱ₁ϱ₀ : ϱ₁ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hϱϱ₀ : ϱ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hϱeϱ₀ : ϱe ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hϱK : 2 + (2 * p.natAbs + 2 * (p - 2).natAbs + 16 * Fintype.card ι) * Real.log L / δ' ≤
      ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hϱD : 2 + (2 * (p - 1).natAbs + 16 * Fintype.card ι) * Real.log L / δ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hϱR : 2 * r * L ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hXK0 : 0 ≤ (2 * p.natAbs + 2 * (p - 2).natAbs + 16 * Fintype.card ι) * Real.log L / δ' :=
    by positivity
  have hXD0 : 0 ≤ (2 * (p - 1).natAbs + 16 * Fintype.card ι) * Real.log L / δ := by positivity
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have hXK : (2 * p.natAbs + 2 * (p - 2).natAbs + 16 * Fintype.card ι) * Real.log L ≤
      (ϱ₀ - 1) * δ' :=
    (div_le_iff₀ hδ').1 (by linarith)
  have hXD : (2 * (p - 1).natAbs + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ :=
    (div_le_iff₀ hδ).1 (by linarith)
  have hlam₀₇ : lam₀ ≤ lam₇ := by
    rw [hlam₀]
    exact min_le_left _ _
  have hlam₀K : lam₀ ≤ δ' / 4 := by
    rw [hlam₀]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hlam₀D : lam₀ ≤ δ / 4 := by
    rw [hlam₀]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hlam₀0 : 0 < lam₀ := by
    rw [hlam₀]
    exact lt_min hlam₇ (lt_min (by positivity) (by positivity))
  have hmK : 0 ≤ (δ' / 4 - lam₀) * (ϱ₀ - 1) := mul_nonneg (by linarith) (by linarith)
  have hmD : 0 ≤ (δ / 4 - lam₀) * (ϱ₀ - 1) := mul_nonneg (by linarith) (by linarith)
  have hplA : 0 ≤ (p.natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hplK : 0 ≤ ((p - 2).natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hplD : 0 ≤ ((p - 1).natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hrateA : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hXK, hmK, hdl, hplK]
  have hrateK : ((p - 2).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hXK, hmK, hdl, hplA]
  have hsumK : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hXK, hplK, hplA]
  have hrateD : ((p - 1).natAbs : ℝ) * Real.log L ≤ (δ - lam₀ - δ / 4) * (ϱ₀ - 1) := by
    nlinarith only [hXD, hmD, hdl]
  have hsumD : 2 * Fintype.card ι * Real.log L ≤ δ / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hXD, hplD]
  have hS₁ := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  have hS₂ := layerSumConst_nonneg (Fintype.card ι) L (δ / 4)
  refine ⟨(1 + C₇) ^ 2 * (B₁ * (L : ℝ) ^ (p - 2).natAbs *
      Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4)) *
      (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 *
        (2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2) * (L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀)) *
      (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4)),
    (1 + C₇) ^ 2 * (Bc * (L : ℝ) ^ (p - 1).natAbs *
      Real.exp ((2 * lam₀ + δ / 4) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ / 4) * √(Fintype.card ι) *
      ((L : ℝ) ^ (p + 1).natAbs * Real.exp (lam₀ * (r * L)))) *
      (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4)),
    2 * (Fintype.card κ : ℝ) ^ 2 * (2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2) *
      (L : ℝ) ^ p.natAbs * Real.exp (p.natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀),
    (L : ℝ) ^ (p + 1).natAbs * Real.exp (lam₀ * (r * L)), lam₀, ϱ₀,
    min (min ε₁ ε₇) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), max ν₇ ν₁, by positivity,
    by positivity, by positivity, by positivity, hlam₀0, by positivity,
    fun N K _ k Ω hgeom hkK hM₀ hν hsep S hSΩ o ho ho' F hF U ε hε hεε hU εJ hεJ hJ Ξ e hΞh he hΞ
      c₀ Tm CG r₀ hCG hr₀ hr₀l hT s A hs z ↦ ?_⟩
  have hsep' {t : ℝ} (ht : t ≤ ϱ₀) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hεa : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε ≤ ε₇ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : Cρ * ε ≤ ε₁' :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεd : C₀ * ε ≤ δ₀ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hL0 : 0 < L := by omega
  obtain ⟨hMk, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀ (hsep' hϱϱ₀) o ho ho' F hF U ε hε hεa hU
  have hνk : ν₁ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc ν₁ * L ^ k ≤ N * L ^ K :=
          Nat.mul_le_mul ((le_max_right ν₇ ν₁).trans hν) (Nat.pow_le_pow_right hL0 hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he' : plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) pl =
        selfAdjoint.adjointColour b τ hτ hb (φ (plaquetteHolonomy (Pi.single · 1) U pl)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ ((selfAdjoint.adjointColour b τ hτ hb).comp φ) _ _).symm
    rw [he']
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ :=
          hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hU pl) hCρ
      _ = Cρ * ε / layerScale L k Ω pl.site ^ 2 := by ring
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) S
    (fun x hx y hy ↦ hϱ₁ϱ₀.trans_lt (hSΩ x hx y hy)) o ho ho'
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs z)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 z) p)
      (Real.exp_pos _))
  have hE₀ : 0 ≤ 2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2 * εJ := by positivity
  have hK := fun j y ↦ layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le b hτ
    hτs hb proj hproj hgeom hϱ₀1.le hsep hεJ (fun l ↦ φ (U l)) hJ j y
  have hGop : ∀ (w : BondOn S κ → ℂ) (A' : ℝ), 0 ≤ A' →
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField (Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) w 0) l‖ ≤
          A' * layerScale L k Ω l.1 ^ (p - 1) *
            Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField (Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) (Tm *ᵥ w) 0) l‖ ≤
          Real.exp ((r₀ + r₀) * Fintype.card ι) * CG * A' * layerScale L k Ω l.1 ^ (p + 1) *
            Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀)) := by
    intro w A' hA' hw l
    have h := norm_euclideanField_extend_bondOn_mulVec_le_of_layerCorner hgeom S Tm (p - 1) hCG
      hr₀ c₀ hT w hA' le_rfl hw l.1 l.2
    have e : p - 1 + 2 = p + 1 := by ring
    rw [e] at h
    exact h
  have hΘ := norm_euclideanField_extend_gaugeDefect_on_sub_le_of_cells hgeom hϱ₀1
    hsep S (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a hB₁ hBc hδ hδ' hG
    (fun c hC J H hH hJc hJH x ↦ HE N K k Ω hgeom hkK hM₀ ϱ₀ hϱeϱ₀ hϱϱ₀ hsep o ho ho' F hF U ε
      hε hεa hU (cellWeight L k Ω a) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) S c hC J H hH hJc hJH x)
    (torusHessianMatrix b τ (fun l ↦ φ (U l))) Ξ hΞh hE₀ he hr hϱR hK hΞ p hr₀ hr₀l hC₇
    hrateA hrateK hsumK hrateD hsumD c₀
    (fun t A' ht y ↦ (H7 N K k Ω hgeom hkK hM₀ ((le_max_left ν₇ ν₁).trans hν) (hsep' hϱ₇ϱ₀) S
      (fun x hx y hy ↦ hϱ₇ϱ₀.trans_lt (hSΩ x hx y hy)) o ho ho' F hF U ε hε hεb hU r₀ hr₀
      (hr₀l.trans hlam₀₇) c₀ t A' ht y).1)
    (fun w ↦ Tm *ᵥ w) (mul_nonneg (Real.exp_pos _).le hCG) hGop s hA hs z
  refine hΘ.trans_eq ?_
  ring

/-- **The a priori bound `‖t‖ ≤ 2 ‖s‖` in weighted sup norms for `t = s + Θ_S t` on `Y_p`, with
Dirichlet conditions, at every uniformly averaging frame family of the adjoint representation**
(`Θ_S = 𝒲_Sᴴ A_S - 𝒲_Sᴴ G 𝒲_S` with the objects and the reduction on the bound of `G` of
`IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_sub_zpow_le`; T. Bałaban, CMP 99 (1985),
389, pp. 418–419, on `Ω₀ = S`). With the constants of that theorem, if
`θ = (C₁ ε_J + C₁Ξ e) (1 + (C₂ ε_J + C₂Ξ e) e^{2 r₀ d} C_G) ≤ 1/2`, every solution of
`t = s + Θ_S t` with `‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` has
`‖t(z)‖ ≤ 2 A ℓ(z)^p e^{-r₀ D(z, c₀)}`. An a priori bound: the existence of `(1 - Θ_S)⁻¹` is
not stated here. Proof: `Multiscale.norm_euclideanField_le_div_of_eq_add_of_contract`. VALUE norms
only. -/
theorem IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_extend_gaugeDefect_on_sub
    [NeZero L] (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a)
    {r : ℝ} (hr : 0 ≤ r) (p : ℤ) :
    ∃ C₁ C₁Ξ C₂ C₂Ξ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₁Ξ ∧ 0 ≤ C₂ ∧ 0 ≤ C₂Ξ ∧ 0 < lam₀ ∧
      0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      ∀ (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), Ξ.IsHermitian → 0 ≤ e →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 :
              ℝ) ≤ r * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (Tm : Matrix (BondOn S κ) (BondOn S κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn S κ → ℂ) (B' r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) f 0) (z, ν)‖ ≤
            B' * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) (Tm *ᵥ f) 0)
            (x, ν)‖ ≤
            CG * B' * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀))) →
      (C₁ * εJ + C₁Ξ * e) *
          (1 + (C₂ * εJ + C₂Ξ * e) * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) ≤ 1 / 2 →
      ∀ (t s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      t = s + Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)
        (multiscaleLandauProjection S L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
            ((multiscaleOperatorOn S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *ᵥ
                  ((multiscaleOperatorOn S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ t y.1))))) -
          multiscaleLandauProjection S L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
            ((multiscaleOperatorOn S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                (Tm *ᵥ (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                    (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                  (torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                    (Subtype.val : BondOn S κ → _)
                    (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)) *ᵥ
                  ((multiscaleOperatorOn S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦
                        t y.1)))))))
          0 →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField t z‖ ≤ 2 * A * layerScale L k Ω z ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  obtain ⟨C₁, C₁Ξ, C₂, C₂Ξ, lam₀, ϱ₀, ε₂, ν₀, hC₁, hC₁Ξ, hC₂, hC₂Ξ, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_extend_gaugeDefect_on_sub_zpow_le b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha hr p
  refine ⟨C₁, C₁Ξ, C₂, C₂Ξ, lam₀, ϱ₀, ε₂, ν₀, hC₁, hC₁Ξ, hC₂, hC₂Ξ, hlam₀, hε₂,
    fun N K _ k Ω hgeom hkK hM₀ hν hsep S hSΩ o ho ho' F hF U ε hε hεε hU εJ hεJ hJ Ξ e hΞh he hΞ
      c₀ Tm CG r₀ hCG hr₀ hr₀l hT hθ t s A hts hs z ↦ ?_⟩
  have HΘ := H N K k Ω hgeom hkK hM₀ hν hsep S hSΩ o ho ho' F hF U ε hε hεε hU εJ hεJ hJ Ξ e hΞh
    he hΞ c₀ Tm CG r₀ hCG hr₀ hr₀l hT
  have hL0 : 0 < L := by omega
  have hw : ∀ y : ι → ZMod (towerSize L N K), 0 < layerScale L k Ω y ^ p *
      Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀)) := fun y ↦
    mul_pos (zpow_pos (layerScale_pos hL0 y) p) (Real.exp_pos _)
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs z)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (hw z)
  have hθ1 : (C₁ * εJ + C₁Ξ * e) *
      (1 + (C₂ * εJ + C₂Ξ * e) * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) < 1 := by
    linarith
  have key := norm_euclideanField_le_div_of_eq_add_of_contract
    (fun y : ι → ZMod (towerSize L N K) ↦ layerScale L k Ω y ^ p *
      Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) hw _ hθ1
    (fun u M _ hu x ↦ (HΘ u M (fun y ↦ (hu y).trans_eq (mul_assoc _ _ _).symm) x).trans_eq
      (by ring)) hts (fun y ↦ (hs y).trans_eq (mul_assoc _ _ _)) z
  have h2 : ∀ θ' : ℝ, θ' ≤ 1 / 2 → A / (1 - θ') ≤ 2 * A := fun θ' h ↦ by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact key.trans ((mul_le_mul_of_nonneg_right (h2 _ hθ) (hw z).le).trans_eq (by ring))

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_bondOn_mulVec_le_of_layerCorner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_bondOn_mulVec_le_of_layerCorner

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_gaugeDefect_on_sub_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_gaugeDefect_on_sub_le_of_cells

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_sub_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_sub_zpow_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_extend_gaugeDefect_on_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_extend_gaugeDefect_on_sub
