/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefect
public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchSlice

/-!
# Coercivity of the gauge-fixed form of the `1`-forms at a background with small plaquettes

NO PRINTED COUNTERPART: an internal step toward the bounds of the propagators and of the operator
`H` at an external field (T. Bałaban, CMP 99 (1985), 389, Theorem 3.12 and (3.133), p. 422–423),
which the print obtains through the random walk expansions of its Sect. C; here the route is a
lower bound of the quadratic form, as for the trivial field
(`exists_sum_mul_norm_sq_le_gaugeFixed_one`). AGAINST THE PRINT'S SETTING, FIRST: the averages are
the covariant model (the axial cell sums `layerCellSumMatrix` and the line sums
`levelLineSumMatrix`), ANOTHER OBJECT than the print's `Q_j(U)`, `Q'_j(U)` of (3.16)–(3.21), not a
weaker one; the first domain is the whole torus (no Dirichlet condition outside `Ω₀`); the volume
hypothesis `4 L^k ≤ n`; the hypothesis on the background is the plaquettes only,
`‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` with `κ₀` small, a WEAKER hypothesis than (3.35) of the print.

With the curl `C(U)` (`covariantCurlMatrix`), the covariant gradient `X = D_U` read on the gauge
functions, the Landau projection `R(U)` onto `Δ_U N(Q'(U))` and the line sums `Q(U)`, the
gauge-fixed form is
`h_U(A) = ‖C(U) A‖² + ‖R(U) D_Uᴴ A‖² + lineAverageEnergy U a A`,
the quadratic form of `Δ_a(U) = Δ(U) + D_U R(U) D_U* + Q(U)* a Q(U)` (CMP 99 (3.26) with the
covariant model of the averages).

* `norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_inCornerBox`: the bound at the base sites
  of the plaquettes gives the bound on the cells in the form of `isCellAverage_layerCellSumMatrix`.
* `sum_mul_norm_sq_le_gaugeFixed_of_plaquette`: on one multiscale geometry,
  `∑ ℓ⁻² ‖A‖² ≤ K h_U(A)` with an explicit `K`, if `3 c_P (e + e') c₁ ≤ 1/2`, from
  `Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect`: the slice at `U`
  (`exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette`),
  the curl of a gauge direction (`sum_norm_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le`,
  `e = d² L⁸ κ₀²`), the line sums of a gauge direction of `N(Q'(U))`
  (`sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le`,
  `e' = 24 d a ((d + 1)² L² κ₀)²`), and the scale bounds of `G'(U)` and of `R(U)`
  (`multiscaleOperatorOn_scale_bounds_le`, `landauProjection_scale_bounds`), all at the field `U`.
* `exists_sum_mul_norm_sq_le_gaugeFixed_of_plaquette`: `K`, `ϱ₀` and `κ₀ > 0` chosen before the
  volume, the depth, the domains and the background; the text of the flat
  `exists_sum_mul_norm_sq_le_gaugeFixed_one` with `1 ↦ U`, `L ≥ 2` and `4 L^k ≤ n`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [DecidableEq κ] in
/-- **The plaquettes of a cell from the plaquettes at their base sites**: if every plaquette has
`‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` at its base site, then every plaquette in the box of the cell of a
corner `c` has `‖U(∂p) - 1‖ ≤ κ₀ ℓ(c)⁻²` (its base site lies in the cell, of the layer of `c`):
the hypothesis of `isCellAverage_layerCellSumMatrix` and of
`exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le`. -/
theorem norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_inCornerBox
    (hgeom : IsMultiscaleGeometry L k Ω) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ}
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {p : LatticePlaquette (ι → ZMod n) ι}
    (hp : p.InCornerBox c (L ^ layer k Ω c)) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
      κ₀ / layerScale L k Ω c ^ 2 := by
  obtain ⟨j, hj, -, -⟩ := hp
  have hL0 : 0 < L := hgeom.one_le
  have h1 : layerCorner L k Ω p.site = c := by
    rw [← hj]
    exact layerCorner_cornerBoxSite hL0 hgeom.pow_dvd hgeom.nested hgeom.block hc j
  have h2 := layerScale_layerCorner hgeom p.site
  rw [h1] at h2
  rw [h2]
  exact hU p

/-- **Coercivity of the gauge-fixed form at a background with small plaquettes, on one multiscale
geometry** (NO PRINTED COUNTERPART: an internal step toward CMP 99 (1985), 389, Theorem 3.12,
whose Sect. C proceeds by random walk expansions. AGAINST THE PRINT'S SETTING, FIRST: the averages
are the covariant model, ANOTHER OBJECT than (3.16)–(3.21); the first domain is the torus; the
volume hypothesis `4 L^k ≤ n`; the plaquettes only, a WEAKER hypothesis than (3.35)). The text of
the flat `sum_mul_norm_sq_le_gaugeFixed_one` with `1 ↦ U`: with a separation `1 < ϱ_G ≤ ϱ` of the
scale bounds of `G'(U)` taken at a cell constant `ε₀ ≥ κ₀`, the weighted bound `C_K` of
`(Q' G'² Q'*)⁻¹` at `U`, the smallness hypotheses of the slice at `U`, and
`3 c_P (e + e') c₁ ≤ 1/2`,
`∑_b ℓ(b)⁻² ‖A b‖² ≤ (18 (1 + c₁) c_P (1 + (e + e') C_G) + 3 C_G) h_U(A)`. -/
theorem sum_mul_norm_sq_le_gaugeFixed_of_plaquette [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (hL2 : 2 ≤ L) (h4 : 4 * L ^ k ≤ n) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ ϱG : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ)
    (hϱ' : 2 * ((Fintype.card ι : ℝ) + 3) * L ≤ ϱ) (hϱG : 1 < ϱG) (hϱGϱ : ϱG ≤ ϱ)
    (hθ1 : Real.log L / (ϱG - 1) ≤ 1) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hγ : 0 < cellBound (Fintype.card ι) (1 / 2) 1 ε₀)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) 1
      (cellBound (Fintype.card ι) (1 / 2) 1 ε₀) (Real.log L / (ϱG - 1)) ≤ 1 / 4)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hκε : κ₀ ≤ ε₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (habs : (32 * Fintype.card ι * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) *
        ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
          24 * Fintype.card ι * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) +
      12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
        ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
              192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
          256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι))) * κ₀ ^ 2 ≤ 1 / 2)
    {CK : ℝ} (hCK : 0 ≤ CK)
    (hK : ∀ f : CornerIndex L k Ω univ κ → ℂ,
      ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
          ‖((cornerGreenSq univ L k Ω U (layerCellSumMatrix o L k Ω U) 1)⁻¹ *ᵥ f) i‖ ^ 2 ≤
        CK * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4))
    {a : ℝ} (ha : 0 < a) :
    let CG := greenScaleConst (Fintype.card ι) (Fintype.card κ) L 1
      (cellBound (Fintype.card ι) (1 / 2) 1 ε₀) ϱG
    let c₁ := 2 * CG + 2 * CG ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CK
    let cP := 4 * (72 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹
    let e := (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2
    let e' := 24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2
    3 * cP * (e + e') * c₁ ≤ 1 / 2 →
    ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤
        (18 * (1 + c₁) * cP * (1 + (e + e') * CG) + 3 * CG) *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) p‖ ^ 2 +
            ∑ x, ‖(multiscaleLandauProjection univ L k Ω U (layerCellSumMatrix o L k Ω U) 1 *ᵥ
              (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ A)) x‖ ^ 2 +
            lineAverageEnergy univ o L k Ω U a A) := by
  intro CG c₁ cP e e' hdef A
  have hL1 : 1 ≤ L := hgeom.one_le
  have hϱ1 : 1 ≤ ϱ := by
    have := le_sliceSeparation (Fintype.card ι) L
    have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    linarith
  have hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1 := fun x μ ↦
    layer_add_single_le hgeom hsep hϱ1 x μ
  have hQ : IsCellAverage L k Ω U (layerCellSumMatrix o L k Ω U) 1
      (cellBound (Fintype.card ι) (1 / 2) 1 ε₀) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' hε₀
      (fun c hc p hp ↦
        (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_inCornerBox hgeom hU hc hp).trans
          (by gcongr))
      (by norm_num) (by norm_num) zero_le_one
  have hS : ∀ x ∈ (univ : Finset (ι → ZMod n)), layerCorner L k Ω x ∈ univ :=
    fun x _ ↦ mem_univ _
  have hB := isUnit_multiscaleOperatorOn hgeom zero_le_one hγ hQ univ
  have hKu := isUnit_cornerGreenSq_layerCellSumMatrix univ hB
  have hRR := (isStarProjection_multiscaleLandauProjection univ hKu).isIdempotentElem.eq
  have hsepG : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱG * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ) :=
    fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱGϱ (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  obtain ⟨hG1, hG2, hG3, hG4, hG5, hG6⟩ :=
    multiscaleOperatorOn_scale_bounds_le hgeom zero_le_one hγ hQ univ hϱG hsepG hθ1 hs
  have hCG0 : 0 ≤ CG := greenScaleConst_nonneg hγ
  have hc₁ : 0 ≤ c₁ := by
    change 0 ≤ 2 * CG + 2 * CG ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CK
    positivity
  have hcP : 0 ≤ cP := by
    have h1 := layerGlueConst_nonneg (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι)
    have h2 := patchConst_nonneg (Fintype.card ι) L
    have h3 : (0 : ℝ) ≤ max 1 a⁻¹ := le_max_of_le_left zero_le_one
    change 0 ≤ 4 * (72 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹
    positivity
  have he : 0 ≤ e := by
    change 0 ≤ (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2
    positivity
  have he' : 0 ≤ e' := by
    change 0 ≤ 24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2
    positivity
  have hΛ : ∀ μ : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖μ x‖ ^ 2 =
        ∑ x : (ι → ZMod n) × κ, (layerScale L k Ω x.1 ^ 4)⁻¹ * ‖μ ⟨x, mem_univ x.1⟩‖ ^ 2 :=
    fun μ ↦ Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
      _ _ fun _ ↦ rfl
  refine (Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect
    ((torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
        (ι → ZMod n) × κ))
    (covariantCurlMatrix (Pi.single · 1) U)
    (levelLineSumMatrix univ o L k Ω U)
    (multiscaleLandauProjection univ L k Ω U (layerCellSumMatrix o L k Ω U) 1) hRR
    (fun b ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 a)
    (fun b ↦ by simp only [levelBondWeight]; positivity)
    (fun v ↦ (layerScale L k Ω v.1.1 ^ 2)⁻¹) (fun v ↦ inv_nonneg.2 (by positivity))
    (fun x ↦ (layerScale L k Ω x.1.1 ^ 4)⁻¹)
    {l | averageOn univ L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ l = 0}
    (c₁ := c₁) (c₂ := CG) (c₃ := CG) (c₄ := c₁) (cP := cP) (e := e) (e' := e')
    hc₁ hCG0 hCG0 hcP he he' ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdef A).trans (le_of_eq ?_)
  · -- `R(U)` fixes the Laplacians of `N(Q'(U))`
    intro μ hμ
    exact (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hQ.supp univ hS hB hKu _).2
      ⟨μ, hμ, by rw [laplacianOn_eq_conjTranspose_mul, mulVec_mulVec]⟩
  · -- every `R(U) f` is a Laplacian of `N(Q'(U))`
    intro f
    obtain ⟨l, hl, hΔ⟩ := (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hQ.supp univ hS hB
      hKu (multiscaleLandauProjection univ L k Ω U (layerCellSumMatrix o L k Ω U) 1 *ᵥ f)).1
      (by rw [mulVec_mulVec, hRR])
    exact ⟨l, hl, by rw [mulVec_mulVec, ← laplacianOn_eq_conjTranspose_mul, hΔ]⟩
  · -- the solution operator on `R(U) f`
    intro μ hμ f hf
    rw [eq_inv_multiscaleOperatorOn_mulVec hgeom hQ.supp univ hS hB hμ hf]
    simp only [inv_mul_eq_div]
    exact ⟨hG2 _, hG1 _⟩
  · -- the solution operator on `R(U) D_Uᴴ A'`
    intro μ hμ A' hA'
    rw [eq_inv_multiscaleOperatorOn_mulVec hgeom hQ.supp univ hS hB hμ hA']
    simp only [inv_mul_eq_div]
    exact landauProjection_scale_bounds hgeom hQ.supp hQ.norm_apply_le univ hCG0 hCK
      hG2 hG1 hG3 hG4 hG5 hG6 hK A'
  · -- the line sums of a gauge direction of `N(Q'(U))`: the defect `e'`
    intro μ hμ
    have h := sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le
      hgeom hL2 ho ho' hsep hϱ' hκ₀ hU ha.le
      ((averageOn_univ_layerCellSumMatrix_mulVec_eq_zero_iff o U μ).1 hμ)
    rw [submatrix_mulVec_univ]
    refine h.trans (le_of_eq ?_)
    exact congrArg (fun s ↦ e' * s) (hΛ μ).symm
  · -- the curl of a gauge direction: the defect `e`
    intro μ
    have h := sum_norm_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le hL1 hadj hκ₀ hU
      (fun x ↦ μ ⟨x, mem_univ x.1⟩)
    rw [submatrix_mulVec_univ]
    refine h.trans (le_of_eq ?_)
    exact congrArg (fun s ↦ e * s) (hΛ μ).symm
  · -- the slice at `U`
    intro A'
    obtain ⟨w, hw, hbd⟩ :=
      exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette
        hgeom hL2 h4 ho ho' hsep hϱ hϱ' hκ₀ hU hsmall habs ha A'
    refine ⟨fun x ↦ w x.1, (averageOn_univ_layerCellSumMatrix_mulVec_eq_zero_iff o U _).2 hw,
      ?_⟩
    rw [submatrix_mulVec_univ, sum_mul_norm_levelLineSumMatrix_mulVec_sq]
    exact hbd
  · rw [sum_mul_norm_levelLineSumMatrix_mulVec_sq]

variable (ι κ) in
/-- **Coercivity of the gauge-fixed form at a background with small plaquettes, uniformly in the
volume, the depth, the domains and the background** (NO PRINTED COUNTERPART: an internal step
toward T. Bałaban, CMP 99 (1985), 389, Theorem 3.12, p. 422, whose Sect. C proceeds by random
walk expansions. AGAINST THE PRINT'S SETTING, FIRST: the averages are the covariant model,
ANOTHER OBJECT than (3.16)–(3.21), not a weaker one; the first domain is the whole torus; the
volume hypothesis `4 L^k ≤ n`; the hypothesis on the background is the plaquettes only, a WEAKER
hypothesis than (3.35)). The text of the flat `exists_sum_mul_norm_sq_le_gaugeFixed_one` with
`1 ↦ U`: for `L ≥ 2` and `a > 0` there are `K ≥ 0`, `ϱ₀` and `κ₀ > 0`, chosen before the volume,
the depth, the domains and the background, such that on every multiscale geometry with
`4 L^k ≤ n` separated by `ϱ ≥ ϱ₀`, at every `U` with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` on every
plaquette,
`∑_b ℓ(b)⁻² ‖A b‖² ≤ K (‖C(U) A‖² + ‖R(U) D_Uᴴ A‖² + lineAverageEnergy U a A)`. -/
theorem exists_sum_mul_norm_sq_le_gaugeFixed_of_plaquette [Nonempty ι] [Nonempty κ] {L : ℕ}
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K ϱ₀ κ₀ : ℝ, 0 ≤ K ∧ 0 < κ₀ ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ n → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
          ℝ)) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
        ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) p‖ ^ 2 +
            ∑ x, ‖(multiscaleLandauProjection univ L k Ω U (layerCellSumMatrix o L k Ω U) 1 *ᵥ
              (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ A)) x‖ ^ 2 +
            lineAverageEnergy univ o L k Ω U a A) := by
  have hL1 : 1 ≤ L := one_le_two.trans hL
  -- a reference cell constant `ε₁`, fixed before `κ₀`
  obtain ⟨ε₁, hε₁0, hε₁s⟩ : ∃ ε : ℝ, 0 < ε ∧
      2 * (Fintype.card ι : ℝ) ^ 3 * ε ^ 2 < min (2 / (Fintype.card ι : ℝ)) 1 := by
    obtain ⟨δ, hδ, hδc⟩ := exists_pos_mul_lt
      (lt_min (by positivity) one_pos : (0 : ℝ) < min (2 / (Fintype.card ι : ℝ)) 1)
      (2 * (Fintype.card ι : ℝ) ^ 3)
    refine ⟨min δ 1, lt_min hδ one_pos, lt_of_le_of_lt ?_ hδc⟩
    have h0 : 0 ≤ min δ 1 := le_min hδ.le zero_le_one
    have h1 : min δ 1 ^ 2 ≤ δ :=
      (pow_le_of_le_one h0 (min_le_right _ _) two_ne_zero).trans (min_le_left _ _)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨CK, ϱK, hCK, -, hKall⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le ι κ hL1 one_pos hε₁0.le hε₁s
  have hγ : 0 < cellBound (Fintype.card ι) (1 / 2) 1 ε₁ := cellBound_half_pos hε₁s
  obtain ⟨ϱG, hϱG, hθ1, hs⟩ := exists_one_lt_and_multiscaleError_le (Fintype.card ι)
    (Fintype.card κ) L 1 (cellBound (Fintype.card ι) (1 / 2) 1 ε₁)
  have hCG0 : 0 ≤ greenScaleConst (Fintype.card ι) (Fintype.card κ) L 1
      (cellBound (Fintype.card ι) (1 / 2) 1 ε₁) ϱG := greenScaleConst_nonneg hγ
  set CG : ℝ := greenScaleConst (Fintype.card ι) (Fintype.card κ) L 1
    (cellBound (Fintype.card ι) (1 / 2) 1 ε₁) ϱG
  have hCG : 0 ≤ CG := hCG0
  have hc₁0 : 0 ≤ 2 * CG + 2 * CG ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CK := by positivity
  set c₁ : ℝ := 2 * CG + 2 * CG ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CK
  have hc₁ : 0 ≤ c₁ := hc₁0
  have hg := layerGlueConst_nonneg (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι)
  have hp := patchConst_nonneg (Fintype.card ι) L
  have hm : (0 : ℝ) ≤ max 1 a⁻¹ := le_max_of_le_left zero_le_one
  have hcP0 : 0 ≤ 4 * (72 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹ := by positivity
  set cP : ℝ := 4 * (72 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹
  have hcP : 0 ≤ cP := hcP0
  have hH0 : 0 ≤ (32 * Fintype.card ι * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) *
        ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
          24 * Fintype.card ι * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) +
      12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
        ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
              192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
          256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι))) := by positivity
  set H : ℝ := (32 * Fintype.card ι * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) *
        ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
          24 * Fintype.card ι * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) +
      12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
        ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
              192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
          256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)))
  have hH : 0 ≤ H := hH0
  have hD : (0 : ℝ) ≤ 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 := by positivity
  have hC4 : 0 ≤ 3 * cP * c₁ * ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
      24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) := by positivity
  obtain ⟨Ct, hCt⟩ : ∃ x : ℝ, x = 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 + H +
      3 * cP * c₁ * ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
        24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) := ⟨_, rfl⟩
  have hCt0 : 0 ≤ Ct := by rw [hCt]; positivity
  obtain ⟨κ₀, hκ₀⟩ : ∃ x : ℝ, x = min (min ε₁ 1) (1 / (2 * Ct + 2)) := ⟨_, rfl⟩
  have hκpos : 0 < κ₀ := by rw [hκ₀]; exact lt_min (lt_min hε₁0 one_pos) (by positivity)
  have hκε : κ₀ ≤ ε₁ := by rw [hκ₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hκ1 : κ₀ ≤ 1 := by rw [hκ₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hCtκ : Ct * κ₀ ≤ 1 / 2 := by
    have h1 : κ₀ ≤ 1 / (2 * Ct + 2) := by rw [hκ₀]; exact min_le_right _ _
    have h2 : 0 < 2 * Ct + 2 := by positivity
    calc Ct * κ₀ ≤ Ct * (1 / (2 * Ct + 2)) := mul_le_mul_of_nonneg_left h1 hCt0
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ h2]; linarith
  have hsq : ∀ c : ℝ, c ≤ Ct → c * κ₀ ^ 2 ≤ 1 / 2 := fun c hc ↦
    calc c * κ₀ ^ 2 ≤ Ct * κ₀ ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg κ₀)
      _ ≤ Ct * κ₀ :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one hκpos.le hκ1 two_ne_zero) hCt0
      _ ≤ 1 / 2 := hCtκ
  have hdef : 3 * cP * ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2 +
      24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2) * c₁ ≤ 1 / 2 :=
    Eq.trans_le (by ring) (hsq (3 * cP * c₁ * ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
      24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2))
      (by rw [hCt]; linarith))
  refine ⟨18 * (1 + c₁) * cP * (1 + ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2 +
      24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2) * CG) + 3 * CG,
    max (max (max (sliceSeparation (Fintype.card ι) L) (2 * ((Fintype.card ι : ℝ) + 3) * L))
      ϱK) ϱG, κ₀, by positivity, hκpos,
    fun n _ k Ω o hgeom h4 ho ho' ϱ hϱ hsep U hU A ↦ ?_⟩
  have hϱs : sliceSeparation (Fintype.card ι) L ≤ ϱ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hϱ))
  have hϱ' : 2 * ((Fintype.card ι : ℝ) + 3) * L ≤ ϱ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hϱ))
  have hϱK : ϱK ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱGϱ : ϱG ≤ ϱ := (le_max_right _ _).trans hϱ
  have hsepK : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱK * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱK (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  exact sum_mul_norm_sq_le_gaugeFixed_of_plaquette hgeom hL h4 ho ho' hsep hϱs hϱ' hϱG hϱGϱ hθ1
    hε₁0.le hγ hs hκpos.le hκε hU (hsq _ (by rw [hCt]; linarith)) (hsq H (by rw [hCt]; linarith))
    hCK (fun f ↦ hKall n k Ω U o hgeom ho ho'
      (fun c hc p hp ↦
        (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_inCornerBox hgeom hU hc hp).trans
          (by gcongr))
      hsepK univ (fun x _ ↦ mem_univ x) f) ha hdef A

end LatticeGauge.Multiscale
