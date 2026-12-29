/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePerturbation

/-!
# The bootstrap for the multiscale covariant Green function near the trivial field

The steps of T. Bałaban, CMP 99 (1985) (3.42), first two bounds, for the multiscale covariant
Green function `G'(U) = B_U⁻¹` of `LatticeGauge.MultiscaleGreen`, with the averaging
`cellKernelMatrix M` of an averaging kernel `M` within `δ` of the axial cell sum
(`LatticeGauge.Multiscale.IsAveragingKernel`), for a gauge field close to `1` at the scale of the
layers. The theorem itself, under the regularity condition (3.35) in local gauges, is
`LatticeGauge.Multiscale.exists_norm_inv_multiscaleOperator_cellKernel_le`
(`LatticeGauge.Multiscale.MultiscaleGauge`).

* The weighted `L²` bounds of `G'(U)` and `D_U G'(U)` for an averaging of the cells with lower
  bound `γ` (`exists_norm_star_dotProduct_inv_multiscaleOperator_le`).
* The local comparison at one site and one colour, with the source and `L²` terms assembled as
  for the trivial field (`norm_le_of_comparison_covariant`).
* The bootstrap step (`localNorm_le_of_comparison`): the weighted local norm
  `e^{δ' ρ(x)} (ℓ(x)^{-2} ‖u(x)‖ + ℓ(x)^{-1} ∑_μ ‖(D_U u)(x, μ)‖)` (`localNorm`) at `x` is at most
  `c m₀ + c' (α + δ) N`, `N` a bound of it everywhere, the local bounds near `x` following from
  `N` (`local_bounds_of_localNorm_le`, with the layers near a site at any radius,
  `local_layers_radius`).
* The bootstrap closes for `c' (α + δ) ≤ 1/2` (`bounds_of_localNorm_step`).
* Source-cell norms and crossing-scale bounds, also used by the heat bootstrap and the
  Dirichlet estimates, live here below both consumers.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

/-! ### Local layers at any radius -/

section Layers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The layers near a site, at any radius**: within `r₀ ℓ(x)` of `x` the layers are
`j(x) - 1`, `j(x)`, `j(x) + 1` and the layer distance to `x` is at most `r₀ L`, if
`ϱ ≥ 2 r₀ L`. -/
theorem local_layers_radius (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hϱ : 2 * r₀ * L ≤ ϱ) {x y : ι → ZMod n}
    (hy : torusDist x y ≤ r₀ * (L : ℝ) ^ layer k Ω x) :
    layer k Ω x - 1 ≤ layer k Ω y ∧ layer k Ω y ≤ layer k Ω x + 1 ∧
      layerDist 𝕋 (L : ℝ) k Ω x y ≤ r₀ * L := by
  set m := layer k Ω x
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hϱ0 : 0 ≤ ϱ := le_trans (by positivity) hϱ
  have hℓ := pow_le_mul_pow_sub_one hL1 m
  have hLm1 : (0 : ℝ) ≤ (L : ℝ) ^ (m - 1) := by positivity
  have h2 : 2 * (r₀ * (L : ℝ) ^ m) ≤ ϱ * (L : ℝ) ^ (m - 1) := by
    calc 2 * (r₀ * (L : ℝ) ^ m) ≤ 2 * (r₀ * (L * (L : ℝ) ^ (m - 1))) := by gcongr
      _ = 2 * r₀ * L * (L : ℝ) ^ (m - 1) := by ring
      _ ≤ ϱ * (L : ℝ) ^ (m - 1) := mul_le_mul_of_nonneg_right hϱ hLm1
  have hy0 : 0 ≤ torusDist x y := torusDist_nonneg' x y
  have hy1 : torusDist x y ≤ ϱ * (L : ℝ) ^ (m - 1) := by nlinarith
  refine ⟨sub_one_le_layer_of_torusDist_le hΩ hsep hy1,
    layer_le_add_one_of_torusDist_le hΩ hsep (hy1.trans ?_), ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) hϱ0
  · refine (layerDist_le_of_torusDist_le hL hΩ hsep hy h2).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr₀
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact hℓ

end Layers

/-! ### Weighted `L²` decay for vector fields -/

section Decay

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

theorem sum_norm_sq_div_eq {X : Type*} [Fintype X] (g : X → ℂ) (w : X → ℝ) (γ : ℝ) :
    ∑ x, ‖g x‖ ^ 2 / (γ / w x ^ 2) = γ⁻¹ * ∑ x, ‖g x‖ ^ 2 * w x ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [div_div_eq_mul_div]
  ring

/-- **Weighted `L²` decay of `G'(U)` and `D_U G'(U)`** in the normalisation of the local
comparison: for an averaging of the cells with lower bound `γ > 0` there are a rate `ε ∈ (0, 1]`
and `C` such that `‖⟨g, B⁻¹ f⟩‖ ≤ C e^{-D₀} (∑ ‖g‖² ℓ²)^{1/2} (∑ ‖f‖² ℓ²)^{1/2}` and
`‖⟨h, D B⁻¹ f⟩‖ ≤ C e^{-D₀} ‖h‖ (∑ ‖f‖² ℓ²)^{1/2}` for `ε ρ_F ≥ D₀` on the supports. -/
theorem exists_norm_star_dotProduct_inv_multiscaleOperator_le (ι κ : Type*) [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (a : ℝ) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n]
      (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ),
      IsMultiscaleGeometry L k Ω → IsCellAverage L k Ω U Q a γ →
      ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (f : (ι → ZMod n) × κ → ℂ),
      (∀ y, f y ≠ 0 → y.1 ∈ F) → ∀ D₀ : ℝ,
      (∀ g : (ι → ZMod n) × κ → ℂ, (∀ y, g y ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF y.1) →
        ‖star g ⬝ᵥ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f)‖ ≤ C * Real.exp (-D₀) *
          (Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2) *
            Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2))) ∧
      (∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
        (∀ b, h b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF b.1.1) →
        ‖star h ⬝ᵥ (torusDiffMatrix U *ᵥ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f))‖ ≤
          C * Real.exp (-D₀) * (Real.sqrt (∑ b, ‖h b‖ ^ 2) *
            Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2))) := by
  obtain ⟨ε, hε, hε1, hs⟩ := exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card κ) a γ
  set s := multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε
  have hs0 : 0 ≤ s := multiscaleError_nonneg ha hγ
  have hs1 : 0 < 1 - s := by linarith
  set η := Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ))
  set C₁ := (1 - s)⁻¹ * γ⁻¹
  set C₂ := η * (1 - s)⁻¹ * Real.sqrt γ⁻¹
  have hγs : Real.sqrt γ⁻¹ * Real.sqrt γ⁻¹ = γ⁻¹ := Real.mul_self_sqrt (inv_pos.2 hγ).le
  refine ⟨ε, max C₁ C₂, hε, hε1, le_max_of_le_left (by positivity),
    fun n _ L k Ω U Q hgeom hQ F hF f hf D₀ ↦ ⟨fun g hg ↦ ?_, fun h hh ↦ ?_⟩⟩
  · have h1 := norm_star_dotProduct_inv_multiscaleOperator_mulVec_le hgeom ha hγ hQ hF hε.le hs
      hf hg
    rw [sum_norm_sq_div_eq, sum_norm_sq_div_eq, Real.sqrt_mul (inv_pos.2 hγ).le,
      Real.sqrt_mul (inv_pos.2 hγ).le] at h1
    refine h1.trans ?_
    have hC : C₁ = (1 - s)⁻¹ * (Real.sqrt γ⁻¹ * Real.sqrt γ⁻¹) := by rw [hγs]
    calc _ = C₁ * Real.exp (-D₀) * (Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2) *
          Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)) := by rw [hC]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have h1 := norm_star_dotProduct_torusDiff_inv_multiscaleOperator_mulVec_le hgeom ha hγ hQ hF
      hε.le hε1 hs hf hh
    rw [sum_norm_sq_div_eq, Real.sqrt_mul (inv_pos.2 hγ).le] at h1
    refine h1.trans ?_
    calc _ = C₂ * Real.exp (-D₀) * (Real.sqrt (∑ b, ‖h b‖ ^ 2) *
          Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)) := by
          simp only [C₂, η, s]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end Decay

/-! ### Rows of the comparison for complex fields -/

section Row

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L : ℕ} [NeZero L]

/-- A row of the complexified comparison Green function inverts the comparison form. -/
theorem sum_ofReal_layerGreen_mul_layerForm_mulVec {m N : ℕ} [NeZero N] {h : n = L ^ m * N}
    {a : ℝ} (ha : 0 < a) (w : (ι → ZMod n) → ℂ) (x : ι → ZMod n) :
    ∑ z, (layerGreen ι L m N h a x z : ℂ) *
        (((layerForm ι L m N h a).map Complex.ofRealHom) *ᵥ w) z = w x := by
  have h1 : (layerGreen ι L m N h a).map Complex.ofRealHom *
      (layerForm ι L m N h a).map Complex.ofRealHom = 1 := by
    rw [← Matrix.map_mul, layerGreen_mul_layerForm ha, Matrix.map_one _ (map_zero _) (map_one _)]
  have := congrFun (congrArg (· *ᵥ w) h1) x
  simp only [← mulVec_mulVec, one_mulVec] at this
  exact this

end Row

/-! ### The norm of a colour vector -/

theorem norm_le_sum_norm_apply {κ : Type*} [Fintype κ] (v : EuclideanSpace ℂ κ) :
    ‖v‖ ≤ ∑ i, ‖v i‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

/-! ### One colour at one site -/

section Site

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- The constant of the source terms of the local comparison. -/
noncomputable abbrev sourceConst (d L : ℕ) (a ε C : ℝ) : ℝ :=
  Real.exp (ε / 2 * (comparisonRadius d L * L)) +
    2 * C * Real.sqrt (comparisonConst d L a) * (L : ℝ) ^ (d + 2) *
      Real.exp (ε * (comparisonRadius d L * L))

theorem sourceConst_nonneg (d L : ℕ) (a ε C : ℝ) (hC : 0 ≤ C) : 0 ≤ sourceConst d L a ε C := by
  unfold sourceConst; positivity

/-- **The local estimate at one site and one colour** near the trivial field, for a source on
one cell with `‖f‖ ≤ m₀`: the row `Λ` of the comparison is at most
`A s ℓ^p e^{-ε ρ / 2} m₀ + c' (α + δ) A ℓ^p Y`, `s = sourceConst`. -/
theorem norm_le_of_comparison_covariant (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 2 * comparisonRadius (Fintype.card ι) L * L ≤ ϱ) (hϱ1 : 1 < ϱ) {a : ℝ} (ha : 0 < a)
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hϱε : (Fintype.card ι + 2) * Real.log L ≤ ε / 2 * (ϱ - 1)) {o : List ι} (ho : o.Nodup)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} {δ : ℝ}
    (hM : IsAveragingKernel o L k Ω U M δ) (hδ : 0 ≤ δ) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) {u f : (ι → ZMod n) × κ → ℂ} {m₀ : ℝ}
    (hfc : ∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) (hm : ∀ y, ‖euclideanField f y‖ ≤ m₀)
    (x : ι → ZMod n)
    (hu : ∀ z, comparisonCutoff L x (layer k Ω x) z ≠ 0 → ∀ i,
      (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ u) (z, i) = f (z, i))
    (hR1 : ∀ (D₀ : ℝ) (g : (ι → ZMod n) × κ → ℂ),
      (∀ y, g y ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) y.1) →
      ‖star g ⬝ᵥ u‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2) *
          Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
    (hR2 : ∀ (D₀ : ℝ) (h : ((ι → ZMod n) × ι) × κ → ℂ),
      (∀ b, h b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) b.1.1) →
      ‖star h ⬝ᵥ (torusDiffMatrix U *ᵥ u)‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ b, ‖h b‖ ^ 2) * Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
    {N : ℕ} [NeZero N] (hN : n = L ^ layer k Ω x * N)
    {K : (ι → ZMod n) → ℝ} {A : ℝ} {p : ℕ} (hA : 0 ≤ A)
    (hKsum : ∑ z, |K z| ≤ A * ((L : ℝ) ^ layer k Ω x) ^ p)
    (hKfar : ∀ z, (L : ℝ) ^ layer k Ω x ≤ torusDist x z →
      |K z| ≤ A * (((L : ℝ) ^ layer k Ω x) ^ p / ((L : ℝ) ^ layer k Ω x) ^ Fintype.card ι))
    {α Y : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hY : 0 ≤ Y)
    (hUreg : ∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
      3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
        ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α / (L : ℝ) ^ layer k Ω x)
    (hUdiv : ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
      ‖linkDivergence U z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2)
    (huY : ∀ y, torusDist x y ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
      ‖euclideanField u y‖ ≤ ((L : ℝ) ^ layer k Ω x) ^ 2 * Y)
    (hDuY : ∀ (y : ι → ZMod n) (μ : ι),
      torusDist x y ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
        ‖euclideanField (torusDiffMatrix U *ᵥ u) (y, μ)‖ ≤ (L : ℝ) ^ layer k Ω x * Y)
    (j : κ) :
    haveI : NeZero L := ⟨by have := hgeom.one_le; omega⟩
    ‖∑ z, (K z : ℂ) * (((layerForm ι L (layer k Ω x) N hN a).map Complex.ofRealHom) *ᵥ
        fun z ↦ (comparisonCutoff L x (layer k Ω x) z : ℂ) * u (z, j)) z‖ ≤
      A * sourceConst (Fintype.card ι) L a ε C * ((L : ℝ) ^ layer k Ω x) ^ p *
          Real.exp (-(ε / 2 * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀ +
        perturbConst (Fintype.card ι) L a * (α + δ) * A * ((L : ℝ) ^ layer k Ω x) ^ p * Y := by
  have : NeZero L := ⟨by have := hgeom.one_le; omega⟩
  set Λ := ‖∑ z, (K z : ℂ) * (((layerForm ι L (layer k Ω x) N hN a).map Complex.ofRealHom) *ᵥ
      fun z ↦ (comparisonCutoff L x (layer k Ω x) z : ℂ) * u (z, j)) z‖
  set P := perturbConst (Fintype.card ι) L a * (α + δ) * A * ((L : ℝ) ^ layer k Ω x) ^ p * Y
  have hcore := norm_sum_layerForm_mulVec_covariant_le hgeom hsep hϱ ha hε hC
    (cellSites_nonempty hc) ho U hM hδ x hu hR1 hR2 hN hA hKsum hKfar hα hα1 hY hUreg hUdiv huY
    hDuY j
  set Fn : (ι → ZMod n) → ℝ := fun y ↦ ‖euclideanField f y‖
  have hFn0 : ∀ y, 0 ≤ Fn y := fun y ↦ norm_nonneg _
  have hFc : ∀ y, Fn y ≠ 0 → layerCorner L k Ω y = c := fun y hy ↦ by
    by_contra hne
    apply hy
    have : euclideanField f y = 0 := by
      ext i
      simp only [euclideanField, PiLp.zero_apply]
      by_contra hfi
      exact hne (hfc (y, i) hfi)
    simp only [Fn, this, norm_zero]
  have hFsum : ∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2 =
      ∑ y, Fn y ^ 2 * layerScale L k Ω y ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [Fn]
    rw [EuclideanSpace.norm_sq_eq, sum_mul]
    rfl
  set Λ' := max (Λ - P) 0
  have hΛ' : |Λ'| ≤ ∑ z, |K z| * (comparisonCutoff L x (layer k Ω x) z * |Fn z|) +
      2 * C * Real.exp (-(ε * (infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) x - comparisonRadius (Fintype.card ι) L * L))) *
        (Real.sqrt (comparisonConst (Fintype.card ι) L a *
          (A ^ 2 * (((L : ℝ) ^ layer k Ω x) ^ p) ^ 2 /
            ((L : ℝ) ^ layer k Ω x) ^ (Fintype.card ι + 2))) *
          Real.sqrt (∑ y, Fn y ^ 2 * layerScale L k Ω y ^ 2)) := by
    rw [abs_of_nonneg (le_max_right _ _)]
    simp only [abs_of_nonneg (hFn0 _)]
    rw [← hFsum]
    have hT0 : 0 ≤ ∑ z, |K z| * (comparisonCutoff L x (layer k Ω x) z * Fn z) +
        2 * C * Real.exp (-(ε * (infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) x - comparisonRadius (Fintype.card ι) L * L))) *
          (Real.sqrt (comparisonConst (Fintype.card ι) L a *
            (A ^ 2 * (((L : ℝ) ^ layer k Ω x) ^ p) ^ 2 /
              ((L : ℝ) ^ layer k Ω x) ^ (Fintype.card ι + 2))) *
            Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)) := by
      refine add_nonneg (sum_nonneg fun z _ ↦ mul_nonneg (abs_nonneg _)
        (mul_nonneg (torusCutoff_nonneg _ _ _ _) (hFn0 z))) ?_
      positivity
    refine max_le ?_ hT0
    simp only [Fn] at hT0 ⊢
    linarith
  have h1 := abs_le_of_comparison (a := a) hgeom hsep hϱ hϱ1 hε hC hϱε hc hFc
    (fun y ↦ by rw [abs_of_nonneg (hFn0 y)]; exact hm y) x hA hKsum hΛ'
  rw [abs_of_nonneg (le_max_right _ _)] at h1
  have h2 : Λ ≤ Λ' + P := by
    have := le_max_left (Λ - P) 0
    linarith
  calc Λ ≤ Λ' + P := h2
    _ ≤ _ := by
        simp only [sourceConst]
        linarith [h1]

end Site

/-! ### The rows of the comparison -/

section Rows

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L : ℕ} [NeZero L]

/-- The kernel bounds of a row of the comparison Green function. -/
theorem layerGreen_row_bounds (hL : 2 ≤ L) {a K₂ γ₂ A : ℝ} {m N : ℕ} [NeZero N]
    {h : n = L ^ m * N} (hb : IsScaleBounded ι a K₂ γ₂ L (L ^ m) m) (hK : 0 ≤ K₂) (hγ : 0 < γ₂)
    (hA₁ : 2 * K₂ * (2 * (1 + γ₂) / γ₂) ^ Fintype.card ι ≤ A)
    (hA₂ : 2 * K₂ * (Fintype.card ι).factorial / γ₂ ^ Fintype.card ι ≤ A) (x : ι → ZMod n) :
    ∑ z, |layerGreen ι L m N h a x z| ≤ A * ((L : ℝ) ^ m) ^ 2 ∧
      ∀ z, (L : ℝ) ^ m ≤ torusDist x z →
        |layerGreen ι L m N h a x z| ≤ A * (((L : ℝ) ^ m) ^ 2 / ((L : ℝ) ^ m) ^ Fintype.card ι) :=
  ⟨(sum_le_sum fun z _ ↦ abs_layerGreen_le hb x z).trans
      ((sum_scaleSumBound_le hL one_le_two hK hγ m x).trans
        (mul_le_mul_of_nonneg_right hA₁ (by positivity))),
    fun z hz ↦ (abs_layerGreen_le hb x z).trans
      ((scaleSumBound_le_of_le hL one_le_two hK hγ m hz).trans
        (mul_le_mul_of_nonneg_right hA₂ (by positivity)))⟩

/-- The kernel bounds of a row of the fine difference of the comparison Green function. -/
theorem layerGreen_diff_row_bounds (hL : 2 ≤ L) {a K₁ γ₁ A : ℝ} {m N : ℕ} [NeZero N]
    {h : n = L ^ m * N} (hb : IsScaleDiffBounded ι a K₁ γ₁ L (L ^ m) m) (hK : 0 ≤ K₁)
    (hγ : 0 < γ₁) (hA₁ : 2 * K₁ * (2 * (1 + γ₁) / γ₁) ^ Fintype.card ι ≤ A)
    (hA₂ : 2 * K₁ * (Fintype.card ι).factorial / γ₁ ^ Fintype.card ι ≤ A) (x : ι → ZMod n)
    (μ : ι) :
    ∑ z, |layerGreen ι L m N h a (x + Pi.single μ 1) z - layerGreen ι L m N h a x z| ≤
        A * ((L : ℝ) ^ m) ^ 1 ∧
      ∀ z, (L : ℝ) ^ m ≤ torusDist x z →
        |layerGreen ι L m N h a (x + Pi.single μ 1) z - layerGreen ι L m N h a x z| ≤
          A * (((L : ℝ) ^ m) ^ 1 / ((L : ℝ) ^ m) ^ Fintype.card ι) :=
  ⟨(sum_le_sum fun z _ ↦ abs_layerGreen_add_single_sub_le hb x z μ).trans
      ((sum_scaleSumBound_le hL le_rfl hK hγ m x).trans
        (mul_le_mul_of_nonneg_right hA₁ (by positivity))),
    fun z hz ↦ (abs_layerGreen_add_single_sub_le hb x z μ).trans
      ((scaleSumBound_le_of_le hL le_rfl hK hγ m hz).trans
        (mul_le_mul_of_nonneg_right hA₂ (by positivity)))⟩

end Rows

/-! ### The bootstrap -/

section Bootstrap

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The weighted local norm** `e^{δ ρ(x)} (ℓ(x)^{-2} ‖u(x)‖ + ℓ(x)^{-1} ∑_μ ‖(D_U u)(x, μ)‖)` of
the bootstrap. -/
noncomputable def localNorm (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ρ : (ι → ZMod n) → ℝ) (δ : ℝ)
    (u : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n) : ℝ :=
  Real.exp (δ * ρ x) * (‖euclideanField u x‖ / layerScale L k Ω x ^ 2 +
    (∑ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖) / layerScale L k Ω x)

/-- **The local bounds from the weighted norm**: if the weighted local norm is at most `N`
everywhere, then within `3 R₀ ℓ(x)` of `x`, `‖u‖ ≤ ℓ(x)² Y` and `‖D_U u‖ ≤ ℓ(x) Y`,
`Y = N e^{-δ ρ(x)} e^{3 δ R₀ L} L²`. -/
theorem local_bounds_of_localNorm_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 2 * (3 * comparisonRadius (Fintype.card ι) L) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (u : (ι → ZMod n) × κ → ℂ)
    {ρ : (ι → ZMod n) → ℝ} (hρ : ∀ x y, |ρ x - ρ y| ≤ layerDist 𝕋 (L : ℝ) k Ω x y) {δ N : ℝ}
    (hδ : 0 ≤ δ) (hN : ∀ y, localNorm L k Ω U ρ δ u y ≤ N) (x : ι → ZMod n) :
    (∀ y, torusDist x y ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
      ‖euclideanField u y‖ ≤ ((L : ℝ) ^ layer k Ω x) ^ 2 *
        (N * Real.exp (-(δ * ρ x)) * Real.exp (δ * (3 * comparisonRadius (Fintype.card ι) L * L)) *
          (L : ℝ) ^ 2)) ∧
    ∀ (y : ι → ZMod n) (μ : ι),
      torusDist x y ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (y, μ)‖ ≤ (L : ℝ) ^ layer k Ω x *
        (N * Real.exp (-(δ * ρ x)) * Real.exp (δ * (3 * comparisonRadius (Fintype.card ι) L * L)) *
          (L : ℝ) ^ 2) := by
  set R := comparisonRadius (Fintype.card ι) L
  set m := layer k Ω x
  set ℓ : ℝ := (L : ℝ) ^ m
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  have hR := comparisonRadius_pos (Fintype.card ι) L
  have hℓ0 : 0 < ℓ := by positivity
  set E := Real.exp (-(δ * ρ x)) * Real.exp (δ * (3 * R * L))
  -- the weight near `x`
  have hnear : ∀ y, torusDist x y ≤ 3 * R * ℓ →
      layerScale L k Ω y ≤ L * ℓ ∧ Real.exp (-(δ * ρ y)) ≤ E := fun y hy ↦ by
    obtain ⟨-, h2, h3⟩ := local_layers_radius hgeom.one_le hgeom.nested hsep (by positivity) hϱ hy
    refine ⟨?_, ?_⟩
    · calc layerScale L k Ω y = (L : ℝ) ^ layer k Ω y := rfl
        _ ≤ (L : ℝ) ^ (m + 1) := pow_le_pow_right₀ hL1 h2
        _ = L * ℓ := by rw [pow_succ, mul_comm]
    · simp only [E]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := hρ x y
      rw [abs_le] at this
      nlinarith [this.1]
  have hN0 : ∀ y, 0 ≤ ‖euclideanField u y‖ / layerScale L k Ω y ^ 2 +
      (∑ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (y, μ)‖) / layerScale L k Ω y := fun y ↦
    add_nonneg (by positivity) (div_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)
      (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y).le)
  have hsite : ∀ y, ‖euclideanField u y‖ / layerScale L k Ω y ^ 2 +
      (∑ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (y, μ)‖) / layerScale L k Ω y ≤
        N * Real.exp (-(δ * ρ y)) := fun y ↦ by
    have := hN y
    rw [localNorm] at this
    rw [Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _), mul_comm]
    exact this
  have hNn : 0 ≤ N := (mul_nonneg (Real.exp_pos _).le (hN0 x)).trans (hN x)
  have hE0 : 0 ≤ E := by positivity
  refine ⟨fun y hy ↦ ?_, fun y μ hy ↦ ?_⟩
  · obtain ⟨hℓy, hEy⟩ := hnear y hy
    have hℓy0 : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
    have h1 : ‖euclideanField u y‖ / layerScale L k Ω y ^ 2 ≤ N * E := by
      refine le_trans ?_ ((hsite y).trans (mul_le_mul_of_nonneg_left hEy hNn))
      exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _) hℓy0.le)
    rw [div_le_iff₀ (by positivity)] at h1
    calc ‖euclideanField u y‖ ≤ N * E * layerScale L k Ω y ^ 2 := h1
      _ ≤ N * E * (L * ℓ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓy0.le hℓy 2) (by positivity)
      _ = ℓ ^ 2 * (N * Real.exp (-(δ * ρ x)) * Real.exp (δ * (3 * R * L)) * (L : ℝ) ^ 2) := by
          simp only [E]; ring
  · obtain ⟨hℓy, hEy⟩ := hnear y hy
    have hℓy0 : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
    have h1 : (∑ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (y, μ)‖) / layerScale L k Ω y ≤
        N * E := by
      refine le_trans ?_ ((hsite y).trans (mul_le_mul_of_nonneg_left hEy hNn))
      exact le_add_of_nonneg_left (by positivity)
    rw [div_le_iff₀ hℓy0] at h1
    have h2 : ‖euclideanField (torusDiffMatrix U *ᵥ u) (y, μ)‖ ≤
        ∑ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (y, μ)‖ :=
      single_le_sum (f := fun μ ↦ ‖euclideanField (torusDiffMatrix U *ᵥ u) (y, μ)‖)
        (fun _ _ ↦ norm_nonneg _) (mem_univ μ)
    calc ‖euclideanField (torusDiffMatrix U *ᵥ u) (y, μ)‖ ≤ N * E * layerScale L k Ω y :=
          h2.trans h1
      _ ≤ N * E * (L * ℓ) := mul_le_mul_of_nonneg_left hℓy (by positivity)
      _ ≤ N * E * (L * ℓ) * L := le_mul_of_one_le_right (by positivity) hL1
      _ = ℓ * (N * Real.exp (-(δ * ρ x)) * Real.exp (δ * (3 * R * L)) * (L : ℝ) ^ 2) := by
          simp only [E]; ring

/-- **The bootstrap step at one site**: the weighted local norm at `x` is at most
`(1 + d) #κ A s m₀ + ((1 + d) #κ c' A + d) (α + δ) e^{3 δ' R₀ L} L² N`, `N` its maximum. -/
theorem localNorm_le_of_comparison (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 2 * (3 * comparisonRadius (Fintype.card ι) L) * L ≤ ϱ) (hϱ1 : 1 < ϱ) (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hϱε : (Fintype.card ι + 2) * Real.log L ≤ ε / 2 * (ϱ - 1)) {o : List ι} (ho : o.Nodup)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} {δ : ℝ}
    (hM : IsAveragingKernel o L k Ω U M δ) (hδ : 0 ≤ δ) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) {u f : (ι → ZMod n) × κ → ℂ} {m₀ : ℝ}
    (hfc : ∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) (hm : ∀ y, ‖euclideanField f y‖ ≤ m₀)
    (x : ι → ZMod n)
    (hu : ∀ z, comparisonCutoff L x (layer k Ω x) z ≠ 0 → ∀ i,
      (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ u) (z, i) = f (z, i))
    (hR1 : ∀ (D₀ : ℝ) (g : (ι → ZMod n) × κ → ℂ),
      (∀ y, g y ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) y.1) →
      ‖star g ⬝ᵥ u‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2) *
          Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
    (hR2 : ∀ (D₀ : ℝ) (h : ((ι → ZMod n) × ι) × κ → ℂ),
      (∀ b, h b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) b.1.1) →
      ‖star h ⬝ᵥ (torusDiffMatrix U *ᵥ u)‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ b, ‖h b‖ ^ 2) * Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
    {K₂ γ₂ K₁ γ₁ A : ℝ} (hb₂ : ∀ m, IsScaleBounded ι a K₂ γ₂ L (L ^ m) m) (hK₂ : 0 ≤ K₂)
    (hγ₂ : 0 < γ₂) (hb₁ : ∀ m, IsScaleDiffBounded ι a K₁ γ₁ L (L ^ m) m) (hK₁ : 0 ≤ K₁)
    (hγ₁ : 0 < γ₁) (hA : 0 ≤ A)
    (hA₁ : 2 * K₂ * (2 * (1 + γ₂) / γ₂) ^ Fintype.card ι ≤ A)
    (hA₂ : 2 * K₂ * (Fintype.card ι).factorial / γ₂ ^ Fintype.card ι ≤ A)
    (hA₃ : 2 * K₁ * (2 * (1 + γ₁) / γ₁) ^ Fintype.card ι ≤ A)
    (hA₄ : 2 * K₁ * (Fintype.card ι).factorial / γ₁ ^ Fintype.card ι ≤ A)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hUreg : ∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
      3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
        ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α / (L : ℝ) ^ layer k Ω x)
    (hUdiv : ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L *
      (L : ℝ) ^ layer k Ω x → ‖linkDivergence U z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2)
    {N : ℝ} (hN : ∀ y, localNorm L k Ω U (infLayerDist L k Ω (cellSites L k Ω c)
      (cellSites_nonempty hc)) (ε / 2) u y ≤ N) :
    localNorm L k Ω U (infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)) (ε / 2)
        u x ≤
      (1 + Fintype.card ι) * Fintype.card κ * (A * sourceConst (Fintype.card ι) L a ε C) * m₀ +
        ((1 + Fintype.card ι) * Fintype.card κ * perturbConst (Fintype.card ι) L a * A +
          Fintype.card ι) * (α + δ) *
          (Real.exp (ε / 2 * (3 * comparisonRadius (Fintype.card ι) L * L)) * (L : ℝ) ^ 2) *
            N := by
  have : NeZero L := ⟨by omega⟩
  set d := Fintype.card ι
  set κc := Fintype.card κ
  set R := comparisonRadius d L
  set m := layer k Ω x
  set ℓ : ℝ := (L : ℝ) ^ m
  set ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
  set s := sourceConst d L a ε C
  set P := perturbConst d L a
  set φ := euclideanField u
  set Dφ := euclideanField (torusDiffMatrix U *ᵥ u)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hℓ0 : 0 < ℓ := by positivity
  have hR := comparisonRadius_pos d L
  have hs : 0 ≤ s := sourceConst_nonneg d L a ε C hC
  have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm c)
  have hϱ' : 2 * R * L ≤ ϱ := le_trans (by nlinarith) hϱ
  have hρL : ∀ x y, |ρ x - ρ y| ≤ layerDist 𝕋 (L : ℝ) k Ω x y := fun x y ↦
    abs_infLayerDist_sub_infLayerDist_le _ x y
  -- the local bounds
  set Y := N * Real.exp (-(ε / 2 * ρ x)) * Real.exp (ε / 2 * (3 * R * L)) * (L : ℝ) ^ 2
  have hNn : 0 ≤ N := by
    refine le_trans ?_ (hN x)
    unfold localNorm
    refine mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (div_nonneg
      (sum_nonneg fun _ _ ↦ norm_nonneg _) (layerScale_pos (k := k) (Ω := Ω) (by omega) x).le))
  have hY : 0 ≤ Y := by positivity
  obtain ⟨huY, hDuY⟩ := local_bounds_of_localNorm_le hgeom hsep hϱ U u hρL (by positivity) hN x
  -- the comparison at `x`
  have hdvd : L ^ m ∣ n := (pow_dvd_pow L (layer_le k Ω x)).trans hgeom.pow_dvd
  set N' := n / L ^ m
  have hN' : n = L ^ m * N' := (Nat.mul_div_cancel' hdvd).symm
  have : NeZero N' := ⟨fun h0 ↦ NeZero.ne n (by rw [hN', h0, mul_zero])⟩
  have hχx : ∀ y, torusDist x y ≤ 1 → comparisonCutoff L x m y = 1 := fun y hy ↦
    comparisonCutoff_eq_one (by omega)
      (by linarith [show (0 : ℝ) ≤ 2 * (L : ℝ) ^ m by positivity])
  have hx0 : torusDist x x ≤ 1 := by rw [torusDist_self]; norm_num
  obtain ⟨hKs₂, hKf₂⟩ := layerGreen_row_bounds (h := hN') hL (hb₂ m) hK₂ hγ₂ hA₁ hA₂ x
  have hcomp := fun (K : (ι → ZMod n) → ℝ) (p : ℕ) hKsum hKfar (j : κ) ↦
    norm_le_of_comparison_covariant (K := K) (p := p) hgeom hsep hϱ' hϱ1 ha hε hC hϱε ho U hM hδ
      hc hfc hm x hu hR1 hR2 hN' hA hKsum hKfar hα hα1 hY hUreg hUdiv huY hDuY j
  -- the field at `x`
  have hu1 : ∀ j, ‖u (x, j)‖ ≤ A * s * ℓ ^ 2 * Real.exp (-(ε / 2 * ρ x)) * m₀ +
      P * (α + δ) * A * ℓ ^ 2 * Y := fun j ↦ by
    have h := hcomp (fun z ↦ layerGreen ι L m N' hN' a x z) 2 hKs₂ hKf₂ j
    rw [sum_ofReal_layerGreen_mul_layerForm_mulVec ha, hχx x hx0, Complex.ofReal_one,
      one_mul] at h
    exact h
  -- the differences at `x`
  have hu2 : ∀ μ j, ‖u (x + Pi.single μ 1, j) - u (x, j)‖ ≤
      A * s * ℓ * Real.exp (-(ε / 2 * ρ x)) * m₀ + P * (α + δ) * A * ℓ * Y := fun μ j ↦ by
    obtain ⟨hKs, hKf⟩ := layerGreen_diff_row_bounds (h := hN') hL (hb₁ m) hK₁ hγ₁ hA₃ hA₄ x μ
    have h := hcomp (fun z ↦ layerGreen ι L m N' hN' a (x + Pi.single μ 1) z -
      layerGreen ι L m N' hN' a x z) 1 hKs hKf j
    have hrow : ∑ z, ((layerGreen ι L m N' hN' a (x + Pi.single μ 1) z -
        layerGreen ι L m N' hN' a x z : ℝ) : ℂ) *
        (((layerForm ι L m N' hN' a).map Complex.ofRealHom) *ᵥ
          fun z ↦ (comparisonCutoff L x m z : ℂ) * u (z, j)) z =
        u (x + Pi.single μ 1, j) - u (x, j) := by
      simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib]
      rw [sum_ofReal_layerGreen_mul_layerForm_mulVec ha,
        sum_ofReal_layerGreen_mul_layerForm_mulVec ha, hχx x hx0,
        hχx _ (torusDist_add_single_le x μ), Complex.ofReal_one, one_mul, one_mul]
    rw [hrow, pow_one] at h
    exact h
  -- the norm of the field and of its covariant differences
  have hφ : ‖φ x‖ ≤ κc * (A * s * ℓ ^ 2 * Real.exp (-(ε / 2 * ρ x)) * m₀ +
      P * (α + δ) * A * ℓ ^ 2 * Y) := by
    refine (norm_le_sum_norm_apply (φ x)).trans ?_
    calc ∑ j, ‖φ x j‖ ≤ ∑ _j : κ, (A * s * ℓ ^ 2 * Real.exp (-(ε / 2 * ρ x)) * m₀ +
          P * (α + δ) * A * ℓ ^ 2 * Y) := sum_le_sum fun j _ ↦ hu1 j
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hDφ : ∀ μ, ‖Dφ (x, μ)‖ ≤ κc * (A * s * ℓ * Real.exp (-(ε / 2 * ρ x)) * m₀ +
      P * (α + δ) * A * ℓ * Y) + α * ℓ * Y := fun μ ↦ by
    have e : Dφ (x, μ) = (φ (x + Pi.single μ 1) - φ x) +
        ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (φ (x + Pi.single μ 1)) := by
      have hD : Dφ (x, μ) = (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (φ (x + Pi.single μ 1)) - φ x :=
        euclideanField_torusDiffMatrix_mulVec U u x μ
      rw [hD]
      simp only [_root_.sub_apply, one_apply_eq_self]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_le_sum_norm_apply _).trans ?_
      calc ∑ j, ‖(φ (x + Pi.single μ 1) - φ x) j‖
          ≤ ∑ _j : κ, (A * s * ℓ * Real.exp (-(ε / 2 * ρ x)) * m₀ + P * (α + δ) * A * ℓ * Y) :=
            sum_le_sum fun j _ ↦ hu2 μ j
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    · have hxe : torusDist x (x + Pi.single μ 1) ≤ 3 * R * ℓ := by
        have := torusDist_add_single_le x μ
        have : (1 : ℝ) ≤ 3 * R * ℓ := by
          have : (1 : ℝ) ≤ ℓ := one_le_pow₀ hL1
          have : (2 : ℝ) ≤ R := by
            simp only [R, comparisonRadius]
            have : (0 : ℝ) ≤ 4 * d + d * L := by positivity
            linarith
          nlinarith
        linarith
      have hx3 : torusDist x x ≤ 3 * R * ℓ := by
        rw [torusDist_self]; exact mul_nonneg (by positivity) hℓ0.le
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      calc ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ * ‖φ (x + Pi.single μ 1)‖ ≤ α / ℓ * (ℓ ^ 2 * Y) :=
            mul_le_mul (hUreg ⟨x, μ⟩ hx3) (huY _ hxe) (norm_nonneg _)
              (div_nonneg hα hℓ0.le)
        _ = α * ℓ * Y := by field_simp
  -- assembly
  have hℓx : layerScale L k Ω x = ℓ := rfl
  unfold localNorm
  rw [hℓx]
  have hsum : (∑ μ, ‖Dφ (x, μ)‖) / ℓ ≤ d * (κc * (A * s * Real.exp (-(ε / 2 * ρ x)) * m₀ +
      P * (α + δ) * A * Y) + α * Y) := by
    rw [div_le_iff₀ hℓ0]
    calc ∑ μ, ‖Dφ (x, μ)‖ ≤ ∑ _μ : ι, (κc * (A * s * ℓ * Real.exp (-(ε / 2 * ρ x)) * m₀ +
          P * (α + δ) * A * ℓ * Y) + α * ℓ * Y) := sum_le_sum fun μ _ ↦ hDφ μ
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have hφ' : ‖φ x‖ / ℓ ^ 2 ≤ κc * (A * s * Real.exp (-(ε / 2 * ρ x)) * m₀ +
      P * (α + δ) * A * Y) := by
    rw [div_le_iff₀ (by positivity)]
    calc ‖φ x‖ ≤ _ := hφ
      _ = _ := by ring
  have hexp : Real.exp (ε / 2 * ρ x) * Real.exp (-(ε / 2 * ρ x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hY' : Real.exp (ε / 2 * ρ x) * Y =
      Real.exp (ε / 2 * (3 * R * L)) * (L : ℝ) ^ 2 * N := by
    simp only [Y]
    rw [show Real.exp (ε / 2 * ρ x) * (N * Real.exp (-(ε / 2 * ρ x)) *
        Real.exp (ε / 2 * (3 * R * L)) * (L : ℝ) ^ 2) =
        (Real.exp (ε / 2 * ρ x) * Real.exp (-(ε / 2 * ρ x))) *
          (Real.exp (ε / 2 * (3 * R * L)) * (L : ℝ) ^ 2 * N) by ring, hexp, one_mul]
  have hE0 : 0 ≤ Real.exp (ε / 2 * ρ x) := (Real.exp_pos _).le
  calc Real.exp (ε / 2 * ρ x) * (‖φ x‖ / ℓ ^ 2 + (∑ μ, ‖Dφ (x, μ)‖) / ℓ)
      ≤ Real.exp (ε / 2 * ρ x) * (κc * (A * s * Real.exp (-(ε / 2 * ρ x)) * m₀ +
          P * (α + δ) * A * Y) + d * (κc * (A * s * Real.exp (-(ε / 2 * ρ x)) * m₀ +
          P * (α + δ) * A * Y) + α * Y)) :=
        mul_le_mul_of_nonneg_left (add_le_add hφ' hsum) hE0
    _ = (1 + d) * κc * (A * s) * m₀ * (Real.exp (ε / 2 * ρ x) * Real.exp (-(ε / 2 * ρ x))) +
          ((1 + d) * κc * P * A * (α + δ) + d * α) * (Real.exp (ε / 2 * ρ x) * Y) := by ring
    _ ≤ (1 + d) * κc * (A * s) * m₀ * 1 +
          ((1 + d) * κc * P * A * (α + δ) + d * (α + δ)) * (Real.exp (ε / 2 * ρ x) * Y) := by
        rw [hexp]
        have : d * α ≤ d * (α + δ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        gcongr
    _ = _ := by rw [hY']; ring

theorem localNorm_nonneg (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (ρ : (ι → ZMod n) → ℝ) (δ : ℝ) (u : (ι → ZMod n) × κ → ℂ) (hL : 0 < L) (x : ι → ZMod n) :
    0 ≤ localNorm L k Ω U ρ δ u x := by
  unfold localNorm
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg (by
    have := layerScale_pos (k := k) (Ω := Ω) hL x; positivity) (div_nonneg
    (sum_nonneg fun _ _ ↦ norm_nonneg _) (layerScale_pos (k := k) (Ω := Ω) hL x).le))

/-- **The bootstrap closes**: if every bound `N` of the weighted local norm gives the bound
`c m₀ + θ N` at every site, `θ ≤ 1/2`, then `‖u(x)‖ ≤ 2 c m₀ ℓ(x)² e^{-δ ρ(x)}` and
`‖(D_U u)(x, μ)‖ ≤ 2 c m₀ ℓ(x) e^{-δ ρ(x)}`. -/
theorem bounds_of_localNorm_step (hL : 0 < L)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ρ : (ι → ZMod n) → ℝ) (δ : ℝ)
    (u : (ι → ZMod n) × κ → ℂ) {c m₀ θ : ℝ} (hθ : θ ≤ 1 / 2)
    (hstep : ∀ N, (∀ y, localNorm L k Ω U ρ δ u y ≤ N) →
      ∀ x, localNorm L k Ω U ρ δ u x ≤ c * m₀ + θ * N) (x : ι → ZMod n) :
    ‖euclideanField u x‖ ≤ 2 * c * m₀ * layerScale L k Ω x ^ 2 * Real.exp (-(δ * ρ x)) ∧
      ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤
        2 * c * m₀ * layerScale L k Ω x * Real.exp (-(δ * ρ x)) := by
  classical
  set Nf := localNorm L k Ω U ρ δ u
  set Nmax := univ.sup' univ_nonempty Nf
  have hNle : ∀ y, Nf y ≤ Nmax := fun y ↦ le_sup' Nf (mem_univ y)
  obtain ⟨x₀, -, hx₀⟩ := exists_mem_eq_sup' univ_nonempty Nf
  have hN0 : 0 ≤ Nmax := (localNorm_nonneg U ρ δ u hL x₀).trans (hNle x₀)
  have hmax : Nmax ≤ 2 * c * m₀ := by
    have h := hstep Nmax hNle x₀
    rw [← hx₀] at h
    have : θ * Nmax ≤ 1 / 2 * Nmax := mul_le_mul_of_nonneg_right hθ hN0
    linarith
  have hNx := (hNle x).trans hmax
  have hℓ0 : 0 < layerScale L k Ω x := layerScale_pos hL x
  have hE : Nf x = Real.exp (δ * ρ x) * (‖euclideanField u x‖ / layerScale L k Ω x ^ 2 +
      (∑ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖) / layerScale L k Ω x) := rfl
  have hbound : ‖euclideanField u x‖ / layerScale L k Ω x ^ 2 +
      (∑ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖) / layerScale L k Ω x ≤
        2 * c * m₀ * Real.exp (-(δ * ρ x)) := by
    rw [Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _), mul_comm, ← hE]
    exact hNx
  have hD0 : 0 ≤ (∑ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖) / layerScale L k Ω x :=
    div_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _) hℓ0.le
  have hu0 : 0 ≤ ‖euclideanField u x‖ / layerScale L k Ω x ^ 2 := by positivity
  refine ⟨?_, fun μ ↦ ?_⟩
  · have h1 : ‖euclideanField u x‖ / layerScale L k Ω x ^ 2 ≤
        2 * c * m₀ * Real.exp (-(δ * ρ x)) := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    calc ‖euclideanField u x‖ ≤ 2 * c * m₀ * Real.exp (-(δ * ρ x)) * layerScale L k Ω x ^ 2 :=
          h1
      _ = _ := by ring
  · have h1 : (∑ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖) / layerScale L k Ω x ≤
        2 * c * m₀ * Real.exp (-(δ * ρ x)) := by linarith
    rw [div_le_iff₀ hℓ0] at h1
    have h2 : ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤
        ∑ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ :=
      single_le_sum (f := fun μ ↦ ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖)
        (fun _ _ ↦ norm_nonneg _) (mem_univ μ)
    calc ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖
        ≤ 2 * c * m₀ * Real.exp (-(δ * ρ x)) * layerScale L k Ω x := h2.trans h1
      _ = _ := by ring

end Bootstrap


/-! ### Source-cell norms and crossing scales -/

section Source

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The weighted norm of a source on one cell**: `∑ ‖f‖² ℓ² ≤ m₀² ℓ(c)^{d+2}`. -/
theorem sum_norm_sq_mul_layerScale_sq_le_of_cell (hgeom : IsMultiscaleGeometry L k Ω)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : (ι → ZMod n) × κ → ℂ} {m₀ : ℝ}
    (hfc : ∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) (hm : ∀ y, ‖euclideanField f y‖ ≤ m₀) :
    ∑ p, ‖f p‖ ^ 2 * layerScale L k Ω p.1 ^ 2 ≤
      m₀ ^ 2 * ((L : ℝ) ^ layer k Ω c) ^ (Fintype.card ι + 2) := by
  have hL0 : 0 < L := hgeom.one_le
  set F := cellSites L k Ω c
  set Fn : (ι → ZMod n) → ℝ := fun y ↦ ‖euclideanField f y‖
  have hsum : ∑ p, ‖f p‖ ^ 2 * layerScale L k Ω p.1 ^ 2 =
      ∑ y, Fn y ^ 2 * layerScale L k Ω y ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [Fn]
    rw [EuclideanSpace.norm_sq_eq, sum_mul]
    rfl
  have hS : ∀ y, Fn y ≠ 0 → y ∈ F := fun y hy ↦ by
    refine mem_filter.2 ⟨mem_univ y, ?_⟩
    by_contra hne
    apply hy
    have : euclideanField f y = 0 := by
      ext i
      simp only [euclideanField, PiLp.zero_apply]
      by_contra hfi
      exact hne (hfc (y, i) hfi)
    simp only [Fn, this, norm_zero]
  set ℓc : ℝ := (L : ℝ) ^ layer k Ω c
  have hw : ∀ y ∈ F, 0 ≤ layerScale L k Ω y ∧ layerScale L k Ω y ≤ ℓc := fun y hy ↦ by
    have hy' : layerCorner L k Ω y = c := (mem_filter.1 hy).2
    have : layer k Ω y = layer k Ω c := by
      rw [← layer_layerCorner hL0 hgeom.nested hgeom.block y, hy']
    exact ⟨(layerScale_pos hL0 y).le, by rw [layerScale, this]⟩
  rw [hsum]
  refine (sum_sq_mul_sq_le_of_support hS (fun y _ ↦ by
    simp only [Fn, abs_norm]; exact hm y) hw).trans (le_of_eq ?_)
  have hcard : (#F : ℝ) = ℓc ^ Fintype.card ι :=
    card_filter_layerCorner_eq hL0 hgeom.pow_dvd hgeom.nested hgeom.block hc
  rw [hcard]
  ring

/-- **Crossing layers costs the decay**: `L^{q |j(c) - j(x)|} ≤ L^q e^{b ρ(x)}` for
`q log L ≤ b (ϱ - 1)`, `ρ` the layer distance to the cell of `c`. -/
theorem pow_mul_natDist_le_exp (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ) {b : ℝ} (hb : 0 ≤ b) (q : ℕ) (hq : q * Real.log L ≤ b * (ϱ - 1))
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) (x : ι → ZMod n) :
    (L : ℝ) ^ (q * Nat.dist (layer k Ω c) (layer k Ω x)) ≤
      (L : ℝ) ^ q *
        Real.exp (b * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x) := by
  set ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hLr0 : (0 : ℝ) < L := by linarith
  obtain ⟨y', hy'F, hρy'⟩ := exists_mem_eq_inf' (cellSites_nonempty hc)
    fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z x
  have hρeq : ρ = layerDist 𝕋 (L : ℝ) k Ω y' x := hρy'
  have hly' : layer k Ω y' = layer k Ω c := by
    rw [← layer_layerCorner hL0 hgeom.nested hgeom.block y', (mem_filter.1 hy'F).2]
  set nd := Nat.dist (layer k Ω c) (layer k Ω x)
  have hnd := mul_sub_one_le_layerDist torus_connected hL1 hϱ1.le hgeom.nested hsep y' x
  rw [hly', ← hρeq] at hnd
  have h1 : nd ≤ 1 + (nd - 1) := by omega
  calc (L : ℝ) ^ (q * nd) ≤ (L : ℝ) ^ (q * (1 + (nd - 1))) :=
        pow_le_pow_right₀ hL1 (Nat.mul_le_mul_left _ h1)
    _ = (L : ℝ) ^ q * (L : ℝ) ^ (q * (nd - 1)) := by
        rw [mul_add, mul_one, pow_add]
    _ ≤ (L : ℝ) ^ q * Real.exp (b * ρ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hLr0]
        refine Real.exp_le_exp.2 ?_
        push_cast
        have hk : (0 : ℝ) ≤ ((nd - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        calc Real.log L * ((q : ℝ) * ((nd - 1 : ℕ) : ℝ))
            = (q : ℝ) * Real.log L * ((nd - 1 : ℕ) : ℝ) := by ring
          _ ≤ b * (ϱ - 1) * ((nd - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hq hk
          _ = b * ((ϱ - 1) * ((nd - 1 : ℕ) : ℝ)) := by ring
          _ ≤ b * ρ := mul_le_mul_of_nonneg_left hnd hb

end Source

end LatticeGauge.Multiscale
