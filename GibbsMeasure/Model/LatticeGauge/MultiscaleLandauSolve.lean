/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleWeightBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandau
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauBound

/-!
# The Landau projection: weighted bounds and the inhomogeneous system

With Dirichlet conditions outside a union of cells `S`, the multiscale Green function `G'`, the
covariant axial cell sum `Q'` (read on `S`, `averageOn`), `K = Q' G'² Q'*` and the Landau projection
`R = 1 - G' Q'* K⁻¹ Q' G'` (`multiscaleLandauProjection`), the operators `D G' R D*` and
`G' R D*` move no power of the scale (`landauProjection_scale_bounds`):

  `∑ ℓ⁻² ‖D G' R D* h‖² ≤ C ∑ ℓ⁻² ‖h‖²`,  `∑ ℓ⁻⁴ ‖G' R D* h‖² ≤ C ∑ ℓ⁻² ‖h‖²`,

`C = 2 C_G + 2 C_G³ m⁴ C_K` (`m` the number of colours, `C_G = greenScaleConst` the one constant of
the six bounds of `G'` with powers of the scale, `multiscaleOperatorOn_scale_bounds_le`), from the
bounds of `G'` with powers of the scale (`multiscaleOperatorOn_scale_bounds`), the size of
the cells (`sum_mul_norm_averageOn_conjTranspose_mulVec_sq_le`: the adjoint of the averaging
spreads a coarse field over `ℓ^d` sites), duality (`Matrix.sum_norm_conjTranspose_mulVec_sq_div_le`)
and a weighted bound of `K⁻¹`, `∑ ℓ^{d+4} ‖K⁻¹ f‖² ≤ C_K ∑ ℓ^{-(d+4)} ‖f‖²`
(`exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le`, from Theorem 3.2 in `L²`).

The inhomogeneous system `R Δ λ = f`, `Q′ λ = r` has a unique solution for `R f = f`.
Its formula uses the same Green operator, Landau projection, coarse weight and right
inverse of the averaging as the weighted bounds. Coarse data use the carrier's sum
normalisation throughout.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

section Spread

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}

omit [DecidableEq κ] in
/-- **The adjoint of the averaging spreads a coarse field over the cells**, with weights:
`∑ ℓ^p ‖Q'* y‖² ≤ m² ∑ ℓ_i^{d+p} ‖y_i‖²`. -/
theorem sum_mul_norm_averageOn_conjTranspose_mulVec_sq_le (hgeom : IsMultiscaleGeometry L k Ω)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (S : Finset (ι → ZMod n)) (p : ℕ) (y : CornerIndex L k Ω S κ → ℂ) :
    ∑ x, layerScale L k Ω x.1.1 ^ p * ‖((averageOn S L k Ω Q)ᴴ *ᵥ y) x‖ ^ 2 ≤
      (Fintype.card κ : ℝ) ^ 2 *
        ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + p) * ‖y i‖ ^ 2 := by
  have hL0 : 0 < L := hgeom.one_le
  set y' : CornerIndex L k Ω S κ → ℂ :=
    fun i ↦ (Real.sqrt (layerScale L k Ω i.1.1 ^ p) : ℂ) * y i
  have hscale : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, ∀ i : CornerIndex L k Ω S κ,
      Q i.1 x.1 ≠ 0 → layerScale L k Ω i.1.1 = layerScale L k Ω x.1.1 := fun x i h ↦ by
    have hc := hsupp i.1 x.1 h
    simp only [layerScale]
    rw [← hc, layer_layerCorner hL0 hgeom.nested hgeom.block]
  have hy' : ∀ x, ((averageOn S L k Ω Q)ᴴ *ᵥ y') x =
      (Real.sqrt (layerScale L k Ω x.1.1 ^ p) : ℂ) * ((averageOn S L k Ω Q)ᴴ *ᵥ y) x :=
    fun x ↦ by
      simp only [mulVec, dotProduct, conjTranspose_apply, averageOn, submatrix_apply, y',
        mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases h : Q i.1 x.1 = 0
      · simp [h]
      · rw [hscale x i h]
        ring
  have h := sum_norm_averageOn_conjTranspose_mulVec_sq_le hgeom hsupp hent S y'
  have hl : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S},
      ‖((averageOn S L k Ω Q)ᴴ *ᵥ y') x‖ ^ 2 =
        layerScale L k Ω x.1.1 ^ p * ‖((averageOn S L k Ω Q)ᴴ *ᵥ y) x‖ ^ 2 := fun x ↦ by
    have hx := layerScale_pos (k := k) (Ω := Ω) hL0 x.1.1
    rw [hy' x, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hr : ∀ i : CornerIndex L k Ω S κ,
      layerScale L k Ω i.1.1 ^ Fintype.card ι * ‖y' i‖ ^ 2 =
        layerScale L k Ω i.1.1 ^ (Fintype.card ι + p) * ‖y i‖ ^ 2 := fun i ↦ by
    have hi := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1
    simp only [y', norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity : (0 : ℝ) ≤
        layerScale L k Ω i.1.1 ^ p)]
    ring
  simp only [hl, hr] at h
  exact h

end Spread

/-! ### One constant for the six scale bounds -/

section Const

/-- **The constant of the scale bounds of `G'`**:
`32 (1 + η²)² L² (1 + (1 - s)⁻²) (1 + γ⁻¹)²`, `η² = 16 d m² θ² / γ`, `s = multiscaleError … θ`,
`θ = log L / (ϱ - 1)`; it dominates each constant of `multiscaleOperatorOn_scale_bounds`. -/
noncomputable def greenScaleConst (d m L : ℕ) (a γ ϱ : ℝ) : ℝ :=
  32 * (1 + 16 * d * m ^ 2 * (Real.log L / (ϱ - 1)) ^ 2 / γ) ^ 2 * (L : ℝ) ^ 2 *
    (1 + (1 - multiscaleError d m a γ (Real.log L / (ϱ - 1)))⁻¹ ^ 2) * (1 + γ⁻¹) ^ 2

theorem greenScaleConst_nonneg {d m L : ℕ} {a γ ϱ : ℝ} (hγ : 0 < γ) :
    0 ≤ greenScaleConst d m L a γ ϱ := by
  unfold greenScaleConst
  positivity

/-- The four constants of the scale bounds against `32 (1 + x)² l (1 + t²) (1 + g)²`
(`x = η²`, `t = (1 - s)⁻¹`, `g = γ⁻¹`, `l = L²`). -/
theorem scaleConst_bounds {x t g l : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ g) (hl : 0 ≤ l) :
    l * t ^ 2 * g ^ 2 ≤ 32 * (1 + x) ^ 2 * l * (1 + t ^ 2) * (1 + g) ^ 2 ∧
    2 * (1 + x) * t ^ 2 * l * g ≤ 32 * (1 + x) ^ 2 * l * (1 + t ^ 2) * (1 + g) ^ 2 ∧
    16 * (1 + x) * l * g ≤ 32 * (1 + x) ^ 2 * l * (1 + t ^ 2) * (1 + g) ^ 2 ∧
    32 * (1 + x) ^ 2 * l ≤ 32 * (1 + x) ^ 2 * l * (1 + t ^ 2) * (1 + g) ^ 2 := by
  have hX1 : 1 ≤ (1 + x) ^ 2 := by nlinarith
  have hX2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
  have hT : t ^ 2 ≤ 1 + t ^ 2 := by linarith
  have hT1 : 1 ≤ 1 + t ^ 2 := by nlinarith
  have hG1 : 1 ≤ (1 + g) ^ 2 := by nlinarith
  have hG2 : g ≤ (1 + g) ^ 2 := by nlinarith
  have hG3 : g ^ 2 ≤ (1 + g) ^ 2 := pow_le_pow_left₀ hg (by linarith) 2
  have hA : 0 ≤ (1 + x) ^ 2 := by positivity
  have hB : 0 ≤ 1 + t ^ 2 := by positivity
  have hC : 0 ≤ (1 + g) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc l * t ^ 2 * g ^ 2 ≤ l * (1 + t ^ 2) * (1 + g) ^ 2 := by gcongr
      _ = 1 * (l * (1 + t ^ 2) * (1 + g) ^ 2) := by ring
      _ ≤ 32 * (1 + x) ^ 2 * (l * (1 + t ^ 2) * (1 + g) ^ 2) := by
          gcongr
          linarith
      _ = _ := by ring
  · calc 2 * (1 + x) * t ^ 2 * l * g ≤ 2 * (1 + x) ^ 2 * (1 + t ^ 2) * l * (1 + g) ^ 2 := by
          gcongr
    _ ≤ 32 * (1 + x) ^ 2 * (1 + t ^ 2) * l * (1 + g) ^ 2 := by gcongr; norm_num
    _ = _ := by ring
  · calc 16 * (1 + x) * l * g ≤ 16 * (1 + x) ^ 2 * l * (1 + g) ^ 2 := by gcongr
      _ = 16 * (1 + x) ^ 2 * l * 1 * (1 + g) ^ 2 := by ring
      _ ≤ 32 * (1 + x) ^ 2 * l * (1 + t ^ 2) * (1 + g) ^ 2 := by gcongr; norm_num
  · calc 32 * (1 + x) ^ 2 * l = 32 * (1 + x) ^ 2 * l * 1 * 1 := by ring
      _ ≤ _ := by gcongr

end Const

/-! ### The Landau projection between weighted norms -/

section Landau

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ} {o : List ι}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {a : ℝ}

/-- **The scale bounds of `G'`, with one constant**: `C_G = greenScaleConst` dominates the six
bounds of `multiscaleOperatorOn_scale_bounds`. -/
theorem multiscaleOperatorOn_scale_bounds_le (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a)
    {γ : ℝ} (hγ : 0 < γ) {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n))
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (hθ1 : Real.log L / (ϱ - 1) ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ (Real.log L / (ϱ - 1)) ≤ 1 / 4) :
    (∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2 / layerScale L k Ω x.1.1 ^ 4 ≤
        greenScaleConst (Fintype.card ι) (Fintype.card κ) L a γ ϱ * ∑ x, ‖f x‖ ^ 2) ∧
    (∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f)) b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        greenScaleConst (Fintype.card ι) (Fintype.card κ) L a γ ϱ * ∑ x, ‖f x‖ ^ 2) ∧
    (∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)) x‖ ^ 2 /
            layerScale L k Ω x.1.1 ^ 4 ≤
        greenScaleConst (Fintype.card ι) (Fintype.card κ) L a γ ϱ *
          ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) ∧
    (∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
            (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h))) b‖ ^ 2 /
              layerScale L k Ω b.1.1 ^ 2 ≤
        greenScaleConst (Fintype.card ι) (Fintype.card κ) L a γ ϱ *
          ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) ∧
    (∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2 ≤
        greenScaleConst (Fintype.card ι) (Fintype.card κ) L a γ ϱ *
          ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2) ∧
    (∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ b, layerScale L k Ω b.1.1 ^ 2 * ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f)) b‖ ^ 2 ≤
        greenScaleConst (Fintype.card ι) (Fintype.card κ) L a γ ϱ *
          ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    multiscaleOperatorOn_scale_bounds hgeom ha hγ hQ S hϱ hsep hθ1 hs
  have hL2 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  have hx : 0 ≤ 16 * (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) ^ 2 *
      (Real.log L / (ϱ - 1)) ^ 2 / γ := by positivity
  obtain ⟨c1, c2, c3, c4⟩ := scaleConst_bounds (t := (1 - multiscaleError (Fintype.card ι)
    (Fintype.card κ) a γ (Real.log L / (ϱ - 1)))⁻¹) hx (inv_nonneg.2 hγ.le) hL2
  have k1 : (L : ℝ) ^ 2 * (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ
      (Real.log L / (ϱ - 1)))⁻¹ ^ 2 / γ ^ 2 ≤
      greenScaleConst (Fintype.card ι) (Fintype.card κ) L a γ ϱ := by
    rw [greenScaleConst, div_eq_mul_inv, ← inv_pow]
    exact c1
  have k2 : 2 * (1 + 16 * (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) ^ 2 *
      (Real.log L / (ϱ - 1)) ^ 2 / γ) * (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ
      (Real.log L / (ϱ - 1)))⁻¹ ^ 2 * (L : ℝ) ^ 2 / γ ≤
      greenScaleConst (Fintype.card ι) (Fintype.card κ) L a γ ϱ := by
    rw [greenScaleConst, div_eq_mul_inv]
    exact c2
  have k3 : 16 * (1 + 16 * (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) ^ 2 *
      (Real.log L / (ϱ - 1)) ^ 2 / γ) * (L : ℝ) ^ 2 / γ ≤
      greenScaleConst (Fintype.card ι) (Fintype.card κ) L a γ ϱ := by
    rw [greenScaleConst, div_eq_mul_inv]
    exact c3
  have k4 : 32 * (1 + 16 * (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) ^ 2 *
      (Real.log L / (ϱ - 1)) ^ 2 / γ) ^ 2 * (L : ℝ) ^ 2 ≤
      greenScaleConst (Fintype.card ι) (Fintype.card κ) L a γ ϱ := by
    rw [greenScaleConst]
    exact c4
  refine ⟨fun f ↦ (h1 f).trans ?_, fun f ↦ (h2 f).trans ?_, fun h ↦ (h3 h).trans ?_,
    fun h ↦ (h4 h).trans ?_, fun f ↦ (h5 f).trans ?_, fun f ↦ (h6 f).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right k1 (sum_nonneg fun _ _ ↦ by positivity)
  · exact mul_le_mul_of_nonneg_right k2 (sum_nonneg fun _ _ ↦ by positivity)
  · refine mul_le_mul_of_nonneg_right k3 (sum_nonneg fun b _ ↦ ?_)
    have := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le b.1.1
    positivity
  · refine mul_le_mul_of_nonneg_right k4 (sum_nonneg fun b _ ↦ ?_)
    have := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le b.1.1
    positivity
  · refine mul_le_mul_of_nonneg_right k1 (sum_nonneg fun x _ ↦ ?_)
    have := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x.1.1
    positivity
  · refine mul_le_mul_of_nonneg_right k2 (sum_nonneg fun x _ ↦ ?_)
    have := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x.1.1
    positivity

/-- `‖a - b‖² ≤ 2 ‖a‖² + 2 ‖b‖²` in a weighted sum of squares. -/
theorem sum_norm_sub_sq_div_le {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (a b : I → ℂ) :
    ∑ i, ‖(a - b) i‖ ^ 2 / w i ≤ 2 * ∑ i, ‖a i‖ ^ 2 / w i + 2 * ∑ i, ‖b i‖ ^ 2 / w i := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have hwi := hw i
  have h := norm_sub_le (a i) (b i)
  have h0 := norm_nonneg ((a - b) i)
  rw [Pi.sub_apply] at h0 ⊢
  have h1 : ‖a i - b i‖ ^ 2 ≤ 2 * ‖a i‖ ^ 2 + 2 * ‖b i‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a i‖ - ‖b i‖), norm_nonneg (a i), norm_nonneg (b i)]
  calc ‖a i - b i‖ ^ 2 / w i ≤ (2 * ‖a i‖ ^ 2 + 2 * ‖b i‖ ^ 2) / w i := by gcongr
    _ = _ := by ring

/-- **The Landau projection between norms weighted by the scale**: from the six scale bounds of
`G'` with one constant `C_G` (`multiscaleOperatorOn_scale_bounds_le`), the spread of the adjoint
averaging and a weighted bound `∑ ℓ^{d+4} ‖K⁻¹ f‖² ≤ C_K ∑ ‖f‖² / ℓ^{d+4}` of the coarse
inverse, with `C = 2 C_G + 2 C_G³ m⁴ C_K`:

  `∑ ‖D G' R D* h‖² / ℓ² ≤ C ∑ ‖h‖² / ℓ²`,  `∑ ‖G' R D* h‖² / ℓ⁴ ≤ C ∑ ‖h‖² / ℓ²`. -/
theorem landauProjection_scale_bounds (hgeom : IsMultiscaleGeometry L k Ω)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (S : Finset (ι → ZMod n)) {CG CK : ℝ} (hCG : 0 ≤ CG) (hCK : 0 ≤ CK)
    (hG2 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f)) b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        CG * ∑ x, ‖f x‖ ^ 2)
    (hG1 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2 / layerScale L k Ω x.1.1 ^ 4 ≤
        CG * ∑ x, ‖f x‖ ^ 2)
    (hG3 : ∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)) x‖ ^ 2 /
            layerScale L k Ω x.1.1 ^ 4 ≤ CG * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2)
    (hG4 : ∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
            (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h))) b‖ ^ 2 /
              layerScale L k Ω b.1.1 ^ 2 ≤ CG * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2)
    (hG5 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2 ≤
        CG * ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2)
    (hG6 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ b, layerScale L k Ω b.1.1 ^ 2 * ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f)) b‖ ^ 2 ≤
        CG * ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2)
    (hK : ∀ f : CornerIndex L k Ω S κ → ℂ,
      ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
          ‖((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ f) i‖ ^ 2 ≤
        CK * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4))
    (h : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ (multiscaleLandauProjection S L k Ω U Q a *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)))) b‖ ^ 2 /
            layerScale L k Ω b.1.1 ^ 2 ≤
      (2 * CG + 2 * CG ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CK) *
        ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ∧
    ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ (multiscaleLandauProjection S L k Ω U Q a *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h))) x‖ ^ 2 /
          layerScale L k Ω x.1.1 ^ 4 ≤
      (2 * CG + 2 * CG ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CK) *
        ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
  have hL0 : 0 < L := hgeom.one_le
  have hℓ : ∀ x, 0 < layerScale L k Ω x := fun x ↦ layerScale_pos hL0 x
  set m := (Fintype.card κ : ℝ)
  set G := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
  set Dm := (torusDiffMatrix U).submatrix id
    (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
  set P := averageOn S L k Ω Q
  set K := cornerGreenSq S L k Ω U Q a
  have hGh : Gᴴ = G := (isHermitian_multiscaleOperatorOn (U := U) (Q := Q) (a := a) (L := L)
    (k := k) (Ω := Ω) S).inv.eq
  set w := Dmᴴ *ᵥ h
  set u := P *ᵥ (G *ᵥ w)
  set v := K⁻¹ *ᵥ u
  set y := Pᴴ *ᵥ v
  set z := G *ᵥ y
  have hRw : multiscaleLandauProjection S L k Ω U Q a *ᵥ w = w - z := by
    rw [multiscaleLandauProjection, sub_mulVec, one_mulVec]
    simp only [← mulVec_mulVec]
    rfl
  set H := ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2
  have hH : 0 ≤ H := sum_nonneg fun b _ ↦ by have := hℓ b.1.1; positivity
  -- the coarse field `u` by duality
  set A := Dm * G * Pᴴ
  have hu : u = Aᴴ *ᵥ h := by
    simp only [u, w, A, conjTranspose_mul, conjTranspose_conjTranspose, hGh, ← mulVec_mulVec]
  have hA : ∀ ζ : CornerIndex L k Ω S κ → ℂ,
      ∑ b, layerScale L k Ω b.1.1 ^ 2 * ‖(A *ᵥ ζ) b‖ ^ 2 ≤
        CG * m ^ 2 * ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) * ‖ζ i‖ ^ 2 :=
    fun ζ ↦ by
      have e : A *ᵥ ζ = Dm *ᵥ (G *ᵥ (Pᴴ *ᵥ ζ)) := by simp only [A, ← mulVec_mulVec]
      rw [e]
      refine (hG6 _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (sum_mul_norm_averageOn_conjTranspose_mulVec_sq_le hgeom hsupp hent S 4 ζ) hCG
  have hU1 : ∑ i, ‖u i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) ≤
      CG * m ^ 2 * H := by
    rw [hu]
    exact Matrix.sum_norm_conjTranspose_mulVec_sq_div_le (fun b ↦ by have := hℓ b.1.1; positivity)
      (fun i ↦ by have := hℓ i.1.1; positivity) (by positivity) hA h
  -- the chain `u ↦ v ↦ y ↦ z`
  have hV : ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) * ‖v i‖ ^ 2 ≤
      CK * (CG * m ^ 2 * H) := (hK u).trans (mul_le_mul_of_nonneg_left hU1 hCK)
  have hY : ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖y x‖ ^ 2 ≤ m ^ 2 * (CK * (CG * m ^ 2 * H)) :=
    (sum_mul_norm_averageOn_conjTranspose_mulVec_sq_le hgeom hsupp hent S 4 v).trans
      (mul_le_mul_of_nonneg_left hV (by positivity))
  have hZ : ∑ x, ‖z x‖ ^ 2 ≤ CG * (m ^ 2 * (CK * (CG * m ^ 2 * H))) :=
    (hG5 y).trans (mul_le_mul_of_nonneg_left hY hCG)
  have hfin : CG * (CG * (m ^ 2 * (CK * (CG * m ^ 2 * H)))) = CG ^ 3 * m ^ 4 * CK * H := by
    ring
  have hw2 : ∀ b : ((ι → ZMod n) × ι) × κ, 0 < layerScale L k Ω b.1.1 ^ 2 := fun b ↦ by
    have := hℓ b.1.1; positivity
  have hw4 : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, 0 < layerScale L k Ω x.1.1 ^ 4 :=
    fun x ↦ by have := hℓ x.1.1; positivity
  constructor
  · have e : Dm *ᵥ (G *ᵥ (multiscaleLandauProjection S L k Ω U Q a *ᵥ w)) =
        Dm *ᵥ (G *ᵥ w) - Dm *ᵥ (G *ᵥ z) := by rw [hRw, mulVec_sub, mulVec_sub]
    rw [e]
    refine (sum_norm_sub_sq_div_le _ hw2 _ _).trans ?_
    have t1 := hG4 h
    have t2 := (hG2 z).trans (mul_le_mul_of_nonneg_left hZ hCG)
    rw [hfin] at t2
    nlinarith
  · have e : G *ᵥ (multiscaleLandauProjection S L k Ω U Q a *ᵥ w) = G *ᵥ w - G *ᵥ z := by
      rw [hRw, mulVec_sub]
    rw [e]
    refine (sum_norm_sub_sq_div_le _ hw4 _ _).trans ?_
    have t1 := hG3 h
    have t2 := (hG1 z).trans (mul_le_mul_of_nonneg_left hZ hCG)
    rw [hfin] at t2
    nlinarith

end Landau

/-! ### The coarse inverse between weighted norms -/

section Coarse

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [LinearOrder ι]

variable (ι κ) in
/-- **`(Q' G'² Q'*)⁻¹` between norms weighted by the scale** (Theorem 3.2 of T. Bałaban,
CMP 99 (1985), 389, in `L²`, without a separation of the supports): there are `C_K ≥ 0` and a
separation `ϱ > 1` such that for every volume, domains separated by `ϱ`, `S` containing the cells
of its corners and field with plaquettes on every cell within `ε₀ ℓ(c)^{-2}` of `1`,
`∑ ℓ^{d+4} ‖K⁻¹ f‖² ≤ C_K ∑ ‖f‖² / ℓ^{d+4}`. -/
theorem exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le [Nonempty ι] [Nonempty κ] {L : ℕ}
    (hL : 1 ≤ L) {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a) :
    ∃ CK ϱ : ℝ, 0 ≤ CK ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (o : List ι), IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (S : Finset (ι → ZMod n)), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      ∀ f : CornerIndex L k Ω S κ → ℂ,
        ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
            ‖((cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *ᵥ f) i‖ ^ 2 ≤
          CK * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) := by
  obtain ⟨ε, ϱ, ε', η, ε'', η'', -, hw, hY, h⟩ :=
    exists_norm_star_dotProduct_inv_cornerGreenSq_mulVec_le (ι := ι) (κ := κ) hL ha hε₀ hsmall
  set Y := cornerSqLowerInv (Fintype.card ι) (Fintype.card κ) L ε₀ a
    (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε ϱ ε' η
  set E := cornerSqInvError (Fintype.card ι) (Fintype.card κ) L ε₀ a
    (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε ϱ ε' η ε'' η''
  have hE : E < 1 := hw.sqInvError_lt
  have hC : 0 ≤ (1 - E)⁻¹ := inv_nonneg.2 (by linarith)
  refine ⟨((1 - E)⁻¹ * Y) ^ 2, ϱ, by positivity, hw.one_lt,
    fun n _ k Ω U o hgeom ho ho' hU hsep S hS f ↦ ?_⟩
  have hL0 : 0 < L := hgeom.one_le
  set w : CornerIndex L k Ω S κ → ℝ := fun i ↦
    Y⁻¹ * Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2
  have hsq : ∀ i : CornerIndex L k Ω S κ, Real.sqrt (layerScale L k Ω i.1.1 ^
      (Fintype.card ι + 4)) ^ 2 = layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) := fun i ↦
    Real.sq_sqrt (by have := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1; positivity)
  have hw0 : ∀ i, 0 < w i := fun i ↦ by
    simp only [w, hsq]
    have := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1
    positivity
  have hpair : ∀ f g : CornerIndex L k Ω S κ → ℂ,
      ‖star g ⬝ᵥ ((cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *ᵥ f)‖ ≤
        (1 - E)⁻¹ * (Real.sqrt (∑ i, ‖g i‖ ^ 2 / w i) * Real.sqrt (∑ i, ‖f i‖ ^ 2 / w i)) :=
    fun f g ↦ by
      have h1 := h n k Ω U o hgeom ho ho' hU hsep S hS univ univ_nonempty f g 0
        (fun i _ ↦ mem_univ _) (fun i _ ↦ mul_nonneg hw.rate''_nonneg (infLayerDist_nonneg _ _))
      rw [neg_zero, Real.exp_zero, mul_one] at h1
      exact h1
  have h2 := Matrix.sum_mul_norm_mulVec_sq_le_of_pairing hw0 hpair f
  simp only [w, hsq] at h2
  have e1 : ∑ i, Y⁻¹ * layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
      ‖((cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *ᵥ f) i‖ ^ 2 =
      Y⁻¹ * ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
        ‖((cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *ᵥ f) i‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have e2 : ∑ i, ‖f i‖ ^ 2 / (Y⁻¹ * layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) =
      Y * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1
    field_simp
  rw [e1, e2] at h2
  have hYi : 0 < Y⁻¹ := inv_pos.2 hY
  rw [← mul_le_mul_iff_of_pos_left hYi]
  calc Y⁻¹ * ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
        ‖((cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *ᵥ f) i‖ ^ 2
      ≤ (1 - E)⁻¹ ^ 2 * (Y * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) :=
        h2
    _ = _ := by field_simp

end Coarse

end LatticeGauge.Multiscale

namespace LatticeGauge.Multiscale

section Inhomogeneous

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
  (S : Finset (ι → ZMod n))
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- The Landau projection annihilates the columns `G′ Q′*`, by the Gram projection
identity of Bałaban, CMP 99 (1985), p. 389, (3.25). -/
theorem multiscaleLandauProjection_mul_inv_multiscaleOperatorOn_mul_conjTranspose
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a)) :
    multiscaleLandauProjection S L k Ω U Q a *
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ = 0 := by
  have hG := (isHermitian_multiscaleOperatorOn (U := U) (Q := Q) (a := a)
    (L := L) (k := k) (Ω := Ω) S).inv
  have hGram : ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ)ᴴ *
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ) =
        cornerGreenSq S L k Ω U Q a := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hG.eq, cornerGreenSq]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc, multiscaleLandauProjection_eq, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_inv_mul_conjTranspose_mul_self (hGram.symm ▸ hK), sub_self]

/-- The Laplacian of the coarse-data right inverse is `G′ Q′* K⁻¹ - Q′* V`, with
`V = cornerWeight`. This is the identity used with Bałaban, CMP 99 (1985), p. 75, (1.91)–(1.98).
The averaging and the coarse datum use sum normalisation. -/
theorem laplacianOn_mul_multiscaleLandauMinimizer
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a)) :
    laplacianOn S U * multiscaleLandauMinimizer S L k Ω U Q a =
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
        (cornerGreenSq S L k Ω U Q a)⁻¹ -
      (averageOn S L k Ω Q)ᴴ * cornerWeight S L k Ω a := by
  have hdec := multiscaleOperatorOn_eq_add (U := U) (a := a) hgeom hsupp S hS
  have hΔ : laplacianOn S U = multiscaleOperatorOn S L k Ω U Q a -
      (averageOn S L k Ω Q)ᴴ * cornerWeight S L k Ω a * averageOn S L k Ω Q := by
    rw [hdec, add_sub_cancel_right]
  have hMH : multiscaleOperatorOn S L k Ω U Q a *
      multiscaleLandauMinimizer S L k Ω U Q a =
        (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
          (cornerGreenSq S L k Ω U Q a)⁻¹ := by
    rw [multiscaleLandauMinimizer]
    simp only [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hB), Matrix.one_mul]
  rw [hΔ, Matrix.sub_mul, hMH]
  congr 1
  rw [Matrix.mul_assoc, averageOn_mul_multiscaleLandauMinimizer S hK, Matrix.mul_one]

/-- The projected Laplacian of the coarse-data right inverse is `-R Q′* V`.
This is the inhomogeneous correction accompanying Bałaban, CMP 99 (1985), p. 75, (1.91)–(1.98). -/
theorem multiscaleLandauProjection_mul_laplacianOn_mul_multiscaleLandauMinimizer
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a)) :
    multiscaleLandauProjection S L k Ω U Q a * laplacianOn S U *
        multiscaleLandauMinimizer S L k Ω U Q a =
      -(multiscaleLandauProjection S L k Ω U Q a * (averageOn S L k Ω Q)ᴴ *
        cornerWeight S L k Ω a) := by
  rw [Matrix.mul_assoc, laplacianOn_mul_multiscaleLandauMinimizer S hgeom hsupp hS hB hK,
    Matrix.mul_sub]
  simp only [← Matrix.mul_assoc,
    multiscaleLandauProjection_mul_inv_multiscaleOperatorOn_mul_conjTranspose S hK,
    Matrix.zero_mul, zero_sub]

/-- The inhomogeneous system has the exact solution
`λ = G′ f + H′ r + G′ R Q′* V r`, for `R f = f`. Here `r` is sum-normalised
coarse data and `V = cornerWeight`; this is the linear system accompanying Bałaban,
CMP 99 (1985), p. 75, (1.91)–(1.98). No inverse of the Laplacian on all gauge functions is used. -/
theorem multiscaleLandauSystem_eq_iff
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a))
    (f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ)
    (hf : multiscaleLandauProjection S L k Ω U Q a *ᵥ f = f)
    (r : CornerIndex L k Ω S κ → ℂ)
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ) :
    (multiscaleLandauProjection S L k Ω U Q a *ᵥ (laplacianOn S U *ᵥ l) = f ∧
      averageOn S L k Ω Q *ᵥ l = r) ↔
    l = (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f +
      multiscaleLandauMinimizer S L k Ω U Q a *ᵥ r +
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
        (multiscaleLandauProjection S L k Ω U Q a *ᵥ
          ((averageOn S L k Ω Q)ᴴ *ᵥ (cornerWeight S L k Ω a *ᵥ r))) := by
  let G := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
  let P := multiscaleLandauProjection S L k Ω U Q a
  let D := laplacianOn S U
  let E := averageOn S L k Ω Q
  let H := multiscaleLandauMinimizer S L k Ω U Q a
  let V := cornerWeight (κ := κ) S L k Ω a
  have hEH : E * H = 1 := averageOn_mul_multiscaleLandauMinimizer S hK
  have hPDH : P * D * H = -(P * Eᴴ * V) :=
    multiscaleLandauProjection_mul_laplacianOn_mul_multiscaleLandauMinimizer S
      hgeom hsupp hS hB hK
  have hPP : P * P = P := (isStarProjection_multiscaleLandauProjection S hK).isIdempotentElem
  have hon (g : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ) (hg : P *ᵥ g = g) :
      E *ᵥ (G *ᵥ g) = 0 ∧ D *ᵥ (G *ᵥ g) = g := by
    obtain ⟨u, hEu, hDu⟩ :=
      (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp S hS hB hK g).1 hg
    have hu : u = G *ᵥ g := by
      apply eq_inv_multiscaleOperatorOn_mulVec hgeom hsupp S hS hB hEu
      rw [mulVec_mulVec, ← laplacianOn_eq_conjTranspose_mul]
      exact hDu
    exact ⟨by rw [← hu]; exact hEu, by rw [← hu]; exact hDu⟩
  let T := Eᴴ *ᵥ (V *ᵥ r)
  let g := f + P *ᵥ T
  have hg : P *ᵥ g = g := by
    dsimp only [g]
    rw [mulVec_add, hf, mulVec_mulVec, hPP]
  obtain ⟨hEg, hDg⟩ := hon g hg
  have hPDHr : P *ᵥ (D *ᵥ (H *ᵥ r)) = -(P *ᵥ T) := by
    rw [mulVec_mulVec, mulVec_mulVec, hPDH, neg_mulVec]
    simp only [← mulVec_mulVec, T]
  have hform : G *ᵥ f + H *ᵥ r + G *ᵥ (P *ᵥ (Eᴴ *ᵥ (V *ᵥ r))) =
      H *ᵥ r + G *ᵥ g := by
    dsimp only [g, T]
    rw [mulVec_add]
    abel
  constructor
  · intro hl
    let u := l - H *ᵥ r
    have hEu : E *ᵥ u = 0 := by
      dsimp only [u]
      rw [mulVec_sub, hl.2, mulVec_mulVec, hEH, one_mulVec, sub_self]
    have hfix : P *ᵥ (D *ᵥ u) = D *ᵥ u :=
      (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp S hS hB hK (D *ᵥ u)).2
        ⟨u, hEu, rfl⟩
    have hDu : D *ᵥ u = g := by
      rw [← hfix]
      dsimp only [u]
      rw [mulVec_sub, mulVec_sub, hl.1, hPDHr]
      dsimp only [g]
      abel
    have hu : u = G *ᵥ g := by
      apply eq_inv_multiscaleOperatorOn_mulVec hgeom hsupp S hS hB hEu
      rw [mulVec_mulVec, ← laplacianOn_eq_conjTranspose_mul]
      exact hDu
    have hl' : l = H *ᵥ r + G *ᵥ g := by
      change l - H *ᵥ r = G *ᵥ g at hu
      exact ((sub_eq_iff_eq_add).1 hu).trans (add_comm _ _)
    exact hl'.trans hform.symm
  · intro hl
    have hl' : l = H *ᵥ r + G *ᵥ g := hl.trans hform
    rw [hl']
    constructor
    · rw [mulVec_add, mulVec_add, hPDHr, hDg, hg]
      dsimp only [g]
      abel
    · rw [mulVec_add, mulVec_mulVec, hEH, one_mulVec, hEg, add_zero]

/-- The projected Laplace equation and arbitrary prescribed coarse data have exactly
one solution when the source lies in the range of the Landau projection. The solution
is the formula in `multiscaleLandauSystem_eq_iff`, with the conventions of Bałaban,
CMP 99 (1985), p. 75, (1.91)–(1.98). -/
theorem existsUnique_multiscaleLandauSystem
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a))
    (f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ)
    (hf : multiscaleLandauProjection S L k Ω U Q a *ᵥ f = f)
    (r : CornerIndex L k Ω S κ → ℂ) :
    ∃! l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      multiscaleLandauProjection S L k Ω U Q a *ᵥ (laplacianOn S U *ᵥ l) = f ∧
        averageOn S L k Ω Q *ᵥ l = r := by
  refine ⟨(multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f +
    multiscaleLandauMinimizer S L k Ω U Q a *ᵥ r +
    (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
      (multiscaleLandauProjection S L k Ω U Q a *ᵥ
        ((averageOn S L k Ω Q)ᴴ *ᵥ (cornerWeight S L k Ω a *ᵥ r))), ?_, ?_⟩
  · exact (multiscaleLandauSystem_eq_iff S hgeom hsupp hS hB hK f hf r _).2 rfl
  · intro l hl
    exact (multiscaleLandauSystem_eq_iff S hgeom hsupp hS hB hK f hf r l).1 hl

end Inhomogeneous

end LatticeGauge.Multiscale

namespace LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.multiscaleLandauProjection_mul_inv_multiscaleOperatorOn_mul_conjTranspose'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms multiscaleLandauProjection_mul_inv_multiscaleOperatorOn_mul_conjTranspose

/-- info:
'LatticeGauge.Multiscale.laplacianOn_mul_multiscaleLandauMinimizer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms laplacianOn_mul_multiscaleLandauMinimizer

/-- info:
'LatticeGauge.Multiscale.multiscaleLandauProjection_mul_laplacianOn_mul_multiscaleLandauMinimizer'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms multiscaleLandauProjection_mul_laplacianOn_mul_multiscaleLandauMinimizer

/-- info:
'LatticeGauge.Multiscale.multiscaleLandauSystem_eq_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms multiscaleLandauSystem_eq_iff

/-- info:
'LatticeGauge.Multiscale.existsUnique_multiscaleLandauSystem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_multiscaleLandauSystem

end LatticeGauge.Multiscale
