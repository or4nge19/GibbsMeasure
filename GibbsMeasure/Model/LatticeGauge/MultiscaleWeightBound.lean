/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleWeight

/-!
# Powers of the scale across the multiscale Green function

For the multiscale covariant operator with Dirichlet conditions outside `S`
(`multiscaleOperatorOn`), its inverse `G'`, the covariant difference `D` of the fields supported
in `S` (`(torusDiffMatrix U).submatrix id Subtype.val`) and every weight `w` that is `ε`-Lipschitz
in the layer distance, with conjugation cost `s = multiscaleError … ε ≤ 1/4`
(`multiscaleOperatorOn_exp_bounds`):

* `∑ γ ℓ⁻² ‖e^w G' f‖² ≤ (1 - s)⁻² ∑ ℓ² ‖e^w f‖² / γ`;
* `‖e^w D G' f‖² ≤ 2 (1 + η²) (1 - s)⁻² ∑ ℓ² ‖e^w f‖² / γ`;
* `∑ γ ℓ⁻² ‖e^w G' Dᴴ h‖² ≤ 16 (1 + η²) ‖e^w h‖²`, `‖e^w D G' Dᴴ h‖² ≤ 32 (1 + η²)² ‖e^w h‖²`,

`η² = 16 d m² ε² / γ`. With `w = ∓ψ`, `ψ` the scale as a Lipschitz weight (`logScaleWeight`,
`ℓ⁻¹ ≤ e^{-ψ} ≤ L ℓ⁻¹`), these move one power of the scale across `G'`
(`multiscaleOperatorOn_scale_bounds`):

* `∑ ℓ⁻⁴ ‖G' f‖² ≤ C ∑ ‖f‖²`, `∑ ℓ⁻² ‖D G' f‖² ≤ C ∑ ‖f‖²`,
* `∑ ℓ⁻⁴ ‖G' Dᴴ h‖² ≤ C ∑ ℓ⁻² ‖h‖²`, `∑ ℓ⁻² ‖D G' Dᴴ h‖² ≤ C ∑ ℓ⁻² ‖h‖²`,
* `∑ ‖G' f‖² ≤ C ∑ ℓ⁴ ‖f‖²`, `∑ ℓ² ‖D G' f‖² ≤ C ∑ ℓ⁴ ‖f‖²`,

uniformly in the volume, the depth, the domains, `S` and the field, the constants depending on
`d`, the number of colours, `L`, `a`, `γ` and the rate of the separation.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

section Bounds

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

omit [NeZero n] in
/-- `‖(diagonal (exp w) v) x‖ = exp (w x) ‖v x‖`. -/
theorem norm_diagonal_exp_mulVec {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ)
    (v : I → ℂ) (x : I) :
    ‖(diagonal (fun x ↦ (Real.exp (w x) : ℂ)) *ᵥ v) x‖ = Real.exp (w x) * ‖v x‖ := by
  rw [mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **The Dirichlet Green function between weighted norms**, for a weight `ε`-Lipschitz in the
layer distance with conjugation cost `s ≤ 1/4`. -/
theorem multiscaleOperatorOn_exp_bounds (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a)
    {γ : ℝ} (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n))
    {w : (ι → ZMod n) → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : ∀ x y, |w x - w y| ≤ ε * layerDist 𝕋 (L : ℝ) k Ω x y)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε ≤ 1 / 4) :
    (∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 *
          ‖(diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (Real.exp (w x.1.1) : ℂ)) *ᵥ
            ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f)) x‖ ^ 2 ≤
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ ^ 2 *
          ∑ x, ‖(diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
            (Real.exp (w x.1.1) : ℂ)) *ᵥ f) x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)) ∧
    (∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ b, ‖(diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (w b.1.1) : ℂ)) *ᵥ
          ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
            ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f))) b‖ ^ 2 ≤
        2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ) *
          ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ ^ 2 *
            ∑ x, ‖(diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
              (Real.exp (w x.1.1) : ℂ)) *ᵥ f) x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2))) ∧
    (∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 *
          ‖(diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (Real.exp (w x.1.1) : ℂ)) *ᵥ
            ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
              (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h))) x‖ ^ 2 ≤
        16 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ) *
          ∑ b, ‖(diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (w b.1.1) : ℂ)) *ᵥ h) b‖ ^
            2 ∧
      ∑ b, ‖(diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (w b.1.1) : ℂ)) *ᵥ
          ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
            ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
              (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)))) b‖ ^ 2 ≤
        32 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ) ^ 2 *
          ∑ b, ‖(diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (w b.1.1) : ℂ)) *ᵥ h) b‖ ^
            2) := by
  have hgeom' := hgeom
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom'
  obtain ⟨hQsupp, hQent, hcell⟩ := hQ
  have hL0 : 0 < L := hL
  have he : Function.Injective
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) :=
    Subtype.val_injective
  have hΓ : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, 0 < γ / layerScale L k Ω x.1.1 ^ 2 :=
    fun x ↦ by
      have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1.1
      positivity
  have hA := Matrix.sum_mul_norm_sq_le_re_submatrix he
    (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec (U := U) hL0 hΩ hblock ha
      hcell)
  have hDm := Matrix.sum_norm_submatrix_mulVec_sq_le he
    (A := multiscaleOperator L k Ω U Q a) fun v ↦ sum_norm_torusDiffMatrix_mulVec_sq_le ha v
  have hconj := Matrix.re_submatrix_exp_conj he
    (re_dotProduct_multiscaleOperator_exp_conj_of_lipschitz (U := U) hgeom ha hQsupp hQent hγ
      hε hw)
  have hs1 : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1 := by linarith
  have hs0 := multiscaleError_nonneg (d := Fintype.card ι) (m := Fintype.card κ) ha hγ (ε := ε)
  -- the commutators
  set η2 := 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ
  have hη2 : 0 ≤ η2 := by positivity
  have hcomm₀ : ∀ {w' : (ι → ZMod n) → ℝ},
      (∀ x y, |w' x - w' y| ≤ ε * layerDist 𝕋 (L : ℝ) k Ω x y) →
      ∀ v : (ι → ZMod n) × κ → ℂ, ∑ b, ‖((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (w' b.1.1) : ℂ)) * torusDiffMatrix U *
        diagonal (fun x : (ι → ZMod n) × κ ↦ (Real.exp (-w' x.1) : ℂ)) - torusDiffMatrix U) *ᵥ v)
          b‖ ^ 2 ≤ Real.sqrt η2 ^ 2 * ∑ x, γ / layerScale L k Ω x.1 ^ 2 * ‖v x‖ ^ 2 :=
    fun {w'} hw' v ↦ by
      obtain ⟨hbond, -⟩ := weight_bounds_of_lipschitz hgeom hε hw'
      rw [Real.sq_sqrt hη2]
      refine (sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le (U := U) hL hε hε1 hbond v).trans
        (le_of_eq ?_)
      simp only [η2, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      field_simp
  have hwneg : ∀ x y, |-w x - -w y| ≤ ε * layerDist 𝕋 (L : ℝ) k Ω x y := fun x y ↦ by
    rw [show -w x - -w y = -(w x - w y) by ring, abs_neg]
    exact hw x y
  have hcomm := Matrix.sum_norm_submatrix_exp_conj_sub_mulVec_sq_le he (hcomm₀ hw)
  have hcomm' := Matrix.sum_norm_submatrix_exp_conj_sub_mulVec_sq_le he (hcomm₀ hwneg)
  simp only [neg_neg] at hcomm'
  refine ⟨fun f ↦ ?_, fun f ↦ ?_, fun h ↦ ?_⟩
  · exact Matrix.sum_mul_norm_exp_inv_mulVec_sq_le hΓ hA hs1 hconj f
  · have := Matrix.sum_norm_exp_mulVec_inv_mulVec_sq_le hΓ hA hDm hs0 hs1 hconj hcomm f
    rwa [Real.sq_sqrt hη2] at this
  · have := Matrix.sum_norm_exp_inv_conjTranspose_sq_le hΓ hA hDm hs (Real.sqrt_nonneg _) hconj
      hcomm hcomm' h
    rwa [Real.sq_sqrt hη2] at this

/-- **One power of the scale across the Dirichlet Green function**: under the separation `ϱ` of
the domains, with `θ = log L / (ϱ - 1) ≤ 1`, `s = multiscaleError … θ ≤ 1/4` and
`η² = 16 d m² θ² / γ`, for every `S`:
`∑ ℓ⁻⁴ ‖G' f‖² ≤ L² (1 - s)⁻² γ⁻² ∑ ‖f‖²`,
`∑ ℓ⁻² ‖D G' f‖² ≤ 2 (1 + η²) (1 - s)⁻² L² γ⁻¹ ∑ ‖f‖²`,
`∑ ℓ⁻⁴ ‖G' Dᴴ h‖² ≤ 16 (1 + η²) L² γ⁻¹ ∑ ℓ⁻² ‖h‖²`,
`∑ ℓ⁻² ‖D G' Dᴴ h‖² ≤ 32 (1 + η²)² L² ∑ ℓ⁻² ‖h‖²`,
`∑ ‖G' f‖² ≤ L² (1 - s)⁻² γ⁻² ∑ ℓ⁴ ‖f‖²` and
`∑ ℓ² ‖D G' f‖² ≤ 2 (1 + η²) (1 - s)⁻² L² γ⁻¹ ∑ ℓ⁴ ‖f‖²`
(the scale of a bond is that of its initial site). -/
theorem multiscaleOperatorOn_scale_bounds (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a)
    {γ : ℝ} (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n))
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (hθ1 : Real.log L / (ϱ - 1) ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ (Real.log L / (ϱ - 1)) ≤ 1 / 4) :
    (∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2 / layerScale L k Ω x.1.1 ^ 4 ≤
        (L : ℝ) ^ 2 * (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ
          (Real.log L / (ϱ - 1)))⁻¹ ^ 2 / γ ^ 2 * ∑ x, ‖f x‖ ^ 2) ∧
    (∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f)) b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * (Real.log L / (ϱ - 1)) ^ 2 / γ) *
          (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ
            (Real.log L / (ϱ - 1)))⁻¹ ^ 2 * (L : ℝ) ^ 2 / γ * ∑ x, ‖f x‖ ^ 2) ∧
    (∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)) x‖ ^ 2 /
            layerScale L k Ω x.1.1 ^ 4 ≤
        16 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * (Real.log L / (ϱ - 1)) ^ 2 / γ) *
          (L : ℝ) ^ 2 / γ * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) ∧
    (∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
            (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h))) b‖ ^ 2 /
              layerScale L k Ω b.1.1 ^ 2 ≤
        32 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * (Real.log L / (ϱ - 1)) ^ 2 / γ) ^ 2 *
          (L : ℝ) ^ 2 * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) ∧
    (∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2 ≤
        (L : ℝ) ^ 2 * (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ
          (Real.log L / (ϱ - 1)))⁻¹ ^ 2 / γ ^ 2 *
            ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2) ∧
    (∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ b, layerScale L k Ω b.1.1 ^ 2 * ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f)) b‖ ^ 2 ≤
        2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * (Real.log L / (ϱ - 1)) ^ 2 / γ) *
          (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ
            (Real.log L / (ϱ - 1)))⁻¹ ^ 2 * (L : ℝ) ^ 2 / γ *
              ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2) := by
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  set θ := Real.log L / (ϱ - 1)
  have hθ : 0 ≤ θ := div_nonneg (Real.log_nonneg hL1) (by linarith)
  set ψ := logScaleWeight L k Ω θ
  have hψ : ∀ x y, |ψ x - ψ y| ≤ θ * layerDist 𝕋 (L : ℝ) k Ω x y :=
    abs_logScaleWeight_sub_le hθ
  have hψneg : ∀ x y, |-ψ x - -ψ y| ≤ θ * layerDist 𝕋 (L : ℝ) k Ω x y := fun x y ↦ by
    rw [show -ψ x - -ψ y = -(ψ x - ψ y) by ring, abs_neg]
    exact hψ x y
  have hbd := inv_layerScale_le_exp_neg_logScaleWeight_and hgeom hϱ hsep
  -- `ℓ⁻¹ ≤ e^{-ψ} ≤ L ℓ⁻¹` and `ℓ / L ≤ e^{ψ} ≤ ℓ`
  have hℓ : ∀ x, 0 < layerScale L k Ω x := fun x ↦ layerScale_pos hL0 x
  have hlo : ∀ x, (layerScale L k Ω x)⁻¹ ≤ Real.exp (-ψ x) := fun x ↦ (hbd x).1
  have hhi : ∀ x, Real.exp (-ψ x) ≤ L * (layerScale L k Ω x)⁻¹ := fun x ↦ (hbd x).2
  have hlo' : ∀ x, layerScale L k Ω x / L ≤ Real.exp (ψ x) := fun x ↦ by
    have h := hhi x
    rw [Real.exp_neg] at h
    have h1 := hℓ x
    have h2 : (0 : ℝ) < L := by linarith
    have he := Real.exp_pos (ψ x)
    have h3 := mul_le_mul_of_nonneg_left h (le_of_lt (mul_pos he h1))
    have e1 : Real.exp (ψ x) * layerScale L k Ω x * (Real.exp (ψ x))⁻¹ = layerScale L k Ω x := by
      field_simp
    have e2 : Real.exp (ψ x) * layerScale L k Ω x * (L * (layerScale L k Ω x)⁻¹) =
        L * Real.exp (ψ x) := by
      field_simp
    rw [e1, e2] at h3
    rw [div_le_iff₀ h2]
    linarith
  have hhi' : ∀ x, Real.exp (ψ x) ≤ layerScale L k Ω x := fun x ↦ by
    have h := hlo x
    rw [Real.exp_neg, inv_le_inv₀ (hℓ x) (Real.exp_pos _)] at h
    exact h
  obtain ⟨hm1, hm2, hm3⟩ := multiscaleOperatorOn_exp_bounds hgeom ha hγ hQ S hθ hθ1 hψneg hs
  obtain ⟨hp1, hp2, -⟩ := multiscaleOperatorOn_exp_bounds hgeom ha hγ hQ S hθ hθ1 hψ hs
  set s := multiscaleError (Fintype.card ι) (Fintype.card κ) a γ θ
  set η2 := 16 * Fintype.card ι * Fintype.card κ ^ 2 * θ ^ 2 / γ
  have hs1 : s < 1 := by linarith
  have hsinv : 0 ≤ (1 - s)⁻¹ := inv_nonneg.2 (by linarith)
  -- pointwise conversions
  have hexpsq_lo : ∀ x, (layerScale L k Ω x ^ 2)⁻¹ ≤ Real.exp (-ψ x) ^ 2 := fun x ↦ by
    rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.2 (hℓ x).le) (hlo x) 2
  have hexpsq_hi : ∀ x, Real.exp (-ψ x) ^ 2 ≤ (L : ℝ) ^ 2 * (layerScale L k Ω x ^ 2)⁻¹ :=
    fun x ↦ by
      rw [← inv_pow, ← mul_pow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (hhi x) 2
  have hexpsq_lo' : ∀ x, layerScale L k Ω x ^ 2 / (L : ℝ) ^ 2 ≤ Real.exp (ψ x) ^ 2 :=
    fun x ↦ by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by have := hℓ x; positivity) (hlo' x) 2
  have hexpsq_hi' : ∀ x, Real.exp (ψ x) ^ 2 ≤ layerScale L k Ω x ^ 2 := fun x ↦
    pow_le_pow_left₀ (Real.exp_pos _).le (hhi' x) 2
  have hLsq : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  simp only [norm_diagonal_exp_mulVec, mul_pow] at hm1 hm2 hm3 hp1 hp2
  refine ⟨fun f ↦ ?_, fun f ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩
  · -- `ℓ⁻⁴ ‖G' f‖²`
    have h1 := hm1 f
    have hL : ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, γ *
        (‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2 / layerScale L k Ω x.1.1 ^ 4) ≤
        ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * (Real.exp (-ψ x.1.1) ^ 2 *
          ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2) := by
      refine sum_le_sum fun x _ ↦ ?_
      have hx := hℓ x.1.1
      have := hexpsq_lo x.1.1
      calc γ * (‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2 /
            layerScale L k Ω x.1.1 ^ 4)
          = γ / layerScale L k Ω x.1.1 ^ 2 * ((layerScale L k Ω x.1.1 ^ 2)⁻¹ *
            ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2) := by
            field_simp
        _ ≤ _ := by gcongr
    have hR : ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, Real.exp (-ψ x.1.1) ^ 2 * ‖f x‖ ^ 2 /
        (γ / layerScale L k Ω x.1.1 ^ 2) ≤ (L : ℝ) ^ 2 / γ * ∑ x, ‖f x‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun x _ ↦ ?_
      have hx := hℓ x.1.1
      have := hexpsq_hi x.1.1
      rw [div_le_iff₀ (by positivity)]
      calc Real.exp (-ψ x.1.1) ^ 2 * ‖f x‖ ^ 2 ≤ (L : ℝ) ^ 2 *
            (layerScale L k Ω x.1.1 ^ 2)⁻¹ * ‖f x‖ ^ 2 := by gcongr
        _ = _ := by field_simp
    have hfin := hL.trans (h1.trans (mul_le_mul_of_nonneg_left hR (by positivity)))
    rw [← mul_sum] at hfin
    rw [← mul_le_mul_iff_of_pos_left hγ]
    calc γ * ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2 /
          layerScale L k Ω x.1.1 ^ 4 ≤ (1 - s)⁻¹ ^ 2 * ((L : ℝ) ^ 2 / γ * ∑ x, ‖f x‖ ^ 2) :=
          hfin
      _ = _ := by field_simp
  · -- `ℓ⁻² ‖D G' f‖²`
    have h1 := hm2 f
    refine le_trans ?_ (h1.trans ?_)
    · refine sum_le_sum fun b _ ↦ ?_
      have hb := hℓ b.1.1
      have := hexpsq_lo b.1.1
      rw [div_eq_inv_mul]
      gcongr
    · have hR : ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, Real.exp (-ψ x.1.1) ^ 2 * ‖f x‖ ^ 2 /
          (γ / layerScale L k Ω x.1.1 ^ 2) ≤ (L : ℝ) ^ 2 / γ * ∑ x, ‖f x‖ ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun x _ ↦ ?_
        have hx := hℓ x.1.1
        have := hexpsq_hi x.1.1
        rw [div_le_iff₀ (by positivity)]
        calc Real.exp (-ψ x.1.1) ^ 2 * ‖f x‖ ^ 2 ≤ (L : ℝ) ^ 2 *
              (layerScale L k Ω x.1.1 ^ 2)⁻¹ * ‖f x‖ ^ 2 := by gcongr
          _ = _ := by field_simp
      calc 2 * (1 + η2) * ((1 - s)⁻¹ ^ 2 * ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S},
            Real.exp (-ψ x.1.1) ^ 2 * ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2))
          ≤ 2 * (1 + η2) * ((1 - s)⁻¹ ^ 2 * ((L : ℝ) ^ 2 / γ * ∑ x, ‖f x‖ ^ 2)) := by
            gcongr
        _ = _ := by ring
  · -- `ℓ⁻⁴ ‖G' Dᴴ h‖²`
    have h1 := (hm3 h).1
    have hL : ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, γ *
        (‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)) x‖ ^ 2 /
            layerScale L k Ω x.1.1 ^ 4) ≤
        ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * (Real.exp (-ψ x.1.1) ^ 2 *
          ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
            (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)) x‖ ^ 2) := by
      refine sum_le_sum fun x _ ↦ ?_
      have hx := hℓ x.1.1
      have := hexpsq_lo x.1.1
      calc γ * (‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
            (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)) x‖ ^ 2 /
              layerScale L k Ω x.1.1 ^ 4)
          = γ / layerScale L k Ω x.1.1 ^ 2 * ((layerScale L k Ω x.1.1 ^ 2)⁻¹ *
            ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
              (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)) x‖ ^ 2) := by
            field_simp
        _ ≤ _ := by gcongr
    have hR : ∑ b : ((ι → ZMod n) × ι) × κ, Real.exp (-ψ b.1.1) ^ 2 * ‖h b‖ ^ 2 ≤
        (L : ℝ) ^ 2 * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun b _ ↦ ?_
      have hb := hℓ b.1.1
      have := hexpsq_hi b.1.1
      calc Real.exp (-ψ b.1.1) ^ 2 * ‖h b‖ ^ 2 ≤ (L : ℝ) ^ 2 *
            (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖h b‖ ^ 2 := by gcongr
        _ = _ := by field_simp
    have hfin := hL.trans (h1.trans (mul_le_mul_of_nonneg_left hR (by positivity)))
    rw [← mul_sum] at hfin
    rw [← mul_le_mul_iff_of_pos_left hγ]
    calc γ * ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)) x‖ ^ 2 /
            layerScale L k Ω x.1.1 ^ 4 ≤ 16 * (1 + η2) * ((L : ℝ) ^ 2 *
              ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) := hfin
      _ = _ := by field_simp
  · -- `ℓ⁻² ‖D G' Dᴴ h‖²`
    have h1 := (hm3 h).2
    refine le_trans ?_ (h1.trans ?_)
    · refine sum_le_sum fun b _ ↦ ?_
      have hb := hℓ b.1.1
      have := hexpsq_lo b.1.1
      rw [div_eq_inv_mul]
      gcongr
    · have hR : ∑ b : ((ι → ZMod n) × ι) × κ, Real.exp (-ψ b.1.1) ^ 2 * ‖h b‖ ^ 2 ≤
          (L : ℝ) ^ 2 * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun b _ ↦ ?_
        have hb := hℓ b.1.1
        have := hexpsq_hi b.1.1
        calc Real.exp (-ψ b.1.1) ^ 2 * ‖h b‖ ^ 2 ≤ (L : ℝ) ^ 2 *
              (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖h b‖ ^ 2 := by gcongr
          _ = _ := by field_simp
      calc 32 * (1 + η2) ^ 2 * ∑ b : ((ι → ZMod n) × ι) × κ,
            Real.exp (-ψ b.1.1) ^ 2 * ‖h b‖ ^ 2
          ≤ 32 * (1 + η2) ^ 2 * ((L : ℝ) ^ 2 * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) := by
            gcongr
        _ = _ := by ring
  · -- `‖G' f‖² ≤ … ℓ⁴ ‖f‖²`
    have h1 := hp1 f
    have hL : ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S},
        γ / (L : ℝ) ^ 2 * ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2 ≤
        ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * (Real.exp (ψ x.1.1) ^ 2 *
          ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2) := by
      refine sum_le_sum fun x _ ↦ ?_
      have hx := hℓ x.1.1
      have := hexpsq_lo' x.1.1
      calc γ / (L : ℝ) ^ 2 * ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2
          = γ / layerScale L k Ω x.1.1 ^ 2 * (layerScale L k Ω x.1.1 ^ 2 / (L : ℝ) ^ 2 *
            ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2) := by
            field_simp
        _ ≤ _ := by gcongr
    have hR : ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, Real.exp (ψ x.1.1) ^ 2 * ‖f x‖ ^ 2 /
        (γ / layerScale L k Ω x.1.1 ^ 2) ≤ ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2 / γ := by
      refine sum_le_sum fun x _ ↦ ?_
      have hx := hℓ x.1.1
      have := hexpsq_hi' x.1.1
      rw [div_le_div_iff₀ (by positivity) hγ]
      calc Real.exp (ψ x.1.1) ^ 2 * ‖f x‖ ^ 2 * γ ≤ layerScale L k Ω x.1.1 ^ 2 * ‖f x‖ ^ 2 * γ :=
            by gcongr
        _ = _ := by field_simp
    have hfin := hL.trans (h1.trans (mul_le_mul_of_nonneg_left hR (by positivity)))
    rw [← mul_sum, ← sum_div] at hfin
    rw [← mul_le_mul_iff_of_pos_left (by positivity : (0 : ℝ) < γ / (L : ℝ) ^ 2)]
    calc γ / (L : ℝ) ^ 2 * ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2
        ≤ (1 - s)⁻¹ ^ 2 * ((∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2) / γ) := hfin
      _ = _ := by field_simp
  · -- `ℓ² ‖D G' f‖² ≤ … ℓ⁴ ‖f‖²`
    have h1 := hp2 f
    have hR : ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, Real.exp (ψ x.1.1) ^ 2 * ‖f x‖ ^ 2 /
        (γ / layerScale L k Ω x.1.1 ^ 2) ≤ ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2 / γ := by
      refine sum_le_sum fun x _ ↦ ?_
      have hx := hℓ x.1.1
      have := hexpsq_hi' x.1.1
      rw [div_le_div_iff₀ (by positivity) hγ]
      calc Real.exp (ψ x.1.1) ^ 2 * ‖f x‖ ^ 2 * γ ≤ layerScale L k Ω x.1.1 ^ 2 * ‖f x‖ ^ 2 * γ :=
            by gcongr
        _ = _ := by field_simp
    have hL : (∑ b : ((ι → ZMod n) × ι) × κ, layerScale L k Ω b.1.1 ^ 2 *
        ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f)) b‖ ^ 2) / (L : ℝ) ^ 2 ≤
        ∑ b, Real.exp (ψ b.1.1) ^ 2 * ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f)) b‖ ^ 2 := by
      rw [sum_div]
      refine sum_le_sum fun b _ ↦ ?_
      have := hexpsq_lo' b.1.1
      rw [mul_div_right_comm]
      gcongr
    have h2 : 2 * (1 + η2) * ((1 - s)⁻¹ ^ 2 * ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S},
        Real.exp (ψ x.1.1) ^ 2 * ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)) ≤
        2 * (1 + η2) * ((1 - s)⁻¹ ^ 2 * ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2 / γ) := by
      gcongr
    have hfin := hL.trans (h1.trans h2)
    rw [div_le_iff₀ hLsq, ← sum_div] at hfin
    calc ∑ b, layerScale L k Ω b.1.1 ^ 2 * ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f)) b‖ ^ 2
        ≤ 2 * (1 + η2) * ((1 - s)⁻¹ ^ 2 *
          ((∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2) / γ)) * (L : ℝ) ^ 2 := hfin
      _ = _ := by ring

end Bounds

end LatticeGauge.Multiscale
