/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted

/-!
# The Combes–Thomas estimate as a bound between weighted norms

The estimates of `GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted` pair the inverse
with sources supported where the weight vanishes. Here the same hypotheses (a weighted lower bound
`∑ Γ ‖v‖² ≤ Re ⟨v, A v⟩`, a conjugation cost `s` by `exp a`, a derivative `D` bounded by the form
and commutators of `D` with the weights at most `η`) give **operator bounds between weighted
norms**, for every source, with the weight `exp a` on both sides. With `Wa v = exp a · v`:

* `Matrix.sum_mul_norm_exp_inv_mulVec_sq_le`:
  `∑ Γ ‖Wa A⁻¹ f‖² ≤ (1 - s)⁻² ∑ ‖Wa f‖² / Γ`;
* `Matrix.sum_norm_exp_mulVec_inv_mulVec_sq_le`:
  `∑ ‖Wa' D A⁻¹ f‖² ≤ 2 (1 + η²) (1 - s)⁻² ∑ ‖Wa f‖² / Γ`;
* `Matrix.sum_norm_exp_inv_conjTranspose_sq_le`: for `s ≤ 1/4`,
  `∑ Γ ‖Wa A⁻¹ Dᴴ h‖² ≤ 16 (1 + η²) ‖Wa' h‖²` and
  `‖Wa' D A⁻¹ Dᴴ h‖² ≤ 32 (1 + η²)² ‖Wa' h‖²`.

Choosing the weight `a` as a slowly varying function of the scale turns these into bounds
between norms with powers of the scale as weights.

**Duality.** `Matrix.sum_norm_conjTranspose_mulVec_sq_div_le`: a bound
`∑ w₁ ‖A ζ‖² ≤ c ∑ w₂ ‖ζ‖²` gives `∑ ‖Aᴴ h‖² / w₂ ≤ c ∑ ‖h‖² / w₁`;
`Matrix.sum_mul_norm_mulVec_sq_le_of_pairing`: a pairing bound
`‖⟨g, M f⟩‖ ≤ C ‖g‖_{w⁻¹} ‖f‖_{w⁻¹}` gives `∑ w ‖M f‖² ≤ C² ∑ ‖f‖² / w`.
-/

@[expose] public section

open Finset RCLike

namespace Matrix

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [RCLike 𝕜]

omit [DecidableEq κ] in
/-- **The inverse between weighted norms**: under a weighted lower bound and a conjugation cost
`s < 1` by `exp a`, `∑ Γ ‖exp a · A⁻¹ f‖² ≤ (1 - s)⁻² ∑ ‖exp a · f‖² / Γ`. -/
theorem sum_mul_norm_exp_inv_mulVec_sq_le {A : Matrix ι ι 𝕜} {Γ : ι → ℝ} (hΓ : ∀ x, 0 < Γ x)
    (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v))) {s : ℝ} (hs : s < 1)
    {a : ι → ℝ}
    (hconj : ∀ v, re (star v ⬝ᵥ (A *ᵥ v)) - s * ∑ x, Γ x * ‖v x‖ ^ 2 ≤
      re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v))) (f : ι → 𝕜) :
    ∑ x, Γ x * ‖(diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) *ᵥ (A⁻¹ *ᵥ f)) x‖ ^ 2 ≤
      (1 - s)⁻¹ ^ 2 * ∑ x, ‖(diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) *ᵥ f) x‖ ^ 2 / Γ x := by
  set Wa := diagonal (fun z ↦ (Real.exp (a z) : 𝕜))
  set Wa' := diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))
  have hU := isUnit_of_sum_mul_norm_sq_le hΓ hA
  set u := A⁻¹ *ᵥ f
  have hAu : A *ᵥ u = f := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hU), one_mulVec]
  have hu : Wa' *ᵥ (Wa *ᵥ u) = u := by
    rw [mulVec_mulVec, diagonal_exp_neg_mul_diagonal_exp, one_mulVec]
  have hMu : (Wa * A * Wa') *ᵥ (Wa *ᵥ u) = Wa *ᵥ f := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hu, hAu]
  have h := sqrt_sum_mul_norm_sq_le_of_weighted hΓ hA hs hconj hMu
  have hX : 0 ≤ ∑ x, Γ x * ‖(Wa *ᵥ u) x‖ ^ 2 :=
    sum_nonneg fun x _ ↦ by have := hΓ x; positivity
  have hF : 0 ≤ ∑ x, ‖(Wa *ᵥ f) x‖ ^ 2 / Γ x := sum_nonneg fun x _ ↦ by have := hΓ x; positivity
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt hX, mul_pow, Real.sq_sqrt hF] at h2

/-- **The derivative of the inverse between weighted norms**: with `‖D v‖² ≤ Re ⟨v, A v⟩` and the
commutator `exp a' · D · exp (-a) - D` at most `η` in the weighted norm,
`∑ ‖exp a' · D A⁻¹ f‖² ≤ 2 (1 + η²) (1 - s)⁻² ∑ ‖exp a · f‖² / Γ`. -/
theorem sum_norm_exp_mulVec_inv_mulVec_sq_le {A : Matrix ι ι 𝕜} {Dm : Matrix κ ι 𝕜}
    {Γ : ι → ℝ} (hΓ : ∀ x, 0 < Γ x)
    (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hDm : ∀ v, ∑ b, ‖(Dm *ᵥ v) b‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    {s η : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) {a : ι → ℝ} {a' : κ → ℝ}
    (hconj : ∀ v, re (star v ⬝ᵥ (A *ᵥ v)) - s * ∑ x, Γ x * ‖v x‖ ^ 2 ≤
      re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)))
    (hcomm : ∀ v, ∑ b, ‖((diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) * Dm *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) - Dm) *ᵥ v) b‖ ^ 2 ≤
          η ^ 2 * ∑ x, Γ x * ‖v x‖ ^ 2) (f : ι → 𝕜) :
    ∑ b, ‖(diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) *ᵥ (Dm *ᵥ (A⁻¹ *ᵥ f))) b‖ ^ 2 ≤
      2 * (1 + η ^ 2) * ((1 - s)⁻¹ ^ 2 *
        ∑ x, ‖(diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) *ᵥ f) x‖ ^ 2 / Γ x) := by
  set Wa := diagonal (fun z ↦ (Real.exp (a z) : 𝕜))
  set Wa' := diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))
  set Wb := diagonal (fun b ↦ (Real.exp (a' b) : 𝕜))
  set C := Wb * Dm * Wa' - Dm
  have hU := isUnit_of_sum_mul_norm_sq_le hΓ hA
  set u := A⁻¹ *ᵥ f
  have hAu : A *ᵥ u = f := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hU), one_mulVec]
  set u' := Wa *ᵥ u
  have hu : Wa' *ᵥ u' = u := by
    rw [mulVec_mulVec, diagonal_exp_neg_mul_diagonal_exp, one_mulVec]
  have hMu : (Wa * A * Wa') *ᵥ u' = Wa *ᵥ f := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hu, hAu]
  set X := ∑ x, Γ x * ‖u' x‖ ^ 2
  set F := ∑ x, ‖(Wa *ᵥ f) x‖ ^ 2 / Γ x
  set Y := ∑ b, ‖(Dm *ᵥ u') b‖ ^ 2
  have hX0 : 0 ≤ X := sum_nonneg fun x _ ↦ by have := hΓ x; positivity
  have hF0 : 0 ≤ F := sum_nonneg fun x _ ↦ by have := hΓ x; positivity
  have hs' : 0 < 1 - s := by linarith
  have hsX := sqrt_sum_mul_norm_sq_le_of_weighted hΓ hA hs hconj hMu
  have hXF : X ≤ (1 - s)⁻¹ ^ 2 * F := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsX 2
    rwa [Real.sq_sqrt hX0, mul_pow, Real.sq_sqrt hF0] at this
  have hRe : re (star u' ⬝ᵥ ((Wa * A * Wa') *ᵥ u')) ≤ Real.sqrt X * Real.sqrt F := by
    rw [hMu]
    exact (re_le_norm _).trans ((norm_star_dotProduct_le_sum u' _).trans
      (sum_norm_mul_norm_le_sqrt_mul_sqrt hΓ u' _))
  have hY : Y ≤ (1 - s)⁻¹ ^ 2 * F := by
    have h1 := hDm u'
    have h2 := hconj u'
    have h3 : Real.sqrt X * Real.sqrt F ≤ (1 - s)⁻¹ * F := by
      calc Real.sqrt X * Real.sqrt F ≤ (1 - s)⁻¹ * Real.sqrt F * Real.sqrt F :=
            mul_le_mul_of_nonneg_right hsX (Real.sqrt_nonneg _)
        _ = (1 - s)⁻¹ * F := by rw [mul_assoc, Real.mul_self_sqrt hF0]
    have h4 : s * X ≤ s * ((1 - s)⁻¹ ^ 2 * F) := mul_le_mul_of_nonneg_left hXF hs0
    have h5 : (1 - s)⁻¹ * F + s * ((1 - s)⁻¹ ^ 2 * F) = (1 - s)⁻¹ ^ 2 * F := by
      field_simp
      ring
    linarith
  have hsplit : Wb *ᵥ (Dm *ᵥ u) = Dm *ᵥ u' + C *ᵥ u' := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hu]
    abel
  rw [hsplit]
  have hC := hcomm u'
  calc ∑ b, ‖(Dm *ᵥ u' + C *ᵥ u') b‖ ^ 2
      ≤ ∑ b, 2 * (‖(Dm *ᵥ u') b‖ ^ 2 + ‖(C *ᵥ u') b‖ ^ 2) := by
        refine sum_le_sum fun b _ ↦ ?_
        rw [Pi.add_apply]
        have := norm_add_le ((Dm *ᵥ u') b) ((C *ᵥ u') b)
        nlinarith [norm_nonneg ((Dm *ᵥ u') b), norm_nonneg ((C *ᵥ u') b),
          sq_nonneg (‖(Dm *ᵥ u') b‖ - ‖(C *ᵥ u') b‖),
          norm_nonneg ((Dm *ᵥ u') b + (C *ᵥ u') b)]
    _ = 2 * (Y + ∑ b, ‖(C *ᵥ u') b‖ ^ 2) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ 2 * ((1 - s)⁻¹ ^ 2 * F + η ^ 2 * ((1 - s)⁻¹ ^ 2 * F)) := by
        gcongr
        exact hC.trans (mul_le_mul_of_nonneg_left hXF (sq_nonneg _))
    _ = 2 * (1 + η ^ 2) * ((1 - s)⁻¹ ^ 2 * F) := by ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Minkowski** for sums of squares: `∑ ‖a + b‖² ≤ (√(∑ ‖a‖²) + √(∑ ‖b‖²))²`. -/
theorem sum_norm_add_sq_le_sqrt_add_sqrt (u v : κ → 𝕜) :
    ∑ b, ‖u b + v b‖ ^ 2 ≤
      (Real.sqrt (∑ b, ‖u b‖ ^ 2) + Real.sqrt (∑ b, ‖v b‖ ^ 2)) ^ 2 := by
  have hu : 0 ≤ ∑ b, ‖u b‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  have hv : 0 ≤ ∑ b, ‖v b‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  have hCS : ∑ b, ‖u b‖ * ‖v b‖ ≤ Real.sqrt (∑ b, ‖u b‖ ^ 2) * Real.sqrt (∑ b, ‖v b‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  calc ∑ b, ‖u b + v b‖ ^ 2 ≤ ∑ b, (‖u b‖ ^ 2 + 2 * (‖u b‖ * ‖v b‖) + ‖v b‖ ^ 2) := by
        refine sum_le_sum fun b _ ↦ ?_
        have h := norm_add_le (u b) (v b)
        nlinarith [norm_nonneg (u b + v b), norm_nonneg (u b), norm_nonneg (v b)]
    _ = ∑ b, ‖u b‖ ^ 2 + 2 * ∑ b, ‖u b‖ * ‖v b‖ + ∑ b, ‖v b‖ ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, mul_sum]
    _ ≤ Real.sqrt (∑ b, ‖u b‖ ^ 2) ^ 2 +
          2 * (Real.sqrt (∑ b, ‖u b‖ ^ 2) * Real.sqrt (∑ b, ‖v b‖ ^ 2)) +
          Real.sqrt (∑ b, ‖v b‖ ^ 2) ^ 2 := by
        rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
        linarith
    _ = _ := by ring

/-- `P² ≤ 4 (1 + η²) P Z²`-type closing step: if `P / 2 ≤ 2 (Y + η X) Z` with `P = X² + Y²`,
then `X² + Y² ≤ 16 (1 + η²) Z²`. -/
theorem sq_add_sq_le_of_half_le {X Y Z η : ℝ} (hZ : 0 ≤ Z)
    (h : (X ^ 2 + Y ^ 2) / 2 ≤ 2 * (Y + η * X) * Z) :
    X ^ 2 + Y ^ 2 ≤ 16 * (1 + η ^ 2) * Z ^ 2 := by
  set P := X ^ 2 + Y ^ 2
  have hP : 0 ≤ P := by positivity
  have hCS : (Y + η * X) ^ 2 ≤ (1 + η ^ 2) * P := by
    nlinarith [sq_nonneg (η * Y - X)]
  have hYX : 0 ≤ Y + η * X ∨ Y + η * X < 0 := le_or_gt 0 _
  rcases hYX with hpos | hneg
  · have h1 : P ^ 2 / 4 ≤ 4 * (Y + η * X) ^ 2 * Z ^ 2 := by
      have h0 : 0 ≤ P / 2 := by positivity
      have := pow_le_pow_left₀ h0 h 2
      nlinarith
    have h2 : P ^ 2 ≤ 16 * (1 + η ^ 2) * P * Z ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hCS (by positivity : (0 : ℝ) ≤ Z ^ 2)]
    rcases eq_or_lt_of_le hP with h0 | h0
    · rw [← h0]; positivity
    · nlinarith
  · have : (X ^ 2 + Y ^ 2) / 2 ≤ 0 := h.trans (by nlinarith)
    have : P = 0 := by linarith
    rw [this]; positivity

/-- **`A⁻¹ Dᴴ` and `D A⁻¹ Dᴴ` between weighted norms**: with the conjugation cost `s ≤ 1/4` and
both commutators `exp (±a') · D · exp (∓a) - D` at most `η`,
`∑ Γ ‖exp a · A⁻¹ Dᴴ h‖² ≤ 16 (1 + η²) ‖exp a' · h‖²` and
`‖exp a' · D A⁻¹ Dᴴ h‖² ≤ 32 (1 + η²)² ‖exp a' · h‖²`. -/
theorem sum_norm_exp_inv_conjTranspose_sq_le {A : Matrix ι ι 𝕜} {Dm : Matrix κ ι 𝕜}
    {Γ : ι → ℝ} (hΓ : ∀ x, 0 < Γ x)
    (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hDm : ∀ v, ∑ b, ‖(Dm *ᵥ v) b‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    {s η : ℝ} (hs4 : s ≤ 1 / 4) (hη : 0 ≤ η) {a : ι → ℝ} {a' : κ → ℝ}
    (hconj : ∀ v, re (star v ⬝ᵥ (A *ᵥ v)) - s * ∑ x, Γ x * ‖v x‖ ^ 2 ≤
      re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)))
    (hcomm : ∀ v, ∑ b, ‖((diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) * Dm *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) - Dm) *ᵥ v) b‖ ^ 2 ≤
          η ^ 2 * ∑ x, Γ x * ‖v x‖ ^ 2)
    (hcomm' : ∀ v, ∑ b, ‖((diagonal (fun b ↦ (Real.exp (-a' b) : 𝕜)) * Dm *
        diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) - Dm) *ᵥ v) b‖ ^ 2 ≤
          η ^ 2 * ∑ x, Γ x * ‖v x‖ ^ 2) (h : κ → 𝕜) :
    ∑ x, Γ x * ‖(diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) *ᵥ (A⁻¹ *ᵥ (Dmᴴ *ᵥ h))) x‖ ^ 2 ≤
        16 * (1 + η ^ 2) * ∑ b, ‖(diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) *ᵥ h) b‖ ^ 2 ∧
      ∑ b, ‖(diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) *ᵥ
          (Dm *ᵥ (A⁻¹ *ᵥ (Dmᴴ *ᵥ h)))) b‖ ^ 2 ≤
        32 * (1 + η ^ 2) ^ 2 * ∑ b, ‖(diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) *ᵥ h) b‖ ^ 2 := by
  set Wa := diagonal (fun z ↦ (Real.exp (a z) : 𝕜))
  set Wa' := diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))
  set Wb := diagonal (fun b ↦ (Real.exp (a' b) : 𝕜))
  set Wb' := diagonal (fun b ↦ (Real.exp (-a' b) : 𝕜))
  set C := Wb * Dm * Wa' - Dm
  set C' := Wb' * Dm * Wa - Dm
  have hU := isUnit_of_sum_mul_norm_sq_le hΓ hA
  set u := A⁻¹ *ᵥ (Dmᴴ *ᵥ h)
  have hAu : A *ᵥ u = Dmᴴ *ᵥ h := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hU), one_mulVec]
  set u' := Wa *ᵥ u
  set h' := Wb *ᵥ h
  have hu : Wa' *ᵥ u' = u := by
    rw [mulVec_mulVec, diagonal_exp_neg_mul_diagonal_exp, one_mulVec]
  have hh : Wb' *ᵥ h' = h := by
    rw [mulVec_mulVec, diagonal_exp_neg_mul_diagonal_exp, one_mulVec]
  -- `M u' = (D + C')ᴴ h'`
  have hWa : Waᴴ = Wa := by simp [Wa, diagonal_conjTranspose]
  have hWb' : Wb'ᴴ = Wb' := by simp [Wb', diagonal_conjTranspose]
  have hMu : (Wa * A * Wa') *ᵥ u' = (Dm + C')ᴴ *ᵥ h' := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hu, hAu]
    have e : Dm + C' = Wb' * Dm * Wa := by simp only [C']; abel
    rw [e, conjTranspose_mul, conjTranspose_mul, hWa, hWb', ← mulVec_mulVec, ← mulVec_mulVec,
      hh, mulVec_mulVec]
  set X := Real.sqrt (∑ x, Γ x * ‖u' x‖ ^ 2)
  set Y := Real.sqrt (∑ b, ‖(Dm *ᵥ u') b‖ ^ 2)
  set Z := Real.sqrt (∑ b, ‖h' b‖ ^ 2)
  have hX2 : X ^ 2 = ∑ x, Γ x * ‖u' x‖ ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun x _ ↦ by have := hΓ x; positivity)
  have hY2 : Y ^ 2 = ∑ b, ‖(Dm *ᵥ u') b‖ ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ by positivity)
  have hZ2 : Z ^ 2 = ∑ b, ‖h' b‖ ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ by positivity)
  -- the pairing
  have hpair : re (star u' ⬝ᵥ ((Wa * A * Wa') *ᵥ u')) ≤ (Y + η * X) * Z := by
    rw [hMu, dotProduct_mulVec, ← star_mulVec (Dm + C') u']
    refine (re_le_norm _).trans ?_
    have hCS := norm_star_dotProduct_le ((Dm + C') *ᵥ u') h'
    rw [re_star_dotProduct_self, re_star_dotProduct_self] at hCS
    refine hCS.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    -- `‖(D + C') u'‖ ≤ Y + η X`
    have hC' := hcomm' u'
    have hsq : ∑ b, ‖((Dm + C') *ᵥ u') b‖ ^ 2 ≤ (Y + η * X) ^ 2 := by
      have e : ∀ b, ((Dm + C') *ᵥ u') b = (Dm *ᵥ u') b + (C' *ᵥ u') b := fun b ↦ by
        rw [add_mulVec, Pi.add_apply]
      simp only [e]
      have hmink := sum_norm_add_sq_le_sqrt_add_sqrt (Dm *ᵥ u') (C' *ᵥ u')
      refine hmink.trans ?_
      have hCX : Real.sqrt (∑ b, ‖(C' *ᵥ u') b‖ ^ 2) ≤ η * X := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, hX2]
        exact hC'
      have := add_le_add (le_refl Y) hCX
      exact pow_le_pow_left₀ (by positivity) this 2
    exact (Real.sqrt_le_left (by positivity)).2 hsq |>.trans (le_of_eq rfl)
  -- the lower bounds
  have hlow : (X ^ 2 + Y ^ 2) / 2 ≤ 2 * (Y + η * X) * Z := by
    have h1 := hA u'
    have h2 := hDm u'
    have h3 := hconj u'
    rw [← hX2] at h1 h3
    rw [← hY2] at h2
    nlinarith [sq_nonneg X, hpair]
  have hfin := sq_add_sq_le_of_half_le (Real.sqrt_nonneg _) hlow
  refine ⟨?_, ?_⟩
  · rw [← hX2, ← hZ2]
    nlinarith [sq_nonneg Y]
  · -- `exp a' · D u = (D + C) u'`
    have hsplit : Wb *ᵥ (Dm *ᵥ u) = Dm *ᵥ u' + C *ᵥ u' := by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hu]
      abel
    rw [hsplit]
    have hC := hcomm u'
    rw [← hX2] at hC
    calc ∑ b, ‖(Dm *ᵥ u' + C *ᵥ u') b‖ ^ 2
        ≤ ∑ b, 2 * (‖(Dm *ᵥ u') b‖ ^ 2 + ‖(C *ᵥ u') b‖ ^ 2) := by
          refine sum_le_sum fun b _ ↦ ?_
          rw [Pi.add_apply]
          have := norm_add_le ((Dm *ᵥ u') b) ((C *ᵥ u') b)
          nlinarith [norm_nonneg ((Dm *ᵥ u') b), norm_nonneg ((C *ᵥ u') b),
            sq_nonneg (‖(Dm *ᵥ u') b‖ - ‖(C *ᵥ u') b‖),
            norm_nonneg ((Dm *ᵥ u') b + (C *ᵥ u') b)]
      _ = 2 * (Y ^ 2 + ∑ b, ‖(C *ᵥ u') b‖ ^ 2) := by rw [← mul_sum, sum_add_distrib, hY2]
      _ ≤ 2 * (Y ^ 2 + η ^ 2 * X ^ 2) := by gcongr
      _ ≤ 2 * (1 + η ^ 2) * (X ^ 2 + Y ^ 2) := by
          have h1 : 0 ≤ η ^ 2 * Y ^ 2 := by positivity
          nlinarith [sq_nonneg X, sq_nonneg Y]
      _ ≤ 2 * (1 + η ^ 2) * (16 * (1 + η ^ 2) * Z ^ 2) := by gcongr
      _ = 32 * (1 + η ^ 2) ^ 2 * ∑ b, ‖h' b‖ ^ 2 := by rw [hZ2]; ring

/-! ### Duality of weighted bounds -/

section Duality

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- **Duality of weighted bounds**: if `∑ w₁ ‖A ζ‖² ≤ c ∑ w₂ ‖ζ‖²` for every `ζ` (`w₁, w₂ > 0`),
then `∑ ‖Aᴴ h‖² / w₂ ≤ c ∑ ‖h‖² / w₁` for every `h`. -/
theorem sum_norm_conjTranspose_mulVec_sq_div_le {A : Matrix I J 𝕜} {w₁ : I → ℝ} {w₂ : J → ℝ}
    (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ j, 0 < w₂ j) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ ζ : J → 𝕜, ∑ i, w₁ i * ‖(A *ᵥ ζ) i‖ ^ 2 ≤ c * ∑ j, w₂ j * ‖ζ j‖ ^ 2) (h : I → 𝕜) :
    ∑ j, ‖(Aᴴ *ᵥ h) j‖ ^ 2 / w₂ j ≤ c * ∑ i, ‖h i‖ ^ 2 / w₁ i := by
  classical
  set v := Aᴴ *ᵥ h
  set ζ : J → 𝕜 := fun j ↦ ((w₂ j)⁻¹ : 𝕜) * v j
  set X := ∑ j, ‖v j‖ ^ 2 / w₂ j
  set H := ∑ i, ‖h i‖ ^ 2 / w₁ i
  have hX : 0 ≤ X := sum_nonneg fun j _ ↦ by have := hw₂ j; positivity
  have hH : 0 ≤ H := sum_nonneg fun i _ ↦ by have := hw₁ i; positivity
  -- `X = Re ⟨ζ, Aᴴ h⟩ = Re ⟨A ζ, h⟩`
  have hζ : ∑ j, w₂ j * ‖ζ j‖ ^ 2 = X := by
    refine sum_congr rfl fun j _ ↦ ?_
    have := hw₂ j
    simp only [ζ, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos this]
    field_simp
  have hpair : X = re (star ζ ⬝ᵥ v) := by
    simp only [dotProduct, Pi.star_apply, map_sum, ζ, star_mul', RCLike.star_def, map_inv₀,
      RCLike.conj_ofReal]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_inv,
      ← RCLike.ofReal_mul, RCLike.ofReal_re, div_eq_inv_mul]
  have hadj : star ζ ⬝ᵥ v = star (A *ᵥ ζ) ⬝ᵥ h := by
    simp only [v]
    rw [dotProduct_mulVec, star_mulVec]
  have hCS : re (star (A *ᵥ ζ) ⬝ᵥ h) ≤
      Real.sqrt (∑ i, w₁ i * ‖(A *ᵥ ζ) i‖ ^ 2) * Real.sqrt H :=
    (re_le_norm _).trans ((norm_star_dotProduct_le_sum _ _).trans
      (sum_norm_mul_norm_le_sqrt_mul_sqrt hw₁ _ _))
  have h1 : X ≤ Real.sqrt (c * X) * Real.sqrt H := by
    calc X = re (star ζ ⬝ᵥ v) := hpair
      _ = re (star (A *ᵥ ζ) ⬝ᵥ h) := by rw [hadj]
      _ ≤ Real.sqrt (∑ i, w₁ i * ‖(A *ᵥ ζ) i‖ ^ 2) * Real.sqrt H := hCS
      _ ≤ Real.sqrt (c * X) * Real.sqrt H := by
          refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
          rw [← hζ]
          exact hA ζ
  rcases eq_or_lt_of_le hX with h0 | hpos
  · rw [← h0]; positivity
  · have h2 : X ^ 2 ≤ c * X * H := by
      have := pow_le_pow_left₀ hX h1 2
      rwa [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hH] at this
    nlinarith

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype I] in
/-- **A weighted operator bound from a weighted pairing bound**: if
`‖⟨g, M f⟩‖ ≤ C (∑ ‖g‖² / w)^{1/2} (∑ ‖f‖² / w)^{1/2}` for all `f, g` (`w > 0`), then
`∑ w ‖M f‖² ≤ C² ∑ ‖f‖² / w`. -/
theorem sum_mul_norm_mulVec_sq_le_of_pairing {M : Matrix J J 𝕜} {w : J → ℝ} (hw : ∀ j, 0 < w j)
    {C : ℝ}
    (hM : ∀ f g : J → 𝕜, ‖star g ⬝ᵥ (M *ᵥ f)‖ ≤
      C * (Real.sqrt (∑ j, ‖g j‖ ^ 2 / w j) * Real.sqrt (∑ j, ‖f j‖ ^ 2 / w j)))
    (f : J → 𝕜) : ∑ j, w j * ‖(M *ᵥ f) j‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖f j‖ ^ 2 / w j := by
  classical
  set u := M *ᵥ f
  set g : J → 𝕜 := fun j ↦ (w j : 𝕜) * u j
  set X := ∑ j, w j * ‖u j‖ ^ 2
  set F := ∑ j, ‖f j‖ ^ 2 / w j
  have hX : 0 ≤ X := sum_nonneg fun j _ ↦ by have := hw j; positivity
  have hF : 0 ≤ F := sum_nonneg fun j _ ↦ by have := hw j; positivity
  have hg : ∑ j, ‖g j‖ ^ 2 / w j = X := by
    refine sum_congr rfl fun j _ ↦ ?_
    have := hw j
    simp only [g, norm_mul, RCLike.norm_ofReal, abs_of_pos this]
    field_simp
  have hpair : (X : 𝕜) = star g ⬝ᵥ u := by
    simp only [dotProduct, Pi.star_apply, g, star_mul', RCLike.star_def, RCLike.conj_ofReal, X]
    push_cast
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow]
  have h1 : X ≤ C * (Real.sqrt X * Real.sqrt F) := by
    have := hM f g
    rw [hg, ← hpair, RCLike.norm_ofReal, abs_of_nonneg hX] at this
    exact this
  rcases eq_or_lt_of_le hX with h0 | hpos
  · rw [← h0]
    positivity
  · have h2 : X ^ 2 ≤ C ^ 2 * X * F := by
      have := pow_le_pow_left₀ hX h1 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hF] at this
      linarith [show C ^ 2 * (X * F) = C ^ 2 * X * F by ring]
    nlinarith

end Duality

end Matrix
