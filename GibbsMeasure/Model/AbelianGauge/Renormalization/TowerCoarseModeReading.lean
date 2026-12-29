/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseVarianceTuned
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerWilsonNative
public import GibbsMeasure.Model.AbelianGauge.Renormalization.RGOperatorResolvent

/-!
# The reading of the coarse operator at a unit vector under the native law (Step 8)

QED3_supplement.tex 4c4750b, proof of Proposition 6.2: Step 1 (ii) (l.5167–5171),
`𝖤^{A'} 𝒟 = D_{k⋆}(𝒜') - K_E` and `𝖤^{A'} ‖δ𝒟 Ψ_u‖² ≤ δ_2`, and Step 8 (l.5312–5341), whose
last display reads `c(A') ≥ c_⋆ - 7 (c_⋆/28 + ℓ_⋆³ δ_⋆) - 2 δ_2` and `𝖤^{A'} ‖Φ‖² ≤ 2` off the
two facts of Step 1 (ii) and the closeness of `D_{k⋆}(𝒜')` to `D_{k⋆}(Ω)`,
`D_{k⋆}(Ω) Ψ_u = d_⋆ Ψ_u`. This file owns, for a weight `w ≥ 0` on a set `S` with
`I = ∫_S w > 0` and a matrix field `𝒟` whose weighted entries are integrable with means
`∫_S w 𝒟 = I E`:

* `AbelianGauge.integrableOn_and_setIntegral_ofReal_mul_dotProduct_mulVec`: the weighted mean of
  `(u, 𝒟 v)` is `I (u, E v)`;
* `AbelianGauge.setIntegral_mul_re_dotProduct_mulVec_and_sum_norm_sq`: the two moments of the
  reading, `∫_S w Re (v, 𝒟 v) = I Re (v, E v)` and
  `∫_S w ‖𝒟 v‖² = I ‖E v‖² + ∫_S w ‖(𝒟 - E) v‖²` (the mean-variance split of Step 8);
* `AbelianGauge.re_dotProduct_ge_and_sum_norm_sq_le_of_eq_smul_add`: at `E v = d v + r`,
  `‖v‖ = 1`, `‖r‖ ≤ x`, `d ≥ 0`: `Re (v, E v) ≥ d - x` and `‖E v‖² ≤ (d + x)²`;
* `AbelianGauge.sub_le_reading_and_le_of_mode`: the reading `c = 𝖤[Re (v, 𝒟 v) - b⁻¹ ‖𝒟 v‖²]`
  is at least `d - x - b⁻¹ ((d + x)² + δ_2)` and `𝖤 ‖𝒟 v‖² ≤ (d + x)² + δ_2`;
* `AbelianGauge.sub_seven_mul_le_of_mode`: with `c_⋆ = d - d²/b`, `b ≥ 1/2`, `0 ≤ d ≤ b` and
  `0 ≤ x ≤ 1`, `d - x - b⁻¹ ((d + x)² + δ_2) ≥ c_⋆ - 7 x - 2 δ_2` (l.5338–5339);
* `AbelianGauge.l2_opNorm_coarseOperatorC_chamberSitePhase_sub_le`: Step 8's display
  `‖D_k(B₁) - D_k(B₂)‖ ≤ 12 μ⁻² e a` at the link and block phases of the level-`k` chamber
  operator of real fields with `L^k |B₁ - B₂| ≤ a` (l.5314–5334);
* `AbelianGauge.chamberPhotonField_add_zero_add_chamberSeamField_eq_ofReal`: the total field
  `H_k A + A_χ` of the level-`k` operator of a real block field is the cast of a real field;
* `AbelianGauge.mul_abs_linkTransport_lineLandauMinimizer_add_dirConst_sub_le`: the field
  distance of Step 8, `L^k |H_k (A + c) - H_k c'| ≤ C₀ σ + δ_c` from the kernel bound
  `L^k |H_k B| ≤ C₀ |B|_∞`, `|A| ≤ σ` and `|c - c'| ≤ δ_c` (l.5329–5333);
* `AbelianGauge.sum_norm_coarseOperatorC_chamberPhotonField_add_dirConst_sub_mulVec_sq_le`:
  the display of Step 8 at the stop, `‖(D_k(H_k (A + c)) - D_k(H_k c')) v‖ ≤
  12 μ⁻² e (C₀ σ + δ_c) ‖v‖` (l.5326–5336);
* `AbelianGauge.div_three_le_sub_sq_div_inv_add_inv`: `d = (b⁻¹ + μ⁻¹)⁻¹` has `0 ≤ d ≤ b` and
  `d/3 ≤ c_⋆ = d - d²/b` for `0 < μ ≤ 2 b` (l.4644);
* `AbelianGauge.half_le_reading_and_le_two_of_mode`: Step 8 at a weighted law,
  `c(A') ≥ c_⋆/2` and `𝖤 ‖𝒟 v‖² ≤ 2` from the mean `D₁ - K`, the variance, the mode
  `D₀ v = d v`, `‖(D₁ - D₀) v‖ ≤ c_⋆/28` and the sizes of Step 9 (l.5338–5341);
* `AbelianGauge.coclosed_mem_terminalSmall_and_abs_le`: a coclosed terminal field of mean zero
  with `|curl A| ≤ P` is admissible for the variance bounds at the stop
  (`exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd`): `|A| ≤ ℓ^{5/2} P` by
  (K24) (l.5329–5331).
* `AbelianGauge.exists_ne_zero_divergence_eq_zero_abs_curl_le`: a nonzero coclosed field of mean
  zero with small curvature, for the witnesses.

## References

* QED3_supplement.tex 4c4750b: l.5139–5182, l.5312–5341.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory LatticeGauge LatticeGauge.Abelian AffineSignedPerm
open scoped Matrix.Norms.L2Operator

namespace AbelianGauge

section Reading

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {ν : Measure Ω} {S : Set Ω}
  {w : Ω → ℝ} {𝒟 : Ω → Matrix ι ι ℂ} {E : Matrix ι ι ℂ} {I : ℝ}

/-- **The weighted mean of a bilinear reading** (QED3_supplement.tex l.5167–5168,
`𝖤^{A'} 𝒟 = E` read at two vectors): if every weighted entry `w 𝒟_{ac}` is integrable on `S`
with `∫_S w 𝒟_{ac} = I E_{ac}`, then `w (u, 𝒟 v)` is integrable on `S` and
`∫_S w (u, 𝒟 v) = I (u, E v)`. -/
theorem integrableOn_and_setIntegral_ofReal_mul_dotProduct_mulVec
    (hint : ∀ a c, IntegrableOn (fun z ↦ (w z : ℂ) * 𝒟 z a c) S ν)
    (hmean : ∀ a c, ∫ z in S, (w z : ℂ) * 𝒟 z a c ∂ν = (I : ℂ) * E a c) (u v : ι → ℂ) :
    IntegrableOn (fun z ↦ (w z : ℂ) * (star u ⬝ᵥ (𝒟 z *ᵥ v))) S ν ∧
      ∫ z in S, (w z : ℂ) * (star u ⬝ᵥ (𝒟 z *ᵥ v)) ∂ν = (I : ℂ) * (star u ⬝ᵥ (E *ᵥ v)) := by
  have hfun : (fun z ↦ (w z : ℂ) * (star u ⬝ᵥ (𝒟 z *ᵥ v))) =
      fun z ↦ ∑ a, ∑ c, star (u a) * ((w z : ℂ) * 𝒟 z a c) * v c := by
    funext z
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  have hterm : ∀ a c, IntegrableOn (fun z ↦ star (u a) * ((w z : ℂ) * 𝒟 z a c) * v c) S ν :=
    fun a c ↦ Integrable.mul_const (Integrable.const_mul (hint a c) (star (u a))) (v c)
  have hrow : ∀ a, IntegrableOn (fun z ↦ ∑ c, star (u a) * ((w z : ℂ) * 𝒟 z a c) * v c) S ν :=
    fun a ↦ integrable_finsetSum _ fun c _ ↦ hterm a c
  have hval : ∀ a, ∫ z in S, ∑ c, star (u a) * ((w z : ℂ) * 𝒟 z a c) * v c ∂ν =
      ∑ c, star (u a) * ((I : ℂ) * E a c) * v c := fun a ↦ by
    rw [integral_finsetSum _ fun c _ ↦ hterm a c]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_mul_const, integral_const_mul, hmean]
  rw [hfun]
  refine ⟨integrable_finsetSum _ fun a _ ↦ hrow a, ?_⟩
  rw [integral_finsetSum _ fun a _ ↦ hrow a]
  simp only [hval, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- `Re (p, p) = ‖p‖²` for a complex vector. -/
theorem re_star_dotProduct_self (p : ι → ℂ) : (star p ⬝ᵥ p).re = ∑ a, ‖p a‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Pi.star_apply, Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- `‖q‖² = ‖q - p‖² + 2 Re (p̄ q) - ‖p‖²` for complex numbers. -/
theorem sq_norm_eq_sq_norm_sub_add_two_mul_re (p q : ℂ) :
    ‖q‖ ^ 2 = ‖q - p‖ ^ 2 + 2 * (star p * q).re - ‖p‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- **The two moments of the reading** (QED3_supplement.tex l.5167–5171 and l.5338–5341: the
mean `𝖤^{A'} 𝒟 = E` and the variance `𝖤^{A'} ‖δ𝒟 v‖²`): for a weight `w` integrable on `S`
with `I = ∫_S w`, integrable weighted entries `w 𝒟_{ac}` with means `I E_{ac}` and an integrable
weighted variance `w ‖(𝒟 - E) v‖²`, both `w Re (v, 𝒟 v)` and `w ‖𝒟 v‖²` are integrable on `S`,
`∫_S w Re (v, 𝒟 v) = I Re (v, E v)` and `∫_S w ‖𝒟 v‖² = I ‖E v‖² + ∫_S w ‖(𝒟 - E) v‖²`. -/
theorem setIntegral_mul_re_dotProduct_mulVec_and_sum_norm_sq (hwi : IntegrableOn w S ν)
    (hI : ∫ z in S, w z ∂ν = I)
    (hint : ∀ a c, IntegrableOn (fun z ↦ (w z : ℂ) * 𝒟 z a c) S ν)
    (hmean : ∀ a c, ∫ z in S, (w z : ℂ) * 𝒟 z a c ∂ν = (I : ℂ) * E a c) (v : ι → ℂ)
    (hvar : IntegrableOn (fun z ↦ w z * ∑ a, ‖((𝒟 z - E) *ᵥ v) a‖ ^ 2) S ν) :
    IntegrableOn (fun z ↦ w z * (star v ⬝ᵥ (𝒟 z *ᵥ v)).re) S ν ∧
      ∫ z in S, w z * (star v ⬝ᵥ (𝒟 z *ᵥ v)).re ∂ν = I * (star v ⬝ᵥ (E *ᵥ v)).re ∧
      IntegrableOn (fun z ↦ w z * ∑ a, ‖(𝒟 z *ᵥ v) a‖ ^ 2) S ν ∧
      ∫ z in S, w z * ∑ a, ‖(𝒟 z *ᵥ v) a‖ ^ 2 ∂ν =
        I * ∑ a, ‖(E *ᵥ v) a‖ ^ 2 + ∫ z in S, w z * ∑ a, ‖((𝒟 z - E) *ᵥ v) a‖ ^ 2 ∂ν := by
  obtain ⟨hF1, hF1v⟩ := integrableOn_and_setIntegral_ofReal_mul_dotProduct_mulVec hint hmean v v
  obtain ⟨hF2, hF2v⟩ :=
    integrableOn_and_setIntegral_ofReal_mul_dotProduct_mulVec hint hmean (E *ᵥ v) v
  have hr1 : IntegrableOn (fun z ↦ w z * (star v ⬝ᵥ (𝒟 z *ᵥ v)).re) S ν := by
    have h := Integrable.re hF1
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h
    exact h
  have hr2 : IntegrableOn (fun z ↦ w z * (star (E *ᵥ v) ⬝ᵥ (𝒟 z *ᵥ v)).re) S ν := by
    have h := Integrable.re hF2
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h
    exact h
  have hv1 : ∫ z in S, w z * (star v ⬝ᵥ (𝒟 z *ᵥ v)).re ∂ν = I * (star v ⬝ᵥ (E *ᵥ v)).re := by
    have h := integral_re hF1
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h
    rw [h, hF1v, Complex.re_ofReal_mul]
  have hv2 : ∫ z in S, w z * (star (E *ᵥ v) ⬝ᵥ (𝒟 z *ᵥ v)).re ∂ν =
      I * ∑ a, ‖(E *ᵥ v) a‖ ^ 2 := by
    have h := integral_re hF2
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h
    rw [h, hF2v, Complex.re_ofReal_mul, re_star_dotProduct_self]
  have hpt : ∀ z, w z * ∑ a, ‖(𝒟 z *ᵥ v) a‖ ^ 2 =
      w z * ∑ a, ‖((𝒟 z - E) *ᵥ v) a‖ ^ 2 +
        2 * (w z * (star (E *ᵥ v) ⬝ᵥ (𝒟 z *ᵥ v)).re) - w z * ∑ a, ‖(E *ᵥ v) a‖ ^ 2 := by
    intro z
    have hsum : ∑ a, ‖(𝒟 z *ᵥ v) a‖ ^ 2 = ∑ a, ‖((𝒟 z - E) *ᵥ v) a‖ ^ 2 +
        2 * (star (E *ᵥ v) ⬝ᵥ (𝒟 z *ᵥ v)).re - ∑ a, ‖(E *ᵥ v) a‖ ^ 2 := by
      rw [Matrix.sub_mulVec, dotProduct, Complex.re_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Pi.sub_apply, Pi.star_apply]
      exact sq_norm_eq_sq_norm_sub_add_two_mul_re _ _
    rw [hsum]
    ring
  have hcomb : IntegrableOn (fun z ↦ w z * ∑ a, ‖((𝒟 z - E) *ᵥ v) a‖ ^ 2 +
      2 * (w z * (star (E *ᵥ v) ⬝ᵥ (𝒟 z *ᵥ v)).re) - w z * ∑ a, ‖(E *ᵥ v) a‖ ^ 2) S ν :=
    Integrable.sub (Integrable.add hvar (Integrable.const_mul hr2 2)) (Integrable.mul_const hwi _)
  have hfun : (fun z ↦ w z * ∑ a, ‖(𝒟 z *ᵥ v) a‖ ^ 2) = fun z ↦
      w z * ∑ a, ‖((𝒟 z - E) *ᵥ v) a‖ ^ 2 +
        2 * (w z * (star (E *ᵥ v) ⬝ᵥ (𝒟 z *ᵥ v)).re) - w z * ∑ a, ‖(E *ᵥ v) a‖ ^ 2 :=
    funext hpt
  have hadd : IntegrableOn (fun z ↦ w z * ∑ a, ‖((𝒟 z - E) *ᵥ v) a‖ ^ 2 +
      2 * (w z * (star (E *ᵥ v) ⬝ᵥ (𝒟 z *ᵥ v)).re)) S ν :=
    Integrable.add hvar (Integrable.const_mul hr2 2)
  have hr2' : IntegrableOn (fun z ↦ 2 * (w z * (star (E *ᵥ v) ⬝ᵥ (𝒟 z *ᵥ v)).re)) S ν :=
    Integrable.const_mul hr2 2
  have hwc : IntegrableOn (fun z ↦ w z * ∑ a, ‖(E *ᵥ v) a‖ ^ 2) S ν :=
    Integrable.mul_const hwi _
  refine ⟨hr1, hv1, by rw [hfun]; exact hcomb, ?_⟩
  rw [hfun, integral_sub hadd hwc, integral_add hvar hr2', integral_const_mul, hv2,
    integral_mul_const, hI]
  ring

end Reading

/-- **The reading of a perturbed eigenvector** (QED3_supplement.tex l.5338–5341, from
`D_{k⋆}(Ω) Ψ_u = d_⋆ Ψ_u`): if `E v = d v + r` with `‖v‖ = 1`, `‖r‖ ≤ x`, `d ≥ 0` and `x ≥ 0`,
then `Re (v, E v) ≥ d - x` and `‖E v‖² ≤ (d + x)²`. -/
theorem re_dotProduct_ge_and_sum_norm_sq_le_of_eq_smul_add {ι : Type*} [Fintype ι]
    {E : Matrix ι ι ℂ} {v r : ι → ℂ} {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hv : ∑ a, ‖v a‖ ^ 2 = 1) (hr : ∑ a, ‖r a‖ ^ 2 ≤ x ^ 2)
    (hE : E *ᵥ v = (d : ℂ) • v + r) :
    d - x ≤ (star v ⬝ᵥ (E *ᵥ v)).re ∧ ∑ a, ‖(E *ᵥ v) a‖ ^ 2 ≤ (d + x) ^ 2 := by
  have hcs : (∑ a, ‖v a‖ * ‖r a‖) ^ 2 ≤ (∑ a, ‖v a‖ ^ 2) * ∑ a, ‖r a‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hvr0 : 0 ≤ ∑ a, ‖v a‖ * ‖r a‖ :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hvr : ∑ a, ‖v a‖ * ‖r a‖ ≤ x := by
    rw [hv, one_mul] at hcs
    exact (sq_le_sq₀ hvr0 hx).1 (hcs.trans hr)
  constructor
  · have hsplit : (star v ⬝ᵥ (E *ᵥ v)).re = d * ∑ a, ‖v a‖ ^ 2 + ∑ a, (star (v a) * r a).re := by
      rw [hE, dotProduct, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, mul_add,
        Complex.add_re, Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hlow : -x ≤ ∑ a, (star (v a) * r a).re := by
      have h : ∀ a, -(‖v a‖ * ‖r a‖) ≤ (star (v a) * r a).re := fun a ↦ by
        have h1 := Complex.abs_re_le_norm (star (v a) * r a)
        rw [norm_mul, norm_star] at h1
        exact (abs_le.1 h1).1
      calc -x ≤ -∑ a, ‖v a‖ * ‖r a‖ := neg_le_neg hvr
        _ = ∑ a, -(‖v a‖ * ‖r a‖) := by rw [Finset.sum_neg_distrib]
        _ ≤ _ := Finset.sum_le_sum fun a _ ↦ h a
    rw [hsplit, hv, mul_one]
    linarith
  · have hpt : ∀ a, ‖(E *ᵥ v) a‖ ^ 2 ≤ (d * ‖v a‖ + ‖r a‖) ^ 2 := fun a ↦ by
      rw [hE, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ?_) 2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
    have hexp : ∑ a, (d * ‖v a‖ + ‖r a‖) ^ 2 =
        d ^ 2 * ∑ a, ‖v a‖ ^ 2 + 2 * d * ∑ a, ‖v a‖ * ‖r a‖ + ∑ a, ‖r a‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    calc ∑ a, ‖(E *ᵥ v) a‖ ^ 2 ≤ ∑ a, (d * ‖v a‖ + ‖r a‖) ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ hpt a
      _ = d ^ 2 * ∑ a, ‖v a‖ ^ 2 + 2 * d * ∑ a, ‖v a‖ * ‖r a‖ + ∑ a, ‖r a‖ ^ 2 := hexp
      _ ≤ d ^ 2 * 1 + 2 * d * x + x ^ 2 := by
          rw [hv]
          have := mul_le_mul_of_nonneg_left hvr (by positivity : (0 : ℝ) ≤ 2 * d)
          linarith
      _ = (d + x) ^ 2 := by ring

/-- **Step 8 at a weighted law, from the two moments and the mode** (QED3_supplement.tex
l.5338–5341: from `D_{k⋆}(Ω) Ψ_u = d_⋆ Ψ_u`, Step 1 (ii) and the closeness of `D_{k⋆}(𝒜')`
to `D_{k⋆}(Ω)`): for a weight `w` integrable on `S` with `I = ∫_S w > 0`, integrable weighted
entries `w 𝒟_{ac}` with means `I E_{ac}`, `∫_S w ‖(𝒟 - E) v‖² ≤ I δ_2` (integrable), a unit
vector `v` with `E v = d v + r`, `d ≥ 0`, `‖r‖ ≤ x` and `b > 0`: the reading
`c = I⁻¹ ∫_S w (Re (v, 𝒟 v) - b⁻¹ ‖𝒟 v‖²)` is at least `d - x - b⁻¹ ((d + x)² + δ_2)` and
`I⁻¹ ∫_S w ‖𝒟 v‖² ≤ (d + x)² + δ_2`. -/
theorem sub_le_reading_and_le_of_mode {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {ν : Measure Ω} {S : Set Ω} {w : Ω → ℝ} {𝒟 : Ω → Matrix ι ι ℂ} {E : Matrix ι ι ℂ}
    {v r : ι → ℂ} {I b d x δ₂ : ℝ} (hwi : IntegrableOn w S ν) (hI : ∫ z in S, w z ∂ν = I)
    (hI0 : 0 < I) (hb : 0 < b)
    (hint : ∀ a c, IntegrableOn (fun z ↦ (w z : ℂ) * 𝒟 z a c) S ν)
    (hmean : ∀ a c, ∫ z in S, (w z : ℂ) * 𝒟 z a c ∂ν = (I : ℂ) * E a c)
    (hvarI : IntegrableOn (fun z ↦ w z * ∑ a, ‖((𝒟 z - E) *ᵥ v) a‖ ^ 2) S ν)
    (hvar : ∫ z in S, w z * ∑ a, ‖((𝒟 z - E) *ᵥ v) a‖ ^ 2 ∂ν ≤ I * δ₂)
    (hd : 0 ≤ d) (hx : 0 ≤ x) (hv : ∑ a, ‖v a‖ ^ 2 = 1) (hr : ∑ a, ‖r a‖ ^ 2 ≤ x ^ 2)
    (hE : E *ᵥ v = (d : ℂ) • v + r) :
    d - x - b⁻¹ * ((d + x) ^ 2 + δ₂) ≤
        (∫ z in S, w z * ((star v ⬝ᵥ (𝒟 z *ᵥ v)).re - b⁻¹ * ∑ a, ‖(𝒟 z *ᵥ v) a‖ ^ 2) ∂ν) /
          I ∧
      (∫ z in S, w z * ∑ a, ‖(𝒟 z *ᵥ v) a‖ ^ 2 ∂ν) / I ≤ (d + x) ^ 2 + δ₂ := by
  obtain ⟨hr1, hv1, hn1, hv2⟩ :=
    setIntegral_mul_re_dotProduct_mulVec_and_sum_norm_sq hwi hI hint hmean v hvarI
  obtain ⟨hre, hsq⟩ := re_dotProduct_ge_and_sum_norm_sq_le_of_eq_smul_add hd hx hv hr hE
  have hfun : (fun z ↦ w z * ((star v ⬝ᵥ (𝒟 z *ᵥ v)).re - b⁻¹ * ∑ a, ‖(𝒟 z *ᵥ v) a‖ ^ 2)) =
      fun z ↦ w z * (star v ⬝ᵥ (𝒟 z *ᵥ v)).re - b⁻¹ * (w z * ∑ a, ‖(𝒟 z *ᵥ v) a‖ ^ 2) := by
    funext z
    ring
  have hn1' : IntegrableOn (fun z ↦ b⁻¹ * (w z * ∑ a, ‖(𝒟 z *ᵥ v) a‖ ^ 2)) S ν :=
    Integrable.const_mul hn1 _
  rw [hfun, integral_sub hr1 hn1', integral_const_mul, hv1, hv2]
  have h1 : I * (d - x) ≤ I * (star v ⬝ᵥ (E *ᵥ v)).re := mul_le_mul_of_nonneg_left hre hI0.le
  have h2 : I * ∑ a, ‖(E *ᵥ v) a‖ ^ 2 + ∫ z in S, w z * ∑ a, ‖((𝒟 z - E) *ᵥ v) a‖ ^ 2 ∂ν ≤
      I * (d + x) ^ 2 + I * δ₂ := by
    have := mul_le_mul_of_nonneg_left hsq hI0.le
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hb.le)
  constructor
  · rw [le_div_iff₀ hI0]
    linarith
  · rw [div_le_iff₀ hI0]
    linarith

/-- **The last display of Step 8 at the mode** (QED3_supplement.tex l.5338–5339,
`c(A') ≥ c_⋆ - 7 (c_⋆/28 + ℓ_⋆³ δ_⋆) - 2 δ_2` with `x = c_⋆/28 + ℓ_⋆³ δ_⋆`): with
`c_⋆ = d - d²/b`, `b ≥ 1/2`, `0 ≤ d ≤ b`, `0 ≤ x ≤ 1` and `δ_2 ≥ 0`,
`c_⋆ - 7 x - 2 δ_2 ≤ d - x - b⁻¹ ((d + x)² + δ_2)`. -/
theorem sub_seven_mul_le_of_mode {b d x δ₂ : ℝ} (hb : 1 / 2 ≤ b) (hdb : d ≤ b) (hx : 0 ≤ x)
    (hx1 : x ≤ 1) (hδ : 0 ≤ δ₂) :
    d - d ^ 2 / b - 7 * x - 2 * δ₂ ≤ d - x - b⁻¹ * ((d + x) ^ 2 + δ₂) := by
  have hb0 : 0 < b := by linarith
  have hbi : b⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hb0 (by norm_num)]
    linarith
  have hdb' : d * b⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hb0]
    exact hdb
  have e : d ^ 2 / b = b⁻¹ * d ^ 2 := by rw [div_eq_mul_inv, mul_comm]
  have f1 : x * (d * b⁻¹) ≤ x * 1 := mul_le_mul_of_nonneg_left hdb' hx
  have f2 : b⁻¹ * (x * x) ≤ 2 * (x * x) := mul_le_mul_of_nonneg_right hbi (mul_nonneg hx hx)
  have f3 : x * x ≤ x * 1 := mul_le_mul_of_nonneg_left hx1 hx
  have f4 : b⁻¹ * δ₂ ≤ 2 * δ₂ := mul_le_mul_of_nonneg_right hbi hδ
  rw [e]
  linarith

/-- **A coclosed terminal field is admissible for the variance bounds at the stop**
(QED3_supplement.tex l.5140–5141, the field `A ∈ V_t`, and (K24), l.4861–4864, l.5329–5331):
a real one-cochain `A` on `(ℤ/N)³` with `div A = 0`, mean zero in each direction and
`|curl A| ≤ P` lies in the terminal set of threshold `P`, has `dirMean A = 0` and
`|A| ≤ N^{5/2} P` on every link: the hypotheses on the field of
`exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd`. -/
theorem coclosed_mem_terminalSmall_and_abs_le {N : ℕ} [NeZero N] {P : ℝ}
    {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    (hdiv : LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0)
    (hmean : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0) (hcurl : ∀ Q, |Abelian.curl (Pi.single · 1) A Q| ≤ P) :
    A ∈ terminalSmall (Fin 3) N P ∧ dirMean A = 0 ∧
      ∀ c, |A c| ≤ (N : ℝ) ^ (5 / 2 : ℝ) * P := by
  refine ⟨hcurl, ?_, LatticeGauge.Abelian.abs_le_rpow_mul_of_divergence_eq_zero A hdiv hmean
    hcurl⟩
  funext μ
  rw [dirMean, hmean μ, mul_zero, Pi.zero_apply]

/-- **A nonzero coclosed field of mean zero with small curvature on `(ℤ/N)³`**: for `N > 1`
and `t > 0` there is a real link field `A ≠ 0` with `d^* A = 0`, mean zero in each direction and
`|dA|_∞ ≤ t`: the field `A(z, 0) = t/4 ([z_1 = 0] - [z_1 = -1])`, zero in the other directions;
its curvature does not vanish. It is the field of the joint witnesses of the Step 8 and
Step 9 frames (TowerTunedAnchor.lean, TowerDeterminantMean.lean). -/
theorem exists_ne_zero_divergence_eq_zero_abs_curl_le (N : ℕ) [NeZero N] (hN : 1 < N) {t : ℝ}
    (ht : 0 < t) :
    ∃ A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ, A ≠ 0 ∧
      LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 ∧ (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) ∧
      ∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ t := by
  have : Fact (1 < N) := ⟨hN⟩
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : Fin 3 → ZMod N, e₁ 1 = 1 :=
    ⟨Pi.single (1 : Fin 3) (1 : ZMod N), Pi.single_eq_same _ _⟩
  let φ : (Fin 3 → ZMod N) → ℝ := fun z ↦ if z 1 = 0 then 1 else 0
  let g : (Fin 3 → ZMod N) → ℝ := fun z ↦ t / 4 * (φ z - φ (z + e₁))
  let A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ := fun l ↦ if l.dir = 0 then g l.site else 0
  have ht4 : 0 < t / 4 := div_pos ht four_pos
  have hA0 : ∀ y, A ⟨y, 0⟩ = g y := fun y ↦ ite_eq_left rfl
  have hA1 : ∀ y μ, μ ≠ 0 → A ⟨y, μ⟩ = 0 := fun y μ hμ ↦ ite_eq_right hμ
  have hφ : ∀ z, φ z = 0 ∨ φ z = 1 := fun z ↦ by
    by_cases h : z 1 = 0
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  have hg : ∀ y, |g y| ≤ t / 4 := fun y ↦ by
    have h1 : |φ y - φ (y + e₁)| ≤ 1 := by
      rcases hφ y with h | h <;> rcases hφ (y + e₁) with h' | h' <;>
        rw [h, h'] <;> norm_num
    change |t / 4 * (φ y - φ (y + e₁))| ≤ t / 4
    rw [abs_mul, abs_of_pos ht4]
    exact (mul_le_mul_of_nonneg_left h1 ht4.le).trans_eq (mul_one _)
  have hAb : ∀ l, |A l| ≤ t / 4 := fun l ↦ by
    obtain ⟨y, μ⟩ := l
    by_cases hμ : μ = 0
    · subst hμ
      rw [hA0]
      exact hg y
    · rw [hA1 y μ hμ, abs_zero]
      exact ht4.le
  have hφ1 : ∀ y y' : Fin 3 → ZMod N, y 1 = y' 1 → φ y = φ y' := fun y y' h ↦ by
    change (if y 1 = 0 then (1 : ℝ) else 0) = if y' 1 = 0 then 1 else 0
    rw [h]
  have hg1 : ∀ y y' : Fin 3 → ZMod N, y 1 = y' 1 → g y = g y' := fun y y' h ↦ by
    have h2 : (y + e₁) 1 = (y' + e₁) 1 := by
      rw [Pi.add_apply, Pi.add_apply, h]
    change t / 4 * (φ y - φ (y + e₁)) = t / 4 * (φ y' - φ (y' + e₁))
    rw [hφ1 y y' h, hφ1 _ _ h2]
  have hdiv : LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 := by
    funext x
    rw [LatticeGauge.Abelian.divergence_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    by_cases hμ : μ = 0
    · subst hμ
      have hx : (x - Pi.single (0 : Fin 3) (1 : ZMod N) : Fin 3 → ZMod N) 1 = x 1 := by
        rw [Pi.sub_apply, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), sub_zero]
      change A ⟨x - Pi.single 0 1, 0⟩ - A ⟨x, 0⟩ = 0
      rw [hA0, hA0, hg1 _ x hx, sub_self]
    · rw [hA1 _ μ hμ, hA1 _ μ hμ, sub_self]
  have hshift : ∑ z, φ (z + e₁) = ∑ z, φ z := Equiv.sum_comp (Equiv.addRight e₁) φ
  have hmean : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0 := fun μ ↦ by
    by_cases hμ : μ = 0
    · subst hμ
      simp only [hA0]
      change ∑ z, t / 4 * (φ z - φ (z + e₁)) = 0
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hshift, sub_self, mul_zero]
    · exact Finset.sum_eq_zero fun z _ ↦ hA1 z μ hμ
  have hne : (1 : ZMod N) ≠ 0 := one_ne_zero
  have hφ0 : φ 0 = 1 := ite_eq_left rfl
  have hφe : φ (0 + e₁) = 0 :=
    ite_eq_right (by rw [zero_add, he₁]; exact hne)
  have hval : A ⟨0, 0⟩ = t / 4 := by
    rw [hA0]
    change t / 4 * (φ 0 - φ (0 + e₁)) = t / 4
    rw [hφ0, hφe, sub_zero, mul_one]
  refine ⟨A, fun h ↦ ?_, hdiv, hmean, fun Q ↦ ?_⟩
  · have h0 := congrFun h ⟨0, 0⟩
    rw [hval, Pi.zero_apply] at h0
    linarith
  · rw [LatticeGauge.Abelian.curl_apply]
    have h1 := abs_le.1 (hAb ⟨Q.site, Q.dir1⟩)
    have h2 := abs_le.1 (hAb ⟨Q.site + Pi.single Q.dir1 (1 : ZMod N), Q.dir2⟩)
    have h3 := abs_le.1 (hAb ⟨Q.site + Pi.single Q.dir2 (1 : ZMod N), Q.dir1⟩)
    have h4 := abs_le.1 (hAb ⟨Q.site, Q.dir2⟩)
    exact abs_le.2 ⟨by linarith [h1.1, h2.1, h3.2, h4.2], by linarith [h1.2, h2.2, h3.1, h4.1]⟩

open Extraction in
/-- **Step 8's display at the phases of the level-`k` chamber operator** (QED3_supplement.tex
l.5314–5334 with Definition qcm:rg-operators, l.8628–8735: the link phases `e^{i e B}` and the
block phases `e^{i e τ_k B}` of a real field `B` on `(ℤ/L^k N)³`, `τ_k` the nested contour sums
of `chamberSitePhase`): for odd `L`, `0 ≤ ρ ≤ 1`, `0 ≤ b ≤ 1`, `0 < μ ≤ 1`, `e ≥ 0`, `a ≥ 0`
and real link fields with `L^k |B₁ - B₂| ≤ a` on every link,
`‖D_k(B₁) - D_k(B₂)‖ ≤ 12 μ⁻² e a`: `l2_opNorm_coarseOperatorC_nestedPhase_sub_le_twelve` at the
fields `L^k B_i` in the coarse normalisation `η = L^{-k}`. -/
theorem l2_opNorm_coarseOperatorC_chamberSitePhase_sub_le {L : ℕ} [NeZero L] (hL : Odd L)
    (k N : ℕ) [NeZero N] {ρ b μ e a : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (he : 0 ≤ e) (ha : 0 ≤ a)
    (B₁ B₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ)
    (hB : ∀ l, (L : ℝ) ^ k * |B₁ l - B₂ l| ≤ a) :
    ‖coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ b μ (linkPhaseC e fun l ↦ (B₁ l : ℂ))
        (chamberSitePhase L k e fun l ↦ (B₁ l : ℂ)) -
      coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ b μ (linkPhaseC e fun l ↦ (B₂ l : ℂ))
        (chamberSitePhase L k e fun l ↦ (B₂ l : ℂ))‖ ≤ 12 * μ⁻¹ ^ 2 * (e * a) := by
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ = ((L : ℝ) ^ k)⁻¹ := by rw [Nat.cast_pow]
  have hscale : ∀ t : ℝ, e * ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * t) = e * t := fun t ↦ by
    rw [hη]
    field_simp
  have hlink : ∀ B : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ,
      linkPhaseC e (fun l ↦ (B l : ℂ)) = fun c ↦ (Circle.exp (e * ((L ^ k : ℕ) : ℝ)⁻¹ *
        (fun l ↦ (L : ℝ) ^ k * B l) (LatticeLink.equivCubicalCell.symm c)) : ℂ) := fun B ↦ by
    funext c
    rw [Circle.coe_exp, hscale, linkPhaseC]
    congr 1
    push_cast
    ring
  have hsite : ∀ B : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ,
      chamberSitePhase L k e (fun l ↦ (B l : ℂ)) = fun x ↦ Circle.toUnits (Circle.exp
        (e * ((L ^ k : ℕ) : ℝ)⁻¹ * nestedContourSumₗ (ZMod.torusCast (L ^ k * N)) L k
          (ZMod.torusLift x) fun l ↦ (L : ℝ) ^ k * B l)) := fun B ↦ by
    funext x
    ext
    have hlin : nestedContourSumₗ (ZMod.torusCast (L ^ k * N)) L k (ZMod.torusLift x)
        (fun l ↦ (L : ℝ) ^ k * B l) = (L : ℝ) ^ k *
          nestedContourSumₗ (ZMod.torusCast (L ^ k * N)) L k (ZMod.torusLift x) B := by
      rw [show (fun l ↦ (L : ℝ) ^ k * B l) = (L : ℝ) ^ k • B from rfl, map_smul, smul_eq_mul]
    simp only [chamberSitePhase, coe_expPhaseC, nestedPhaseMap_ofReal,
      LatticeLink.equivCubicalCell_symm_linkEquiv, Circle.toUnits_apply, Units.val_mk0,
      Circle.coe_exp]
    rw [hlin, hscale]
    congr 1
    push_cast
    ring
  rw [hlink, hlink, hsite, hsite]
  exact l2_opNorm_coarseOperatorC_nestedPhase_sub_le_twelve (p := ZMod.torusCast (L ^ k * N))
    (γ := chamberGamma) (w := ![6, 6 * √2, 6 * √2, 6]) (ρ := ρ)
    (β := fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x)) (η := ((L ^ k : ℕ) : ℝ)⁻¹)
    (b := b) (μ := μ) (hn := le_rfl) (hγ := isHermitian_chamberGamma)
    (hγγ := chamberGamma_mul_add_chamberGamma_mul) (hρ := hρ) (hρ1 := hρ1)
    (hw0 := fun i ↦ by fin_cases i <;> simp)
    (hwb := sum_smul_bondDirection_standard) (hw6 := by simp) (hL := hL) (hη := hη)
    (hb := hb) (hb1 := hb1) (hμ := hμ) (hμ1 := hμ1) (N := (L ^ k) ^ 3)
    (hN0 := pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (hN := card_filter_torusBlockIndex_siteCast (L ^ k) rfl) (lift := ZMod.torusLift)
    (A₁ := fun l ↦ (L : ℝ) ^ k * B₁ l) (A₂ := fun l ↦ (L : ℝ) ^ k * B₂ l) (he := he)
    (ha0 := ha) (ha := fun l ↦ by rw [← mul_sub, abs_mul, abs_of_pos hLk]; exact hB l)

/-- **The total field of the level-`k` operator of a real block field is real**
(Definition qcm:rg-operators, QED3_supplement.tex l.8628–8713, the field `𝒜 = H_k A + A_χ`):
the photon field of a real block field `A` plus the seam field of a real character is the
cast of the real field `H_k A + A_χ` (in lattice units, `chamberPhotonField`). -/
theorem chamberPhotonField_add_zero_add_chamberSeamField_eq_ofReal {L : ℕ} [NeZero L] (k N : ℕ)
    [NeZero N] (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    chamberPhotonField L k N rfl A + 0 + chamberSeamField (L ^ k * N) αχ =
      fun l ↦ ((linkTransport (towerSize_eq k) (lineLandauMinimizer L N k A) l +
        CubicalCochain.seam (n := fun _ ↦ L ^ k * N) αχ (LatticeLink.equivCubicalCell l) : ℝ) :
          ℂ) := by
  funext l
  simp only [chamberPhotonField, chamberSeamField, Pi.add_apply, add_zero]
  push_cast
  rfl

/-- **The distance of two photon fields at the stop** (QED3_supplement.tex l.5329–5333, the
bound on `|𝒜' - Ω|_∞` with `𝒜' = H_k A + c_θ`, `Ω = c_π`): for the kernel bound
`L^k |H_k B| ≤ C₀ β` of every coarse field with `|B| ≤ β` (the bound of the terminal constant,
l.5329), a coarse field `A` with `|A| ≤ σ` and constant fields `c`, `c'` with
`|c μ - c' μ| ≤ δ_c`, `L^k |H_k (A + c) - H_k c'| ≤ C₀ σ + δ_c` on every fine link
(`H_k c = L^{-k} c`, `lineLandauMinimizer_dirConst`). -/
theorem mul_abs_linkTransport_lineLandauMinimizer_add_dirConst_sub_le {L : ℕ} [NeZero L]
    (k N : ℕ) [NeZero N] {C₀ σ δc : ℝ}
    (hC₀ : ∀ (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (β : ℝ), (∀ c, |B c| ≤ β) →
      ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L N k B l| ≤ C₀ * β)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (hA : ∀ c, |A c| ≤ σ) (c c' : Fin 3 → ℝ)
    (hc : ∀ μ, |c μ - c' μ| ≤ δc) (l : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3)) :
    (L : ℝ) ^ k * |linkTransport (towerSize_eq k)
        (lineLandauMinimizer L N k (A + fun m ↦ c m.dir)) l -
      linkTransport (towerSize_eq k) (lineLandauMinimizer L N k (fun m ↦ c' m.dir)) l| ≤
      C₀ * σ + δc := by
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  set Y : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ :=
    lineLandauMinimizer L N k A + fun m ↦ ((L : ℝ) ^ k)⁻¹ * (c m.dir - c' m.dir) with hY
  have hsplit : lineLandauMinimizer L N k (A + fun m ↦ c m.dir) -
      lineLandauMinimizer L N k (fun m ↦ c' m.dir) = Y := by
    rw [map_add, lineLandauMinimizer_dirConst, lineLandauMinimizer_dirConst, hY]
    funext m
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have e1 := congrFun (map_sub (linkTransport (towerSize_eq (L := L) (N := N) k))
    (lineLandauMinimizer L N k (A + fun m ↦ c m.dir))
    (lineLandauMinimizer L N k (fun m ↦ c' m.dir))) l
  rw [Pi.sub_apply, hsplit] at e1
  rw [← e1]
  have hb : ∀ m, |Y m| ≤ ((L : ℝ) ^ k)⁻¹ * (C₀ * σ + δc) := fun m ↦ by
    have h1 := hC₀ A σ hA m
    have h2 : |((L : ℝ) ^ k)⁻¹ * (c m.dir - c' m.dir)| ≤ ((L : ℝ) ^ k)⁻¹ * δc := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hLk)]
      exact mul_le_mul_of_nonneg_left (hc m.dir) (inv_nonneg.2 hLk.le)
    have h3 : |lineLandauMinimizer L N k A m| ≤ ((L : ℝ) ^ k)⁻¹ * (C₀ * σ) := by
      rw [le_inv_mul_iff₀ hLk]
      exact h1
    calc |Y m| ≤ |lineLandauMinimizer L N k A m| +
          |((L : ℝ) ^ k)⁻¹ * (c m.dir - c' m.dir)| := by
          rw [hY, Pi.add_apply]
          exact abs_add_le _ _
      _ ≤ ((L : ℝ) ^ k)⁻¹ * (C₀ * σ) + ((L : ℝ) ^ k)⁻¹ * δc := add_le_add h3 h2
      _ = ((L : ℝ) ^ k)⁻¹ * (C₀ * σ + δc) := by ring
  have h := abs_linkTransport_le (towerSize_eq k) Y hb l
  calc (L : ℝ) ^ k * |linkTransport (towerSize_eq k) Y l|
      ≤ (L : ℝ) ^ k * (((L : ℝ) ^ k)⁻¹ * (C₀ * σ + δc)) :=
        mul_le_mul_of_nonneg_left h hLk.le
    _ = C₀ * σ + δc := by
        rw [← mul_assoc, mul_inv_cancel₀ hLk.ne', one_mul]

/-- **The mode numbers of Step 8** (QED3_supplement.tex l.4424, `d_⋆ = (b_⋆⁻¹ + μ_⋆⁻¹)⁻¹`, and
l.4644, `c_⋆ ≥ d_⋆/3`, with `c_⋆ = d_⋆ - d_⋆²/b_⋆`): for `b > 0` and `0 < μ ≤ 2 b`, the number
`d = (b⁻¹ + μ⁻¹)⁻¹` satisfies `0 ≤ d ≤ b` and `d/3 ≤ d - d²/b`. -/
theorem div_three_le_sub_sq_div_inv_add_inv {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ)
    (hμb : μ ≤ 2 * b) :
    0 ≤ (b⁻¹ + μ⁻¹)⁻¹ ∧ (b⁻¹ + μ⁻¹)⁻¹ ≤ b ∧
      (b⁻¹ + μ⁻¹)⁻¹ / 3 ≤ (b⁻¹ + μ⁻¹)⁻¹ - (b⁻¹ + μ⁻¹)⁻¹ ^ 2 / b := by
  have hd : (b⁻¹ + μ⁻¹)⁻¹ = b * μ / (b + μ) := by rw [inv_add_inv hb.ne' hμ.ne', inv_div]
  have hbμ : 0 < b + μ := by linarith
  rw [hd]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hbμ]
    nlinarith
  · have key : b * μ / (b + μ) - (b * μ / (b + μ)) ^ 2 / b - b * μ / (b + μ) / 3 =
        b * μ * (2 * b - μ) / (3 * (b + μ) ^ 2) := by
      field_simp
      ring
    have h0 : 0 ≤ b * μ * (2 * b - μ) / (3 * (b + μ) ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg hb.le hμ.le) (by linarith)) (by positivity)
    linarith

/-- **Step 8 of Proposition 6.2 at a weighted law** (QED3_supplement.tex l.5326–5341): let the
weight `w ≥ 0` be integrable on `S` with `I = ∫_S w > 0`, let the weighted entries of `𝒟` be
integrable with means `I (D₁ - K)` (Step 1 (ii), l.5167–5168: `𝖤^{A'} 𝒟 = D_{k⋆}(𝒜') - K_E`), with
`∑ |K_{ac}| ≤ κ`, and let `∫_S w ‖(𝒟 - 𝖤 𝒟) v‖² ≤ I δ_2` at a unit vector `v` with entries of
modulus at most `1`. If `D₀ v = d v` (`D_{k⋆}(Ω) Ψ_u = d_⋆ Ψ_u`), `‖(D₁ - D₀) v‖ ≤ y ≤ c_⋆/28`
with `c_⋆ = d - d²/b` (the display `12 μ_⋆⁻² · 2 r_1 ≤ c_⋆/28`), `b ≥ 1/2`, `0 ≤ d ≤ min b 1`,
`c_⋆ ≥ d/3`, and the sizes of Step 9 of the proof of Theorem 5.16 hold
(`κ ≤ 10⁻⁵ e^{3/4-10ε} d`, `δ_2 ≤ 10⁻⁶ e^{5/4-12ε} d²`, `0 ≤ e ≤ 1`, `ε ≤ 1/200`), then the
reading `c = I⁻¹ ∫_S w (Re (v, 𝒟 v) - b⁻¹ ‖𝒟 v‖²)` is at least `c_⋆/2` and
`I⁻¹ ∫_S w ‖𝒟 v‖² ≤ 2` (l.5338–5341). Proof: `(D₁ - K) v = d v + r` with
`‖r‖ ≤ y + κ ≤ c_⋆/28 + κ`; then `sub_le_reading_and_le_of_mode`, `sub_seven_mul_le_of_mode`
and `half_le_of_stepEight`. -/
theorem half_le_reading_and_le_two_of_mode {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {ν : Measure Ω} {S : Set Ω} {w : Ω → ℝ} {𝒟 : Ω → Matrix ι ι ℂ} {D₁ D₀ K : Matrix ι ι ℂ}
    {v : ι → ℂ} {I b d y κ δ₂ e ε : ℝ} (hw0 : ∀ z, 0 ≤ w z) (hwi : IntegrableOn w S ν)
    (hI : ∫ z in S, w z ∂ν = I) (hI0 : 0 < I)
    (hint : ∀ a c, IntegrableOn (fun z ↦ (w z : ℂ) * 𝒟 z a c) S ν)
    (hmean : ∀ a c, ∫ z in S, (w z : ℂ) * 𝒟 z a c ∂ν = (I : ℂ) * (D₁ - K) a c)
    (hvarI : IntegrableOn (fun z ↦ w z * ∑ a, ‖((𝒟 z - (D₁ - K)) *ᵥ v) a‖ ^ 2) S ν)
    (hvar : ∫ z in S, w z * ∑ a, ‖((𝒟 z - (D₁ - K)) *ᵥ v) a‖ ^ 2 ∂ν ≤ I * δ₂)
    (hv : ∑ a, ‖v a‖ ^ 2 = 1) (hv1 : ∀ a, ‖v a‖ ≤ 1) (hD₀ : D₀ *ᵥ v = (d : ℂ) • v)
    (hD : ∑ a, ‖((D₁ - D₀) *ᵥ v) a‖ ^ 2 ≤ y ^ 2) (hy0 : 0 ≤ y) (hK : ∑ a, ∑ c, ‖K a c‖ ≤ κ)
    (hb : 1 / 2 ≤ b) (hd0 : 0 ≤ d) (hdb : d ≤ b) (hd1 : d ≤ 1) (hcs : d / 3 ≤ d - d ^ 2 / b)
    (hy : y ≤ (d - d ^ 2 / b) / 28) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hε : ε ≤ 1 / 200)
    (hκ : κ ≤ 1 / 100000 * e ^ (3 / 4 - 10 * ε) * d)
    (hδ₂ : δ₂ ≤ 1 / 1000000 * e ^ (5 / 4 - 12 * ε) * d ^ 2) :
    (d - d ^ 2 / b) / 2 ≤
        (∫ z in S, w z * ((star v ⬝ᵥ (𝒟 z *ᵥ v)).re - b⁻¹ * ∑ a, ‖(𝒟 z *ᵥ v) a‖ ^ 2) ∂ν) / I ∧
      (∫ z in S, w z * ∑ a, ‖(𝒟 z *ᵥ v) a‖ ^ 2 ∂ν) / I ≤ 2 := by
  have hb0 : 0 < b := by linarith
  have hκ0 : 0 ≤ κ :=
    (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun c _ ↦ norm_nonneg (K a c)).trans hK
  have hδ0 : 0 ≤ δ₂ := by
    have h0 : 0 ≤ ∫ z in S, w z * ∑ a, ‖((𝒟 z - (D₁ - K)) *ᵥ v) a‖ ^ 2 ∂ν :=
      integral_nonneg fun z ↦ mul_nonneg (hw0 z) (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact h0.trans hvar) hI0
  have hcs1 : d - d ^ 2 / b ≤ d := by
    have : 0 ≤ d ^ 2 / b := div_nonneg (sq_nonneg d) hb0.le
    linarith
  have hcs0 : 0 ≤ d - d ^ 2 / b := by linarith
  have hp1 : e ^ (3 / 4 - 10 * ε) ≤ 1 := Real.rpow_le_one he0 he1 (by linarith)
  have hp2 : e ^ (5 / 4 - 12 * ε) ≤ 1 := Real.rpow_le_one he0 he1 (by linarith)
  have hκ1 : κ ≤ 1 / 100000 := by
    calc κ ≤ 1 / 100000 * e ^ (3 / 4 - 10 * ε) * d := hκ
      _ = 1 / 100000 * (e ^ (3 / 4 - 10 * ε) * d) := by ring
      _ ≤ 1 / 100000 * 1 := mul_le_mul_of_nonneg_left
          ((mul_le_mul hp1 hd1 hd0 zero_le_one).trans_eq (mul_one 1)) (by norm_num)
      _ = 1 / 100000 := mul_one _
  have hδ1 : δ₂ ≤ 1 / 1000000 := by
    calc δ₂ ≤ 1 / 1000000 * e ^ (5 / 4 - 12 * ε) * d ^ 2 := hδ₂
      _ = 1 / 1000000 * (e ^ (5 / 4 - 12 * ε) * d ^ 2) := by ring
      _ ≤ 1 / 1000000 * 1 :=
          mul_le_mul_of_nonneg_left ((mul_le_mul hp2 (pow_le_one₀ hd0 hd1) (sq_nonneg d)
            zero_le_one).trans_eq (mul_one 1)) (by norm_num)
      _ = 1 / 1000000 := mul_one _
  have hx0 : 0 ≤ (d - d ^ 2 / b) / 28 + κ := add_nonneg (div_nonneg hcs0 (by norm_num)) hκ0
  have hx1 : (d - d ^ 2 / b) / 28 + κ ≤ 1 := by linarith
  -- the residual `r = (D₁ - D₀) v - K v` of the mode
  have hE : (D₁ - K) *ᵥ v = (d : ℂ) • v + ((D₁ - D₀) *ᵥ v - K *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, hD₀]
    abel
  have ht : ∀ a, ‖(K *ᵥ v) a‖ ≤ ∑ c, ‖K a c‖ := fun a ↦ by
    calc ‖(K *ᵥ v) a‖ = ‖∑ c, K a c * v c‖ := rfl
      _ ≤ ∑ c, ‖K a c * v c‖ := norm_sum_le _ _
      _ ≤ ∑ c, ‖K a c‖ := Finset.sum_le_sum fun c _ ↦ by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hv1 c)
  have hT0 : 0 ≤ ∑ a, ∑ c, ‖K a c‖ :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun c _ ↦ norm_nonneg (K a c)
  have hq : ∑ a, ‖(K *ᵥ v) a‖ ^ 2 ≤ κ ^ 2 := by
    calc ∑ a, ‖(K *ᵥ v) a‖ ^ 2 ≤ ∑ a, ‖(K *ᵥ v) a‖ * ∑ a, ∑ c, ‖K a c‖ :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [sq]
            exact mul_le_mul_of_nonneg_left ((ht a).trans (Finset.single_le_sum
              (f := fun a ↦ ∑ c, ‖K a c‖) (fun a _ ↦ Finset.sum_nonneg fun c _ ↦
                norm_nonneg (K a c)) (Finset.mem_univ a))) (norm_nonneg _)
      _ = (∑ a, ‖(K *ᵥ v) a‖) * ∑ a, ∑ c, ‖K a c‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ a, ∑ c, ‖K a c‖) * ∑ a, ∑ c, ‖K a c‖ :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun a _ ↦ ht a) hT0
      _ ≤ κ ^ 2 := by
          rw [sq]
          exact mul_le_mul hK hK hT0 hκ0
  have hpq0 : 0 ≤ ∑ a, ‖((D₁ - D₀) *ᵥ v) a‖ * ‖(K *ᵥ v) a‖ :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpq : ∑ a, ‖((D₁ - D₀) *ᵥ v) a‖ * ‖(K *ᵥ v) a‖ ≤ y * κ := by
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ ‖((D₁ - D₀) *ᵥ v) a‖)
      (fun a ↦ ‖(K *ᵥ v) a‖)
    have h2 : (∑ a, ‖((D₁ - D₀) *ᵥ v) a‖ * ‖(K *ᵥ v) a‖) ^ 2 ≤ (y * κ) ^ 2 := by
      rw [mul_pow]
      exact hcs2.trans (mul_le_mul hD hq (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)
        (sq_nonneg y))
    exact (sq_le_sq₀ hpq0 (mul_nonneg hy0 hκ0)).1 h2
  have hr : ∑ a, ‖((D₁ - D₀) *ᵥ v - K *ᵥ v) a‖ ^ 2 ≤ ((d - d ^ 2 / b) / 28 + κ) ^ 2 := by
    have hpt : ∀ a, ‖((D₁ - D₀) *ᵥ v - K *ᵥ v) a‖ ^ 2 ≤ ‖((D₁ - D₀) *ᵥ v) a‖ ^ 2 +
        2 * (‖((D₁ - D₀) *ᵥ v) a‖ * ‖(K *ᵥ v) a‖) + ‖(K *ᵥ v) a‖ ^ 2 := fun a ↦ by
      calc ‖((D₁ - D₀) *ᵥ v - K *ᵥ v) a‖ ^ 2
          = ‖((D₁ - D₀) *ᵥ v) a - (K *ᵥ v) a‖ ^ 2 := rfl
        _ ≤ (‖((D₁ - D₀) *ᵥ v) a‖ + ‖(K *ᵥ v) a‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        _ = _ := by ring
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hpt a
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hyk : (y + κ) ^ 2 ≤ ((d - d ^ 2 / b) / 28 + κ) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hy0 hκ0) (by linarith) 2
    have hexp : (y + κ) ^ 2 = y ^ 2 + 2 * (y * κ) + κ ^ 2 := by ring
    linarith [hsum, hD, hq, hpq, hyk, hexp]
  obtain ⟨hlow, hup⟩ := sub_le_reading_and_le_of_mode hwi hI hI0 hb0 hint hmean hvarI hvar hd0
    hx0 hv hr hE
  have h7 := sub_seven_mul_le_of_mode hb hdb hx0 hx1 hδ0
  refine ⟨half_le_of_stepEight he0 he1 hε hd0 hd1 hcs hκ hδ₂ (h7.trans hlow), hup.trans ?_⟩
  have hdx : d + ((d - d ^ 2 / b) / 28 + κ) ≤ 1 + 1 / 28 + 1 / 100000 := by linarith
  have hsq := pow_le_pow_left₀ (add_nonneg hd0 hx0) hdx 2
  have hnum : ((1 : ℝ) + 1 / 28 + 1 / 100000) ^ 2 + 1 / 1000000 ≤ 2 := by norm_num
  linarith

open Extraction in
/-- **Step 8's display at the stop, read on a vector** (QED3_supplement.tex l.5326–5336:
`D_{k⋆}(𝒜')` differs in norm from `D_{k⋆}(Ω)` by at most `12 μ_⋆⁻² e_⋆ |𝒜' - Ω|_∞`, at
`𝒜' = H_k (A + c)` and `Ω = H_k c'`): for odd `L`, `0 ≤ ρ ≤ 1`, `0 ≤ b ≤ 1`, `0 < μ ≤ 1`,
`e ≥ 0`, the kernel bound `L^k |H_k B| ≤ C₀ |B|_∞`, a coarse field with `|A| ≤ σ` and
constants with `|c - c'| ≤ δ_c`, the level-`k` chamber operators of the two fields with the
same character satisfy `‖(D_k(𝒜') - D_k(Ω)) v‖² ≤ (12 μ⁻² e (C₀ σ + δ_c))² ‖v‖²`: the field
distance `mul_abs_linkTransport_lineLandauMinimizer_add_dirConst_sub_le` in the display
`l2_opNorm_coarseOperatorC_chamberSitePhase_sub_le`. -/
theorem sum_norm_coarseOperatorC_chamberPhotonField_add_dirConst_sub_mulVec_sq_le {L : ℕ}
    [NeZero L] (hL : Odd L) (k N : ℕ) [NeZero N] {ρ b μ e C₀ σ δc : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (he : 0 ≤ e)
    (hC₀ : ∀ (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (β : ℝ), (∀ c, |B c| ≤ β) →
      ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L N k B l| ≤ C₀ * β)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (hA : ∀ c, |A c| ≤ σ) (c c' : Fin 3 → ℝ)
    (hc : ∀ i, |c i - c' i| ≤ δc) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) :
    ∑ i, ‖((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (linkPhaseC e (chamberPhotonField L k N rfl (A + fun m ↦ c m.dir) + 0 +
          chamberSeamField (L ^ k * N) αχ))
        (chamberSitePhase L k e (chamberPhotonField L k N rfl (A + fun m ↦ c m.dir) + 0 +
          chamberSeamField (L ^ k * N) αχ)) -
      coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (linkPhaseC e (chamberPhotonField L k N rfl (fun m ↦ c' m.dir) + 0 +
          chamberSeamField (L ^ k * N) αχ))
        (chamberSitePhase L k e (chamberPhotonField L k N rfl (fun m ↦ c' m.dir) + 0 +
          chamberSeamField (L ^ k * N) αχ))) *ᵥ v) i‖ ^ 2 ≤
      (12 * μ⁻¹ ^ 2 * (e * (C₀ * σ + δc))) ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have hLk : (0 : ℝ) ≤ (L : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg L) k
  have hdist := mul_abs_linkTransport_lineLandauMinimizer_add_dirConst_sub_le k N hC₀ A hA c c'
    hc
  have ha : 0 ≤ C₀ * σ + δc := (mul_nonneg hLk (abs_nonneg _)).trans (hdist ⟨0, 0⟩)
  rw [chamberPhotonField_add_zero_add_chamberSeamField_eq_ofReal,
    chamberPhotonField_add_zero_add_chamberSeamField_eq_ofReal]
  have hop := l2_opNorm_coarseOperatorC_chamberSitePhase_sub_le hL k N hρ hρ1 hb hb1 hμ hμ1 he
    ha (fun l ↦ linkTransport (towerSize_eq k) (lineLandauMinimizer L N k (A + fun m ↦ c m.dir))
      l + CubicalCochain.seam (n := fun _ ↦ L ^ k * N) αχ (LatticeLink.equivCubicalCell l))
    (fun l ↦ linkTransport (towerSize_eq k) (lineLandauMinimizer L N k (fun m ↦ c' m.dir)) l +
      CubicalCochain.seam (n := fun _ ↦ L ^ k * N) αχ (LatticeLink.equivCubicalCell l))
    (fun l ↦ by
      simp only [add_sub_add_right_eq_sub]
      exact hdist l)
  exact (Matrix.sum_norm_mulVec_sq_le _ v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hop 2) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))

end AbelianGauge

/-! ### Witnesses -/

/-- WITNESS (the hypotheses of `AbelianGauge.sub_le_reading_and_le_of_mode` at non-constant
data): on `Bool` with the point mass at `true` and the non-constant weight `(1, 2)`,
`𝒟 = E = 2` on `Unit`, `v = 1`, `r = 0`, `d = 2`, `x = 0`, `δ₂ = 0`, `b = 1`, `I = 2`; every
premise is discharged and the reading bound is `d - x - b⁻¹ ((d + x)² + δ₂) = -2`. -/
example : (2 : ℝ) - 0 - (1 : ℝ)⁻¹ * ((2 + 0) ^ 2 + 0) ≤
    (∫ z in (Set.univ : Set Bool), (if z then (2 : ℝ) else 1) *
      ((star (fun _ : Unit ↦ (1 : ℂ)) ⬝ᵥ (Matrix.of (fun _ _ ↦ (2 : ℂ) : Unit → Unit → ℂ) *ᵥ
        fun _ ↦ 1)).re - (1 : ℝ)⁻¹ * ∑ a, ‖((Matrix.of (fun _ _ ↦ (2 : ℂ) : Unit → Unit → ℂ) *ᵥ
        fun _ ↦ 1) a)‖ ^ 2) ∂(MeasureTheory.Measure.dirac true)) / 2 := by
  have hR : (MeasureTheory.Measure.dirac true).restrict (Set.univ : Set Bool) =
      MeasureTheory.Measure.dirac true := MeasureTheory.Measure.restrict_univ
  refine (AbelianGauge.sub_le_reading_and_le_of_mode (ν := MeasureTheory.Measure.dirac true)
    (S := Set.univ) (w := fun z ↦ if z then (2 : ℝ) else 1)
    (𝒟 := fun _ ↦ Matrix.of fun _ _ ↦ (2 : ℂ)) (E := Matrix.of fun _ _ ↦ (2 : ℂ))
    (v := fun _ ↦ 1) (r := 0)
    (I := 2) (b := 1) (d := 2) (x := 0) (δ₂ := 0) Integrable.of_finite ?_ two_pos one_pos
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ ?_) Integrable.of_finite ?_ zero_le_two le_rfl ?_ ?_
    ?_).1
  · rw [hR, MeasureTheory.integral_dirac]
    simp
  · rw [hR, MeasureTheory.integral_dirac]
    norm_num
  · rw [hR, MeasureTheory.integral_dirac, sub_self]
    simp
  · simp
  · simp
  · funext a
    simp [Matrix.mulVec, dotProduct]

/-- WITNESS (the hypotheses of
`AbelianGauge.mul_abs_linkTransport_lineLandauMinimizer_add_dirConst_sub_le` at every field):
the kernel premise holds at the constant of `exists_mul_abs_lineLandauMinimizer_le`, so at
`L = 3`, `k = 2`, `N = 3` there is `C₀` with
`9 |H_2 (A + c) - H_2 c'| ≤ C₀ ∑ |A| + ∑ |c - c'|` for every field `A` and all constants `c`,
`c'`. -/
example : ∃ C₀ : ℝ, ∀ (A : LatticeGauge.LatticeLink (Fin 3 → ZMod 3) (Fin 3) → ℝ)
    (c c' : Fin 3 → ℝ) (l : LatticeGauge.LatticeLink (Fin 3 → ZMod (3 ^ 2 * 3)) (Fin 3)),
    (3 : ℝ) ^ 2 * |LatticeGauge.Abelian.linkTransport (LatticeGauge.towerSize_eq 2)
        (LatticeGauge.Abelian.lineLandauMinimizer 3 3 2 (A + fun m ↦ c m.dir)) l -
      LatticeGauge.Abelian.linkTransport (LatticeGauge.towerSize_eq 2)
        (LatticeGauge.Abelian.lineLandauMinimizer 3 3 2 (fun m ↦ c' m.dir)) l| ≤
      C₀ * ∑ m, |A m| + ∑ μ, |c μ - c' μ| := by
  obtain ⟨C, -, hC⟩ := LatticeGauge.Abelian.exists_mul_abs_lineLandauMinimizer_le (Fin 3)
  refine ⟨C, fun A c c' l ↦ ?_⟩
  have h := AbelianGauge.mul_abs_linkTransport_lineLandauMinimizer_add_dirConst_sub_le (L := 3)
    2 3 (fun B β hB ↦ hC 3 2 3 B β hB) A
    (fun m ↦ Finset.single_le_sum (fun i _ ↦ abs_nonneg (A i)) (Finset.mem_univ m)) c c'
    (fun μ ↦ Finset.single_le_sum (fun i _ ↦ abs_nonneg (c i - c' i)) (Finset.mem_univ μ)) l
  exact_mod_cast h

/-- WITNESS (the hypotheses of `AbelianGauge.div_three_le_sub_sq_div_inv_add_inv`): at `b = 1`
and `μ = 1/2`, `d = 1/3` and `d/3 = 1/9 ≤ d - d² = 2/9`. -/
example : ((1 : ℝ)⁻¹ + (1 / 2)⁻¹)⁻¹ / 3 ≤ ((1 : ℝ)⁻¹ + (1 / 2)⁻¹)⁻¹ -
    ((1 : ℝ)⁻¹ + (1 / 2)⁻¹)⁻¹ ^ 2 / 1 :=
  (AbelianGauge.div_three_le_sub_sq_div_inv_add_inv one_pos (by norm_num) (by norm_num)).2.2

/-- WITNESS (the hypotheses of `AbelianGauge.half_le_reading_and_le_two_of_mode` at
non-constant data): on `Bool` with the point mass at `true` and the non-constant weight `(1, 2)`,
`𝒟 = D₁ = D₀ = 1/2` on `Unit`, `K = 0`, `v = 1`, `d = 1/2`, `b = 1`, `y = κ = δ₂ = 0`, `e = 1`,
`ε = 0`, `I = 2`: every premise is discharged; the reading is `1/4 ≥ c_⋆/2 = 1/8`. -/
example : ((1 / 2 : ℝ) - (1 / 2) ^ 2 / 1) / 2 ≤
      (∫ z in (Set.univ : Set Bool), (if z then (2 : ℝ) else 1) *
        ((star (fun _ : Unit ↦ (1 : ℂ)) ⬝ᵥ ((Matrix.of fun _ _ ↦ (1 / 2 : ℂ) :
          Matrix Unit Unit ℂ) *ᵥ fun _ ↦ 1)).re - (1 : ℝ)⁻¹ * ∑ a, ‖((Matrix.of fun _ _ ↦
            (1 / 2 : ℂ) : Matrix Unit Unit ℂ) *ᵥ fun _ ↦ 1) a‖ ^ 2)
        ∂(MeasureTheory.Measure.dirac true)) / 2 ∧
    (∫ z in (Set.univ : Set Bool), (if z then (2 : ℝ) else 1) * ∑ a, ‖((Matrix.of fun _ _ ↦
        (1 / 2 : ℂ) : Matrix Unit Unit ℂ) *ᵥ fun _ ↦ 1) a‖ ^ 2
      ∂(MeasureTheory.Measure.dirac true)) / 2 ≤ 2 := by
  have hR : (MeasureTheory.Measure.dirac true).restrict (Set.univ : Set Bool) =
      MeasureTheory.Measure.dirac true := MeasureTheory.Measure.restrict_univ
  have hD : (Matrix.of fun _ _ ↦ (1 / 2 : ℂ) : Matrix Unit Unit ℂ) *ᵥ (fun _ ↦ (1 : ℂ)) =
      (((1 / 2 : ℝ)) : ℂ) • fun _ ↦ 1 := by
    funext a
    simp [Matrix.mulVec, dotProduct]
  exact AbelianGauge.half_le_reading_and_le_two_of_mode
    (ν := MeasureTheory.Measure.dirac true) (S := Set.univ)
    (w := fun z ↦ if z then (2 : ℝ) else 1) (𝒟 := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 2 : ℂ))
    (D₁ := Matrix.of fun _ _ ↦ (1 / 2 : ℂ)) (D₀ := Matrix.of fun _ _ ↦ (1 / 2 : ℂ)) (K := 0)
    (v := fun _ ↦ 1) (I := 2) (b := 1) (d := 1 / 2) (y := 0) (κ := 0) (δ₂ := 0) (e := 1)
    (ε := 0) (fun z ↦ by cases z <;> norm_num) Integrable.of_finite
    (by rw [hR, MeasureTheory.integral_dirac]; simp) two_pos (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ by rw [hR, MeasureTheory.integral_dirac]; norm_num) Integrable.of_finite
    (by rw [hR, MeasureTheory.integral_dirac]; simp) (by simp) (by simp) hD (by simp) le_rfl
    (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by positivity) (by positivity)

open AbelianGauge Extraction in
/-- WITNESS (the hypotheses of
`AbelianGauge.sum_norm_coarseOperatorC_chamberPhotonField_add_dirConst_sub_mulVec_sq_le` at every
field): at `ρ = b = μ = e = 1` the kernel premise holds at the constant of
`exists_mul_abs_lineLandauMinimizer_le`, `σ = ∑ |A|` and `δ_c = ∑ |c - c'|`, for every odd `L`,
`k`, `N`, field `A`, constants `c`, `c'`, character and vector. -/
example {L : ℕ} [NeZero L] (hL : Odd L) (k N : ℕ) [NeZero N]
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    ∃ C₀ : ℝ, ∀ (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (c c' : Fin 3 → ℝ)
      (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ),
      ∑ i, ‖((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] 1 (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ 1 1
          (linkPhaseC 1 (chamberPhotonField L k N rfl (A + fun m ↦ c m.dir) + 0 +
            chamberSeamField (L ^ k * N) αχ))
          (chamberSitePhase L k 1 (chamberPhotonField L k N rfl (A + fun m ↦ c m.dir) + 0 +
            chamberSeamField (L ^ k * N) αχ)) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] 1 (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ 1 1
          (linkPhaseC 1 (chamberPhotonField L k N rfl (fun m ↦ c' m.dir) + 0 +
            chamberSeamField (L ^ k * N) αχ))
          (chamberSitePhase L k 1 (chamberPhotonField L k N rfl (fun m ↦ c' m.dir) + 0 +
            chamberSeamField (L ^ k * N) αχ))) *ᵥ v) i‖ ^ 2 ≤
        (12 * (1 : ℝ)⁻¹ ^ 2 * (1 * (C₀ * ∑ m, |A m| + ∑ i, |c i - c' i|))) ^ 2 *
          ∑ i, ‖v i‖ ^ 2 := by
  obtain ⟨C, -, hC⟩ := exists_mul_abs_lineLandauMinimizer_le (Fin 3)
  exact ⟨C, fun A c c' v ↦ sum_norm_coarseOperatorC_chamberPhotonField_add_dirConst_sub_mulVec_sq_le
    hL k N zero_le_one le_rfl zero_le_one le_rfl one_pos le_rfl zero_le_one
    (fun B β hB ↦ hC L k N B β hB) A
    (fun m ↦ Finset.single_le_sum (fun i _ ↦ abs_nonneg (A i)) (Finset.mem_univ m)) c c'
    (fun i ↦ Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j - c' j)) (Finset.mem_univ i)) αχ v⟩

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.integrableOn_and_setIntegral_ofReal_mul_dotProduct_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.integrableOn_and_setIntegral_ofReal_mul_dotProduct_mulVec

/-- info:
'AbelianGauge.re_star_dotProduct_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.re_star_dotProduct_self

/-- info:
'AbelianGauge.sq_norm_eq_sq_norm_sub_add_two_mul_re'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sq_norm_eq_sq_norm_sub_add_two_mul_re

/-- info:
'AbelianGauge.setIntegral_mul_re_dotProduct_mulVec_and_sum_norm_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.setIntegral_mul_re_dotProduct_mulVec_and_sum_norm_sq

/-- info:
'AbelianGauge.re_dotProduct_ge_and_sum_norm_sq_le_of_eq_smul_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.re_dotProduct_ge_and_sum_norm_sq_le_of_eq_smul_add

/-- info:
'AbelianGauge.sub_le_reading_and_le_of_mode'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sub_le_reading_and_le_of_mode

/-- info:
'AbelianGauge.sub_seven_mul_le_of_mode'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sub_seven_mul_le_of_mode

/-- info:
'AbelianGauge.coclosed_mem_terminalSmall_and_abs_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.coclosed_mem_terminalSmall_and_abs_le

/-- info:
'AbelianGauge.exists_ne_zero_divergence_eq_zero_abs_curl_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_ne_zero_divergence_eq_zero_abs_curl_le

/-- info:
'AbelianGauge.l2_opNorm_coarseOperatorC_chamberSitePhase_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.l2_opNorm_coarseOperatorC_chamberSitePhase_sub_le

/-- info:
'AbelianGauge.chamberPhotonField_add_zero_add_chamberSeamField_eq_ofReal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberPhotonField_add_zero_add_chamberSeamField_eq_ofReal

/-- info:
'AbelianGauge.mul_abs_linkTransport_lineLandauMinimizer_add_dirConst_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.mul_abs_linkTransport_lineLandauMinimizer_add_dirConst_sub_le

/-- info:
'AbelianGauge.div_three_le_sub_sq_div_inv_add_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.div_three_le_sub_sq_div_inv_add_inv

/-- info:
'AbelianGauge.half_le_reading_and_le_two_of_mode'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.half_le_reading_and_le_two_of_mode

/-- info:
'AbelianGauge.sum_norm_coarseOperatorC_chamberPhotonField_add_dirConst_sub_mulVec_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_norm_coarseOperatorC_chamberPhotonField_add_dirConst_sub_mulVec_sq_le
