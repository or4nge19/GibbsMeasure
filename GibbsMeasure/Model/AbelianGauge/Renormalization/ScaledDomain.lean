/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallPolymerRepresentative
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallPolymerGeometry
public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanScale

/-!
# The scaled connection domains

The connection scaling of [RN1, §4] (eq:rg-connection-scaling) on the native tori. A level-`k+1`
field on `(ℤ/L n N')^ι` at scale `L n` and the scaled level-`k` field on `(ℤ/n (L N'))^ι` at scale
`n` live on the same sites. The identification is the carrier's one relabelling `siteCast`
(`MeanScale`), on links `LatticeLink.congr (siteCast h) (Equiv.refl ι)`. In the scale-`n`
normalization of `IsLocallyRegular` (a field carries `n⁻¹` times the physical field), the scaled
field `𝒜_L(b) = L^{-1/2} 𝒜(b / L)` is `L^{1/2} 𝒜` read through `siteCast`.

* `IsLocallyRegular.smul_of_mul`, `IsDifferenceBounded.smul_of_mul`: a change of scale from
  `L n` to `n` multiplies the three bounds by `|c| / L`, `|c| / L²` and `|c| L^{-θ} / L²`
  (`‖A_L‖_∞ = L^{-1/2} ‖A‖_∞`, `‖∂A_L‖_∞ = L^{-3/2} ‖∂A‖_∞`,
  `‖δ_α ∂A_L‖_∞ ≤ L^{-3/2-α} ‖δ_α ∂A‖_∞` for `c = L^{1/2}`).
* `IsLocallyRegular.comp_siteCast_symm`, `IsDifferenceBounded.comp_siteCast_symm`,
  `gradient_comp_siteCast_symm`: invariance under `siteCast`.
* `torusBlockIndex_siteCast_symm`, `siteCast_symm_mem_torusBlockBall`: the block of side `L n` is
  the block of side `L` of the block of side `n`, so the scaled enlarged coarse cube contains the
  enlarged fine cube (`(⌊M / 2⌋ + R₀) / L + 1 ≤ R'`; for `R' = L M` this holds at `R₀ = L M`).
* `IsLocallyGaugeRegular.scaled`: the gauge domain `R̃_{k+1}` scales into `R̃_k` with the scaled
  real gauge as the fine representative.
* `AbelianGauge.Extraction.scaled_mem_of_mem_connectionDomain` (eq:rg-scaled-field-thresholds,
  eq:rg-scaled-external-thresholds, eq:rg-scaled-domain-inclusion): with `e_{k+1} = L^{1/2} e_k`,
  the scaled fields have the bounds `b₁ = L^{-7/8+ε/2} θ₁`, `b₂ = L^{-15/8+ε} θ₂`,
  `b₃ = L^{-15/8+3ε/2} θ₃`, `L^{-1+ε} d₁`, `L^{-2+3ε/2} d₂`. These are the hypotheses `hA`, `hC`
  of `exists_smallPolymerRepresentative_premises`.
* `connectionScale` (`(𝒜, 𝒞) ↦ (𝒜_L, 𝒞_L)`, [RN1, eq:rg-connection-scaling]) and
  `connectionScale_mem`: the scaled level-`k+1` domain lies in the level-`k` domain.
* **RNM1 Proposition 5.1** (`exists_smallPolymerRepresentative_of_mem_connectionDomain`, [RN1,
  prop:rg-small-polymer-representatives]) at its hypotheses `(𝒜, 𝒞) ∈ R̃_{k+1} × 𝔛_{k+1}` (the
  `□†` of radius `⌊M/2⌋ + L M`) and `X` small (`d_M(X) ≤ L`): the scaled-domain inclusion at
  `R₀ = 4 L M + 7`, the construction `exists_smallPolymerRepresentative` at a centre over `X`, and
  the bonds with an endpoint near `X` in the box of radius `2 L M`
  (`abs_torusOffset_site_le_of_endpoint`).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §4 (eq:rg-connection-scaling through eq:rg-scaled-domain-inclusion) and Proposition 5.1
  (`prop:rg-small-polymer-representatives`).
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

variable {M : ℕ}

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Change of scale -/

section Scale

variable {m : ℕ} {S : Set (ι → ZMod m)} {θ t₁ t₂ t₃ : ℝ} {B : LatticeLink (ι → ZMod m) ι → ℂ}

/-- **Local regularity under a change of scale**: a field regular at scale `L n` with bounds
`t₁, t₂, t₃`, multiplied by `c`, is regular at scale `n` with bounds `|c| t₁ / L`,
`|c| t₂ / L²` and `|c| L^{-θ} t₃ / L²`: the scale-`n` displacements are among the scale-`L n`
ones, and `(‖r‖ / (L n))^θ = L^{-θ} (‖r‖ / n)^θ`. -/
theorem IsLocallyRegular.smul_of_mul {L n : ℕ} (hL : 0 < L)
    (h : IsLocallyRegular (L * n) S θ t₁ t₂ t₃ B) (c : ℂ) :
    IsLocallyRegular n S θ (‖c‖ / L * t₁) (‖c‖ / L ^ 2 * t₂)
      (‖c‖ / L ^ 2 * ((L : ℝ) ^ (-θ) * t₃)) fun l ↦ c * B l := by
  obtain ⟨h1, h2, h3⟩ := h
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
  refine ⟨fun y hy μ hyμ ↦ ?_, fun y hy α hyα μ hyμ hyαμ ↦ ?_,
    fun y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ ↦ ?_⟩
  · have h := h1 y hy μ hyμ
    push_cast at h
    rw [norm_mul, div_mul_eq_mul_div, le_div_iff₀ hLR]
    nlinarith [norm_nonneg (B ⟨y, μ⟩)]
  · have h := h2 y hy α hyα μ hyμ hyαμ
    push_cast at h
    rw [norm_mul, norm_mul] at h
    rw [show (n : ℂ) * (c * B ⟨y + Pi.single α 1, μ⟩ - c * B ⟨y, μ⟩) =
      c * ((n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)) by ring, norm_mul, norm_mul,
      Complex.norm_natCast, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [Complex.norm_natCast, Complex.norm_natCast] at h
    set D := ‖B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩‖
    have hD : 0 ≤ D := norm_nonneg _
    nlinarith [mul_nonneg hc0 hD, mul_nonneg (mul_nonneg hc0 hD) hn0]
  · have hr' : ‖r‖ ≤ ((L * n : ℕ) : ℝ) := by
      push_cast
      exact hr.trans (le_mul_of_one_le_left hn0 (by exact_mod_cast hL))
    have h := h3 y r α μ hr' hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ
    set a := ‖r‖ with ha
    have ha0 : 0 ≤ a := norm_nonneg _
    have hpow : (a / ((L * n : ℕ) : ℝ)) ^ θ = (L : ℝ) ^ (-θ) * (a / n) ^ θ := by
      push_cast
      rw [show a / ((L : ℝ) * n) = (L : ℝ)⁻¹ * (a / n) by field_simp,
        Real.mul_rpow (inv_nonneg.2 hLR.le) (div_nonneg ha0 hn0), Real.inv_rpow hLR.le,
        Real.rpow_neg hLR.le]
    rw [hpow] at h
    push_cast at h
    set D := ‖(n : ℂ) * (B ⟨y + (fun σ ↦ (r σ : ZMod m)) + Pi.single α 1, μ⟩ -
        B ⟨y + fun σ ↦ (r σ : ZMod m), μ⟩) - (n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)‖
      with hD
    have hD' : ‖((L * n : ℕ) : ℂ) * (B ⟨y + (fun σ ↦ (r σ : ZMod m)) + Pi.single α 1, μ⟩ -
        B ⟨y + fun σ ↦ (r σ : ZMod m), μ⟩) -
        ((L * n : ℕ) : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)‖ = L * D := by
      rw [hD, ← Complex.norm_natCast L, ← norm_mul]
      congr 1
      push_cast
      ring
    push_cast at hD'
    rw [hD'] at h
    have hlhs : ‖(n : ℂ) * (c * B ⟨y + (fun σ ↦ (r σ : ZMod m)) + Pi.single α 1, μ⟩ -
        c * B ⟨y + fun σ ↦ (r σ : ZMod m), μ⟩) -
        (n : ℂ) * (c * B ⟨y + Pi.single α 1, μ⟩ - c * B ⟨y, μ⟩)‖ = ‖c‖ * D := by
      rw [hD, ← norm_mul]
      congr 1
      ring
    rw [hlhs]
    calc (n : ℝ) * (‖c‖ * D) = ‖c‖ / L ^ 2 * ((L * n : ℝ) * (L * D)) := by
          field_simp
      _ ≤ ‖c‖ / L ^ 2 * (t₃ * ((L : ℝ) ^ (-θ) * (a / n) ^ θ)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = ‖c‖ / L ^ 2 * ((L : ℝ) ^ (-θ) * t₃) * (a / n) ^ θ := by ring

omit [Fintype ι] in
/-- **The difference bounds under a change of scale**: `c C` at scale `n` has bounds `|c| t₁ / L`
and `|c| t₂ / L²` when `C` has `t₁, t₂` at scale `L n`. -/
theorem _root_.AbelianGauge.Extraction.IsDifferenceBounded.smul_of_mul {L n : ℕ} (hL : 0 < L)
    {C : LatticeLink (ι → ZMod m) ι → ℂ}
    (h : AbelianGauge.Extraction.IsDifferenceBounded (L * n) t₁ t₂ C)
    (c : ℂ) :
    AbelianGauge.Extraction.IsDifferenceBounded n (‖c‖ / L * t₁) (‖c‖ / L ^ 2 * t₂)
      fun l ↦ c * C l := by
  obtain ⟨h1, h2⟩ := h
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
  refine ⟨fun y μ ↦ ?_, fun y α μ ↦ ?_⟩
  · have h := h1 y μ
    push_cast at h
    rw [norm_mul, div_mul_eq_mul_div, le_div_iff₀ hLR]
    nlinarith [norm_nonneg (C ⟨y, μ⟩)]
  · have h := h2 y α μ
    push_cast at h
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_natCast, Complex.norm_natCast] at h
    rw [show (n : ℂ) * (c * C ⟨y + Pi.single α 1, μ⟩ - c * C ⟨y, μ⟩) =
      c * ((n : ℂ) * (C ⟨y + Pi.single α 1, μ⟩ - C ⟨y, μ⟩)) by ring, norm_mul, norm_mul,
      Complex.norm_natCast, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    set D := ‖C ⟨y + Pi.single α 1, μ⟩ - C ⟨y, μ⟩‖
    have hD : 0 ≤ D := norm_nonneg _
    nlinarith [mul_nonneg hc0 hD, mul_nonneg (mul_nonneg hc0 hD) hn0]

end Scale

/-! ### Relabelling the side of the torus -/

section Cast

variable {M M' : ℕ}

omit [Fintype ι] [LinearOrder ι] in
theorem siteCast_symm_rfl (x : ι → ZMod M) : (siteCast (ι := ι) (rfl : M = M)).symm x = x := by
  rw [Equiv.symm_apply_eq, siteCast_rfl]

omit [Fintype ι] [LinearOrder ι] in
theorem linkCongr_siteCast_symm_rfl (l : LatticeLink (ι → ZMod M) ι) :
    (LatticeLink.congr (siteCast (ι := ι) (rfl : M = M)) (Equiv.refl ι)).symm l = l := by
  rw [Equiv.symm_apply_eq, LatticeLink.congr_apply, siteCast_rfl]
  rfl

omit [Fintype ι] in
/-- **The gradient commutes with the relabelling** `siteCast`. -/
theorem gradient_comp_siteCast_symm (h : M = M') (ν : (ι → ZMod M) → ℝ)
    (l : LatticeLink (ι → ZMod M') ι) :
    gradient (Pi.single · 1) (ν ∘ (siteCast h).symm) l =
      gradient (Pi.single · 1) ν ((LatticeLink.congr (siteCast h) (Equiv.refl ι)).symm l) := by
  subst h
  simp only [Function.comp_def, siteCast_symm_rfl, linkCongr_siteCast_symm_rfl]

/-- **Local regularity is invariant under the relabelling** `siteCast`. -/
theorem IsLocallyRegular.comp_siteCast_symm (h : M = M') {n : ℕ} {S : Set (ι → ZMod M)}
    {θ t₁ t₂ t₃ : ℝ} {B : LatticeLink (ι → ZMod M) ι → ℂ}
    (hB : IsLocallyRegular n S θ t₁ t₂ t₃ B) :
    IsLocallyRegular n ((siteCast h).symm ⁻¹' S) θ t₁ t₂ t₃
      (B ∘ (LatticeLink.congr (siteCast h) (Equiv.refl ι)).symm) := by
  subst h
  have hS : (siteCast (ι := ι) (rfl : M = M)).symm ⁻¹' S = S := by
    ext x
    simp [siteCast_symm_rfl]
  rw [hS]
  convert hB using 1
  funext l
  simp [linkCongr_siteCast_symm_rfl]

omit [Fintype ι] in
/-- **The difference bounds are invariant under the relabelling** `siteCast`. -/
theorem _root_.AbelianGauge.Extraction.IsDifferenceBounded.comp_siteCast_symm (h : M = M')
    {n : ℕ} {t₁ t₂ : ℝ} {C : LatticeLink (ι → ZMod M) ι → ℂ}
    (hC : AbelianGauge.Extraction.IsDifferenceBounded n t₁ t₂ C) :
    AbelianGauge.Extraction.IsDifferenceBounded n t₁ t₂
      (C ∘ (LatticeLink.congr (siteCast h) (Equiv.refl ι)).symm) := by
  subst h
  convert hC using 1
  funext l
  simp [linkCongr_siteCast_symm_rfl]

end Cast

/-! ### Blocks of blocks -/

section Blocks

variable {L n N' : ℕ} [NeZero L] [NeZero n] [NeZero N']

omit [Fintype ι] [LinearOrder ι] in
/-- **Blocks of blocks**: the block of side `L n` of a site of `(ℤ/L n N')^ι` is the block of
side `L` of its block of side `n`, read through `siteCast`. -/
theorem torusBlockIndex_siteCast_symm (h : L * n * N' = n * (L * N'))
    (y : ι → ZMod (n * (L * N'))) :
    torusBlockIndex (L * n) N' ((siteCast h).symm y) =
      torusBlockIndex L N' (torusBlockIndex n (L * N') y) := by
  funext σ
  have hv : ((siteCast h).symm y σ).val = (y σ).val := by
    simp [siteCast, ZMod.ringEquivCongr_symm, ZMod.ringEquivCongr_val]
  have hlt : (y σ).val / n < L * N' :=
    (Nat.div_lt_iff_lt_mul (NeZero.pos n)).2
      (lt_of_lt_of_eq (ZMod.val_lt (y σ)) (mul_comm _ _))
  simp only [torusBlockIndex]
  rw [hv, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.div_div_eq_div_mul, mul_comm n L]

omit [LinearOrder ι] in
/-- **Balls of blocks under the change of scale**: the sites within `R₀` blocks of side `n` of the
block `z₀` lie, read on `(ℤ/L n N')^ι`, within `R₀ / L + 1` blocks of side `L n` of the block of
`z₀`, when `2 (R₀ / L + 1) ≤ N'`. -/
theorem siteCast_symm_mem_torusBlockBall (h : L * n * N' = n * (L * N')) {z₀ : ι → ZMod (L * N')}
    {R₀ R' : ℝ} (hR₀ : 0 ≤ R₀) (hR : R₀ / L + 1 ≤ R') (hN : 2 * (R₀ / L + 1) ≤ N')
    {y : ι → ZMod (n * (L * N'))} (hy : y ∈ torusBlockBall n (L * N') z₀ R₀) :
    (siteCast h).symm y ∈ torusBlockBall (L * n) N' (torusBlockIndex L N' z₀) R' := by
  have hmem : torusBlockIndex n (L * N') y ∈ offsetBox z₀ R₀ := by
    change ∀ σ, |((torusBlockIndex n (L * N') y σ - z₀ σ).valMinAbs : ℝ)| ≤ R₀
    intro σ
    have h1 := (pi_norm_le_iff_of_nonneg hR₀).1 hy σ
    rwa [Int.norm_eq_abs] at h1
  have hball := offsetBox_subset_torusBlockBall hR₀ hN z₀ hmem
  change ‖fun σ ↦ (torusBlockIndex (L * n) N' ((siteCast h).symm y) σ -
    torusBlockIndex L N' z₀ σ).valMinAbs‖ ≤ R'
  rw [torusBlockIndex_siteCast_symm h]
  exact hball.trans hR

end Blocks

/-! ### The scaled gauge domain -/

section Gauge

variable {L n N' : ℕ} [NeZero L] [NeZero n] [NeZero N']

/-- **The gauge domain under the change of scale** ([RN1, eq:rg-connection-scaling]): a field of
the gauge domain at scale `L n` on `(ℤ/L n N')^ι`, with the `M`-cubes enlarged by `R'` coarse
blocks, multiplied by a real `c` and read on `(ℤ/n (L N'))^ι` through `siteCast`, lies in the gauge
domain at scale `n` with the `M`-cubes enlarged by `R₀` fine blocks, `(⌊M / 2⌋ + R₀) / L + 1 ≤ R'`,
and bounds `|c| t₁ / L`, `|c| t₂ / L²` and `|c| L^{-θ} t₃ / L²`: the enlarged coarse cube, scaled,
contains the enlarged fine cube, and the scaled real gauge is the fine representative. -/
theorem IsLocallyGaugeRegular.scaled (h : L * n * N' = n * (L * N')) (hM : 0 < M)
    {R' R₀ θ t₁ t₂ t₃ : ℝ} {A : LatticeLink (ι → ZMod (L * n * N')) ι → ℂ}
    (hA : IsLocallyGaugeRegular (L * n) N' M R' θ t₁ t₂ t₃ A) (hR₀ : 0 ≤ R₀)
    (hR : ((M / 2 : ℕ) + R₀) / L + 1 ≤ R') (hN : 2 * (((M / 2 : ℕ) + R₀) / L + 1) ≤ N')
    (c : ℝ) :
    IsLocallyGaugeRegular n (L * N') M R₀ θ (|c| / L * t₁) (|c| / L ^ 2 * t₂)
      (|c| / L ^ 2 * ((L : ℝ) ^ (-θ) * t₃))
      fun l ↦ (c : ℂ) * A ((LatticeLink.congr (siteCast h) (Equiv.refl ι)).symm l) := by
  obtain ⟨B₀, B₁, hB, hre, h₁, h₀⟩ := hA
  have hL : 0 < L := NeZero.pos L
  have hc : ‖(c : ℂ)‖ = |c| := by rw [Complex.norm_real, Real.norm_eq_abs]
  set e := LatticeLink.congr (siteCast (ι := ι) h) (Equiv.refl ι) with he
  refine ⟨fun l ↦ (c : ℂ) * B₀ (e.symm l), fun l ↦ (c : ℂ) * B₁ (e.symm l), ?_, fun l ↦ ?_, ?_,
    fun z₀ ↦ ?_⟩
  · funext l
    simp only [hB, Pi.add_apply, mul_add]
  · simp [Complex.mul_im, hre]
  · have h1 := (h₁.smul_of_mul hL (c : ℂ)).comp_siteCast_symm h
    rw [hc, Set.preimage_univ] at h1
    exact h1
  · obtain ⟨ν, hν⟩ := h₀ (torusBlockIndex L N' (cubeCentre M z₀))
    refine ⟨c • (ν ∘ (siteCast h).symm), ?_⟩
    have h1 := (hν.smul_of_mul hL (c : ℂ)).comp_siteCast_symm h
    rw [hc] at h1
    have hsub : ∀ y ∈ enlargedCube n (L * N') M z₀ R₀, (siteCast h).symm y ∈
        enlargedCube (L * n) N' M (torusBlockIndex L N' (cubeCentre M z₀)) R' := by
      intro y hy
      have hy' : y ∈ torusBlockBall n (L * N') (cubeCentre M z₀) ((M / 2 : ℕ) + R₀) := hy
      have h3 : (siteCast h).symm y ∈ torusBlockBall (L * n) N'
          (torusBlockIndex L N' (cubeCentre M z₀)) (((M / 2 : ℕ) + R₀) / L + 1) :=
        siteCast_symm_mem_torusBlockBall (z₀ := cubeCentre M z₀) (R₀ := (M / 2 : ℕ) + R₀) h
          (by positivity) le_rfl hN hy'
      exact enlargedCube_mono hR _ (torusBlockBall_subset_enlargedCube hM _ h3)
    have h2 := h1.mono hsub le_rfl le_rfl le_rfl
    convert h2 using 1
    funext l
    simp only [he, Function.comp_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      gradient_comp_siteCast_symm h ν l]
    push_cast
    ring

end Gauge

end LatticeGauge.Abelian

/-! ### The scaled thresholds -/

namespace AbelianGauge.Extraction

variable {M : ℕ}

open LatticeGauge LatticeGauge.Abelian

/-- **The scaling of a threshold** ([RN1, §4], `e_{k+1} = L^{1/2} e_k`):
`L^{1/2} L^{-p} (L^{1/2} e)^x = L^{1/2 - p + x/2} e^x`. -/
theorem rpow_half_div_mul_rpow {L e : ℝ} (hL : 0 < L) (he : 0 < e) (p x : ℝ) :
    L ^ (1 / 2 : ℝ) / L ^ p * (L ^ (1 / 2 : ℝ) * e) ^ x = L ^ (1 / 2 - p + x / 2) * e ^ x := by
  have h1 : (L ^ (1 / 2 : ℝ)) ^ x = L ^ (x / 2) := by
    rw [← Real.rpow_mul hL.le]
    ring_nf
  rw [Real.mul_rpow (Real.rpow_nonneg hL.le _) he.le, h1, Real.rpow_add hL, Real.rpow_sub hL]
  ring

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The connection scaling** `(𝒜, 𝒞) ↦ (𝒜_L, 𝒞_L)` ([RN1, eq:rg-connection-scaling]): a
level-`k+1` pair on `(ℤ/L n N')^ι` at scale `L n` is read on `(ℤ/n (L N'))^ι` at scale `n`
through `siteCast`, multiplied by `L^{1/2}` (`𝒜_L(b) = L^{-1/2} 𝒜(b/L)` in the scale-`n`
normalization). -/
noncomputable def connectionScale (L n N' : ℕ)
    (ζ : (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ) ×
      (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ)) :
    (LatticeLink (ι → ZMod (n * (L * N'))) ι → ℂ) × (LatticeLink (ι → ZMod (n * (L * N'))) ι → ℂ) :=
  (fun l ↦ (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ζ.1 ((LatticeLink.congr (siteCast (by ring)) (Equiv.refl ι)).symm l),
    fun l ↦ (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ζ.2 ((LatticeLink.congr (siteCast (by ring)) (Equiv.refl ι)).symm l))

omit [Fintype ι] [LinearOrder ι] in
/-- **The scaling commutes with the restriction to the zero external argument** (`0_L = 0`): the
premise of `reblockFamily_comp` for `r (𝒜, 𝒞) = (𝒜, 0)`. -/
theorem connectionScale_fst_zero (L n N' : ℕ)
    (ζ : (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ) ×
      (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ)) :
    connectionScale L n N' (ζ.1, 0) = ((connectionScale L n N' ζ).1, 0) := by
  simp only [connectionScale, Pi.zero_apply, mul_zero]
  rfl

variable {L n N' : ℕ} [NeZero L] [NeZero n] [NeZero N']

/-- **The scaled fields lie in the fine domains** ([RN1, eq:rg-connection-scaling,
eq:rg-scaled-field-thresholds, eq:rg-scaled-external-thresholds, eq:rg-scaled-domain-inclusion]):
let `(𝒜, 𝒞)` lie in the level-`k+1` domain `R̃_{k+1} × 𝔛_{k+1}` on `(ℤ/L n N')^ι` at scale `L n`,
with the `M`-cubes enlarged by `R'` coarse blocks and the thresholds of `e_{k+1} = L^{1/2} e`.
The scaled fields `𝒜_L = L^{1/2} 𝒜`, `𝒞_L = L^{1/2} 𝒞` read on `(ℤ/n (L N'))^ι` through
`siteCast` (the scale `n`, i.e. `η_k = L η_{k+1}`) lie, with the `M`-cubes enlarged by `R₀`
fine blocks, `(⌊M / 2⌋ + R₀) / L + 1 ≤ R'`, `2 ((⌊M / 2⌋ + R₀) / L + 1) ≤ N'`, in the open
domain with the bounds `b₁ = L^{-7/8+ε/2} θ₁`, `b₂ = L^{-15/8+ε} θ₂`, `b₃ = L^{-15/8+3ε/2} θ₃`
(the factor `L^{-α}` discarded) and `L^{-1+ε} d₁`, `L^{-2+3ε/2} d₂`: their closed bounds
(`bounds_of_mem_connectionDomain`) are the hypotheses `hA`, `hC` of
`exists_smallPolymerRepresentative_premises`. -/
theorem scaled_mem_of_mem_connectionDomain (h : L * n * N' = n * (L * N')) (hM : 0 < M)
    {e ε α R' R₀ : ℝ} (he : 0 < e) (hα : 0 ≤ α) (hR₀ : 0 ≤ R₀)
    (hR : ((M / 2 : ℕ) + R₀) / L + 1 ≤ R') (hN : 2 * (((M / 2 : ℕ) + R₀) / L + 1) ≤ N')
    {A C : LatticeLink (ι → ZMod (L * n * N')) ι → ℂ}
    (hAC : (A, C) ∈ connectionDomain (L * n) N' M R' α (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε))) :
    ((fun l ↦ (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        A ((LatticeLink.congr (siteCast h) (Equiv.refl ι)).symm l)),
      (fun l ↦ (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        C ((LatticeLink.congr (siteCast h) (Equiv.refl ι)).symm l))) ∈
      connectionDomain n (L * N') M R₀ α ((L : ℝ) ^ (-7 / 8 + ε / 2) * e ^ (-3 / 4 + ε))
        ((L : ℝ) ^ (-15 / 8 + ε) * e ^ (-3 / 4 + 2 * ε))
        ((L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 3 * ε))
        ((L : ℝ) ^ (-1 + ε) * e ^ (-1 + 2 * ε))
        ((L : ℝ) ^ (-2 + 3 * ε / 2) * e ^ (-1 + 3 * ε)) := by
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hA⟩ := exists_isLocallyGaugeRegular_of_mem_gaugeDomain hAC.1
  obtain ⟨c₁, hc₁, c₂, hc₂, hC⟩ := hAC.2
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  set s := (L : ℝ) ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hL0 _
  have habs : |s| = s := abs_of_pos hs0
  have k1 (x y : ℝ) (hxy : 1 / 2 - 1 + x / 2 = y) :
      s / (L : ℝ) * ((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ x = (L : ℝ) ^ y * e ^ x := by
    have h1 := rpow_half_div_mul_rpow hL0 he 1 x
    rw [Real.rpow_one] at h1
    rw [hs, h1, hxy]
  have k2 (x y : ℝ) (hxy : 1 / 2 - 2 + x / 2 = y) :
      s / (L : ℝ) ^ 2 * ((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ x = (L : ℝ) ^ y * e ^ x := by
    have h1 := rpow_half_div_mul_rpow hL0 he 2 x
    rw [Real.rpow_two] at h1
    rw [hs, h1, hxy]
  have hp1 : 0 < s / (L : ℝ) := div_pos hs0 hL0
  have hp2 : 0 < s / (L : ℝ) ^ 2 := div_pos hs0 (by positivity)
  have hC' := (hC.smul_of_mul (NeZero.pos L) ((s : ℝ) : ℂ)).comp_siteCast_symm h
  rw [Complex.norm_real, Real.norm_eq_abs, habs] at hC'
  refine mem_connectionDomain_of_lt (hA.scaled h hM hR₀ hR hN s) hC' ?_ ?_ ?_ ?_ ?_
  · rw [habs, ← k1 (-3 / 4 + ε) (-7 / 8 + ε / 2) (by ring)]
    exact mul_lt_mul_of_pos_left ha₁ hp1
  · rw [habs, ← k2 (-3 / 4 + 2 * ε) (-15 / 8 + ε) (by ring)]
    exact mul_lt_mul_of_pos_left ha₂ hp2
  · rw [habs, ← k2 (-3 / 4 + 3 * ε) (-15 / 8 + 3 * ε / 2) (by ring)]
    refine mul_lt_mul_of_pos_left ?_ hp2
    have hα' : (L : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    rcases le_or_gt a₃ 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hL0.le _) h0).trans_lt
        (Real.rpow_pos_of_pos (mul_pos hs0 he) _)
    · exact (mul_le_of_le_one_left h0.le hα').trans_lt ha₃
  · rw [← k1 (-1 + 2 * ε) (-1 + ε) (by ring)]
    exact mul_lt_mul_of_pos_left hc₁ hp1
  · rw [← k2 (-1 + 3 * ε) (-2 + 3 * ε / 2) (by ring)]
    exact mul_lt_mul_of_pos_left hc₂ hp2

/-- **The scaled level-`k+1` domain lies in the level-`k` domain** ([RN1,
eq:rg-scaled-domain-inclusion]): `scaled_mem_of_mem_connectionDomain`, with the factors
`L^{-7/8+ε/2}`, `L^{-15/8+ε}`, `L^{-15/8+3ε/2}`, `L^{-1+ε}`, `L^{-2+3ε/2}` at most one. -/
theorem connectionScale_mem {e ε α R' R₀ : ℝ} (he : 0 < e) (hε' : ε ≤ 1)
    (hα : 0 ≤ α) (hM : 0 < M) (hR₀ : 0 ≤ R₀) (hR : ((M / 2 : ℕ) + R₀) / L + 1 ≤ R')
    (hN : 2 * (((M / 2 : ℕ) + R₀) / L + 1) ≤ N')
    {ζ : (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ) × (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ)}
    (hζ : ζ ∈ connectionDomain (L * n) N' M R' α (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε))) :
    connectionScale L n N' ζ ∈ connectionDomain n (L * N') M R₀ α
        ((L : ℝ) ^ (-7 / 8 + ε / 2) * e ^ (-3 / 4 + ε))
        ((L : ℝ) ^ (-15 / 8 + ε) * e ^ (-3 / 4 + 2 * ε))
        ((L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 3 * ε))
        ((L : ℝ) ^ (-1 + ε) * e ^ (-1 + 2 * ε)) ((L : ℝ) ^ (-2 + 3 * ε / 2) * e ^ (-1 + 3 * ε)) ∧
      connectionScale L n N' ζ ∈ connectionDomain n (L * N') M R₀ α (e ^ (-3 / 4 + ε))
        (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) := by
  have hs := scaled_mem_of_mem_connectionDomain (by ring) hM he hα hR₀ hR hN hζ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hle (x y : ℝ) (hx : x ≤ 0) : (L : ℝ) ^ x * e ^ y ≤ e ^ y :=
    mul_le_of_le_one_left (Real.rpow_nonneg he.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hL1 hx)
  exact ⟨hs, connectionDomain_mono (hle _ _ (by linarith))
    (hle _ _ (by linarith)) (hle _ _ (by linarith)) (hle _ _ (by linarith))
    (hle _ _ (by linarith)) hs⟩

/-- **RNM1 Proposition 5.1** ([RN1, prop:rg-small-polymer-representatives]): global
representatives on a small polymer. In three dimensions, under the conditions `0 < ε ≤ 1/200`,
`0 ≤ α ≤ 1`, `L^{1/8 - 3/400} ≥ 2400`, `160 L^{1+3ε/2} M e^ε ≤ 1` and `ℓ = L N' ≥ 13 L² M` of
[RN1, eq:rg-contraction-parameters], let `(𝒜, 𝒞) ∈ R̃_{k+1} × 𝔛_{k+1}`: the level-`k+1` domain
on `(ℤ/L n N')³` at scale `L n`, at `e_{k+1} = L^{1/2} e`, with the `M`-cubes enlarged to `□†`
(radius `⌊M/2⌋ + L M`, side `(2L+1) M` for odd `M`). Let `X` be a small polymer: a wall-connected
set of `M`-cubes of the fine torus `(ℤ/n (L N'))³` (cubes of side `n M`, `n M N_c = n L N'`) with
`d_M(X) ≤ L`. For the scaled fields `(𝒜_L, 𝒞_L) = connectionScale L n N' (𝒜, 𝒞)` there are a
real gauge `λ_*`, constant fields `𝒦₁, 𝒦₂` and global fields `𝒜^b, 𝒞^b` with

* `𝒜_L - dλ_* = 𝒜^b + 𝒦₁`, `𝒞_L = 𝒞^b + 𝒦₂` on every bond with an endpoint within `n + 1`
  steps of a site over `X`, which contains every bond with an endpoint at distance at most `1`
  from `X` ([RN1, eq:rg-small-polymer-gauge-identity]);
* `𝒜^b` regular with the bounds `64, 137, 1382 × L^{-15/8+3ε/2} θᵢ`, `𝒞^b` with the bounds
  `L^{-7/4} d₁ / 2`, `L^{-7/4} d₂ / 2` ([RN1, eq:rg-small-polymer-global-bounds]);
* `n ‖𝒦₁‖ < b₁`, `n ‖𝒦₂‖ < L^{-1+ε} d₁` ([RN1, eq:rg-small-polymer-constant-bounds]);
* `(t 𝒜^b, t 𝒞^b) ∈ R_k × 𝔛_k` for `|t| ≤ 3/2 · L^{7/4}`
  ([RN1, eq:rg-small-polymer-analytic-disk], on a larger disk);
* `𝒞^b = 𝒦₂ = 0` when `𝒞 = 0`.

The domains and the constant bounds are RN1's (strict); the external global bounds are half of
the printed ones. -/
theorem exists_smallPolymerRepresentative_of_mem_connectionDomain {ε α e : ℝ} (hε : 0 < ε)
    (hεbar : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (he : 0 < e)
    (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) (hM : 0 < M)
    (hN : 13 * L ^ 2 * M ≤ L * N')
    {ζ : (LatticeLink (Fin 3 → ZMod (L * n * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * N')) (Fin 3) → ℂ)}
    (hζ : ζ ∈ connectionDomain (L * n) N' M (L * M) α
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
    {Nc : ℕ} [NeZero Nc] (hNc : n * M * Nc = n * (L * N')) {X : Finset (Fin 3 → ZMod Nc)}
    (hX : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod Nc)).induce
      (X : Set (Fin 3 → ZMod Nc))).Connected) (hXL : Polymer.size Nc X ≤ L) :
    ∃ (lam : (Fin 3 → ZMod (n * (L * N'))) → ℝ) (K₁ K₂ : Fin 3 → ℂ)
      (Ab Cb : LatticeLink (Fin 3 → ZMod (n * (L * N'))) (Fin 3) → ℂ),
      (∀ l : LatticeLink (Fin 3 → ZMod (n * (L * N'))) (Fin 3),
        (∃ x, (x = l.site ∨ x = l.target (Pi.single · 1)) ∧
          ∃ y, cubeIndex (n * M) Nc y ∈ X ∧ ∀ σ, |torusOffset y x σ| ≤ n + 1) →
        (connectionScale L n N' ζ).1 l - (gradient (Pi.single · 1) lam l : ℂ) = Ab l + K₁ l.dir ∧
          (connectionScale L n N' ζ).2 l = Cb l + K₂ l.dir) ∧
      IsLocallyRegular n Set.univ α
        (64 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + ε))
        (137 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 2 * ε))
        (1382 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 3 * ε)) Ab ∧
      IsDifferenceBounded n ((L : ℝ) ^ (-7 / 4 : ℝ) * e ^ (-1 + 2 * ε) / 2)
        ((L : ℝ) ^ (-7 / 4 : ℝ) * e ^ (-1 + 3 * ε) / 2) Cb ∧
      (∀ μ, (n : ℝ) * ‖K₁ μ‖ < (L : ℝ) ^ (-7 / 8 + ε / 2) * e ^ (-3 / 4 + ε)) ∧
      (∀ μ, (n : ℝ) * ‖K₂ μ‖ < (L : ℝ) ^ (-1 + ε) * e ^ (-1 + 2 * ε)) ∧
      (∀ t : ℂ, ‖t‖ ≤ 3 / 2 * (L : ℝ) ^ (7 / 4 : ℝ) →
        (t • Ab, t • Cb) ∈ globalDomain (ι := Fin 3) n (L * N') α (e ^ (-3 / 4 + ε))
          (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε))) ∧
      (ζ.2 = 0 → Cb = 0 ∧ K₂ = 0) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hL2400 := le_of_le_rpow_large hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hNR : (13 : ℝ) * L ^ 2 * M ≤ L * N' := by exact_mod_cast hN
  have hN' : (13 : ℝ) * L * M ≤ N' := by
    have : (L : ℝ) * (13 * L * M) ≤ L * N' := by nlinarith
    exact le_of_mul_le_mul_left this hL0
  have hM2 : (((M / 2 : ℕ) : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.div_le_self M 2
  have hLM : (1 : ℝ) ≤ L * M := by nlinarith
  -- the scaled fields in the fine domain, the `M`-cubes enlarged by `R₀ = 4 L M + 7`
  have hR : ((M / 2 : ℕ) + (4 * L * M + 7 : ℝ)) / L + 1 ≤ L * M := by
    rw [div_add_one hL0.ne', div_le_iff₀ hL0]
    nlinarith
  have hN2 : 2 * (((M / 2 : ℕ) + (4 * L * M + 7 : ℝ)) / L + 1) ≤ N' := by nlinarith
  obtain ⟨hA, hC⟩ :=
    scaled_mem_of_mem_connectionDomain (by ring) hM he hα0 (by positivity) hR hN2 hζ
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hA'⟩ := exists_isLocallyGaugeRegular_of_mem_gaugeDomain hA
  obtain ⟨c₁, hc₁, c₂, hc₂, hC'⟩ := hC
  have hρn : (n : ℝ) * (4 * L * M + 6) / n + 1 = 4 * L * M + 7 := by
    field_simp
    ring
  have hρN : 2 * ((n : ℝ) * (4 * L * M + 6) / n + 1) ≤ ((L * N' : ℕ) : ℝ) := by
    rw [hρn]
    push_cast
    nlinarith
  obtain ⟨A₀, A₁, hAL, hA₀, hA₁, hloc⟩ :=
    (hA'.mono_bounds le_rfl ha₂.le ha₃.le).exists_offsetBox hM (by positivity) hρn.le hρN
  -- a centre over `X`
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨⟨x₀, hx₀⟩⟩ := hX.nonempty
  have hsurj : ∀ m (h : n * M * Nc = m), Function.Surjective (cubeIndex (ι := Fin 3) (n := m)
      (n * M) Nc) := fun m h ↦ by subst h; exact torusCoarse_surjective
  obtain ⟨c, hc⟩ := hsurj _ hNc x₀
  have hc' : cubeIndex (n * M) Nc c ∈ X := by rw [hc]; exact hx₀
  obtain ⟨lam, K₁, K₂, Ab, Cb, hid, hAb, hCb, hK₁, hK₂, hdisk, h0⟩ :=
    exists_smallPolymerRepresentative (Fintype.card_fin 3) hε hεbar hα0 hα1 he hL h160 hM hN hAL
      hA₀ hA₁ hloc (hC'.mono le_rfl hc₂.le) c
  refine ⟨lam, K₁, K₂, Ab, Cb, fun l hl ↦ hid l fun σ ↦ ?_, hAb, hCb,
    fun μ ↦ (hK₁ μ).trans_lt ha₁, fun μ ↦ (hK₂ μ).trans_lt hc₁, hdisk, fun hζ0 ↦ h0 ?_⟩
  · clear ha₁ ha₂ ha₃ hc₁ hc₂ hK₁ hK₂
    have h := abs_torusOffset_site_le_of_endpoint (cubeIndex (n * M) Nc)
      (natAbs_valMinAbs_sub_le_cubeIndex hNc) (Nat.cast_nonneg L)
      (torusFreeTreeLength_le_ofReal_of_size_le hX hXL) hc' (ρ := n + 1) hl σ
    have h3 : (3 : ℝ) ≤ L * M - 2 * M - 1 := by nlinarith
    have h4 : (3 : ℝ) ≤ n * (L * M - 2 * M - 1) := by nlinarith
    push_cast at h ⊢
    nlinarith
  · funext l
    simp only [hζ0, Pi.zero_apply, mul_zero]

end AbelianGauge.Extraction
