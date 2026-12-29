/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.OneLoopDeterminant
public import GibbsMeasure.Model.LatticeGauge.GluonBound
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticRegulatedLogDet
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticPerSite
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticPerSiteAccretive

/-!
# The proper-time regulated reference coefficient (CMP-REF)

The reference coefficient `referenceCoeff τ f η` of the one-loop law is built from the massive
sector determinants `-½ log det (D²_W + η²) + log det (Δ₀ + η²)`. Regulating every sector
determinant by the proper-time regulator instead, `log det (H + W̄_t)`, `t = η²`
(`sectorRegulated`, `regulatedReferenceCoeff`), changes the coefficient by an amount independent
of the scale: the two logarithms differ by a scale-invariant function of `λ/t` decaying at
infinity (`MagneticSymbol.exists_abs_funCoeff_sub_le`, `Jet3.exists_abs_regLog_sub_log_le`).

* `abs_re_trace_gluonH2_le`, `abs_re_trace_gluonH1_mul_self_le`: the bounds
  `|Re tr H⁽²⁾| ≤ (c² + q²) ‖f‖² ε` and `|Re tr H⁽¹⁾²| ≤ d (C F)²` of the gluon symbols.
* `exists_abs_sectorRegulated_sub_le`: one sector, `O(‖f‖²)` uniformly in `0 < η ≤ 1`.
* `exists_abs_regulatedReferenceCoeff_sub_le`: **CMP-REF** (RS7 §7.2):
  `|regulatedReferenceCoeff τ f η - referenceCoeff τ f η| ≤ C` for `0 < η ≤ 1`, `f ≠ 0`, in four
  dimensions; `exists_abs_regulatedReferenceCoeff_sub_log_le`: hence
  `regulatedReferenceCoeff = 11 C_𝔤/(24π²) log (1/η) + O(1)`.
* `exists_abs_sum_sub_le_of_telescope_regulated`: the one-loop law (P1) from the telescope and
  the comparison of the composite Gaussian normaliser with the *regulated* reference: `CMP` is
  reduced to `CMP-ID` and `CMP-WB` (assumption register §11.2), which are not proved here.
* `normalisedCurvatureCoeff`: **`B_k` as a number**, `4 / ∑ f² · ∑_i c_i [s²] P_i`, the
  coefficients of `s²` of per-site log-determinant differences on the quantized tori
  (`MagneticKernel.curvatureCoeff`); `normalisedCurvatureCoeff_eq`: for families with jets it is
  the normalised real part of their regulator transgressions;
  `exists_abs_sum_sub_le_of_telescope_curvatureCoeff`: (P1) with this `B_k`, from `TEL` and the
  comparison of the jets with the regulated reference.
* `exists_forall_abs_normalisedCurvatureCoeff_sub_le`: **the one-loop law for one coefficient
  `B_k`, pointwise in the scale, with a universal constant**: `|B_k - k c₀| ≤ C' + C` from the
  jets, the invertibility of the symbols of order zero along the segments between them (`hu`)
  and the comparison at that scale alone, the index type, the fibres and the weights of the
  families being chosen at each `k` (no telescope: for `β_l = B_l - B_{l-1}` it is
  `Finset.sum_range_sub`); `exists_abs_sum_sub_le_of_telescope_curvatureCoeff` binds them before
  `k` and cannot receive families whose fibre depends on `k`;
  `normalisedCurvatureCoeff_single_zero_one_eq`,
  `exists_forall_abs_normalisedCurvatureCoeff_single_zero_one_sub_le`: the same for one family
  per index measured against the identity kernel, the form in which a normaliser that is one
  determinant enters (`Matrix.towerLogNormaliser_eq_sub_log_det_fromBlocks`): the reference
  jets, the invertibility along the segments and the accumulation of the quantized fluxes are
  discharged (`MagneticKernel.isUnit_symbT_segment_one`,
  `MagneticKernel.nhdsWithin_quantizedFluxes_neBot`) from invertible accretive symbols of order
  zero and rational phase directions;
  `normalisedCurvatureCoeff_laplaceKernel_add_smul_eq`: the premises of that identity together
  at the massive lattice Laplacian;
  `exists_abs_normalisedCurvatureCoeff_laplaceKernel_add_smul_sub_le` (and its instance
  `..._fin_four`): all premises of the last law together at a toy instance, the colourless
  generator `τ = 0` and the massive lattice Laplacian, where the comparison holds because
  `c₀ = 0`; for `casimirConstant τ ≠ 0` (which needs a non-constant `τ`:
  `casimirConstant_const`) the comparison is not proved.

The regulated sector determinant is the functional calculus of `λ ↦ log (λ + t w(λ/t))`, the
logarithm of the symbol of `H + W̄_t`; its identification with a determinant of realised operator
families is part of `CMP-ID`.

## References

* [CA] *Theorem 0: complete account*, §4.2 Lemma (one loop) (b), §10.6 Lemma (proper time).
-/

@[expose] public section

open Real Finset MagneticSymbol
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {N : Type*} [Fintype N] [DecidableEq N]

theorem continuous_gluonH1 (q : ℝ) (f : ι → ι → ℝ) : Continuous (gluonH1 q f) := by
  rw [show gluonH1 q f = fun κ ↦ ∑ i : ι × ι, ((f i.1 i.2 : ℝ) : ℂ) • gluonH1Coeff q i κ from
    funext (gluonH1_eq_sum q f)]
  exact continuous_finsetSum _ fun i _ ↦ by
    have := (contDiff_gluonH1Coeff q i).continuous
    fun_prop

theorem continuous_gluonH2 (q c : ℝ) (f : ι → ι → ℝ) : Continuous (gluonH2 q c f) := by
  rw [show gluonH2 q c f = fun κ ↦ ∑ i : ι × ι, ∑ j : ι × ι,
      ((f i.1 i.2 * f j.1 j.2 : ℝ) : ℂ) • gluonH2Coeff q c i j κ from
    funext (gluonH2_eq_sum q c f)]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ by
    have := (contDiff_gluonH2Coeff q c i j).continuous
    fun_prop

/-- `|Re tr H⁽²⁾| ≤ (c² + q²) ‖f‖² ε`, `‖f‖² = ∑_{a,b} f_{ab}²`: the trace of the symbol of degree
two vanishes to second order at zero momentum. -/
theorem abs_re_trace_gluonH2_le (q c : ℝ) (f : ι → ι → ℝ) (κ : ι → ℝ) :
    |(Matrix.trace (gluonH2 q c f κ)).re| ≤
      (c ^ 2 + q ^ 2) * (∑ a, ∑ b, f a b ^ 2) * latticeLaplaceSymbol κ := by
  have h1 (σ' : ι) : 0 ≤ 1 - Real.cos (κ σ') := by linarith [Real.cos_le_one (κ σ')]
  have h2 (σ' : ι) : 1 - Real.cos (κ σ') ≤ latticeLaplaceSymbol κ := by
    have h := laplaceTerm_le_latticeLaplaceSymbol κ σ'
    have e : 1 - Real.cos (κ σ') = 2 * Real.sin (κ σ' / 2) ^ 2 := by
      have := Real.cos_sq_add_sin_sq (κ σ' / 2)
      rw [show Real.cos (κ σ') = Real.cos (2 * (κ σ' / 2)) by ring_nf, Real.cos_two_mul]
      nlinarith
    rw [e]
    nlinarith [sq_nonneg (Real.sin (κ σ' / 2))]
  have hε := latticeLaplaceSymbol_nonneg κ
  have hterm (ρ σ' : ι) : |-((c ^ 2 + q ^ 2 / 4) * f ρ σ' ^ 2 * (1 - Real.cos (κ σ')))| ≤
      (c ^ 2 + q ^ 2) * f ρ σ' ^ 2 * latticeLaplaceSymbol κ := by
    rw [abs_neg, abs_of_nonneg (by have := h1 σ'; positivity)]
    have hq : c ^ 2 + q ^ 2 / 4 ≤ c ^ 2 + q ^ 2 := by nlinarith [sq_nonneg q]
    calc (c ^ 2 + q ^ 2 / 4) * f ρ σ' ^ 2 * (1 - Real.cos (κ σ'))
        ≤ (c ^ 2 + q ^ 2) * f ρ σ' ^ 2 * (1 - Real.cos (κ σ')) := by
          have := h1 σ'
          gcongr
      _ ≤ (c ^ 2 + q ^ 2) * f ρ σ' ^ 2 * latticeLaplaceSymbol κ := by
          gcongr
          exact h2 σ'
  have htr : (Matrix.trace (gluonH2 q c f κ)).re = ∑ ρ, ∑ σ' ∈ Finset.univ.erase ρ,
      -((c ^ 2 + q ^ 2 / 4) * f ρ σ' ^ 2 * (1 - Real.cos (κ σ'))) := by
    simp only [Matrix.trace, Matrix.diag, gluonH2, ↓reduceIte, Complex.re_sum,
      Complex.ofReal_re]
  rw [htr]
  calc |∑ ρ, ∑ σ' ∈ Finset.univ.erase ρ,
        -((c ^ 2 + q ^ 2 / 4) * f ρ σ' ^ 2 * (1 - Real.cos (κ σ')))|
      ≤ ∑ ρ, ∑ σ' ∈ Finset.univ.erase ρ,
          |-((c ^ 2 + q ^ 2 / 4) * f ρ σ' ^ 2 * (1 - Real.cos (κ σ')))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun ρ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ ρ, ∑ σ' ∈ Finset.univ.erase ρ, (c ^ 2 + q ^ 2) * f ρ σ' ^ 2 * latticeLaplaceSymbol κ :=
        Finset.sum_le_sum fun ρ _ ↦ Finset.sum_le_sum fun σ' _ ↦ hterm ρ σ'
    _ ≤ ∑ ρ, ∑ σ', (c ^ 2 + q ^ 2) * f ρ σ' ^ 2 * latticeLaplaceSymbol κ :=
        Finset.sum_le_sum fun ρ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset ρ Finset.univ) fun σ' _ _ ↦ by positivity
    _ = (c ^ 2 + q ^ 2) * (∑ a, ∑ b, f a b ^ 2) * latticeLaplaceSymbol κ := by
        simp only [Finset.mul_sum, Finset.sum_mul]

/-- `|Re tr H⁽¹⁾²| ≤ d (C F)²` from `‖H⁽¹⁾‖ ≤ C F`. -/
theorem abs_re_trace_gluonH1_mul_self_le {q : ℝ} {f : ι → ι → ℝ} {C F : ℝ}
    (hb : DerivBound (fun _ ↦ (1 : ℝ)) 0 1 (C * F) (gluonH1 q f)) (κ : ι → ℝ) :
    |(Matrix.trace (gluonH1 q f κ * gluonH1 q f κ)).re| ≤ Fintype.card ι * (C * F) ^ 2 := by
  have hn := hb.le κ
  simp only [zpow_zero, mul_one] at hn
  have hCF : 0 ≤ C * F := (norm_nonneg _).trans hn
  calc |(Matrix.trace (gluonH1 q f κ * gluonH1 q f κ)).re|
      ≤ ‖Matrix.trace (gluonH1 q f κ * gluonH1 q f κ)‖ := Complex.abs_re_le_norm _
    _ ≤ Matrix.traceNorm (gluonH1 q f κ) * ‖gluonH1 q f κ‖ :=
        Matrix.norm_trace_mul_le_traceNorm_mul _ _
    _ ≤ (Fintype.card ι * ‖gluonH1 q f κ‖) * ‖gluonH1 q f κ‖ := by
        gcongr
        exact Matrix.traceNorm_le_card_mul_norm _
    _ ≤ (Fintype.card ι * (C * F)) * (C * F) := by gcongr
    _ = Fintype.card ι * (C * F) ^ 2 := by ring

/-- **The proper-time regulated sector coefficient**: `sectorReference` with the logarithm
`λ ↦ log (λ + t w(λ/t))` of the symbol of `H + W̄_t`, `t = η²` (`Jet3.regLog`), in place of
`log (λ + η²)`. -/
noncomputable def sectorRegulated (q c : ℝ) (f : ι → ι → ℝ) (η : ℝ) : ℝ :=
  -(1 / 2) * funCoeff (fun a b ↦ q / 2 * f a b) (gluonH1 q f) (gluonH2 q c f)
      (Jet3.regLog (η ^ 2)) +
    funCoeff (n := Unit) (fun a b ↦ q / 2 * f a b) (fun _ ↦ 0) (fun _ ↦ 0) (Jet3.regLog (η ^ 2))

/-- **The regulated sector coefficient is the reference one up to `O(‖f‖²)`, uniformly in the
mass** (CMP-REF, one sector): in four dimensions, for `0 < η ≤ 1`,
`|sectorRegulated q c f η - sectorReference q c f η| ≤ C ‖f‖²`. -/
theorem exists_abs_sectorRegulated_sub_le (hd : Fintype.card ι = 4) (q c : ℝ) :
    ∃ C, ∀ f : ι → ι → ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 →
      |sectorRegulated q c f η - sectorReference q c f η| ≤ C * ∑ a, ∑ b, f a b ^ 2 := by
  obtain ⟨Kg, hKg0, hKg⟩ := exists_abs_funCoeff_sub_le (ι := ι) (n := ι) (by omega)
  obtain ⟨Ku, hKu0, hKu⟩ := exists_abs_funCoeff_sub_le (ι := ι) (n := Unit) (by omega)
  obtain ⟨C₀, hC₀, hJ⟩ := Jet3.exists_abs_regLog_sub_log_le
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_derivBound_gluonH1 (ι := ι) q
  set dι : ℝ := (Fintype.card ι : ℝ)
  refine ⟨1 / 2 * (Kg * C₀ * ((c ^ 2 + q ^ 2) + dι * C₁ ^ 2 + dι * (q ^ 2 / 4))) +
    Ku * C₀ * (q ^ 2 / 4), fun f η hη hη1 ↦ ?_⟩
  set Ff := ∑ a, ∑ b, f a b ^ 2
  have hFf : 0 ≤ Ff := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _
  set F := Real.sqrt Ff
  have hFsq : F ^ 2 = Ff := Real.sq_sqrt hFf
  have hf (a b : ι) : |f a b| ≤ F := by
    refine Real.abs_le_sqrt ?_
    calc f a b ^ 2 ≤ ∑ b', f a b' ^ 2 :=
          Finset.single_le_sum (fun b' _ ↦ sq_nonneg (f a b')) (Finset.mem_univ b)
      _ ≤ Ff := Finset.single_le_sum (f := fun a' ↦ ∑ b', f a' b' ^ 2)
          (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ sq_nonneg _) (Finset.mem_univ a)
  have hθ (a b : ι) : |q / 2 * f a b| ≤ |q| / 2 * F := by
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul_of_nonneg_left (hf a b) (by positivity)
  set t := η ^ 2
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ hη.le hη1
  obtain ⟨r₁, r₂, r₃⟩ := Jet3.continuous_regLog t
  obtain ⟨l₁, l₂, l₃⟩ := Jet3.continuousOn_log ht
  have hJt := hJ t ht
  -- the gluon
  have hg := hKg (fun a b ↦ q / 2 * f a b) (gluonH1 q f) (gluonH2 q c f) (Jet3.regLog t)
    (Jet3.log t) (t := t) (C₀ := C₀) (A := (c ^ 2 + q ^ 2) * Ff) (B := dι * (C₁ * F) ^ 2)
    (F := |q| / 2 * F) ht ht1 hC₀ (by positivity) (by positivity) (continuous_gluonH1 q f)
    (continuous_gluonH2 q c f) r₁.continuousOn r₂.continuousOn r₃.continuousOn l₁ l₂ l₃ hθ
    (abs_re_trace_gluonH2_le q c f) (abs_re_trace_gluonH1_mul_self_le (hC₁ f F hf)) hJt
  -- the ghost
  have hu := hKu (fun a b ↦ q / 2 * f a b) (fun _ ↦ 0) (fun _ ↦ 0) (Jet3.regLog t)
    (Jet3.log t) (t := t) (C₀ := C₀) (A := 0) (B := 0) (F := |q| / 2 * F) ht ht1 hC₀ le_rfl
    le_rfl continuous_const continuous_const r₁.continuousOn r₂.continuousOn r₃.continuousOn
    l₁ l₂ l₃ hθ (fun κ ↦ by simp) (fun κ ↦ by simp) hJt
  have e : sectorRegulated q c f η - sectorReference q c f η =
      -(1 / 2) * (funCoeff (fun a b ↦ q / 2 * f a b) (gluonH1 q f) (gluonH2 q c f)
          (Jet3.regLog t) -
        funCoeff (fun a b ↦ q / 2 * f a b) (gluonH1 q f) (gluonH2 q c f) (Jet3.log t)) +
      (funCoeff (n := Unit) (fun a b ↦ q / 2 * f a b) (fun _ ↦ 0) (fun _ ↦ 0)
          (Jet3.regLog t) -
        funCoeff (n := Unit) (fun a b ↦ q / 2 * f a b) (fun _ ↦ 0) (fun _ ↦ 0)
          (Jet3.log t)) := by
    simp only [sectorRegulated, sectorReference, logDetCoeff_eq_funCoeff, t]
    ring
  rw [e]
  have hF2 : (|q| / 2 * F) ^ 2 = q ^ 2 / 4 * Ff := by
    rw [mul_pow, div_pow, sq_abs, hFsq]
    ring
  simp only [Fintype.card_unit, Nat.cast_one, one_mul, add_zero, zero_add] at hu
  rw [hF2] at hg hu
  calc |-(1 / 2) * (funCoeff (fun a b ↦ q / 2 * f a b) (gluonH1 q f) (gluonH2 q c f)
          (Jet3.regLog t) -
        funCoeff (fun a b ↦ q / 2 * f a b) (gluonH1 q f) (gluonH2 q c f) (Jet3.log t)) +
      (funCoeff (n := Unit) (fun a b ↦ q / 2 * f a b) (fun _ ↦ 0) (fun _ ↦ 0)
          (Jet3.regLog t) -
        funCoeff (n := Unit) (fun a b ↦ q / 2 * f a b) (fun _ ↦ 0) (fun _ ↦ 0)
          (Jet3.log t))|
      ≤ 1 / 2 * (Kg * C₀ * ((c ^ 2 + q ^ 2) * Ff + dι * (C₁ * F) ^ 2 +
          dι * (q ^ 2 / 4 * Ff))) + Ku * C₀ * (q ^ 2 / 4 * Ff) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ hu)
        rw [abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        exact mul_le_mul_of_nonneg_left hg (by norm_num)
    _ = (1 / 2 * (Kg * C₀ * ((c ^ 2 + q ^ 2) + dι * C₁ ^ 2 + dι * (q ^ 2 / 4))) +
          Ku * C₀ * (q ^ 2 / 4)) * Ff := by
        rw [mul_pow, hFsq]
        ring

/-- **The proper-time regulated reference coefficient**: `referenceCoeff` with every sector
determinant regulated by the proper-time regulator at `t = η²` (`sectorRegulated`). -/
noncomputable def regulatedReferenceCoeff (τ : N → ℝ) (f : ι → ι → ℝ) (η : ℝ) : ℝ :=
  4 / (∑ a, ∑ b, f a b ^ 2) * ∑ j, ∑ k, sectorRegulated (τ j - τ k) ((τ j + τ k) / 2) f η

omit [DecidableEq N] in
/-- **CMP-REF** (RS7 §7.2): in four dimensions the proper-time regulated reference coefficient
differs from `referenceCoeff` by an amount independent of the scale `0 < η ≤ 1` and of the
curvature `f ≠ 0`. -/
theorem exists_abs_regulatedReferenceCoeff_sub_le (hd : Fintype.card ι = 4) (τ : N → ℝ) :
    ∃ C, ∀ f : ι → ι → ℝ, f ≠ 0 → ∀ η : ℝ, 0 < η → η ≤ 1 →
      |regulatedReferenceCoeff τ f η - referenceCoeff τ f η| ≤ C := by
  choose C hC using fun j k : N ↦
    exists_abs_sectorRegulated_sub_le hd (τ j - τ k) ((τ j + τ k) / 2)
  refine ⟨4 * ∑ j, ∑ k, |C j k|, fun f hf0 η hη hη1 ↦ ?_⟩
  set F := ∑ a, ∑ b, f a b ^ 2
  have hFpos : 0 < F := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hf0
    obtain ⟨b, hb⟩ := Function.ne_iff.1 ha
    refine lt_of_lt_of_le (sq_pos_of_ne_zero hb) ?_
    calc f a b ^ 2 ≤ ∑ b', f a b' ^ 2 :=
          Finset.single_le_sum (fun b' _ ↦ sq_nonneg (f a b')) (Finset.mem_univ b)
      _ ≤ F := Finset.single_le_sum (f := fun a' ↦ ∑ b', f a' b' ^ 2)
          (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ sq_nonneg _) (Finset.mem_univ a)
  have e : regulatedReferenceCoeff τ f η - referenceCoeff τ f η = 4 / F * ∑ j, ∑ k,
      (sectorRegulated (τ j - τ k) ((τ j + τ k) / 2) f η -
        sectorReference (τ j - τ k) ((τ j + τ k) / 2) f η) := by
    unfold regulatedReferenceCoeff referenceCoeff
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Finset.sum_sub_distrib]
  have hsum : |∑ j, ∑ k, (sectorRegulated (τ j - τ k) ((τ j + τ k) / 2) f η -
      sectorReference (τ j - τ k) ((τ j + τ k) / 2) f η)| ≤ (∑ j, ∑ k, |C j k|) * F := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    exact (hC j k f η hη hη1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hFpos.le)
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / F)]
  calc 4 / F * |∑ j, ∑ k, (sectorRegulated (τ j - τ k) ((τ j + τ k) / 2) f η -
        sectorReference (τ j - τ k) ((τ j + τ k) / 2) f η)|
      ≤ 4 / F * ((∑ j, ∑ k, |C j k|) * F) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * ∑ j, ∑ k, |C j k| := by field_simp

omit [DecidableEq N] in
/-- **The heat coefficient of the regulated reference**: in four dimensions
`|regulatedReferenceCoeff τ f η - 11 C_𝔤/(24π²) log (1/η)| ≤ C` for `0 < η ≤ 1`, `f ≠ 0`
antisymmetric: `exists_abs_referenceCoeff_sub_le` and CMP-REF. -/
theorem exists_abs_regulatedReferenceCoeff_sub_log_le (hd : Fintype.card ι = 4) (τ : N → ℝ) :
    ∃ C, ∀ f : ι → ι → ℝ, (∀ a b, f b a = -f a b) → f ≠ 0 → ∀ η : ℝ, 0 < η → η ≤ 1 →
      |regulatedReferenceCoeff τ f η -
        11 * casimirConstant τ / (24 * π ^ 2) * Real.log η⁻¹| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := exists_abs_regulatedReferenceCoeff_sub_le hd τ
  obtain ⟨C₂, hC₂⟩ := exists_abs_referenceCoeff_sub_le hd τ
  refine ⟨C₁ + C₂, fun f hf hf0 η hη hη1 ↦ ?_⟩
  calc |regulatedReferenceCoeff τ f η - 11 * casimirConstant τ / (24 * π ^ 2) * Real.log η⁻¹|
      ≤ |regulatedReferenceCoeff τ f η - referenceCoeff τ f η| +
        |referenceCoeff τ f η - 11 * casimirConstant τ / (24 * π ^ 2) * Real.log η⁻¹| :=
        abs_sub_le _ _ _
    _ ≤ C₁ + C₂ := add_le_add (hC₁ f hf0 η hη hη1) (hC₂ f hf hf0 η hη hη1)

omit [DecidableEq N] in
/-- **The one-loop law from the telescope and the comparison with the regulated reference**
([CA] Lemma 4.2 (b), (P1)): with CMP-REF proved, `CMP` reduces to the comparison
`|B_k - regulatedReferenceCoeff τ f L^{-k}| ≤ C'` of the composite Gaussian normaliser with the
proper-time regulated reference (`CMP-ID`, `CMP-WB`). -/
theorem exists_abs_sum_sub_le_of_telescope_regulated (hd : Fintype.card ι = 4) (τ : N → ℝ)
    {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (hf0 : f ≠ 0) {L : ℝ} (hL : 1 < L)
    {β B : ℕ → ℝ} {C' : ℝ} (htel : ∀ k, ∑ l ∈ Finset.range k, β (l + 1) = B k)
    (hreg : ∀ k : ℕ, |B k - regulatedReferenceCoeff τ f (L ^ k)⁻¹| ≤ C') :
    ∃ c₂, ∀ k : ℕ,
      |∑ l ∈ Finset.range k, β (l + 1) - k * oneLoopConstant (casimirConstant τ) L| ≤ c₂ := by
  obtain ⟨C, hC⟩ := exists_abs_regulatedReferenceCoeff_sub_le hd τ
  refine exists_abs_sum_sub_le_of_telescope hd τ hf hf0 hL (Ccmp := 2 * (C' + C)) htel
    fun k ↦ ?_
  have hLk : 0 < L ^ k := pow_pos (zero_lt_one.trans hL) k
  have hη1 : (L ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL.le)
  calc |B k - referenceCoeff τ f (L ^ k)⁻¹|
      ≤ |B k - regulatedReferenceCoeff τ f (L ^ k)⁻¹| +
        |regulatedReferenceCoeff τ f (L ^ k)⁻¹ - referenceCoeff τ f (L ^ k)⁻¹| :=
        abs_sub_le _ _ _
    _ ≤ C' + C := add_le_add (hreg k) (hC f hf0 _ (inv_pos.2 hLk) hη1)
    _ = 2 * (C' + C) / 2 := by ring

/-! ### `B_k` as the per-site coefficient on the quantized tori -/

section PerSite

open Filter Topology
open scoped NNReal

/-- **The normalised constant-curvature coefficient** of a weighted family of per-site
log-determinant differences: `B = 4 / ∑_{a,b} f_{ab}² · ∑_i c_i [s²] P_i`, `[s²] P_i` the
coefficient of `s²` of the per-site log-determinant difference of the families `h₀ᵢ`, `h₁ᵢ` along
the quantized fluxes (`MagneticKernel.curvatureCoeff`), with the normalisation of
`referenceCoeff` and `regulatedReferenceCoeff`. -/
noncomputable def normalisedCurvatureCoeff {S : Type*} [Fintype S] {n : S → Type*}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (f : ι → ι → ℝ) (c : S → ℝ)
    (Θ : S → ι → ι → ℝ) (h₀ h₁ : ∀ i, ℝ → (ι → ℤ) → Matrix (n i) (n i) ℂ) : ℝ :=
  4 / (∑ a, ∑ b, f a b ^ 2) * ∑ i, c i * MagneticKernel.curvatureCoeff (Θ i) (h₀ i) (h₁ i)

/-- **The normalised coefficient is the normalised regulator transgression**: for families with
jets as in `MagneticKernel.HasTwistedJet.curvatureCoeff_eq` whose quantized fluxes accumulate at
`0`, `B = 4 / ∑ f² · ∑_i c_i Re 𝒯₂,ᵢ`. -/
theorem normalisedCurvatureCoeff_eq {S : Type*} [Fintype S] {n : S → Type*}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (f : ι → ι → ℝ) (c : S → ℝ)
    {Θ : S → ι → ι → ℝ} {h₀ h₁ : ∀ i, ℝ → (ι → ℤ) → Matrix (n i) (n i) ℂ}
    {J₀ J₁ : ∀ i, MagneticKernel.TJet ι (n i)} {ε : S → ℝ≥0} {B₀ B₁ : S → ℝ}
    (hε : ∀ i, 0 < ε i) (hh₀ : ∀ i, MagneticKernel.HasTwistedJet (ε i) (h₀ i) (J₀ i) (B₀ i))
    (hh₁ : ∀ i, MagneticKernel.HasTwistedJet (ε i) (h₁ i) (J₁ i) (B₁ i))
    (hu : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ κ,
      IsUnit (MagneticKernel.symbT (MagneticKernel.TJet.segment (J₀ i) (J₁ i) t).k₀ κ))
    (hacc : ∀ i, (𝓝[MagneticKernel.quantizedFluxes ι (Θ i)] (0 : ℝ)).NeBot) :
    normalisedCurvatureCoeff f c Θ h₀ h₁ = 4 / (∑ a, ∑ b, f a b ^ 2) *
      ∑ i, c i * (regulatorTransgression (Θ i) 0 (J₀ i).symb (J₁ i).symb).re := by
  unfold normalisedCurvatureCoeff
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := hacc i
  rw [(hh₀ i).curvatureCoeff_eq (hε i) (hh₁ i) (hu i)]

omit [DecidableEq N] in
/-- **The one-loop law with `B_k` the normalised constant-curvature coefficient** ([CA]
Lemma 4.2 (b), (P1)): let `B_k` be the normalised coefficient of `s²` of a weighted family of
per-site log-determinant differences on the quantized tori (`normalisedCurvatureCoeff`), for
families with jets whose quantized fluxes accumulate at `0`. If the partial sums of the
increments are the `B_k` (`TEL`) and the normalised regulator transgressions of the jets are within
`C'` of the regulated reference at the scale `L^{-k}`, then `(P1)` holds. The identification of
`B_k` with the jet quantity is `normalisedCurvatureCoeff_eq`; the comparison of the jets with the
regulated reference (`CMP-WB`) and the realisation of Bałaban's normaliser by such families
(`ID-REAL`) are not proved here. The index type `S`, the fibres `n` and the weights `c` are
bound before the scale `k`, so this statement cannot receive the `k`-step tower in the chart of
its blocks of side `L^k`, where the fibres and the weights of the families depend on `k`; the
form that can is `exists_forall_abs_normalisedCurvatureCoeff_sub_le`. -/
theorem exists_abs_sum_sub_le_of_telescope_curvatureCoeff (hd : Fintype.card ι = 4)
    (τ : N → ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (hf0 : f ≠ 0) {L : ℝ} (hL : 1 < L)
    {S : Type*} [Fintype S] {n : S → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (c : S → ℝ) {Θ : ℕ → S → ι → ι → ℝ} {h₀ h₁ : ℕ → ∀ i, ℝ → (ι → ℤ) → Matrix (n i) (n i) ℂ}
    {J₀ J₁ : ℕ → ∀ i, MagneticKernel.TJet ι (n i)} {ε : ℕ → S → ℝ≥0} {B₀ B₁ : ℕ → S → ℝ}
    (hε : ∀ k i, 0 < ε k i)
    (hh₀ : ∀ k i, MagneticKernel.HasTwistedJet (ε k i) (h₀ k i) (J₀ k i) (B₀ k i))
    (hh₁ : ∀ k i, MagneticKernel.HasTwistedJet (ε k i) (h₁ k i) (J₁ k i) (B₁ k i))
    (hu : ∀ k i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ κ,
      IsUnit (MagneticKernel.symbT (MagneticKernel.TJet.segment (J₀ k i) (J₁ k i) t).k₀ κ))
    (hacc : ∀ k i, (𝓝[MagneticKernel.quantizedFluxes ι (Θ k i)] (0 : ℝ)).NeBot)
    {β : ℕ → ℝ} {C' : ℝ}
    (htel : ∀ k, ∑ l ∈ Finset.range k, β (l + 1) =
      normalisedCurvatureCoeff f c (Θ k) (h₀ k) (h₁ k))
    (hreg : ∀ k : ℕ, |4 / (∑ a, ∑ b, f a b ^ 2) *
        ∑ i, c i * (regulatorTransgression (Θ k i) 0 (J₀ k i).symb (J₁ k i).symb).re -
      regulatedReferenceCoeff τ f (L ^ k)⁻¹| ≤ C') :
    ∃ c₂, ∀ k : ℕ,
      |∑ l ∈ Finset.range k, β (l + 1) - k * oneLoopConstant (casimirConstant τ) L| ≤ c₂ :=
  exists_abs_sum_sub_le_of_telescope_regulated hd τ hf hf0 hL htel fun k ↦ by
    rw [normalisedCurvatureCoeff_eq f c (hε k) (hh₀ k) (hh₁ k) (hu k) (hacc k)]
    exact hreg k

end PerSite

/-! ### The one-loop law for one coefficient, pointwise in the scale -/

section CoefficientLaw

open Filter Topology
open scoped NNReal Matrix

omit [DecidableEq N] in
/-- **The one-loop law for one normalised constant-curvature coefficient, with a universal
constant** (reduction of [CA] Lemma 4.2 (b), (P1), for the coefficients `B_k` themselves, in the
pointwise form): there is a constant `C`, depending on the dimension `4` and on `τ` alone, such
that for every antisymmetric `f ≠ 0`, every `L > 1`, every scale `k` and every weighted family of
per-site log-determinant differences with jets, with invertible symbols of order zero along the
segments between the jets (`hu`) and with quantized fluxes accumulating at `0` (index type,
fibres, weights, phases and kernels all chosen at that `k`), if the normalised regulator
transgression of the jets is within `C'` of the regulated reference at the scale `L^{-k}`, then
`|B - k c₀| ≤ C' + C` for the normalised coefficient `B` of the family
(`normalisedCurvatureCoeff`), `c₀ = oneLoopConstant C_𝔤 L`. `C` is the constant of
`exists_abs_regulatedReferenceCoeff_sub_log_le`. No telescope enters: for the increments
`β_l = B_l - B_{l-1}` of such coefficients `∑_{1 ≤ l ≤ k} β_l = B_k - B_0` is
`Finset.sum_range_sub`. A bound `|B_k - k c₀| ≤ c₂` uniform in `k` is the uniformity in `k` of
the comparison constant `C'`, which is not proved here (`CMP-WB`), as the realisation of
Bałaban's normaliser by such families is not (`ID-REAL`). -/
theorem exists_forall_abs_normalisedCurvatureCoeff_sub_le (hd : Fintype.card ι = 4)
    (τ : N → ℝ) :
    ∃ C : ℝ, ∀ {f : ι → ι → ℝ}, (∀ a b, f b a = -f a b) → f ≠ 0 → ∀ {L : ℝ}, 1 < L →
      ∀ (k : ℕ) {S : Type*} [Fintype S] {n : S → Type*} [∀ i, Fintype (n i)]
        [∀ i, DecidableEq (n i)] (c : S → ℝ) {Θ : S → ι → ι → ℝ}
        {h₀ h₁ : ∀ i, ℝ → (ι → ℤ) → Matrix (n i) (n i) ℂ}
        {J₀ J₁ : ∀ i, MagneticKernel.TJet ι (n i)} {ε : S → ℝ≥0} {B₀ B₁ : S → ℝ},
      (∀ i, 0 < ε i) →
      (∀ i, MagneticKernel.HasTwistedJet (ε i) (h₀ i) (J₀ i) (B₀ i)) →
      (∀ i, MagneticKernel.HasTwistedJet (ε i) (h₁ i) (J₁ i) (B₁ i)) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ κ,
        IsUnit (MagneticKernel.symbT (MagneticKernel.TJet.segment (J₀ i) (J₁ i) t).k₀ κ)) →
      (∀ i, (𝓝[MagneticKernel.quantizedFluxes ι (Θ i)] (0 : ℝ)).NeBot) →
      ∀ {C' : ℝ}, |4 / (∑ a, ∑ b, f a b ^ 2) *
          ∑ i, c i * (regulatorTransgression (Θ i) 0 (J₀ i).symb (J₁ i).symb).re -
        regulatedReferenceCoeff τ f (L ^ k)⁻¹| ≤ C' →
      |normalisedCurvatureCoeff f c Θ h₀ h₁ - k * oneLoopConstant (casimirConstant τ) L| ≤
        C' + C := by
  obtain ⟨C, hC⟩ := exists_abs_regulatedReferenceCoeff_sub_log_le hd τ
  refine ⟨C, ?_⟩
  intro f hf hf0 L hL k S _ n _ _ c Θ h₀ h₁ J₀ J₁ ε B₀ B₁ hε hh₀ hh₁ hu hacc C' hreg
  have hLk : 0 < L ^ k := pow_pos (zero_lt_one.trans hL) k
  have hη1 : (L ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL.le)
  have hdet := hC f hf hf0 (L ^ k)⁻¹ (inv_pos.2 hLk) hη1
  rw [inv_inv, Real.log_pow] at hdet
  have e : 11 * casimirConstant τ / (24 * π ^ 2) * ((k : ℝ) * Real.log L) =
      k * oneLoopConstant (casimirConstant τ) L := by
    unfold oneLoopConstant
    ring
  rw [e] at hdet
  rw [normalisedCurvatureCoeff_eq f c hε hh₀ hh₁ hu hacc]
  exact (abs_sub_le _ (regulatedReferenceCoeff τ f (L ^ k)⁻¹) _).trans (add_le_add hreg hdet)

/-- **The normalised coefficient of families measured against the identity**: for one family
`hᵢ(s)` with a jet per index, whose symbols of order zero are invertible and accretive at every
momentum and whose phases have a rational direction (`rᵢ Θᵢ` integral for some `rᵢ ≠ 0`),
`B = 4 / ∑ f² · ∑_i c_i Re 𝒯₂(1 → Jᵢ)`, the transgressions from the unit jet. The reference
families of `normalisedCurvatureCoeff_eq` are the identity kernels, their jets and the
invertibility along the segments are `MagneticKernel.hasTwistedJet_single_zero_one` and
`MagneticKernel.isUnit_symbT_segment_one`, and the accumulation of the quantized fluxes is
`MagneticKernel.nhdsWithin_quantizedFluxes_neBot`. -/
theorem normalisedCurvatureCoeff_single_zero_one_eq {S : Type*} [Fintype S] {n : S → Type*}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (f : ι → ι → ℝ) (c : S → ℝ)
    {Θ : S → ι → ι → ℝ} {h : ∀ i, ℝ → (ι → ℤ) → Matrix (n i) (n i) ℂ}
    {J : ∀ i, MagneticKernel.TJet ι (n i)} {ε : S → ℝ≥0} {B : S → ℝ}
    (hε : ∀ i, 0 < ε i) (hh : ∀ i, MagneticKernel.HasTwistedJet (ε i) (h i) (J i) (B i))
    (hunit : ∀ i κ, IsUnit (MagneticKernel.symbT (J i).k₀ κ))
    (hre : ∀ i κ (v : n i → ℂ), 0 ≤ (star v ⬝ᵥ (MagneticKernel.symbT (J i).k₀ κ *ᵥ v)).re)
    (hΘ : ∀ i, ∃ r : ℝ, r ≠ 0 ∧ ∀ a b, ∃ z : ℤ, r * Θ i a b = z) :
    normalisedCurvatureCoeff f c Θ
        (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix (n i) (n i) ℂ))) h =
      4 / (∑ a, ∑ b, f a b ^ 2) * ∑ i, c i * (regulatorTransgression (Θ i) 0
        (MagneticKernel.TJet.one : MagneticKernel.TJet ι (n i)).symb (J i).symb).re :=
  normalisedCurvatureCoeff_eq f c hε
    (fun i ↦ MagneticKernel.hasTwistedJet_single_zero_one (ε i)) hh
    (fun i ↦ MagneticKernel.isUnit_symbT_segment_one (hh i).hasExpMoments.exp₀.summable_norm
      (hunit i) (hre i))
    fun i ↦ (hΘ i).elim fun _ hr ↦ MagneticKernel.nhdsWithin_quantizedFluxes_neBot hr.1 hr.2

/-- **The normalised coefficient of the massive lattice Laplacian is a number** (all premises of
`normalisedCurvatureCoeff_single_zero_one_eq` together): for `m > 0`, one index of weight `1` and
a phase `f` with integer entries, the normalised coefficient of `s²` of the per-site
log-determinant of `Δ + m` equals the normalised real part of the regulator transgression from
the unit jet to the constant jet of `Δ + m`; the second symmetric difference that defines the
coefficient converges
(`MagneticKernel.tendsto_perSiteLogDet_secondDifference_laplaceKernel_add_smul`).
The kernel is constant
(`MagneticKernel.hasTwistedJet_const`) and its symbol `(ε(κ) + m) · 1` is invertible and
accretive. -/
theorem normalisedCurvatureCoeff_laplaceKernel_add_smul_eq {n : Type*} [Fintype n]
    [DecidableEq n] (f : ι → ι → ℝ) (hfz : ∀ a b, ∃ z : ℤ, f a b = z) {m : ℝ} (hm : 0 < m) :
    normalisedCurvatureCoeff f (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ f)
        (fun _ _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)))
        (fun _ _ ↦ ⇑(MagneticKernel.laplaceKernel ι n +
          (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ))) =
      4 / (∑ a, ∑ b, f a b ^ 2) * ∑ _i : Unit, (1 : ℝ) * (regulatorTransgression f 0
        (MagneticKernel.TJet.one : MagneticKernel.TJet ι n).symb
        (MagneticKernel.TJet.ofKJet ⟨MagneticKernel.laplaceKernel ι n +
          (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ), 0, 0⟩).symb).re :=
  normalisedCurvatureCoeff_single_zero_one_eq f (fun _ : Unit ↦ (1 : ℝ)) (ε := fun _ ↦ 1)
    (fun _ ↦ one_pos)
    (fun _ ↦ MagneticKernel.hasTwistedJet_const 1 (MagneticKernel.laplaceKernel ι n +
      (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)))
    (fun _ ↦ MagneticKernel.isUnit_symbT_laplaceKernel_add_smul hm)
    (fun _ ↦ MagneticKernel.re_star_dotProduct_symbT_laplaceKernel_add_smul_mulVec_nonneg hm)
    fun _ ↦ ⟨1, one_ne_zero, fun a b ↦ (hfz a b).imp fun z hz ↦ by rw [one_mul, hz]⟩

omit [DecidableEq N] in
/-- **The one-loop law for one family per index measured against the identity, pointwise in the
scale** (the form in which a normaliser that is one determinant enters; reduction of [CA]
Lemma 4.2 (b), (P1), for the coefficients `B_k` themselves): there is a constant `C`, depending
on the dimension `4` and on `τ` alone, such that for every antisymmetric `f ≠ 0`, every `L > 1`,
every scale `k` and every weighted family of kernels `hᵢ(s)` (index type, fibres, weights and
phases chosen at that `k`) with jets whose symbols of order zero are invertible and accretive at
every momentum and whose phases have rational directions, if the normalised transgressions from
the unit jet are within `C'` of the regulated reference at the scale `L^{-k}`, then
`|B - k c₀| ≤ C' + C` for the normalised coefficient `B` of `s²` of the weighted per-site
log-determinants `N^{-d} log |det T_N(hᵢ(s))|`. Against
`exists_abs_sum_sub_le_of_telescope_curvatureCoeff` the premises on the reference families, on
the invertibility along the segments, on the accumulation of the quantized fluxes and the
telescope are discharged; the jets of the families (`ID-REAL`) and the comparison with the
regulated reference (`CMP-WB`) are not proved here. -/
theorem exists_forall_abs_normalisedCurvatureCoeff_single_zero_one_sub_le
    (hd : Fintype.card ι = 4) (τ : N → ℝ) :
    ∃ C : ℝ, ∀ {f : ι → ι → ℝ}, (∀ a b, f b a = -f a b) → f ≠ 0 → ∀ {L : ℝ}, 1 < L →
      ∀ (k : ℕ) {S : Type*} [Fintype S] {n : S → Type*} [∀ i, Fintype (n i)]
        [∀ i, DecidableEq (n i)] (c : S → ℝ) {Θ : S → ι → ι → ℝ}
        {h : ∀ i, ℝ → (ι → ℤ) → Matrix (n i) (n i) ℂ}
        {J : ∀ i, MagneticKernel.TJet ι (n i)} {ε : S → ℝ≥0} {B : S → ℝ},
      (∀ i, 0 < ε i) →
      (∀ i, MagneticKernel.HasTwistedJet (ε i) (h i) (J i) (B i)) →
      (∀ i κ, IsUnit (MagneticKernel.symbT (J i).k₀ κ)) →
      (∀ i κ (v : n i → ℂ), 0 ≤ (star v ⬝ᵥ (MagneticKernel.symbT (J i).k₀ κ *ᵥ v)).re) →
      (∀ i, ∃ r : ℝ, r ≠ 0 ∧ ∀ a b, ∃ z : ℤ, r * Θ i a b = z) →
      ∀ {C' : ℝ}, |4 / (∑ a, ∑ b, f a b ^ 2) * ∑ i, c i *
          (regulatorTransgression (Θ i) 0
            (MagneticKernel.TJet.one : MagneticKernel.TJet ι (n i)).symb (J i).symb).re -
        regulatedReferenceCoeff τ f (L ^ k)⁻¹| ≤ C' →
      |normalisedCurvatureCoeff f c Θ
          (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix (n i) (n i) ℂ))) h -
        k * oneLoopConstant (casimirConstant τ) L| ≤ C' + C := by
  obtain ⟨C, hC⟩ := exists_forall_abs_normalisedCurvatureCoeff_sub_le hd τ
  refine ⟨C, ?_⟩
  intro f hf hf0 L hL k S _ n _ _ c Θ h J ε B hε hh hunit hre hΘ C' hreg
  exact hC hf hf0 hL k c hε
    (fun i ↦ MagneticKernel.hasTwistedJet_single_zero_one (ε i)) hh
    (fun i ↦ MagneticKernel.isUnit_symbT_segment_one (hh i).hasExpMoments.exp₀.summable_norm
      (hunit i) (hre i))
    (fun i ↦ (hΘ i).elim fun _ hr ↦ MagneticKernel.nhdsWithin_quantizedFluxes_neBot hr.1 hr.2)
    hreg

omit [DecidableEq N] in
/-- **The Casimir constant of a constant weight is zero**: `C_𝔤 = ∑_{j,k} (τ_j - τ_k)² = 0` for
a constant `τ`; so `casimirConstant τ ≠ 0` needs a non-constant `τ`. -/
theorem casimirConstant_const (c : ℝ) : casimirConstant (fun _ : N ↦ c) = 0 := by
  simp [casimirConstant]

omit [DecidableEq N] in
/-- **All premises of `exists_forall_abs_normalisedCurvatureCoeff_single_zero_one_sub_le`
together, at a toy instance**: in four dimensions, at the colourless generator `τ = 0`, for an
antisymmetric nonzero `f` with integer entries taken as the phase, one index of weight `1` and the
massive lattice Laplacian `Δ + m`, `m > 0`, measured against the identity: the kernel has the
constant jet, its symbol `(ε(κ) + m) · 1` is invertible and accretive, the phase direction is
rational, and the comparison with the regulated reference holds at every scale with one constant
(the absolute value of the normalised transgression plus the bound of the reference), because the
Casimir constant of `τ = 0` vanishes and the regulated reference is then bounded in the scale
(`exists_abs_regulatedReferenceCoeff_sub_log_le`). The law then gives `|B - k c₀| ≤ c₂` for every
`k`, with `c₀ = 0`: a statement without content, whose proof is the joint satisfiability of the
premises. The comparison is the premise that depends on the regime: for
`casimirConstant τ ≠ 0` (which needs a non-constant `τ`: `casimirConstant_const`) it is not
proved here for any family. -/
theorem exists_abs_normalisedCurvatureCoeff_laplaceKernel_add_smul_sub_le
    (hd : Fintype.card ι = 4) {n : Type*} [Fintype n] [DecidableEq n] {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) (hf0 : f ≠ 0) (hfz : ∀ a b, ∃ z : ℤ, f a b = z) {m : ℝ}
    (hm : 0 < m) :
    ∃ c₂ : ℝ, ∀ {L : ℝ}, 1 < L → ∀ k : ℕ,
      |normalisedCurvatureCoeff f (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ f)
          (fun _ _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)))
          (fun _ _ ↦ ⇑(MagneticKernel.laplaceKernel ι n +
            (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ))) -
        k * oneLoopConstant (casimirConstant (0 : N → ℝ)) L| ≤ c₂ := by
  obtain ⟨C, hC⟩ :=
    exists_forall_abs_normalisedCurvatureCoeff_single_zero_one_sub_le hd (0 : N → ℝ)
  obtain ⟨Cr, hCr⟩ := exists_abs_regulatedReferenceCoeff_sub_log_le hd (0 : N → ℝ)
  have h0 : casimirConstant (0 : N → ℝ) = 0 := by simp [casimirConstant]
  refine ⟨|4 / (∑ a, ∑ b, f a b ^ 2) * ∑ _i : Unit, (1 : ℝ) * (regulatorTransgression f 0
      (MagneticKernel.TJet.one : MagneticKernel.TJet ι n).symb
      (MagneticKernel.TJet.ofKJet ⟨MagneticKernel.laplaceKernel ι n +
        (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ), 0, 0⟩).symb).re| + Cr + C, ?_⟩
  intro L hL k
  refine hC hf hf0 hL k (fun _ : Unit ↦ (1 : ℝ)) (ε := fun _ ↦ 1) (Θ := fun _ ↦ f)
    (fun _ ↦ one_pos)
    (fun _ ↦ MagneticKernel.hasTwistedJet_const 1 (MagneticKernel.laplaceKernel ι n +
      (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)))
    (fun _ ↦ MagneticKernel.isUnit_symbT_laplaceKernel_add_smul hm)
    (fun _ ↦ MagneticKernel.re_star_dotProduct_symbT_laplaceKernel_add_smul_mulVec_nonneg hm)
    (fun _ ↦ ⟨1, one_ne_zero, fun a b ↦ (hfz a b).imp fun z hz ↦ by rw [one_mul, hz]⟩) ?_
  have hLk : 0 < L ^ k := pow_pos (zero_lt_one.trans hL) k
  have hη1 : (L ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL.le)
  have hb := hCr f hf hf0 (L ^ k)⁻¹ (inv_pos.2 hLk) hη1
  rw [h0, mul_zero, zero_div, zero_mul] at hb
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero, abs_sub_comm]
  exact add_le_add le_rfl hb

/-- The toy instance of `exists_abs_normalisedCurvatureCoeff_laplaceKernel_add_smul_sub_le` at
non-constant data: `ι = Fin 4`, the antisymmetric integral curvature `f a b = a - b`, the fibre
`Fin 1` and two colours with `τ = 0`. Its data hypotheses hold: the dimension is `4`, `f` is
antisymmetric, `f 1 0 = 1 ≠ 0` and the entries of `f` are integers. -/
theorem exists_abs_normalisedCurvatureCoeff_laplaceKernel_add_smul_sub_le_fin_four {m : ℝ}
    (hm : 0 < m) :
    ∃ c₂ : ℝ, ∀ {L : ℝ}, 1 < L → ∀ k : ℕ,
      |normalisedCurvatureCoeff (fun a b : Fin 4 ↦ ((a : ℕ) : ℝ) - ((b : ℕ) : ℝ))
          (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ fun a b : Fin 4 ↦ ((a : ℕ) : ℝ) - ((b : ℕ) : ℝ))
          (fun _ _ ↦ ⇑(Finsupp.single (0 : Fin 4 → ℤ) (1 : Matrix (Fin 1) (Fin 1) ℂ)))
          (fun _ _ ↦ ⇑(MagneticKernel.laplaceKernel (Fin 4) (Fin 1) +
            (m : ℂ) • Finsupp.single (0 : Fin 4 → ℤ) (1 : Matrix (Fin 1) (Fin 1) ℂ))) -
        k * oneLoopConstant (casimirConstant (0 : Fin 2 → ℝ)) L| ≤ c₂ :=
  exists_abs_normalisedCurvatureCoeff_laplaceKernel_add_smul_sub_le (N := Fin 2)
    (Fintype.card_fin 4) (fun a b ↦ (neg_sub _ _).symm)
    (fun h ↦ by
      have h10 := congrFun (congrFun h 1) 0
      simp at h10)
    (fun a b ↦ ⟨((a : ℕ) : ℤ) - ((b : ℕ) : ℤ), by simp⟩) hm

end CoefficientLaw

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_forall_abs_normalisedCurvatureCoeff_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_forall_abs_normalisedCurvatureCoeff_sub_le

/-- info:
'LatticeGauge.normalisedCurvatureCoeff_single_zero_one_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalisedCurvatureCoeff_single_zero_one_eq

/-- info:
'LatticeGauge.normalisedCurvatureCoeff_laplaceKernel_add_smul_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalisedCurvatureCoeff_laplaceKernel_add_smul_eq

/-- info:
'LatticeGauge.exists_forall_abs_normalisedCurvatureCoeff_single_zero_one_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_forall_abs_normalisedCurvatureCoeff_single_zero_one_sub_le

/-- info:
'LatticeGauge.exists_abs_normalisedCurvatureCoeff_laplaceKernel_add_smul_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_abs_normalisedCurvatureCoeff_laplaceKernel_add_smul_sub_le

/-- info:
'LatticeGauge.exists_abs_normalisedCurvatureCoeff_laplaceKernel_add_smul_sub_le_fin_four' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_abs_normalisedCurvatureCoeff_laplaceKernel_add_smul_sub_le_fin_four

/-- info:
'LatticeGauge.casimirConstant_const' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.casimirConstant_const
