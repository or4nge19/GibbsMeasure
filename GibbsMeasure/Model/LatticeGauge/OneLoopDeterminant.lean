/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GluonSymbol
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticDeterminant
public import GibbsMeasure.Model.LatticeGauge.OneLoop

/-!
# The heat coefficient of the reference determinants

The *reference functional* of the lattice one-loop law is
`-½ log det (D²_W + η²) + log det (Δ₀ + η²)`: `D²_W` the Wilson Hessian in background Feynman
gauge, `Δ₀` the Faddeev–Popov operator. On a constant curvature background `f t₀` (`t₀ = diag τ`)
both split into the sectors `(j, k)` of charge `q = τ_j - τ_k` (`SectorHessian.lean`,
`ConstantCurvature.lean`), with reduced symbols `ε + H⁽¹⁾ + H⁽²⁾` (`GluonSymbol.lean`;
`feynmanForm_curvatureField`, `hermPart_feynmanKernelSymbol`) and `ε`
(`ghostForm_curvatureField`, `ghostKernelSymbol_chargePhase`).
The coefficient of `f²` of the trace per cell of the logarithm is `MagneticSymbol.logDetCoeff`.

* `sectorReference q c f η`: the coefficient of `f²` of the reference functional per cell in the
  sector `(q, c)`, at the mass `η`.
* `referenceCoeff τ f η = 2 ∑_{j,k} sectorReference / Σ_f`, `Σ_f = ∑_{μ<ν} f_{μν}²`: the
  coefficient of the reference functional normalised as `½ β Σ_f` per cell (the coefficient `β`
  of a gauge-invariant quadratic form `½ β ∑_{μ<ν} |F_{μν}|²` on a constant curvature `F = f t₀`).
* `exists_abs_referenceCoeff_sub_le`: **the heat coefficient**: in four dimensions there is
  `C_det`, independent of `η` and of `f`, with
  `|referenceCoeff τ f η - 11 C_𝔤 / (24π²) · log (1/η)| ≤ C_det` for `0 < η ≤ 1`, `f ≠ 0`
  antisymmetric, `C_𝔤 = ∑_{j,k} (τ_j - τ_k)² = tr (ad t₀)²` (`casimirConstant`).
* `exists_abs_sum_sub_le_of_telescope`: **the one-loop law from the telescope and the
  comparison** ([CA] Lemma 4.2 (b)): if the partial sums of the increments `β_l` are the composite
  coefficients `B_k` (`TEL`) and `|B_k - referenceCoeff τ f L^{-k}| ≤ C_cmp / 2` (`CMP`), then
  `|∑_{l ≤ k} β_l - k c₀| ≤ C_det + C_cmp / 2` for every `k`, `c₀ = (11 C_𝔤/24π²) log L`
  (`oneLoopConstant`), and every window obeys `abs_sum_Ico_sub_le`. `TEL` and `CMP` are owed
  (assumption register, Wave 2B: `RESP-AFF`, `GN-WALK`; `CMP-ID`, `CMP-WB`, `CMP-REF`).

The coefficient is derived: in a sector of charge `q` the gluon determinant carries
`(n/3 · q²/4 - ½ · 4 q²) ‖f‖² = -(5/3) q² ‖f‖²` per `16π² log η⁻²` (the paramagnetic `-2` from
`H⁽¹⁾(0) = -2iq f`, `MagneticSymbol` term `n/12` from the magnetic functional calculus, `n = 4`),
the ghost `q²/12 ‖f‖²`; `-½ (-5/3) + 1/12 = 11/12`. Summed over the sectors with
`∑ q² = C_𝔤` this is `11 C_𝔤/(48π²) Σ_f log (1/η)` per cell. For `t₀` traceless with
`tr t₀² = N` (unnormalised trace) `C_𝔤 = 2N²` (`Matrix.trace_commutator_comp_commutator_self`).

The two log-determinant coefficients are the proper-time transforms of the coefficients of `s²`
of the heat traces per cell of the sector operators on `ℓ²(ℤ⁴)`
(`sectorReference_eq_properTime` in `OneLoopOperator.lean`), and `sectorReference q c f η` is the
coefficient of `s²` of the proper-time one-loop functional per cell of the sector at the curvature
`s f` (`exists_abs_sectorProperTime_sub_le` in `OneLoopLogDet.lean`). The coefficient along a
constant curvature field of a finitely supported Hessian kernel with vanishing zeroth and isotropic
second moments is its coupling-increment coefficient (`cfCoeff_eq_quarter_incrementCoeff_mul` in
`SecondMoment.lean`); the coupling increment of a decaying localised family is
`couplingIncrement` (`CouplingIncrement.lean`). Not formalised: the Hessian kernel at `U = 1` of
the reference functional along non-constant fields, its decay, its zeroth and second moments, and
hence the identification of this coefficient with that coupling increment.
-/

@[expose] public section

open Real

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The phase `θ = (q/2) f` as a linear function of the entries of `f`. -/
noncomputable def halfChargeTheta (q : ℝ) (i : ι × ι) : ι → ι → ℝ :=
  fun a b ↦ if (a, b) = i then q / 2 else 0

theorem sum_mul_halfChargeTheta (q : ℝ) (f : ι → ι → ℝ) (a b : ι) :
    ∑ i : ι × ι, f i.1 i.2 * halfChargeTheta q i a b = q / 2 * f a b := by
  simp only [halfChargeTheta, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- **The coefficient of `f²` of the reference functional per cell** in the sector of charge `q`
and centre `c`: `-½ [f²] log det_□ (D²_W + η²) + [f²] log det_□ (Δ₀ + η²)`. -/
noncomputable def sectorReference (q c : ℝ) (f : ι → ι → ℝ) (η : ℝ) : ℝ :=
  -(1 / 2) * MagneticSymbol.logDetCoeff (fun a b ↦ q / 2 * f a b) (gluonH1 q f) (gluonH2 q c f)
      (η ^ 2) +
    MagneticSymbol.logDetCoeff (n := Unit) (fun a b ↦ q / 2 * f a b) (fun _ ↦ 0) (fun _ ↦ 0)
      (η ^ 2)

/-- The Casimir constant `C_𝔤 = ∑_{j,k} (τ_j - τ_k)² = tr (ad t₀)²` of `t₀ = diag τ`. -/
def casimirConstant (τ : N → ℝ) : ℝ :=
  ∑ j, ∑ k, (τ j - τ k) ^ 2

/-- **The reference coefficient** `B^ref`: the coefficient of `f²` of the reference functional
per cell, summed over the sectors and normalised by `½ Σ_f = ¼ ∑_{a,b} f_{ab}²`. -/
noncomputable def referenceCoeff (τ : N → ℝ) (f : ι → ι → ℝ) (η : ℝ) : ℝ :=
  4 / (∑ a, ∑ b, f a b ^ 2) * ∑ j, ∑ k, sectorReference (τ j - τ k) ((τ j + τ k) / 2) f η

/-- **The heat coefficient of one sector**:
`sectorReference q c f η = (11/96π²) q² ‖f‖² log η⁻¹ + O(‖f‖²)`, uniformly in `f` and
`0 < η ≤ 1`. -/
theorem exists_abs_sectorReference_sub_le (hd : Fintype.card ι = 4) (q c : ℝ) :
    ∃ C, ∀ f : ι → ι → ℝ, (∀ a b, f b a = -f a b) → ∀ η : ℝ, 0 < η → η ≤ 1 →
      |sectorReference q c f η - 11 / (96 * π ^ 2) * q ^ 2 * (∑ a, ∑ b, f a b ^ 2) *
        Real.log η⁻¹| ≤ C * ∑ a, ∑ b, f a b ^ 2 := by
  -- the gluon
  obtain ⟨Cg, hCg⟩ := MagneticSymbol.exists_abs_logDetCoeff_sub_le (n := ι) hd
    (halfChargeTheta q) (gluonH1Coeff q) (gluonH2Coeff q c)
    (contDiff_re_trace_gluonH1Coeff q) (continuous_re_trace_gluonH2Coeff q c)
  -- the ghost
  obtain ⟨Cs, hCs⟩ := MagneticSymbol.exists_abs_logDetCoeff_sub_le (n := Unit) hd
    (halfChargeTheta q) (fun _ _ ↦ (0 : Matrix Unit Unit ℂ)) (fun _ _ _ ↦ 0)
    (fun _ _ ↦ by simp only [mul_zero, Matrix.trace_zero, Complex.zero_re]; exact contDiff_const)
    (fun _ _ ↦ by simp only [Matrix.trace_zero, Complex.zero_re]; exact continuous_const)
  refine ⟨|Cg| / 2 + |Cs|, fun f hf η hη hη1 ↦ ?_⟩
  have hm : 0 < η ^ 2 := by positivity
  have hm1 : η ^ 2 ≤ 1 := by nlinarith
  have hx : ∑ i : ι × ι, f i.1 i.2 ^ 2 = ∑ a, ∑ b, f a b ^ 2 :=
    Fintype.sum_prod_type (fun i : ι × ι ↦ f i.1 i.2 ^ 2)
  have h₁ := hCg (fun i ↦ f i.1 i.2) (η ^ 2) hm hm1
  have h₂ := hCs (fun i ↦ f i.1 i.2) (η ^ 2) hm hm1
  simp only [sum_mul_halfChargeTheta, ← gluonH1_eq_sum, ← gluonH2_eq_sum, hx, smul_zero,
    Finset.sum_const_zero, mul_zero] at h₁ h₂
  -- the coefficients
  have hsq : ∑ a, ∑ b, (q / 2 * f a b) ^ 2 = q ^ 2 / 4 * ∑ a, ∑ b, f a b ^ 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsq, re_trace_gluonH1_zero_sq q hf] at h₁
  rw [hsq] at h₂
  simp only [Matrix.trace_zero, Complex.zero_re] at h₂
  have hcard : (Fintype.card ι : ℝ) = 4 := by exact_mod_cast hd
  rw [hcard] at h₁
  simp only [Fintype.card_unit, Nat.cast_one] at h₂
  set F := ∑ a, ∑ b, f a b ^ 2
  have hF : 0 ≤ F := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _
  have hlog : Real.log (η ^ 2)⁻¹ = 2 * Real.log η⁻¹ := by
    rw [← inv_pow, Real.log_pow]
    norm_num
  rw [hlog] at h₁ h₂
  unfold sectorReference
  set G := MagneticSymbol.logDetCoeff (fun a b ↦ q / 2 * f a b) (gluonH1 q f) (gluonH2 q c f)
    (η ^ 2)
  set S := MagneticSymbol.logDetCoeff (n := Unit) (fun a b ↦ q / 2 * f a b) (fun _ ↦ 0)
    (fun _ ↦ 0) (η ^ 2)
  have hπ : 0 < π ^ 2 := by positivity
  calc |-(1 / 2) * G + S - 11 / (96 * π ^ 2) * q ^ 2 * F * Real.log η⁻¹|
      = |-(1 / 2) * (G - (4 / 3 * (q ^ 2 / 4 * F) - 4 * q ^ 2 * F / 2) /
            (16 * π ^ 2) * (2 * Real.log η⁻¹)) +
        (S - (1 / 3 * (q ^ 2 / 4 * F) - 0 / 2) / (16 * π ^ 2) * (2 * Real.log η⁻¹))| := by
        congr 1
        field_simp
        ring
    _ ≤ 1 / 2 * (Cg * F) + Cs * F := by
        refine (abs_add_le _ _).trans (add_le_add ?_ h₂)
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left h₁ (by norm_num)
    _ ≤ (|Cg| / 2 + |Cs|) * F := by
        have := le_abs_self Cg
        have := le_abs_self Cs
        nlinarith

omit [DecidableEq N] in
/-- **The heat coefficient of the reference determinants** (the Bałaban-free half `C_det` of the
one-loop law): in four dimensions, for `t₀ = diag τ` there is `C_det` such that for every
antisymmetric `f ≠ 0` and `0 < η ≤ 1`,
`|B^ref - 11 C_𝔤 / (24π²) log (1/η)| ≤ C_det`, `C_𝔤 = ∑_{j,k} (τ_j - τ_k)²`. -/
theorem exists_abs_referenceCoeff_sub_le (hd : Fintype.card ι = 4) (τ : N → ℝ) :
    ∃ C, ∀ f : ι → ι → ℝ, (∀ a b, f b a = -f a b) → f ≠ 0 → ∀ η : ℝ, 0 < η → η ≤ 1 →
      |referenceCoeff τ f η - 11 * casimirConstant τ / (24 * π ^ 2) * Real.log η⁻¹| ≤ C := by
  choose C hC using fun j k : N ↦
    exists_abs_sectorReference_sub_le hd (τ j - τ k) ((τ j + τ k) / 2)
  refine ⟨4 * ∑ j, ∑ k, |C j k|, fun f hf hf0 η hη hη1 ↦ ?_⟩
  set F := ∑ a, ∑ b, f a b ^ 2
  have hFpos : 0 < F := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hf0
    obtain ⟨b, hb⟩ := Function.ne_iff.1 ha
    refine lt_of_lt_of_le (sq_pos_of_ne_zero hb) ?_
    calc f a b ^ 2 ≤ ∑ b', f a b' ^ 2 :=
          Finset.single_le_sum (fun b' _ ↦ sq_nonneg (f a b')) (Finset.mem_univ b)
      _ ≤ F := Finset.single_le_sum (f := fun a' ↦ ∑ b', f a' b' ^ 2)
          (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ sq_nonneg _) (Finset.mem_univ a)
  have hsum : |∑ j, ∑ k, sectorReference (τ j - τ k) ((τ j + τ k) / 2) f η -
      11 / (96 * π ^ 2) * casimirConstant τ * F * Real.log η⁻¹| ≤ (∑ j, ∑ k, |C j k|) * F := by
    have : ∑ j, ∑ k, sectorReference (τ j - τ k) ((τ j + τ k) / 2) f η -
        11 / (96 * π ^ 2) * casimirConstant τ * F * Real.log η⁻¹ =
        ∑ j, ∑ k, (sectorReference (τ j - τ k) ((τ j + τ k) / 2) f η -
          11 / (96 * π ^ 2) * (τ j - τ k) ^ 2 * F * Real.log η⁻¹) := by
      simp only [casimirConstant, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [this, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    exact (hC j k f hf η hη hη1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hFpos.le)
  unfold referenceCoeff
  have key : 4 / F * ∑ j, ∑ k, sectorReference (τ j - τ k) ((τ j + τ k) / 2) f η -
      11 * casimirConstant τ / (24 * π ^ 2) * Real.log η⁻¹ =
      4 / F * (∑ j, ∑ k, sectorReference (τ j - τ k) ((τ j + τ k) / 2) f η -
        11 / (96 * π ^ 2) * casimirConstant τ * F * Real.log η⁻¹) := by
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / F)]
  calc 4 / F * |∑ j, ∑ k, sectorReference (τ j - τ k) ((τ j + τ k) / 2) f η -
        11 / (96 * π ^ 2) * casimirConstant τ * F * Real.log η⁻¹|
      ≤ 4 / F * ((∑ j, ∑ k, |C j k|) * F) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * ∑ j, ∑ k, |C j k| := by
        field_simp

omit [DecidableEq N] in
/-- **The one-loop law from the telescope and the comparison** ([CA] Lemma 4.2 (b), (P1)): in four
dimensions, for `L > 1`, a fixed generator `t₀ = diag τ` and a fixed nonzero antisymmetric `f`, if
the partial sums of the increments are the composite coefficients, `∑_{l < k} β_{l+1} = B_k`
(`TEL`), and `|B_k - referenceCoeff τ f L^{-k}| ≤ C_cmp / 2` (`CMP`), then there is `c₂`,
independent of `k`, with `|∑_{l < k} β_{l+1} - k c₀| ≤ c₂`, `c₀ = oneLoopConstant C_𝔤 L`. -/
theorem exists_abs_sum_sub_le_of_telescope (hd : Fintype.card ι = 4) (τ : N → ℝ)
    {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (hf0 : f ≠ 0) {L : ℝ} (hL : 1 < L)
    {β B : ℕ → ℝ} {Ccmp : ℝ} (htel : ∀ k, ∑ l ∈ Finset.range k, β (l + 1) = B k)
    (hcmp : ∀ k : ℕ, |B k - referenceCoeff τ f (L ^ k)⁻¹| ≤ Ccmp / 2) :
    ∃ c₂, ∀ k : ℕ,
      |∑ l ∈ Finset.range k, β (l + 1) - k * oneLoopConstant (casimirConstant τ) L| ≤ c₂ := by
  obtain ⟨C, hC⟩ := exists_abs_referenceCoeff_sub_le hd τ
  refine ⟨C + Ccmp / 2, fun k ↦ ?_⟩
  have hLk : 0 < L ^ k := pow_pos (zero_lt_one.trans hL) k
  have hη1 : (L ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL.le)
  have hdet := hC f hf hf0 (L ^ k)⁻¹ (inv_pos.2 hLk) hη1
  rw [inv_inv, Real.log_pow] at hdet
  have e : 11 * casimirConstant τ / (24 * π ^ 2) * ((k : ℝ) * Real.log L) =
      k * oneLoopConstant (casimirConstant τ) L := by
    unfold oneLoopConstant
    ring
  rw [e] at hdet
  rw [htel k]
  calc |B k - k * oneLoopConstant (casimirConstant τ) L|
      ≤ |B k - referenceCoeff τ f (L ^ k)⁻¹| +
        |referenceCoeff τ f (L ^ k)⁻¹ - k * oneLoopConstant (casimirConstant τ) L| :=
        abs_sub_le _ _ _
    _ ≤ Ccmp / 2 + C := add_le_add (hcmp k) hdet
    _ = C + Ccmp / 2 := add_comm _ _

end LatticeGauge
