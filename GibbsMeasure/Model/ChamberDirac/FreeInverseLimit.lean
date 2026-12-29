/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreeSingularPart
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.ShiftedLatticeSummable
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The rescaled free chamber inverse and its light-sector limit

The physical inverse `R_η = η (D^ch[0] + m̄ η)⁻¹` of the free chamber operator at spacing `η` is the
multiplier `R_η(P) = η 𝒟_{m̄η}(ηP)⁻¹` on the momenta `P` with `ηP ∈ [-π, π]^(n+1)`. This file owns
the bounds on that symbol used in the lattice-to-continuum limit of the fourth response:

* `exists_isUnit_and_l2_opNorm_ringInverse_chamberSymbol_le`: `‖𝒟_m(q)⁻¹‖ ≤ C_ρ (m + |q|)⁻¹` for
  real `q ∈ [-π, π]^(n+1)` and every mass `m ≥ 0`, `(m, q) ≠ 0` (for `m ≤ 1` the order `-1` bound
  `exists_norm_iteratedFDeriv_inverse_complexChamberSymbol_le`, from the block inverse; for
  `m ≥ 1` the real part `Re 𝒟_m ≥ m`);
* `exists_isUnit_and_l2_opNorm_smul_ringInverse_chamberSymbol_le`
  ([QED3] eq:short-response-inverse-bound): `‖η 𝒟_{m̄η}(ηP)⁻¹‖ ≤ C_{ρ,m̄} (1 + |P|)⁻¹`;
* `exists_l2_opNorm_smul_ringInverse_chamberSymbol_sub_le`,
  `tendsto_l2_opNorm_smul_ringInverse_chamberSymbol_sub`: the light-sector limit
  `η 𝒟_{m̄η}(ηP)⁻¹ → J (m̄ + iκγ · P)⁻¹ J*`, with the rate `‖R_η(P) - J (m̄ + iκγ·P)⁻¹ J*‖ ≤ C η`
  uniform in `P`, from the singular part of the inverse
  (`exists_l2_opNorm_ringInverse_chamberSymbol_sub_le`) and the homogeneity
  `m̄η + iκγ · ηP = η (m̄ + iκγ · P)` (`lightDiracSymbol_mul`);
* `exists_l2_opNorm_ite_smul_ringInverse_chamberSymbol_sub_le`: the uniform majorant
  `‖1_{𝓑_η}(P) R_η(P) - J (m̄ + iκγ · P)⁻¹ J*‖ ≤ B / (1 + |P|)`;
* `tendsto_tsum_l2_opNorm_ite_smul_ringInverse_chamberSymbol_sub_pow_four` (eq:short-response-S4
  reduced to the fibres): over the antiperiodic momenta `P_k = (2π/R)(k + ½)`,
  `∑_k ‖1_{𝓑_η}(P_k) R_η(P_k) - J (m̄ + iκγ · P_k)⁻¹ J*‖⁴ → 0` as `η ↓ 0`, by dominated summation.

Here `|P|` is the Euclidean norm and `κ = lightCoeff w` (`κ = 1` for the standard weights). The
multiplier `J (m̄ + iκγ · P)⁻¹ J*` is `κ⁻¹ J S^R_{m̄/κ} J*`
(`lp_diagonal_toEuclideanCLM_lightLift_ringInverse_lightDiracSymbol`, `LightResolvent`). The
embedding of the lattice space into the common Fourier space `ℓ²(𝒫_R; V)` under which
`η (D^ch[0] + m̄ η)⁻¹` is this multiplier, and eq:short-response-S4 itself, are in
`FourierEmbedding` (`fourierEmbedding_comp_smul_ringInverse_comp_adjoint`,
`tendsto_eSchattenNorm_four_fourierEmbedding_sub`).

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`, L15965–15989,
  eq:short-response-inverse-bound.
-/

@[expose] public section

open Filter Finset Matrix
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}

/-- The light coefficient `κ = w_last / (2(n + 1))` is positive for positive weights. -/
theorem lightCoeff_pos (hw0 : ∀ i, 0 < w i) : 0 < lightCoeff w :=
  div_pos (hw0 _) (by positivity)

/-- `∑_μ q_μ² ≤ (n + 1) π²` on the cube `[-π, π]^(n+1)`. -/
theorem sum_sq_le_mul_pi_sq {q : Fin (n + 1) → ℝ} (hq : ∀ μ, |q μ| ≤ Real.pi) :
    ∑ μ, q μ ^ 2 ≤ ((n : ℝ) + 1) * Real.pi ^ 2 := by
  calc ∑ μ, q μ ^ 2 ≤ ∑ _μ : Fin (n + 1), Real.pi ^ 2 :=
        sum_le_sum fun μ _ ↦ sq_le_sq' (abs_le.1 (hq μ)).1 (abs_le.1 (hq μ)).2
    _ = ((n : ℝ) + 1) * Real.pi ^ 2 := by simp

/-- **`Re 𝒟_m(q) ≥ m`**: `‖𝒟_m(q)⁻¹‖ ≤ m⁻¹` for `m > 0`, `ρ ≥ 0`, `wᵢ ≥ 0`. -/
theorem isUnit_and_l2_opNorm_ringInverse_chamberSymbol_le_inv (hγ : ∀ μ, (γ μ).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) {m : ℝ} (hm : 0 < m) (q : Fin (n + 1) → ℝ) :
    IsUnit (chamberSymbol γ w ρ m q) ∧ ‖Ring.inverse (chamberSymbol γ w ρ m q)‖ ≤ m⁻¹ := by
  rw [← nonsing_inv_eq_ringInverse]
  refine isUnit_and_l2_opNorm_inv_le_of_sum_norm_sq_le (inv_nonneg.2 hm.le) fun v ↦ ?_
  have hre := mul_re_dotProduct_le_re_dotProduct_chamberDirac_mulVec
    (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) w ρ (m + ρ / 2 * ∑ i, w i) hγ hρ hw0 v
  have hvv : star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by rw [star_dotProduct_self_eq]; rfl
  rw [add_sub_cancel_right, hvv, Complex.ofReal_re] at hre
  have h := sq_mul_sum_norm_sq_le_sum_norm_mulVec_sq (A := chamberSymbol γ w ρ m q) hm.le v hre
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hm 2), mul_comm]
  exact h

/-- **The inverse chamber symbol has order `-1`, uniformly in the mass** ([QED3] proof of
`prop:response-fourth`, L15971–15974): there is `C_ρ` with `‖𝒟_m(q)⁻¹‖ ≤ C_ρ (m + |q|)⁻¹` for real
`q ∈ [-π, π]^(n+1)` and every `m ≥ 0` with `(m, q) ≠ 0`, where `𝒟_m(q)` is invertible. -/
theorem exists_isUnit_and_l2_opNorm_ringInverse_chamberSymbol_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, ∀ m : ℝ, 0 ≤ m → ∀ q : Fin (n + 1) → ℝ, (∀ μ, |q μ| ≤ Real.pi) →
      0 < ∑ μ, q μ ^ 2 + m ^ 2 →
      IsUnit (chamberSymbol γ w ρ m q) ∧
        ‖Ring.inverse (chamberSymbol γ w ρ m q)‖ ≤ C / (m + √(∑ μ, q μ ^ 2)) := by
  obtain ⟨κ, hκ, -, hord⟩ :=
    exists_norm_iteratedFDeriv_inverse_complexChamberSymbol_le γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨C0, hC0⟩ := hord 0
  set A := √(((n : ℝ) + 1) * Real.pi ^ 2)
  refine ⟨max (√2 * max C0 0) (1 + A), fun m hm q hq hpos ↦ ?_⟩
  set r2 := ∑ μ, q μ ^ 2
  have hr2 : 0 ≤ r2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrA : √r2 ≤ A := Real.sqrt_le_sqrt (sum_sq_le_mul_pi_sq hq)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hden : 0 < m + √r2 := by
    rcases hm.eq_or_lt with h | h
    · subst h
      have : 0 < r2 := by simpa using hpos
      simpa using Real.sqrt_pos.2 this
    · exact add_pos_of_pos_of_nonneg h (Real.sqrt_nonneg _)
  rcases le_or_gt m 1 with hm1 | hm1
  · set z : Fin (n + 1) → ℂ := fun μ ↦ (q μ : ℂ)
    have hz := hC0 m hm hm1 z (fun μ ↦ by
        simp only [z, Complex.ofReal_re]
        linarith [hq μ, Real.pi_pos])
      (fun μ ↦ by simp only [z, Complex.ofReal_im, abs_zero]; positivity)
      (by simpa [z] using hpos)
    have hunit : IsUnit (chamberSymbol γ w ρ m q) := by
      have := isUnit_complexChamberSymbol_of_mem γ w ρ hz.1
      simpa only [z, complexChamberSymbol_ofReal] using this
    refine ⟨hunit, ?_⟩
    have hH := hz.2 0 le_rfl
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, _root_.zpow_neg_one, z,
      Complex.ofReal_re, complexChamberSymbol_ofReal] at hH
    have hsq : 0 < r2 + m ^ 2 := hpos
    have hroot : m + √r2 ≤ √2 * √(r2 + m ^ 2) := by
      rw [← Real.sqrt_mul (by norm_num)]
      refine Real.le_sqrt_of_sq_le ?_
      have := Real.sq_sqrt hr2
      nlinarith [sq_nonneg (m - √r2)]
    calc ‖Ring.inverse (chamberSymbol γ w ρ m q)‖ ≤ C0 * (√(r2 + m ^ 2))⁻¹ := hH
      _ ≤ max C0 0 * (√(r2 + m ^ 2))⁻¹ := by gcongr; exact le_max_left _ _
      _ = √2 * max C0 0 / (√2 * √(r2 + m ^ 2)) := by
          field_simp
      _ ≤ √2 * max C0 0 / (m + √r2) := by gcongr
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · obtain ⟨hunit, hinv⟩ :=
      isUnit_and_l2_opNorm_ringInverse_chamberSymbol_le_inv hγ hρ.le (fun i ↦ (hw0 i).le)
        (zero_lt_one.trans hm1) q
    refine ⟨hunit, hinv.trans ?_⟩
    have hm0 : 0 < m := zero_lt_one.trans hm1
    calc m⁻¹ ≤ (1 + A) / (m + √r2) := by
          rw [inv_eq_one_div, div_le_div_iff₀ hm0 hden]
          nlinarith
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **eq:short-response-inverse-bound** ([QED3] proof of `prop:response-fourth`, L15980–15982):
for `m̄ > 0` there is `C_{ρ,m̄}` with `‖R_η(P)‖ ≤ C_{ρ,m̄} / (1 + |P|)` for the physical inverse
symbol `R_η(P) = η 𝒟_{m̄η}(ηP)⁻¹`, every spacing `η > 0` and every momentum `P` with
`ηP ∈ [-π, π]^(n+1)`. -/
theorem exists_isUnit_and_l2_opNorm_smul_ringInverse_chamberSymbol_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {mbar : ℝ} (hmbar : 0 < mbar) :
    ∃ C, ∀ η : ℝ, 0 < η → ∀ P : EuclideanSpace ℝ (Fin (n + 1)),
      (∀ μ, |η * P μ| ≤ Real.pi) →
      IsUnit (chamberSymbol γ w ρ (mbar * η) fun μ ↦ η * P μ) ∧
        ‖(η : ℂ) • Ring.inverse (chamberSymbol γ w ρ (mbar * η) fun μ ↦ η * P μ)‖ ≤
          C / (1 + ‖P‖) := by
  obtain ⟨C, hC⟩ := exists_isUnit_and_l2_opNorm_ringInverse_chamberSymbol_le hγ hγγ hw hρ hw0
  refine ⟨max C 0 * max 1 mbar⁻¹, fun η hη P hP ↦ ?_⟩
  have hm : 0 < mbar * η := mul_pos hmbar hη
  have hsum : ∑ μ, (η * P μ) ^ 2 = η ^ 2 * ‖P‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_sum]
    simp [mul_pow]
  have hroot : √(∑ μ, (η * P μ) ^ 2) = η * ‖P‖ := by
    rw [hsum, Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη.le, Real.sqrt_sq (norm_nonneg P)]
  obtain ⟨hunit, hinv⟩ := hC (mbar * η) hm.le (fun μ ↦ η * P μ) hP (by positivity)
  refine ⟨hunit, ?_⟩
  rw [hroot] at hinv
  have hP0 := norm_nonneg P
  have hden : mbar * η + η * ‖P‖ = η * (mbar + ‖P‖) := by ring
  rw [hden] at hinv
  have hinv' : ‖Ring.inverse (chamberSymbol γ w ρ (mbar * η) fun μ ↦ η * P μ)‖ ≤
      max C 0 / (η * (mbar + ‖P‖)) :=
    hinv.trans (by gcongr; exact le_max_left _ _)
  have hmax : 1 + ‖P‖ ≤ max 1 mbar⁻¹ * (mbar + ‖P‖) := by
    have h1 : 1 ≤ max 1 mbar⁻¹ * mbar := by
      calc (1 : ℝ) = mbar⁻¹ * mbar := (inv_mul_cancel₀ hmbar.ne').symm
        _ ≤ _ := by gcongr; exact le_max_right _ _
    have h2 : ‖P‖ ≤ max 1 mbar⁻¹ * ‖P‖ := le_mul_of_one_le_left hP0 (le_max_left _ _)
    linarith
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le]
  calc η * ‖Ring.inverse (chamberSymbol γ w ρ (mbar * η) fun μ ↦ η * P μ)‖ ≤
        η * (max C 0 / (η * (mbar + ‖P‖))) := by gcongr
    _ = max C 0 / (mbar + ‖P‖) := by field_simp
    _ = max C 0 * max 1 mbar⁻¹ / (max 1 mbar⁻¹ * (mbar + ‖P‖)) := by
        have : 0 < max 1 mbar⁻¹ := lt_max_of_lt_left one_pos
        field_simp
    _ ≤ _ := by gcongr

omit [Fintype s] in
/-- **Homogeneity of the light Dirac symbol**: `m η + i κ γ · (η q) = η (m + i κ γ · q)`. -/
theorem lightDiracSymbol_mul (κ m η : ℝ) (q : Fin (n + 1) → ℝ) :
    lightDiracSymbol γ κ (m * η) (fun μ ↦ η * q μ) = (η : ℂ) • lightDiracSymbol γ κ m q := by
  have hsum : ∑ μ, ((η * q μ : ℝ) : ℂ) • spinLift (γ μ) =
      (η : ℂ) • ∑ μ, ((q μ : ℝ) : ℂ) • spinLift (γ μ) := by
    rw [smul_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [Complex.ofReal_mul, mul_smul]
  rw [lightDiracSymbol, lightDiracSymbol, hsum]
  simp only [smul_add, smul_smul, Complex.ofReal_mul]
  congr 2 <;> ring

/-- **The light-sector limit of the rescaled inverse, with rate** ([QED3] proof of
`prop:response-fourth`, L15984–15989, at the symbol): for `m̄ > 0` there is `C` with
`‖η 𝒟_{m̄η}(ηP)⁻¹ - J (m̄ + iκγ · P)⁻¹ J*‖ ≤ C η` for `0 < η`, `m̄ η ≤ 1` and `ηP ∈ [-π, π]^(n+1)`,
`κ = lightCoeff w`, uniformly in `P`. -/
theorem exists_l2_opNorm_smul_ringInverse_chamberSymbol_sub_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {mbar : ℝ} (hmbar : 0 < mbar) :
    ∃ C, ∀ η : ℝ, 0 < η → mbar * η ≤ 1 → ∀ P : EuclideanSpace ℝ (Fin (n + 1)),
      (∀ μ, |η * P μ| ≤ Real.pi) →
      ‖(η : ℂ) • Ring.inverse (chamberSymbol γ w ρ (mbar * η) fun μ ↦ η * P μ) -
        lightLift (Ring.inverse (lightDiracSymbol γ (lightCoeff w) mbar fun μ ↦ P μ))‖ ≤
          C * η := by
  obtain ⟨C, hC⟩ := exists_l2_opNorm_ringInverse_chamberSymbol_sub_le hγ hγγ hw hρ hw0
  refine ⟨C, fun η hη hη1 P hP ↦ ?_⟩
  have hm : 0 < mbar * η := mul_pos hmbar hη
  have hη0 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  set L := lightDiracSymbol γ (lightCoeff w) mbar fun μ ↦ P μ
  have hL : IsUnit L.det :=
    (isUnit_iff_isUnit_det _).1
      (isUnit_and_l2_opNorm_ringInverse_lightDiracSymbol_le hγ hγγ _ hmbar _).1
  have hinv : ((η : ℂ) • L)⁻¹ = (η : ℂ)⁻¹ • L⁻¹ := by
    have h := Matrix.inv_smul' L (Units.mk0 (η : ℂ) hη0) hL
    simpa only [Units.smul_def, Units.val_mk0, Units.val_inv_eq_inv_val] using h
  have hscale : (η : ℂ) • Ring.inverse (lightDiracSymbol γ (lightCoeff w) (mbar * η)
      fun μ ↦ η * P μ) = Ring.inverse L := by
    rw [lightDiracSymbol_mul, ← nonsing_inv_eq_ringInverse, ← nonsing_inv_eq_ringInverse, hinv,
      smul_smul, mul_inv_cancel₀ hη0, one_smul]
  rw [← hscale, map_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le,
    mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC (mbar * η) hm hη1 (fun μ ↦ η * P μ) hP) hη.le

/-- **The light-sector limit of the rescaled inverse** ([QED3] proof of `prop:response-fourth`,
L15984–15989, at the symbol): for each momentum `P`, `η 𝒟_{m̄η}(ηP)⁻¹ → J (m̄ + iκγ · P)⁻¹ J*` in
operator norm as `η ↓ 0`, `κ = lightCoeff w`. -/
theorem tendsto_l2_opNorm_smul_ringInverse_chamberSymbol_sub (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {mbar : ℝ} (hmbar : 0 < mbar) (P : EuclideanSpace ℝ (Fin (n + 1))) :
    Tendsto (fun η : ℝ ↦
      ‖(η : ℂ) • Ring.inverse (chamberSymbol γ w ρ (mbar * η) fun μ ↦ η * P μ) -
        lightLift (Ring.inverse (lightDiracSymbol γ (lightCoeff w) mbar fun μ ↦ P μ))‖)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_l2_opNorm_smul_ringInverse_chamberSymbol_sub_le hγ hγγ hw hρ hw0 hmbar
  set δ := min mbar⁻¹ (Real.pi / (‖P‖ + 1))
  have hδ : 0 < δ := lt_min (inv_pos.2 hmbar) (div_pos Real.pi_pos (by positivity))
  have hlim : Tendsto (fun η : ℝ ↦ C * η) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
  refine hC η hη.1 ?_ P fun μ ↦ ?_
  · have h := hη.2.le.trans (min_le_left _ _)
    calc mbar * η ≤ mbar * mbar⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hmbar.ne'
  · have h := hη.2.le.trans (min_le_right _ _)
    have hPμ : |P μ| ≤ ‖P‖ + 1 := by
      have := PiLp.norm_apply_le P μ
      rw [Real.norm_eq_abs] at this
      linarith
    rw [abs_mul, abs_of_pos hη.1]
    calc η * |P μ| ≤ Real.pi / (‖P‖ + 1) * (‖P‖ + 1) := by gcongr
      _ = Real.pi := div_mul_cancel₀ _ (by positivity)

/-- `(a² + κ² t²)^{-1/2} ≤ (√2 / min(a, κ)) (1 + t)⁻¹` for `a, κ > 0`, `t ≥ 0`. -/
theorem inv_sqrt_sq_add_mul_sq_le {a κ t : ℝ} (ha : 0 < a) (hκ : 0 < κ) (ht : 0 ≤ t) :
    (√(a ^ 2 + κ ^ 2 * t ^ 2))⁻¹ ≤ √2 / min a κ / (1 + t) := by
  set c := min a κ
  have hc : 0 < c := lt_min ha hκ
  have h1 : c ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hc.le (min_le_left _ _) 2
  have h2 : c ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hc.le (min_le_right _ _) 2
  have hpos : 0 < √(a ^ 2 + κ ^ 2 * t ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_div, inv_eq_one_div, div_le_div_iff₀ hpos (by positivity), one_mul,
    ← Real.sqrt_mul (by norm_num)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (1 - t)),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg t)]

/-- **The uniform majorant of `1_{𝓑_η} R_η - R_0`** (eq:short-response-inverse-bound and the
light-sector bound): for `m̄ > 0` there is `B` with
`‖1_{𝓑_η}(P) η 𝒟_{m̄η}(ηP)⁻¹ - J (m̄ + iκγ · P)⁻¹ J*‖ ≤ B / (1 + |P|)` for every `η > 0` and every
momentum `P`, `𝓑_η = {P : ηP ∈ (-π, π]³}`. -/
theorem exists_l2_opNorm_ite_smul_ringInverse_chamberSymbol_sub_le
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {mbar : ℝ} (hmbar : 0 < mbar) :
    ∃ B, ∀ η : ℝ, 0 < η → ∀ P : EuclideanSpace ℝ (Fin 3),
      ‖(if ∀ μ, -Real.pi < η * P μ ∧ η * P μ ≤ Real.pi then
          (η : ℂ) • Ring.inverse (chamberSymbol γ w ρ (mbar * η) fun μ ↦ η * P μ) else 0) -
        lightLift (Ring.inverse (lightDiracSymbol γ (lightCoeff w) mbar fun μ ↦ P μ))‖ ≤
          B / (1 + ‖P‖) := by
  obtain ⟨C1, hC1⟩ :=
    exists_isUnit_and_l2_opNorm_smul_ringInverse_chamberSymbol_le hγ hγγ hw hρ hw0 hmbar
  have hκ : 0 < lightCoeff w := lightCoeff_pos hw0
  set C2 := √2 / min mbar (lightCoeff w)
  refine ⟨max C1 0 + C2, fun η hη P ↦ ?_⟩
  have hR0 : ‖lightLift (n := 2) (Ring.inverse (lightDiracSymbol γ (lightCoeff w) mbar
      fun μ ↦ P μ))‖ ≤ C2 / (1 + ‖P‖) := by
    refine (l2_opNorm_lightLift_apply_le _).trans <|
      (isUnit_and_l2_opNorm_ringInverse_lightDiracSymbol_le hγ hγγ _ hmbar _).2.trans ?_
    have hsum : ∑ μ, P μ ^ 2 = ‖P‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
    rw [hsum]
    exact inv_sqrt_sq_add_mul_sq_le hmbar hκ (norm_nonneg P)
  split_ifs with hc
  · have h1 := (hC1 η hη P fun μ ↦ abs_le.2 ⟨(hc μ).1.le, (hc μ).2⟩).2
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ max C1 0 / (1 + ‖P‖) + C2 / (1 + ‖P‖) := by
          gcongr
          exact h1.trans (by gcongr; exact le_max_left _ _)
      _ = (max C1 0 + C2) / (1 + ‖P‖) := by rw [← add_div]
  · rw [zero_sub, norm_neg]
    refine hR0.trans ?_
    gcongr
    exact le_add_of_nonneg_left (le_max_right _ _)

/-- **The momentum sum of `R_η → R_0` in `S₄`**, reduction of [QED3] eq:short-response-S4
(proof of `prop:response-fourth`, L15990–15993) to the fibres: for `m̄, R > 0`, over the
antiperiodic momenta `P_k = (2π/R)(k + ½)`, `k ∈ ℤ³`,
`∑_k ‖1_{𝓑_η}(P_k) η 𝒟_{m̄η}(ηP_k)⁻¹ - J (m̄ + iκγ · P_k)⁻¹ J*‖⁴ → 0` as `η ↓ 0`,
`𝓑_η = {P : ηP ∈ (-π, π]³}`, by dominated summation with the majorant `B⁴ (1 + |P|)⁻⁴`
(`exists_l2_opNorm_ite_smul_ringInverse_chamberSymbol_sub_le`,
`EuclideanSpace.summable_inv_one_add_norm_shiftedLatticePoint_pow_four`).
With `‖M‖_{𝔖₄(V)}⁴ ≤ dim V ‖M‖⁴` this gives eq:short-response-S4 on `ℓ²(𝒫_R; V)`
(`tendsto_eSchattenNorm_four_fourierEmbedding_sub`, `FourierEmbedding`). -/
theorem tendsto_tsum_l2_opNorm_ite_smul_ringInverse_chamberSymbol_sub_pow_four
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {mbar : ℝ} (hmbar : 0 < mbar) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun η : ℝ ↦ ∑' k : Fin 3 → ℤ,
      ‖(if ∀ μ, -Real.pi < η * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ∧
            η * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ≤ Real.pi then
          (η : ℂ) • Ring.inverse (chamberSymbol γ w ρ (mbar * η)
            fun μ ↦ η * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ) else 0) -
        lightLift (Ring.inverse (lightDiracSymbol γ (lightCoeff w) mbar
          fun μ ↦ EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ))‖ ^ 4)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, hB⟩ :=
    exists_l2_opNorm_ite_smul_ringInverse_chamberSymbol_sub_le hγ hγγ hw hρ hw0 hmbar
  rw [show 𝓝 (0 : ℝ) = 𝓝 (∑' _k : Fin 3 → ℤ, (0 : ℝ)) by rw [tsum_zero]]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k ↦ B ^ 4 * ((1 + ‖EuclideanSpace.shiftedLatticePoint (Real.pi / R) k‖) ^ 4)⁻¹)
    ((EuclideanSpace.summable_inv_one_add_norm_shiftedLatticePoint_pow_four hR).mul_left _)
    (fun k ↦ ?_) ?_
  · set P := EuclideanSpace.shiftedLatticePoint (Real.pi / R) k
    have h := (tendsto_l2_opNorm_smul_ringInverse_chamberSymbol_sub hγ hγγ hw hρ hw0 hmbar P).pow 4
    rw [zero_pow (by norm_num)] at h
    refine h.congr' ?_
    have hδ : 0 < Real.pi / (‖P‖ + 1) := div_pos Real.pi_pos (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
    have hcond : ∀ μ, -Real.pi < η * P μ ∧ η * P μ ≤ Real.pi := fun μ ↦ by
      have hPμ : |P μ| ≤ ‖P‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le P μ
      have hlt : η * |P μ| < Real.pi := by
        calc η * |P μ| ≤ η * ‖P‖ := by gcongr; exact hη.1.le
          _ < Real.pi / (‖P‖ + 1) * (‖P‖ + 1) :=
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.1.le).trans_lt
                (mul_lt_mul_of_pos_right hη.2 (by positivity))
          _ = Real.pi := div_mul_cancel₀ _ (by positivity)
      have := abs_lt.1 (show |η * P μ| < Real.pi by rwa [abs_mul, abs_of_pos hη.1])
      exact ⟨this.1, this.2.le⟩
    simp only [ite_eq_left hcond]
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η) k
    set P := EuclideanSpace.shiftedLatticePoint (Real.pi / R) k
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (B / (1 + ‖P‖)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (hB η hη P) 4
      _ = _ := by rw [div_pow, div_eq_mul_inv]

end AffineSignedPerm
