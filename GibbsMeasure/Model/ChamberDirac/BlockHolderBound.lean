/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockSupBound
public import GibbsMeasure.Mathlib.Analysis.Matrix.HolderQuotient

/-!
# Uniform covariant Hölder bounds with arbitrary torus holonomy

The uniform inverse row bound controls the solution and its Dirac source in the sup norm.
Interior Hölder regularity at the block scale then controls every covariant pair quotient,
including distinct chamber labels at one photon site. Integer lifts retain the phase across
periodic boundaries. No restriction on the real holonomy or on pair separation is imposed.
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge
open scoped NNReal

namespace AffineSignedPerm

/-- The covariant Hölder quotients of the physical blocked inverse have a uniform component
row bound. Pairs are arbitrary lifts, so shortest periodic pairs are included, as are pairs
within one cluster. The constant precedes mesh, volume, holonomy, mass, and pair index type. -/
theorem exists_sum_norm_holderQuotient_mul_blockTorusOperator_inv_le
    {s : Type*} [Fintype s] [DecidableEq s]
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl bu α : ℝ} (hbl : 0 < bl)
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ C ≥ 0, ∀ (ℓ J : ℕ) [NeZero ℓ] [NeZero J]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (ℓ * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (θ : Fin 3 → ℝ) (μ b : ℝ), 0 ≤ μ → μ ≤ 1 → bl ≤ b → b ≤ bu →
      ∀ {Q : Type*} (fst snd : Q → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (q : Q × s),
      ∑ j, ‖(holderQuotient (s := s)
        (fun q ↦ (p (fst q).1, (fst q).2)) (fun q ↦ (p (snd q).1, (snd q).2))
        (fun q ↦ (max ‖(fst q).1 - (snd q).1‖ 1 / (ℓ : ℝ)) ^ α)
        (fun q ↦ (Circle.exp (∑ ν, θ ν / ℓ * ((snd q).1 ν - (fst q).1 ν)) : ℂ)) *
          (blockTorusOperator p γ w ρ μ b θ)⁻¹) q j‖ ≤ C := by
  obtain ⟨a, ha, K, hK, hrow⟩ := exists_weightedRowNorm_blockTorusOperator_inv_le
    (bu := bu) (by norm_num) hγ hγγ hw hρ hw0 hbl
  obtain ⟨C₀, hC₀, hholder⟩ := exists_norm_sub_le_holder_constant_mul_comp_of_bounded
    γ w ρ hγ hγγ hw hρ hw0 hα0 hα1
  refine ⟨C₀ * (1 + |bu| * K + K), by positivity, ?_⟩
  intro ℓ J _ _ p hp θ μ b hμ hμ1 hb hb' Q fst snd q
  let β := torusBlockIndex (ι := Fin 3) ℓ J
  let φ := fun z ↦ cellPhaseCircle ℓ θ ((ZMod.fineEquiv ℓ J _ _) z).2
  let P := blockMean (s := s) (fun z ↦ β z.1) φ
  let T := blockTorusOperator p γ w ρ μ b θ
  let D := chamberDirac p γ w ρ (μ / ℓ + ρ / 2 * ∑ i, w i)
    (constantLink fun ν ↦ θ ν / ℓ)
  let d := fun q ↦ (max ‖(fst q).1 - (snd q).1‖ 1 / (ℓ : ℝ)) ^ α
  let U := fun q ↦ (Circle.exp (∑ ν, θ ν / ℓ * ((snd q).1 ν - (fst q).1 ν)) : ℂ)
  let δ := holderQuotient (s := s) (fun q ↦ (p (fst q).1, (fst q).2))
    (fun q ↦ (p (snd q).1, (snd q).2)) d U
  let R := δ * T⁻¹
  let f := fun j ↦ starRingEnd ℂ (R q j) / (‖R q j‖ : ℂ)
  let v := T⁻¹ *ᵥ f
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast NeZero.pos ℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast NeZero.pos ℓ
  have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  have hd (q) : 0 < d q := Real.rpow_pos_of_pos
    (div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hℓ) _
  have hf (j) : ‖f j‖ ≤ 1 := by
    simp only [f, norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  have hrows (i) : ∑ j, ‖T⁻¹ i j‖ ≤ K := by
    have h := sum_nnnorm_le_weightedRowNorm (A := T⁻¹)
      (fun x y ↦ one_le_expWeight (div_nonneg ha.le hℓ.le) (torusDist_nonneg' x.1.1 y.1.1)) i
    simpa only [NNReal.coe_sum, coe_nnnorm] using
      (NNReal.coe_le_coe.mpr h).trans (hrow ℓ J p hp θ μ b hμ hμ1 hb hb')
  have hv (i) : ‖v i‖ ≤ K := by
    calc _ ≤ ∑ j, ‖T⁻¹ i j‖ * ‖f j‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_mul _ _).le)
      _ ≤ ∑ j, ‖T⁻¹ i j‖ := sum_le_sum fun j _ ↦ mul_le_of_le_one_right (norm_nonneg _) (hf j)
      _ ≤ K := hrows i
  have hPv (i) : ‖(P *ᵥ v) i‖ ≤ K := by
    calc _ ≤ ∑ j, ‖P i j‖ * ‖v j‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_mul _ _).le)
      _ ≤ ∑ j, ‖P i j‖ * K := sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)
      _ = K := by rw [← sum_mul, sum_norm_blockMean_apply, one_mul]
  have hbabs : |b| ≤ |bu| := by
    rw [abs_of_nonneg (hbl.le.trans hb)]
    exact hb'.trans (le_abs_self _)
  have hT : T = (ℓ : ℂ) • D + (b : ℂ) • P := by
    dsimp only [T, D]
    rw [add_comm (μ / ℓ), chamberDirac_add_smul_one]
    simp only [blockTorusOperator, smul_add, smul_smul, Complex.ofReal_div,
      Complex.ofReal_natCast, P, φ, β, cellPhase_ofReal, blockMean]
    congr 2
    congr 1
    field_simp [hℓc]
  have hu : IsUnit T := isUnit_blockTorusOperator p hp hγ hγγ hw hρ hw0 hμ
    (hbl.trans_le hb) θ
  have hTv : T *ᵥ v = f := by
    dsimp only [v]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), one_mulVec]
  have hDv : D *ᵥ v = (ℓ : ℂ)⁻¹ • (f - (b : ℂ) • (P *ᵥ v)) := by
    have heq : (ℓ : ℂ) • (D *ᵥ v) = f - (b : ℂ) • (P *ᵥ v) := by
      rw [hT, add_mulVec, smul_mulVec, smul_mulVec] at hTv
      exact eq_sub_of_add_eq hTv
    rw [← heq, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (NeZero.ne ℓ)), one_smul]
  have hsource (i) : ‖(D *ᵥ v) i‖ ≤ (1 + |bu| * K) / ℓ := by
    rw [hDv, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_natCast]
    rw [div_eq_mul_inv, mul_comm (1 + |bu| * K)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hℓ.le)
    refine (norm_sub_le _ _).trans (add_le_add (hf i) ?_)
    simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hbabs (hPv i) (norm_nonneg _) (abs_nonneg _)
  have hi := hholder p (fun ν ↦ θ ν / ℓ) (μ / ℓ) (div_nonneg hμ hℓ.le)
    ((div_le_one hℓ).mpr (hμ1.trans hℓ1)) ℓ (NeZero.pos ℓ) v
    ((1 + |bu| * K) / ℓ) K (by positivity) hK hv hsource (fst q.1) (snd q.1) q.2
  have hquot : ‖(δ *ᵥ v) q‖ ≤ C₀ * (1 + |bu| * K + K) := by
    rw [holderQuotient_mulVec_apply, norm_div, RCLike.norm_ofReal, abs_of_pos (hd _),
      div_le_iff₀ (hd _)]
    have hc : (ℓ : ℝ) * ((1 + |bu| * K) / ℓ) = 1 + |bu| * K := by field_simp
    rw [hc] at hi
    exact hi.trans_eq (by dsimp only [d]; ring)
  have heq : (R *ᵥ f) q = ((∑ j, ‖R q j‖ : ℝ) : ℂ) := by
    rw [mulVec, dotProduct, Complex.ofReal_sum]
    exact sum_congr rfl fun j _ ↦ mul_conj_div_norm (R q j)
  change ‖(δ *ᵥ (T⁻¹ *ᵥ f)) q‖ ≤ _ at hquot
  rw [mulVec_mulVec] at hquot
  change ‖(R *ᵥ f) q‖ ≤ _ at hquot
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)] at hquot
  exact hquot

end AffineSignedPerm
