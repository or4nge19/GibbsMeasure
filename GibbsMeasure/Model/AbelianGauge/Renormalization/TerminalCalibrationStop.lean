/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPerturbationCalibration

/-!
# The first stop condition at the operator's block coefficient, and a witness at `ε = 1/200`

* `AbelianGauge.mul_inv_blockPenaltyCoeff_add_inv_le_of_one_sub_inv`: the first line of
  eq:term-stop-conditions (QED3.tex 31a47c5 l.14833–14834) at `b₋ = 1 - L⁻¹` (l.14724), the form
  in which the stop conditions are derived at both stops, gives the same line at the coarse
  operator's `b_k ≥ b₋`, the form `hs₁` of the remainder statements at the step data, once the
  operator's mass is the stop's (REDUCTION on that line).
* `AbelianGauge.rpow_neg_two_hundred_rpow_bounds`: at `ε = 1/200` and `e = K^{-200}`,
  `e^{-ε} = K`, `e^{-ε/2} = √K` and, for `K ≥ 8`, `e^{1/4-9ε} ≤ 1/8`.
* `AbelianGauge.exists_photonCurve_hypotheses_seam_of_stop`: a WITNESS of the step-data reduction
  at the printed `C₀² ≥ C_K` at `ε = 1/200` (the print's range `0 < ε ≤ 1/200`, l.13374), with
  the third stop condition and a small constant activity.

## References

* QED3.tex 31a47c5: l.13374, l.14724, l.14830–14838, l.14899–14953, l.17442.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
  ExteriorAlgebra
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The first stop condition at the operator's `b_k` from the one at `b₋ = 1 - L⁻¹`** (QED3.tex
31a47c5 eq:term-stop-conditions l.14833–14834, `b₋ = 1 - L⁻¹` l.14724): REDUCTION on the first
line of the conclusion of `stopConditions_perStop_of_mem_terminalCeilingSet` at either stop `i`,
written here token for token as the premise `h`: `8 C₀² N_i⁶ ((1 - L⁻¹)⁻¹ + μ_i⁻¹) ≤ e_i^{-ε/2}`.
Weaker than the print, first: the operator's mass `μ_k = μ_i` is a hypothesis. For `L > 1` and
`k ≥ 1` the conclusion is the first stop condition at the coarse operator's block coefficient,
`8 C₀² N⁶ (b_k⁻¹ + μ_k⁻¹) ≤ e^{-ε/2}`, the form `hs₁` of
`exists_chamberTerminalDensity_eq_mul_one_add_of_termStop` and of the compositions into
prop:term-remainder, since `0 < 1 - L⁻¹ ≤ b_k`. -/
theorem mul_inv_blockPenaltyCoeff_add_inv_le_of_one_sub_inv {L : ℕ} (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) {C0 e ε μk μi : ℝ} {N : ℕ} (hμ : μk = μi)
    (h : 8 * C0 ^ 2 * (N : ℝ) ^ 6 * ((1 - (L : ℝ)⁻¹)⁻¹ + μi⁻¹) ≤ e ^ (-ε / 2)) :
    8 * C0 ^ 2 * (N : ℝ) ^ 6 * ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + μk⁻¹) ≤ e ^ (-ε / 2) := by
  subst hμ
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hbm : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hb : (blockPenaltyCoeff (L : ℝ) k)⁻¹ ≤ (1 - (L : ℝ)⁻¹)⁻¹ :=
    inv_anti₀ hbm (sub_le_blockPenaltyCoeff hL1 hk)
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **The exponents of the stop at `ε = 1/200` and `e = K^{-200}`** (QED3.tex 31a47c5
eq:term-stop-conditions l.14833–14837 at the end point `ε = 1/200` of l.13374): for `K ≥ 8`,
`0 < e ≤ 1`, `e^{-ε} = K`, `e^{-ε/2} = √K` and `e^{1/4-9ε} = K^{-41} ≤ 1/8`. -/
theorem rpow_neg_two_hundred_rpow_bounds {K : ℝ} (hK : 8 ≤ K) :
    0 < K ^ (-200 : ℝ) ∧ K ^ (-200 : ℝ) ≤ 1 ∧ (K ^ (-200 : ℝ)) ^ (-(1 / 200 : ℝ)) = K ∧
      (K ^ (-200 : ℝ)) ^ (-(1 / 200 : ℝ) / 2) = √K ∧
      (K ^ (-200 : ℝ)) ^ (1 / 4 - 9 * (1 / 200 : ℝ)) ≤ 1 / 8 := by
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  refine ⟨Real.rpow_pos_of_pos hK0 _, Real.rpow_le_one_of_one_le_of_nonpos hK1 (by norm_num),
    ?_, ?_, ?_⟩
  · rw [← Real.rpow_mul hK0.le, show (-200 : ℝ) * -(1 / 200) = 1 by norm_num, Real.rpow_one]
  · rw [← Real.rpow_mul hK0.le, show (-200 : ℝ) * (-(1 / 200) / 2) = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
  · rw [← Real.rpow_mul hK0.le, show (-200 : ℝ) * (1 / 4 - 9 * (1 / 200)) = -41 by norm_num]
    calc K ^ (-41 : ℝ) ≤ K ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
      _ = K⁻¹ := Real.rpow_neg_one K
      _ ≤ 1 / 8 := by rw [one_div]; exact (inv_le_inv₀ hK0 (by norm_num)).2 hK

/-- **The hypotheses of the step-data reduction at the printed `C₀² ≥ C_K`, at `ε = 1/200`, with
the first three stop conditions** (a WITNESS; QED3.tex 31a47c5 lem:terminal-common-perturbation
l.14899–14953 at `𝒜 = C = 0`, so `𝒜⁰ = 0` and the twist is the seam `A_χ` alone; `ε = 1/200` is
in the print's range `0 < ε ≤ 1/200`, l.13374): for every level-`k` chamber datum
(`0 ≤ ρ ≤ 1`, `μ_k > 0`, odd `L > 1`, `k ≥ 1`, any `N`, charge `q`, exponent `α`, character
`α_χ` and window `sc`), with one cube (`Cb = Unit`), the single polymer of all cubes, the
constant activity `e^{1/4-7ε}` (a scalar, so of degree `0`), mass `0`, `ε_B = 0`, `c_κ = 1`,
`c_fl = 0`, `κ = 0`, `d = 0` and every leg weight `e^{-1/4+ε}`, there are `C₀ ≥ 1`, `𝒮 ≥ 1` and
`0 < e ≤ 1` at which the hypotheses with content of the reduction
`weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_photon'` hold
(the activity bound, the field rows of both substitutions, the terminal input at the twist,
`226 𝒮² ≤ C₀²`, the third and the second stop conditions), the first stop condition of its
consumer at the operator's `b_k` and `μ_k` holds as well, the evaluated interaction is
non-zero, and the statement applies: its conclusion holds for every even `V`
with that value at the weight `C₀⁻¹ e^{-1/4+ε}`. It does NOT show: a non-zero photon field; an
activity of positive degree or one of the trajectory; the print's calibrated constants (`C₀` and
`𝒮` are read off the datum, not `C^F` and `𝒮 = C^F (24/γ^F)³`, l.17440); the stop scales (`e` is
chosen after `C₀`, `e = K^{-200}` with `K` the larger of the second and the squared first stop
condition's left sides); the fourth to sixth stop conditions. -/
theorem exists_photonCurve_hypotheses_seam_of_stop {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (μk : ℝ) (hμ : 0 < μk) (L : ℕ) [NeZero L] (hL1 : 1 < L) (hLo : Odd L) (k : ℕ) (hk : 1 ≤ k)
    (N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ)
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] (hT : T = L ^ k * N) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    ∃ C₀ 𝒮 e : ℝ, 1 ≤ C₀ ∧ 1 ≤ 𝒮 ∧ 0 < e ∧ e ≤ 1 ∧
      activityNorm (fun _ : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          e ^ (-(1 / 4) + (1 / 200 : ℝ))) 0
          (fun _ : Finset Unit ↦ (0 : ℝ)) Set.univ
          (fun (_ : Finset Unit) (_ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) ↦
            algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
              ((e ^ (1 / 4 - 7 * (1 / 200 : ℝ)) : ℝ) : ℂ)) ≤
        ENNReal.ofReal (e ^ (1 / 4 - 7 * (1 / 200 : ℝ))) ∧
      (∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (0 + 0 + chamberSeamField T αχ))
        (chamberSitePhase L k q (0 + 0 + chamberSeamField T αχ)))
        (chamberPairQuotient L k sc q α (0 + 0 + chamberSeamField T αχ)) i j‖ ≤ C₀) ∧
      (∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (0 + 0 + chamberSeamField T αχ))
        (chamberSitePhase L k q (0 + 0 + chamberSeamField T αχ)))
        (chamberPairQuotient L k sc q α (-(0 + 0 + chamberSeamField T αχ))) i j‖ ≤ C₀) ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a ↦ torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ : ℝ) ≤ 𝒮 ∧
      226 * 𝒮 ^ 2 ≤ C₀ ^ 2 ∧
      e ^ (1 / 4 - 9 * (1 / 200 : ℝ)) ≤ 1 / 8 ∧
      4 * (2 * C₀ + 1 + 5 * 0 + 6) * (N : ℝ) ^ 3 ≤ e ^ (-(1 / 200 : ℝ)) ∧
      8 * C₀ ^ 2 * (N : ℝ) ^ 6 * ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + μk⁻¹) ≤
        e ^ (-(1 / 200 : ℝ) / 2) ∧
      chamberStepInteraction ρ μk L k N sc hT (fun _ ↦ ()) q α αχ 0 {Finset.univ}
        (fun _ _ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          ((e ^ (1 / 4 - 7 * (1 / 200 : ℝ)) : ℝ) : ℂ)) 0 0 ≠ 0 ∧
      ∀ {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)],
        (∀ g, wt g = C₀⁻¹ * e ^ (-(1 / 4) + (1 / 200 : ℝ))) →
        ∀ V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
        WeightedEven.val _ 1 V = chamberStepInteraction ρ μk L k N sc hT (fun _ ↦ ()) q α αχ 0
          {Finset.univ} (fun _ _ ↦ algebraMap ℂ
            (ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
            ((e ^ (1 / 4 - 7 * (1 / 200 : ℝ)) : ℝ) : ℂ)) 0 0 →
        weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) wt
            (gaussianForm (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
              (linkPhaseC q (0 + 0 + chamberSeamField T αχ))
              (chamberSitePhase L k q (0 + 0 + chamberSeamField T αχ)) -
            coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
              (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ)))) +
            ‖WeightedEven.reweight _ 1 wt V‖ ≤
          (2 * C₀ + 1 + 4) * e ^ (1 / 4 - 8 * (1 / 200 : ℝ)) * (N : ℝ) ^ 3 := by
  have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  obtain ⟨RH, hRH0, hRH⟩ := exists_forall_sum_norm_apply_le (evalMatrix (meanFieldC (n := 2)
    (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μk (linkPhaseC q (0 + 0 + chamberSeamField T αχ))
    (chamberSitePhase L k q (0 + 0 + chamberSeamField T αχ)))
    (chamberPairQuotient L k sc q α (0 + 0 + chamberSeamField T αχ)))
  obtain ⟨RHb, hRHb0, hRHb⟩ := exists_forall_sum_norm_apply_le (evalMatrix
    (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μk (linkPhaseC q (0 + 0 + chamberSeamField T αχ))
    (chamberSitePhase L k q (0 + 0 + chamberSeamField T αχ)))
    (chamberPairQuotient L k sc q α (-(0 + 0 + chamberSeamField T αχ))))
  obtain ⟨𝒮, h𝒮, hS⟩ : ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
      (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (fun a ↦ torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ : ℝ) ≤ 𝒮 :=
    ⟨max 1 _, le_max_left _ _, le_max_right _ _⟩
  set C₀ := max (16 * 𝒮) (max RH RHb) with hC₀def
  have h16 : 16 * 𝒮 ≤ C₀ := le_max_left _ _
  have hC₀ : 1 ≤ C₀ := by linarith
  have hCK : 226 * 𝒮 ^ 2 ≤ C₀ ^ 2 := by
    have h2 := pow_le_pow_left₀ (by linarith) h16 2
    nlinarith [sq_nonneg 𝒮]
  set K := 4 * (2 * C₀ + 1 + 5 * 0 + 6) * (N : ℝ) ^ 3 with hKdef
  set X := 8 * C₀ ^ 2 * (N : ℝ) ^ 6 * ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + μk⁻¹) with hXdef
  have hK8 : 8 ≤ max K (X ^ 2) := le_max_of_le_left (by nlinarith)
  obtain ⟨he0, he1, hE1, hE2, hs₃⟩ := rpow_neg_two_hundred_rpow_bounds hK8
  set e := (max K (X ^ 2)) ^ (-200 : ℝ) with hedef
  have hs₂ : K ≤ e ^ (-(1 / 200 : ℝ)) := by rw [hE1]; exact le_max_left _ _
  have hs₁ : X ≤ e ^ (-(1 / 200 : ℝ) / 2) := by
    rw [hE2]
    calc X ≤ |X| := le_abs_self X
      _ = √(X ^ 2) := (Real.sqrt_sq_eq_abs X).symm
      _ ≤ √(max K (X ^ 2)) := Real.sqrt_le_sqrt (le_max_right _ _)
  have hpos : ∀ y : ℝ, 0 < e ^ y := fun y ↦ Real.rpow_pos_of_pos he0 y
  have hE : activityNorm (fun _ : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        e ^ (-(1 / 4) + (1 / 200 : ℝ))) 0
      (fun _ : Finset Unit ↦ (0 : ℝ)) Set.univ
      (fun (_ : Finset Unit) (_ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) ↦
        algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          ((e ^ (1 / 4 - 7 * (1 / 200 : ℝ)) : ℝ) : ℂ)) ≤
      ENNReal.ofReal (e ^ (1 / 4 - 7 * (1 / 200 : ℝ))) := by
    rw [activityNorm_le_iff (hpos _).le]
    intro X' ζ _
    simp only [weightedCoeffNorm_algebraMap, Complex.norm_real, Real.norm_eq_abs, neg_zero,
      zero_mul, Real.exp_zero, mul_one]
    exact (abs_of_pos (hpos _)).le
  have hI : chamberStepInteraction ρ μk L k N sc hT (fun _ ↦ ()) q α αχ 0 {Finset.univ}
      (fun _ _ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        ((e ^ (1 / 4 - 7 * (1 / 200 : ℝ)) : ℝ) : ℂ)) 0 0 =
      algebraMap ℂ _ ((e ^ (1 / 4 - 7 * (1 / 200 : ℝ)) : ℝ) : ℂ) := by
    simp only [chamberStepInteraction_zero_eq_sum_map, Finset.sum_singleton, AlgHom.commutes]
  refine ⟨C₀, 𝒮, e, hC₀, h𝒮, he0, he1, hE,
    fun j ↦ (hRH j).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun j ↦ (hRHb j).trans ((le_max_right _ _).trans (le_max_right _ _)), hS, hCK, hs₃, hs₂,
    hs₁, ?_, fun {wt} _ hwt V hVal ↦ ?_⟩
  · rw [hI, Ne, ExteriorAlgebra.algebraMap_eq_zero_iff]
    exact_mod_cast (hpos _).ne'
  · exact weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_photon'
      ρ μk L hL1 hLo k hk N sc hT (fun _ ↦ ()) q α αχ 0 {Finset.univ}
      (fun _ _ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        ((e ^ (1 / 4 - 7 * (1 / 200 : ℝ)) : ℝ) : ℂ)) 0 0
      (fun _ ↦ 0) (fun l ↦ (CubicalCochain.seam (n := fun _ ↦ T) αχ
        (LatticeLink.equivCubicalCell l) : ℝ))
      (by funext l; simp [chamberSeamField]) hE (Set.mem_univ _)
      (by rw [norm_zero]; exact (hpos _).le)
      (fun j ↦ (hRH j).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (fun j ↦ (hRHb j).trans ((le_max_right _ _).trans (le_max_right _ _))) h𝒮 hS hρ hρ1 hμ
      (fun l ↦ by simp) (div_nonneg (hpos _).le zero_le_two) he0 he1
      (by norm_num) hC₀ hCK hs₃ le_rfl hs₂ (fun _ ↦ le_rfl)
      (fun Z hZ ↦ by rw [Finset.mem_singleton.1 hZ]; exact Finset.univ_nonempty)
      zero_le_one (fun y ↦ by
        simp only [neg_zero, zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_singleton _).le)
      (by rw [Fintype.card_unit, Nat.cast_one]; exact hN3) hwt V hVal

end AbelianGauge
