/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling
public import GibbsMeasure.Model.ChamberDirac.TerminalDisc
public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourSum
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockCyclic

/-!
# Complex-disc estimates for the reconstruction coarse matrix

The quadratic estimate for the native chamber operator transfers to the actual `meanFieldC`
coarse matrix. Its coefficient depends on the mesh times the unscaled inverse bound, so a
reference inverse of size proportional to the inverse mesh yields a uniform coarse estimate.
The bond direction carries the mesh factor `η`, while the averaging phase direction does not.
The penalty `η b` restores this factor in the averaging derivative, giving the smallness
condition `146 R ε (η S₀) ≤ 1/2`. Complex phase bounds and holomorphy follow from the
unit-modulus reference data. If `η S₀ ≤ K`, `K ≥ 1`, `η ≤ 1`, and hopping rows are at most four,
`meanFieldC_disc_bounds_of_reference_bound` chooses the positive radius `1 / (292 ε K)` and
proves the coarse quadratic bound with coefficient proportional to `ε`.
For the actual nested contours in at most three dimensions, bounded link directions suffice:
`isUnit_det_and_sum_norm_meanFieldC_le_of_contour` derives both direction estimates.
-/

@[expose] public section

noncomputable section

open Matrix Finset Metric ChamberDirac ExteriorAlgebra
open scoped NNReal

namespace AffineSignedPerm

variable
    {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ : ℝ) {B : Type*}
    [DecidableEq B] [Fintype B] (β : X → B) {nbr : B → B → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β (chamberNeighbor p x (Fin.last (n + 1))).1 = β x.1 ∨
        nbr (β x.1) (β (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : B → B → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y') (hwd : ∀ y, ω y y ≤ 1)
    (hw : ∀ i j k, ω i k ≤ ω i j * ω j k) (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {η R ε h b : ℝ}
    (hη : 0 < η)
    (hbal : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hR : 0 ≤ R)
    (hε : 0 ≤ ε) (hh : 0 ≤ h)
    (hhopExp : Real.exp (R * (η * ε)) * h ≤ 8) (hphase : R * ε ≤ 1 / 4)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ η * ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X → ℂˣ) {U : ℂ → X → ℂˣ}
    (hz0 : ∀ x, ‖bondPhaseC p z x (Fin.last (n + 1))‖ = 1)
    (hψ0 : ∀ v, ‖(ψ v : ℂ)‖ = 1)
    (d : X → ℂ) (hU : ∀ r v, (U r v : ℂ) = Complex.exp (r * d v))
    (hd : ∀ v, ‖d v‖ ≤ 3 / 2 * ε)
    {𝒮 : ℝ≥0} (hF : IsUnit (terminalFineMaps (chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1)) (η * b)).det)
    (hS : blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (terminalPropagatorMaps (chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1)) (η * b)) ≤ 𝒮)
    (hsmall : 146 * (R * ε) * (η * 𝒮) ≤ 1 / 2)

include hnbr hnbr6 hnbr6' hw1 hwd hw hwn hη hbal hR hε hh hhopExp hphase hb0 hb1
  hcε hhop hz0 hψ0 hU hd hF hS hsmall

/-- The actual fine operator is invertible throughout the disc, and every row of its mean
field is uniformly bounded. The mesh dependence is only through `η * 𝒮`. -/
theorem isUnit_det_and_sum_norm_meanFieldC_le_of_closedBall
    {t : ℂ} (ht : t ∈ closedBall (0 : ℂ) R) :
    IsUnit (blockedOperatorC p γ w ρ β η b μ
      (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t)).det ∧
    ∀ a : (X × SignedPerm (Fin (n + 1))) × s,
      ∑ j, ‖meanFieldC p γ w ρ β η b μ
        (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t) a j‖ ≤ 3 * b * (η * 𝒮) := by
  have hU0 : U 0 = 1 := by
    funext x
    apply Units.ext
    simp [hU]
  have htd (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) R) (x) :
      ‖u * d x‖ ≤ 3 * (R * ε) / 2 := by
    have huR : ‖u‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hu
    calc
      ‖u * d x‖ = ‖u‖ * ‖d x‖ := norm_mul _ _
      _ ≤ R * (3 / 2 * ε) := mul_le_mul huR (hd x) (norm_nonneg _) hR
      _ = _ := by ring
  have hz (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) R) (x) :
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (u * c l)) x (Fin.last (n + 1))‖ ≤
        Real.exp (R * (η * ε)) := by
    rw [bondPhaseC_mul_exp, norm_mul, hz0, one_mul]
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul]
    have huR : ‖u‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hu
    exact mul_le_mul huR (hcε x) (norm_nonneg _) hR
  have hψ (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) R) (x) :
      ‖((ψ * U u) x : ℂ)‖ ≤ Real.exp (3 * (R * ε) / 2) := by
    simp only [Pi.mul_apply, Units.val_mul, norm_mul, hψ0, one_mul, hU]
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (htd u hu x))
  have hψ' (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) R) (x) :
      ‖((((ψ * U u) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * (R * ε) / 2) := by
    simp only [Pi.mul_apply, _root_.mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val,
      hU, ← Complex.exp_neg]
    rw [norm_mul, norm_inv, hψ0, inv_one, mul_one]
    exact (Complex.norm_exp_le_exp_norm _).trans
      (Real.exp_le_exp.mpr (by simpa only [norm_neg] using htd u hu x))
  have hbd (x) : (η * b) * ‖d x‖ ≤ 3 / 2 * (η * ε) := by
    calc
      (η * b) * ‖d x‖ = η * (b * ‖d x‖) := by ring
      _ ≤ η * (1 * (3 / 2 * ε)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hb1 (hd x) (norm_nonneg _) zero_le_one) hη.le
      _ = _ := by ring
  have hsmall' : 146 * (R * (η * ε)) * 𝒮 ≤ 1 / 2 := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hsmall
  have hInv :=
    isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_le_of_closedBall
      p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) β hnbr hnbr6 hnbr6' hw1 hwd hw hwn
      hR (mul_nonneg hη.le hε) (Real.exp_nonneg _) hh hhopExp hphase
      (mul_nonneg hη.le hb0) hcε hhop
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ ψ v.1) (U := fun u v ↦ U u v.1) hz
      (fun v ↦ d v.1) (fun u v ↦ hU u v.1)
      (fun u hu v ↦ hψ u hu v.1) (fun u hu v ↦ hψ' u hu v.1) (fun v ↦ hbd v.1)
      (by simpa only [hU0, Pi.mul_def, Pi.one_apply, mul_one] using hF)
      (by simpa only [hU0, Pi.mul_def, Pi.one_apply, mul_one] using hS) hsmall' ht
  constructor
  · rw [blockedOperatorC_eq_smul_terminalFineMaps p γ w ρ β η b μ _ _ hbal hη.ne', det_smul]
    exact ((isUnit_iff_ne_zero.mpr
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne'))).pow _).mul hInv.1
  · intro i
    have hrow := sum_norm_meanFieldC_le p γ w ρ β μ _ (ψ * U t) hbal hη hb0
      (c := 3 / 2) (by norm_num) hw1 hwd hInv.2
      (fun x ↦ (hψ' t ht x).trans (exp_three_mul_div_two_le hphase)) i
    push_cast at hrow
    nlinarith only [hrow]

/-- The actual reconstructed coarse quadratic difference has a volume-linear disc estimate,
with the mesh dependence only through `η * 𝒮`. -/
theorem weightedCoeffNorm_gaussianForm_coarse_meanFieldC_sub_le
    [LinearOrder (B × s)] {a : ℝ} (ha : 0 ≤ a) {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    let D := fun u ↦ (b : ℂ) • (1 : Matrix (B × s) (B × s) ℂ) - (b : ℂ) •
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U u) v.1) *
          meanFieldC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (u * c l)) (ψ * U u))
    weightedCoeffNorm (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) (fun _ ↦ a)
      (gaussianForm (D t - D 0)) ≤
        2 * (Fintype.card (B × s) * (a ^ 2 * (b + 9 / 2 * b ^ 2 * (η * 𝒮)))) / R * ‖t‖ := by
  intro D
  let D' := fun u ↦ terminalCoarseMaps
    (chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
      (fun l ↦ z l * Complex.exp (u * c l)))
    (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ (ψ * U u) v.1))
    (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ (ψ * U u) v.1)) (η * b)
  have hD (u) : D u = (η : ℂ)⁻¹ • D' u :=
    smul_one_sub_smul_blockAverageUnits_mul_meanFieldC p γ w ρ β η b μ _ _ hbal hη.ne'
  have hpen : (η * b) * ε ≤ η * ε := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb1 hη.le) hε
  have hsmall' : 146 * (R * (η * ε)) * 𝒮 ≤ 1 / 2 := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hsmall
  have h := weightedCoeffNorm_gaussianForm_terminalCoarseMaps_sub_le_of_unit_phases
    p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) β hnbr hnbr6 hnbr6' hw1 hwd hw hwn
    hR hε hh hhopExp hphase (mul_nonneg hη.le hb0) hpen hcε hhop
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ ψ v.1) hz0 (fun v ↦ hψ0 v.1)
    (fun v ↦ d v.1) (fun u v ↦ hU u v.1) (fun v ↦ hd v.1) hF hS hsmall' ha ht
  change weightedCoeffNorm _ (fun _ ↦ a) (gaussianForm (D' t - D' 0)) ≤ _ at h
  rw [hD t, hD 0, ← smul_sub, gaussianForm_smul, weightedCoeffNorm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hη.le]
  calc
    _ ≤ η⁻¹ *
        (2 * (Fintype.card (B × s) * (a ^ 2 * (η * b + 9 / 2 * (η * b) ^ 2 * 𝒮))) /
          R * ‖t‖) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hη.le)
    _ = _ := by field_simp

omit hR hε hhopExp hphase hsmall in
/-- A mesh-normalized reference bound chooses an explicit complex radius. At every point
strictly inside `1 / (292 ε K)`, the fine operator is invertible, the mean field has rows at most
`3 b K`, and its coarse quadratic difference is of order `ε K` per coarse degree of freedom.
There are no separate radius, complex inverse, or analyticity hypotheses. -/
theorem meanFieldC_disc_bounds_of_reference_bound
    [LinearOrder (B × s)] (hη1 : η ≤ 1) (hh4 : h ≤ 4) (hεpos : 0 < ε)
    {K : ℝ} (hK : 1 ≤ K) (hSK : η * 𝒮 ≤ K) {a : ℝ} (ha : 0 ≤ a)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (292 * ε * K)⁻¹) :
    let D := fun u ↦ (b : ℂ) • (1 : Matrix (B × s) (B × s) ℂ) - (b : ℂ) •
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U u) v.1) *
          meanFieldC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (u * c l)) (ψ * U u))
    IsUnit (blockedOperatorC p γ w ρ β η b μ
      (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t)).det ∧
    (∀ i : (X × SignedPerm (Fin (n + 1))) × s,
      ∑ j, ‖meanFieldC p γ w ρ β η b μ
        (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t) i j‖ ≤ 3 * b * K) ∧
    weightedCoeffNorm (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) (fun _ ↦ a)
      (gaussianForm (D t - D 0)) ≤
        584 * Fintype.card (B × s) * a ^ 2 * (b + 9 / 2 * b ^ 2 * K) * ε * K * ‖t‖ := by
  intro D
  let R₀ : ℝ := (292 * ε * K)⁻¹
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hRpos : 0 < R₀ := by dsimp [R₀]; positivity
  have hRε : 0 ≤ R₀ * ε := mul_nonneg hRpos.le hεpos.le
  have hcancel : R₀ * ε * K = 1 / 292 := by dsimp [R₀]; field_simp
  have hphase₀ : R₀ * ε ≤ 1 / 4 := by
    have hle := le_mul_of_one_le_right hRε hK
    rw [hcancel] at hle
    linarith
  have hsmall₀ : 146 * (R₀ * ε) * (η * 𝒮) ≤ 1 / 2 := by
    calc
      _ ≤ 146 * (R₀ * ε) * K := mul_le_mul_of_nonneg_left hSK (by positivity)
      _ = _ := by nlinarith only [hcancel]
  have hexp : Real.exp (R₀ * (η * ε)) ≤ 3 / 2 := by
    refine (Real.exp_le_exp.mpr ?_).trans (exp_three_mul_div_two_le hphase₀)
    have hle := mul_le_mul_of_nonneg_right hη1 hRε
    nlinarith only [hle, hRε]
  have hhop₀ : Real.exp (R₀ * (η * ε)) * h ≤ 8 := by
    calc
      _ ≤ (3 / 2 : ℝ) * 4 := mul_le_mul hexp hh4 hh (by norm_num)
      _ ≤ _ := by norm_num
  have hInv := isUnit_det_and_sum_norm_meanFieldC_le_of_closedBall
    p γ w ρ μ β hnbr hnbr6 hnbr6' hw1 hwd hw hwn hη hbal hRpos.le hεpos.le hh
    hhop₀ hphase₀ hb0 hb1 hcε hhop ψ hz0 hψ0 d hU hd hF hS hsmall₀
    (ball_subset_closedBall ht)
  refine ⟨hInv.1, fun i ↦ (hInv.2 i).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left hSK (mul_nonneg (by norm_num) hb0)
  · have hquad := weightedCoeffNorm_gaussianForm_coarse_meanFieldC_sub_le
      p γ w ρ μ β hnbr hnbr6 hnbr6' hw1 hwd hw hwn hη hbal hRpos.le hεpos.le hh
      hhop₀ hphase₀ hb0 hb1 hcε hhop ψ hz0 hψ0 d hU hd hF hS hsmall₀ ha ht
    change weightedCoeffNorm _ (fun _ ↦ a) (gaussianForm (D t - D 0)) ≤ _ at hquad
    calc
      _ ≤ 2 * (Fintype.card (B × s) * (a ^ 2 * (b + 9 / 2 * b ^ 2 * (η * 𝒮)))) /
          R₀ * ‖t‖ := hquad
      _ ≤ 2 * (Fintype.card (B × s) * (a ^ 2 * (b + 9 / 2 * b ^ 2 * K))) /
          R₀ * ‖t‖ := by gcongr
      _ = _ := by dsimp [R₀]; rw [div_inv_eq_mul]; ring

omit hcε hU hd in
/-- Bounded link directions determine both the bond and nested averaging phases. In at most
three dimensions their geometric bounds imply the complex-disc mean-field estimate. -/
theorem isUnit_det_and_sum_norm_meanFieldC_le_of_contour
    {L : ℕ} (hL : Odd L) (k : ℕ) (hmesh : η = ((L : ℝ) ^ k)⁻¹)
    (lift : X → (Fin (n + 1) → ℤ)) (hn : n + 1 ≤ 3)
    (A : LatticeGauge.LatticeLink X (Fin (n + 1)) → ℝ)
    (hA : ∀ l, ‖A l‖ ≤ ε / (L : ℝ) ^ k)
    (hU' : ∀ r x, (U r x : ℂ) = Complex.exp (r * (Complex.I *
      (LatticeGauge.Abelian.nestedContourSumₗ p L k (lift x) A : ℂ))))
    {t : ℂ} (ht : t ∈ closedBall (0 : ℂ) R) :
    IsUnit (blockedOperatorC p γ w ρ β η b μ
      (fun l ↦ z l * Complex.exp (t * (Complex.I *
        (A ⟨(CubicalCell.linkEquiv.symm l).1, (CubicalCell.linkEquiv.symm l).2⟩ : ℂ))))
      (ψ * U t)).det ∧
    ∀ a : (X × SignedPerm (Fin (n + 1))) × s,
      ∑ j, ‖meanFieldC p γ w ρ β η b μ
        (fun l ↦ z l * Complex.exp (t * (Complex.I *
          (A ⟨(CubicalCell.linkEquiv.symm l).1, (CubicalCell.linkEquiv.symm l).2⟩ : ℂ))))
        (ψ * U t) a j‖ ≤ 3 * b * (η * 𝒮) := by
  have hlink (l) : ‖A l‖ ≤ η * ε := by
    simpa only [hmesh, div_eq_mul_inv, mul_comm] using hA l
  have hcharge (x : X × SignedPerm (Fin (n + 1))) :
      ‖bondChargeC p (fun l ↦ Complex.I *
        (A ⟨(CubicalCell.linkEquiv.symm l).1, (CubicalCell.linkEquiv.symm l).2⟩ : ℂ))
        x (Fin.last (n + 1))‖ ≤ η * ε := by
    simp only [bondChargeC, ↓reduceIte, Equiv.symm_apply_apply]
    split_ifs <;> simpa only [norm_neg, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real] using hlink _
  have hdir (x) : ‖Complex.I *
      (LatticeGauge.Abelian.nestedContourSumₗ p L k (lift x) A : ℂ)‖ ≤ 3 / 2 * ε := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    refine (LatticeGauge.Abelian.norm_nestedContourSumₗ_le_of_le_div_pow
      p hL k (lift x) hε hA).trans ?_
    simp only [Fintype.card_fin]
    gcongr
    exact_mod_cast hn
  exact isUnit_det_and_sum_norm_meanFieldC_le_of_closedBall
    p γ w ρ μ β hnbr hnbr6 hnbr6' hw1 hwd hw hwn hη hbal hR hε hh
    hhopExp hphase hb0 hb1 hcharge hhop ψ hz0 hψ0
    (fun x ↦ Complex.I * (LatticeGauge.Abelian.nestedContourSumₗ p L k (lift x) A : ℂ))
    hU' hdir hF hS hsmall ht

omit hη hR hε hhopExp hphase hsmall hcε hU hd in
/-- The explicit reference radius applies to the actual nested contour phases. Only the raw
link bound is needed; the bond and contour direction bounds and every radius inequality are
proved from the mesh, the dimension, and the normalized reference estimate. -/
theorem meanFieldC_contour_disc_bounds_of_reference_bound
    [LinearOrder (B × s)] {L : ℕ} (hL : Odd L) (k : ℕ) (hmesh : η = ((L : ℝ) ^ k)⁻¹)
    (lift : X → (Fin (n + 1) → ℤ)) (hn : n + 1 ≤ 3)
    (A : LatticeGauge.LatticeLink X (Fin (n + 1)) → ℝ)
    (hA : ∀ l, ‖A l‖ ≤ ε / (L : ℝ) ^ k)
    (hU' : ∀ r x, (U r x : ℂ) = Complex.exp (r * (Complex.I *
      (LatticeGauge.Abelian.nestedContourSumₗ p L k (lift x) A : ℂ))))
    (hh4 : h ≤ 4) (hεpos : 0 < ε) {K : ℝ} (hK : 1 ≤ K) (hSK : η * 𝒮 ≤ K)
    {a : ℝ} (ha : 0 ≤ a) {t : ℂ} (ht : t ∈ ball (0 : ℂ) (292 * ε * K)⁻¹) :
    let c := fun l ↦ Complex.I *
      (A ⟨(CubicalCell.linkEquiv.symm l).1, (CubicalCell.linkEquiv.symm l).2⟩ : ℂ)
    let D := fun u ↦ (b : ℂ) • (1 : Matrix (B × s) (B × s) ℂ) - (b : ℂ) •
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U u) v.1) *
          meanFieldC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (u * c l)) (ψ * U u))
    IsUnit (blockedOperatorC p γ w ρ β η b μ
      (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t)).det ∧
    (∀ i : (X × SignedPerm (Fin (n + 1))) × s,
      ∑ j, ‖meanFieldC p γ w ρ β η b μ
        (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t) i j‖ ≤ 3 * b * K) ∧
    weightedCoeffNorm (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) (fun _ ↦ a)
      (gaussianForm (D t - D 0)) ≤
        584 * Fintype.card (B × s) * a ^ 2 * (b + 9 / 2 * b ^ 2 * K) * ε * K * ‖t‖ := by
  intro c D
  have hηpos : 0 < η := by
    rw [hmesh]
    exact inv_pos.mpr (pow_pos (by exact_mod_cast hL.pos) _)
  have hη1 : η ≤ 1 := by
    rw [hmesh]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hL.pos))
  have hlink (l) : ‖A l‖ ≤ η * ε := by
    simpa only [hmesh, div_eq_mul_inv, mul_comm] using hA l
  have hcharge (x : X × SignedPerm (Fin (n + 1))) :
      ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ η * ε := by
    simp only [bondChargeC, c, ↓reduceIte, Equiv.symm_apply_apply]
    split_ifs <;> simpa only [norm_neg, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real] using hlink _
  have hdir (x) : ‖Complex.I *
      (LatticeGauge.Abelian.nestedContourSumₗ p L k (lift x) A : ℂ)‖ ≤ 3 / 2 * ε := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    refine (LatticeGauge.Abelian.norm_nestedContourSumₗ_le_of_le_div_pow
      p hL k (lift x) hεpos.le hA).trans ?_
    simp only [Fintype.card_fin]
    gcongr
    exact_mod_cast hn
  exact meanFieldC_disc_bounds_of_reference_bound p γ w ρ μ β
    hnbr hnbr6 hnbr6' hw1 hwd hw hwn hηpos hbal hh hb0 hb1 hcharge hhop ψ hz0 hψ0
    (fun x ↦ Complex.I * (LatticeGauge.Abelian.nestedContourSumₗ p L k (lift x) A : ℂ))
    hU' hdir hF hS hη1 hh4 hεpos hK hSK ha ht

end AffineSignedPerm
