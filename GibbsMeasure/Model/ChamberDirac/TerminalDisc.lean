/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockFieldNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.QuadraticNorm

/-!
# The blocked chamber operator on a complex disc

An inverse estimate at the reference connection extends to a complex disc by applying the
segment perturbation theorem along each radius. This proves holomorphy of the actual coarse
operator, and its row bound gives a volume-linear estimate for the quadratic Grassmann difference.
The phase-direction estimate retains the penalty: `b * ‖d‖ ≤ 3 ε / 2`, with no upper bound
on `b`. At a unit reference connection, the bond bound `εc` and phase bound `ε` are separate;
`b ε ≤ εc` connects them. Thus a scaled penalty and bond direction can share a small scale
without imposing that scale on the averaging phase.
-/

@[expose] public section

noncomputable section

open Matrix Finset Metric AffineSignedPerm
open scoped NNReal

namespace AffineSignedPerm

/-- Bond charge is complex linear in the link direction. -/
theorem bondChargeC_smul {n : ℕ} {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) (t : ℂ)
    (c : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondChargeC p (t • c) x i = t * bondChargeC p c x i := by
  simp only [bondChargeC, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- An exponential change of links multiplies each bond phase by its exponential charge. -/
theorem bondPhaseC_mul_exp {n : ℕ} {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) (z c : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (t : ℂ) (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x i =
      bondPhaseC p z x i * Complex.exp (t * bondChargeC p c x i) := by
  simp only [bondPhaseC, bondChargeC]
  split_ifs <;> simp only [_root_.mul_inv_rev, mul_neg, Complex.exp_neg,
    mul_zero, Complex.exp_zero, mul_one]
  exact mul_comm _ _

end AffineSignedPerm

namespace ChamberDirac

variable
    {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {B₁ : Type*}
    [DecidableEq B₁] [Fintype B₁] (β₁ : X → B₁) {nbr : B₁ → B₁ → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 = β₁ x.1 ∨
        nbr (β₁ x.1) (β₁ (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : B₁ → B₁ → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y') (hwd : ∀ y, ω y y ≤ 1)
    (hw : ∀ i j k, ω i k ≤ ω i j * ω j k) (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {R ε θ h 𝔦 b : ℝ}
    (hR : 0 ≤ R)
    (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hb0 : 0 ≤ b)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ) {U : ℂ → X × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hz : ∀ t ∈ closedBall (0 : ℂ) R, ∀ x,
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x (Fin.last (n + 1))‖ ≤ θ)
    (d : X × SignedPerm (Fin (n + 1)) → ℂ) (hU : ∀ r v, (U r v : ℂ) = Complex.exp (r * d v))
    (hψ : ∀ t ∈ closedBall (0 : ℂ) R, ∀ v, ‖((ψ * U t) v : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ t ∈ closedBall (0 : ℂ) R, ∀ v,
      ‖((((ψ * U t) v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hd : ∀ v, b * ‖d v‖ ≤ 3 / 2 * ε)
    {𝒮 : ℝ≥0} (hF : IsUnit (terminalFineMaps (chamberDiracC p γ w ρ M z)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U 0))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U 0)) b).det)
    (hS : blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (terminalPropagatorMaps (chamberDiracC p γ w ρ M z)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U 0))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U 0)) b) ≤ 𝒮)
    (hsmall : 146 * (R * ε) * 𝒮 ≤ 1 / 2)

include hnbr hnbr6 hnbr6' hw1 hwd hw hwn hR hε hθ hh hθh h𝔦 hb0 hcε hhop
  hz hU hψ hψ' hd hF hS hsmall

/-- Radial perturbation extends the reference inverse bound over the closed complex disc. -/
theorem isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_le_of_closedBall
    {t : ℂ} (ht : t ∈ closedBall (0 : ℂ) R) :
    IsUnit (terminalFineMaps (chamberDiracC p γ w ρ M (fun l ↦ z l * Complex.exp (t * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t)) b).det ∧
    blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (terminalPropagatorMaps (chamberDiracC p γ w ρ M (fun l ↦ z l * Complex.exp (t * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t)) b) ≤ 2 * 𝒮 := by
  have htR : ‖t‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using ht
  have hrad (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      (u : ℂ) * t ∈ closedBall (0 : ℂ) R := by
    simp only [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    exact (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg t)).trans (by simpa using htR)
  have hcR (x : X × SignedPerm (Fin (n + 1))) :
      ‖bondChargeC p (t • c) x (Fin.last (n + 1))‖ ≤ R * ε := by
    rw [bondChargeC_smul, norm_mul]
    exact mul_le_mul htR (hcε x) (norm_nonneg _) hR
  have hdR (v : X × SignedPerm (Fin (n + 1))) :
      b * ‖t * d v‖ ≤ 3 / 2 * (R * ε) *
        (if β₁ v.1 ∈ (univ : Finset B₁) then 1 else 0) := by
    simp only [norm_mul, mem_univ, ite_true, mul_one]
    calc
      b * (‖t‖ * ‖d v‖) = ‖t‖ * (b * ‖d v‖) := by ring
      _ ≤ R * (3 / 2 * ε) :=
        mul_le_mul htR (hd v) (mul_nonneg hb0 (norm_nonneg _)) hR
      _ = _ := by ring
  have h := isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_le
    p γ w ρ M β₁ hnbr hnbr6 hnbr6' hw1 hwd hw hwn (c := t • c) (P := univ)
    (mul_nonneg hR hε) hθ hh hθh h𝔦 hb0 (by simp) hcR hhop ψ
    (U := fun r ↦ U (r * t))
    (fun u hu x _ ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, ← mul_assoc] using
        hz ((u : ℂ) * t) (hrad u hu) x)
    (fun v ↦ t * d v) (fun r v ↦ by simpa only [mul_assoc] using hU (r * t) v)
    (fun u hu ↦ hψ ((u : ℂ) * t) (hrad u hu))
    (fun u hu ↦ hψ' ((u : ℂ) * t) (hrad u hu)) hdR
    (by simpa only [zero_mul] using hF) (by simpa only [zero_mul] using hS) hsmall
    (T := 1) (by simp)
  simpa only [Complex.ofReal_one, Pi.smul_apply, smul_eq_mul, one_mul] using h

/-- The complex coarse operator is holomorphic wherever the radial inverse estimate applies. -/
theorem differentiableOn_terminalCoarseMaps_chamberDiracC (i j : B₁ × s) :
    DifferentiableOn ℂ (fun t ↦ terminalCoarseMaps
      (chamberDiracC p γ w ρ M (fun l ↦ z l * Complex.exp (t * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t)) b i j) (ball (0 : ℂ) R) := by
  intro t ht
  have hInv :=
    isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_le_of_closedBall
    p γ w ρ M β₁ hnbr hnbr6 hnbr6' hw1 hwd hw hwn hR hε hθ hh hθh h𝔦 hb0 hcε hhop
    ψ hz d hU hψ hψ' hd hF hS hsmall (ball_subset_closedBall ht)
  have hD := hasDerivAt_terminalCoarseMaps
    (hasDerivAt_chamberDiracC_mul_exp p γ w ρ M z c t)
    (hasDerivAt_blockAverageUnits_mul_exp (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d hU t)
    (hasDerivAt_blockLiftUnits_mul_exp (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d hU t) hInv.1
  exact ((hasDerivAt_pi.1 (hasDerivAt_pi.1 hD i)) j).differentiableAt.differentiableWithinAt

/-- The actual field map has a row bound uniform over the complex disc. -/
theorem sum_norm_terminalFieldMaps_chamberDiracC_le_of_closedBall
    {t : ℂ} (ht : t ∈ closedBall (0 : ℂ) R)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    ∑ j, ‖terminalFieldMaps
      (chamberDiracC p γ w ρ M (fun l ↦ z l * Complex.exp (t * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t)) b a j‖ ≤ 3 * b * 𝒮 := by
  have hInv :=
    isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_le_of_closedBall
    p γ w ρ M β₁ hnbr hnbr6 hnbr6' hw1 hwd hw hwn hR hε hθ hh hθh h𝔦 hb0 hcε hhop
    ψ hz d hU hψ hψ' hd hF hS hsmall ht
  have hrow := sum_norm_terminalFieldMaps_blockAverageUnits_le
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t) _ hb0
    (c := 3 / 2) (by norm_num) hw1 hwd hInv.2
    (fun v ↦ (hψ' t ht v).trans (exp_three_mul_div_two_le h𝔦)) a
  push_cast at hrow
  nlinarith only [hrow]

/-- The coarse row bound retains the penalty factor needed for mesh rescaling. -/
theorem sum_norm_terminalCoarseMaps_chamberDiracC_le_of_closedBall
    {t : ℂ} (ht : t ∈ closedBall (0 : ℂ) R) (a : B₁ × s) :
    ∑ j, ‖terminalCoarseMaps
      (chamberDiracC p γ w ρ M (fun l ↦ z l * Complex.exp (t * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t)) b a j‖ ≤ b + 9 / 2 * b ^ 2 * 𝒮 := by
  have hInv :=
    isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_le_of_closedBall
    p γ w ρ M β₁ hnbr hnbr6 hnbr6' hw1 hwd hw hwn hR hε hθ hh hθh h𝔦 hb0 hcε hhop
    ψ hz d hU hψ hψ' hd hF hS hsmall ht
  have hrow := sum_norm_terminalCoarseMaps_blockAverageUnits_le
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t) _ hb0
    (c := 3 / 2) (by norm_num) hw1 hwd hInv.2
    (fun v ↦ (hψ t ht v).trans (exp_three_mul_div_two_le h𝔦))
    (fun v ↦ (hψ' t ht v).trans (exp_three_mul_div_two_le h𝔦)) a
  push_cast at hrow
  nlinarith only [hrow]

/-- The quadratic difference of the actual coarse operator gains the inverse disc radius,
with one factor of the number of coarse degrees of freedom. -/
theorem weightedCoeffNorm_gaussianForm_terminalCoarseMaps_sub_le [LinearOrder (B₁ × s)]
    {a : ℝ} (ha : 0 ≤ a) {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    let D := fun u ↦ terminalCoarseMaps
      (chamberDiracC p γ w ρ M (fun l ↦ z l * Complex.exp (u * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U u))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U u)) b
    ExteriorAlgebra.weightedCoeffNorm (Pi.basisFun ℂ ((B₁ × s) ×ₗ Fin 2)) (fun _ ↦ a)
      (ExteriorAlgebra.gaussianForm (D t - D 0)) ≤
        2 * (Fintype.card (B₁ × s) * (a ^ 2 * (b + 9 / 2 * b ^ 2 * 𝒮))) / R * ‖t‖ := by
  intro D
  have hD := differentiableOn_terminalCoarseMaps_chamberDiracC
    p γ w ρ M β₁ hnbr hnbr6 hnbr6' hw1 hwd hw hwn hR hε hθ hh hθh h𝔦 hb0 hcε hhop
    ψ hz d hU hψ hψ' hd hF hS hsmall
  have hrow (u : ℂ) := sum_norm_terminalCoarseMaps_chamberDiracC_le_of_closedBall (t := u)
    p γ w ρ M β₁ hnbr hnbr6 hnbr6' hw1 hwd hw hwn hR hε hθ hh hθh h𝔦 hb0 hcε hhop
    ψ hz d hU hψ hψ' hd hF hS hsmall
  have hK (u : ℂ) (hu : u ∈ ball (0 : ℂ) R) :
      ∑ i, ∑ j, ‖D u i j‖ * (a * a) ≤
        Fintype.card (B₁ × s) * (a ^ 2 * (b + 9 / 2 * b ^ 2 * 𝒮)) := by
    calc
      _ = ∑ i, a ^ 2 * ∑ j, ‖D u i j‖ := by
        simp only [← sum_mul, pow_two, mul_comm (a * a)]
      _ ≤ ∑ _i : B₁ × s, a ^ 2 * (b + 9 / 2 * b ^ 2 * 𝒮) := by
        exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (hrow u (ball_subset_closedBall hu) i) (sq_nonneg a)
      _ = _ := by simp
  simpa only [dist_zero_right] using
    ExteriorAlgebra.weightedCoeffNorm_gaussianForm_sub_le_of_differentiableOn
      (D := D) (w := fun _ ↦ a) (fun _ ↦ ha) hD hK ht

end ChamberDirac

namespace ChamberDirac

variable
    {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {B₁ : Type*}
    [DecidableEq B₁] [Fintype B₁] (β₁ : X → B₁) {nbr : B₁ → B₁ → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 = β₁ x.1 ∨
        nbr (β₁ x.1) (β₁ (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : B₁ → B₁ → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y') (hwd : ∀ y, ω y y ≤ 1)
    (hw : ∀ i j k, ω i k ≤ ω i j * ω j k) (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {R ε εc h b : ℝ}
    (hR : 0 ≤ R)
    (hε : 0 ≤ ε) (hh : 0 ≤ h)
    (hhopExp : Real.exp (R * εc) * h ≤ 8) (hphase : R * ε ≤ 1 / 4)
    (hb0 : 0 ≤ b) (hpen : b * ε ≤ εc)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ εc)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ) {U : ℂ → X × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hz0 : ∀ x, ‖bondPhaseC p z x (Fin.last (n + 1))‖ = 1)
    (hψ0 : ∀ v, ‖(ψ v : ℂ)‖ = 1)
    (d : X × SignedPerm (Fin (n + 1)) → ℂ) (hU : ∀ r v, (U r v : ℂ) = Complex.exp (r * d v))
    (hd : ∀ v, ‖d v‖ ≤ 3 / 2 * ε)
    {𝒮 : ℝ≥0} (hF : IsUnit (terminalFineMaps (chamberDiracC p γ w ρ M z)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        ψ)
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        ψ) b).det)
    (hS : blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (terminalPropagatorMaps (chamberDiracC p γ w ρ M z)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        ψ)
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        ψ) b) ≤ 𝒮)
    (hsmall : 146 * (R * εc) * 𝒮 ≤ 1 / 2)

include hnbr hnbr6 hnbr6' hw1 hwd hw hwn hR hε hh hhopExp hphase hb0 hpen hcε hhop
  hz0 hψ0 hU hd hF hS hsmall

/-- At unit-modulus reference phases, the radius conditions imply all complex phase bounds
needed for the quadratic estimate; no analyticity or complex row bound is assumed. -/
theorem weightedCoeffNorm_gaussianForm_terminalCoarseMaps_sub_le_of_unit_phases
    [LinearOrder (B₁ × s)] {a : ℝ} (ha : 0 ≤ a) {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    let D := fun u ↦ terminalCoarseMaps
      (chamberDiracC p γ w ρ M (fun l ↦ z l * Complex.exp (u * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U u))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U u)) b
    ExteriorAlgebra.weightedCoeffNorm (Pi.basisFun ℂ ((B₁ × s) ×ₗ Fin 2)) (fun _ ↦ a)
      (ExteriorAlgebra.gaussianForm (D t - D 0)) ≤
        2 * (Fintype.card (B₁ × s) * (a ^ 2 * (b + 9 / 2 * b ^ 2 * 𝒮))) / R * ‖t‖ := by
  have hU0 : U 0 = 1 := by
    funext v
    apply Units.ext
    simp [hU]
  have htd (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) R) (v) :
      ‖u * d v‖ ≤ 3 * (R * ε) / 2 := by
    have huR : ‖u‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hu
    calc
      ‖u * d v‖ = ‖u‖ * ‖d v‖ := norm_mul _ _
      _ ≤ R * (3 / 2 * ε) := mul_le_mul huR (hd v) (norm_nonneg _) hR
      _ = _ := by ring
  have hεc : 0 ≤ εc := (mul_nonneg hb0 hε).trans hpen
  have hbd (v) : b * ‖d v‖ ≤ 3 / 2 * εc := by
    calc
      b * ‖d v‖ ≤ b * (3 / 2 * ε) := mul_le_mul_of_nonneg_left (hd v) hb0
      _ = 3 / 2 * (b * ε) := by ring
      _ ≤ 3 / 2 * εc := mul_le_mul_of_nonneg_left hpen (by norm_num)
  refine weightedCoeffNorm_gaussianForm_terminalCoarseMaps_sub_le
    p γ w ρ M β₁ hnbr hnbr6 hnbr6' hw1 hwd hw hwn hR hεc (Real.exp_nonneg _) hh
    hhopExp hphase hb0 hcε hhop ψ ?_ d hU ?_ ?_ hbd
    (by simpa only [hU0, mul_one] using hF)
    (by simpa only [hU0, mul_one] using hS) hsmall ha ht
  · intro u hu x
    rw [bondPhaseC_mul_exp, norm_mul, hz0, one_mul]
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul]
    have huR : ‖u‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hu
    exact mul_le_mul huR (hcε x) (norm_nonneg _) hR
  · intro u hu v
    simp only [Pi.mul_apply, Units.val_mul, norm_mul, hψ0, one_mul, hU]
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (htd u hu v))
  · intro u hu v
    simp only [Pi.mul_apply, _root_.mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val,
      hU, ← Complex.exp_neg]
    rw [norm_mul, norm_inv, hψ0, inv_one, mul_one]
    exact (Complex.norm_exp_le_exp_norm _).trans
      (Real.exp_le_exp.mpr (by simpa only [norm_neg] using htd u hu v))

end ChamberDirac
