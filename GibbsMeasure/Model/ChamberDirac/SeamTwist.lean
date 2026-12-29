/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CharacterDeterminant
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Charpoly.Twist

/-!
# The level-zero chamber operator at a seam character

On the torus `(ℤ/N)^(n+1)` a unitary boundary character is the flat seam connection
`A_χ = seam α` (`CubicalCochain.seam`, `χ_ν = e^{i q α {ν}}`). This file proves two facts about
the level-zero operator `F₀ = D + c Π_L` (`chamberDiracC` with FBM1's means `blockMeanUnits`):

* **the seam character is a twist**: if `χ_ν = 1` for `ν ≠ μ₀`, the chamber matrix at the link
  field `e^{i q A_χ}` is the zero-field matrix with every entry multiplied by `ζ ^ wind`,
  `ζ = χ_{μ₀}` and `wind (a, b) = ±1` on the pairs crossing the seam `x_{μ₀} = -1 → 0` forwards or
  backwards, `0` elsewhere (`chamberDiracC_expLinkC_seam_eq_twist`); with block means whose blocks
  do not straddle the seam the same holds for `F₀`
  (`chamberDiracC_add_blockMeanUnits_seam_eq_twist`);
* **a constant field is a character**: on FBM1's level-zero objects (cornered `L`-blocks, phases
  `e^{i q τ₁ A}`), the constant field `a₀` along `μ₀` added to `A_χ` is the real gauge of the seam
  connection of `α'`, `α' {μ₀} = α {μ₀} + N a₀`, `α' {ν} = α {ν}` otherwise, so
  `det F₀(A + A_χ) = det F₀(A_χ')` and the phases drop out (`det_levelZero_const_add_seam`). The
  general gauge statement is `det_levelZero_gauge` (`localDeterminantZero_levelZero_gauge` for the
  determinant).

These are the steps (G-b) of the certificate of Divergences QED3-CHAR-EVENNESS (QED3.tex 31a47c5
l.6428–6431 with the quotient l.8291–8292): at `θ = (π/2, π, π)` and `A₀ = ±π / (2 q N)` the two
operators are the zero-field operator twisted by `ζ = ±1`.

## Main results

* `bondPhaseC_expLinkC_seam`: the bond phases of the seam link field.
* `chamberDiracC_expLinkC_seam_eq_twist`, `chamberDiracC_add_blockMeanUnits_seam_eq_twist`.
* `det_levelZero_gauge` (in `ChamberDirac/LevelZeroGauge`): a real gauge leaves `det F₀`
  unchanged.
* `det_levelZero_const_add_seam`.

Inputs at their homes: `ZMod.seamWind` and its lemmas (`AbelianGauge/QuasiPeriodic`),
`bondPhaseC_one` (`ChamberDirac/ComplexLinkField`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell CubicalCochain ZMod Complex EuclideanSpace
open LatticeGauge LatticeGauge.Abelian

namespace ZMod

variable {N : ℕ}

end ZMod

namespace AffineSignedPerm

section Twist

variable {n N : ℕ} {s : Type*} [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The bond phases of a seam character** trivial off the direction `μ₀`: `ζ = e^{i q α {μ₀}}`
to the power `ZMod.seamWind` of the step of the `μ₀`-coordinates along the bond. -/
theorem bondPhaseC_expLinkC_seam (hN : 2 < N) {μ₀ : Fin (n + 1)} (q : ℝ)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (hα : ∀ ν, ν ≠ μ₀ → Complex.exp (I * q * α (Set.powersetCard.ofSingleton ν)) = 1)
    (x : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC (torusCast N) (expLinkC q fun b ↦ ((seam (n := fun _ ↦ N) α b : ℝ) : ℂ)) x i =
      Complex.exp (I * q * α (Set.powersetCard.ofSingleton μ₀)) ^
        ZMod.seamWind (x.1 μ₀) ((chamberNeighbor (torusCast N) x i).1 μ₀) := by
  have hz (y : Fin (n + 1) → ZMod N) (ν : Fin (n + 1)) :
      expLinkC q (fun b ↦ ((seam (n := fun _ ↦ N) α b : ℝ) : ℂ)) (linkEquiv (y, ν)) =
        if y ν = -1 then Complex.exp (I * q * α (Set.powersetCard.ofSingleton ν)) else 1 :=
    AbelianGauge.exp_seam_linkEquiv (fun _ ↦ N) q α y ν
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    have hy := chamberNeighbor_last_fst (torusCast N) x
    rw [torusCast_single] at hy
    rw [hy]
    simp only [bondPhaseC, ite_true, hz, torusCast_single]
    set μ := x.2.right 0
    rcases Int.units_eq_one_or (x.2.left μ) with hs | hs
    · rw [hs, ite_eq_left rfl]
      simp only [Units.val_one, one_smul, Pi.add_apply]
      by_cases hμ : μ = μ₀
      · rw [← hμ]
        simp only [Pi.single_eq_same]
        rw [ZMod.seamWind_add_one hN]
        by_cases hx : x.1 μ = -1
        · rw [ite_eq_left hx, ite_eq_left hx, zpow_one]
        · rw [ite_eq_right hx, ite_eq_right hx, zpow_zero]
      · rw [Pi.single_eq_of_ne (Ne.symm hμ), add_zero, ZMod.seamWind_self (by omega), zpow_zero]
        split_ifs
        · exact hα μ hμ
        · rfl
    · have hs1 : x.2.left μ ≠ 1 := by rw [hs]; decide
      rw [ite_eq_right hs1, hs]
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, ← sub_eq_add_neg,
        Pi.sub_apply]
      by_cases hμ : μ = μ₀
      · rw [← hμ]
        simp only [Pi.single_eq_same]
        rw [ZMod.seamWind_sub_one hN]
        by_cases hx : x.1 μ = 0
        · rw [ite_eq_left (show x.1 μ - 1 = -1 by rw [hx, zero_sub]), ite_eq_left hx,
            _root_.zpow_neg_one]
        · rw [ite_eq_right (show ¬x.1 μ - 1 = -1 from fun h ↦ hx (by linear_combination h)),
            inv_one, ite_eq_right hx, zpow_zero]
      · rw [Pi.single_eq_of_ne (Ne.symm hμ), sub_zero, ZMod.seamWind_self (by omega), zpow_zero]
        split_ifs
        · rw [hα μ hμ, inv_one]
        · rw [inv_one]
  · rw [chamberNeighbor_fst_of_ne _ x hi, ZMod.seamWind_self (by omega), zpow_zero]
    simp [bondPhaseC, hi]

/-- **The chamber matrix at a seam character is the twisted zero-field matrix**: if
`e^{i q α {ν}} = 1` for `ν ≠ μ₀`, every entry `(a, b)` of the matrix at `e^{i q seam α}` is the
zero-field entry times `ζ ^ seamWind (a_{μ₀}, b_{μ₀})`, `ζ = e^{i q α {μ₀}}`. -/
theorem chamberDiracC_expLinkC_seam_eq_twist (hN : 2 < N) {μ₀ : Fin (n + 1)} (q : ℝ)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (hα : ∀ ν, ν ≠ μ₀ → Complex.exp (I * q * α (Set.powersetCard.ofSingleton ν)) = 1) :
    chamberDiracC (torusCast N) γ w ρ M
        (expLinkC q fun b ↦ ((seam (n := fun _ ↦ N) α b : ℝ) : ℂ)) =
      of fun a b ↦ Complex.exp (I * q * α (Set.powersetCard.ofSingleton μ₀)) ^
        ZMod.seamWind (a.1.1 μ₀) (b.1.1 μ₀) *
        chamberDiracC (torusCast N) γ w ρ M (fun _ ↦ 1) a b := by
  ext a b
  rw [of_apply, chamberDiracC_apply, chamberDiracC_apply, mul_sub, Finset.mul_sum]
  congr 1
  · by_cases hab : a = b
    · subst hab
      rw [ZMod.seamWind_self (by omega), zpow_zero, one_mul]
    · rw [ite_eq_right hab, mul_zero]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : chamberNeighbor (torusCast N) a.1 i = b.1
    · rw [ite_eq_left h, ite_eq_left h, bondPhaseC_expLinkC_seam hN q α hα, bondPhaseC_one, h,
        one_mul]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

variable [NeZero N]

/-- **The level-zero operator at a seam character is the twisted zero-field operator**, for block
means whose blocks do not contain both a site with `x_{μ₀} = -1` and one with `x_{μ₀} = 0`. -/
theorem chamberDiracC_add_blockMeanUnits_seam_eq_twist (hN : 2 < N) {μ₀ : Fin (n + 1)}
    (q : ℝ) (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (hα : ∀ ν, ν ≠ μ₀ → Complex.exp (I * q * α (Set.powersetCard.ofSingleton ν)) = 1)
    {B : Type*} [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B)
    (hβ : ∀ x y, β x = β y → x μ₀ = -1 → y μ₀ ≠ 0) (c : ℂ) :
    chamberDiracC (torusCast N) γ w ρ M
        (expLinkC q fun b ↦ ((seam (n := fun _ ↦ N) α b : ℝ) : ℂ)) +
        c • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 =
      of fun a b ↦ Complex.exp (I * q * α (Set.powersetCard.ofSingleton μ₀)) ^
        ZMod.seamWind (a.1.1 μ₀) (b.1.1 μ₀) *
        (chamberDiracC (torusCast N) γ w ρ M (fun _ ↦ 1) +
          c • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) a b := by
  rw [chamberDiracC_expLinkC_seam_eq_twist γ w ρ M hN q α hα]
  ext a b
  simp only [Matrix.add_apply, of_apply, Matrix.smul_apply, smul_eq_mul, mul_add]
  congr 1
  by_cases hb : β a.1.1 = β b.1.1
  · rw [ZMod.seamWind,
      ite_eq_right (show ¬(a.1.1 μ₀ = -1 ∧ b.1.1 μ₀ = 0) from fun h ↦ hβ _ _ hb h.1 h.2),
      ite_eq_right (show ¬(a.1.1 μ₀ = 0 ∧ b.1.1 μ₀ = -1) from fun h ↦ hβ _ _ hb.symm h.2 h.1),
      zpow_zero, one_mul]
  · simp only [blockMeanUnits_apply, hb, false_and, ite_false, mul_zero]

end Twist

/-! ### The constant field as a character -/

section Gauge

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **A constant field along `μ₀` is a seam character** (FBM1's level-zero objects on the cornered
`L`-blocks of `(ℤ/N)^(n+1)`, `N = L^0 L N'`): with `A₀ = a₀` on the links along `μ₀` and `0` on the
others, `A₀ + seam α` is the real gauge `- d λ`, `λ(x) = - a₀ x_{μ₀}` (representatives in
`[0, N)`), of `seam α'` with `α' {μ₀} = α {μ₀} + N a₀` and `α' {ν} = α {ν}` otherwise; the phases
of `seam α'` are one (`nestedPhaseMap_seam_eq_zero`). Hence `det F₀(A₀ + seam α) = det` of the
zero-phase operator at `e^{i q seam α'}`. -/
theorem det_levelZero_const_add_seam (L N' : ℕ) [NeZero L] [NeZero N'] (μ₀ : Fin (n + 1))
    (q a₀ : ℝ) (α α' : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (hα₀ : α' (Set.powersetCard.ofSingleton μ₀) =
      α (Set.powersetCard.ofSingleton μ₀) + (L ^ 0 * (L * N') : ℕ) * a₀)
    (hα : ∀ ν, ν ≠ μ₀ → α' (Set.powersetCard.ofSingleton ν) = α (Set.powersetCard.ofSingleton ν))
    (c : ℂ) :
    (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M
        (expLinkC q ((fun b ↦ if (linkEquiv.symm b).2 = μ₀ then (a₀ : ℂ) else 0) +
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))) +
        c • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
            ((fun b ↦ if (linkEquiv.symm b).2 = μ₀ then (a₀ : ℂ) else 0) +
              fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)))).det =
      (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M
          (expLinkC q fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α' b : ℝ) : ℂ)) +
        c • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1)) 1).det := by
  have hdvd : L ^ 1 ∣ L ^ 0 * (L * N') := by
    rw [pow_one, pow_zero, one_mul]
    exact dvd_mul_right L N'
  refine (det_levelZero_gauge γ w ρ M
      (β := fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) (ℓ := L)
      (lift := torusLift) (torusCast_torusLift _)
      (fun x x' h ↦ blockIndex_torusLift_eq_of_levelZero h) q
      (fun x ↦ -(a₀ * ((x μ₀).val : ℝ)))
      (A := fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α' b : ℝ) : ℂ))
      (A' := (fun b ↦ if (linkEquiv.symm b).2 = μ₀ then (a₀ : ℂ) else 0) +
        fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) (fun l ↦ ?_) c).trans ?_
  swap
  · rw [expPhaseC_eq_one_of_eq_zero q (nestedPhaseMap_seam_eq_zero (NeZero.pos L) hdvd α')]
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  simp only [Pi.add_apply, Equiv.symm_apply_apply, seam_linkEquiv, torusCast_single]
  by_cases hν : ν = μ₀
  · subst hν
    have hv := congrArg (fun z : ℤ ↦ (z : ℂ)) (ZMod.val_add_one_add_ite (x ν))
    rw [Pi.single_eq_same, ite_eq_left rfl]
    by_cases hx : x ν = -1
    · rw [ite_eq_left hx, ite_eq_left hx, hα₀]
      simp only [ite_eq_left hx] at hv
      push_cast at hv ⊢
      linear_combination (-(a₀ : ℂ)) * hv
    · rw [ite_eq_right hx, ite_eq_right hx]
      simp only [ite_eq_right hx, add_zero] at hv
      push_cast at hv ⊢
      linear_combination (-(a₀ : ℂ)) * hv
  · rw [Pi.single_eq_of_ne (Ne.symm hν), add_zero, ite_eq_right hν, hα ν hν, sub_self]
    push_cast
    ring

end Gauge

end AffineSignedPerm
