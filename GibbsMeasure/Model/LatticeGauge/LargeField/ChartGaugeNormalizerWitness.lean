/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeNormaliser
public import GibbsMeasure.Model.LatticeGauge.Abelian.RootAverageLoop
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli

/-!
# Two-link witnesses for the relative averaged slice

Two opposite Pauli-X phases on the corner links of a single block give opposite
transports to that corner. Every other offset has identity transport. The construction
uses the actual contour family on the nine by nine torus.
-/

@[expose] public section

open Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

private def cornerCoefficient (b : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2)) : ℤ :=
  if b.site 0 = 2 ∧ b.site 1 = 1 ∧ b.dir = 1 then 1
  else if b.site 0 = 1 ∧ b.site 1 = 2 ∧ b.dir = 0 then -1 else 0

private theorem corner_pathSums (x : Fin 2 → ZMod (3 * 3)) :
    let q := torusBlockOffset 3 3 x
    let y := torusBlockCenter 3 3 (torusBlockIndex 3 3 x)
    let a := Abelian.pathSum (Pi.single · 1) cornerCoefficient y (axialWord [0, 1] q)
    let b := Abelian.pathSum (Pi.single · 1) cornerCoefficient y (axialWord [1, 0] q)
    (a = -1 ∨ a = 0 ∨ a = 1) ∧ b = -a := by
  have hcorner :
      let q := torusBlockOffset 3 3 (![2, 2] : Fin 2 → ZMod (3 * 3))
      let y := torusBlockCenter 3 3 (torusBlockIndex 3 3 (![2, 2] : Fin 2 → ZMod (3 * 3)))
      let a := Abelian.pathSum (Pi.single · 1) cornerCoefficient y (axialWord [0, 1] q)
      let b := Abelian.pathSum (Pi.single · 1) cornerCoefficient y (axialWord [1, 0] q)
      (a = -1 ∨ a = 0 ∨ a = 1) ∧ b = -a := by
    have hi : torusBlockIndex 3 3 (![2, 2] : Fin 2 → ZMod (3 * 3)) = 0 := by decide
    have ho : torusBlockOffset 3 3 (![2, 2] : Fin 2 → ZMod (3 * 3)) = ![1, 1] := by decide
    dsimp only
    rw [hi, ho]
    decide +kernel
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = a, x 1 = b
  fin_cases a <;> fin_cases b <;> first
  | exact hcorner
  | decide +kernel


private theorem pathHolonomy_zpow {X ι G : Type*} [AddGroup X] [Group G]
    (e : ι → X) (a : LatticeLink X ι → ℤ) (g : G) (x : X) (w : List (ι × Bool)) :
    pathHolonomy e (fun l ↦ g ^ a l) x w = g ^ Abelian.pathSum e a x w := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathHolonomy_cons, Abelian.pathSum_cons, zpow_add, ih]
    obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransport, zpow_neg]

/-- Exercises: (iii) `IsDomainRelativeAxial` with `U ≠ U₀`, at every positive radius.
The two exceptional links carry `exp(i σ X)` and its inverse, exactly the two-link
lattice construction in the slice argument. The tower depth is one, so the localized
SU/U cone premise of the normalizer theorem has no coarser loops to check. -/
theorem exists_ne_one_isDomainRelativeAxial_twoLink {r : ℝ} (hr : 0 < r) :
    ∃ U : LevelField (Fin 2) (Fin 2) 3 3 1, U ≠ 1 ∧
      IsDomainRelativeAxial r (fun _ ↦ Finset.univ) 1 U ∧
      (∀ l, l ≠ (⟨![2, 1], 1⟩ : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2)) →
        l ≠ ⟨![1, 2], 0⟩ → U l = 1) := by
  obtain ⟨δ, hδ, hlog⟩ :=
    Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ (Matrix (Fin 2) (Fin 2) ℂ)).2.2.2.1
  let X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨Matrix.pauli 0, Matrix.isHermitian_pauli 0⟩
  let σ : ℝ := min r δ / (2 * (‖(X : Matrix (Fin 2) (Fin 2) ℂ)‖ + 1))
  have hσ : 0 < σ := div_pos (lt_min hr hδ) (by positivity)
  have hsmall : σ * ‖(X : Matrix (Fin 2) (Fin 2) ℂ)‖ < min r δ := by
    dsimp only [σ]
    have hp : 0 < 2 * (‖(X : Matrix (Fin 2) (Fin 2) ℂ)‖ + 1) := by positivity
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hp).2 (by nlinarith [lt_min hr hδ, norm_nonneg X])
  let H : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := σ • X
  have hH : ‖(H : Matrix (Fin 2) (Fin 2) ℂ)‖ < min r δ := by
    change ‖σ • (X : Matrix (Fin 2) (Fin 2) ℂ)‖ < min r δ
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hσ] using hsmall
  have htr : (H : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
    simp [H, X, Matrix.trace_smul]
  let g := Matrix.specialUnitaryGroup.expTracelessPart H
  have hg : Matrix.specialUnitaryGroup.toUnitary g = selfAdjoint.expUnitary H :=
    Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero htr
  have hg1 : g ≠ 1 := by
    intro he
    have he' : exp (I • (H : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      have := congrArg (fun u : unitary (Matrix (Fin 2) (Fin 2) ℂ) ↦
        (u : Matrix (Fin 2) (Fin 2) ℂ)) (hg.symm.trans (congrArg _ he))
      simpa only [selfAdjoint.expUnitary_coe, map_one, OneMemClass.coe_one] using this
    have hn : ‖I • (H : Matrix (Fin 2) (Fin 2) ℂ)‖ < δ := by
      simpa only [norm_smul, norm_I, one_mul] using hH.trans_le (min_le_right _ _)
    have hi := hlog _ (mem_ball_zero_iff.2 hn)
    rw [he', (localLog_spec ℂ (Matrix (Fin 2) (Fin 2) ℂ)).2.1] at hi
    have h01 := congrArg (fun a : Matrix (Fin 2) (Fin 2) ℂ ↦ (a 0 1).im) hi
    have : σ = 0 := by simpa [H, X, Matrix.pauli] using h01.symm
    exact hσ.ne' this
  let U : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) → Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun l ↦ g ^ cornerCoefficient l
  have hslice (x : Fin 2 → ZMod (3 * 3)) : NormedSpace.IsExpBarycenter r
      (fun Γ : contourFamily (torusBlockOffset 3 3 x) ↦
        ((relativeContourVariable (L := 3) (N := 3)
          (1 : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) → Matrix.specialUnitaryGroup (Fin 2) ℂ)
          U x Γ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) 1 := by
    let q := torusBlockOffset 3 3 x
    let y := torusBlockCenter 3 3 (torusBlockIndex 3 3 x)
    let k (Γ : List (Fin 2 × Bool)) := Abelian.pathSum (Pi.single · 1) cornerCoefficient y Γ
    have hk : (k (axialWord [0, 1] q) = -1 ∨ k (axialWord [0, 1] q) = 0 ∨
        k (axialWord [0, 1] q) = 1) ∧
        k (axialWord [1, 0] q) = -k (axialWord [0, 1] q) := corner_pathSums x
    have hkn (Γ : contourFamily q) : k Γ = -1 ∨ k Γ = 0 ∨ k Γ = 1 := by
      have hΓ : (Γ : List (Fin 2 × Bool)) = axialWord [0, 1] q ∨
          (Γ : List (Fin 2 × Bool)) = axialWord [1, 0] q := by
        simpa only [Abelian.contourFamily_fin_two, Finset.mem_insert, Finset.mem_singleton]
          using Γ.2
      rcases hΓ with he | he <;> rw [he]
      · exact hk.1
      · change _ = -1 ∨ _ = 0 ∨ _ = 1
        rw [hk.2]
        rcases hk.1 with h | h | h <;> simp [h]
    refine ⟨fun Γ ↦ k Γ • (I • (H : Matrix (Fin 2) (Fin 2) ℂ)), ?_, ?_, ?_⟩
    · intro Γ
      rcases hkn Γ with h | h | h <;> simp only [h, neg_one_zsmul, norm_neg,
        zero_zsmul, norm_zero, one_zsmul, norm_smul, norm_I, one_mul]
      · exact hH.trans_le (min_le_left _ _)
      · exact hr
      · exact hH.trans_le (min_le_left _ _)
    · intro Γ
      simp only [mul_one]
      change (relativeContourVariable (L := 3) (N := 3)
        (1 : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) →
          Matrix.specialUnitaryGroup (Fin 2) ℂ) U x Γ :
        Matrix (Fin 2) (Fin 2) ℂ) = exp (k Γ • (I • (H : Matrix (Fin 2) (Fin 2) ℂ)))
      rw [relativeContourVariable_one (L := 3) (N := 3)]
      change ((pathHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
        (U l)) y Γ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [show (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l)) =
        (fun l ↦ (Matrix.specialUnitaryGroup.toUnitary g) ^ cornerCoefficient l) by
          funext l; exact map_zpow _ _ _]
      rw [pathHolonomy_zpow, hg]
      change ((selfAdjoint.expUnitary H ^ k Γ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) = exp (k Γ • (I • (H : Matrix (Fin 2) (Fin 2) ℂ)))
      rcases hkn Γ with h | h | h <;>
        simp [h, expUnitary_inv, selfAdjoint.expUnitary_coe]
    · rw [← Finset.sum_smul]
      change (∑ Γ : contourFamily q, k Γ) • (I • (H : Matrix (Fin 2) (Fin 2) ℂ)) = 0
      suffices hs : ∑ Γ : contourFamily q, k Γ = 0 by rw [hs, zero_zsmul]
      rw [Finset.sum_coe_sort, Abelian.contourFamily_fin_two]
      by_cases he : axialWord [0, 1] q = axialWord [1, 0] q
      · rw [he, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton]
        have h0 : k (axialWord [0, 1] q) = 0 := by
          have := hk.2
          change k (axialWord [1, 0] q) = -k (axialWord [0, 1] q) at this
          have hh : k (axialWord [1, 0] q) = -k (axialWord [1, 0] q) := by
            simpa only [he] using this
          have : k (axialWord [1, 0] q) = 0 := by omega
          simpa only [he] using this
        rwa [he] at h0
      · rw [Finset.sum_pair he]
        rw [show k (axialWord [1, 0] q) = -k (axialWord [0, 1] q) from hk.2,
          add_neg_cancel]
  refine ⟨U, ?_, ?_, ?_⟩
  · intro h
    apply hg1
    have := congrFun h (⟨![2, 1], 1⟩ : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2))
    change g ^ (1 : ℤ) = 1 at this
    simpa only [zpow_one] using this
  · intro m hm x _ _
    obtain rfl : m = 0 := by omega
    obtain ⟨Xs, hXs, he, hs⟩ := hslice x
    refine ⟨Xs, hXs, ?_, hs⟩
    intro Γ
    have hav : (fun b ↦ finestAverage (K := 1) 3 3 1 U b) = U :=
      finestAverage_self (L := 3) (N := 3) (K := 1) U
    change (relativeContourVariable (L := 3) (N := 3) 1
      (fun b ↦ finestAverage (K := 1) 3 3 1 U b) x Γ : Matrix (Fin 2) (Fin 2) ℂ) = _
    erw [hav]
    exact he Γ
  · intro l h₁ h₂
    have hp : ¬(l.site 0 = 2 ∧ l.site 1 = 1 ∧ l.dir = 1) := by
      rintro ⟨h0, h1, hd⟩
      apply h₁
      have hx : l.site = ![2, 1] := by ext i; fin_cases i <;> simp_all
      exact LatticeLink.ext hx hd
    have hn : ¬(l.site 0 = 1 ∧ l.site 1 = 2 ∧ l.dir = 0) := by
      rintro ⟨h0, h1, hd⟩
      apply h₂
      have hx : l.site = ![1, 2] := by ext i; fin_cases i <;> simp_all
      exact LatticeLink.ext hx hd
    simp only [U, cornerCoefficient, ite_eq_right hp, ite_eq_right hn, zpow_zero]

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_ne_one_isDomainRelativeAxial_twoLink' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_ne_one_isDomainRelativeAxial_twoLink
