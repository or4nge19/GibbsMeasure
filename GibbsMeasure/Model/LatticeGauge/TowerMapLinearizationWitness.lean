/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerMapLinearization
public import GibbsMeasure.Model.LatticeGauge.TowerStep

/-!
# Nonconstant backgrounds with a nonzero blocked linearisation

A gauge transform of the flat field has trivial double-contour loops at every level.
Consequently the existing analyticity theorem for the double-contour tower applies there.
The witness has one blocking step and a nonconstant background, and its coarse derivative
sends an explicit gauge direction to a nonzero field. It does not rely on the finest-level
identity or on a nondifferentiable row.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- Gauge transforms of the flat field have trivial double-contour loops at every level,
so they satisfy every positive loop radius used by the tower differentiability theorem. -/
theorem towerLoopsNear_gaugeTransform_one {r : ℝ} (hr : 0 < r)
    (u : (ι → ZMod (towerSize L N K)) → unitary A) :
    TowerLoopsNear A L N K r
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) := by
  intro i hi c t ht
  let y : ι → ZMod (towerSize L N (i + 1)) :=
    torusBlockCenter L (towerSize L N i) c.site
  change ‖((pathHolonomy (Pi.single · (1 : ZMod (towerSize L N (i + 1))))
    (levelFieldN A L N K
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) (i + 1))
    y (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r
  obtain ⟨_, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  rw [levelFieldN_gaugeTransform u 1 (by omega), levelFieldN_one,
    pathHolonomy_gaugeTransform, pathHolonomy_one, pathEnd_blockLoopWord hΓ hΓ']
  simpa using hr

/-- A nonconstant background on a depth-one tower has differentiable coarse coordinates
and a nonzero coarse linearisation. The inequality is at the blocked level `0 < 1`. -/
theorem exists_nonconstant_towerAverageDerivOfTower_coarse_ne_zero :
    ∃ U : LatticeLink (Fin 1 → ZMod (towerSize 2 2 1)) (Fin 1) → unitary ℂ,
      U ⟨0, 0⟩ ≠ U ⟨1, 0⟩ ∧
      DifferentiableAt ℝ (levelCoordOfTower Unitary.openPartialHomeomorph
        (levelFieldN ℂ 2) U 0) 0 ∧
      towerAverageDerivOfTower Unitary.openPartialHomeomorph (levelFieldN ℂ 2) U 0 ≠ 0 := by
  let u : (Fin 1 → ZMod (towerSize 2 2 1)) → unitary ℂ :=
    fun x ↦ if x 0 = 0 then -1 else 1
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  let U := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1
  let ω : (Fin 1 → ZMod (towerSize 2 2 1)) → selfAdjoint ℂ :=
    fun x ↦ if x 0 = 1 then 1 else 0
  obtain ⟨r, hr, harg⟩ := Unitary.exists_analyticAt_coe_argSelfAdjoint
    (P := FineField (Fin 1) ℂ 2 2 1) (A := ℂ)
  have hU : DifferentiableAt ℝ (levelCoordOfTower Unitary.openPartialHomeomorph
      (levelFieldN ℂ 2) U 0) 0 :=
    (analyticAt_levelCoord U hr harg (towerLoopsNear_gaugeTransform_one hr u)
      (Nat.zero_le 1)).differentiableAt
  refine ⟨U, ?_, hU, ?_⟩
  · have hu0 : u 0 = -1 := rfl
    have hu1 : u 1 = 1 := by
      change (if (1 : ZMod 4) = 0 then (-1 : unitary ℂ) else 1) = 1
      exact ite_eq_right h10
    have ht0 : u (Pi.single 0 1) = 1 := by
      change (if (1 : ZMod 4) = 0 then (-1 : unitary ℂ) else 1) = 1
      exact ite_eq_right h10
    have ht1 : u (1 + Pi.single 0 1) = 1 := by
      change (if (2 : ZMod 4) = 0 then (-1 : unitary ℂ) else 1) = 1
      exact ite_eq_right h20
    intro h
    have h' := congrArg (fun g : unitary ℂ ↦ (g : ℂ).re) h
    simp only [U, gaugeTransform_apply, Pi.one_apply, LatticeLink.target,
      zero_add, hu0, hu1, ht0, ht1, mul_one, inv_one, Unitary.coe_neg,
      OneMemClass.coe_one, Complex.neg_re, Complex.one_re] at h'
    norm_num at h'
  · intro hzero
    have hcov := towerAverageDerivOfTower_gaugeDirection_of_differentiable
      (towerCovariant_levelFieldN (A := ℂ) (ι := Fin 1) (L := 2)) U (Nat.zero_le 1) hU ω
    rw [hzero] at hcov
    have hc := congrArg (fun Y ↦ (Y ⟨0, 0⟩ : ℂ).re) hcov
    simp only [zero_apply, Pi.zero_apply, ZeroMemClass.coe_zero,
      Complex.zero_re, coe_gaugeDirection_apply] at hc
    have hω0 : (ω ∘ levelEmbedN 2 2 1 0) 0 = 1 := rfl
    have hω1 : (ω ∘ levelEmbedN 2 2 1 0) (Pi.single 0 1) = 0 := rfl
    simp only [LatticeLink.target, zero_add, hω0, hω1, ZeroMemClass.coe_zero,
      mul_zero, zero_mul, sub_zero] at hc
    norm_num at hc

end LatticeGauge
