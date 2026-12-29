/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RelativeAxialGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationTower

/-!
# Relative axial gauge under transformations supported outside the first inner domain

A contour reads the gauge only at its endpoints. At every step the lifts of both endpoints
belong to `Ω 1`. Outside that domain the gauge may move links, with the unitary diameter
bound still available on each link of an `SU(2)` field.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **A gauge transformation trivial at a site and at the centre of its block leaves `1` an
exponential barycenter of the relative contour variables there**. Each relative contour variable
`W(Γ) W₀(Γ)⁻¹` of `W = u · W₀` is `1`. -/
theorem isExpBarycenter_relativeContourVariable_gaugeTransform_of_eq_one {L N : ℕ} [NeZero L]
    [NeZero N] {r : ℝ} (hr : 0 < r)
    (W₀ : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ) (x : ι → ZMod (L * N))
    (hx : u x = 1) (hc : u (torusBlockCenter L N (torusBlockIndex L N x)) = 1) :
    NormedSpace.IsExpBarycenter r
      (fun Γ : contourFamily (torusBlockOffset L N x) ↦
        ((relativeContourVariable (L := L) (N := N) W₀
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W₀) x Γ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1 := by
  refine ⟨0, fun _ ↦ by simpa using hr, ?_, by simp⟩
  intro Γ
  simp [relativeContourVariable, toUnitaryField_gaugeTransform, pathHolonomy_gaugeTransform,
    Function.comp_apply, pathEnd_torusBlockCenter_of_mem_contourFamily x Γ.2, hx, hc]

/-- **A gauge transformation trivial on `Ω_1` keeps a field on the relative averaged axial slice of
itself**. The slice reads only blocks of the chain domains `Ω_{K-m} ⊆ Ω_1`. The averages of
`u · U₀` are those of `U₀` transformed at the finest lifts (`finestAverage_gaugeTransform`), and
these lie in `Ω_1` for the sites of the chain blocks. -/
theorem isDomainRelativeAxial_gaugeTransform_of_forall_mem {L N K M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    {r : ℝ} (hr : 0 < r) (U₀ : LevelField ι n L N K)
    (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
    (hu : ∀ y ∈ Ω 1, u y = 1) :
    IsDomainRelativeAxial r Ω U₀
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₀) := by
  intro m hm x _ hx
  have e := finestAverage_gaugeTransform (show m + 1 ≤ K by omega) u U₀
  have hlift : ∀ w : ι → ZMod (towerSize L N (m + 1)),
      torusBlockIndex L (towerSize L N m) w ∈ domainCoarseSites Ω m →
        u (towerLift L N K (m + 1) w) = 1 := by
    intro w hw
    obtain ⟨y, hy, hyw⟩ := Finset.mem_image.1 hw
    have hxy : towerIndex L N K m y = towerIndex L N K m (towerLift L N K (m + 1) w) := by
      rw [hyw, ← torusBlockIndex_towerIndex_succ hm, towerLift_eq_levelEmbed hm]
      exact congrArg (torusBlockIndex L (towerSize L N m))
        (towerIndex_levelEmbed K ⟨m + 1, Nat.lt_succ_of_le hm⟩ w).symm
    exact hu _ (hΩ.antitone_le (i := 1) (j := K - m) (by omega) (by omega)
      (hΩ.mem_of_towerIndex_eq (i := m) (j := K - m) (by omega) le_rfl (by omega) hxy hy))
  have hcx : torusBlockIndex L (towerSize L N m)
      (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) ∈
        domainCoarseSites Ω m := by
    rw [torusBlockIndex_torusBlockCenter]
    exact hx
  refine (congrArg (fun W : LevelField ι n L N (m + 1) ↦ NormedSpace.IsExpBarycenter r
    (fun Γ : contourFamily (torusBlockOffset L (towerSize L N m) x) ↦
      ((relativeContourVariable (L := L) (N := towerSize L N m) (finestAverage L N (m + 1) U₀) W
        x Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1) e).mpr ?_
  exact isExpBarycenter_relativeContourVariable_gaugeTransform_of_eq_one hr _
    (u ∘ towerLift L N K (m + 1)) x (hlift x hx) (hlift _ hcx)

/-- Two elements of `SU(2)` are within `2` of each other in the operator norm. -/
theorem norm_coe_sub_coe_le_two (a b : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ‖(a : Matrix (Fin 2) (Fin 2) ℂ) - b‖ ≤ 2 :=
  CStarRing.norm_sub_coe_unitary_le_two (Matrix.specialUnitaryGroup.toUnitary a)
    (Matrix.specialUnitaryGroup.toUnitary b)

end LatticeGauge.LargeField
