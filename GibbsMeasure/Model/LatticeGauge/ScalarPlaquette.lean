/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessSelfAdjoint
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainAction
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.NestedMinimum

/-!
# Scalar holonomy in special unitary lattice fields

The double-contour correction vanishes on scalar loops. The Wilson action is
stationary at any field whose plaquettes in the action are scalar, even when
their holonomies differ from the identity.
-/

@[expose] public section

open Matrix Matrix.specialUnitaryGroup Complex Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At a scalar matrix the entire complex trace is stationary along SU curves. -/
theorem hasDerivAt_trace_of_scalar {γ : ℝ → specialUnitaryGroup n ℂ}
    (hd : DifferentiableAt ℝ (fun t ↦ (γ t : Matrix n n ℂ)) 0)
    {z : ℂ} (hz : (γ 0 : Matrix n n ℂ) = z • 1) :
    HasDerivAt (fun t ↦ (γ t : Matrix n n ℂ).trace) 0 0 := by
  let T := LinearMap.toContinuousLinearMap ((traceLinearMap n ℂ ℂ).restrictScalars ℝ)
  have h := hd.hasDerivAt
  obtain ⟨X, hX⟩ := exists_eq_I_smul_mul_of_hasDerivAt h
  have ht := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  rw [hX, hz, Matrix.mul_smul, Matrix.mul_one] at ht
  have he : T (z • I • (X : Matrix n n ℂ)) = 0 := by
    change (z • I • (X : Matrix n n ℂ)).trace = 0
    rw [trace_smul, trace_smul, X.2.2, smul_zero, smul_zero]
  rw [he] at ht
  exact ht

end Matrix.specialUnitaryGroup

namespace LatticeGauge

variable {ι n : Type*} [Fintype n] [DecidableEq n]

local notation "SU" => specialUnitaryGroup n ℂ
local notation "A" => Matrix n n ℂ

/-- Scalar link transports give scalar transport along any signed path. -/
theorem exists_smul_one_pathHolonomy {X G : Type*} [AddGroup X] [Group G]
    {B : Type*} [CStarAlgebra B] (ρ : G →* unitary B) (e : ι → X)
    {U : LatticeLink X ι → G} (h : ∀ l, ∃ z : ℂ, (ρ (U l) : B) = z • 1)
    (x : X) (w : List (ι × Bool)) :
    ∃ z : ℂ, (ρ (pathHolonomy e U x w) : B) = z • 1 := by
  induction w generalizing x with
  | nil => exact ⟨1, by simp⟩
  | cons s w ih =>
    obtain ⟨b, hb⟩ := ih (stepTarget e x s)
    have hs : ∃ a : ℂ, (ρ (stepTransport e U x s) : B) = a • 1 := by
      unfold stepTransport
      split
      · exact h _
      · obtain ⟨a, ha⟩ := h ⟨x - e s.1, s.1⟩
        exact ⟨star a, by rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star, ha,
          star_smul, star_one]⟩
    obtain ⟨a, ha⟩ := hs
    exact ⟨a * b, by rw [pathHolonomy_cons, map_mul, Submonoid.coe_mul, ha, hb,
      smul_mul_assoc, one_mul, smul_smul]⟩

variable [Fintype ι] [LinearOrder ι] {L N : ℕ}

/-- On scalar fields the special unitary block average is straight transport.
The computation holds even at the branch cut of the logarithm. -/
theorem torusSpecialUnitaryBlockAverageMap_of_scalar
    {U : LatticeLink (ι → ZMod (L * N)) ι → SU}
    (h : ∀ l, ∃ z : ℂ, (U l : A) = z • 1) (c : LatticeLink (ι → ZMod N) ι) :
    torusSpecialUnitaryBlockAverageMap L N U c =
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
        (List.replicate L (c.dir, true)) := by
  let Y := torusSpecialUnitaryBlockGenerator L N U c
  have hs (x : ι → ZMod (L * N)) (w : List (ι × Bool)) :
      ∃ z : ℂ, ((pathHolonomy (Pi.single · 1) (toUnitaryField U) x w : unitary A) : A) = z • 1 := by
    rw [pathHolonomy_toUnitaryField]
    exact exists_smul_one_pathHolonomy (B := A) toUnitary (Pi.single · 1)
      (U := U) h x w
  have hY : tracelessPart n Y = 0 := by
    rw [← selfAdjointPartL_coe Y]
    unfold Y
    rw [coe_torusSpecialUnitaryBlockGenerator, blockAverageGenerator]
    simp only [map_sum, map_smul]
    refine sum_eq_zero fun m _ ↦ ?_
    refine smul_eq_zero_of_right _ (sum_eq_zero fun Γ _ ↦ ?_)
    refine smul_eq_zero_of_right _ (sum_eq_zero fun Γ' _ ↦ ?_)
    apply smul_eq_zero_of_right
    obtain ⟨z, hz⟩ := hs (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ')
    rw [hz, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one,
      smul_smul, ← neg_smul, tracelessPart_selfAdjointPartL_smul_one]
  have he : expTracelessPart Y = 1 := by
    apply Subtype.ext
    rw [coe_expTracelessPart, hY, Submodule.coe_zero, smul_zero, NormedSpace.exp_zero]
    rfl
  rw [torusSpecialUnitaryBlockAverageMap, show torusSpecialUnitaryBlockGenerator L N U c = Y
    from rfl, he, one_mul]

namespace LargeField

variable [NeZero L] [NeZero N] {K : ℕ}
local notation "X" => ι → ZMod (towerSize L N K)

/-- Scalar plaquettes suffice for stationarity with arbitrary constraints and domain. -/
theorem isCriticalConfiguration_domainWilsonAction_of_scalar {D : Type*}
    {M : LevelField ι n L N K → D} {R : Set (LevelField ι n L N K)}
    {U : LevelField ι n L N K} {Y : Set (X)} (hR : U ∈ R)
    (h : ∀ p : LatticePlaquette (X) ι, p.corners (Pi.single · 1) ⊆ Y →
      ∃ z : ℂ, ((plaquetteHolonomy (Pi.single · 1) U p : SU) : A) = z • 1) :
    IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : A))
      (domainWilsonAction Y) M R (M U) U := by
  classical
  refine ⟨hR, rfl, fun γ hγ _ hd ↦ ?_⟩
  have hf (l : LatticeLink (X) ι) :
      DifferentiableAt ℝ (fun t ↦ (γ t l : A)) 0 := differentiableAt_pi.mp hd l
  have hi (l : LatticeLink (X) ι) :
      DifferentiableAt ℝ (fun t ↦ ((γ t l)⁻¹ : SU).val) 0 :=
    (starL' ℝ : A ≃L[ℝ] A).differentiableAt.comp _ (hf l)
  unfold domainWilsonAction
  have he (p : LatticePlaquette (X) ι) :
      HasDerivAt (fun t ↦ if p.corners (Pi.single · 1) ⊆ Y then
        normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1)
          (toUnitaryLevelField (γ t)) p) else 0) 0 0 := by
    split_ifs with hp
    · obtain ⟨z, hz⟩ := h p hp
      let g := fun t ↦ plaquetteHolonomy (Pi.single · 1) (γ t) p
      have hg : DifferentiableAt ℝ (fun t ↦ (g t : A)) 0 :=
        (((hf _).mul (hf _)).mul (hi _)).mul (hi _)
      have ht := hasDerivAt_trace_of_scalar (γ := g) hg (z := z) (by rwa [show g 0 =
        plaquetteHolonomy (Pi.single · 1) U p by unfold g; rw [hγ]])
      have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (ht.const_mul (Fintype.card n : ℂ)⁻¹)
      simp only [normalizedWilsonEnergy, plaquetteHolonomy_toUnitaryLevelField, coe_toUnitary]
      simpa only [mul_zero, map_zero, neg_zero, Function.comp_def, g, reCLM_apply] using!
        hr.const_sub (1 : ℝ)
    · exact hasDerivAt_const _ _
  simpa only [sum_const_zero] using HasDerivAt.fun_sum (u := univ)
    (A' := fun _ ↦ (0 : ℝ)) (fun p _ ↦ he p)

end LargeField
end LatticeGauge
