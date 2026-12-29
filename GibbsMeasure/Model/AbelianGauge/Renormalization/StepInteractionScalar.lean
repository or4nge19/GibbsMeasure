/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.HolomorphicActivity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffRestrict
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The scalar part of the evaluated interaction

The scalar part `V₀ = ∑_X 𝓔_{00}(X; 𝒜, C)` of the evaluated interaction `I_k^x[m, 𝓔]` of
QED3.tex 31a47c5 eq:rg-step-interaction-action (l.10634–10642), and its bound by the activity norm
eq:rg-activity-norm (l.8616–8621):

* `AbelianGauge.algebraMapInv_chamberStepInteraction`: the scalar part of the evaluated
  interaction is the sum over the polymers of the scalar parts of the activities (the
  substitution of the legs keeps the scalar part; the mass pairing has degree two);
* `AbelianGauge.Extraction.norm_algebraMapInv_extendFamily_le`: the scalar part of the extension
  by zero of a member `𝓔` of the analytic local activity space is at most `‖𝓔‖ e^{-κ d(X)}` at
  every connection pair.

## References

* QED3.tex 31a47c5: l.8616–8621, l.10634–10642.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open Extraction

/-- **The scalar part of the evaluated interaction is the sum of the scalar parts of the
activities** (QED3.tex 31a47c5 eq:rg-step-interaction-action l.10634–10642): for the level-`k`
step data, `V₀(I_k^x[m, 𝓔](𝒜, C)) = ∑_{X ∈ Pol} V₀(𝓔(X; 𝒜, C))`. The substitution of the legs by
the field maps and the Hölder quotients keeps the scalar part (`algebraMapInv_map`), and the mass
pairing `-m ⟨ψ̄, ψ⟩` has no scalar part. No hypothesis. -/
theorem algebraMapInv_chamberStepInteraction (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]
    {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝒜 C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    algebraMapInv (chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 𝒜 C) =
      ∑ X ∈ Pol, algebraMapInv (𝓔 X (𝒜, C)) := by
  simp only [chamberStepInteraction, AffineSignedPerm.stepInteraction, algebraMapInv_map,
    map_add, map_neg, map_smul, map_sum, Extraction.diagBilin, map_mul, Extraction.gen,
    algebraMapInv_ι, mul_zero, smul_zero, sum_const_zero, neg_zero, zero_add]

namespace Extraction

/-- **The scalar part of an extended activity is controlled by the activity norm**
(QED3.tex 31a47c5 eq:rg-activity-norm l.8616–8621): for a member `𝓔` of the analytic local
activity space on `dom` (positive generator weights), every polymer `X` and every connection
pair `ζ`, `|V₀(𝓔(X; ζ))| ≤ ‖𝓔‖ e^{-κ d(X)}` for the extension by zero (`0` off `dom`).
Corollary of `norm_repr_le_of_activityNorm_le` at the empty monomial. The positivity of the
weights holds at the chamber weights (`fact_activityLegWeight_pos`). -/
theorem norm_algebraMapInv_extendFamily_le {C D G : Type*} [Fintype G] [LinearOrder G]
    [NormedAddCommGroup D] [NormedSpace ℂ D] {w : G → NNReal} {κ : ℝ} {d : Finset C → ℝ}
    {dom : Set D} {legs : Finset C → Set G} {rd : Finset C → dom → dom → Prop}
    [Fact (∀ g, 0 < w g)] (E : holomorphicActivitySpace w κ d dom legs rd) (X : Finset C)
    (ζ : D) :
    ‖algebraMapInv (extendFamily dom (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) X ζ)‖ ≤
      ‖E‖ * Real.exp (-κ * d X) := by
  by_cases h : ζ ∈ dom
  · rw [extendFamily_apply_of_mem _ h, ← repr_empty_eq_algebraMapInv (Pi.basisFun ℂ G),
      norm_holomorphicActivitySpace]
    have h1 := norm_repr_le_of_activityNorm_le (w := fun g ↦ (w g : ℝ))
      (fun g ↦ NNReal.coe_pos.2 ((Fact.out : ∀ g, 0 < w g) g)) ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal (activityNorm_lt_top E).ne).ge X (Set.mem_univ (⟨ζ, h⟩ : dom)) ∅
    rwa [prod_empty, div_one] at h1
  · rw [extendFamily_apply_of_notMem _ h, map_zero, norm_zero]
    exact mul_nonneg (norm_nonneg E) (Real.exp_pos _).le

/-- info:
'AbelianGauge.Extraction.norm_algebraMapInv_extendFamily_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_algebraMapInv_extendFamily_le

end Extraction

/-- info:
'AbelianGauge.algebraMapInv_chamberStepInteraction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms algebraMapInv_chamberStepInteraction

end AbelianGauge
