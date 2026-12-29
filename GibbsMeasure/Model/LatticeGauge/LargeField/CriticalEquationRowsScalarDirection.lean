/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracialFunctional
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryImTrace
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerActionGradientWitness

/-!
# The linear term of (111) has a scalar part at special unitary backgrounds, `n ≥ 3`

T. Bałaban, CMP 102 (1985), 277, (80), (111): `J = 𝒜′(0)`. The rows chain
(`exists_isSelfAdjoint_linearizingMap_sub_regime_lift_of_rows`) varies the links in all
Hermitian directions, `1` included. At an `SU(n)` one-link field, `n ≥ 3`, in the class (14) at
any `α > 0`, `J (δ_l 1) = 2 (d - 1) τ (ℑ u) ≠ 0`, so `J ∘ Π ≠ J` for the traceless projection
`Π` and the symmetry argument of `exists_star_solution_and_isSelfAdjoint_of_rows` has no
traceless analogue. For `n = 2` see `fderiv_wilsonActionC_algebraMap`.

## Main results

* `exists_mulSingle_specialUnitary_fderiv_algebraMap_ne_zero`;
* `exists_specialUnitary_mem_domainRegularSet_fderiv_algebraMap_ne_zero`.
-/

@[expose] public section

open Finset ComplexStarModule
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **At an `SU(n)` one-link field `J` has a scalar part**: for three colours, a cyclic `τ` with
`τ 1 ≠ 0`, `N ≥ 2` and `η > 0` there is `u ∈ SU(n)` whose one-link field on `⟨0, μ₀⟩` has every
plaquette within `η` of `1` and `𝒜′(0) (δ_{⟨0, μ₀⟩} 1) ≠ 0`. -/
theorem exists_mulSingle_specialUnitary_fderiv_algebraMap_ne_zero {n : Type*} [Fintype n]
    [DecidableEq n] {i j k : n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (τ : _root_.Matrix n n ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x)) (hτ : τ 1 ≠ 0)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) {μ₀ ν₀ : ι} (hμν : μ₀ ≠ ν₀) {η : ℝ} (hη : 0 < η) :
    ∃ u : unitary (_root_.Matrix n n ℂ),
      (u : _root_.Matrix n n ℂ) ∈ _root_.Matrix.specialUnitaryGroup n ℂ ∧
      (∀ p : LatticePlaquette (ι → ZMod N) ι, ‖((plaquetteHolonomy (Pi.single · 1)
        (Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod N) ι) u) p :
          unitary (_root_.Matrix n n ℂ)) : _root_.Matrix n n ℂ) - 1‖ ≤ η) ∧
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : _root_.Matrix n n ℂ →L[ℂ] ℂ) (fun _ ↦ 1)
          (Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod N) ι) u)) 0
        (Pi.single (⟨0, μ₀⟩ : LatticeLink (ι → ZMod N) ι) (1 : _root_.Matrix n n ℂ) :
          LatticeLink (ι → ZMod N) ι → _root_.Matrix n n ℂ) ≠ 0 := by
  have : Nonempty n := ⟨i⟩
  have hne1 : (1 : ZMod N) ≠ 0 := by
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero
  have he (ν : ι) : (Pi.single ν (1 : ZMod N) : ι → ZMod N) ≠ 0 := fun h ↦ hne1 (by
    have h' := congrFun h ν
    rwa [Pi.single_eq_same, Pi.zero_apply] at h')
  have hd2 : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨μ₀, ν₀, hμν⟩
  have hc0 : 2 * ((Fintype.card ι : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd2
    have : 0 < 2 * ((Fintype.card ι : ℝ) - 1) := by linarith
    exact this.ne'
  obtain ⟨v, hv1, hvim⟩ := _root_.Matrix.specialUnitaryGroup.exists_norm_sub_one_le_and_im_trace_pos
    hij hik hjk (η := η / 4) (by positivity)
  let u : unitary (_root_.Matrix n n ℂ) :=
    ⟨v, (_root_.Matrix.mem_specialUnitaryGroup_iff.1 v.2).1⟩
  have hlink (l : LatticeLink (ι → ZMod N) ι) :
      ‖(((Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod N) ι) u :
        LatticeLink (ι → ZMod N) ι → unitary (_root_.Matrix n n ℂ)) l :
          unitary (_root_.Matrix n n ℂ)) : _root_.Matrix n n ℂ) - 1‖ ≤ η / 4 := by
    by_cases h : l = ⟨0, μ₀⟩
    · rw [h, Pi.mulSingle_eq_same]
      exact hv1
    · rw [Pi.mulSingle_eq_of_ne h, OneMemClass.coe_one, sub_self, norm_zero]
      positivity
  refine ⟨u, v.2, fun p ↦ (norm_plaquetteHolonomy_sub_one_le_four_mul _ _ hlink p).trans
    (by linarith), ?_⟩
  -- the value at `1` of the diagonal unit is not `0`, since `τ 1 = n τ (E_ii)`
  have hE : (PositiveContinuousLinearMap.ofClass τ : _root_.Matrix n n ℂ →L[ℂ] ℂ)
      (_root_.Matrix.single i i 1) ≠ 0 := by
    intro hE0
    have h1 := _root_.Matrix.apply_eq_trace_mul_of_mul_comm
      (PositiveContinuousLinearMap.ofClass τ : _root_.Matrix n n ℂ →L[ℂ] ℂ).toLinearMap
      (fun x y ↦ htr x y) i 1
    rw [ContinuousLinearMap.coe_coe, hE0, mul_zero] at h1
    exact hτ h1
  have hT := _root_.Matrix.apply_eq_trace_mul_of_mul_comm
    (PositiveContinuousLinearMap.ofClass τ : _root_.Matrix n n ℂ →L[ℂ] ℂ).toLinearMap
    (fun x y ↦ htr x y) i (ℑ (u : _root_.Matrix n n ℂ) : _root_.Matrix n n ℂ)
  rw [ContinuousLinearMap.coe_coe, _root_.Matrix.trace_imaginaryPart] at hT
  intro h0
  have hcur' : current (Pi.single · 1) (ContinuousLinearMap.id ℂ (_root_.Matrix n n ℂ)) 1
      ((MonoidHom.smulOneHom : unitary (_root_.Matrix n n ℂ) →* _root_.Matrix n n ℂ).toHomUnits ∘
        Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod N) ι) u) =
      current (Pi.single · 1) (ContinuousLinearMap.id ℂ (_root_.Matrix n n ℂ)) 1
        (Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod N) ι) u) :=
    current_map (ContinuousLinearMap.id ℂ _) 1 _ (fun g ↦ by simp [Units.smul_def]) _
  have hsum (c : LatticeLink (ι → ZMod N) ι → _root_.Matrix n n ℂ) :
      ∑ l, (PositiveContinuousLinearMap.ofClass τ : _root_.Matrix n n ℂ →L[ℂ] ℂ)
        ((Pi.single (⟨0, μ₀⟩ : LatticeLink (ι → ZMod N) ι) (1 : _root_.Matrix n n ℂ) :
          LatticeLink (ι → ZMod N) ι → _root_.Matrix n n ℂ) l * c l) =
      (PositiveContinuousLinearMap.ofClass τ : _root_.Matrix n n ℂ →L[ℂ] ℂ) (c ⟨0, μ₀⟩) := by
    refine (Finset.sum_eq_single ⟨0, μ₀⟩ (fun l _ hl ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    · rw [Pi.single_eq_of_ne hl, zero_mul, map_zero]
    · rw [Pi.single_eq_same, one_mul]
  have hJ := fderiv_weightedWilsonActionC_zero_apply_eq_current (Pi.single · 1)
    (PositiveContinuousLinearMap.ofClass τ : _root_.Matrix n n ℂ →L[ℂ] ℂ) (fun x y ↦ htr x y)
    (ContinuousLinearMap.id ℂ (_root_.Matrix n n ℂ)) one_ne_zero
    (Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod N) ι) u)
    (Pi.single (⟨0, μ₀⟩ : LatticeLink (ι → ZMod N) ι) (1 : _root_.Matrix n n ℂ) :
      LatticeLink (ι → ZMod N) ι → _root_.Matrix n n ℂ) (fun _ _ ↦ rfl)
  rw [h0, hcur', Complex.ofReal_one, one_pow, one_mul, hsum,
    current_mulSingle_self _ (ContinuousLinearMap.id ℂ _) 1 (fun ν _ ↦ he ν) u, one_pow, div_one,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.map_smul_of_tower, hT] at hJ
  exact smul_ne_zero hc0 (mul_ne_zero (Complex.ofReal_ne_zero.2 hvim.ne') hE) hJ.symm

/-- **The scalar part of `J` in the class (14)**: for every `α > 0` there is an `SU(n)`-valued
field in the class (14) at `α` on the torus (the class that
`exists_isSelfAdjoint_linearizingMap_sub_regime_lift_of_rows` assumes) with
`𝒜′(0) (δ_{⟨0, μ₀⟩} 1) ≠ 0`. -/
theorem exists_specialUnitary_mem_domainRegularSet_fderiv_algebraMap_ne_zero {n : Type*}
    [Fintype n] [DecidableEq n] {i j k : n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (τ : _root_.Matrix n n ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x)) (hτ : τ 1 ≠ 0)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) {μ₀ ν₀ : ι} (hμν : μ₀ ≠ ν₀) (L K : ℕ) [NeZero L]
    (Ω : ℕ → Finset (ι → ZMod N)) {α : ℝ} (hα : 0 < α) :
    ∃ W : LatticeLink (ι → ZMod N) ι → unitary (_root_.Matrix n n ℂ),
      (∀ l, (W l : _root_.Matrix n n ℂ) ∈ _root_.Matrix.specialUnitaryGroup n ℂ) ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ ∧
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : _root_.Matrix n n ℂ →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
        (Pi.single (⟨0, μ₀⟩ : LatticeLink (ι → ZMod N) ι) (1 : _root_.Matrix n n ℂ) :
          LatticeLink (ι → ZMod N) ι → _root_.Matrix n n ℂ) ≠ 0 := by
  have : Nonempty ι := ⟨μ₀⟩
  have hη : 0 < α * levelSpacing L K ^ 3 / (4 * Fintype.card ι) :=
    div_pos (mul_pos hα (pow_pos (levelSpacing_pos (NeZero.pos L) K) 3))
      (mul_pos four_pos (Nat.cast_pos.2 Fintype.card_pos))
  obtain ⟨u, hu, hplaq, hJ⟩ := exists_mulSingle_specialUnitary_fderiv_algebraMap_ne_zero hij hik
    hjk τ htr hτ hN hμν hη
  refine ⟨Pi.mulSingle ⟨0, μ₀⟩ u, fun l ↦ ?_,
    mem_domainRegularSet_of_norm_plaquetteHolonomy_sub_one_le hα Ω _ hplaq, hJ⟩
  by_cases h : l = ⟨0, μ₀⟩
  · rw [h, Pi.mulSingle_eq_same]
    exact hu
  · rw [Pi.mulSingle_eq_of_ne h, OneMemClass.coe_one]
    exact one_mem _

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_mulSingle_specialUnitary_fderiv_algebraMap_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_mulSingle_specialUnitary_fderiv_algebraMap_ne_zero

/-- info:
'LatticeGauge.Multiscale.exists_specialUnitary_mem_domainRegularSet_fderiv_algebraMap_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_specialUnitary_mem_domainRegularSet_fderiv_algebraMap_ne_zero
