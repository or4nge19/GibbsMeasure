/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnLiftClass
public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialEstimateDomainWitness
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli

/-!
# Witness of the special unitary lift of the normalizer return at the class

A curved `SU(2)` class member `U₀` and `W = e^{iY} U₀` with a traceless twist, `W ≠ U₀`, meet every
premise of `exists_specialUnitary_normalizerReturnGauge_of_mem_domainRegularSet` together.
-/

@[expose] public section

open Finset
open scoped Real Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- **Joint witness of the special unitary lift at the class** on the `SU(2)` tower `d = L = 2`,
`K = 1`, `Ω_j` the torus: for the constants of
`exists_specialUnitary_normalizerReturnGauge_of_mem_domainRegularSet`, on every torus `N ≥ ν`, a
curved class member `U₀` at a threshold `α ≤ α₁` and `W = e^{iY} U₀`, `Y` a constant multiple of
`σ³` (traceless, `W ∈ SU(2)`), meet all its premises together; the last conjunct applies it.
Exercises: (i) premise satisfiability; (iii) `U₀` has a plaquette `≠ 1` and `W ≠ U₀`. Not shown: a
non-trivial normaliser. Regime-dependent: `α ≤ α₁`, `θ ≤ θ₀`, `N ≥ ν`; the separation holds at
every `ϱ` here (no site lies outside `Ω_j`). -/
theorem exists_curved_specialUnitary_normalizerReturnGauge :
    ∃ ν : ℕ, ∀ (N : ℕ) [NeZero N], ν ≤ N →
      ∃ (α θ : ℝ) (U₀ W : LevelField (Fin 2) (Fin 2) 2 N 1)
        (V₀ V : LatticeLink (Fin 2 → ZMod (towerSize 2 N 1)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ))
        (Y : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 N 1),
        0 < α ∧ 0 < θ ∧ toUnitaryLevelField U₀ = V₀ ∧ toUnitaryLevelField W = V ∧
        V₀ ∈ domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α) (fun _ ↦ 1)
          (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 N 1)))) 1 Set.univ ∧
        plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧ W ≠ U₀ ∧
        V = twistField V₀ Y ∧
        (∀ b, ‖(Y b : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ θ * levelSpacing 2
          (linkLayer (Pi.single · 1) 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 N 1))))
            b)) ∧
        ∃ v : (Fin 2 → ZMod (towerSize 2 N 1)) → Matrix.specialUnitaryGroup (Fin 2) ℂ,
          (Matrix.specialUnitaryGroup.toUnitary ∘ v) = normalizerReturnGauge contourFamily V₀
            (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 N 1)))) V ∧
          ∀ R : Set (Fin 2 → ZMod (towerSize 2 N 1)),
            LargeField.domainWilsonAction R
                (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W) =
              LargeField.domainWilsonAction R W := by
  obtain ⟨ν, α₁, hα₁, θ₀, hθ₀, HL⟩ :=
    exists_specialUnitary_normalizerReturnGauge_of_mem_domainRegularSet (ι := Fin 2)
      (n := Fin 2) (L := 2) le_rfl
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1
    (NormedSpace.localLog_spec ℂ (Matrix (Fin 2) (Fin 2) ℂ)).2.2.2.1
  refine ⟨ν, fun N _ hN ↦ ?_⟩
  obtain ⟨α, s, hα0, hCα, -, -, hs0, hs1, hsin, hsα⟩ :=
    exists_pos_witness_constants (1 / α₁) 1 (by positivity) one_pos
  have hαα₁ : α ≤ α₁ := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hα₁] at hCα
    linarith only [hCα, hα₁]
  have hΩ : ∀ ϱ : ℝ, IsDomainSequence 2 N 1 1 ϱ
      (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 N 1)))) := fun _ ↦
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have hls : (α : ℝ) * levelSpacing 2 1 ^ 2 = α / 4 := by
    simp only [levelSpacing]
    push_cast
    ring
  have hU₀ := toUnitaryLevelField_pauliChar_mem_domainRegularSet (L := 2) (N := N) (K := 1)
    (by norm_num) hs0 hs1 hα0.le (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 N 1)))) 1
    Set.univ (by rw [hls]; exact hsα)
  -- the traceless twist
  obtain ⟨H, hH⟩ : ∃ H : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      (H : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.pauli 2 :=
    ⟨⟨Matrix.pauli 2, Matrix.isHermitian_pauli 2⟩, rfl⟩
  have hH1 : (H : Matrix (Fin 2) (Fin 2) ℂ) * H = 1 := by rw [hH]; exact Matrix.pauli_mul_self 2
  have hHn : 0 < ‖(H : Matrix (Fin 2) (Fin 2) ℂ)‖ := norm_pos_iff.2 fun h ↦ by
    rw [h, zero_mul] at hH1
    exact zero_ne_one hH1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (θ₀ / 4) (ρ₁ / 2) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact lt_min (by positivity) (by positivity)
  obtain ⟨Y, hY⟩ : ∃ Y : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 N 1,
      Y = fun _ ↦ (t / ‖(H : Matrix (Fin 2) (Fin 2) ℂ)‖) • H := ⟨_, rfl⟩
  have hYn : ∀ b, ‖(Y b : Matrix (Fin 2) (Fin 2) ℂ)‖ = t := fun b ↦ by
    rw [hY]
    change ‖(((t / ‖(H : Matrix (Fin 2) (Fin 2) ℂ)‖) • H :
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)‖ = t
    rw [selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg (div_pos ht0 hHn).le,
      div_mul_cancel₀ _ hHn.ne']
  have htr : ∀ b, (Y b : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := fun b ↦ by
    rw [hY]
    change ((((t / ‖(H : Matrix (Fin 2) (Fin 2) ℂ)‖) • H :
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0
    rw [selfAdjoint.val_smul, Matrix.trace_smul, hH, Matrix.trace_pauli, smul_zero]
  -- the fields
  obtain ⟨U₀, hU₀def⟩ : ∃ U₀ : LevelField (Fin 2) (Fin 2) 2 N 1,
      U₀ = fun l ↦ if l.dir = 0 then Matrix.pauliChar 0 s else Matrix.pauliChar 1 s := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : LevelField (Fin 2) (Fin 2) 2 N 1,
      W = fun l ↦ Matrix.specialUnitaryGroup.expTracelessPart (Y l) * U₀ l := ⟨_, rfl⟩
  have hV : toUnitaryLevelField W = twistField (toUnitaryLevelField U₀) Y := by
    funext l
    rw [hW]
    change Matrix.specialUnitaryGroup.toUnitary
        (Matrix.specialUnitaryGroup.expTracelessPart (Y l) * U₀ l) =
      selfAdjoint.expUnitary (Y l) * Matrix.specialUnitaryGroup.toUnitary (U₀ l)
    rw [map_mul, Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero (htr l)]
  have hWU : W ≠ U₀ := by
    intro h
    have h1 : Matrix.specialUnitaryGroup.expTracelessPart (Y ⟨0, 0⟩) * U₀ ⟨0, 0⟩ = U₀ ⟨0, 0⟩ := by
      have := congrFun h ⟨0, 0⟩
      rw [hW] at this
      exact this
    have h2 := mul_right_cancel (h1.trans (one_mul _).symm)
    have h3 : selfAdjoint.expUnitary (Y ⟨0, 0⟩) = 1 := by
      rw [← Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero (htr _), h2,
        map_one]
    have h4 : NormedSpace.exp (Complex.I • (Y ⟨0, 0⟩ : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      rw [← selfAdjoint.expUnitary_coe, h3, OneMemClass.coe_one]
    have h5 : ‖Complex.I • (Y ⟨0, 0⟩ : Matrix (Fin 2) (Fin 2) ℂ)‖ < ρ₁ := by
      rw [norm_smul, Complex.norm_I, one_mul, hYn]
      have := min_le_right (θ₀ / 4) (ρ₁ / 2)
      rw [← ht] at this
      linarith only [this, hρ₁]
    have h6 := hlog _ (by rwa [Metric.mem_ball, dist_zero_right])
    rw [h4, (NormedSpace.localLog_spec ℂ (Matrix (Fin 2) (Fin 2) ℂ)).2.1] at h6
    have h7 : (Y ⟨0, 0⟩ : Matrix (Fin 2) (Fin 2) ℂ) = 0 :=
      (smul_eq_zero.1 h6.symm).resolve_left Complex.I_ne_zero
    have h8 := hYn ⟨0, 0⟩
    rw [h7, norm_zero] at h8
    linarith only [h8, ht0]
  have hYb : ∀ b, ‖(Y b : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ θ₀ * levelSpacing 2
      (linkLayer (Pi.single · 1) 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 N 1))))
        b) := fun b ↦ by
    rw [hYn]
    have h1 : levelSpacing 2 1 ≤ levelSpacing 2 (linkLayer (Pi.single · 1) 1
        (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 N 1)))) b) :=
      levelSpacing_anti (by norm_num) (linkLayer_le _ _ _ b)
    have h2 : levelSpacing 2 1 = 1 / 2 := by simp only [levelSpacing]; norm_num
    have h3 := mul_le_mul_of_nonneg_left h1 hθ₀.le
    have h4 : t ≤ θ₀ / 4 := by rw [ht]; exact min_le_left _ _
    rw [h2] at h3
    linarith only [h3, h4, hθ₀]
  have hmain := HL N 1 hN (hΩ _) rfl le_rfl hα0.le hαα₁ (Set.subset_univ _) U₀ W
    (V₀ := toUnitaryLevelField U₀) rfl hV (by rw [hU₀def]; exact hU₀) θ₀ hθ₀.le le_rfl Y rfl hYb
  refine ⟨α, θ₀, U₀, W, _, _, Y, hα0, hθ₀, rfl, hV, by rw [hU₀def]; exact hU₀,
    by rw [hU₀def]; exact plaquetteHolonomy_pauliChar_ne_one _ hsin 0, hWU, rfl, hYb, ?_⟩
  obtain ⟨v, hv1, -, -, hv4⟩ := hmain
  exact ⟨v, hv1, hv4⟩

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_curved_specialUnitary_normalizerReturnGauge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_curved_specialUnitary_normalizerReturnGauge
