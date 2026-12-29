/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnLift
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeWitnessCurved

/-!
# A joint witness of the special unitary lift over bound unitary fields
-/

@[expose] public section

open Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- **Joint witness of the premises of `exists_specialUnitary_normalizerReturnGauge_of_close`** at
`W = U₀` (said first: then `ε₁ = ε₂ = 0` and the return is trivial), `U₀ ≠ 1` a pure gauge, for
every contour choice, domain sequence and depth. The proof applies the theorem.
Exercises: (i) premise satisfiability only; `U₀ ≠ 1`, but `U₀` is flat and `W = U₀`. -/
theorem exists_ne_one_specialUnitary_normalizerReturnGauge_self [Nonempty ι] {a a' : n}
    (haa : a ≠ a') (hL : 2 ≤ L) (hN : 2 ≤ N) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (hF : IsContourChoice F) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) {M : ℕ} {ϱ : ℝ}
    (hΩ : IsDomainSequence L N K M ϱ Ω) :
    ∃ (U₀ : LevelField ι n L N K)
      (V₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)),
      toUnitaryLevelField U₀ = V₀ ∧ U₀ ≠ 1 ∧
      ∃ v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
        (Matrix.specialUnitaryGroup.toUnitary ∘ v) = normalizerReturnGauge F V₀ Ω V₀ ∧
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
          levelGaugeN (Matrix n n ℂ) L N K (Matrix.specialUnitaryGroup.toUnitary ∘ v) i z *
            towerNewNormalizer F V₀ V₀ i z = 1) ∧
        (∀ x ∉ Ω 0, v x = 1) ∧
        ∀ R : Set (ι → ZMod (towerSize L N K)),
          LargeField.domainWilsonAction R
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v U₀) =
            LargeField.domainWilsonAction R U₀ := by
  obtain ⟨U₀, hne, hloop⟩ :=
    exists_ne_one_forall_norm_pathHolonomy_levelFieldN_sub_one_lt (ι := ι) (L := L) (K := K)
      haa hN
  obtain ⟨_C, _hC, ρ, hρ, harg, _⟩ :=
    exists_levelLogCN_levelHypothesis (ι := ι) (Matrix n n ℂ) hL
  have hn : (0 : ℝ) < 2 / Fintype.card n :=
    div_pos two_pos (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩))
  refine ⟨U₀, _, rfl, hne, exists_specialUnitary_normalizerReturnGauge_of_close F hF U₀ U₀ rfl
    rfl Ω hΩ harg le_rfl le_rfl (by rw [mul_zero]; exact lt_min hρ hn)
    (fun _ _ j _ hjK c _ _ ↦ ⟨fun _ _ ↦ ?_, fun t ht ↦ ?_⟩) (fun _ _ _ _ _ _ _ _ _ _ ↦ ?_)⟩
  · simp only [towerNewAverage_self, sub_self, norm_zero, le_refl]
  · simp only [mul_zero, add_zero]
    exact hloop j hjK c t ht
  · simp only [towerNewAverage_self, sub_self, norm_zero, le_refl]

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_ne_one_specialUnitary_normalizerReturnGauge_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_ne_one_specialUnitary_normalizerReturnGauge_self
