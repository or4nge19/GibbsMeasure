/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataNormaliser

/-!
# Branch satisfiability for the mixed-data normalizer bridge

The identity field supplies all branches at every depth. The relative contour,
new-average and corrected-data branch conditions are regime-dependent at other fields.
-/

@[expose] public section

open Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- Exercises: (i) the logarithm branches and loop hypotheses of both mixed-data forms,
at arbitrary depth and domains. `hrel`, `hnew` and `hdata` are regime-dependent; the
identity witness satisfies all three for every positive tolerance. -/
theorem mixedDataNormalizer_identity_hypotheses
    {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
    {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    ∃ r > 0, ∃ s > 0,
      (∀ u : unitary (Matrix n n ℂ), ‖(u : Matrix n n ℂ) - 1‖ < r →
        localLog ℂ (Matrix n n ℂ) u = I • (Unitary.argSelfAdjoint u : Matrix n n ℂ)) ∧
      (∀ a : Matrix n n ℂ, ‖a - 1‖ < s → exp (localLog ℂ (Matrix n n ℂ) a) = a) ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
        levelGaugeN (Matrix n n ℂ) L N K 1 i z *
          towerNewNormalizer (K := K) F 1 1 i z = 1) ∧
      (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) z,
        (z = b.1.site ∨ z = b.1.target (Pi.single · 1)) → (i : ℕ) = K →
        z ∉ levelSites L N K Ω i → levelGaugeN (Matrix n n ℂ) L N K 1 i z = 1) ∧
      (∀ j < K, ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
        ∀ t ∈ loopIndex L,
          ‖((pathHolonomy (Pi.single · 1)
              (levelFieldN (Matrix n n ℂ) L N K 1 (j + 1))
              (torusBlockCenter L (towerSize L N j) c.site)
              (blockLoopWord L c.dir t.2.1 t.2.2) : unitary (Matrix n n ℂ)) :
                Matrix n n ℂ) - 1‖ < 2 / Fintype.card n) ∧
      (∀ j < K, ∀ y : ι → ZMod (towerSize L N j),
        ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
          ‖((pathHolonomy (Pi.single · 1) (towerNewAverage (K := K) F 1 1 (j + 1))
              (torusBlockCenter L (towerSize L N j) y) Γ *
            (pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K 1 (j + 1))
              (torusBlockCenter L (towerSize L N j) y) Γ)⁻¹ : unitary (Matrix n n ℂ)) :
                Matrix n n ℂ) - 1‖ < r) ∧
      (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        ‖((towerNewAverage (K := K) F 1 1 i b.1 *
            (levelFieldN (Matrix n n ℂ) L N K 1 i b.1)⁻¹ : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ) - 1‖ < min r s) ∧
      (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        ‖(expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
            retainedNormaliser F 1 Ω (1 : (j : Fin (K + 1)) →
              ↥(retainedBonds L N K Ω j) → unitary (Matrix n n ℂ)) i b.1.site)) :
                Matrix n n ℂ) * (1 : Matrix n n ℂ) *
          (expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
            retainedNormaliser F 1 Ω (1 : (j : Fin (K + 1)) →
              ↥(retainedBonds L N K Ω j) → unitary (Matrix n n ℂ)) i
                (b.1.target (Pi.single · 1))) : Matrix n n ℂ) *
          (((levelFieldN (Matrix n n ℂ) L N K 1 i b.1)⁻¹ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - 1‖ < s) := by
  obtain ⟨r, hr, _, hlog⟩ := exists_ball_localLog_unitary (Matrix n n ℂ)
  obtain ⟨s, hs, hexp⟩ := Metric.eventually_nhds_iff_ball.1
    (localLog_spec ℂ (Matrix n n ℂ)).2.2.2.2
  have hD (j : ℕ) : retainedDataField
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
      Ω 1 j = 1 := by
    funext b
    unfold retainedDataField
    split_ifs <;> simp only [Pi.one_apply, levelFieldN_one]
  have hn (i : ℕ) : retainedNormaliser (A := Matrix n n ℂ)
      (L := L) (N := N) (K := K) F 1 Ω 1 i = 0 := by
    funext z
    rw [retainedNormaliser, hD, levelFieldN_one]
    exact relativeLogAverageUnits_self (Pi.single · 1) F L _ _
  refine ⟨r, hr, s, hs, hlog, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact hexp a (mem_ball_iff_norm.2 (by simpa only [sub_zero] using ha))
  · intro i hi z _
    rw [levelGaugeN_eq _ hi, towerNewNormalizer_self]
    simp
  · intro i b z _ _ _
    rw [levelGaugeN_eq _ (by omega)]
    rfl
  · intro j _ c t _
    have hp : (0 : ℝ) < 2 / (Fintype.card n : ℝ) :=
      div_pos (by norm_num) (by exact_mod_cast (Fintype.card_pos (α := n)))
    erw [levelFieldN_one, pathHolonomy_one, OneMemClass.coe_one, sub_self, norm_zero]
    exact hp
  · intro j _ y q _ Γ _
    simpa only [towerNewAverage_self, mul_inv_cancel, OneMemClass.coe_one, sub_self,
      norm_zero] using hr
  · intro i b
    simpa only [towerNewAverage_self, mul_inv_cancel, OneMemClass.coe_one, sub_self,
      norm_zero] using lt_min hr hs
  · intro i b
    simpa only [hn, Pi.zero_apply, ite_self, neg_zero, expUnit_zero, Units.val_one,
      levelFieldN_one, Pi.one_apply, inv_one, OneMemClass.coe_one, one_mul, sub_self,
      norm_zero] using hs

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.mixedDataNormalizer_identity_hypotheses' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mixedDataNormalizer_identity_hypotheses
