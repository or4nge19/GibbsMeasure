/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnCone
public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnSpecialUnitary

/-!
# The special unitary normalizer return from closeness of the new averages

Bałaban, CMP 99 (1985), pp. 75, 100, (1.30)–(1.31), (1.143)–(1.144): the mixed-data fibre of the
special unitary normalizer return (`mixedData_normalizerReturn_eq_iff_towerNewAverage_eq`) with its
relative-contour and loop branches read from closeness of the new averages of the field to the root
averages of the background, which the cone growth of `NormalizerReturnCone` supplies.
-/

@[expose] public section

open Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The return fibre from link closeness of the new averages** (Bałaban, CMP 99 (1985),
pp. 75, 100, (1.30)–(1.31), (1.143)–(1.144)): the equivalence of
`mixedData_normalizerReturn_eq_iff_towerNewAverage_eq` with its relative-contour premise read from
`ε₁`-closeness of the new averages to the root averages of `U₀` on the links of the chain blocks,
`d L ε₁ < r`, and its loop premise read from `ε₂`-closeness on the double blocks of the cones of
the retained bonds together with the loops of the root averages of `U₀` there. -/
theorem mixedData_normalizerReturn_eq_iff_towerNewAverage_eq_of_close
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {M : ℕ} {ϱ r : ℝ}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    (hF : IsContourChoice F)
    (hlog : ∀ u : unitary (Matrix n n ℂ), ‖(u : Matrix n n ℂ) - 1‖ < r →
      localLog ℂ (Matrix n n ℂ) u = I • (Unitary.argSelfAdjoint u : Matrix n n ℂ))
    (W : LevelField ι n L N K)
    (v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
    (hv : (Matrix.specialUnitaryGroup.toUnitary ∘ v) =
      normalizerReturnGauge F U₀ Ω (toUnitaryLevelField W))
    (Φ : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → Matrix.specialUnitaryGroup n ℂ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hr₁ : ((Fintype.card ι * L : ℕ) : ℝ) * ε₁ < r)
    (hrel : ∀ j < K, ∀ y : ι → ZMod (towerSize L N j),
      (∀ x, towerIndex L N (j + 1) j x = y → x ∈ levelSites L N K Ω (j + 1)) →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
      torusBlockIndex L (towerSize L N j) l.site = y →
      torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = y →
      ‖((towerNewAverage F U₀ (toUnitaryLevelField W) (j + 1) l : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - levelFieldN (Matrix n n ℂ) L N K U₀ (j + 1) l‖ ≤ ε₁)
    (hloop : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ∀ j, (i : ℕ) ≤ j → j < K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      (towerIndex L N j i c.site = b.1.site ∨
        towerIndex L N j i c.site = b.1.site + Pi.single b.1.dir 1) →
      (towerIndex L N j i (c.site + Pi.single c.dir 1) = b.1.site ∨
        towerIndex L N j i (c.site + Pi.single c.dir 1) = b.1.site + Pi.single b.1.dir 1) →
      (∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N j) c,
        ‖((towerNewAverage F U₀ (toUnitaryLevelField W) (j + 1) l :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
            levelFieldN (Matrix n n ℂ) L N K U₀ (j + 1) l‖ ≤ ε₂) ∧
      ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K U₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ +
            ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * ε₂ < 2 / Fintype.card n) :
    mixedData Ω (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W) = Φ ↔
      ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      Unitary.toUnits (towerNewAverage F U₀ (toUnitaryLevelField W) i b.1) =
        expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U₀ Ω
            (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (Φ j c)) i b.1.site)) *
        Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (Φ i b)) *
        expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U₀ Ω (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (Φ j c)) i
            (b.1.target (Pi.single · 1))) :=
  mixedData_normalizerReturn_eq_iff_towerNewAverage_eq F U₀ hΩ hϱ hF hlog W v hv Φ
    (fun j hj y hy _ hq _ hΓ ↦ (norm_pathHolonomy_towerNewAverage_mul_inv_sub_one_le hF U₀
      (toUnitaryLevelField W) y hε₁ (fun l h₁ h₂ ↦ hrel j hj y hy l h₁ h₂) hq hΓ).trans_lt hr₁)
    (fun i b j hij hjK c hs ht t ht' ↦
      (norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le F U₀ (toUnitaryLevelField W) c ht'
        hε₂ (hloop i b j hij hjK c hs ht).1).trans_lt ((hloop i b j hij hjK c hs ht).2 t ht'))

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.mixedData_normalizerReturn_eq_iff_towerNewAverage_eq_of_close'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mixedData_normalizerReturn_eq_iff_towerNewAverage_eq_of_close
