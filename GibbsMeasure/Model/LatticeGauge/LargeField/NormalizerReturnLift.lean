/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnClose
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataUnitaryCone

/-!
# The special unitary lift of the normalizer return over bound unitary fields

A reduction of T. Bałaban, CMP 99 (1985), 75, p. 100, (1.143)–(1.144), to closeness of the new
averages on the cones, over `V₀ = toUnitaryLevelField U₀`, `V = toUnitaryLevelField W` bound by
equations.

* `levelFieldN_mem_range_toUnitary_of_close`: both root fields are special unitary on a cone.
* `exists_specialUnitary_normalizerReturnGauge_of_close`: the special unitary lift.
-/

@[expose] public section

open Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- **Both root fields are special unitary on a backward cone where the new averages are close**
(CMP 98 (89)–(91)): `ε₂`-closeness on the double blocks over `y` and loops of `V₀` within
`2 / n - 2 (d + 1) L ε₂` of `1` make `Ū^{K-j}(V₀)_c` and `Ū^{K-j}(V)_c` special unitary. -/
theorem levelFieldN_mem_range_toUnitary_of_close (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U₀ W : LevelField ι n L N K)
    {V₀ V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    (hV₀ : toUnitaryLevelField U₀ = V₀) (hV : toUnitaryLevelField W = V) {i : ℕ}
    (y : ι → ZMod (towerSize L N i)) {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hcone : ∀ j, i ≤ j → j < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      towerIndex L N j i c.site = y → towerIndex L N j i (c.site + Pi.single c.dir 1) = y →
      (∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N j) c,
        ‖((towerNewAverage F V₀ V (j + 1) l : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
          levelFieldN (Matrix n n ℂ) L N K V₀ (j + 1) l‖ ≤ ε₂) ∧
      ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K V₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ +
            ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * ε₂ < 2 / Fintype.card n)
    {j : ℕ} (hij : i + 1 ≤ j) (hjK : j ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hs : towerIndex L N j i c.site = y)
    (ht : towerIndex L N j i (c.target (Pi.single · 1)) = y) :
    levelFieldN (Matrix n n ℂ) L N K V₀ j c ∈
        (Matrix.specialUnitaryGroup.toUnitary (n := n)).range ∧
      levelFieldN (Matrix n n ℂ) L N K V j c ∈
        (Matrix.specialUnitaryGroup.toUnitary (n := n)).range := by
  have hc : (0 : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * ε₂ :=
    mul_nonneg (Nat.cast_nonneg _) hε₂
  refine ⟨levelFieldN_mem_range_toUnitary_of_cone U₀ hV₀ hij hjK y c hs ht
      fun j' h₁ h₂ c' h₃ h₄ t ht' ↦ ?_,
    levelFieldN_mem_range_toUnitary_of_cone W hV hij hjK y c hs ht
      fun j' h₁ h₂ c' h₃ h₄ t ht' ↦ ?_⟩
  · have h := hcone j' h₁ h₂ c' h₃ h₄
    linarith [h.2 t ht']
  · have h := hcone j' h₁ h₂ c' h₃ h₄
    exact (norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le F V₀ V c' ht' hε₂
      h.1).trans_lt (h.2 t ht')

/-- **The special unitary lift of the normalizer return** (reduction of T. Bałaban, CMP 99 (1985),
75, p. 100, (1.143)–(1.144), to closeness on the cones): the conclusion of
`exists_specialUnitary_normalizerReturnGauge` from `ε₂`-closeness and the loops of `V₀` on each
layer block's backward cone and `ε₁`-closeness on its blocks, `d L ε₁ < min ρ (2 / n)`. -/
theorem exists_specialUnitary_normalizerReturnGauge_of_close
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (hF : IsContourChoice F)
    (U₀ W : LevelField ι n L N K)
    {V₀ V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    (hV₀ : toUnitaryLevelField U₀ = V₀) (hV : toUnitaryLevelField W = V)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) {M : ℕ} {ϱ ρ : ℝ}
    (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hlog : ∀ u : unitary (Matrix n n ℂ), ‖(u : Matrix n n ℂ) - 1‖ < ρ →
      localLog ℂ (Matrix n n ℂ) u = I • (Unitary.argSelfAdjoint u : Matrix n n ℂ))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hr₁ : ((Fintype.card ι * L : ℕ) : ℝ) * ε₁ < min ρ (2 / Fintype.card n))
    (hcone : ∀ x ∈ Ω 0, ∀ j, K - Multiscale.layer K Ω x ≤ j → j < K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      towerIndex L N j (K - Multiscale.layer K Ω x) c.site =
        towerIndex L N K (K - Multiscale.layer K Ω x) x →
      towerIndex L N j (K - Multiscale.layer K Ω x) (c.site + Pi.single c.dir 1) =
        towerIndex L N K (K - Multiscale.layer K Ω x) x →
      (∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N j) c,
        ‖((towerNewAverage F V₀ V (j + 1) l : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
          levelFieldN (Matrix n n ℂ) L N K V₀ (j + 1) l‖ ≤ ε₂) ∧
      ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K V₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ +
            ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * ε₂ < 2 / Fintype.card n)
    (hrel : ∀ x ∈ Ω 0, ∀ j, K - Multiscale.layer K Ω x ≤ j → j < K →
      ∀ y : ι → ZMod (towerSize L N j),
      towerIndex L N j (K - Multiscale.layer K Ω x) y =
        towerIndex L N K (K - Multiscale.layer K Ω x) x →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
      torusBlockIndex L (towerSize L N j) l.site = y →
      torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = y →
      ‖((towerNewAverage F V₀ V (j + 1) l : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
        levelFieldN (Matrix n n ℂ) L N K V₀ (j + 1) l‖ ≤ ε₁) :
    ∃ v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
      (Matrix.specialUnitaryGroup.toUnitary ∘ v) = normalizerReturnGauge F V₀ Ω V ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
        levelGaugeN (Matrix n n ℂ) L N K (Matrix.specialUnitaryGroup.toUnitary ∘ v) i z *
          towerNewNormalizer F V₀ V i z = 1) ∧
      (∀ x ∉ Ω 0, v x = 1) ∧
      ∀ R : Set (ι → ZMod (towerSize L N K)),
        LargeField.domainWilsonAction R
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W) =
          LargeField.domainWilsonAction R W := by
  subst hV
  exact exists_specialUnitary_normalizerReturnGauge F hF V₀ W Ω hΩ hlog
    (fun x hx j hij hjK c hs ht ↦ levelFieldN_mem_range_toUnitary_of_close F U₀ W hV₀ rfl
      (towerIndex L N K (K - Multiscale.layer K Ω x) x) hε₂ (hcone x hx) hij hjK c hs ht)
    (fun x hx j hij hjK y hy q hq Γ hΓ ↦
      (norm_pathHolonomy_towerNewAverage_mul_inv_sub_one_le hF V₀ (toUnitaryLevelField W) y hε₁
        (fun l h₁ h₂ ↦ hrel x hx j hij hjK y hy l h₁ h₂) hq hΓ).trans_lt hr₁)

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.levelFieldN_mem_range_toUnitary_of_cone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.levelFieldN_mem_range_toUnitary_of_cone

/-- info:
'LatticeGauge.LargeField.levelFieldN_mem_range_toUnitary_of_close'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.levelFieldN_mem_range_toUnitary_of_close

/-- info:
'LatticeGauge.LargeField.exists_specialUnitary_normalizerReturnGauge_of_close'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_specialUnitary_normalizerReturnGauge_of_close
