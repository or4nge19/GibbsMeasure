/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NormaliserReturn
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataTransfer
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainAction

/-!
# Special unitary normalizers on their backward block cones

Only internal links in the queried block's ancestry enter its normalizer. Tracelessness
of its correction exponents therefore needs the special unitary and logarithm branches
only on this cone.
-/

@[expose] public section

open Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- A normalizer is special unitary if the root fields on its backward block cone
are special unitary and its relative contour variables lie on the common logarithm
and traceless-argument branch. This is the local form of the special unitary recursion
of Bałaban, CMP 98 (1985), pp. 31–32, (89)–(91), (105). -/
theorem towerNewNormalizer_mem_range_toUnitary_of_cone
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (hF : IsContourChoice F)
    (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    {i : ℕ} (hi : i ≤ K) (z : ι → ZMod (towerSize L N i)) {ρ : ℝ}
    (hlog : ∀ u : unitary (Matrix n n ℂ), ‖(u : Matrix n n ℂ) - 1‖ < ρ →
      localLog ℂ (Matrix n n ℂ) u = I • (Unitary.argSelfAdjoint u : Matrix n n ℂ))
    (hU : ∀ j, i + 1 ≤ j → j ≤ K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      towerIndex L N j i c.site = z →
      towerIndex L N j i (c.target (Pi.single · 1)) = z →
      levelFieldN (Matrix n n ℂ) L N K U j c ∈
        (Matrix.specialUnitaryGroup.toUnitary (n := n)).range)
    (hW : ∀ j, i + 1 ≤ j → j ≤ K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      towerIndex L N j i c.site = z →
      towerIndex L N j i (c.target (Pi.single · 1)) = z →
      levelFieldN (Matrix n n ℂ) L N K W j c ∈
        (Matrix.specialUnitaryGroup.toUnitary (n := n)).range)
    (hr : ∀ j, i ≤ j → j < K → ∀ y : ι → ZMod (towerSize L N j),
      towerIndex L N j i y = z → ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F U W (j + 1))
          (torusBlockCenter L (towerSize L N j) y) Γ *
        (pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K U (j + 1))
          (torusBlockCenter L (towerSize L N j) y) Γ)⁻¹ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ <
        min ρ (2 / Fintype.card n)) :
    towerNewNormalizer F U W i z ∈
      (Matrix.specialUnitaryGroup.toUnitary (n := n)).range := by
  let S := (Matrix.specialUnitaryGroup.toUnitary (n := n)).range
  have key : ∀ j, i ≤ j → j ≤ K → ∀ y : ι → ZMod (towerSize L N j),
      towerIndex L N j i y = z → towerNewNormalizer F U W j y ∈ S := by
    intro j hij hjK
    revert hij
    induction hjK using Nat.decreasingInduction with
    | self =>
      intro _ y _
      rw [towerNewNormalizer_of_le F U W le_rfl]
      exact S.one_mem
    | of_succ j hjK ih =>
      intro hij y hy
      have hdesc (v : ι → ZMod (towerSize L N (j + 1)))
          (hv : torusBlockIndex L (towerSize L N j) v = y) :
          towerIndex L N (j + 1) i v = z := by
        rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hij, hv]
        exact hy
      rw [towerNewNormalizer_of_lt F U W hjK]
      apply S.mul_mem (ih (by omega) _ (hdesc _ (torusBlockIndex_torusBlockCenter y)))
      have hV (c : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι)
          (hs : torusBlockIndex L (towerSize L N j) c.site = y)
          (ht : torusBlockIndex L (towerSize L N j) (c.target (Pi.single · 1)) = y) :
          towerNewAverage F U W (j + 1) c ∈ S := by
        rw [towerNewAverage_eq_gaugeTransform, gaugeTransform_apply]
        exact S.mul_mem (S.mul_mem (S.inv_mem (ih (by omega) _ (hdesc _ hs)))
          (hW (j + 1) (by omega) hjK c (hdesc _ hs) (hdesc _ ht)))
          (S.inv_mem (S.inv_mem (ih (by omega) _ (hdesc _ ht))))
      have hθ : ((stepNewGauge F L (towerSize L N j)
          (levelFieldN (Matrix n n ℂ) L N K U (j + 1))
          (towerNewAverage F U W (j + 1)) y : selfAdjoint (Matrix n n ℂ)) :
            Matrix n n ℂ).trace = 0 := by
        refine trace_stepNewGauge_eq_zero F _ _ y hlog fun q hq Γ hΓ r hr' ↦ ?_
        have hmin : ‖(r : Matrix n n ℂ) - 1‖ < min ρ (2 / Fintype.card n) := by
          rw [hr']
          exact hr j hij hjK y hy q hq Γ hΓ
        have hpath (c : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι)
            (hc : c ∈ pathLinks (Pi.single · 1)
              (torusBlockCenter L (towerSize L N j) y) Γ) :
            torusBlockIndex L (towerSize L N j) c.site = y ∧
              torusBlockIndex L (towerSize L N j) (c.target (Pi.single · 1)) = y := by
          obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 ((hF q).2 hΓ)
          exact torusBlockIndex_of_mem_pathLinks_axialWord ho y (mem_blockOffsets.1 hq) hc
        have hrS : r ∈ S := by
          rw [hr']
          exact S.mul_mem
            (pathHolonomy_mem_of_forall_mem_pathLinks _ S fun c hc ↦
              hV c (hpath c hc).1 (hpath c hc).2)
            (S.inv_mem (pathHolonomy_mem_of_forall_mem_pathLinks _ S fun c hc ↦
              hU (j + 1) (by omega) hjK c (hdesc _ (hpath c hc).1)
                (hdesc _ (hpath c hc).2)))
        obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 hrS
        refine ⟨?_, hmin.trans_le (min_le_left _ _), hmin.trans_le (min_le_right _ _)⟩
        rw [← hg]
        exact g.2
      exact MonoidHom.mem_range.2
        ⟨_, Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero hθ⟩
  exact key i le_rfl hi z (towerIndex_self z)

/-- The blockwise normalizer return has a special unitary lift, satisfies (NC),
fixes the exterior and preserves the action on every region. The root special
unitary identifications `hUW` and relative contour branch `hr` are regime-dependent.
Only each layer block's backward cone is used.
This gives the (NC) repair of the group-valued return following Bałaban,
CMP 99 (1985), p. 100, (1.143)–(1.144). -/
theorem exists_specialUnitary_normalizerReturnGauge
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (hF : IsContourChoice F)
    (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (W : LevelField ι n L N K)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) {M : ℕ} {ϱ ρ : ℝ}
    (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hlog : ∀ u : unitary (Matrix n n ℂ), ‖(u : Matrix n n ℂ) - 1‖ < ρ →
      localLog ℂ (Matrix n n ℂ) u = I • (Unitary.argSelfAdjoint u : Matrix n n ℂ))
    (hUW : ∀ x ∈ Ω 0, let i := K - Multiscale.layer K Ω x
      ∀ j, i + 1 ≤ j → j ≤ K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      towerIndex L N j i c.site = towerIndex L N K i x →
      towerIndex L N j i (c.target (Pi.single · 1)) = towerIndex L N K i x →
      levelFieldN (Matrix n n ℂ) L N K U₀ j c ∈
          (Matrix.specialUnitaryGroup.toUnitary (n := n)).range ∧
        levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField W) j c ∈
          (Matrix.specialUnitaryGroup.toUnitary (n := n)).range)
    (hr : ∀ x ∈ Ω 0, let i := K - Multiscale.layer K Ω x
      ∀ j, i ≤ j → j < K → ∀ y : ι → ZMod (towerSize L N j),
      towerIndex L N j i y = towerIndex L N K i x →
      ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ‖((pathHolonomy (Pi.single · 1)
          (towerNewAverage F U₀ (toUnitaryLevelField W) (j + 1))
          (torusBlockCenter L (towerSize L N j) y) Γ *
        (pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K U₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) y) Γ)⁻¹ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ <
        min ρ (2 / Fintype.card n)) :
    ∃ v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
      (Matrix.specialUnitaryGroup.toUnitary ∘ v) =
        normalizerReturnGauge F U₀ Ω (toUnitaryLevelField W) ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
        levelGaugeN (Matrix n n ℂ) L N K (Matrix.specialUnitaryGroup.toUnitary ∘ v) i z *
          towerNewNormalizer F U₀ (toUnitaryLevelField W) i z = 1) ∧
      (∀ x ∉ Ω 0, v x = 1) ∧
      ∀ R : Set (ι → ZMod (towerSize L N K)),
        LargeField.domainWilsonAction R
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W) =
          LargeField.domainWilsonAction R W := by
  let S := (Matrix.specialUnitaryGroup.toUnitary (n := n)).range
  have hS (x : ι → ZMod (towerSize L N K)) :
      normalizerReturnGauge F U₀ Ω (toUnitaryLevelField W) x ∈ S := by
    by_cases hx : x ∈ Ω 0
    · rw [normalizerReturnGauge, ite_eq_left hx]
      apply S.inv_mem
      exact towerNewNormalizer_mem_range_toUnitary_of_cone F hF U₀
        (toUnitaryLevelField W) (Nat.sub_le K _) _ hlog
        (fun j hj hjK c hs ht ↦ (hUW x hx j hj hjK c hs ht).1)
        (fun j hj hjK c hs ht ↦ (hUW x hx j hj hjK c hs ht).2) (hr x hx)
    · rw [normalizerReturnGauge_of_notMem F U₀ Ω _ hx]
      exact S.one_mem
  choose v hv using fun x ↦ MonoidHom.mem_range.1 (hS x)
  have he : (Matrix.specialUnitaryGroup.toUnitary ∘ v) =
      normalizerReturnGauge F U₀ Ω (toUnitaryLevelField W) := funext hv
  refine ⟨v, he, ?_, ?_, fun R ↦ LargeField.domainWilsonAction_gaugeTransform R v W⟩
  · rw [he]
    exact normalizerReturnGauge_normalizerCondition F U₀ Ω _ hΩ
  · intro x hx
    apply Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective
    rw [hv x, normalizerReturnGauge_of_notMem F U₀ Ω _ hx, map_one]

namespace LargeField

/-- The actual special unitary normalizer return has the original mixed datum
exactly when the new averages have the corrected group datum, on all retained bond
types. (NC) and exterior normalization are discharged by the return construction.
The two displayed contour and tower-loop branches are regime-dependent, as in
Bałaban, CMP 99 (1985), pp. 75, 100, (1.30)–(1.31), (1.143)–(1.144). -/
theorem mixedData_normalizerReturn_eq_iff_towerNewAverage_eq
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
    (hrel : ∀ j < K, ∀ y : ι → ZMod (towerSize L N j),
      (∀ x, towerIndex L N (j + 1) j x = y → x ∈ levelSites L N K Ω (j + 1)) →
      ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F U₀ (toUnitaryLevelField W) (j + 1))
          (torusBlockCenter L (towerSize L N j) y) Γ *
        (pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K U₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) y) Γ)⁻¹ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < r)
    (hloop : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ∀ j, (i : ℕ) ≤ j → j < K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      (towerIndex L N j i c.site = b.1.site ∨
        towerIndex L N j i c.site = b.1.site + Pi.single b.1.dir 1) →
      (towerIndex L N j i (c.site + Pi.single c.dir 1) = b.1.site ∨
        towerIndex L N j i (c.site + Pi.single c.dir 1) = b.1.site + Pi.single b.1.dir 1) →
      ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1)
          (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField W) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ <
        2 / Fintype.card n) :
    mixedData Ω (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W) = Φ ↔
      ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      Unitary.toUnits (towerNewAverage F U₀ (toUnitaryLevelField W) i b.1) =
        expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U₀ Ω
            (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (Φ j c)) i b.1.site)) *
        Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (Φ i b)) *
        expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U₀ Ω (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (Φ j c)) i
            (b.1.target (Pi.single · 1))) := by
  apply mixedData_gaugeTransform_eq_iff_towerNewAverage_eq F U₀ hΩ hϱ hF hlog
    (Matrix.specialUnitaryGroup.toUnitary ∘ v) (toUnitaryLevelField W) _
    (toUnitaryLevelField_gaugeTransform v W) Φ
  · rw [hv]
    exact normalizerReturnGauge_normalizerCondition F U₀ Ω _ hΩ
  · exact hrel
  · rw [hv]
    exact normalizerReturnGauge_finestExterior F U₀ Ω _ hΩ
  · intro i b j hij hjK c hs ht t ht'
    rw [toUnitaryLevelField_gaugeTransform]
    erw [levelFieldN_gaugeTransform _ _ (by omega : j + 1 ≤ K),
      norm_pathHolonomy_blockLoopWord_gaugeTransform_sub_one _ _ _ _ ht']
    exact hloop i b j hij hjK c hs ht t ht'

end LargeField

end LatticeGauge

/-- info:
'LatticeGauge.towerNewNormalizer_mem_range_toUnitary_of_cone' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewNormalizer_mem_range_toUnitary_of_cone

/-- info:
'LatticeGauge.exists_specialUnitary_normalizerReturnGauge' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_specialUnitary_normalizerReturnGauge

/-- info:
'LatticeGauge.LargeField.mixedData_normalizerReturn_eq_iff_towerNewAverage_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mixedData_normalizerReturn_eq_iff_towerNewAverage_eq
