/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CorrectedDatumBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataLocality
public import GibbsMeasure.Model.LatticeGauge.LargeField.RootedMixedData
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound
public import GibbsMeasure.Model.LatticeGauge.TowerStep

/-!
# Local control of the corrected datum

In CMP 99a (1.31) only the bond itself and the finer data inside the active endpoint
blocks enter the logarithm. Resetting all other data to the background localises the
uniform estimate (1.37) without a new logarithm branch or a single-contour restriction.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L N K : ℕ} [NeZero L] [NeZero N]
  {F : (ι → ℤ) → Finset (List (ι × Bool))}

local notation "Site(" i ")" => ι → ZMod (towerSize L N i)

/-- Only links internal to the endpoint block enter its normaliser. -/
theorem retainedNormaliser_congr_of_eqOn_block (hF : IsContourChoice F)
    (U : LatticeLink (Site(K)) ι → unitary A) {Ω : ℕ → Finset (Site(K))}
    {V W : (j : Fin (K + 1)) → ↥(retainedBonds L N K Ω j) → unitary A}
    {i : ℕ} (z : Site(i))
    (h : ∀ (hi : i + 1 < K + 1) (l : retainedBonds L N K Ω ⟨i + 1, hi⟩),
      torusBlockIndex L (towerSize L N i) l.1.site = z →
      torusBlockIndex L (towerSize L N i) (l.1.target (Pi.single · 1)) = z →
      V ⟨i + 1, hi⟩ l = W ⟨i + 1, hi⟩ l) :
    retainedNormaliser F U Ω V i z = retainedNormaliser F U Ω W i z := by
  unfold retainedNormaliser relativeLogAverageUnits
  refine contourAverage_congr fun m hm Γ hΓ ↦ ?_
  have hp : pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ retainedDataField U Ω V (i + 1))
      (torusBlockCenter L (towerSize L N i) z) Γ =
      pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ retainedDataField U Ω W (i + 1))
        (torusBlockCenter L (towerSize L N i) z) Γ := by
    refine pathHolonomy_congr fun l hl ↦ ?_
    obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 ((hF m).2 hΓ)
    obtain ⟨hs, ht⟩ :=
      torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hm) hl
    simp only [Function.comp_apply, retainedDataField]
    split_ifs with hi hb
    · exact congrArg Unitary.toUnits (h hi ⟨l, hb⟩ hs ht)
    · rfl
    · rfl
  rw [hp]

/-- At retained endpoints the correction is absent, so no finer agreement is required. -/
theorem correctedDatum_congr_of_eqOn_blocks (hF : IsContourChoice F)
    (U : LatticeLink (Site(K)) ι → unitary A) {Ω : ℕ → Finset (Site(K))}
    {V W : (j : Fin (K + 1)) → ↥(retainedBonds L N K Ω j) → unitary A}
    {i : Fin (K + 1)} {b : retainedBonds L N K Ω i} (hb : V i b = W i b)
    (h : ∀ z : Site(i), z = b.1.site ∨ z = b.1.target (Pi.single · 1) →
      z ∉ levelSites L N K Ω i → ∀ (hi : (i : ℕ) + 1 < K + 1)
        (l : retainedBonds L N K Ω ⟨(i : ℕ) + 1, hi⟩),
        torusBlockIndex L (towerSize L N i) l.1.site = z →
        torusBlockIndex L (towerSize L N i) (l.1.target (Pi.single · 1)) = z →
        V ⟨(i : ℕ) + 1, hi⟩ l = W ⟨(i : ℕ) + 1, hi⟩ l) :
    correctedDatum F U Ω V i b = correctedDatum F U Ω W i b := by
  have he (z : Site(i)) (hz : z = b.1.site ∨ z = b.1.target (Pi.single · 1)) :
      (if z ∈ levelSites L N K Ω i then 0 else retainedNormaliser F U Ω V i z) =
        if z ∈ levelSites L N K Ω i then 0 else retainedNormaliser F U Ω W i z := by
    split_ifs with hmem
    · rfl
    · exact retainedNormaliser_congr_of_eqOn_block hF U z (h z hz hmem)
  unfold correctedDatum
  rw [hb, he _ (.inl rfl), he _ (.inr rfl)]

variable (A L) in
/-- The uniform constant `2 d L` holds with a local cap on the row and on the finer
retained bonds internal to each active block. This includes the closed cap zero. -/
theorem exists_norm_correctedDatum_le_of_mem_blocks (hL : 2 ≤ L) :
    ∃ c > 0, ∀ {N K : ℕ} [NeZero N] {F : (ι → ℤ) → Finset (List (ι × Bool))},
      IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (V : (j : Fin (K + 1)) → ↥(retainedBonds L N K Ω j) → unitary A)
        (i : Fin (K + 1)) (b : retainedBonds L N K Ω i) {α : ℝ}, α < c →
      ‖(V i b : A) - levelFieldN A L N K U i b.1‖ ≤ α →
      (∀ z : (ι → ZMod (towerSize L N i)), z = b.1.site ∨ z = b.1.target (Pi.single · 1) →
        z ∉ levelSites L N K Ω i → ∀ (hi : (i : ℕ) + 1 < K + 1)
          (l : retainedBonds L N K Ω ⟨(i : ℕ) + 1, hi⟩),
          torusBlockIndex L (towerSize L N i) l.1.site = z →
          torusBlockIndex L (towerSize L N i) (l.1.target (Pi.single · 1)) = z →
          ‖(V ⟨(i : ℕ) + 1, hi⟩ l : A) - levelFieldN A L N K U ((i : ℕ) + 1) l.1‖ ≤ α) →
      ‖correctedDatum F U Ω V i b‖ ≤ 2 * Fintype.card ι * L * α := by
  obtain ⟨c, hc, h⟩ := exists_norm_correctedDatum_lt (ι := ι) A L hL
  refine ⟨c, hc, ?_⟩
  intro N K _ F hF U Ω V i b α hα hb hf
  classical
  let W : (j : Fin (K + 1)) → ↥(retainedBonds L N K Ω j) → unitary A :=
    fun j l ↦ if ‖(V j l : A) - levelFieldN A L N K U j l.1‖ ≤ α then V j l
      else levelFieldN A L N K U j l.1
  have hW (j : Fin (K + 1)) (l : retainedBonds L N K Ω j)
      (hl : ‖(V j l : A) - levelFieldN A L N K U j l.1‖ ≤ α) : V j l = W j l :=
    (ite_eq_left hl).symm
  rw [correctedDatum_congr_of_eqOn_blocks hF U (hW i b hb)
    (fun z hz hm hi l hs ht ↦ hW _ l (hf z hz hm hi l hs ht))]
  have hd : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨b.1.dir⟩
  have hdL : 0 < 2 * (Fintype.card ι : ℝ) * L := by positivity
  by_contra! hlt
  obtain ⟨β, hβ, hβ'⟩ := exists_between (lt_min hα ((lt_div_iff₀' hdL).2 hlt))
  obtain ⟨hβc, hβd⟩ := lt_min_iff.mp hβ'
  refine (not_lt_of_ge ((lt_div_iff₀' hdL).1 hβd).le) (h β hβc.le F hF N K U Ω W ?_ i b)
  intro j l
  unfold W
  split_ifs with hl
  · exact hl.trans_lt hβ
  · rw [sub_self, norm_zero]
    exact (norm_nonneg _).trans_lt (hb.trans_lt hβ)

namespace LargeField

open Finset
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A pointwise mixed-data cap survives the extension by one. A new row needs only
nonnegativity of the cap. -/
theorem norm_mixedData_ite_zero_univ_sub_one_le {M : ℕ} {ϱ α : ℝ} {Ω : ℕ → Finset (Site(K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ) (hα : 0 ≤ α)
    {W U : LevelField ι n L N K}
    (hin : ∀ l, l.Meets (Pi.single · 1) (Ω 0 : Set (Site(K))) → U l = W l)
    (hout : ∀ l, ¬ l.Meets (Pi.single · 1) (Ω 0 : Set (Site(K))) → U l = 1) :
    let Ξ := fun j ↦ if j = 0 then univ else Ω j
    ∀ (i : Fin (K + 1)) (b : retainedBonds L N K Ξ i),
      (∀ hb : b.1 ∈ retainedBonds L N K Ω i,
        ‖(mixedData Ω W i ⟨b.1, hb⟩ : Matrix n n ℂ) - 1‖ ≤ α) →
      ‖(mixedData Ξ U i b : Matrix n n ℂ) - 1‖ ≤ α := by
  intro Ξ i b hW
  have he : mixedData Ξ U = fun j l ↦ extendRetained Ω (mixedData Ω W) j l.1 :=
    (mixedData_ite_zero_univ_eq_extendRetained_iff (Φ := mixedData Ω W) hΩ).2
      ⟨mixedData_congr_of_meets hΩ hϱ hin, hout⟩
  have he' : mixedData Ξ U i b = extendRetained Ω (mixedData Ω W) i b.1 :=
    congrFun (congrFun he i) b
  rw [he']
  unfold extendRetained
  split_ifs with hb
  · exact hW hb
  · simpa only [OneMemClass.coe_one, sub_self, norm_zero] using hα

variable (n L) in
/-- A cap on the unrooted mixed data controls the corrected datum of the unit extension
on every rooted row. The additional finest bonds contribute zero input deviation. -/
theorem exists_norm_correctedDatum_le_of_unitExtension (hL : 2 ≤ L) :
    ∃ c > 0, ∀ {N K M : ℕ} [NeZero N] {ϱ α : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      IsDomainSequence L N K M ϱ Ω → (L : ℝ) ≤ ϱ → 0 ≤ α → α < c →
      ∀ (W U : LevelField ι n L N K),
      (∀ l, l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) → U l = W l) →
      (∀ l, ¬ l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) → U l = 1) →
      (∀ i b, ‖(mixedData Ω W i b : Matrix n n ℂ) - 1‖ ≤ α) →
      let Ξ := fun j ↦ if j = 0 then univ else Ω j
      ∀ i b, ‖correctedDatum contourFamily 1 Ξ
          (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ U j l)) i b‖ ≤
        2 * Fintype.card ι * L * α := by
  obtain ⟨c, hc, h⟩ := exists_norm_correctedDatum_le_of_mem_blocks (ι := ι) (Matrix n n ℂ) L hL
  refine ⟨c, hc, ?_⟩
  intro N K M _ ϱ α Ω hΩ hϱ hα hcα W U hin hout hW Ξ i b
  let V := fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ U j l)
  have hV (j : Fin (K + 1)) (l : retainedBonds L N K Ξ j) :
      ‖(V j l : Matrix n n ℂ) - levelFieldN (Matrix n n ℂ) L N K 1 j l.1‖ ≤ α := by
    rw [levelFieldN_one, Pi.one_apply, OneMemClass.coe_one]
    change ‖(mixedData Ξ U j l : Matrix n n ℂ) - 1‖ ≤ α
    exact norm_mixedData_ite_zero_univ_sub_one_le hΩ hϱ hα hin hout j l
      (fun hl ↦ hW j ⟨l.1, hl⟩)
  exact h isContourChoice_contourFamily 1 Ξ V i b hcα (hV i b)
    (fun _ _ _ _ l _ _ ↦ hV _ l)

end LargeField

end LatticeGauge
