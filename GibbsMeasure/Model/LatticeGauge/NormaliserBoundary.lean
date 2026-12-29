/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedNormaliser

/-!
# Exterior endpoints of finest retained bonds

At depth zero the normaliser is `1`. A gauge fixed at the retained sites can still change
a retained bond through its exterior endpoint. This file proves that exterior endpoint
normalisation is necessary for the root/new-data bridge on proper first domains.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- A nontrivial exterior gauge changes a finest retained bond while satisfying the
normaliser condition at every retained site. Thus the proper-domain reading of Bałaban,
CMP 99 (1985), 75, (1.30)–(1.31), needs exterior endpoint normalisation. The witness works
for every nontrivial unitary `w`, so it imposes no lower bound on its distance from `1`.
It proves failure of retained-bond equality under (NC) alone; it does not state the negation
of the full data-fibre equivalence. -/
theorem exists_levelGaugeN_mul_towerNewNormalizer_eq_one_retainedBond_ne (hN : 2 ≤ N) (μ : ι)
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (w : unitary A) (hw : w ≠ 1) :
    (∀ ϱ : ℝ, IsDomainSequence L N 0 1 ϱ
      (fun _ ↦ ({0} : Finset (ι → ZMod (towerSize L N 0))))) ∧
    ∃ v : (ι → ZMod (towerSize L N 0)) → unitary A,
      (∀ i ≤ 0, ∀ z ∈ levelSites L N 0
          (fun _ ↦ ({0} : Finset (ι → ZMod (towerSize L N 0)))) i,
        levelGaugeN A L N 0 v i z * towerNewNormalizer (K := 0) F 1 1 i z = 1) ∧
      ∃ b : ↥(retainedBonds L N 0
          (fun _ ↦ ({0} : Finset (ι → ZMod (towerSize L N 0)))) 0),
        levelFieldN A L N 0
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v 1) 0 b.1 ≠
          towerNewAverage (K := 0) F 1 1 0 b.1 := by
  let Ω : ℕ → Finset (ι → ZMod (towerSize L N 0)) := fun _ ↦ {0}
  let e : ι → ZMod (towerSize L N 0) := Pi.single μ 1
  have he : e ≠ 0 := by
    intro h
    have h1 : ((1 : ℕ) : ZMod (towerSize L N 0)) = 0 := by
      simpa only [e, Pi.single_eq_same, Pi.zero_apply, Nat.cast_one] using congrFun h μ
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_zero,
      Nat.mod_eq_of_lt (by simp only [towerSize_zero]; omega)] at hv
    omega
  let v : (ι → ZMod (towerSize L N 0)) → unitary A := fun x ↦ if x = e then w else 1
  have hv0 : v 0 = 1 := by simp only [v, Ne.symm he, ↓reduceIte]
  have hsites (z : ι → ZMod (towerSize L N 0))
      (hz : z ∈ levelSites L N 0 Ω 0) : z = 0 := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_singleton.1 (Finset.mem_filter.1 hx).1]
    exact towerIndex_self 0
  have hz0 : (0 : ι → ZMod (towerSize L N 0)) ∈ levelSites L N 0 Ω 0 := by
    refine Finset.mem_image.2 ⟨0,
      Finset.mem_filter.2 ⟨Finset.mem_singleton_self 0, ?_⟩, towerIndex_self 0⟩
    have h := Multiscale.layer_le 0 Ω (0 : ι → ZMod (towerSize L N 0))
    omega
  have hb : (⟨0, μ⟩ : LatticeLink (ι → ZMod (towerSize L N 0)) ι) ∈
      retainedBonds L N 0 Ω 0 := by
    have hempty : levelInnerSites L N 0 Ω (0 : Fin 1) = ∅ := levelInnerSites_zero
    exact mem_retainedBonds.2 ⟨Or.inl hz0, by rw [hempty]; exact Finset.notMem_empty _,
      by rw [hempty]; exact Finset.notMem_empty _⟩
  have hΩ : ∀ ϱ : ℝ, IsDomainSequence L N 0 1 ϱ Ω := by
    intro ϱ
    refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), ?_,
      fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    intro j hj x y hxy hx
    obtain rfl : j = 0 := by omega
    have heq : x = y := funext fun ν ↦ ZMod.val_injective _ (by simpa using hxy ν)
    rwa [← heq]
  refine ⟨hΩ, v, ?_, ⟨⟨0, μ⟩, hb⟩, ?_⟩
  · intro i hi z hz
    obtain rfl : i = 0 := by omega
    rw [hsites z hz, levelGaugeN_self, towerNewNormalizer_self, Pi.one_apply, mul_one, hv0]
  · rw [levelFieldN_self, towerNewAverage_self, levelFieldN_self]
    simp only [gaugeTransform_apply, Pi.one_apply, LatticeLink.target, zero_add]
    change v 0 * 1 * (v e)⁻¹ ≠ 1
    rw [hv0, one_mul, one_mul]
    simp only [v, ↓reduceIte]
    intro h
    apply hw
    have h' := congrArg Inv.inv h
    simpa only [inv_inv, inv_one] using h'

end LatticeGauge

/-- info:
'LatticeGauge.exists_levelGaugeN_mul_towerNewNormalizer_eq_one_retainedBond_ne' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_levelGaugeN_mul_towerNewNormalizer_eq_one_retainedBond_ne
