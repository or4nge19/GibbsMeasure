/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedNormaliser

/-!
# Nonidentity relative normalization on a proper domain

On the five-site circle retain the links meeting the origin. A gauge supported at site
two fixes their endpoints, while changing the field outside the retained set.
-/

@[expose] public section

namespace LatticeGauge

/-- Exercises: (iii) both relative-normalizer preservation and composition, with `w ≠ 1`.
The proper-domain witness satisfies `hRC` and the separate finest-exterior condition `hE`. -/
theorem exists_ne_one_relativeNormalizer_preservation_comp :
    let Ω : ℕ → Finset (Unit → ZMod (towerSize 1 5 0)) := fun _ ↦ {0}
    ∃ w : (Unit → ZMod (towerSize 1 5 0)) → unitary ℂ,
      w ≠ 1 ∧ IsDomainSequence 1 5 0 1 2 Ω ∧
      (∀ i ≤ 0, ∀ z ∈ levelSites 1 5 0 Ω i,
        towerNormalizerQuotient contourFamily 1 w 1 i z = 1) ∧
      (∀ (i : Fin 1) (b : ↥(retainedBonds 1 5 0 Ω i)) z,
        (z = b.1.site ∨ z = b.1.target (Pi.single · 1)) → (i : ℕ) = 0 →
        z ∉ levelSites 1 5 0 Ω i → levelGaugeN ℂ 1 5 0 w i z = 1) ∧
      (∀ (i : Fin 1) (b : ↥(retainedBonds 1 5 0 Ω i)),
        towerNewAverage contourFamily 1
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w 1) i b.1 =
            towerNewAverage (K := 0) contourFamily 1 1 i b.1) ∧
      (∀ i ≤ 0, ∀ z ∈ levelSites 1 5 0 Ω i,
        levelGaugeN ℂ 1 5 0 (1 * w⁻¹) i z * towerNewNormalizer contourFamily 1
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w 1) i z = 1) := by
  dsimp only
  let Ω : ℕ → Finset (Unit → ZMod (towerSize 1 5 0)) := fun _ ↦ {0}
  let u : unitary ℂ := selfAdjoint.expUnitary (1 : selfAdjoint ℂ)
  have hu : u ≠ 1 := by
    intro he
    have him : (u : ℂ).im = Real.sin 1 := by
      simp [u, selfAdjoint.expUnitary_coe, ← Complex.exp_eq_exp_ℂ, Complex.exp_im]
    have hz : (u : ℂ).im = 0 := by rw [he]; simp
    exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'
      (him.symm.trans hz)
  let p : Unit → ZMod (towerSize 1 5 0) := fun _ ↦ 2
  let w : (Unit → ZMod (towerSize 1 5 0)) → unitary ℂ := fun x ↦ if x = p then u else 1
  have hw0 : w 0 = 1 := by
    have he : (0 : Unit → ZMod (towerSize 1 5 0)) ≠ p := by decide
    simp only [w, he, ↓reduceIte]
  have hΩ : IsDomainSequence 1 5 0 1 2 Ω := by
    refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), ?_,
      fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    intro j hj x y hxy hx
    obtain rfl : j = 0 := by omega
    have he : x = y := funext fun ν ↦ ZMod.val_injective _ (by simpa using hxy ν)
    rwa [← he]
  have hsites (z : Unit → ZMod (towerSize 1 5 0)) (hz : z ∈ levelSites 1 5 0 Ω 0) :
      z = 0 := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_singleton.1 (Finset.mem_filter.1 hx).1]
    exact towerIndex_self 0
  have hfix (b : ↥(retainedBonds 1 5 0 Ω 0)) :
      w b.1.site = 1 ∧ w (b.1.target (Pi.single · 1)) = 1 := by
    have hb : b.1.site = 0 ∨ b.1.target (Pi.single · 1) = 0 :=
      (mem_retainedBonds.1 b.2).1.imp (hsites _) (hsites _)
    have hav : ∀ l : LatticeLink (Unit → ZMod (towerSize 1 5 0)) Unit,
        (l.site = 0 ∨ l.target (Pi.single · 1) = 0) →
        l.site ≠ p ∧ l.target (Pi.single · 1) ≠ p := by decide
    obtain ⟨hs, ht⟩ := hav b.1 hb
    simp only [w, hs, ht, ↓reduceIte, and_self]
  have hRC : ∀ i ≤ 0, ∀ z ∈ levelSites 1 5 0 Ω i,
      towerNormalizerQuotient contourFamily 1 w 1 i z = 1 := by
    intro i hi z hz
    obtain rfl : i = 0 := by omega
    rw [towerNormalizerQuotient_self, hsites z hz, hw0]
  have hE : ∀ (i : Fin 1) (b : ↥(retainedBonds 1 5 0 Ω i)) z,
      (z = b.1.site ∨ z = b.1.target (Pi.single · 1)) → (i : ℕ) = 0 →
      z ∉ levelSites 1 5 0 Ω i → levelGaugeN ℂ 1 5 0 w i z = 1 := by
    intro i b z hz _ _
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    change levelGaugeN ℂ 1 5 0 w 0 z = 1
    rw [levelGaugeN_self]
    rcases hz with rfl | rfl
    · exact (hfix b).1
    · exact (hfix b).2
  have hNC : ∀ i ≤ 0, ∀ z ∈ levelSites 1 5 0 Ω i,
      levelGaugeN ℂ 1 5 0 1 i z * towerNewNormalizer (K := 0) contourFamily 1 1 i z = 1 := by
    intro i hi z _
    obtain rfl : i = 0 := by omega
    simp only [levelGaugeN_self, towerNewNormalizer_self, Pi.one_apply, mul_one]
  refine ⟨w, ?_, hΩ, hRC, hE, ?_,
    (normalizerCondition_comp contourFamily 1 1 w 1 hNC hRC).2.1⟩
  · intro he
    have := congrFun he p
    exact hu (by simpa only [w, ↓reduceIte, Pi.one_apply] using this)
  · exact towerNewAverage_gaugeTransform_eq_of_relative_normalizer contourFamily 1 hΩ
      (by norm_num) isContourChoice_contourFamily w 1 hRC hE

end LatticeGauge

/-- info:
'LatticeGauge.exists_ne_one_relativeNormalizer_preservation_comp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_ne_one_relativeNormalizer_preservation_comp
