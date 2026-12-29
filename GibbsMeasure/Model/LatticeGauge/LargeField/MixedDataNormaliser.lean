/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedNormaliser
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataUnitary

/-!
# Mixed data under normaliser normalisation

This file identifies the special unitary root-data fibre with the corrected new-average
fibre. The normaliser condition cancels retained endpoint gauges; the finest exterior
endpoints are normalised separately. Small tower loops identify the special unitary and
unitary root averages through the existing mixed-data API.
-/

@[expose] public section

open Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ r : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
  (F : (ι → ℤ) → Finset (List (ι × Bool)))
  (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
  (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
  (hF : IsContourChoice F)
  (hlog : ∀ u : unitary (Matrix n n ℂ), ‖(u : Matrix n n ℂ) - 1‖ < r →
    localLog ℂ (Matrix n n ℂ) u = I • (Unitary.argSelfAdjoint u : Matrix n n ℂ))
  (v : (ι → ZMod (towerSize L N K)) → unitary (Matrix n n ℂ))
  (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
  (U : LevelField ι n L N K)
  (hU : toUnitaryLevelField U =
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W)
  (Φ : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → Matrix.specialUnitaryGroup n ℂ)
  (hNC : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
    levelGaugeN (Matrix n n ℂ) L N K v i z * towerNewNormalizer F U₀ W i z = 1)
  (hrel : ∀ j < K, ∀ y : ι → ZMod (towerSize L N j),
    (∀ x, towerIndex L N (j + 1) j x = y → x ∈ levelSites L N K Ω (j + 1)) →
    ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F U₀ W (j + 1))
          (torusBlockCenter L (towerSize L N j) y) Γ *
        (pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K U₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) y) Γ)⁻¹ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - 1‖ < r)
  (hE : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) z,
    (z = b.1.site ∨ z = b.1.target (Pi.single · 1)) → (i : ℕ) = K →
    z ∉ levelSites L N K Ω i → levelGaugeN (Matrix n n ℂ) L N K v i z = 1)
  (hloop : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
    ∀ j, (i : ℕ) ≤ j → j < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
    (towerIndex L N j i c.site = b.1.site ∨
      towerIndex L N j i c.site = b.1.site + Pi.single b.1.dir 1) →
    (towerIndex L N j i (c.site + Pi.single c.dir 1) = b.1.site ∨
      towerIndex L N j i (c.site + Pi.single c.dir 1) = b.1.site + Pi.single b.1.dir 1) →
    ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1)
        (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) (j + 1))
        (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 2 / Fintype.card n)

include hΩ hϱ hF hlog hU hNC hrel hE hloop

/-- Normaliser normalisation identifies the original special unitary mixed-data fibre
with the group expression of the corrected new datum, including entering and leaving
bonds. The relative logarithm and special unitary tower branches are explicit, as in
Bałaban, CMP 98 (1985), p. 31, (89)–(91), and CMP 99 (1985), 75, (1.30)–(1.31). -/
theorem mixedData_gaugeTransform_eq_iff_towerNewAverage_eq :
    mixedData Ω U = Φ ↔
      ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        Unitary.toUnits (towerNewAverage F U₀ W i b.1) =
          expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
            retainedNormaliser F U₀ Ω
              (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (Φ j c)) i b.1.site)) *
          Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (Φ i b)) *
          expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
            retainedNormaliser F U₀ Ω
              (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (Φ j c)) i
                (b.1.target (Pi.single · 1))) := by
  rw [← levelFieldN_gaugeTransform_eq_iff_towerNewAverage_eq F U₀ hΩ hϱ hF hlog v W
    (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (Φ j c)) hNC hrel hE]
  have hD (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) :=
    toUnitary_mixedData_eq_levelFieldN Ω U i b (hloop i b)
  constructor
  · intro h i b
    rw [← hU, ← hD i b]
    exact congrArg Matrix.specialUnitaryGroup.toUnitary (congrFun (congrFun h i) b)
  · intro h
    funext i b
    apply Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective
    rw [hD, hU]
    exact h i b

/-- The mixed-data fibre is exactly the corrected-coordinate fibre of a twisted field,
under normaliser normalisation and the displayed logarithm branches. This is the
coordinate form of Bałaban, CMP 99 (1985), 75, (1.30)–(1.31), for all retained bond types. -/
theorem mixedData_gaugeTransform_eq_iff_towerNewCoord_eq
    (Y : FineField ι (Matrix n n ℂ) L N K) (hW : W = twistField U₀ Y) {s : ℝ}
    (hexp : ∀ a : Matrix n n ℂ, ‖a - 1‖ < s → exp (localLog ℂ (Matrix n n ℂ) a) = a)
    (hnew : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖((towerNewAverage F U₀ W i b.1 *
        (levelFieldN (Matrix n n ℂ) L N K U₀ i b.1)⁻¹ : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) - 1‖ < min r s)
    (hdata : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U₀ Ω
            (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (Φ j c)) i b.1.site)) :
              Matrix n n ℂ) * (Matrix.specialUnitaryGroup.toUnitary (Φ i b) : Matrix n n ℂ) *
        (expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U₀ Ω (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (Φ j c)) i
            (b.1.target (Pi.single · 1))) : Matrix n n ℂ) *
        (((levelFieldN (Matrix n n ℂ) L N K U₀ i b.1)⁻¹ : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) - 1‖ < s) :
    mixedData Ω U = Φ ↔ ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      (towerNewCoord F U₀ i Y b.1 : Matrix n n ℂ) =
        correctedDatum F U₀ Ω (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (Φ j c)) i b := by
  rw [mixedData_gaugeTransform_eq_iff_towerNewAverage_eq F U₀ hΩ hϱ hF hlog v W U hU Φ
    hNC hrel hE hloop]
  have hpoint (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) :=
    coe_towerNewCoord_eq_correctedDatum_iff F U₀
      (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (Φ j c)) Y i b hlog hexp
      (by simpa only [hW] using hnew i b) (hdata i b)
  constructor
  · intro h i b
    exact (hpoint i b).2 (by simpa only [hW] using h i b)
  · intro h i b
    simpa only [hW] using (hpoint i b).1 (h i b)

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.mixedData_gaugeTransform_eq_iff_towerNewAverage_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mixedData_gaugeTransform_eq_iff_towerNewAverage_eq

/-- info:
'LatticeGauge.LargeField.mixedData_gaugeTransform_eq_iff_towerNewCoord_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mixedData_gaugeTransform_eq_iff_towerNewCoord_eq
