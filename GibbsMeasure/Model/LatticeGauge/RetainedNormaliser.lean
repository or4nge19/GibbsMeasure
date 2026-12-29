/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageNormaliser
public import GibbsMeasure.Model.LatticeGauge.NewAverageTransfer

/-!
# Normalisers on retained bonds

The normaliser condition cancels the endpoint gauges on interior retained bonds. At an
entering or leaving endpoint the remaining correction reads only interior retained data
on the next finer block. At the finest level that block is absent and exterior endpoint
normalisation is needed instead.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]
  {L N K : ℕ} [NeZero L] [NeZero N]
  (F : (ι → ℤ) → Finset (List (ι × Bool)))
  (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

/-- Normalised endpoint gauges identify the root and new averages on an interior bond,
by Bałaban, CMP 98 (1985), p. 31, (89)–(91), and CMP 99 (1985), 75, (1.30).
There are no quantitative constants or branch assumptions. -/
theorem levelFieldN_gaugeTransform_eq_towerNewAverage_of_normalizer
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (v : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (hNC : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      levelGaugeN A L N K v i z * towerNewNormalizer F U₀ W i z = 1)
    {i : ℕ} (hi : i ≤ K) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (h₁ : b.site ∈ levelSites L N K Ω i)
    (h₂ : b.target (Pi.single · 1) ∈ levelSites L N K Ω i) :
    levelFieldN A L N K
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W) i b =
      towerNewAverage F U₀ W i b := by
  rw [levelFieldN_gaugeTransform v W hi, towerNewAverage_eq_gaugeTransform]
  simp only [gaugeTransform_apply, Pi.inv_apply]
  rw [(eq_inv_iff_mul_eq_one).2 (hNC i hi b.site h₁),
    (eq_inv_iff_mul_eq_one).2 (hNC i hi (b.target (Pi.single · 1)) h₂)]

/-- The retained normaliser vanishes at and above the finest level, because there are
no finer retained data in Bałaban, CMP 99 (1985), 75, (1.31). -/
theorem retainedNormaliser_eq_zero_of_le
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A)
    {i : ℕ} (hi : K ≤ i) : retainedNormaliser F U₀ Ω V i = 0 := by
  have hD : retainedDataField U₀ Ω V (i + 1) = levelFieldN A L N K U₀ (i + 1) := by
    funext b
    simp only [retainedDataField, show ¬ i + 1 < K + 1 by omega, ↓reduceDIte]
  funext z
  rw [retainedNormaliser, hD]
  exact relativeLogAverageUnits_self (Pi.single · 1) F L
    (Unitary.toUnits ∘ levelFieldN A L N K U₀ (i + 1)) _

/-- At an endpoint of a retained bond the normalised gauge is the exponential of the
retained-data normaliser, or `1` at a retained site. The finest exterior endpoint is
normalised separately. This is the entering and leaving correction in Bałaban,
CMP 99 (1985), 75, (1.30)–(1.31); the logarithm branch is explicit. -/
theorem toUnits_levelGaugeN_mul_towerNewNormalizer_eq_expUnit_retainedNormaliser
    {M : ℕ} {ϱ r : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    (hF : IsContourChoice F)
    (hlog : ∀ u : unitary A, ‖(u : A) - 1‖ < r →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (v : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A)
    (hNC : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      levelGaugeN A L N K v i z * towerNewNormalizer F U₀ W i z = 1)
    (hV : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      b.1.site ∈ levelSites L N K Ω i →
      b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i →
      towerNewAverage F U₀ W i b.1 = V i b)
    (hrel : ∀ j < K, ∀ y : ι → ZMod (towerSize L N j),
      (∀ x, towerIndex L N (j + 1) j x = y → x ∈ levelSites L N K Ω (j + 1)) →
      ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F U₀ W (j + 1))
            (torusBlockCenter L (towerSize L N j) y) Γ *
          (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ (j + 1))
            (torusBlockCenter L (towerSize L N j) y) Γ)⁻¹ : unitary A) : A) - 1‖ < r)
    (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i))
    (z : ι → ZMod (towerSize L N i)) (hz : z = b.1.site ∨ z = b.1.target (Pi.single · 1))
    (hE : (i : ℕ) = K → z ∉ levelSites L N K Ω i → levelGaugeN A L N K v i z = 1) :
    Unitary.toUnits (levelGaugeN A L N K v i z * towerNewNormalizer F U₀ W i z) =
      expUnit (if z ∈ levelSites L N K Ω i then 0 else retainedNormaliser F U₀ Ω V i z) := by
  by_cases hzi : z ∈ levelSites L N K Ω i
  · rw [ite_eq_left hzi, hNC i (by omega) z hzi, map_one, expUnit_zero]
  rw [ite_eq_right hzi]
  by_cases hi : (i : ℕ) < K
  · have hblk := (mem_levelSites_or_forall_of_mem_retainedBonds hΩ hϱ hi b.2 z hz).resolve_left hzi
    have hTB := towerIndex_succ_self_eq_torusBlockIndex (ι := ι) (L := L) (N := N) (i : ℕ)
    have hc : torusBlockCenter L (towerSize L N i) z ∈
        levelSites L N K Ω ((i : ℕ) + 1) := by
      apply hblk
      exact (hTB _).trans (torusBlockIndex_torusBlockCenter z)
    have hg : levelGaugeN A L N K v i z * towerNewNormalizer F U₀ W i z =
        selfAdjoint.expUnitary (stepNewGauge F L (towerSize L N i)
          (levelFieldN A L N K U₀ ((i : ℕ) + 1))
          (towerNewAverage F U₀ W ((i : ℕ) + 1)) z) := by
      rw [towerNewNormalizer_of_lt F U₀ W hi, levelGaugeN_succ v hi z, ← mul_assoc,
        hNC ((i : ℕ) + 1) (by omega) _ hc, one_mul]
    have hpath (q : ι → ℤ) (hq : q ∈ blockOffsets L) (Γ : List (ι × Bool))
        (hΓ : Γ ∈ F q) :
        pathHolonomy (Pi.single · 1) (towerNewAverage F U₀ W ((i : ℕ) + 1))
            (torusBlockCenter L (towerSize L N i) z) Γ =
          pathHolonomy (Pi.single · 1) (retainedDataField U₀ Ω V ((i : ℕ) + 1))
            (torusBlockCenter L (towerSize L N i) z) Γ := by
      refine pathHolonomy_congr fun l hl ↦ ?_
      obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 ((hF q).2 hΓ)
      obtain ⟨h₁, h₂⟩ :=
        torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hq) hl
      have hs := hblk l.site ((hTB _).trans h₁)
      have ht := hblk (l.target (Pi.single · 1))
        ((hTB _).trans h₂)
      have hb : l ∈ retainedBonds L N K Ω ⟨(i : ℕ) + 1, by omega⟩ :=
        mem_retainedBonds.2 ⟨Or.inl hs,
          notMem_levelInnerSites_of_mem_levelSites hΩ (by omega) hs,
          notMem_levelInnerSites_of_mem_levelSites hΩ (by omega) ht⟩
      rw [hV ⟨(i : ℕ) + 1, by omega⟩ ⟨l, hb⟩ hs ht]
      simp only [retainedDataField, show (i : ℕ) + 1 < K + 1 by omega, ↓reduceDIte, hb]
    have hθ := I_smul_stepNewGauge_eq_of_localLog F hlog
      (levelFieldN A L N K U₀ ((i : ℕ) + 1))
      (towerNewAverage F U₀ W ((i : ℕ) + 1)) z (hrel i hi z hblk)
    apply Units.ext
    rw [hg, Unitary.val_toUnits_apply, selfAdjoint.expUnitary_coe, hθ, coe_expUnit]
    congr 1
    trans relativeLogAverage F L (Pi.single · 1) (levelFieldN A L N K U₀ ((i : ℕ) + 1))
      (retainedDataField U₀ Ω V ((i : ℕ) + 1)) (torusBlockCenter L (towerSize L N i) z)
    · unfold relativeLogAverage contourAverage
      refine Finset.sum_congr rfl fun q hq ↦ congrArg _ (Finset.sum_congr rfl fun Γ hΓ ↦ ?_)
      exact congrArg (fun p : unitary A ↦ ((F q).card : ℝ)⁻¹ • localLog ℂ A
        ((p * (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ ((i : ℕ) + 1))
          (torusBlockCenter L (towerSize L N i) z) Γ)⁻¹ : unitary A) : A)) (hpath q hq Γ hΓ)
    · exact (relativeLogAverageUnits_toUnits (Pi.single · 1) F L
        (levelFieldN A L N K U₀ ((i : ℕ) + 1)) (retainedDataField U₀ Ω V ((i : ℕ) + 1))
        (torusBlockCenter L (towerSize L N i) z)).symm
  · have hiK : (i : ℕ) = K := by omega
    rw [hE hiK hzi, one_mul, towerNewNormalizer_of_le F U₀ W (by omega), Pi.one_apply,
      map_one, retainedNormaliser_eq_zero_of_le F U₀ Ω V (by omega), Pi.zero_apply,
      expUnit_zero]

/-- Under normaliser and finest exterior endpoint normalisation, the root datum of a
gauge transform equals `V` exactly when the new averages equal the group expression in
Bałaban, CMP 99 (1985), 75, (1.31). Interior, entering and leaving bonds are all included.
Only the relative contour logarithms in the preceding retained blocks need a branch. -/
theorem levelFieldN_gaugeTransform_eq_iff_towerNewAverage_eq
    {M : ℕ} {ϱ r : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    (hF : IsContourChoice F)
    (hlog : ∀ u : unitary A, ‖(u : A) - 1‖ < r →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (v : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A)
    (hNC : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      levelGaugeN A L N K v i z * towerNewNormalizer F U₀ W i z = 1)
    (hrel : ∀ j < K, ∀ y : ι → ZMod (towerSize L N j),
      (∀ x, towerIndex L N (j + 1) j x = y → x ∈ levelSites L N K Ω (j + 1)) →
      ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F U₀ W (j + 1))
            (torusBlockCenter L (towerSize L N j) y) Γ *
          (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ (j + 1))
            (torusBlockCenter L (towerSize L N j) y) Γ)⁻¹ : unitary A) : A) - 1‖ < r)
    (hE : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) z,
      (z = b.1.site ∨ z = b.1.target (Pi.single · 1)) → (i : ℕ) = K →
      z ∉ levelSites L N K Ω i → levelGaugeN A L N K v i z = 1) :
    (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      levelFieldN A L N K
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W) i b.1 =
          V i b) ↔
      ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        Unitary.toUnits (towerNewAverage F U₀ W i b.1) =
          expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
            retainedNormaliser F U₀ Ω V i b.1.site)) * Unitary.toUnits (V i b) *
          expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
            retainedNormaliser F U₀ Ω V i (b.1.target (Pi.single · 1))) := by
  let B (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) : Aˣ :=
    expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
      retainedNormaliser F U₀ Ω V i b.1.site)) * Unitary.toUnits (V i b) *
      expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
        retainedNormaliser F U₀ Ω V i (b.1.target (Pi.single · 1)))
  have key
      (hV : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        b.1.site ∈ levelSites L N K Ω i →
        b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i →
        towerNewAverage F U₀ W i b.1 = V i b)
      (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) :
      levelFieldN A L N K
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W) i b.1 =
          V i b ↔ Unitary.toUnits (towerNewAverage F U₀ W i b.1) = B i b := by
    have hs := toUnits_levelGaugeN_mul_towerNewNormalizer_eq_expUnit_retainedNormaliser
      F U₀ hΩ hϱ hF hlog v W V
      hNC hV hrel i b b.1.site (Or.inl rfl) (hE i b _ (Or.inl rfl))
    have ht := toUnits_levelGaugeN_mul_towerNewNormalizer_eq_expUnit_retainedNormaliser
      F U₀ hΩ hϱ hF hlog v W V
      hNC hV hrel i b (b.1.target (Pi.single · 1)) (Or.inr rfl) (hE i b _ (Or.inr rfl))
    have hN : Unitary.toUnits (towerNewAverage F U₀ W i b.1) =
        (Unitary.toUnits (levelGaugeN A L N K v i b.1.site *
          towerNewNormalizer F U₀ W i b.1.site))⁻¹ *
          Unitary.toUnits (levelFieldN A L N K
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W) i b.1) *
          Unitary.toUnits (levelGaugeN A L N K v i (b.1.target (Pi.single · 1)) *
            towerNewNormalizer F U₀ W i (b.1.target (Pi.single · 1))) := by
      rw [towerNewAverage_eq_gaugeTransform, levelFieldN_gaugeTransform v W (by omega)]
      simp only [gaugeTransform_apply, Pi.inv_apply, map_mul, map_inv]
      group
    rw [hs, ht] at hN
    constructor
    · intro h
      rw [hN, h]
      simp only [B, expUnit_neg]
    · intro h
      apply Unitary.toUnits_injective
      rw [hN] at h
      simp only [B, expUnit_neg] at h
      exact mul_left_cancel (mul_right_cancel h)
  constructor
  · intro hdata
    have hV : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        b.1.site ∈ levelSites L N K Ω i →
        b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i →
        towerNewAverage F U₀ W i b.1 = V i b := by
      intro i b hs ht
      exact (levelFieldN_gaugeTransform_eq_towerNewAverage_of_normalizer F U₀ v W hNC
        (by omega) b.1 hs ht).symm.trans (hdata i b)
    exact fun i b ↦ (key hV i b).1 (hdata i b)
  · intro hnew
    have hV : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        b.1.site ∈ levelSites L N K Ω i →
        b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i →
        towerNewAverage F U₀ W i b.1 = V i b := by
      intro i b hs ht
      apply Unitary.toUnits_injective
      simpa only [hs, ht, ↓reduceIte, neg_zero, expUnit_zero, one_mul, mul_one] using hnew i b
    exact fun i b ↦ (key hV i b).2 (hnew i b)

/-- On logarithm branches the real new coordinate equals the corrected datum precisely
when its group-valued new average equals the corrected group expression of Bałaban,
CMP 99 (1985), 75, (1.31). Both logarithm branches are stated explicitly. -/
theorem coe_towerNewCoord_eq_correctedDatum_iff
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A)
    (Y : FineField ι A L N K) (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i))
    {r s : ℝ}
    (hlog : ∀ u : unitary A, ‖(u : A) - 1‖ < r →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (hexp : ∀ a : A, ‖a - 1‖ < s → exp (localLog ℂ A a) = a)
    (hnew : ‖((towerNewAverage F U₀ (twistField U₀ Y) i b.1 *
      (levelFieldN A L N K U₀ i b.1)⁻¹ : unitary A) : A) - 1‖ < min r s)
    (hdata : ‖(expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
        retainedNormaliser F U₀ Ω V i b.1.site)) : A) * (V i b : A) *
      (expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
        retainedNormaliser F U₀ Ω V i (b.1.target (Pi.single · 1))) : A) *
      (((levelFieldN A L N K U₀ i b.1)⁻¹ : unitary A) : A) - 1‖ < s) :
    (towerNewCoord F U₀ i Y b.1 : A) = correctedDatum F U₀ Ω V i b ↔
      Unitary.toUnits (towerNewAverage F U₀ (twistField U₀ Y) i b.1) =
        expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U₀ Ω V i b.1.site)) * Unitary.toUnits (V i b) *
        expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U₀ Ω V i (b.1.target (Pi.single · 1))) := by
  let u := towerNewAverage F U₀ (twistField U₀ Y) i b.1 * (levelFieldN A L N K U₀ i b.1)⁻¹
  let B : Aˣ := expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
      retainedNormaliser F U₀ Ω V i b.1.site)) * Unitary.toUnits (V i b) *
    expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
      retainedNormaliser F U₀ Ω V i (b.1.target (Pi.single · 1)))
  let d := B * Unitary.toUnits (levelFieldN A L N K U₀ i b.1)⁻¹
  have hQ : (towerNewCoord F U₀ i Y b.1 : A) = -(I • localLog ℂ A (u : A)) := by
    rw [hlog u (hnew.trans_le (min_le_left _ _)), smul_smul, I_mul_I,
      neg_one_smul, neg_neg]
    rfl
  have hB : correctedDatum F U₀ Ω V i b = -(I • localLog ℂ A (d : A)) := rfl
  rw [hQ, hB]
  constructor
  · intro h
    have hlogs := smul_right_injective A I_ne_zero (neg_injective h)
    have he : (u : A) = (d : A) := by
      rw [← hexp (u : A) (hnew.trans_le (min_le_right _ _)),
        ← hexp (d : A) hdata, hlogs]
    have he' : Unitary.toUnits (towerNewAverage F U₀ (twistField U₀ Y) i b.1) *
        Unitary.toUnits (levelFieldN A L N K U₀ i b.1)⁻¹ =
          B * Unitary.toUnits (levelFieldN A L N K U₀ i b.1)⁻¹ := by
      exact Units.ext he
    exact mul_right_cancel he'
  · intro h
    have hd : d = Unitary.toUnits u := by
      change B * _ = Unitary.toUnits (_ * _)
      rw [map_mul, map_inv, h]
    rw [hd, Unitary.val_toUnits_apply]

/-- A relatively normalised gauge quotient is `1` at both endpoints of every retained
bond. At entering endpoints the pair recursion reads a finer retained block; at finest
exterior endpoints the gauge is fixed separately. This is the normaliser recursion of
Bałaban, CMP 98 (1985), p. 31, (89)–(91), on the domains of CMP 99 (1985), p. 77, (1.4)–(1.13). -/
theorem towerNormalizerQuotient_eq_one_of_mem_retainedBonds
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    (hF : IsContourChoice F) (w : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (hRC : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      towerNormalizerQuotient F U₀ w W i z = 1)
    (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i))
    (z : ι → ZMod (towerSize L N i)) (hz : z = b.1.site ∨ z = b.1.target (Pi.single · 1))
    (hE : (i : ℕ) = K → z ∉ levelSites L N K Ω i → levelGaugeN A L N K w i z = 1) :
    towerNormalizerQuotient F U₀ w W i z = 1 := by
  by_cases hzi : z ∈ levelSites L N K Ω i
  · exact hRC i (by omega) z hzi
  by_cases hi : (i : ℕ) < K
  · have hblk := (mem_levelSites_or_forall_of_mem_retainedBonds hΩ hϱ hi b.2 z hz).resolve_left hzi
    have hTB := towerIndex_succ_self_eq_torusBlockIndex (ι := ι) (L := L) (N := N) (i : ℕ)
    have hc : torusBlockCenter L (towerSize L N i) z ∈
        levelSites L N K Ω ((i : ℕ) + 1) :=
      hblk _ ((hTB _).trans (torusBlockIndex_torusBlockCenter z))
    have hθ : stepNewGauge F L (towerSize L N i)
        (levelFieldN A L N K U₀ ((i : ℕ) + 1))
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (towerNormalizerQuotient F U₀ w W ((i : ℕ) + 1))
          (towerNewAverage F U₀ W ((i : ℕ) + 1))) z =
        stepNewGauge F L (towerSize L N i) (levelFieldN A L N K U₀ ((i : ℕ) + 1))
          (towerNewAverage F U₀ W ((i : ℕ) + 1)) z := by
      apply stepNewGauge_congr
      intro q hq Γ hΓ
      refine pathHolonomy_congr fun l hl ↦ ?_
      obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 ((hF q).2 hΓ)
      obtain ⟨hs, ht⟩ :=
        torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hq) hl
      change towerNormalizerQuotient F U₀ w W ((i : ℕ) + 1) l.site *
        towerNewAverage F U₀ W ((i : ℕ) + 1) l *
        (towerNormalizerQuotient F U₀ w W ((i : ℕ) + 1)
          (l.target (Pi.single · 1)))⁻¹ = towerNewAverage F U₀ W ((i : ℕ) + 1) l
      have htarget := hRC ((i : ℕ) + 1) (by omega) _ (hblk _ ((hTB _).trans ht))
      change towerNormalizerQuotient F U₀ w W ((i : ℕ) + 1)
        (l.target (Pi.single · 1)) = 1 at htarget
      rw [hRC ((i : ℕ) + 1) (by omega) _ (hblk _ ((hTB _).trans hs)),
        htarget,
        inv_one, one_mul, mul_one]
    have hrec := congrFun (towerNormalizerQuotient_succ F U₀ w W hi) z
    change towerNormalizerQuotient F U₀ w W i z =
      (selfAdjoint.expUnitary (stepNewGauge F L (towerSize L N i)
        (levelFieldN A L N K U₀ ((i : ℕ) + 1))
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (towerNormalizerQuotient F U₀ w W ((i : ℕ) + 1))
          (towerNewAverage F U₀ W ((i : ℕ) + 1))) z))⁻¹ *
        towerNormalizerQuotient F U₀ w W ((i : ℕ) + 1)
          (torusBlockCenter L (towerSize L N i) z) *
        selfAdjoint.expUnitary (stepNewGauge F L (towerSize L N i)
          (levelFieldN A L N K U₀ ((i : ℕ) + 1))
          (towerNewAverage F U₀ W ((i : ℕ) + 1)) z) at hrec
    rw [hθ, hRC ((i : ℕ) + 1) (by omega) _ hc, mul_one, inv_mul_cancel] at hrec
    exact hrec
  · have hle : K ≤ (i : ℕ) := by omega
    simp only [towerNormalizerQuotient, Pi.mul_apply,
      towerNewNormalizer_of_le F U₀ _ hle, Pi.one_apply, inv_one, one_mul, mul_one]
    exact hE (by omega) hzi

/-- Relative normalisation preserves the new data on every retained bond, including
entering and leaving bonds. Finest exterior endpoints are fixed separately. This is
gauge covariance of Bałaban's new averages, CMP 98 (1985), p. 31, (89)–(91). -/
theorem towerNewAverage_gaugeTransform_eq_of_relative_normalizer
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    (hF : IsContourChoice F) (w : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (hRC : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      towerNormalizerQuotient F U₀ w W i z = 1)
    (hE : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) z,
      (z = b.1.site ∨ z = b.1.target (Pi.single · 1)) → (i : ℕ) = K →
      z ∉ levelSites L N K Ω i → levelGaugeN A L N K w i z = 1)
    (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) :
    towerNewAverage F U₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w W) i b.1 =
      towerNewAverage F U₀ W i b.1 := by
  have h := congrFun (towerNewAverage_gaugeTransform F U₀ w W (show (i : ℕ) ≤ K by omega)) b.1
  change towerNewAverage F U₀
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w W) i b.1 =
    towerNormalizerQuotient F U₀ w W i b.1.site * towerNewAverage F U₀ W i b.1 *
      (towerNormalizerQuotient F U₀ w W i (b.1.target (Pi.single · 1)))⁻¹ at h
  rw [towerNormalizerQuotient_eq_one_of_mem_retainedBonds F U₀ hΩ hϱ hF w W hRC i b _
      (Or.inl rfl) (hE i b _ (Or.inl rfl)),
    towerNormalizerQuotient_eq_one_of_mem_retainedBonds F U₀ hΩ hϱ hF w W hRC i b _
      (Or.inr rfl) (hE i b _ (Or.inr rfl)), inv_one, one_mul, mul_one] at h
  exact h

omit [NeZero L] [NeZero N] in
/-- Composing a normalised return by the inverse of another gauge multiplies its
normaliser product by the inverse quotient, with this noncommutative order. This
follows from Bałaban's normaliser identity, CMP 98 (1985), p. 31, (89)–(91). -/
theorem levelGaugeN_mul_inv_mul_towerNewNormalizer_eq
    (v w : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (hi : i ≤ K) (z : ι → ZMod (towerSize L N i)) :
    levelGaugeN A L N K (v * w⁻¹) i z * towerNewNormalizer F U₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w W) i z =
      (levelGaugeN A L N K v i z * towerNewNormalizer F U₀ W i z) *
        (towerNormalizerQuotient F U₀ w W i z)⁻¹ := by
  rw [levelGaugeN_eq _ hi, levelGaugeN_eq _ hi]
  simp only [towerNormalizerQuotient, Pi.mul_apply, Pi.inv_apply, levelGaugeN_eq _ hi]
  group

omit [NeZero L] [NeZero N] in
/-- Normaliser normalisation is preserved when a relatively normalised gauge is
removed from the return gauge, as in Bałaban, CMP 98 (1985), p. 31, (89)–(91). -/
theorem normalizerCondition_comp
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (v w : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (hNC : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      levelGaugeN A L N K v i z * towerNewNormalizer F U₀ W i z = 1)
    (hRC : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      towerNormalizerQuotient F U₀ w W i z = 1) :
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (v * w⁻¹)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w W) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W) ∧
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      levelGaugeN A L N K (v * w⁻¹) i z * towerNewNormalizer F U₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w W) i z = 1) ∧
    (∀ x, v x = 1 → w x = 1 → (v * w⁻¹) x = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← gaugeTransform_mul, inv_mul_cancel_right]
  · intro i hi z hz
    rw [levelGaugeN_mul_inv_mul_towerNewNormalizer_eq F U₀ v w W hi z,
      hNC i hi z hz, hRC i hi z hz, inv_one, mul_one]
  · intro x hv hw
    simp only [Pi.mul_apply, Pi.inv_apply, hv, hw, inv_one, mul_one]

end LatticeGauge

/-- info:
'LatticeGauge.levelFieldN_gaugeTransform_eq_towerNewAverage_of_normalizer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelFieldN_gaugeTransform_eq_towerNewAverage_of_normalizer

/-- info:
'LatticeGauge.retainedNormaliser_eq_zero_of_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.retainedNormaliser_eq_zero_of_le

/-- info:
'LatticeGauge.toUnits_levelGaugeN_mul_towerNewNormalizer_eq_expUnit_retainedNormaliser' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toUnits_levelGaugeN_mul_towerNewNormalizer_eq_expUnit_retainedNormaliser

/-- info:
'LatticeGauge.levelFieldN_gaugeTransform_eq_iff_towerNewAverage_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelFieldN_gaugeTransform_eq_iff_towerNewAverage_eq

/-- info:
'LatticeGauge.coe_towerNewCoord_eq_correctedDatum_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_towerNewCoord_eq_correctedDatum_iff

/-- info:
'LatticeGauge.towerNormalizerQuotient_eq_one_of_mem_retainedBonds' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNormalizerQuotient_eq_one_of_mem_retainedBonds

/-- info:
'LatticeGauge.towerNewAverage_gaugeTransform_eq_of_relative_normalizer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewAverage_gaugeTransform_eq_of_relative_normalizer

/-- info:
'LatticeGauge.levelGaugeN_mul_inv_mul_towerNewNormalizer_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelGaugeN_mul_inv_mul_towerNewNormalizer_eq

/-- info:
'LatticeGauge.normalizerCondition_comp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalizerCondition_comp
