/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataUnitary
public import GibbsMeasure.Model.LatticeGauge.NewAverageNormaliser
public import GibbsMeasure.Model.LatticeGauge.NewAverageTransfer

/-!
# Normalisers on the relative averaged slice

The normalisers equal `1` on the chain domains for fields satisfying the offsetwise
barycentre condition on relative contour variables. Consequently the new and root
averages agree on bonds with both endpoints in the chain domain. The argument keeps
barycentres of ratios distinct from ratios of barycentres.
-/

@[expose] public section

open Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- Every finer site of a domain block lies in the preceding chain domain, because the
domains are nested unions of blocks. This is the block geometry of Bałaban,
CMP 99 (1985), p. 77, (1.4)–(1.6). -/
theorem mem_domainCoarseSites_succ_of_torusBlockIndex_mem
    {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ} (hi : i < K)
    (x : ι → ZMod (towerSize L N (i + 1)))
    (hx : torusBlockIndex L (towerSize L N i) x ∈ domainCoarseSites Ω i) :
    x ∈ domainCoarseSites Ω (i + 1) := by
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx
  let z := levelEmbedN L N K (i + 1) x
  have hz : towerIndex L N K (i + 1) z = x := towerIndex_levelEmbedN hi x
  have hidx : towerIndex L N K i y = towerIndex L N K i z := by
    rw [hyx, ← torusBlockIndex_towerIndex_succ hi z, hz]
  have hzΩ := hΩ.mem_of_towerIndex_eq hi.le le_rfl (Nat.sub_le K i) hidx hy
  exact Finset.mem_image.2 ⟨z, hΩ.antitone_le (by omega) (by omega) hzΩ, hz⟩

/-- On the relative averaged slice the normaliser is `1` on every chain domain, as in
Bałaban, CMP 98 (1985), pp. 31–32, (89)–(91), (105). The radius is chosen before the block factor,
volume, depth, domains and fields. Small tower loops identify the unitary and special
unitary root averages. The new and root averages agree on bonds with two chain-domain
endpoints, and the identity gauge satisfies normaliser normalisation at retained sites. -/
theorem exists_towerNewNormalizer_eq_one_of_isDomainRelativeAxial :
    ∃ r₀ > 0, ∀ (L : ℕ) [NeZero L] {r : ℝ}, 0 < r → r ≤ r₀ →
      ∀ (N K M : ℕ) [NeZero N] (ϱ : ℝ)
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K M ϱ Ω → ∀ (U₀ U : LevelField ι n L N K),
        let Y₀ := toUnitaryLevelField (L := L) (N := N) (m := K) U₀
        let Y := toUnitaryLevelField (L := L) (N := N) (m := K) U
        (∀ X ∈ ({U₀, U} : Set (LevelField ι n L N K)), ∀ j < K,
          ∀ z ∈ domainCoarseSites Ω j, ∀ q ∈ blockOffsets L, ∀ Γ ∈ contourFamily q,
          ∀ b ∈ pathLinks (Pi.single · 1) (torusBlockCenter L (towerSize L N j) z) Γ,
          ∀ k, j + 1 ≤ k → k < K →
          ∀ c : LatticeLink (ι → ZMod (towerSize L N k)) ι,
          (towerIndex L N k (j + 1) c.site = b.site ∨
            towerIndex L N k (j + 1) c.site = b.site + Pi.single b.dir 1) →
          (towerIndex L N k (j + 1) (c.site + Pi.single c.dir 1) = b.site ∨
            towerIndex L N k (j + 1) (c.site + Pi.single c.dir 1) =
              b.site + Pi.single b.dir 1) → ∀ t ∈ loopIndex (ι := ι) L,
            ‖((pathHolonomy (Pi.single · 1)
              (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField X) (k + 1))
              (torusBlockCenter L (towerSize L N k) c.site)
              (blockLoopWord L c.dir t.2.1 t.2.2) : unitary (Matrix n n ℂ)) :
                Matrix n n ℂ) - 1‖ < 2 / Fintype.card n) →
        IsDomainRelativeAxial r Ω U₀ U →
        (∀ i ≤ K, ∀ z ∈ domainCoarseSites Ω i,
          towerNewNormalizer (L := L) (N := N) (K := K) contourFamily Y₀
            Y i z = 1) ∧
        (∀ i ≤ K, ∀ b : LatticeLink (ι → ZMod (towerSize L N i)) ι,
          b.site ∈ domainCoarseSites Ω i →
          b.target (Pi.single · 1) ∈ domainCoarseSites Ω i →
          towerNewAverage (L := L) (N := N) (K := K) contourFamily
            Y₀ Y i b =
            levelFieldN (Matrix n n ℂ) L N K Y i b) ∧
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
          levelGaugeN (Matrix n n ℂ) L N K 1 i z *
            towerNewNormalizer (L := L) (N := N) (K := K) contourFamily Y₀
              Y i z = 1) := by
  obtain ⟨r₀, hr₀, hmean⟩ :=
    exists_forall_contourAverage_localLog_relative_eq_zero (ι := ι) (Matrix n n ℂ)
  refine ⟨r₀, hr₀, ?_⟩
  intro L _ r hr hrr N K M _ ϱ Ω hΩ U₀ U
  dsimp only
  intro hloop hax
  have hzero (j : ℕ) (hj : j < K) (z : ι → ZMod (towerSize L N j))
      (hz : z ∈ domainCoarseSites Ω j) :
      stepNewGauge contourFamily L (towerSize L N j)
        (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U₀) (j + 1))
        (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) (j + 1)) z = 0 := by
    have hm := hmean L hrr (Pi.single · 1)
      (toUnitaryField (L := L) (N := towerSize L N j) (finestAverage L N (j + 1) U₀))
      (toUnitaryField (L := L) (N := towerSize L N j) (finestAverage L N (j + 1) U))
      (torusBlockCenter L (towerSize L N j) z)
      (fun q hq ↦ hax.isExpBarycenter_of_mem_blockOffsets hr hj hz hq)
    change relativeLogAverage contourFamily L (Pi.single · 1)
      (toUnitaryLevelField (m := j + 1) (fun b ↦ finestAverage L N (j + 1) U₀ b))
      (toUnitaryLevelField (m := j + 1) (fun b ↦ finestAverage L N (j + 1) U b))
      (torusBlockCenter L (towerSize L N j) z) = 0 at hm
    have hpath (X : LevelField ι n L N K)
        (hX : X ∈ ({U₀, U} : Set (LevelField ι n L N K)))
        (q : ι → ℤ) (hq : q ∈ blockOffsets L) (Γ : List (ι × Bool))
        (hΓ : Γ ∈ contourFamily q) :
        pathHolonomy (Pi.single · 1)
            (toUnitaryLevelField (m := j + 1) (fun b ↦ finestAverage L N (j + 1) X b))
            (torusBlockCenter L (towerSize L N j) z) Γ =
          pathHolonomy (Pi.single · 1)
            (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField X) (j + 1))
            (torusBlockCenter L (towerSize L N j) z) Γ :=
      pathHolonomy_congr fun b hb ↦
        toUnitary_finestAverage_eq_levelFieldN X (by omega) b
          (hloop X hX j hj z hz q hq Γ hΓ b hb)
    have hmean' : relativeLogAverage contourFamily L (Pi.single · 1)
        (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U₀) (j + 1))
        (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) (j + 1))
        (torusBlockCenter L (towerSize L N j) z) = 0 := by
      rw [← hm]
      unfold relativeLogAverage contourAverage
      refine Finset.sum_congr rfl fun q hq ↦ congrArg _
        (Finset.sum_congr rfl fun Γ hΓ ↦ ?_)
      exact congrArg (fun p : unitary (Matrix n n ℂ) ↦
        ((contourFamily q).card : ℝ)⁻¹ • localLog ℂ (Matrix n n ℂ) p)
        (congrArg₂ (fun p q : unitary (Matrix n n ℂ) ↦ p * q⁻¹)
          (hpath U (by simp) q hq Γ hΓ).symm
          (hpath U₀ (by simp) q hq Γ hΓ).symm)
    have he := congrArg (fun a : Matrix n n ℂ ↦
      selfAdjointPartL ℝ (Matrix n n ℂ) (-(I • a))) hmean'
    have he' : selfAdjointPartL ℝ (Matrix n n ℂ)
        (-(I • relativeLogAverage contourFamily L (Pi.single · 1)
          (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U₀) (j + 1))
          (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) (j + 1))
          (torusBlockCenter L (towerSize L N j) z))) = 0 := by
      simpa only [smul_zero, neg_zero, map_zero] using he
    convert he' using 1
    rfl
  have hnorm := towerNewNormalizer_eq_one_of_stepNewGauge_eq_zero contourFamily
    isContourChoice_contourFamily (toUnitaryLevelField U₀) (toUnitaryLevelField U)
    (fun i ↦ domainCoarseSites Ω i)
    (fun i hi x hx ↦ mem_domainCoarseSites_succ_of_torusBlockIndex_mem hΩ hi x hx) hzero
  refine ⟨hnorm, ?_, ?_⟩
  · intro i hi b hs ht
    rw [towerNewAverage_eq_gaugeTransform]
    simp only [gaugeTransform_apply, Pi.inv_apply, hnorm i hi _ hs,
      hnorm i hi _ ht, inv_one, one_mul, mul_one]
  · intro i hi z hz
    have hz' : z ∈ domainCoarseSites Ω i := by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨hx0, hxl⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_image_of_mem _
        ((hΩ.mem_iff_le_layer (Nat.sub_le K i) hx0).2 hxl.ge)
    rw [hnorm i hi z hz', mul_one, levelGaugeN_eq _ hi]
    rfl

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.mem_domainCoarseSites_succ_of_torusBlockIndex_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mem_domainCoarseSites_succ_of_torusBlockIndex_mem

/-- info:
'LatticeGauge.LargeField.exists_towerNewNormalizer_eq_one_of_isDomainRelativeAxial' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_towerNewNormalizer_eq_one_of_isDomainRelativeAxial
