/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedNormaliser
public import GibbsMeasure.Model.LatticeGauge.CorrectedDatumBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthInduction
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataSubmersion
public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnCone
public import GibbsMeasure.Model.LatticeGauge.LargeField.RetainedConeBranch

/-!
# Retained data in the normalised gauge

The logarithms on a block of retained sites only read interior bonds. Thus the
mixed-data error controls the logarithm branch even at a crossing of layers.
The special unitary comparison uses loops of the special unitary tower itself.
-/

@[expose] public section

open Finset Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ

/-- At small curvature the unitary tower reads the actual special unitary mixed data
on every retained bond, including those with only one retained endpoint. -/
theorem exists_toUnitary_mixedData_eq_levelFieldN_of_plaquette [Nonempty n] (hL : 2 ≤ L) :
    ∃ ε > 0, ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    IsDomainSequence L N K M ϱ Ω → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
    ∀ (U : LevelField ι n L N K) (α : ℝ), 0 ≤ α → α ≤ ε →
    (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) : A) - 1‖ ≤
        α * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω q) ^ 2) →
    ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      Matrix.specialUnitaryGroup.toUnitary (mixedData Ω U i b) =
        levelFieldN A L N K (toUnitaryLevelField U) i b.1 := by
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨ε, hε, H⟩ :=
    exists_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_lt_of_mem_retainedBonds
      (ι := ι) (n := n) hL (r := 2 / Fintype.card n) (by positivity)
  refine ⟨ε, hε, ?_⟩
  intro N K M _ ϱ Ω hΩ hϱ U α hα hαε hU i b
  let S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι) := fun j ↦
    {c | (towerIndex L N j i c.site = b.1.site ∨
      towerIndex L N j i c.site = b.1.site + Pi.single b.1.dir 1) ∧
    (towerIndex L N j i (c.site + Pi.single c.dir 1) = b.1.site ∨
      towerIndex L N j i (c.site + Pi.single c.dir 1) = b.1.site + Pi.single b.1.dir 1)}
  exact toUnitary_finestAverage_eq_levelFieldN_of_cone U (i := i) S
    (fun _ hij _ _ hc _ hl ↦ towerIndex_mem_pair_of_mem_blockAverageReadLinks hij hc.1 hc.2 hl)
    (fun j hij hj c hc ↦ H N K M ϱ Ω hΩ hϱ U α hα hαε hU i b j hij hj c hc.1 hc.2)
    i le_rfl i.is_le b.1 ⟨Or.inl (towerIndex_self _), Or.inr (towerIndex_self _)⟩

/-- On a torus-rooted tower both endpoints of a retained finest bond are retained
sites. This eliminates the exterior gauge condition at the only level without
a finer block. -/
theorem mem_levelSites_of_mem_retainedBonds_last {N K M : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ)
    (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) (z : ι → ZMod (towerSize L N i))
    (hz : z = b.1.site ∨ z = b.1.target (Pi.single · 1)) (hi : (i : ℕ) = K) :
    z ∈ levelSites L N K Ω i := by
  have hn : z ∉ levelInnerSites L N K Ω i := by
    rcases hz with rfl | rfl
    · exact (mem_retainedBonds.mp b.2).2.1
    · exact (mem_retainedBonds.mp b.2).2.2
  obtain rfl : i = Fin.last K := Fin.ext hi
  have hs := mem_levelSites_towerIndex_iff hΩ le_rfl z
  have ht := mem_levelInnerSites_towerIndex_iff hΩ le_rfl z
  rw [towerIndex_self, hroot, Nat.sub_self] at hs ht
  exact hs.mpr ⟨mem_univ _, Nat.eq_zero_of_not_pos fun h ↦ hn (ht.mpr ⟨mem_univ _, h⟩)⟩

variable (B : Type*) [CStarAlgebra B]

/-- Uniform control of the corrected datum. The input is the uncorrected difference
of the retained levels of a gauge transform. The equality identifies the group
element before taking its logarithm, so both boundary factors are accounted for. -/
theorem exists_norm_correctedDatum_lt_of_normaliser (hL : 2 ≤ L) :
    ∃ δ > 0, ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
    ∀ F, IsContourChoice (ι := ι) F →
    ∀ (W V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B)
      (v : (ι → ZMod (towerSize L N K)) → unitary B) (β : ℝ), 0 ≤ β → β ≤ δ →
    let U := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V
    let D := fun (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) ↦ levelFieldN B L N K U i b.1
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      v (towerLift L N K i z) * towerNewNormalizer F W V i z = 1) →
    (∀ i b, ‖(D i b : B) - levelFieldN B L N K W i b.1‖ < β) →
    ∀ i b, ‖correctedDatum F W Ω D i b‖ < 2 * Fintype.card ι * L * β ∧
      -(I • localLog ℂ B ((towerNewAverage F W V i b.1 : B) *
        (((levelFieldN B L N K W i b.1)⁻¹ : unitary B) : B))) = correctedDatum F W Ω D i b := by
  obtain ⟨r, hr, -, hlog⟩ := exists_ball_localLog_unitary B
  obtain ⟨δ, hδ, H⟩ := exists_norm_correctedDatum_lt (ι := ι) B L hL
  let d := ((Fintype.card ι * L : ℕ) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨min δ (r / (d + 1)), lt_min hδ (by positivity), ?_⟩
  intro N K M _ ϱ Ω hΩ hroot hϱ F hF W V v β hβ hsmall U D hnc hD
  have hNC := levelGaugeN_mul_towerNewNormalizer_eq_one_of_towerLift F W V v
    (S := levelSites L N K Ω) hnc
  have hdr : d * β < r := by
    have hh := (le_div_iff₀ (show 0 < d + 1 by positivity)).mp
      (hsmall.trans (min_le_right _ _))
    rcases hβ.eq_or_lt with h | h
    · rwa [← h, mul_zero]
    linarith only [hh, h]
  have hE (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) z
      (hz : z = b.1.site ∨ z = b.1.target (Pi.single · 1)) (hi : (i : ℕ) = K)
      (hne : z ∉ levelSites L N K Ω i) : levelGaugeN B L N K v i z = 1 := by
    exact (hne (mem_levelSites_of_mem_retainedBonds_last hΩ hroot i b z hz hi)).elim
  have heq := (levelFieldN_gaugeTransform_eq_iff_towerNewAverage_eq F W hΩ hϱ hF hlog
    v V D hNC (fun j hj y hy _ hq _ hΓ ↦
      (norm_pathHolonomy_towerNewAverage_mul_inv_sub_one_le hF W V y hβ
        (fun l h₁ h₂ ↦ by
          have ht := towerIndex_succ_self_eq_torusBlockIndex (ι := ι) (L := L) (N := N) j
          have hs := hy l.site ((ht _).trans h₁)
          have he := hy (l.target (Pi.single · 1)) ((ht _).trans h₂)
          have hb : l ∈ retainedBonds L N K Ω ⟨j + 1, by omega⟩ := mem_retainedBonds.mpr
            ⟨Or.inl hs, notMem_levelInnerSites_of_mem_levelSites hΩ hj hs,
              notMem_levelInnerSites_of_mem_levelSites hΩ hj he⟩
          rw [← levelFieldN_gaugeTransform_eq_towerNewAverage_of_normalizer F W v V hNC hj l hs he]
          exact (hD ⟨j + 1, by omega⟩ ⟨l, hb⟩).le) hq hΓ).trans_lt hdr) hE).mp
    (fun _ _ ↦ rfl)
  intro i b
  refine ⟨H β (hsmall.trans (min_le_left _ _)) F hF N K W Ω D hD i b, ?_⟩
  unfold correctedDatum
  rw [← Unitary.val_toUnits_apply (towerNewAverage F W V i b.1), heq i b]
  rfl

end LatticeGauge.LargeField
