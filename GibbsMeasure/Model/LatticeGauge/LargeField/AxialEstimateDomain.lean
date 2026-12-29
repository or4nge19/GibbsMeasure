/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Field.GeomSum
public import GibbsMeasure.Model.LatticeGauge.AxialEstimateRelativeMean
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCoarseSites
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvature

/-!
# The axial-gauge estimate on a domain sequence, at every level

T. Bałaban, CMP 99 (1985), 75, Lemma 1, iterated over all levels of a domain sequence, including
the bonds across the boundaries of the domains (the estimate (1.65)). For two fields on the
relative averaged axial slice (`IsDomainRelativeAxial`) whose mixed data are within `a₁`, and whose
averages of level `j + 1` have their plaquettes over two neighbouring blocks of level `j` lying in
`Ω_J` within `a₀ L^{-2(J - (K - j - 1))}`, every link of level `i` with an end point in a block of
`Ω_{K-i}` has its averages within `(1 + L + d L) a₁ + 256 (d + 1)³ L³ a₀ / (1 - L⁻²)`, for the
separation `ϱ ≥ (d + 1) L`. On the regularity class the plaquette stencil is CMP 98 Proposition 2
(`AxialEstimateDomainClass`).

* `norm_finestAverage_succ_sub_le_of_mem_of_mem`: one step inside the chain domain (Lemma 1).
* `norm_finestAverage_succ_sub_le_of_mem_of_notMem` and its mirror: one step across the boundary
  of the chain domain, from the mixed data alone.
* `exists_norm_finestAverage_sub_le_of_isDomainRelativeAxial`: the iteration, with the number of
  steps above each link.
* `norm_finestAverage_sub_le_of_isDomainRelativeAxial`: the estimate at every level.

The iteration runs from the coarsest level down. A bond with both blocks in the chain domain
reads the coarse link of its first block (Lemma 1, `AxialEstimateLocal`); a bond crossing the
boundary reads a retained coarse link and the retained links inside the outer block
(`AxialEstimateRelativeMean`); every other bond is retained. The plaquette bounds of the steps
above a bond decay geometrically, since all of them lie over the two blocks of the link where the
chain of steps starts.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The average on level `i` is the block average of the average on level `i + 1`**, on every
link (`finestAverage_succ`). -/
theorem finestAverage_apply_eq_torusSpecialUnitaryBlockAverageMap {L N K : ℕ} [NeZero L]
    [NeZero N] {i : ℕ} (hi : i < K) (U : LevelField ι n L N K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    finestAverage L N i U c =
      torusSpecialUnitaryBlockAverageMap L (towerSize L N i) (finestAverage L N (i + 1) U) c :=
  congrFun (finestAverage_succ hi U) c

/-- **The data bound at a retained bond**: closeness of the mixed data is closeness of the
averages on the retained bonds. -/
theorem norm_finestAverage_sub_le_of_mem_retainedBonds {L N K : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {a₁ : ℝ} {U₀ U : LevelField ι n L N K}
    (hdata : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(mixedData Ω U i b : Matrix n n ℂ) - mixedData Ω U₀ i b‖ ≤ a₁)
    {i : ℕ} (hi : i ≤ K) {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b ∈ retainedBonds L N K Ω ⟨i, by omega⟩) :
    ‖(finestAverage L N i U b : Matrix n n ℂ) - finestAverage L N i U₀ b‖ ≤ a₁ :=
  hdata ⟨i, by omega⟩ ⟨b, hb⟩

/-- The curvature coefficient of the local barycentric Lemma 1 is at most `256 (D + 1)³ R³`. -/
theorem barycentricAxial_coefficient_le (D R : ℝ) (hD : 0 ≤ D) (hR : 1 ≤ R) :
    Real.pi * (2 * (D + 1) * R) ^ 2 + 2 * (2 * D * R + R + 1) ^ 2 + 16 * (2 * D * R) ^ 2 ≤
      256 * (D + 1) ^ 3 * R ^ 3 := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hDR : 0 ≤ D * R := mul_nonneg hD hR0
  have hE : (2 * D * R + R + 1) ^ 2 ≤ (2 * (D + 1) * R) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hDR, hR0]) (by linarith only [hR]) 2
  have hD2 : (2 * D * R) ^ 2 ≤ (2 * (D + 1) * R) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hDR]) (by linarith only [hR0]) 2
  have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg (2 * (D + 1) * R))
  have hY : 0 ≤ (D + 1) ^ 2 * R ^ 2 := by positivity
  have hZ : 1 ≤ (D + 1) * R := by nlinarith only [hR, hDR]
  have hm : (D + 1) ^ 2 * R ^ 2 ≤ (D + 1) ^ 2 * R ^ 2 * ((D + 1) * R) :=
    le_mul_of_one_le_right hY hZ
  nlinarith only [hE, hD2, hpi, hm, hY]

/-- **CMP 99a Lemma 1 in the averaged axial gauge, locally, with the constant
`256 (d + 1)³ L³`** (`norm_sub_le_of_torusSpecialUnitaryBarycentricAxial_of_blocks`). -/
theorem norm_sub_le_of_barycentricAxial_of_blocks {L N : ℕ} [NeZero L] [NeZero N] {r δ a : ℝ}
    (hr : r ≤ 1 / 4) {W₀ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (x : ι → ZMod (L * N)) (μ : ι)
    (hax : ∀ x' ∈ ({x, x + Pi.single μ 1} : Set (ι → ZMod (L * N))),
      x' ∉ Set.range (torusBlockCenter L N) →
      NormedSpace.IsExpBarycenter r (fun Γ : contourFamily (torusBlockOffset L N x') ↦
        ((relativeContourVariable W₀ W x' Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1)
    (hp₀ : IsPlaquetteBoundOver L N {torusBlockIndex L N x, torusBlockIndex L N x + Pi.single μ 1}
      δ (toUnitaryField W₀))
    (hp : IsPlaquetteBoundOver L N {torusBlockIndex L N x, torusBlockIndex L N x + Pi.single μ 1}
      δ (toUnitaryField W)) (hδ : 0 ≤ δ)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    (hM : ‖((torusSpecialUnitaryBlockAverageMap L N W ⟨torusBlockIndex L N x, μ⟩ :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
        torusSpecialUnitaryBlockAverageMap L N W₀ ⟨torusBlockIndex L N x, μ⟩‖ ≤ a) :
    ‖((W ⟨x, μ⟩ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - W₀ ⟨x, μ⟩‖ ≤
      a + 256 * (Fintype.card ι + 1 : ℝ) ^ 3 * (L : ℝ) ^ 3 * δ := by
  have h := norm_sub_le_of_torusSpecialUnitaryBarycentricAxial_of_blocks hr x μ hax hp₀ hp hδ
    hn hM
  have hc : Real.pi * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 +
      2 * ((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2 +
      16 * ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 ≤
        256 * (Fintype.card ι + 1 : ℝ) ^ 3 * (L : ℝ) ^ 3 := by
    push_cast
    exact barycentricAxial_coefficient_le _ _ (Nat.cast_nonneg _)
      (by exact_mod_cast NeZero.one_le)
  calc _ ≤ _ := h
    _ = a + (Real.pi * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 +
        2 * ((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2 +
        16 * ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2) * δ := by ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hc hδ]

/-- **One step of the iteration inside the chain domain** (CMP 99 (1985), Lemma 1 and (1.65)):
if both blocks of a link of level `i + 1` lie in the domain `Ω_{K-i}` of the step creating level
`i`, the averages on the link are within `a + 256 (d + 1)³ L³ δ` when those on the coarse link of
its first block are within `a` and the plaquettes over the two blocks of that coarse link within
`δ`. -/
theorem norm_finestAverage_succ_sub_le_of_mem_of_mem {L N K : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {r δ a : ℝ} (hr : r ≤ 1 / 4) (hδ : 0 ≤ δ)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    {U₀ U : LevelField ι n L N K} (hax : IsDomainRelativeAxial r Ω U₀ U) {i : ℕ} (hi : i < K)
    (c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι)
    (hs : torusBlockIndex L (towerSize L N i) c.site ∈ domainCoarseSites Ω i)
    (ht : torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1)) ∈ domainCoarseSites Ω i)
    (hp₀ : IsPlaquetteBoundOver L (towerSize L N i) {torusBlockIndex L (towerSize L N i) c.site,
      torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1} δ
        (toUnitaryField (finestAverage L N (i + 1) U₀)))
    (hp : IsPlaquetteBoundOver L (towerSize L N i) {torusBlockIndex L (towerSize L N i) c.site,
      torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1} δ
        (toUnitaryField (finestAverage L N (i + 1) U)))
    (hM : ‖(finestAverage L N i U ⟨torusBlockIndex L (towerSize L N i) c.site, c.dir⟩ :
      Matrix n n ℂ) - finestAverage L N i U₀ ⟨torusBlockIndex L (towerSize L N i) c.site, c.dir⟩‖
        ≤ a) :
    ‖(finestAverage L N (i + 1) U c : Matrix n n ℂ) - finestAverage L N (i + 1) U₀ c‖ ≤
      a + 256 * (Fintype.card ι + 1 : ℝ) ^ 3 * (L : ℝ) ^ 3 * δ := by
  rw [finestAverage_apply_eq_torusSpecialUnitaryBlockAverageMap hi U,
    finestAverage_apply_eq_torusSpecialUnitaryBlockAverageMap hi U₀] at hM
  refine norm_sub_le_of_barycentricAxial_of_blocks (L := L) (N := towerSize L N i) hr
    (W₀ := finestAverage L N (i + 1) U₀) (W := finestAverage L N (i + 1) U) c.site c.dir
    (fun x' hx' hc ↦ ?_) hp₀ hp hδ hn hM
  rcases hx' with h | h
  · subst h
    exact hax i hi c.site hc hs
  · rw [Set.mem_singleton_iff] at h
    subst h
    exact hax i hi _ hc ht

/-- **One step of the iteration across the boundary of the chain domain, leaving it**
(CMP 99 (1985), pp. 80–82 and (1.65), the bonds across `∂Ω_{K-i}`): if the first block of a
link of level `i + 1` lies in `Ω_{K-i}` and the second does not, the averages on the link are
within `(1 + L + d L) a₁ + 256 (d + 1)³ L³ δ`, from the mixed data alone. -/
theorem norm_finestAverage_succ_sub_le_of_mem_of_notMem {L N K M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ) {r δ a₁ : ℝ} (hr : r ≤ 1 / 4) (hδ : 0 ≤ δ)
    (ha₁ : 0 ≤ a₁)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    {U₀ U : LevelField ι n L N K} (hax : IsDomainRelativeAxial r Ω U₀ U)
    (hdata : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(mixedData Ω U i b : Matrix n n ℂ) - mixedData Ω U₀ i b‖ ≤ a₁)
    {i : ℕ} (hi : i < K) (c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι)
    (hs : torusBlockIndex L (towerSize L N i) c.site ∈ domainCoarseSites Ω i)
    (ht : torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1)) ∉ domainCoarseSites Ω i)
    (hp₀ : IsPlaquetteBoundOver L (towerSize L N i) {torusBlockIndex L (towerSize L N i) c.site,
      torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1} δ
        (toUnitaryField (finestAverage L N (i + 1) U₀)))
    (hp : IsPlaquetteBoundOver L (towerSize L N i) {torusBlockIndex L (towerSize L N i) c.site,
      torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1} δ
        (toUnitaryField (finestAverage L N (i + 1) U))) :
    ‖(finestAverage L N (i + 1) U c : Matrix n n ℂ) - finestAverage L N (i + 1) U₀ c‖ ≤
      a₁ + (L + Fintype.card ι * L : ℕ) * a₁ +
        256 * (Fintype.card ι + 1 : ℝ) ^ 3 * (L : ℝ) ^ 3 * δ := by
  have hϱ₁ : (Fintype.card ι : ℝ) + 1 ≤ ϱ :=
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast NeZero.one_le)).trans hϱ
  have hz' := (torusBlockIndex_target_eq_or c).resolve_left fun h ↦ ht (h ▸ hs)
  have hzz : torusDist (torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1)))
      (torusBlockIndex L (towerSize L N i) c.site) ≤ 1 := by
    rw [hz', torusDist_comm]
    exact torusDist_add_single_le _ _
  have hret : (⟨torusBlockIndex L (towerSize L N i) c.site, c.dir⟩ :
      LatticeLink (ι → ZMod (towerSize L N i)) ι) ∈ retainedBonds L N K Ω ⟨i, by omega⟩ :=
    mem_retainedBonds_of_mem_domainCoarseSites_of_notMem hΩ hϱ₁ hi.le
      (Or.inl ⟨hs, fun (h : torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1 ∈
        domainCoarseSites Ω i) ↦ ht (hz' ▸ h)⟩)
  have hM := norm_finestAverage_sub_le_of_mem_retainedBonds hdata hi.le hret
  rw [finestAverage_apply_eq_torusSpecialUnitaryBlockAverageMap hi U,
    finestAverage_apply_eq_torusSpecialUnitaryBlockAverageMap hi U₀] at hM
  exact norm_sub_le_of_barycentric_and_internal_of_blocks (L := L) (N := towerSize L N i)
    (W₀ := finestAverage L N (i + 1) U₀) (W := finestAverage L N (i + 1) U) hr ha₁ hδ c.site
    c.dir (fun hc ↦ hax i hi c.site hc hs)
    (fun l h₁ h₂ ↦ norm_finestAverage_sub_le_of_mem_retainedBonds hdata hi
      (mem_retainedBonds_of_torusBlockIndex_eq_of_notMem hΩ hϱ hi hs ht hzz h₁ h₂)) hp₀ hp hn hM

/-- **One step of the iteration across the boundary of the chain domain, entering it**
(CMP 99 (1985), pp. 80–82 and (1.65), the bonds across `∂Ω_{K-i}`): if the second block of a
link of level `i + 1` lies in `Ω_{K-i}` and the first does not, the averages on the link are
within `(1 + L + d L) a₁ + 256 (d + 1)³ L³ δ`, from the mixed data alone. -/
theorem norm_finestAverage_succ_sub_le_of_notMem_of_mem {L N K M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ) {r δ a₁ : ℝ} (hr : r ≤ 1 / 4) (hδ : 0 ≤ δ)
    (ha₁ : 0 ≤ a₁)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    {U₀ U : LevelField ι n L N K} (hax : IsDomainRelativeAxial r Ω U₀ U)
    (hdata : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(mixedData Ω U i b : Matrix n n ℂ) - mixedData Ω U₀ i b‖ ≤ a₁)
    {i : ℕ} (hi : i < K) (c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι)
    (hs : torusBlockIndex L (towerSize L N i) c.site ∉ domainCoarseSites Ω i)
    (ht : torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1)) ∈ domainCoarseSites Ω i)
    (hp₀ : IsPlaquetteBoundOver L (towerSize L N i) {torusBlockIndex L (towerSize L N i) c.site,
      torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1} δ
        (toUnitaryField (finestAverage L N (i + 1) U₀)))
    (hp : IsPlaquetteBoundOver L (towerSize L N i) {torusBlockIndex L (towerSize L N i) c.site,
      torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1} δ
        (toUnitaryField (finestAverage L N (i + 1) U))) :
    ‖(finestAverage L N (i + 1) U c : Matrix n n ℂ) - finestAverage L N (i + 1) U₀ c‖ ≤
      a₁ + (L + Fintype.card ι * L : ℕ) * a₁ +
        256 * (Fintype.card ι + 1 : ℝ) ^ 3 * (L : ℝ) ^ 3 * δ := by
  have hϱ₁ : (Fintype.card ι : ℝ) + 1 ≤ ϱ :=
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast NeZero.one_le)).trans hϱ
  have hz' := (torusBlockIndex_target_eq_or c).resolve_left fun h ↦ hs (h ▸ ht)
  have hzz : torusDist (torusBlockIndex L (towerSize L N i) c.site)
      (torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1))) ≤ 1 := by
    rw [hz']
    exact torusDist_add_single_le _ _
  have hret : (⟨torusBlockIndex L (towerSize L N i) c.site, c.dir⟩ :
      LatticeLink (ι → ZMod (towerSize L N i)) ι) ∈ retainedBonds L N K Ω ⟨i, by omega⟩ :=
    mem_retainedBonds_of_mem_domainCoarseSites_of_notMem hΩ hϱ₁ hi.le
      (Or.inr ⟨hs, (hz' ▸ ht : torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1 ∈
        domainCoarseSites Ω i)⟩)
  have hM := norm_finestAverage_sub_le_of_mem_retainedBonds hdata hi.le hret
  rw [finestAverage_apply_eq_torusSpecialUnitaryBlockAverageMap hi U,
    finestAverage_apply_eq_torusSpecialUnitaryBlockAverageMap hi U₀] at hM
  exact norm_sub_le_of_internal_and_barycentric_of_blocks (L := L) (N := towerSize L N i)
    (W₀ := finestAverage L N (i + 1) U₀) (W := finestAverage L N (i + 1) U) hr ha₁ hδ c.site
    c.dir (fun l h₁ h₂ ↦ norm_finestAverage_sub_le_of_mem_retainedBonds hdata hi
      (mem_retainedBonds_of_torusBlockIndex_eq_of_notMem hΩ hϱ hi ht hs hzz h₁ h₂))
    (fun hc ↦ hax i hi _ hc ht) hp₀ hp hn hM

/-- **The step outside the chain domain, with the layers of the iteration**: a link of level
`i + 1` meeting the chain domain with neither block in `Ω_{K-i}` is retained, and its averages are
within `a₁`, with no step. -/
theorem exists_norm_finestAverage_succ_sub_le_of_notMem_of_notMem {L N K M : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {a₀ a₁ : ℝ} (ha₁ : 0 ≤ a₁)
    {U₀ U : LevelField ι n L N K}
    (hdata : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(mixedData Ω U i b : Matrix n n ℂ) - mixedData Ω U₀ i b‖ ≤ a₁)
    {i : ℕ} (hi : i < K) (c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι)
    (hc : c.site ∈ domainCoarseSites Ω (i + 1) ∨
      c.target (Pi.single · 1) ∈ domainCoarseSites Ω (i + 1))
    (hs : torusBlockIndex L (towerSize L N i) c.site ∉ domainCoarseSites Ω i)
    (ht : torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1)) ∉
      domainCoarseSites Ω i) :
    ∃ s' ≤ i + 1, (∀ t, s' = t + 1 →
      c.site ∈ (Ω (K - (i + 1) + t)).image (towerIndex L N K (i + 1)) ∧
      c.target (Pi.single · 1) ∈ (Ω (K - (i + 1) + t)).image (towerIndex L N K (i + 1))) ∧
      ‖(finestAverage L N (i + 1) U c : Matrix n n ℂ) - finestAverage L N (i + 1) U₀ c‖ ≤
        (1 + ((L + Fintype.card ι * L : ℕ) : ℝ)) * a₁ + 256 * (Fintype.card ι + 1 : ℝ) ^ 3 *
          (L : ℝ) ^ 3 * (a₀ * ∑ t ∈ range s', ((L : ℝ) ^ 2)⁻¹ ^ t) := by
  have hret := mem_retainedBonds_of_mem_domainCoarseSites_of_notMem_levelInnerSites hΩ
    (show i + 1 ≤ K by omega) hc
    (fun h ↦ hs (torusBlockIndex_mem_domainCoarseSites_of_mem_levelInnerSites hΩ hi h))
    (fun h ↦ ht (torusBlockIndex_mem_domainCoarseSites_of_mem_levelInnerSites hΩ hi h))
  refine ⟨0, Nat.zero_le _, fun t ht' ↦ absurd ht' (by omega), ?_⟩
  refine (norm_finestAverage_sub_le_of_mem_retainedBonds hdata (show i + 1 ≤ K by omega)
    hret).trans ?_
  simp only [Finset.sum_range_zero, mul_zero, add_zero]
  exact le_mul_of_one_le_left ha₁ (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- **The coarsest level of the iteration**: a link of level `0` meeting the chain domain is
retained, and its averages are within `a₁`, with no step. -/
theorem exists_norm_finestAverage_zero_sub_le {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    {a₀ a₁ : ℝ} (ha₁ : 0 ≤ a₁) {U₀ U : LevelField ι n L N K}
    (hdata : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(mixedData Ω U i b : Matrix n n ℂ) - mixedData Ω U₀ i b‖ ≤ a₁)
    (c : LatticeLink (ι → ZMod (towerSize L N 0)) ι)
    (hc : c.site ∈ domainCoarseSites Ω 0 ∨ c.target (Pi.single · 1) ∈ domainCoarseSites Ω 0) :
    ∃ s ≤ 0, (∀ t, s = t + 1 →
      c.site ∈ (Ω (K - 0 + t)).image (towerIndex L N K 0) ∧
      c.target (Pi.single · 1) ∈ (Ω (K - 0 + t)).image (towerIndex L N K 0)) ∧
      ‖(finestAverage L N 0 U c : Matrix n n ℂ) - finestAverage L N 0 U₀ c‖ ≤
        (1 + ((L + Fintype.card ι * L : ℕ) : ℝ)) * a₁ + 256 * (Fintype.card ι + 1 : ℝ) ^ 3 *
          (L : ℝ) ^ 3 * (a₀ * ∑ t ∈ range s, ((L : ℝ) ^ 2)⁻¹ ^ t) := by
  have hret := mem_retainedBonds_of_mem_domainCoarseSites_of_notMem_levelInnerSites hΩ
    (Nat.zero_le K) hc (by rw [levelInnerSites_zero]; exact Finset.notMem_empty _)
    (by rw [levelInnerSites_zero]; exact Finset.notMem_empty _)
  refine ⟨0, le_rfl, fun t ht' ↦ absurd ht' (by omega), ?_⟩
  refine (norm_finestAverage_sub_le_of_mem_retainedBonds hdata (Nat.zero_le K) hret).trans ?_
  simp only [Finset.sum_range_zero, mul_zero, add_zero]
  exact le_mul_of_one_le_left ha₁ (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- **The step inside the chain domain, with the layers of the iteration**: from a bound at the
coarse link of the first block whose steps start `s` levels above, the bound at the link with
one more step; both blocks of the coarse link lie over `Ω_{K-i-1+s}`, where the plaquettes of
level `i + 1` are within `a₀ L^{-2s}`. -/
theorem exists_norm_finestAverage_succ_sub_le_of_mem_of_mem {L N K M : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ)
    {r a₀ a₁ : ℝ} (hr : r ≤ 1 / 4) (ha₀ : 0 ≤ a₀)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * a₀) < 2)
    {U₀ U : LevelField ι n L N K} (hax : IsDomainRelativeAxial r Ω U₀ U)
    (hp : ∀ j < K, ∀ (z : ι → ZMod (towerSize L N j)) (μ : ι) (J : ℕ), K - (j + 1) ≤ J →
      J ≤ K → (∀ x : ι → ZMod (towerSize L N K), towerIndex L N K j x = z ∨
        towerIndex L N K j x = z + Pi.single μ 1 → x ∈ Ω J) →
      IsPlaquetteBoundOver L (towerSize L N j) {z, z + Pi.single μ 1}
          (a₀ * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))))
          (toUnitaryField (finestAverage L N (j + 1) U₀)) ∧
        IsPlaquetteBoundOver L (towerSize L N j) {z, z + Pi.single μ 1}
          (a₀ * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))))
          (toUnitaryField (finestAverage L N (j + 1) U)))
    {i : ℕ} (hi : i < K) (c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι)
    (hs : torusBlockIndex L (towerSize L N i) c.site ∈ domainCoarseSites Ω i)
    (ht : torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1)) ∈ domainCoarseSites Ω i)
    {s : ℕ} (hsi : s ≤ i)
    (hcond : ∀ t, s = t + 1 →
      torusBlockIndex L (towerSize L N i) c.site ∈ (Ω (K - i + t)).image (towerIndex L N K i) ∧
      torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1 ∈
        (Ω (K - i + t)).image (towerIndex L N K i))
    (hM : ‖(finestAverage L N i U ⟨torusBlockIndex L (towerSize L N i) c.site, c.dir⟩ :
      Matrix n n ℂ) - finestAverage L N i U₀ ⟨torusBlockIndex L (towerSize L N i) c.site, c.dir⟩‖
        ≤ (1 + ((L + Fintype.card ι * L : ℕ) : ℝ)) * a₁ + 256 * (Fintype.card ι + 1 : ℝ) ^ 3 *
          (L : ℝ) ^ 3 * (a₀ * ∑ t ∈ range s, ((L : ℝ) ^ 2)⁻¹ ^ t)) :
    ∃ s' ≤ i + 1, (∀ t, s' = t + 1 →
      c.site ∈ (Ω (K - (i + 1) + t)).image (towerIndex L N K (i + 1)) ∧
      c.target (Pi.single · 1) ∈ (Ω (K - (i + 1) + t)).image (towerIndex L N K (i + 1))) ∧
      ‖(finestAverage L N (i + 1) U c : Matrix n n ℂ) - finestAverage L N (i + 1) U₀ c‖ ≤
        (1 + ((L + Fintype.card ι * L : ℕ) : ℝ)) * a₁ + 256 * (Fintype.card ι + 1 : ℝ) ^ 3 *
          (L : ℝ) ^ 3 * (a₀ * ∑ t ∈ range s', ((L : ℝ) ^ 2)⁻¹ ^ t) := by
  have hself : torusDist (torusBlockIndex L (towerSize L N i) c.site)
      (torusBlockIndex L (towerSize L N i) c.site) ≤ 1 := by
    rw [torusDist_self]
    exact zero_le_one
  have hnext : torusDist (torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1)
      (torusBlockIndex L (towerSize L N i) c.site) ≤ 1 := by
    rw [torusDist_comm]
    exact torusDist_add_single_le _ _
  have hdist : torusDist (torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1)))
      (torusBlockIndex L (towerSize L N i) c.site) ≤ 1 := by
    rcases torusBlockIndex_target_eq_or c with h | h <;> rw [h]
    exacts [hself, hnext]
  have hpair : ∀ x : ι → ZMod (towerSize L N K),
      towerIndex L N K i x = torusBlockIndex L (towerSize L N i) c.site ∨
        towerIndex L N K i x = torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1 →
      x ∈ Ω (K - (i + 1) + s) := by
    intro x hx
    rcases s with _ | u
    · rcases hx with hx | hx
      · exact mem_pred_of_torusDist_towerIndex_le_one hΩ hϱ hi hs (by rw [hx]; exact hself)
      · exact mem_pred_of_torusDist_towerIndex_le_one hΩ hϱ hi hs (by rw [hx]; exact hnext)
    · rw [show K - (i + 1) + (u + 1) = K - i + u by omega]
      obtain ⟨h₁, h₂⟩ := hcond u rfl
      have hmem : towerIndex L N K i x ∈ (Ω (K - i + u)).image (towerIndex L N K i) := by
        rcases hx with hx | hx <;> rw [hx]
        exacts [h₁, h₂]
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hmem
      exact hΩ.mem_of_towerIndex_eq hi.le (by omega) (by omega) hyx hy
  obtain ⟨hp₀, hp₁⟩ := hp i hi _ c.dir (K - (i + 1) + s) (by omega) (by omega) hpair
  rw [Nat.add_sub_cancel_left] at hp₀ hp₁
  have hx0 : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹ := by positivity
  have hx1 : ((L : ℝ) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast NeZero.one_le))
  have hδ : a₀ * ((L : ℝ) ^ 2)⁻¹ ^ s ≤ a₀ := mul_le_of_le_one_right ha₀ (pow_le_one₀ hx0 hx1)
  have hδ0 : 0 ≤ a₀ * ((L : ℝ) ^ 2)⁻¹ ^ s := mul_nonneg ha₀ (pow_nonneg hx0 _)
  have hnδ : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
      (a₀ * ((L : ℝ) ^ 2)⁻¹ ^ s)) < 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ (sq_nonneg _))
      (Nat.cast_nonneg _)) hn
  have h := norm_finestAverage_succ_sub_le_of_mem_of_mem hr hδ0 hnδ hax hi c hs ht hp₀ hp₁ hM
  refine ⟨s + 1, by omega, fun t ht' ↦ ?_, h.trans (le_of_eq ?_)⟩
  · rw [show t = s by omega]
    rcases s with _ | u
    · exact ⟨mem_image_pred_of_torusDist_torusBlockIndex_le_one hΩ hϱ hi hs hself,
        mem_image_pred_of_torusDist_torusBlockIndex_le_one hΩ hϱ hi hs hdist⟩
    · obtain ⟨h₁, h₂⟩ := hcond u rfl
      rw [show K - (i + 1) + (u + 1) = K - i + u by omega]
      refine ⟨mem_image_towerIndex_succ_of_torusBlockIndex_mem hΩ hi (by omega) (by omega) h₁,
        mem_image_towerIndex_succ_of_torusBlockIndex_mem hΩ hi (by omega) (by omega) ?_⟩
      rcases torusBlockIndex_target_eq_or c with h' | h'
      · exact (congrArg (· ∈ (Ω (K - i + u)).image (towerIndex L N K i)) h').mpr h₁
      · exact (congrArg (· ∈ (Ω (K - i + u)).image (towerIndex L N K i)) h').mpr h₂
  · rw [Finset.sum_range_succ]
    ring

/-- **The step leaving the chain domain, with the layers of the iteration**: the bound with one
step, both blocks of the coarse link lying over `Ω_{K-i-1}`. -/
theorem exists_norm_finestAverage_succ_sub_le_of_mem_of_notMem {L N K M : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ)
    {r a₀ a₁ : ℝ} (hr : r ≤ 1 / 4) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * a₀) < 2)
    {U₀ U : LevelField ι n L N K} (hax : IsDomainRelativeAxial r Ω U₀ U)
    (hdata : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(mixedData Ω U i b : Matrix n n ℂ) - mixedData Ω U₀ i b‖ ≤ a₁)
    (hp : ∀ j < K, ∀ (z : ι → ZMod (towerSize L N j)) (μ : ι) (J : ℕ), K - (j + 1) ≤ J →
      J ≤ K → (∀ x : ι → ZMod (towerSize L N K), towerIndex L N K j x = z ∨
        towerIndex L N K j x = z + Pi.single μ 1 → x ∈ Ω J) →
      IsPlaquetteBoundOver L (towerSize L N j) {z, z + Pi.single μ 1}
          (a₀ * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))))
          (toUnitaryField (finestAverage L N (j + 1) U₀)) ∧
        IsPlaquetteBoundOver L (towerSize L N j) {z, z + Pi.single μ 1}
          (a₀ * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))))
          (toUnitaryField (finestAverage L N (j + 1) U)))
    {i : ℕ} (hi : i < K) (c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι)
    (hs : torusBlockIndex L (towerSize L N i) c.site ∈ domainCoarseSites Ω i)
    (ht : torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1)) ∉
      domainCoarseSites Ω i) :
    ∃ s' ≤ i + 1, (∀ t, s' = t + 1 →
      c.site ∈ (Ω (K - (i + 1) + t)).image (towerIndex L N K (i + 1)) ∧
      c.target (Pi.single · 1) ∈ (Ω (K - (i + 1) + t)).image (towerIndex L N K (i + 1))) ∧
      ‖(finestAverage L N (i + 1) U c : Matrix n n ℂ) - finestAverage L N (i + 1) U₀ c‖ ≤
        (1 + ((L + Fintype.card ι * L : ℕ) : ℝ)) * a₁ + 256 * (Fintype.card ι + 1 : ℝ) ^ 3 *
          (L : ℝ) ^ 3 * (a₀ * ∑ t ∈ range s', ((L : ℝ) ^ 2)⁻¹ ^ t) := by
  have hz' := (torusBlockIndex_target_eq_or c).resolve_left fun h ↦ ht (h ▸ hs)
  have hself : torusDist (torusBlockIndex L (towerSize L N i) c.site)
      (torusBlockIndex L (towerSize L N i) c.site) ≤ 1 := by
    rw [torusDist_self]
    exact zero_le_one
  have hnext : torusDist (torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1)
      (torusBlockIndex L (towerSize L N i) c.site) ≤ 1 := by
    rw [torusDist_comm]
    exact torusDist_add_single_le _ _
  obtain ⟨hp₀, hp₁⟩ := hp i hi (torusBlockIndex L (towerSize L N i) c.site) c.dir (K - (i + 1))
      le_rfl (by omega) fun x hx ↦ by
    rcases hx with hx | hx
    · exact mem_pred_of_torusDist_towerIndex_le_one hΩ hϱ hi hs (by rw [hx]; exact hself)
    · exact mem_pred_of_torusDist_towerIndex_le_one hΩ hϱ hi hs (by rw [hx]; exact hnext)
  rw [Nat.sub_self, pow_zero, mul_one] at hp₀ hp₁
  have h := norm_finestAverage_succ_sub_le_of_mem_of_notMem hΩ hϱ hr ha₀ ha₁ hn hax hdata hi c
    hs ht hp₀ hp₁
  refine ⟨1, by omega, fun t ht' ↦ ?_, h.trans (le_of_eq ?_)⟩
  · rw [show t = 0 by omega]
    exact ⟨mem_image_pred_of_torusDist_torusBlockIndex_le_one hΩ hϱ hi hs hself,
      mem_image_pred_of_torusDist_torusBlockIndex_le_one hΩ hϱ hi hs
        ((congrArg (fun w ↦ torusDist w (torusBlockIndex L (towerSize L N i) c.site) ≤ 1)
          hz').mpr hnext)⟩
  · rw [Finset.sum_range_one]
    ring

/-- **The step entering the chain domain, with the layers of the iteration**: the bound with one
step, both blocks of the coarse link lying over `Ω_{K-i-1}`. -/
theorem exists_norm_finestAverage_succ_sub_le_of_notMem_of_mem {L N K M : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ)
    {r a₀ a₁ : ℝ} (hr : r ≤ 1 / 4) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * a₀) < 2)
    {U₀ U : LevelField ι n L N K} (hax : IsDomainRelativeAxial r Ω U₀ U)
    (hdata : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(mixedData Ω U i b : Matrix n n ℂ) - mixedData Ω U₀ i b‖ ≤ a₁)
    (hp : ∀ j < K, ∀ (z : ι → ZMod (towerSize L N j)) (μ : ι) (J : ℕ), K - (j + 1) ≤ J →
      J ≤ K → (∀ x : ι → ZMod (towerSize L N K), towerIndex L N K j x = z ∨
        towerIndex L N K j x = z + Pi.single μ 1 → x ∈ Ω J) →
      IsPlaquetteBoundOver L (towerSize L N j) {z, z + Pi.single μ 1}
          (a₀ * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))))
          (toUnitaryField (finestAverage L N (j + 1) U₀)) ∧
        IsPlaquetteBoundOver L (towerSize L N j) {z, z + Pi.single μ 1}
          (a₀ * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))))
          (toUnitaryField (finestAverage L N (j + 1) U)))
    {i : ℕ} (hi : i < K) (c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι)
    (hs : torusBlockIndex L (towerSize L N i) c.site ∉ domainCoarseSites Ω i)
    (ht : torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1)) ∈
      domainCoarseSites Ω i) :
    ∃ s' ≤ i + 1, (∀ t, s' = t + 1 →
      c.site ∈ (Ω (K - (i + 1) + t)).image (towerIndex L N K (i + 1)) ∧
      c.target (Pi.single · 1) ∈ (Ω (K - (i + 1) + t)).image (towerIndex L N K (i + 1))) ∧
      ‖(finestAverage L N (i + 1) U c : Matrix n n ℂ) - finestAverage L N (i + 1) U₀ c‖ ≤
        (1 + ((L + Fintype.card ι * L : ℕ) : ℝ)) * a₁ + 256 * (Fintype.card ι + 1 : ℝ) ^ 3 *
          (L : ℝ) ^ 3 * (a₀ * ∑ t ∈ range s', ((L : ℝ) ^ 2)⁻¹ ^ t) := by
  have hz' := (torusBlockIndex_target_eq_or c).resolve_left fun h ↦ hs (h ▸ ht)
  have hin : torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1 ∈
      domainCoarseSites Ω i := hz' ▸ ht
  have hself : torusDist (torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1)
      (torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1) ≤ 1 := by
    rw [torusDist_self]
    exact zero_le_one
  have hprev : torusDist (torusBlockIndex L (towerSize L N i) c.site)
      (torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1) ≤ 1 :=
    torusDist_add_single_le _ _
  obtain ⟨hp₀, hp₁⟩ := hp i hi (torusBlockIndex L (towerSize L N i) c.site) c.dir (K - (i + 1))
      le_rfl (by omega) fun x hx ↦ by
    rcases hx with hx | hx
    · exact mem_pred_of_torusDist_towerIndex_le_one hΩ hϱ hi hin (by rw [hx]; exact hprev)
    · exact mem_pred_of_torusDist_towerIndex_le_one hΩ hϱ hi hin (by rw [hx]; exact hself)
  rw [Nat.sub_self, pow_zero, mul_one] at hp₀ hp₁
  have h := norm_finestAverage_succ_sub_le_of_notMem_of_mem hΩ hϱ hr ha₀ ha₁ hn hax hdata hi c
    hs ht hp₀ hp₁
  have htgt : torusDist (torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1)))
      (torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1) ≤ 1 := by
    rw [hz']
    exact hself
  refine ⟨1, by omega, fun t ht' ↦ ?_, h.trans (le_of_eq ?_)⟩
  · rw [show t = 0 by omega]
    exact ⟨mem_image_pred_of_torusDist_torusBlockIndex_le_one hΩ hϱ hi hin hprev,
      mem_image_pred_of_torusDist_torusBlockIndex_le_one hΩ hϱ hi hin htgt⟩
  · rw [Finset.sum_range_one]
    ring

/-- **One level of the iteration of Lemma 1 on a domain sequence** (the induction step of
CMP 99 (1985), p. 88): the bound at every link of level `i` meeting the chain domain, with the
layers of its steps, gives it at every link of level `i + 1` meeting the chain domain. -/
theorem exists_norm_finestAverage_succ_sub_le {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ) {r a₀ a₁ : ℝ} (hr : r ≤ 1 / 4) (ha₀ : 0 ≤ a₀)
    (ha₁ : 0 ≤ a₁)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * a₀) < 2)
    {U₀ U : LevelField ι n L N K} (hax : IsDomainRelativeAxial r Ω U₀ U)
    (hdata : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(mixedData Ω U i b : Matrix n n ℂ) - mixedData Ω U₀ i b‖ ≤ a₁)
    (hp : ∀ j < K, ∀ (z : ι → ZMod (towerSize L N j)) (μ : ι) (J : ℕ), K - (j + 1) ≤ J →
      J ≤ K → (∀ x : ι → ZMod (towerSize L N K), towerIndex L N K j x = z ∨
        towerIndex L N K j x = z + Pi.single μ 1 → x ∈ Ω J) →
      IsPlaquetteBoundOver L (towerSize L N j) {z, z + Pi.single μ 1}
          (a₀ * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))))
          (toUnitaryField (finestAverage L N (j + 1) U₀)) ∧
        IsPlaquetteBoundOver L (towerSize L N j) {z, z + Pi.single μ 1}
          (a₀ * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))))
          (toUnitaryField (finestAverage L N (j + 1) U)))
    {i : ℕ} (hi : i < K)
    (ih : ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      (c.site ∈ domainCoarseSites Ω i ∨ c.target (Pi.single · 1) ∈ domainCoarseSites Ω i) →
      ∃ s ≤ i, (∀ t, s = t + 1 →
        c.site ∈ (Ω (K - i + t)).image (towerIndex L N K i) ∧
        c.target (Pi.single · 1) ∈ (Ω (K - i + t)).image (towerIndex L N K i)) ∧
        ‖(finestAverage L N i U c : Matrix n n ℂ) - finestAverage L N i U₀ c‖ ≤
          (1 + ((L + Fintype.card ι * L : ℕ) : ℝ)) * a₁ + 256 * (Fintype.card ι + 1 : ℝ) ^ 3 *
            (L : ℝ) ^ 3 * (a₀ * ∑ t ∈ range s, ((L : ℝ) ^ 2)⁻¹ ^ t))
    (c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι)
    (hc : c.site ∈ domainCoarseSites Ω (i + 1) ∨
      c.target (Pi.single · 1) ∈ domainCoarseSites Ω (i + 1)) :
    ∃ s ≤ i + 1, (∀ t, s = t + 1 →
      c.site ∈ (Ω (K - (i + 1) + t)).image (towerIndex L N K (i + 1)) ∧
      c.target (Pi.single · 1) ∈ (Ω (K - (i + 1) + t)).image (towerIndex L N K (i + 1))) ∧
      ‖(finestAverage L N (i + 1) U c : Matrix n n ℂ) - finestAverage L N (i + 1) U₀ c‖ ≤
        (1 + ((L + Fintype.card ι * L : ℕ) : ℝ)) * a₁ + 256 * (Fintype.card ι + 1 : ℝ) ^ 3 *
          (L : ℝ) ^ 3 * (a₀ * ∑ t ∈ range s, ((L : ℝ) ^ 2)⁻¹ ^ t) := by
  by_cases hs : torusBlockIndex L (towerSize L N i) c.site ∈ domainCoarseSites Ω i
  · by_cases ht : torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1)) ∈
        domainCoarseSites Ω i
    · obtain ⟨s, hsi, hcond, hM⟩ :=
        ih ⟨torusBlockIndex L (towerSize L N i) c.site, c.dir⟩ (Or.inl hs)
      exact exists_norm_finestAverage_succ_sub_le_of_mem_of_mem hΩ hϱ hr ha₀ hn hax hp hi c hs
        ht hsi hcond hM
    · exact exists_norm_finestAverage_succ_sub_le_of_mem_of_notMem hΩ hϱ hr ha₀ ha₁ hn hax
        hdata hp hi c hs ht
  · by_cases ht : torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1)) ∈
        domainCoarseSites Ω i
    · exact exists_norm_finestAverage_succ_sub_le_of_notMem_of_mem hΩ hϱ hr ha₀ ha₁ hn hax
        hdata hp hi c hs ht
    · exact exists_norm_finestAverage_succ_sub_le_of_notMem_of_notMem hΩ ha₁ hdata hi c hc hs ht

/-- **The iteration of Lemma 1 on a domain sequence, with the layers of its steps** (the
induction of CMP 99 (1985), p. 88): at every link of level `i` meeting the chain domain the
averages of the two fields are within
`(1 + L + d L) a₁ + 256 (d + 1)³ L³ a₀ ∑_{t < s} L^{-2t}`, where `s ≤ i` is the number of steps
above the link; the two end points of a link with `s = t + 1` steps lie over `Ω_{K-i+t}`. -/
theorem exists_norm_finestAverage_sub_le_of_isDomainRelativeAxial {L N K M : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ)
    {r a₀ a₁ : ℝ} (hr : r ≤ 1 / 4) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * a₀) < 2)
    {U₀ U : LevelField ι n L N K} (hax : IsDomainRelativeAxial r Ω U₀ U)
    (hdata : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(mixedData Ω U i b : Matrix n n ℂ) - mixedData Ω U₀ i b‖ ≤ a₁)
    (hp : ∀ j < K, ∀ (z : ι → ZMod (towerSize L N j)) (μ : ι) (J : ℕ), K - (j + 1) ≤ J →
      J ≤ K → (∀ x : ι → ZMod (towerSize L N K), towerIndex L N K j x = z ∨
        towerIndex L N K j x = z + Pi.single μ 1 → x ∈ Ω J) →
      IsPlaquetteBoundOver L (towerSize L N j) {z, z + Pi.single μ 1}
          (a₀ * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))))
          (toUnitaryField (finestAverage L N (j + 1) U₀)) ∧
        IsPlaquetteBoundOver L (towerSize L N j) {z, z + Pi.single μ 1}
          (a₀ * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))))
          (toUnitaryField (finestAverage L N (j + 1) U))) :
    ∀ i ≤ K, ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      (c.site ∈ domainCoarseSites Ω i ∨ c.target (Pi.single · 1) ∈ domainCoarseSites Ω i) →
      ∃ s ≤ i, (∀ t, s = t + 1 →
        c.site ∈ (Ω (K - i + t)).image (towerIndex L N K i) ∧
        c.target (Pi.single · 1) ∈ (Ω (K - i + t)).image (towerIndex L N K i)) ∧
        ‖(finestAverage L N i U c : Matrix n n ℂ) - finestAverage L N i U₀ c‖ ≤
          (1 + ((L + Fintype.card ι * L : ℕ) : ℝ)) * a₁ + 256 * (Fintype.card ι + 1 : ℝ) ^ 3 *
            (L : ℝ) ^ 3 * (a₀ * ∑ t ∈ range s, ((L : ℝ) ^ 2)⁻¹ ^ t) := by
  intro i
  induction i with
  | zero => exact fun _ c hc ↦ exists_norm_finestAverage_zero_sub_le hΩ ha₁ hdata c hc
  | succ i ih =>
    exact fun hi c hc ↦ exists_norm_finestAverage_succ_sub_le hΩ hϱ hr ha₀ ha₁ hn hax hdata hp
      (by omega) (ih (by omega)) c hc

/-- **The axial-gauge estimate at every level of a domain sequence, from a plaquette stencil**
(reduction of T. Bałaban, CMP 99 (1985), 75, Lemma 1 and (1.65), with the bonds across the
boundaries of the domains, to the stencil `hp`; on the regularity class the stencil is CMP 98
Proposition 2: `exists_norm_finestAverage_sub_le_of_mem_domainRegularSet`). Let `U` be on the
relative averaged axial slice of `U₀` within `r ≤ 1/4` (`IsDomainRelativeAxial`), with mixed
data within `a₁` of those of `U₀`; let the plaquettes of both averages of level `j + 1` over two
neighbouring blocks of level `j` all of whose fine sites lie in `Ω_J` be within
`a₀ L^{-2(J - (K - j - 1))}`, with `n (2 (d + 1) L)² a₀ < 2`, and let the separation be
`ϱ ≥ (d + 1) L`. Then at every link of level `i` with an end point in a block of `Ω_{K-i}` the
averages are within `(1 + L + d L) a₁ + 256 (d + 1)³ L³ a₀ / (1 - L⁻²)`. -/
theorem norm_finestAverage_sub_le_of_isDomainRelativeAxial {L N K M : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ)
    {r a₀ a₁ : ℝ} (hr : r ≤ 1 / 4) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * a₀) < 2)
    {U₀ U : LevelField ι n L N K} (hax : IsDomainRelativeAxial r Ω U₀ U)
    (hdata : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(mixedData Ω U i b : Matrix n n ℂ) - mixedData Ω U₀ i b‖ ≤ a₁)
    (hp : ∀ j < K, ∀ (z : ι → ZMod (towerSize L N j)) (μ : ι) (J : ℕ), K - (j + 1) ≤ J →
      J ≤ K → (∀ x : ι → ZMod (towerSize L N K), towerIndex L N K j x = z ∨
        towerIndex L N K j x = z + Pi.single μ 1 → x ∈ Ω J) →
      IsPlaquetteBoundOver L (towerSize L N j) {z, z + Pi.single μ 1}
          (a₀ * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))))
          (toUnitaryField (finestAverage L N (j + 1) U₀)) ∧
        IsPlaquetteBoundOver L (towerSize L N j) {z, z + Pi.single μ 1}
          (a₀ * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))))
          (toUnitaryField (finestAverage L N (j + 1) U)))
    {i : ℕ} (hi : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hc : c.site ∈ domainCoarseSites Ω i ∨ c.target (Pi.single · 1) ∈ domainCoarseSites Ω i) :
    ‖(finestAverage L N i U c : Matrix n n ℂ) - finestAverage L N i U₀ c‖ ≤
      (1 + ((L + Fintype.card ι * L : ℕ) : ℝ)) * a₁ +
        256 * (Fintype.card ι + 1 : ℝ) ^ 3 * (L : ℝ) ^ 3 * (a₀ / (1 - ((L : ℝ) ^ 2)⁻¹)) := by
  obtain ⟨s, -, -, h⟩ := exists_norm_finestAverage_sub_le_of_isDomainRelativeAxial hΩ hϱ hr ha₀
    ha₁ hn hax hdata hp i hi c hc
  refine h.trans ?_
  have hx0 : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹ := by positivity
  have hx1 : ((L : ℝ) ^ 2)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast (show 1 < L by omega)) two_ne_zero)
  have hg : ∑ t ∈ range s, ((L : ℝ) ^ 2)⁻¹ ^ t ≤ 1 / (1 - ((L : ℝ) ^ 2)⁻¹) := by
    have h' := geom_sum_Ico_le_of_lt_one (m := 0) (n := s) hx0 hx1
    rwa [pow_zero, ← Finset.range_eq_Ico] at h'
  have hD : (0 : ℝ) ≤ 256 * (Fintype.card ι + 1 : ℝ) ^ 3 * (L : ℝ) ^ 3 := by positivity
  have h'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg ha₀) hD
  rw [mul_one_div] at h''
  linarith

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.finestAverage_apply_eq_torusSpecialUnitaryBlockAverageMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.finestAverage_apply_eq_torusSpecialUnitaryBlockAverageMap

/-- info:
'LatticeGauge.LargeField.norm_finestAverage_sub_le_of_mem_retainedBonds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_finestAverage_sub_le_of_mem_retainedBonds

/-- info:
'LatticeGauge.LargeField.barycentricAxial_coefficient_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.barycentricAxial_coefficient_le

/-- info:
'LatticeGauge.LargeField.norm_sub_le_of_barycentricAxial_of_blocks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_sub_le_of_barycentricAxial_of_blocks

/-- info:
'LatticeGauge.LargeField.norm_finestAverage_succ_sub_le_of_mem_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_finestAverage_succ_sub_le_of_mem_of_mem

/-- info:
'LatticeGauge.LargeField.norm_finestAverage_succ_sub_le_of_mem_of_notMem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_finestAverage_succ_sub_le_of_mem_of_notMem

/-- info:
'LatticeGauge.LargeField.norm_finestAverage_succ_sub_le_of_notMem_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_finestAverage_succ_sub_le_of_notMem_of_mem

/-- info:
'LatticeGauge.LargeField.exists_norm_finestAverage_succ_sub_le_of_notMem_of_notMem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_norm_finestAverage_succ_sub_le_of_notMem_of_notMem

/-- info:
'LatticeGauge.LargeField.exists_norm_finestAverage_zero_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_norm_finestAverage_zero_sub_le

/-- info:
'LatticeGauge.LargeField.exists_norm_finestAverage_succ_sub_le_of_mem_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_norm_finestAverage_succ_sub_le_of_mem_of_mem

/-- info:
'LatticeGauge.LargeField.exists_norm_finestAverage_succ_sub_le_of_mem_of_notMem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_norm_finestAverage_succ_sub_le_of_mem_of_notMem

/-- info:
'LatticeGauge.LargeField.exists_norm_finestAverage_succ_sub_le_of_notMem_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_norm_finestAverage_succ_sub_le_of_notMem_of_mem

/-- info:
'LatticeGauge.LargeField.exists_norm_finestAverage_succ_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_norm_finestAverage_succ_sub_le

/-- info:
'LatticeGauge.LargeField.exists_norm_finestAverage_sub_le_of_isDomainRelativeAxial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_norm_finestAverage_sub_le_of_isDomainRelativeAxial

/-- info:
'LatticeGauge.LargeField.norm_finestAverage_sub_le_of_isDomainRelativeAxial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_finestAverage_sub_le_of_isDomainRelativeAxial
