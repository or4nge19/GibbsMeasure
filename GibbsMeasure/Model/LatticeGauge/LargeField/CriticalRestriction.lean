/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryOrbitCovariance
public import GibbsMeasure.Model.LatticeGauge.LargeField.ContourFactor
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataContinuity

/-!
# Restriction of regular critical configurations to a smaller separated sequence

`YM3/YM3_main.tex` @5d883a6 (YM3), Lemma II-8-36 (L40624–40640, proof L40642–40705): for
separated sequences `Ω' ⊆ Ω` and `(𝐂, 𝐂')` either the full determining sets `(𝐁, 𝐁')` or the
reduced ones `(𝐁^♭, 𝐁'^♭)`, the restriction `U' = U|_{Ω'₀}` of a real regular critical
configuration `U ∈ C(𝐂, V)` is a real regular critical configuration, at the same radius, in
`C(𝐂', V')`, `V' = M_{𝐂'}(U')`; the same after a real gauge transformation; a residual gauge
leaves `V'` unchanged. On the carrier (level `i` is YM3's level `q = K - i`; a configuration on
the inner bonds of `Ω'₀` is a field equal to `1` elsewhere, the restriction is
`Set.mulIndicator` of the inner bonds, `InnerLocality`; the source's sequences of lengths
`n' ≤ n` are two sequences at the tower depth `K` with `Ω'_q = ∅` beyond `n'`, `hsub`):

* `fullRows L N K Ω`: the full determining set `𝐁 = ⋃ Γ_j` (Definition I-3-77, L1977–1998), with
  `mem_reducedRows_iff_mem_fullRows` (`Γ_j^♭ = Γ_j ∖ 𝔉_in`, L2110–2118);
* `rowCriticalSet L N K Ω R A V`: the critical configurations in `C(𝐂, V)` for a general row family
  `R` (Definition I-3-79/80, L2096–2103); `reducedCriticalSet` is its instance at the reduced rows
  (`reducedCriticalSet_eq_rowCriticalSet`); witness `one_mem_rowCriticalSet`;
* the geometry of separated sequences at the source's `R₁ ≥ L`, `𝔐 ≥ 1` (`L ≤ R₁ 𝔐`):
  `mem_zero_of_towerIndex_of_isSeparatedTower` and `mem_of_towerIndex_mem_fullRows` (the two
  blocks of a full row lie in `Ω₀`, prop:determining-domain (iii)),
  `mem_fullRows_of_mem_levelInnerSites` (a full row meeting `Ω'_{q+1}` is a full row of `Ω'`);
* the gluing `W̃ = (innerBonds (Ω' 0)).piecewise W U` and **the averaging induction**
  `finestAverage_piecewise_eq_of_notMem_levelInnerSites` (L40646–40670), from two-block locality
  of the one-step maps and block-constancy of `Ω'_q`, with the datum of the glued field for both
  choices (`finestAverage_piecewise_eq_of_mem_reducedRows`, `…_of_mem_fullRows`, L40671–40684);
* **the crossing plaquettes** `mem_reducedRows_last_of_mem_links` and the action identity
  `domainWilsonAction_piecewise_innerBonds` (L40685–40690);
* **criticality via the glued curve** `mem_rowCriticalSet_of_eqOn_innerBonds` (L40640–40645,
  L40690–40692), instances `mem_reducedCriticalSet_of_eqOn_innerBonds`,
  `mem_rowCriticalSet_fullRows_of_eqOn_innerBonds`;
* **regularity at the same radius** for both guarded classes (`guardedRegularSet_const_subset`,
  L40693–40701): `localRegularSet_subset` (`𝔘_k(𝐁, r)`, eq:regional-regularity) and
  `regularCriticalDomain_subset` (I-58-22's `𝔘′_k(r)`), with their restrictions
  `mulIndicator_mem_localRegularSet_of_subset`, `mulIndicator_mem_regularCriticalDomain_of_subset`;
* **Lemma II-8-36**: `mulIndicator_mem_criticalClass_of_subset` (reduced sets, `criticalClass`),
  `mulIndicator_mem_rowCriticalSet_fullRows_of_subset` (full sets), the gauge clause
  `mulIndicator_gaugeTransform_mem_criticalClass_of_subset` and
  `datumGaugeTransform_eq_self_of_mem_residualGaugeGroup`, for two-block-local (and, for the
  gauge clause, covariant) one-step maps; at YM3's `𝓜` (`stepMean`):
  `ConstructionData.mulIndicator_mem_criticalClass_stepMean`,
  `ConstructionData.mulIndicator_mem_rowCriticalSet_fullRows_stepMean`,
  `ConstructionData.mulIndicator_gaugeTransform_mem_criticalClass_stepMean` (`G = SU(2)`,
  `d ≤ 3`); the full-set gauge clause
  `mulIndicator_gaugeTransform_mem_rowCriticalSet_fullRows_of_subset` (the covariance
  `gaugeTransform_mem_rowCriticalSet` at a general row family).

Witness of the hypotheses (`criticalRestriction_hypotheses_univ`): the constant whole-torus
sequence at `𝔐 = 1`, `R₁ = L` and the flat field. The reduced-set statements do not use the
separation of `Ω` itself; the full-set ones use it (`Ω_{q+1}` is a union of level-`q` blocks).
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}

/-! ### The full rows -/

section Rows

variable [NeZero L] [NeZero N]

variable (L N K) in
/-- **The full rows** `Γ_j` of a region sequence (YM3 Definition I-3-77, L1977–1998, `j = K - i`):
the level-`i` bonds with an end point in `Λ_j` (`levelSites`: the level-`i` sites whose block
contains a site of `Ω₀` of layer exactly `j`) and both end points in `Ω₀` (read as for
`reducedRows`: level-`i` sites whose block meets `Ω₀`). The determining set `𝐁` is the family
`fullRows L N K Ω`; the reduced rows `Γ_j^♭` are the full rows without the inward bonds
(`mem_reducedRows_iff_mem_fullRows`, Definition I-3-79/80, L2110–2118). -/
noncomputable def fullRows (Ω : ℕ → Finset (BareSite ι L N K)) : RowFamily ι L N K :=
  fun i ↦ univ.filter fun b ↦
    (b.site ∈ levelSites L N K Ω i ∨ b.site + Pi.single b.dir 1 ∈ levelSites L N K Ω i) ∧
      b.site ∈ (Ω 0).image (towerIndex L N K i) ∧
        b.site + Pi.single b.dir 1 ∈ (Ω 0).image (towerIndex L N K i)

theorem mem_fullRows {Ω : ℕ → Finset (BareSite ι L N K)} {i : Fin (K + 1)}
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} :
    b ∈ fullRows L N K Ω i ↔
      (b.site ∈ levelSites L N K Ω i ∨ b.site + Pi.single b.dir 1 ∈ levelSites L N K Ω i) ∧
        b.site ∈ (Ω 0).image (towerIndex L N K i) ∧
          b.site + Pi.single b.dir 1 ∈ (Ω 0).image (towerIndex L N K i) := by
  simp only [fullRows, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The reduced rows are the full rows without the inward bonds** (YM3 Definition I-3-79/80,
L2110–2118: `Γ_j^♭ = Γ_j ∖ 𝔉_in`, a bond of `Γ_j` being inward when it has an end point in
`Ω_{j+1}`, the carrier's `levelInnerSites`). -/
theorem mem_reducedRows_iff_mem_fullRows {Ω : ℕ → Finset (BareSite ι L N K)} {i : Fin (K + 1)}
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} :
    b ∈ reducedRows L N K Ω i ↔ b ∈ fullRows L N K Ω i ∧
      b.site ∉ levelInnerSites L N K Ω i ∧
        b.site + Pi.single b.dir 1 ∉ levelInnerSites L N K Ω i := by
  simp only [mem_reducedRows, mem_retainedBonds, mem_fullRows, LatticeLink.target]
  tauto

/-- The reduced rows are full rows. -/
theorem reducedRows_subset_fullRows (Ω : ℕ → Finset (BareSite ι L N K)) (i : Fin (K + 1)) :
    reducedRows L N K Ω i ⊆ fullRows L N K Ω i :=
  fun _ hb ↦ (mem_reducedRows_iff_mem_fullRows.1 hb).1

end Rows

/-! ### Layers of a smaller sequence -/

/-- **Layers decrease with the regions**: if `Ω'_j ⊆ Ω_j` for `j ≤ k`, the layer of a site for
`Ω'` is at most its layer for `Ω` (YM3 L40696–40698: "`λ' ≤ λ` for the original sequence"). -/
theorem layer_le_layer_of_subset {V : Type*} [DecidableEq V] {k : ℕ} {Ω Ω' : ℕ → Finset V}
    (h : ∀ j ≤ k, Ω' j ⊆ Ω j) (x : V) : Multiscale.layer k Ω' x ≤ Multiscale.layer k Ω x := by
  unfold Multiscale.layer
  by_cases h0 : Nat.findGreatest (fun j ↦ x ∈ Ω' j) k = 0
  · rw [h0]
    exact Nat.zero_le _
  · exact Nat.le_findGreatest (Nat.findGreatest_le k)
      (h _ (Nat.findGreatest_le k) (Nat.findGreatest_of_ne_zero rfl h0))

omit [LinearOrder ι] in
/-- **The inner sites of a smaller sequence are inner sites** (`layer_le_layer_of_subset`). -/
theorem levelInnerSites_subset_of_subset {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (h : ∀ j ≤ K, Ω' j ⊆ Ω j) (i : ℕ) :
    levelInnerSites L N K Ω' i ⊆ levelInnerSites L N K Ω i := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨hx0, hxl⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨h 0 (Nat.zero_le _) hx0,
    hxl.trans_le (layer_le_layer_of_subset h x)⟩, rfl⟩

omit [LinearOrder ι] in
/-- **The members of a separated sequence decrease** (`IsSeparatedTower`, first clause). -/
theorem IsSeparatedTower.subset_of_le {T L' 𝔐 R₁ i n : ℕ} {Ω : ℕ → Finset (ι → ZMod T)}
    (h : IsSeparatedTower ι T L' 𝔐 R₁ i n Ω) {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n) :
    Ω t ⊆ Ω s := by
  induction t, hst using Nat.le_induction with
  | base => exact subset_rfl
  | succ t hst ih => exact (h.1 t (by omega)).trans (ih (by omega))


/-! ### The blocks of the rows of a separated sequence -/

section Geometry

variable [NeZero L] [NeZero N]

/-- **A neighbour block is within one block side** (the shift by `L^{K-i} e_μ`,
`towerIndex_add_single_pow`): a fine site `z` of a level-`i` block next to `s` along `μ` has a
fine site `y` of the block `s` with `|y - z|_∞ ≤ L^{K-i}`. -/
theorem exists_towerIndex_eq_torusSupDist_le_of_adj {i : ℕ} (hiK : i ≤ K)
    {s : ι → ZMod (towerSize L N i)} (μ : ι) {z : BareSite ι L N K}
    (hz : towerIndex L N K i z = s + Pi.single μ 1 ∨ towerIndex L N K i z + Pi.single μ 1 = s) :
    ∃ y : BareSite ι L N K, towerIndex L N K i y = s ∧ ZMod.torusSupDist y z ≤ L ^ (K - i) := by
  have hshift := towerIndex_add_single_pow (ι := ι) (L := L) (N := N) hiK
  have hd (x : BareSite ι L N K) :
      ZMod.torusSupDist x (x + Pi.single μ ((L ^ (K - i) : ℕ) : ZMod (towerSize L N K))) ≤
        L ^ (K - i) := by
    have h := torusSupDist_add_single_intCast_le x μ ((L ^ (K - i) : ℕ) : ℤ)
    rwa [Int.cast_natCast, Int.natAbs_natCast] at h
  rcases hz with hz | hz
  · refine ⟨z - Pi.single μ ((L ^ (K - i) : ℕ) : ZMod (towerSize L N K)), ?_, ?_⟩
    · have h := hshift (z - Pi.single μ ((L ^ (K - i) : ℕ) : ZMod (towerSize L N K))) μ
      rw [sub_add_cancel, hz] at h
      exact (add_right_cancel h).symm
    · have h := hd (z - Pi.single μ ((L ^ (K - i) : ℕ) : ZMod (towerSize L N K)))
      rwa [sub_add_cancel] at h
  · refine ⟨z + Pi.single μ ((L ^ (K - i) : ℕ) : ZMod (towerSize L N K)), by rw [hshift, hz], ?_⟩
    rw [ZMod.torusSupDist_comm]
    exact hd z

/-- **The block next to a block of `Λ_j`, `j ≥ 1`, lies in `Ω_{j-1}`** for a region sequence
separated with `𝔐, R₁` from the bare level (`IsSeparatedTower`, eq:tower-separation, YM3
L2246–2253) and `L ≤ R₁ 𝔐` (the source's standing `R₁ ≥ L`, `𝔐 ≥ 1`, L2222–2223): the block of
`s ∈ Λ_j` lies in `Ω_j` (an `𝔐`-cube union), a fine site of the next block is within `L^j` of it
(`exists_towerIndex_eq_torusSupDist_le_of_adj`), and `L^j ≤ R₁ 𝔐 L^{j-1}` (YM3 Proposition
prop:determining-domain (iii), L2016–2018, L2029–2037: `dist_∞(Ω_{j-1}ᶜ, Ω_j) > L^j`). -/
theorem mem_pred_of_towerIndex_eq_add_single_of_isSeparatedTower {𝔐 R₁ : ℕ}
    {Ω : ℕ → Finset (BareSite ι L N K)} (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω)
    (hR : L ≤ R₁ * 𝔐) {i : ℕ} (hiK : i < K) {s : ι → ZMod (towerSize L N i)}
    (hs : s ∈ levelSites L N K Ω i) (μ : ι) {z : BareSite ι L N K}
    (hz : towerIndex L N K i z = s + Pi.single μ 1 ∨ towerIndex L N K i z + Pi.single μ 1 = s) :
    z ∈ Ω (K - i - 1) := by
  obtain ⟨y, hys, hyz⟩ := exists_towerIndex_eq_torusSupDist_le_of_adj hiK.le μ hz
  obtain ⟨x₀, hx₀f, hx₀e⟩ := Finset.mem_image.1 hs
  obtain ⟨-, hx₀l⟩ := Finset.mem_filter.1 hx₀f
  have hj : 1 ≤ K - i := by omega
  have hx₀j : x₀ ∈ Ω (K - i) := Nat.findGreatest_of_ne_zero hx₀l (by omega)
  have hyj : y ∈ Ω (K - i) := mem_of_towerIndex_eq_of_isSeparatedTower hΩ hiK.le (by omega)
    le_rfl (hys.trans hx₀e.symm) hx₀j
  refine Classical.byContradiction fun hz' ↦ ?_
  have hsep := hΩ.2.2 (K - i - 1) (by omega) y (by rwa [Nat.sub_add_cancel hj]) z hz'
  have h2 : L ^ (K - i) ≤ R₁ * 𝔐 * L ^ (0 + (K - i - 1)) := by
    rw [Nat.zero_add]
    calc L ^ (K - i) = L * L ^ (K - i - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
      _ ≤ R₁ * 𝔐 * L ^ (K - i - 1) := Nat.mul_le_mul_right _ hR
  omega

/-- **The two blocks of a bond with an end point in `Λ_j`, `j ≥ 1`, lie in `Ω₀`** (YM3
Proposition prop:determining-domain (iii), L2016–2018), for a separated sequence with
`L ≤ R₁ 𝔐` (`mem_of_towerIndex_mem_levelSites`,
`mem_pred_of_towerIndex_eq_add_single_of_isSeparatedTower`). -/
theorem mem_zero_of_towerIndex_of_isSeparatedTower {𝔐 R₁ : ℕ}
    {Ω : ℕ → Finset (BareSite ι L N K)} (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω)
    (hR : L ≤ R₁ * 𝔐) {i : ℕ} (hiK : i < K) {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b.site ∈ levelSites L N K Ω i ∨ b.site + Pi.single b.dir 1 ∈ levelSites L N K Ω i)
    {z : BareSite ι L N K}
    (hz : towerIndex L N K i z = b.site ∨ towerIndex L N K i z = b.site + Pi.single b.dir 1) :
    z ∈ Ω 0 := by
  have hanti : Ω (K - i - 1) ⊆ Ω 0 := hΩ.subset_of_le (Nat.zero_le _) (by omega)
  rcases hb with hb | hb
  · rcases hz with hz | hz
    · exact mem_of_towerIndex_mem_levelSites hΩ hiK.le (by rw [hz]; exact hb)
    · exact hanti (mem_pred_of_towerIndex_eq_add_single_of_isSeparatedTower hΩ hR hiK hb b.dir
        (Or.inl hz))
  · rcases hz with hz | hz
    · exact hanti (mem_pred_of_towerIndex_eq_add_single_of_isSeparatedTower hΩ hR hiK hb b.dir
        (Or.inr (by rw [hz])))
    · exact mem_of_towerIndex_mem_levelSites hΩ hiK.le (by rw [hz]; exact hb)

/-- **The two blocks of a full row lie in `Ω₀`** (YM3 Proposition prop:determining-domain:
`B^j(c_-), B^j(c_+) ⊂ Ω₀` for `c ∈ Γ_j`, under (iii), L2007–2018), for a separated sequence with
`L ≤ R₁ 𝔐`; at the bare level the blocks are the end points. -/
theorem mem_of_towerIndex_mem_fullRows {𝔐 R₁ : ℕ} {Ω : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω) (hR : L ≤ R₁ * 𝔐)
    {i : Fin (K + 1)} {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ fullRows L N K Ω i) {x : BareSite ι L N K}
    (hx : towerIndex L N K i x = c.site ∨ towerIndex L N K i x = c.site + Pi.single c.dir 1) :
    x ∈ Ω 0 := by
  obtain ⟨hlev, hs, ht⟩ := mem_fullRows.1 hc
  by_cases hiK : (i : ℕ) < K
  · exact mem_zero_of_towerIndex_of_isSeparatedTower hΩ hR hiK hlev hx
  · have hi : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
    have hcube {x₀ : BareSite ι L N K} (hx₀ : x₀ ∈ Ω 0)
        (h : towerIndex L N K i x = towerIndex L N K i x₀) : x ∈ Ω 0 :=
      mem_of_towerIndex_eq_of_isSeparatedTower hΩ hi (Nat.zero_le _) (by omega) h hx₀
    rcases hx with hx | hx
    · obtain ⟨x₀, hx₀, hx₀c⟩ := Finset.mem_image.1 hs
      exact hcube hx₀ (hx.trans hx₀c.symm)
    · obtain ⟨x₀, hx₀, hx₀c⟩ := Finset.mem_image.1 ht
      exact hcube hx₀ (hx.trans hx₀c.symm)

/-- **The links in the two blocks of a full row are inner** (`mem_of_towerIndex_mem_fullRows`; the
determining bond set `𝖣_j(c)` of prop:determining-domain, L2021–2025, is inner to `Ω₀`). -/
theorem mem_innerBonds_of_mem_fullRows {𝔐 R₁ : ℕ} {Ω : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω) (hR : L ≤ R₁ * 𝔐)
    {i : Fin (K + 1)} {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ fullRows L N K Ω i) (l : LatticeLink (BareSite ι L N K) ι)
    (h₁ : towerIndex L N K i l.site = c.site ∨
      towerIndex L N K i l.site = c.site + Pi.single c.dir 1)
    (h₂ : towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
      towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) :
    l ∈ innerBonds (Pi.single · 1) (Ω 0) :=
  (mem_innerBonds _).2 ⟨mem_of_towerIndex_mem_fullRows hΩ hR hc h₁,
    mem_of_towerIndex_mem_fullRows hΩ hR hc h₂⟩

/-- **A full row meeting `Ω'_{j+1}` is a full row of the smaller sequence** (YM3 proof of II-8-36,
L40675–40682: "By the definition of `Γ_q`, its other endpoint belongs to `Ω_q ∖ Ω_{q+1}` and hence
lies outside `Ω'_{q+1}`. Separation of the primed sequence, and the length `L^q` of `c` in
level-zero units, put this other endpoint inside `Ω'_q` […] consequently `c ∈ Γ'_q`"): for
separated sequences `Ω' ⊆ Ω` with `L ≤ R₁ 𝔐`, a row of `Γ_j(Ω)` with an end point whose block
meets `Ω'_{j+1}` (`levelInnerSites`) lies in `Γ_j(Ω')`. The end point in `Ω'_{j+1}` is not in
`Λ_j(Ω)` (`Ω_{j+1}` is a union of level-`j` blocks), so the other one is; its block is within
`L^j` of the block in `Ω'_{j+1}` (`exists_towerIndex_eq_torusSupDist_le_of_adj`), hence in
`Ω'_j`. -/
theorem mem_fullRows_of_mem_levelInnerSites {𝔐 R₁ : ℕ} {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω)
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j) {i : Fin (K + 1)}
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hc : c ∈ fullRows L N K Ω i)
    (hin : c.site ∈ levelInnerSites L N K Ω' i ∨
      c.site + Pi.single c.dir 1 ∈ levelInnerSites L N K Ω' i) :
    c ∈ fullRows L N K Ω' i := by
  have hi : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  have key (e₁ e₂ : ι → ZMod (towerSize L N i))
      (hadj : e₂ = e₁ + Pi.single c.dir 1 ∨ e₁ = e₂ + Pi.single c.dir 1)
      (he₁ : e₁ ∈ levelInnerSites L N K Ω' i)
      (hlev : e₁ ∈ levelSites L N K Ω i ∨ e₂ ∈ levelSites L N K Ω i) :
      e₂ ∈ levelSites L N K Ω' i ∧ e₁ ∈ (Ω' 0).image (towerIndex L N K i) ∧
        e₂ ∈ (Ω' 0).image (towerIndex L N K i) := by
    obtain ⟨x, hxf, hxe⟩ := Finset.mem_image.1 he₁
    obtain ⟨hx0, hxl⟩ := Finset.mem_filter.1 hxf
    have hlK := Multiscale.layer_le K Ω' x
    have hx' : x ∈ Ω' (K - i + 1) :=
      Multiscale.mem_of_le_layer (fun j _ hj ↦ hΩ'.1 j hj) (by omega) (by omega)
    have hne : e₁ ∉ levelSites L N K Ω i := by
      intro h
      obtain ⟨x₁, hx₁f, hx₁e⟩ := Finset.mem_image.1 h
      obtain ⟨-, hx₁l⟩ := Finset.mem_filter.1 hx₁f
      have hx₁ : x₁ ∈ Ω (K - i + 1) := mem_of_towerIndex_eq_of_isSeparatedTower hΩ hi
        (by omega) (by omega) (hx₁e.trans hxe.symm) (hsub _ (by omega) hx')
      have h1 : K - i + 1 ≤ Multiscale.layer K Ω x₁ := Nat.le_findGreatest (by omega) hx₁
      omega
    obtain ⟨x₂, hx₂f, hx₂e⟩ := Finset.mem_image.1 (hlev.resolve_left hne)
    obtain ⟨-, hx₂l⟩ := Finset.mem_filter.1 hx₂f
    have hx₂' : x₂ ∈ Ω' (K - i) := by
      refine Classical.byContradiction fun hn ↦ ?_
      have hz : towerIndex L N K i x₂ = e₁ + Pi.single c.dir 1 ∨
          towerIndex L N K i x₂ + Pi.single c.dir 1 = e₁ := by
        rcases hadj with h | h
        · exact Or.inl (hx₂e.trans h)
        · exact Or.inr (by rw [hx₂e, h])
      obtain ⟨y, hye, hyd⟩ := exists_towerIndex_eq_torusSupDist_le_of_adj hi c.dir hz
      have hy : y ∈ Ω' (K - i + 1) := mem_of_towerIndex_eq_of_isSeparatedTower hΩ' hi
        (by omega) (by omega) (hye.trans hxe.symm) hx'
      have hsep := hΩ'.2.2 (K - i) (by omega) y hy x₂ hn
      have h2 : L ^ (K - i) ≤ R₁ * 𝔐 * L ^ (0 + (K - i)) := by
        rw [Nat.zero_add]
        exact le_mul_of_one_le_left (Nat.zero_le _)
          ((Nat.one_le_iff_ne_zero.2 (NeZero.ne L)).trans hR)
      omega
    have hl' : Multiscale.layer K Ω' x₂ = K - i := by
      have h1 : K - i ≤ Multiscale.layer K Ω' x₂ := Nat.le_findGreatest (by omega) hx₂'
      have h2 := layer_le_layer_of_subset hsub x₂
      omega
    have hx₂0 : x₂ ∈ Ω' 0 := hΩ'.subset_of_le (Nat.zero_le _) (by omega) hx₂'
    exact ⟨Finset.mem_image.2 ⟨x₂, Finset.mem_filter.2 ⟨hx₂0, hl'⟩, hx₂e⟩,
      Finset.mem_image.2 ⟨x, hx0, hxe⟩, Finset.mem_image.2 ⟨x₂, hx₂0, hx₂e⟩⟩
  obtain ⟨hlev, -, -⟩ := mem_fullRows.1 hc
  rcases hin with hin | hin
  · obtain ⟨h₁, h₂, h₃⟩ := key c.site (c.site + Pi.single c.dir 1) (Or.inl rfl) hin hlev
    exact mem_fullRows.2 ⟨Or.inr h₁, h₂, h₃⟩
  · obtain ⟨h₁, h₂, h₃⟩ := key (c.site + Pi.single c.dir 1) c.site (Or.inr rfl) hin hlev.symm
    exact mem_fullRows.2 ⟨Or.inl h₁, h₃, h₂⟩

end Geometry

/-! ### The averaging induction -/

section Average

variable {n : Type*} [Fintype n] [DecidableEq n] [NeZero L] [NeZero N]

/-- **The averaging induction of II-8-36** (YM3 L40646–40670): let `Ω'` be separated with
`L ≤ R₁ 𝔐`, `A` two-block-local one-step maps (`hA`; the Lie mean `𝓜`, `stepMean_apply_congr`),
and `W` a field with the reduced `Ω'`-data of `U` (`hW`). The glued field `W̃` (`W` on the inner
bonds of `Ω'₀`, `U` elsewhere, `Finset.piecewise`) has the averages of `U` on every bond of every
level `i` (`q = K - i`) neither end point of which lies in `Ω'_{q+1}` (`levelInnerSites`):
"`(𝓜^q W̃)(c) = (𝓜^q U)(c)` if neither endpoint of `c` lies in `Ω'_{q+1}`". At the bare level
such an inner bond is a reduced row of `Ω'`; at a level `q ≥ 1` a bond with an end point in
`Ω'_q` is a reduced row of `Ω'` whose two blocks lie in `Ω'₀`
(`mem_zero_of_towerIndex_of_isSeparatedTower`); otherwise the double block misses `Ω'_q` and the
one-step map reads level-`(q-1)` bonds missing `Ω'_q` (`finestAverage_succ`, `hA`). -/
theorem finestAverage_piecewise_eq_of_notMem_levelInnerSites
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {𝔐 R₁ : ℕ} {Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    {U W : LevelField ι n L N K}
    (hW : ∀ (i : Fin (K + 1)), ∀ b ∈ reducedRows L N K Ω' i,
      finestAverage L N i W b A = finestAverage L N i U b A)
    {i : ℕ} (hi : i ≤ K) {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (h₁ : c.site ∉ levelInnerSites L N K Ω' i)
    (h₂ : c.site + Pi.single c.dir 1 ∉ levelInnerSites L N K Ω' i) :
    finestAverage L N i ((innerBonds (Pi.single · 1) (Ω' 0)).piecewise W U) c A =
      finestAverage L N i U c A := by
  set s := innerBonds (Pi.single · 1) (Ω' 0) with hs
  have caseA {i : ℕ} (hiK : i < K) {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
      (hlev : c.site ∈ levelSites L N K Ω' i ∨
        c.site + Pi.single c.dir 1 ∈ levelSites L N K Ω' i)
      (h₁ : c.site ∉ levelInnerSites L N K Ω' i)
      (h₂ : c.site + Pi.single c.dir 1 ∉ levelInnerSites L N K Ω' i) :
      finestAverage L N i (s.piecewise W U) c A = finestAverage L N i U c A := by
    have hz {z : BareSite ι L N K} (hz : towerIndex L N K i z = c.site ∨
        towerIndex L N K i z = c.site + Pi.single c.dir 1) : z ∈ Ω' 0 :=
      mem_zero_of_towerIndex_of_isSeparatedTower hΩ' hR hiK hlev hz
    have img (y : ι → ZMod (towerSize L N i))
        (hy : y = c.site ∨ y = c.site + Pi.single c.dir 1) :
        y ∈ (Ω' 0).image (towerIndex L N K i) :=
      Finset.mem_image.2 ⟨levelEmbedN L N K i y,
        hz (by rw [towerIndex_levelEmbedN hiK.le]; exact hy), towerIndex_levelEmbedN hiK.le y⟩
    have hcR : c ∈ reducedRows L N K Ω' ⟨i, by omega⟩ := mem_reducedRows.2
      ⟨mem_retainedBonds.2 ⟨hlev, h₁, h₂⟩, img _ (Or.inl rfl), img _ (Or.inr rfl)⟩
    calc finestAverage L N i (s.piecewise W U) c A = finestAverage L N i W c A :=
          finestAverage_congr_of_twoBlock hA hiK.le fun l g₁ g₂ ↦
            Finset.piecewise_eq_of_mem _ _ _ ((mem_innerBonds _).2 ⟨hz g₁, hz g₂⟩)
      _ = finestAverage L N i U c A := hW ⟨i, by omega⟩ c hcR
  have base (c : LatticeLink (BareSite ι L N K) ι) (h₁ : c.site ∉ levelInnerSites L N K Ω' K)
      (h₂ : c.site + Pi.single c.dir 1 ∉ levelInnerSites L N K Ω' K) :
      finestAverage L N K (s.piecewise W U) c A = finestAverage L N K U c A := by
    rw [finestAverage_self_apply_of_map, finestAverage_self_apply_of_map]
    by_cases hc : c ∈ s
    · rw [Finset.piecewise_eq_of_mem _ _ _ hc]
      obtain ⟨hc₁, hc₂⟩ := (mem_innerBonds _).1 hc
      have hlev (y : BareSite ι L N K) (hy0 : y ∈ Ω' 0) (hy : y ∉ levelInnerSites L N K Ω' K) :
          y ∈ levelSites L N K Ω' K := by
        refine Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy0, ?_⟩, towerIndex_self y⟩
        by_contra hne
        exact hy (Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy0, by omega⟩, towerIndex_self y⟩)
      have hcR : c ∈ reducedRows L N K Ω' (Fin.last K) := mem_reducedRows.2
        ⟨mem_retainedBonds.2 ⟨Or.inl (hlev _ hc₁ h₁), h₁, h₂⟩,
          Finset.mem_image.2 ⟨c.site, hc₁, towerIndex_self _⟩,
          Finset.mem_image.2 ⟨_, hc₂, towerIndex_self _⟩⟩
      have h : finestAverage L N K W c A = finestAverage L N K U c A := hW (Fin.last K) c hcR
      rwa [finestAverage_self_apply_of_map, finestAverage_self_apply_of_map] at h
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hc]
  suffices key : ∀ k i, i + k = K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      c.site ∉ levelInnerSites L N K Ω' i →
      c.site + Pi.single c.dir 1 ∉ levelInnerSites L N K Ω' i →
      finestAverage L N i (s.piecewise W U) c A = finestAverage L N i U c A from
    key (K - i) i (by omega) c h₁ h₂
  intro k
  induction k with
  | zero =>
    intro i hik c h₁ h₂
    have hiK : i = K := by omega
    cases hiK
    exact base c h₁ h₂
  | succ k ih =>
    intro i hik c h₁ h₂
    have hi1 : i + 1 ≤ K := by omega
    by_cases hlev : c.site ∈ levelSites L N K Ω' i ∨
        c.site + Pi.single c.dir 1 ∈ levelSites L N K Ω' i
    · exact caseA (by omega) hlev h₁ h₂
    rw [not_or] at hlev
    have hblk (y : ι → ZMod (towerSize L N (i + 1)))
        (hy : torusBlockIndex L (towerSize L N i) y = c.site ∨
          torusBlockIndex L (towerSize L N i) y = c.site + Pi.single c.dir 1) :
        y ∉ levelInnerSites L N K Ω' (i + 1) := by
      intro hyin
      obtain ⟨x, hxf, hxy⟩ := Finset.mem_image.1 hyin
      obtain ⟨hx0, hxl⟩ := Finset.mem_filter.1 hxf
      have hxi : towerIndex L N K i x = c.site ∨
          towerIndex L N K i x = c.site + Pi.single c.dir 1 := by
        rw [← torusBlockIndex_towerIndex_succ hi1, hxy]
        exact hy
      rcases Nat.lt_or_ge (K - i) (Multiscale.layer K Ω' x) with hgt | hle
      · rcases hxi with hxi | hxi
        · exact h₁ (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx0, hgt⟩, hxi⟩)
        · exact h₂ (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx0, hgt⟩, hxi⟩)
      · have heq : Multiscale.layer K Ω' x = K - i := by omega
        rcases hxi with hxi | hxi
        · exact hlev.1 (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx0, heq⟩, hxi⟩)
        · exact hlev.2 (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx0, heq⟩, hxi⟩)
    exact (congrFun (finestAverage_succ hi1 (s.piecewise W U) A) c).trans
      ((hA i c _ _ fun l g₁ g₂ ↦ ih (i + 1) (by omega) l (hblk _ g₁) (hblk _ g₂)).trans
        (congrFun (finestAverage_succ hi1 U A) c).symm)

/-- **The datum of the glued field: reduced sets** (YM3 L40671–40673: "For reduced sets, every
original row of level `q` misses `Ω_{q+1}` and hence `Ω'_{q+1}`, so this induction preserves the
original datum"): for `Ω'_j ⊆ Ω_j`, a reduced row of `Ω` has the average of `U` at the glued
field (`finestAverage_piecewise_eq_of_notMem_levelInnerSites`). -/
theorem finestAverage_piecewise_eq_of_mem_reducedRows
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {𝔐 R₁ : ℕ} {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j) {U W : LevelField ι n L N K}
    (hW : ∀ (i : Fin (K + 1)), ∀ b ∈ reducedRows L N K Ω' i,
      finestAverage L N i W b A = finestAverage L N i U b A)
    {i : Fin (K + 1)} {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ reducedRows L N K Ω i) :
    finestAverage L N i ((innerBonds (Pi.single · 1) (Ω' 0)).piecewise W U) c A =
      finestAverage L N i U c A := by
  obtain ⟨-, h₁, h₂⟩ := mem_reducedRows_iff_mem_fullRows.1 hc
  exact finestAverage_piecewise_eq_of_notMem_levelInnerSites hA hΩ' hR hW (Nat.le_of_lt_succ i.2)
    (fun h ↦ h₁ (levelInnerSites_subset_of_subset hsub _ h))
    (fun h ↦ h₂ (levelInnerSites_subset_of_subset hsub _ h))

/-- **The datum of the glued field: full sets** (YM3 L40673–40684: "For full sets, it remains to
consider `c ∈ Γ_q` meeting `Ω'_{q+1}` […] `c ∈ Γ'_q`. Its double block lies in `Ω'_0`, and its
average is fixed by the full datum `V'`"): for separated `Ω' ⊆ Ω` with `L ≤ R₁ 𝔐` and `W` with
the full `Ω'`-data of `U`, a full row of `Ω` has the average of `U` at the glued field
(`mem_fullRows_of_mem_levelInnerSites`, `mem_innerBonds_of_mem_fullRows`). -/
theorem finestAverage_piecewise_eq_of_mem_fullRows
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {𝔐 R₁ : ℕ} {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω)
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j) {U W : LevelField ι n L N K}
    (hW : ∀ (i : Fin (K + 1)), ∀ b ∈ fullRows L N K Ω' i,
      finestAverage L N i W b A = finestAverage L N i U b A)
    {i : Fin (K + 1)} {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ fullRows L N K Ω i) :
    finestAverage L N i ((innerBonds (Pi.single · 1) (Ω' 0)).piecewise W U) c A =
      finestAverage L N i U c A := by
  by_cases hin : c.site ∈ levelInnerSites L N K Ω' i ∨
      c.site + Pi.single c.dir 1 ∈ levelInnerSites L N K Ω' i
  · have hc' := mem_fullRows_of_mem_levelInnerSites hΩ hΩ' hR hsub hc hin
    calc finestAverage L N i ((innerBonds (Pi.single · 1) (Ω' 0)).piecewise W U) c A =
          finestAverage L N i W c A :=
          finestAverage_congr_of_twoBlock hA (Nat.le_of_lt_succ i.2) fun l g₁ g₂ ↦
            Finset.piecewise_eq_of_mem _ _ _ (mem_innerBonds_of_mem_fullRows hΩ' hR hc' l g₁ g₂)
      _ = finestAverage L N i U c A := hW i c hc'
  · rw [not_or] at hin
    exact finestAverage_piecewise_eq_of_notMem_levelInnerSites hA hΩ' hR
      (fun i' b hb ↦ hW i' b (reducedRows_subset_fullRows Ω' i' hb)) (Nat.le_of_lt_succ i.2)
      hin.1 hin.2

end Average

/-! ### The crossing plaquettes -/

section Crossing

variable [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **A corner of a plaquette is within one of its site** in the torus sup distance. -/
theorem torusSupDist_le_one_of_mem_corners {T : ℕ} [NeZero T]
    {p : LatticePlaquette (ι → ZMod T) ι} {x : ι → ZMod T}
    (hx : x ∈ p.corners (Pi.single · 1)) : ZMod.torusSupDist x p.site ≤ 1 := by
  have h01 (a : ZMod T) (ha : a = 0 ∨ a = 1) : a.valMinAbs.natAbs ≤ 1 := by
    rcases ha with rfl | rfl
    · simp
    · exact ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (k := 1) (by simp)
  have hne : p.dir1 ≠ p.dir2 := p.dir1_lt_dir2.ne
  rw [corners_eq] at hx
  refine ZMod.torusSupDist_le_iff.2 fun ν ↦ h01 _ ?_
  rcases hx with rfl | rfl | rfl | rfl
  · simp
  · simp only [Pi.add_apply, add_sub_cancel_left, Pi.single_apply]
    split_ifs <;> simp
  · simp only [Pi.add_apply, add_sub_cancel_left, Pi.single_apply]
    split_ifs <;> simp
  · simp only [Pi.add_apply, add_assoc, add_sub_cancel_left, Pi.single_apply]
    split_ifs with h1 h2 h2 <;> simp_all

omit [NeZero L] [NeZero N] in
/-- **Two corners of a plaquette are within two** in the torus sup distance (via its site). -/
theorem torusSupDist_le_two_of_mem_corners {T : ℕ} [NeZero T]
    {p : LatticePlaquette (ι → ZMod T) ι} {x y : ι → ZMod T}
    (hx : x ∈ p.corners (Pi.single · 1)) (hy : y ∈ p.corners (Pi.single · 1)) :
    ZMod.torusSupDist x y ≤ 2 :=
  (ZMod.torusSupDist_triangle x p.site y).trans (add_le_add (torusSupDist_le_one_of_mem_corners hx)
    ((ZMod.torusSupDist_comm p.site y).trans_le (torusSupDist_le_one_of_mem_corners hy)))

/-- **The inner bonds of a plaquette crossing `Ω'₀` are reduced bare rows** (YM3 proof of II-8-36,
L40685–40688: "A bare plaquette crossing `Ω'_0` has no corner in `Ω'_1`, by separation. Each of
its bonds inner to `Ω'_0` is therefore a reduced level-zero determining row"): for a separated
`Ω'` with `L ≤ R₁ 𝔐`, a link inner to `Ω'₀` of a plaquette with a corner outside `Ω'₀` is a
reduced row of the finest level (both corners at distance `≤ 2 ≤ R₁ 𝔐 + 1` from that corner,
`torusSupDist_le_two_of_mem_corners`, lie outside `Ω'₁`). -/
theorem mem_reducedRows_last_of_mem_links {𝔐 R₁ : ℕ} {Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    {p : LatticePlaquette (BareSite ι L N K) ι}
    (hp : ¬ p.corners (Pi.single · 1) ⊆ (↑(Ω' 0) : Set (BareSite ι L N K)))
    {l : LatticeLink (BareSite ι L N K) ι} (hl : l ∈ p.links (Pi.single · 1))
    (hl' : l ∈ innerBonds (Pi.single · 1) (Ω' 0)) : l ∈ reducedRows L N K Ω' (Fin.last K) := by
  obtain ⟨z, hzc, hz⟩ := Set.not_subset.1 hp
  obtain ⟨hc₁, hc₂⟩ := endpoints_mem_of_mem_domainLinks (Ξ := p.corners (Pi.single · 1))
    ⟨p, subset_rfl, hl⟩
  obtain ⟨hl₁, hl₂⟩ := (mem_innerBonds _).1 hl'
  have hlay (x : BareSite ι L N K) (hxc : x ∈ p.corners (Pi.single · 1)) :
      Multiscale.layer K Ω' x = 0 := by
    by_contra h0
    have hlK := Multiscale.layer_le K Ω' x
    have hx1 : x ∈ Ω' (0 + 1) :=
      Multiscale.mem_of_le_layer (fun j _ hj ↦ hΩ'.1 j hj) (by omega) (by omega)
    have hsep := hΩ'.2.2 0 (by omega) x hx1 z hz
    have hd := torusSupDist_le_two_of_mem_corners hxc hzc
    simp only [Nat.add_zero, pow_zero, mul_one] at hsep
    have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    omega
  have hlev (x : BareSite ι L N K) (hx0 : x ∈ Ω' 0) (hxc : x ∈ p.corners (Pi.single · 1)) :
      x ∈ levelSites L N K Ω' K :=
    Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx0, by rw [hlay x hxc, Nat.sub_self]⟩,
      towerIndex_self x⟩
  have hinn (x : BareSite ι L N K) (hxc : x ∈ p.corners (Pi.single · 1)) :
      x ∉ levelInnerSites L N K Ω' K := by
    intro hx
    obtain ⟨x', hx'f, hx'x⟩ := Finset.mem_image.1 hx
    obtain ⟨-, hx'l⟩ := Finset.mem_filter.1 hx'f
    rw [towerIndex_self] at hx'x
    subst hx'x
    rw [hlay x' hxc] at hx'l
    omega
  exact mem_reducedRows.2 ⟨mem_retainedBonds.2 ⟨Or.inl (hlev _ hl₁ hc₁), hinn _ hc₁, hinn _ hc₂⟩,
    Finset.mem_image.2 ⟨_, hl₁, towerIndex_self _⟩, Finset.mem_image.2 ⟨_, hl₂, towerIndex_self _⟩⟩

/-- **The action identity of II-8-36** (YM3 L40688–40690: "all its other bonds retain their values
in `U`. Hence `A_{Ω_0}(W̃) - A_{Ω'_0}(W)` is independent of `W`"): for separated `Ω'` with
`L ≤ R₁ 𝔐` and `Ω'₀ ⊆ Ω₀`, and a field `W` equal to `U` on the reduced bare rows of `Ω'`, the
glued field satisfies `A_{Ω₀}(W̃) + A_{Ω'₀}(U) = A_{Ω'₀}(W) + A_{Ω₀}(U)`: an inner plaquette of
`Ω'₀` reads `W̃ = W`, an inner plaquette of `Ω₀` crossing `Ω'₀` reads `W̃ = U`
(`mem_reducedRows_last_of_mem_links`). -/
theorem domainWilsonAction_piecewise_innerBonds {n : Type*} [Fintype n] [DecidableEq n]
    {𝔐 R₁ : ℕ} {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    (hsub : Ω' 0 ⊆ Ω 0) {U W : LevelField ι n L N K}
    (hW : ∀ b ∈ reducedRows L N K Ω' (Fin.last K), W b = U b) :
    domainWilsonAction (↑(Ω 0) : Set (BareSite ι L N K))
        ((innerBonds (Pi.single · 1) (Ω' 0)).piecewise W U) +
      domainWilsonAction (↑(Ω' 0) : Set (BareSite ι L N K)) U =
    domainWilsonAction (↑(Ω' 0) : Set (BareSite ι L N K)) W +
      domainWilsonAction (↑(Ω 0) : Set (BareSite ι L N K)) U := by
  set s := innerBonds (Pi.single · 1) (Ω' 0) with hs
  have hin (p : LatticePlaquette (BareSite ι L N K) ι)
      (hp : p.corners (Pi.single · 1) ⊆ (↑(Ω' 0) : Set (BareSite ι L N K)))
      (l : LatticeLink (BareSite ι L N K) ι) (hl : l ∈ p.links (Pi.single · 1)) : l ∈ s :=
    (mem_innerBonds _).2 (endpoints_mem_of_mem_domainLinks ⟨p, hp, hl⟩)
  unfold domainWilsonAction
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h' : p.corners (Pi.single · 1) ⊆ (↑(Ω' 0) : Set (BareSite ι L N K))
  · have h : p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (BareSite ι L N K)) :=
      h'.trans (Finset.coe_subset.2 hsub)
    have e : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField (s.piecewise W U)) p =
        plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p :=
      plaquetteHolonomy_congr_of_links fun l hl ↦ by
        simp only [toUnitaryLevelField, Finset.piecewise_eq_of_mem _ _ _ (hin p h' l hl)]
    simp only [ite_eq_left h, ite_eq_left h', e]
  · simp only [ite_eq_right h', add_zero, zero_add]
    by_cases h : p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (BareSite ι L N K))
    · have e : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField (s.piecewise W U)) p =
          plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :=
        plaquetteHolonomy_congr_of_links fun l hl ↦ by
          by_cases hl' : l ∈ s
          · simp only [toUnitaryLevelField, Finset.piecewise_eq_of_mem _ _ _ hl',
              hW l (mem_reducedRows_last_of_mem_links hΩ' hR h' hl hl')]
          · simp only [toUnitaryLevelField, Finset.piecewise_eq_of_notMem _ _ _ hl']
      simp only [ite_eq_left h, e]
    · simp only [ite_eq_right h]

end Crossing

/-! ### The critical configurations over a datum on a row family, and their restriction -/

section Critical

variable {n : Type*} [Fintype n] [DecidableEq n] [NeZero L] [NeZero N]

variable (L N K) in
/-- **The critical configurations over a datum on a row family** (YM3 Definition I-3-79/80,
L2096–2103: `C(𝐂, V) = {U : M_𝐂(U) = V}` for a row family `𝐂 ⊂ 𝐁` with members `𝐂 ∩ Γ_j`; the
criticality of L3205–3211): `IsCriticalConfiguration` in the matrix coordinates of the links,
for the action on `Ω₀` (`domainWilsonAction`), the datum map `U ↦ (M^{K-i} U)|_{R i}` (the averages
`finestAverage` by the one-step maps `A`) and the class `Set.univ` (every differentiable curve of
the fibre). `reducedCriticalSet` is the instance at the reduced rows
(`reducedCriticalSet_eq_rowCriticalSet`); the full set `𝐁` is `fullRows`. -/
def rowCriticalSet (Ω : ℕ → Finset (BareSite ι L N K)) (R : RowFamily ι L N K)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (V : (i : Fin (K + 1)) → ↥(R i) → Matrix.specialUnitaryGroup n ℂ) :
    Set (LevelField ι n L N K) :=
  {U | IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
    (domainWilsonAction (↑(Ω 0) : Set (BareSite ι L N K)))
    (fun (W : LevelField ι n L N K) (i : Fin (K + 1)) (b : ↥(R i)) ↦
      finestAverage L N i W b.1 A) Set.univ V U}

/-- **The reduced critical set is the row critical set of the reduced rows.** -/
theorem reducedCriticalSet_eq_rowCriticalSet (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ) :
    reducedCriticalSet L N K Ω A V = rowCriticalSet L N K Ω (reducedRows L N K Ω) A V :=
  rfl

/-- **Witness of the row critical set**: the flat field is critical over its own datum (it
minimises the nonnegative action, which vanishes there). -/
theorem one_mem_rowCriticalSet [Nonempty n] (Ω : ℕ → Finset (BareSite ι L N K))
    (R : RowFamily ι L N K) (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) :
    (1 : LevelField ι n L N K) ∈ rowCriticalSet L N K Ω R A
      (fun i b ↦ finestAverage L N i (1 : LevelField ι n L N K) b.1 A) := by
  obtain ⟨S, hS, hSU⟩ := exists_differentiable_domainWilsonAction (L := L) (N := N) (n := n)
    (m := K) (↑(Ω 0) : Set (BareSite ι L N K))
  simp only [rowCriticalSet, Set.mem_ofPred_eq]
  refine IsMinimalConfiguration.isCriticalConfiguration (S' := S) (fun U ↦ hSU U) (hS _)
    ⟨Set.mem_univ _, rfl, fun U' _ _ ↦ ?_⟩
  rw [domainWilsonAction_one]
  exact domainWilsonAction_nonneg _ _

/-- **Criticality restricts along the glued curve** (YM3 proof of II-8-36, L40640–40645,
L40688–40692: "Glue any differentiable curve through `U'` in `C(𝐂', V')` in this way. It gives a
differentiable curve through `U` in `C(𝐂, V)`, and differentiation of this action identity proves
criticality of `U'`"): for separated `Ω' ⊆ Ω` (`L ≤ R₁ 𝔐`), two-block-local `A`, row families
`R` of `Ω` and `R'` of `Ω'` such that every row of `R` either lies in `R'` or misses
`Ω'_{q+1}` (`hRR`), `R'` contains the reduced rows of `Ω'` and has its two-block links inner to
`Ω'₀` (`hblk`), a critical `U ∈ C(R, V)` gives: every `U₁` equal to `U` on the inner bonds of
`Ω'₀` (e.g. `U' = U|_{Ω'₀}`) is critical in `C(R', M_{R'}(U₁))`. A curve `γ` through `U₁` in that
fibre glues to `γ̃ = γ` on the inner bonds of `Ω'₀`, `U` elsewhere: a differentiable curve through
`U` in `C(R, V)` (`finestAverage_piecewise_eq_of_notMem_levelInnerSites`) with
`A_{Ω'₀}(γ) = A_{Ω₀}(γ̃) + const` (`domainWilsonAction_piecewise_innerBonds`). -/
theorem mem_rowCriticalSet_of_eqOn_innerBonds
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {𝔐 R₁ : ℕ} {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j) {R R' : RowFamily ι L N K}
    (hRR : ∀ (i : Fin (K + 1)), ∀ c ∈ R i, c ∈ R' i ∨
      (c.site ∉ levelInnerSites L N K Ω' i ∧
        c.site + Pi.single c.dir 1 ∉ levelInnerSites L N K Ω' i))
    (hred : ∀ i, reducedRows L N K Ω' i ⊆ R' i)
    (hblk : ∀ (i : Fin (K + 1)), ∀ c ∈ R' i, ∀ l : LatticeLink (BareSite ι L N K) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω' 0))
    {V : (i : Fin (K + 1)) → ↥(R i) → Matrix.specialUnitaryGroup n ℂ}
    {U U₁ : LevelField ι n L N K} (hU : U ∈ rowCriticalSet L N K Ω R A V)
    (hU₁ : ∀ l ∈ innerBonds (Pi.single · 1) (Ω' 0), U₁ l = U l) :
    U₁ ∈ rowCriticalSet L N K Ω' R' A (fun i b ↦ finestAverage L N i U₁ b.1 A) := by
  obtain ⟨-, hV, hcrit⟩ := hU
  set s := innerBonds (Pi.single · 1) (Ω' 0) with hs
  have hM₁ (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) (hb : b ∈ R' i) :
      finestAverage L N i U₁ b A = finestAverage L N i U b A :=
    finestAverage_congr_of_twoBlock hA (Nat.le_of_lt_succ i.2) fun l g₁ g₂ ↦
      hU₁ l (hblk i b hb l g₁ g₂)
  refine ⟨Set.mem_univ _, rfl, fun γ hγ hev hd ↦ ?_⟩
  have hW (t : ℝ) (ht : (fun (i : Fin (K + 1)) (b : ↥(R' i)) ↦ finestAverage L N i (γ t) b.1 A) =
      fun (i : Fin (K + 1)) (b : ↥(R' i)) ↦ finestAverage L N i U₁ b.1 A) (i : Fin (K + 1))
      (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) (hb : b ∈ R' i) :
      finestAverage L N i (γ t) b A = finestAverage L N i U b A :=
    (congrFun (congrFun ht i) ⟨b, hb⟩).trans (hM₁ i b hb)
  have hglue (t : ℝ) (ht : (fun (i : Fin (K + 1)) (b : ↥(R' i)) ↦
      finestAverage L N i (γ t) b.1 A) =
        fun (i : Fin (K + 1)) (b : ↥(R' i)) ↦ finestAverage L N i U₁ b.1 A) :
      (fun (i : Fin (K + 1)) (b : ↥(R i)) ↦ finestAverage L N i (s.piecewise (γ t) U) b.1 A) =
        V := by
    rw [← hV]
    funext i b
    rcases hRR i b.1 b.2 with hb | ⟨h₁, h₂⟩
    · exact (finestAverage_congr_of_twoBlock hA (Nat.le_of_lt_succ i.2)
        (U := s.piecewise (γ t) U) (U' := γ t) fun l g₁ g₂ ↦
          Finset.piecewise_eq_of_mem _ _ _ (hblk i b.1 hb l g₁ g₂)).trans (hW t ht i b.1 hb)
    · exact finestAverage_piecewise_eq_of_notMem_levelInnerSites hA hΩ' hR
        (fun i' b' hb' ↦ hW t ht i' b' (hred i' hb')) (Nat.le_of_lt_succ i.2) h₁ h₂
  have hγ0 : s.piecewise (γ 0) U = U := by
    rw [hγ]
    funext l
    by_cases hl : l ∈ s
    · rw [Finset.piecewise_eq_of_mem _ _ _ hl, hU₁ l hl]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hl]
  have hd' : DifferentiableAt ℝ (fun t l ↦
      ((s.piecewise (γ t) U l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)) 0 := by
    refine differentiableAt_pi.2 fun l ↦ ?_
    by_cases hl : l ∈ s
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hl]
      exact differentiableAt_pi.1 hd l
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hl]
      exact differentiableAt_const _
  have key := hcrit (fun t ↦ s.piecewise (γ t) U) hγ0
    (hev.mono fun t ht ↦ ⟨Set.mem_univ _, hglue t ht.2⟩) hd'
  have hS : (fun t ↦ domainWilsonAction (↑(Ω' 0) : Set (BareSite ι L N K)) (γ t)) =ᶠ[𝓝 0]
      fun t ↦ domainWilsonAction (↑(Ω 0) : Set (BareSite ι L N K)) (s.piecewise (γ t) U) +
        (domainWilsonAction (↑(Ω' 0) : Set (BareSite ι L N K)) U -
          domainWilsonAction (↑(Ω 0) : Set (BareSite ι L N K)) U) := by
    filter_upwards [hev] with t ht
    have h := domainWilsonAction_piecewise_innerBonds hΩ' hR (hsub 0 (Nat.zero_le _))
      (W := γ t) (U := U) fun b hb ↦ by
        have h : finestAverage L N K (γ t) b A = finestAverage L N K U b A :=
          hW t ht.2 (Fin.last K) b (hred _ hb)
        rwa [finestAverage_self_apply_of_map, finestAverage_self_apply_of_map] at h
    linarith
  exact (key.add_const _).congr_of_eventuallyEq hS

end Critical

/-! ### Regularity of the restriction -/

section Regularity

omit [Fintype ι] in
/-- **The layer of a plaquette decreases with the regions** (`layer_le_layer_of_subset`). -/
theorem plaquetteLayer_le_of_subset {X : Type*} [AddCommGroup X] [DecidableEq X] (e : ι → X)
    {k : ℕ} {Ω Ω' : ℕ → Finset X} (h : ∀ j ≤ k, Ω' j ⊆ Ω j) (p : LatticePlaquette X ι) :
    plaquetteLayer e k Ω' p ≤ plaquetteLayer e k Ω p :=
  max_le_max (max_le_max (layer_le_layer_of_subset h _) (layer_le_layer_of_subset h _))
    (max_le_max (layer_le_layer_of_subset h _) (layer_le_layer_of_subset h _))

omit [Fintype ι] [LinearOrder ι] in
/-- **The layer of a link decreases with the regions** (`layer_le_layer_of_subset`). -/
theorem linkLayer_le_of_subset {X : Type*} [AddCommGroup X] [DecidableEq X] (e : ι → X)
    {k : ℕ} {Ω Ω' : ℕ → Finset X} (h : ∀ j ≤ k, Ω' j ⊆ Ω j) (l : LatticeLink X ι) :
    linkLayer e k Ω' l ≤ linkLayer e k Ω l :=
  max_le_max (layer_le_layer_of_subset h _) (layer_le_layer_of_subset h _)

omit [Fintype ι] in
/-- **The guarded regularity class at a constant radius shrinks to fewer plaquettes and links of
smaller layer** (YM3 L40695–40701: "the highest layer index `λ'` of its corners or endpoints
satisfies `λ' ≤ λ` […] restriction multiplies the curvature quantity by `L^{-2(λ-λ')}` and the
current quantity by `L^{-3(λ-λ')}` […] Both factors are at most one"): for `L ≥ 1`, if every
plaquette of `P'` lies in `P` with layer for `Ω'` at most that for `Ω`, and likewise for the
links, the class of `(Ω, P, B)` lies in that of `(Ω', P', B')` at the same radius `r`. -/
theorem guardedRegularSet_const_subset {X A : Type*} [AddCommGroup X] [DecidableEq X]
    [CStarAlgebra A] (e : ι → X) (S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A)
    {L : ℕ} (hL : 1 ≤ L) (r : ℝ) {Ω Ω' : ℕ → Finset X} (k : ℕ)
    {P P' : Set (LatticePlaquette X ι)} {B B' : Set (LatticeLink X ι)}
    (hP : ∀ p ∈ P', p ∈ P ∧ plaquetteLayer e k Ω' p ≤ plaquetteLayer e k Ω p)
    (hB : ∀ l ∈ B', l ∈ B ∧ linkLayer e k Ω' l ≤ linkLayer e k Ω l) :
    guardedRegularSet e S L (fun _ ↦ r) (fun _ ↦ r) Ω k P B ⊆
      guardedRegularSet e S L (fun _ ↦ r) (fun _ ↦ r) Ω' k P' B' := by
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hmono (a b m : ℕ) (hab : a ≤ b) : levelSpacing L b ^ m ≤ levelSpacing L a ^ m := by
    unfold levelSpacing
    have hpa : (0 : ℝ) < (L : ℝ) ^ a := pow_pos (by linarith) a
    exact pow_le_pow_left₀ (inv_nonneg.2 (pow_nonneg (by linarith) b))
      (inv_anti₀ hpa (pow_le_pow_right₀ h1 hab)) m
  have hspos (j m : ℕ) : 0 < levelSpacing L j ^ m :=
    pow_pos (levelSpacing_pos (by omega) j) m
  rintro U ⟨hU₁, hU₂⟩
  refine ⟨fun p hp ↦ ?_, fun l hl ↦ ?_⟩
  · obtain ⟨hpP, hle⟩ := hP p hp
    have h := hU₁ p hpP
    have hr : 0 ≤ r := by
      have h0 := (norm_nonneg (((plaquetteHolonomy e U p : unitary A) : A) - 1)).trans_lt h
      nlinarith [hspos (plaquetteLayer e k Ω p) 2]
    exact h.trans_le (mul_le_mul_of_nonneg_left (hmono _ _ 2 hle) hr)
  · obtain ⟨hlB, hle⟩ := hB l hl
    have h := hU₂ l hlB
    have hr : 0 ≤ r := by
      have h0 := (norm_nonneg (S U l)).trans_lt h
      nlinarith [hspos (linkLayer e k Ω l) 3]
    exact h.trans_le (mul_le_mul_of_nonneg_left (hmono _ _ 3 hle) hr)

variable {n : Type*} [Fintype n] [DecidableEq n] [NeZero L]

omit [NeZero L] in
/-- The inner plaquettes of a smaller sequence are inner plaquettes of smaller layer. -/
theorem innerPlaquettes_subset {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (h : ∀ j ≤ K, Ω' j ⊆ Ω j) :
    ∀ p ∈ {p : LatticePlaquette (BareSite ι L N K) ι |
        p.corners (Pi.single · 1) ⊆ (↑(Ω' 0) : Set (BareSite ι L N K))},
      p ∈ {p : LatticePlaquette (BareSite ι L N K) ι |
        p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (BareSite ι L N K))} ∧
      plaquetteLayer (Pi.single · 1) K Ω' p ≤ plaquetteLayer (Pi.single · 1) K Ω p :=
  fun p hp ↦ ⟨Set.Subset.trans (a := p.corners (Pi.single · 1)) hp
    (Finset.coe_subset.2 (h 0 (Nat.zero_le _))), plaquetteLayer_le_of_subset _ h p⟩

omit [NeZero L] in
/-- The full links of a smaller sequence are full links of smaller layer. -/
theorem fullLinks_subset {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (h : ∀ j ≤ K, Ω' j ⊆ Ω j) :
    ∀ l ∈ fullLinks (Pi.single · 1) (↑(Ω' 0) : Set (BareSite ι L N K)),
      l ∈ fullLinks (Pi.single · 1) (↑(Ω 0) : Set (BareSite ι L N K)) ∧
      linkLayer (Pi.single · 1) K Ω' l ≤ linkLayer (Pi.single · 1) K Ω l :=
  fun l hl ↦ ⟨fun p hlp ↦ (hl p hlp).trans (Finset.coe_subset.2 (h 0 (Nat.zero_le _))),
    linkLayer_le_of_subset _ h l⟩

/-- **`𝔘′_k(r)` restricts to a smaller sequence at the same radius** (YM3 L40695–40701; the class
of I-58-22, `regularCriticalDomain`): for `Ω'_j ⊆ Ω_j`, an inner plaquette or full link of `Ω'₀`
is one of `Ω₀`, with a smaller layer (`guardedRegularSet_const_subset`). -/
theorem regularCriticalDomain_subset {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (h : ∀ j ≤ K, Ω' j ⊆ Ω j) (r : ℝ) :
    regularCriticalDomain (n := n) L N K Ω r ⊆ regularCriticalDomain L N K Ω' r := by
  intro U hU
  simp only [regularCriticalDomain, Set.mem_ofPred_eq] at hU ⊢
  exact guardedRegularSet_const_subset (Pi.single · 1) _
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne L)) r K (innerPlaquettes_subset h) (fullLinks_subset h) hU

/-- **`𝔘_k(𝐁, r)` restricts to a smaller sequence at the same radius** (YM3 L40695–40701; the
class of eq:regional-regularity, `localRegularSet`): as `regularCriticalDomain_subset`. -/
theorem localRegularSet_subset {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (h : ∀ j ≤ K, Ω' j ⊆ Ω j) (r : ℝ) :
    localRegularSet (n := n) L N K Ω r ⊆ localRegularSet L N K Ω' r := by
  intro U hU
  simp only [localRegularSet, Set.mem_ofPred_eq] at hU ⊢
  exact guardedRegularSet_const_subset (Pi.single · 1) _
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne L)) r K (innerPlaquettes_subset h) (fullLinks_subset h) hU

end Regularity

/-! ### Lemma II-8-36 -/

section Restriction

variable {n : Type*} [Fintype n] [DecidableEq n] [NeZero L] [NeZero N]

/-- **Criticality restricts, reduced sets** (II-8-36 at `(𝐂, 𝐂') = (𝐁^♭, 𝐁'^♭)`, the criticality
clause; `mem_rowCriticalSet_of_eqOn_innerBonds`): a reduced row of `Ω` misses `Ω'_{q+1}`. -/
theorem mem_reducedCriticalSet_of_eqOn_innerBonds
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {𝔐 R₁ : ℕ} {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j)
    {V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ}
    {U U₁ : LevelField ι n L N K} (hU : U ∈ reducedCriticalSet L N K Ω A V)
    (hU₁ : ∀ l ∈ innerBonds (Pi.single · 1) (Ω' 0), U₁ l = U l) :
    U₁ ∈ reducedCriticalSet L N K Ω' A (fun i b ↦ finestAverage L N i U₁ b.1 A) :=
  mem_rowCriticalSet_of_eqOn_innerBonds hA hΩ' hR hsub
    (fun _ _ hc ↦ Or.inr (by
      obtain ⟨-, h₁, h₂⟩ := mem_reducedRows_iff_mem_fullRows.1 hc
      exact ⟨fun h ↦ h₁ (levelInnerSites_subset_of_subset hsub _ h),
        fun h ↦ h₂ (levelInnerSites_subset_of_subset hsub _ h)⟩))
    (fun _ ↦ subset_rfl)
    (fun i _ hc l g₁ g₂ ↦ mem_innerBonds_of_mem_fullRows hΩ' hR
      (reducedRows_subset_fullRows Ω' i hc) l g₁ g₂) hU hU₁

/-- **Criticality restricts, full sets** (II-8-36 at `(𝐂, 𝐂') = (𝐁, 𝐁')`, the criticality clause;
`mem_rowCriticalSet_of_eqOn_innerBonds`): a full row of `Ω` meeting `Ω'_{q+1}` is a full row of
`Ω'` (`mem_fullRows_of_mem_levelInnerSites`). -/
theorem mem_rowCriticalSet_fullRows_of_eqOn_innerBonds
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {𝔐 R₁ : ℕ} {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω)
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j)
    {V : (i : Fin (K + 1)) → ↥(fullRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ}
    {U U₁ : LevelField ι n L N K} (hU : U ∈ rowCriticalSet L N K Ω (fullRows L N K Ω) A V)
    (hU₁ : ∀ l ∈ innerBonds (Pi.single · 1) (Ω' 0), U₁ l = U l) :
    U₁ ∈ rowCriticalSet L N K Ω' (fullRows L N K Ω') A
      (fun i b ↦ finestAverage L N i U₁ b.1 A) :=
  mem_rowCriticalSet_of_eqOn_innerBonds hA hΩ' hR hsub
    (fun i c hc ↦ by
      by_cases hin : c.site ∈ levelInnerSites L N K Ω' i ∨
          c.site + Pi.single c.dir 1 ∈ levelInnerSites L N K Ω' i
      · exact Or.inl (mem_fullRows_of_mem_levelInnerSites hΩ hΩ' hR hsub hc hin)
      · exact Or.inr (not_or.1 hin))
    (reducedRows_subset_fullRows Ω')
    (fun _ _ hc l g₁ g₂ ↦ mem_innerBonds_of_mem_fullRows hΩ' hR hc l g₁ g₂) hU hU₁

/-- **The restriction keeps the current bound at the same radius** (II-8-36, regularity in
`𝔘_k(𝐁', r)`, eq:regional-regularity): `U' = U|_{Ω'₀}` (extension by `1`) lies in
`𝔘_k(𝐁', r)` when `U ∈ 𝔘_k(𝐁, r)` (`localRegularSet_subset`; the class reads only the inner
bonds, `mulIndicator_gaugeTransform_mem_localRegularSet_iff` at the trivial gauge). -/
theorem mulIndicator_mem_localRegularSet_of_subset {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j) {r : ℝ} {U : LevelField ι n L N K}
    (hU : U ∈ localRegularSet L N K Ω r) :
    (↑(innerBonds (Pi.single · 1) (Ω' 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U ∈
      localRegularSet L N K Ω' r := by
  have h := (mulIndicator_gaugeTransform_mem_localRegularSet_iff Ω' 1 U).2
    (localRegularSet_subset hsub r hU)
  rwa [gaugeTransform_one] at h

/-- **The restriction keeps `𝔘′_k(r)` at the same radius** (II-8-36, regularity in I-58-22's class
`regularCriticalDomain`; `regularCriticalDomain_subset`,
`mulIndicator_innerBonds_mem_regularCriticalDomain_iff`). -/
theorem mulIndicator_mem_regularCriticalDomain_of_subset {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j) {r : ℝ} {U : LevelField ι n L N K}
    (hU : U ∈ regularCriticalDomain L N K Ω r) :
    (↑(innerBonds (Pi.single · 1) (Ω' 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U ∈
      regularCriticalDomain L N K Ω' r :=
  mulIndicator_innerBonds_mem_regularCriticalDomain_iff.2 (regularCriticalDomain_subset hsub r hU)

/-- **Lemma II-8-36 for the reduced determining sets** (YM3_main.tex @5d883a6 L40624–40640 at
`(𝐂, 𝐂') = (𝐁^♭, 𝐁'^♭)`, proof L40642–40705): let `Ω'` be separated (`IsSeparatedTower` from the
bare level, with the source's `R₁ ≥ L`, `𝔐 ≥ 1` read as `L ≤ R₁ 𝔐`) with `Ω'_q ⊆ Ω_q` for
`q ≤ K` (the source's `n' ≤ n` with `Ω'_q = ∅` beyond `n'`), and `A` two-block-local one-step
maps (`hA`; YM3's `𝓜` at `stepMean`, `ConstructionData.stepMean_apply_congr`). If `U` is a real
regular critical configuration in `C(𝐁^♭, V)` at radius `r` (`criticalClass`: on the inner bonds
of `Ω₀`, critical over `V`, in `𝔘_k(𝐁, r)`), then `U' = U|_{Ω'₀}` (`Set.mulIndicator` of the
inner bonds of `Ω'₀`) is a real regular critical configuration at the same radius in
`C(𝐁'^♭, V')`, `V' = M_{𝐁'^♭}(U')` (`mem_reducedCriticalSet_of_eqOn_innerBonds`,
`mulIndicator_mem_localRegularSet_of_subset`). The separation of `Ω` itself is not used for the
reduced sets. -/
theorem mulIndicator_mem_criticalClass_of_subset
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {𝔐 R₁ : ℕ} {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j)
    {V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ} {r : ℝ}
    {U : LevelField ι n L N K} (hU : U ∈ criticalClass L N K Ω A V r) :
    (↑(innerBonds (Pi.single · 1) (Ω' 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U ∈
      criticalClass L N K Ω' A (fun i b ↦ finestAverage L N i
        ((↑(innerBonds (Pi.single · 1) (Ω' 0)) :
          Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U) b.1 A) r :=
  ⟨fun _ hb ↦ Set.mulIndicator_of_notMem (fun h ↦ hb (by simpa [innerBonds] using h)) _,
    mem_reducedCriticalSet_of_eqOn_innerBonds hA hΩ' hR hsub hU.2.1
      fun l hl ↦ Set.mulIndicator_of_mem (Finset.mem_coe.2 hl) U,
    mulIndicator_mem_localRegularSet_of_subset hsub hU.2.2⟩

/-- **Lemma II-8-36 for the full determining sets** (YM3_main.tex @5d883a6 L40624–40640 at
`(𝐂, 𝐂') = (𝐁, 𝐁')`, `fullRows`): for separated `Ω' ⊆ Ω` (`L ≤ R₁ 𝔐`) and two-block-local `A`,
if `U` is a configuration on the inner bonds of `Ω₀`, critical in `C(𝐁, V)` and in
`𝔘_k(𝐁, r)`, then `U' = U|_{Ω'₀}` is a configuration on the inner bonds of `Ω'₀`, critical in
`C(𝐁', V')` with `V' = M_{𝐁'}(U')`, and in `𝔘_k(𝐁', r)`
(`mem_rowCriticalSet_fullRows_of_eqOn_innerBonds`). -/
theorem mulIndicator_mem_rowCriticalSet_fullRows_of_subset
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {𝔐 R₁ : ℕ} {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω)
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j)
    {V : (i : Fin (K + 1)) → ↥(fullRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ} {r : ℝ}
    {U : LevelField ι n L N K} (hU : U ∈ rowCriticalSet L N K Ω (fullRows L N K Ω) A V)
    (hreg : U ∈ localRegularSet L N K Ω r) :
    (∀ b : LatticeLink (BareSite ι L N K) ι,
        ¬ (b.site ∈ Ω' 0 ∧ b.site + Pi.single b.dir 1 ∈ Ω' 0) →
          (↑(innerBonds (Pi.single · 1) (Ω' 0)) :
            Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U b = 1) ∧
      (↑(innerBonds (Pi.single · 1) (Ω' 0)) :
        Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U ∈
        rowCriticalSet L N K Ω' (fullRows L N K Ω') A (fun i b ↦ finestAverage L N i
          ((↑(innerBonds (Pi.single · 1) (Ω' 0)) :
            Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U) b.1 A) ∧
      (↑(innerBonds (Pi.single · 1) (Ω' 0)) :
        Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U ∈ localRegularSet L N K Ω' r :=
  ⟨fun _ hb ↦ Set.mulIndicator_of_notMem (fun h ↦ hb (by simpa [innerBonds] using h)) _,
    mem_rowCriticalSet_fullRows_of_eqOn_innerBonds hA hΩ hΩ' hR hsub hU
      fun l hl ↦ Set.mulIndicator_of_mem (Finset.mem_coe.2 hl) U,
    mulIndicator_mem_localRegularSet_of_subset hsub hreg⟩

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **A residual gauge leaves the datum unchanged** (YM3 L40638–40639: "a residual gauge leaves
`V'` unchanged"; L2071–2075): for `u ∈ 𝒢^res(R)` (`u = 1` at the nodes, `rowNodes`, the finest
lifts of the row end points, `towerLift_eq_levelEmbed`), `u · V = V`. -/
theorem datumGaugeTransform_eq_self_of_mem_residualGaugeGroup
    {Ω : ℕ → Finset (BareSite ι L N K)} {R : RowFamily ι L N K}
    {u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ}
    (hu : u ∈ residualGaugeGroup L N K (Matrix.specialUnitaryGroup n ℂ) Ω R)
    (V : (i : Fin (K + 1)) → ↥(R i) → Matrix.specialUnitaryGroup n ℂ) :
    datumGaugeTransform L N K u V = V := by
  rw [mem_residualGaugeGroup] at hu
  funext i b
  have hlift (z : ι → ZMod (towerSize L N i)) : towerLift L N K i z = levelEmbedN L N K i z := by
    rw [towerLift_eq_levelEmbed (Nat.le_of_lt_succ i.2), levelEmbedN, dite_eq_left i.2]
  simp only [datumGaugeTransform, hlift, hu.2 _ ⟨i, b.1, b.2, Or.inl rfl⟩,
    hu.2 _ ⟨i, b.1, b.2, Or.inr rfl⟩, one_mul, inv_one, mul_one]

/-- **The gauge clause of II-8-36, reduced sets** (YM3 L40637–40639, L40701–40705: "The same
conclusion holds after any real gauge transformation of `U'`, with the gauge-transformed datum";
"real gauges preserve the curvature and current norms and the action, and averaging covariance
maps each fibre to the fibre of its gauge-transformed datum"): for covariant (`hAc`, YM3 I-3-56)
two-block-local `A`, every real gauge `u` maps the restriction to `cut(U'^u) ∈ 𝒞(𝐁'^♭, u·V'; r)`
(`mulIndicator_gaugeTransform_mem_criticalClass`; a residual gauge fixes `V'`,
`datumGaugeTransform_eq_self_of_mem_residualGaugeGroup`). -/
theorem mulIndicator_gaugeTransform_mem_criticalClass_of_subset
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hAc : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {𝔐 R₁ : ℕ} {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j)
    {V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ} {r : ℝ}
    {U : LevelField ι n L N K} (hU : U ∈ criticalClass L N K Ω A V r)
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) :
    (↑(innerBonds (Pi.single · 1) (Ω' 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          ((↑(innerBonds (Pi.single · 1) (Ω' 0)) :
            Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U)) ∈
      criticalClass L N K Ω' A (datumGaugeTransform L N K u (fun i b ↦ finestAverage L N i
        ((↑(innerBonds (Pi.single · 1) (Ω' 0)) :
          Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U) b.1 A)) r :=
  mulIndicator_gaugeTransform_mem_criticalClass hAc hA
    (fun i c l g₁ g₂ ↦ mem_innerBonds_of_mem_fullRows hΩ' hR
      (reducedRows_subset_fullRows Ω' i c.2) l g₁ g₂) u
    (mulIndicator_mem_criticalClass_of_subset hA hΩ' hR hsub hU)

/-- **The constraints and criticality over a row family are gauge covariant** (YM3 L33945–33946,
L40701–40705: "averaging covariance maps each fibre to the fibre of its gauge-transformed
datum"): `gaugeTransform_mem_reducedCriticalSet` at a general row family `R`. -/
theorem gaugeTransform_mem_rowCriticalSet {Ω : ℕ → Finset (BareSite ι L N K)}
    {R : RowFamily ι L N K} {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hAc : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    {V : (i : Fin (K + 1)) → ↥(R i) → Matrix.specialUnitaryGroup n ℂ}
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) {U : LevelField ι n L N K}
    (hU : U ∈ rowCriticalSet L N K Ω R A V) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
      rowCriticalSet L N K Ω R A (datumGaugeTransform L N K u V) := by
  obtain ⟨-, hMV, hcrit⟩ := hU
  have hM := datumGaugeTransform_finestAverage hAc R
  refine ⟨Set.mem_univ _, (hM u U).trans (congrArg _ hMV), fun γ hγ hev hd ↦ ?_⟩
  have hd' : DifferentiableAt ℝ (fun t l ↦ ((gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u⁻¹ (γ t) l : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ)) 0 := by
    refine differentiableAt_pi.2 fun l ↦ ?_
    simp only [gaugeTransform_apply, Submonoid.coe_mul]
    exact ((differentiableAt_pi.1 hd l).const_mul _).mul_const _
  have key := hcrit (fun t ↦ gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u⁻¹ (γ t))
    (by simp only [hγ, gaugeTransform_inv_gaugeTransform])
    (hev.mono fun t ht ↦ ⟨Set.mem_univ _, (hM u⁻¹ (γ t)).trans (by
      rw [show (fun (i : Fin (K + 1)) (b : ↥(R i)) ↦
          finestAverage L N i (γ t) b.1 A) = datumGaugeTransform L N K u V from ht.2,
        datumGaugeTransform_inv])⟩) hd'
  simpa only [domainWilsonAction_gaugeTransform] using key

/-- **The gauge clause of II-8-36, full sets** (YM3 L40637–40639, L40701–40705): for covariant
two-block-local `A` and separated `Ω' ⊆ Ω` (`L ≤ R₁ 𝔐`), every real gauge `u` maps the
restriction `U'` of `U` (critical in `C(𝐁, V)`, in `𝔘_k(𝐁, r)`) to `cut(U'^u)`, critical in
`C(𝐁', u·V')` and in `𝔘_k(𝐁', r)` (`gaugeTransform_mem_rowCriticalSet`, the cut by
`mem_rowCriticalSet_of_eqOn_innerBonds` at `Ω' = Ω'`). -/
theorem mulIndicator_gaugeTransform_mem_rowCriticalSet_fullRows_of_subset
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hAc : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {𝔐 R₁ : ℕ} {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω)
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j)
    {V : (i : Fin (K + 1)) → ↥(fullRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ} {r : ℝ}
    {U : LevelField ι n L N K} (hU : U ∈ rowCriticalSet L N K Ω (fullRows L N K Ω) A V)
    (hreg : U ∈ localRegularSet L N K Ω r)
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) :
    (↑(innerBonds (Pi.single · 1) (Ω' 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          ((↑(innerBonds (Pi.single · 1) (Ω' 0)) :
            Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U)) ∈
        rowCriticalSet L N K Ω' (fullRows L N K Ω') A (datumGaugeTransform L N K u
          (fun i b ↦ finestAverage L N i ((↑(innerBonds (Pi.single · 1) (Ω' 0)) :
            Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U) b.1 A)) ∧
      (↑(innerBonds (Pi.single · 1) (Ω' 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          ((↑(innerBonds (Pi.single · 1) (Ω' 0)) :
            Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U)) ∈
        localRegularSet L N K Ω' r := by
  set s := (↑(innerBonds (Pi.single · 1) (Ω' 0)) : Set (LatticeLink (BareSite ι L N K) ι))
    with hs
  have h1 := mulIndicator_mem_rowCriticalSet_fullRows_of_subset hA hΩ hΩ' hR hsub hU hreg
  set U' := s.mulIndicator U with hU'
  set W := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U' with hW
  have hg := gaugeTransform_mem_rowCriticalSet hAc u h1.2.1
  have hblk' (i : Fin (K + 1)) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
      (hc : c ∈ fullRows L N K Ω' i) (l : LatticeLink (BareSite ι L N K) ι) :=
    mem_innerBonds_of_mem_fullRows hΩ' hR hc l
  have hc := mem_rowCriticalSet_of_eqOn_innerBonds hA hΩ' hR (fun _ _ ↦ subset_rfl)
    (R := fullRows L N K Ω') (R' := fullRows L N K Ω') (fun _ _ hc ↦ Or.inl hc)
    (reducedRows_subset_fullRows Ω') (fun i c hc l g₁ g₂ ↦ hblk' i c hc l g₁ g₂) hg
    (U₁ := s.mulIndicator W) fun l hl ↦ Set.mulIndicator_of_mem (Finset.mem_coe.2 hl) W
  have hMc : (fun (i : Fin (K + 1)) (b : ↥(fullRows L N K Ω' i)) ↦
      finestAverage L N i (s.mulIndicator W) b.1 A) =
      datumGaugeTransform L N K u
        (fun (i : Fin (K + 1)) (b : ↥(fullRows L N K Ω' i)) ↦ finestAverage L N i U' b.1 A) := by
    rw [← datumGaugeTransform_finestAverage hAc (fullRows L N K Ω') u U']
    funext i b
    exact finestAverage_mulIndicator_innerBonds_of_twoBlock hA (Nat.le_of_lt_succ i.2)
      (fun l g₁ g₂ ↦ hblk' i b.1 b.2 l g₁ g₂) W
  rw [hMc] at hc
  exact ⟨hc, (mulIndicator_gaugeTransform_mem_localRegularSet_iff Ω' u U').2 h1.2.2⟩

/-- **Witness of the hypotheses of II-8-36**: the constant whole-torus sequence is separated with
`𝔐 = 1`, `R₁ = L` (`isSeparatedTower_const_univ_iff`; the source's `R₁ ≥ L`, `𝔐 = L⁰`), and the
flat field is a configuration on its inner bonds, critical over its own reduced and full data
(`one_mem_reducedCriticalSet`, `one_mem_rowCriticalSet`) and regular at every radius `r > 0`
(`one_mem_localRegularSet`). -/
theorem criticalRestriction_hypotheses_univ [Nonempty n]
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) {r : ℝ} (hr : 0 < r) :
    IsSeparatedTower ι (towerSize L N K) L 1 L 0 K
        (fun _ ↦ (univ : Finset (BareSite ι L N K))) ∧ L ≤ L * 1 ∧
      (1 : LevelField ι n L N K) ∈ criticalClass L N K (fun _ ↦ univ) A
        (fun i b ↦ finestAverage L N i (1 : LevelField ι n L N K) b.1 A) r ∧
      (1 : LevelField ι n L N K) ∈ rowCriticalSet L N K (fun _ ↦ univ)
        (fullRows L N K (fun _ ↦ univ)) A
          (fun i b ↦ finestAverage L N i (1 : LevelField ι n L N K) b.1 A) := by
  refine ⟨(isSeparatedTower_const_univ_iff L 1 L 0 K).2 fun t ht ↦ ?_, (mul_one L).ge,
    ⟨fun _ _ ↦ rfl, one_mem_reducedCriticalSet _ A, one_mem_localRegularSet _ hr⟩,
    one_mem_rowCriticalSet _ _ A⟩
  rw [one_mul, zero_add, towerSize_eq]
  exact Dvd.dvd.mul_right (pow_dvd_pow L ht) N

end Restriction

/-! ### Lemma II-8-36 at YM3's averaging maps -/

namespace ConstructionData

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lemma II-8-36** (YM3_main.tex @5d883a6 L40624–40640) at YM3's one-step maps `𝓜`
(`stepMean`, the Lie mean at `ω_M`), reduced sets: for separated sequences `Ω' ⊆ Ω` (the source's
`R₁ ≥ L`, `𝔐 ≥ 1` as `L ≤ R₁ 𝔐`), the restriction `U' = U|_{Ω'₀}` of `U ∈ 𝒞(𝐁^♭, V; r)` lies in
`𝒞(𝐁'^♭, M_{𝐁'^♭}(U'); r)` (`mulIndicator_mem_criticalClass_of_subset`,
`stepMean_apply_congr`). -/
theorem mulIndicator_mem_criticalClass_stepMean (D : ConstructionData ι n) {N K : ℕ}
    [NeZero D.L] [NeZero N] {𝔐 R₁ : ℕ} {Ω Ω' : ℕ → Finset (BareSite ι D.L N K)}
    (hΩ' : IsSeparatedTower ι (towerSize D.L N K) D.L 𝔐 R₁ 0 K Ω') (hR : D.L ≤ R₁ * 𝔐)
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j)
    {V : (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ}
    {r : ℝ} {U : LevelField ι n D.L N K} (hU : U ∈ criticalClass D.L N K Ω (stepMean D N) V r) :
    (↑(innerBonds (Pi.single · 1) (Ω' 0)) : Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator
        U ∈
      criticalClass D.L N K Ω' (stepMean D N) (fun i b ↦ finestAverage D.L N i
        ((↑(innerBonds (Pi.single · 1) (Ω' 0)) :
          Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator U) b.1 (stepMean D N)) r :=
  mulIndicator_mem_criticalClass_of_subset (D.stepMean_apply_congr N) hΩ' hR hsub hU

/-- **Lemma II-8-36** (YM3_main.tex @5d883a6 L40624–40640) at YM3's one-step maps `𝓜`
(`stepMean`), full sets (`fullRows`; `mulIndicator_mem_rowCriticalSet_fullRows_of_subset`). -/
theorem mulIndicator_mem_rowCriticalSet_fullRows_stepMean (D : ConstructionData ι n) {N K : ℕ}
    [NeZero D.L] [NeZero N] {𝔐 R₁ : ℕ} {Ω Ω' : ℕ → Finset (BareSite ι D.L N K)}
    (hΩ : IsSeparatedTower ι (towerSize D.L N K) D.L 𝔐 R₁ 0 K Ω)
    (hΩ' : IsSeparatedTower ι (towerSize D.L N K) D.L 𝔐 R₁ 0 K Ω') (hR : D.L ≤ R₁ * 𝔐)
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j)
    {V : (i : Fin (K + 1)) → ↥(fullRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ}
    {r : ℝ} {U : LevelField ι n D.L N K}
    (hU : U ∈ rowCriticalSet D.L N K Ω (fullRows D.L N K Ω) (stepMean D N) V)
    (hreg : U ∈ localRegularSet D.L N K Ω r) :
    (∀ b : LatticeLink (BareSite ι D.L N K) ι,
        ¬ (b.site ∈ Ω' 0 ∧ b.site + Pi.single b.dir 1 ∈ Ω' 0) →
          (↑(innerBonds (Pi.single · 1) (Ω' 0)) :
            Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator U b = 1) ∧
      (↑(innerBonds (Pi.single · 1) (Ω' 0)) :
        Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator U ∈
        rowCriticalSet D.L N K Ω' (fullRows D.L N K Ω') (stepMean D N)
          (fun i b ↦ finestAverage D.L N i ((↑(innerBonds (Pi.single · 1) (Ω' 0)) :
            Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator U) b.1 (stepMean D N)) ∧
      (↑(innerBonds (Pi.single · 1) (Ω' 0)) :
        Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator U ∈ localRegularSet D.L N K Ω' r :=
  mulIndicator_mem_rowCriticalSet_fullRows_of_subset (D.stepMean_apply_congr N) hΩ hΩ' hR hsub
    hU hreg

/-- **The gauge clause of Lemma II-8-36** (YM3 L40637–40639) at YM3's `𝓜` (`stepMean`), `G =
SU(2)`, `d ≤ 3` (the covariance I-3-56 under the I-3-37 instance
`isLieMeanThreshold_meanThreshold_fin_two`, `stepMean_gaugeTransform`). -/
theorem mulIndicator_gaugeTransform_mem_criticalClass_stepMean (D : ConstructionData ι (Fin 2))
    (hd : Fintype.card ι ≤ 3) {N K : ℕ} [NeZero D.L] [NeZero N] {𝔐 R₁ : ℕ}
    {Ω Ω' : ℕ → Finset (BareSite ι D.L N K)}
    (hΩ' : IsSeparatedTower ι (towerSize D.L N K) D.L 𝔐 R₁ 0 K Ω') (hR : D.L ≤ R₁ * 𝔐)
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j)
    {V : (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    {r : ℝ} {U : LevelField ι (Fin 2) D.L N K}
    (hU : U ∈ criticalClass D.L N K Ω (stepMean D N) V r)
    (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (↑(innerBonds (Pi.single · 1) (Ω' 0)) : Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          ((↑(innerBonds (Pi.single · 1) (Ω' 0)) :
            Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator U)) ∈
      criticalClass D.L N K Ω' (stepMean D N) (datumGaugeTransform D.L N K u
        (fun i b ↦ finestAverage D.L N i ((↑(innerBonds (Pi.single · 1) (Ω' 0)) :
          Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator U) b.1 (stepMean D N))) r :=
  mulIndicator_gaugeTransform_mem_criticalClass_of_subset
    (fun j u' U' ↦
      D.stepMean_gaugeTransform N (isLieMeanThreshold_meanThreshold_fin_two hd) j u' U')
    (D.stepMean_apply_congr N) hΩ' hR hsub hU u

end ConstructionData

end LatticeGauge.LargeField
