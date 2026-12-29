/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryOrbitCovariance

/-!
# Gauge covariance of the axially normalised backgrounds and of the `Q`-tests

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-tests-proof, L33937–33950: "For a test of step
`t ≤ n`, `s_k` is constant on every block centered at level `t`. Gauge transformation maps the
defining critical orbit to that of the transformed datum [...]. It preserves the axial condition
on these blocks. Uniqueness of the restrictions just proved therefore makes the background
transform as a configuration."

A gauge `s` of level `t = k + 1` is read on the bare lattice as `s ∘ ⌊·⌋_t` (constant on the
blocks of level `t`); on `V_t` it acts as `s`, on `V_k` as `s_k = s ∘ ⌊·⌋` (constant on the
blocks of level `t`), and on the fine torus of the step as `s ∘ torusBlockIndex`.

* `isBlockAxial_gaugeTransform_comp_torusBlockIndex_iff`: the block axial gauge is invariant under
  block-constant gauges; `blockContours_congr`: the contour transports of a site read only the
  links of its block.
* `ConstructionData.blockField_congr_of_twoBlock`, `isBlockAxial_stepField_blockField_congr`:
  `V_k` reads the bare links of the two blocks of a bond, and the axial condition on the blocks of
  `P` reads only the bare links of those blocks.
* `ConstructionData.gaugeTransform_criticalBackground`: **the core covariance** — for a critical
  configuration `U` in axial gauge on `P`, `cut(U^{s∘⌊·⌋})` is critical over the transformed datum,
  in axial gauge on `P`, and its level-`k` restriction to a set `S` of bonds is the transformed
  restriction, when the links of the blocks of `P` and of the two blocks of the bonds of `S` are
  inner (`hP`, `hS`).
* The test background of a `Q`-test (L33612–33622): `isTestBackground_gaugeTransform`,
  `testBackgroundDefined_gaugeTransform_iff`, `testBackground_gaugeTransform`; the geometry of the
  test cubes (`mem_densityNbhd_of_towerIndex_eq`, `starLinks_subset_levelInnerLinks`: "A bond with
  an endpoint in `□′^{∼2}` has its other endpoint in `□′^{∼3}`", L33904–33906).
* `gaugeTransform_mem_testQPass_iff`: **the `Q`-tests are invariant under the gauges of level
  `k + 1`** (eq:history-PQ-tests, L33628–33638).
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### The block axial gauge -/

section Axial

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **The block axial condition is invariant under block-constant gauges** (YM3_main.tex L33947:
gauge transformation "preserves the axial condition on these blocks"): the contour transports of a
block are conjugated by the common block value
(`blockContours_gaugeTransform_comp_torusBlockIndex`), which preserves the existence of the unique
group mean and conjugates it (`hasUniqueGroupMean_conj_iff`, `groupMean_conj`). -/
theorem isBlockAxial_gaugeTransform_comp_torusBlockIndex_iff
    (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (P : Finset (ι → ZMod N)) (w : (ι → ZMod N) → Matrix.specialUnitaryGroup n ℂ) :
    IsBlockAxial L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (w ∘ torusBlockIndex L N) W) P ↔ IsBlockAxial L N W P := by
  simp only [IsBlockAxial]
  refine forall₂_congr fun x _ ↦ ?_
  unfold contourVariable
  rw [blockContours_gaugeTransform_comp_torusBlockIndex, hasUniqueGroupMean_conj_iff]
  refine and_congr_right fun h ↦ ?_
  rw [groupMean_conj h, conj_eq_one_iff]

/-- **The contour transports of a site read only the links of its block** (YM3_main.tex I-10-59,
L5398–5400: "The contours used by either scheme stay in their block";
`torusBlockIndex_of_mem_pathLinks_axialWord`). -/
theorem blockContours_congr
    {W W' : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {x : ι → ZMod (L * N)}
    (h : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusBlockIndex L N l.site = torusBlockIndex L N x →
      torusBlockIndex L N (l.site + Pi.single l.dir 1) = torusBlockIndex L N x → W l = W' l) :
    blockContours L N W x = blockContours L N W' x := by
  funext Γ
  obtain ⟨o, ho, -, hΓ⟩ := mem_contourFamily.1 Γ.2
  unfold blockContours
  refine pathHolonomy_congr fun l hl ↦ ?_
  rw [← hΓ] at hl
  obtain ⟨h1, h2⟩ := torusBlockIndex_of_mem_pathLinks_axialWord ho _
    (torusBlockOffset_mem_box x) hl
  exact h l h1 h2

end Axial

/-! ### The block fields under the gauges of a step -/

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (N K : ℕ) [NeZero D.L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- A gauge of level `k + 1` read on the bare lattice, at the finest lifts of level `k + 1`, is the
gauge itself. -/
theorem comp_towerIndex_comp_towerLift_succ {G : Type*} (k : ℕ)
    (s : (ι → ZMod (towerSize D.L N (K - (k + 1)))) → G) :
    (s ∘ towerIndex D.L N K (K - (k + 1))) ∘ towerLift D.L N K (K - (k + 1)) = s := by
  funext w
  simp only [Function.comp_apply, towerIndex_towerLift (Nat.sub_le K (k + 1))]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- A gauge of level `k + 1` read on the bare lattice, at the finest lifts of level `k`, is the
gauge at the blocks of level `k + 1` (`towerIndex_towerLift_of_le`). -/
theorem comp_towerIndex_comp_towerLift {G : Type*} {k : ℕ} (hk : k < K)
    (s : (ι → ZMod (towerSize D.L N (K - (k + 1)))) → G) :
    (s ∘ towerIndex D.L N K (K - (k + 1))) ∘ towerLift D.L N K (K - k) =
      s ∘ towerIndex D.L N (K - k) (K - (k + 1)) := by
  funext w
  simp only [Function.comp_apply]
  rw [towerIndex_towerLift_of_le (by omega) (Nat.sub_le K k)]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- On the fine torus of the step `k → k + 1`, the block of level `k + 1` is `torusBlockIndex`. -/
theorem towerIndex_sub_comp_castSite {k : ℕ} (hk : k < K) :
    towerIndex D.L N (K - k) (K - (k + 1)) ∘
        castSite ι (D.L * towerSize D.L N (K - (k + 1))) (towerSize D.L N (K - k)) =
      torusBlockIndex D.L (towerSize D.L N (K - (k + 1))) := by
  funext y
  simp only [Function.comp_apply]
  rw [towerIndex_castSite_succ (by omega) le_rfl, towerIndex_self]

/-- **`V_k` on the fine torus of the step transforms by the block value** under a gauge of level
`k + 1` read on the bare lattice (YM3_main.tex L33938–33943: `s_k` "is constant on every block
centered at level `t`"), under the I-3-37 instance at `ω_M` (`hT`). -/
theorem stepField_blockField_gaugeTransform_comp_towerIndex
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {k : ℕ} (hk : k < K)
    (s : (ι → ZMod (towerSize D.L N (K - (k + 1)))) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n D.L N K) :
    stepField D.L N K k (D.blockField N K k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (s ∘ towerIndex D.L N K (K - (k + 1))) U)) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (s ∘ torusBlockIndex D.L (towerSize D.L N (K - (k + 1))))
        (stepField D.L N K k (D.blockField N K k U)) := by
  rw [D.blockField_gaugeTransform N K hT, stepField_gaugeTransform hk,
    D.comp_towerIndex_comp_towerLift N K hk, Function.comp_assoc,
    D.towerIndex_sub_comp_castSite N K hk]

/-- **`V_k` at a bond reads only the bare links of the two blocks of its end points** (two-block
locality of the one-step maps, `finestAverage_congr_of_twoBlock`). -/
theorem blockField_congr_of_twoBlock (k : ℕ) {U U' : LevelField ι n D.L N K}
    {b : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι}
    (h : ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      (towerIndex D.L N K (K - k) l.site = b.site ∨
        towerIndex D.L N K (K - k) l.site = b.site + Pi.single b.dir 1) →
      (towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site ∨
        towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site + Pi.single b.dir 1) →
      U l = U' l) :
    D.blockField N K k U b = D.blockField N K k U' b :=
  finestAverage_congr_of_twoBlock (D.stepMean_apply_congr N) (Nat.sub_le K k) h

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- A bare site whose block of level `k` is the cast of a site `y` of the fine torus of the step
lies in the block of level `k + 1` of `y`. -/
theorem towerIndex_succ_eq_of_towerIndex_eq_castSite {k : ℕ} (hk : k < K)
    {z : BareSite ι D.L N K} {y : ι → ZMod (D.L * towerSize D.L N (K - (k + 1)))}
    (h : towerIndex D.L N K (K - k) z =
      castSite ι (D.L * towerSize D.L N (K - (k + 1))) (towerSize D.L N (K - k)) y) :
    towerIndex D.L N K (K - (k + 1)) z = torusBlockIndex D.L (towerSize D.L N (K - (k + 1))) y := by
  rw [← LargeField.towerIndex_towerIndex (by omega : K - (k + 1) ≤ K - k) (Nat.sub_le K k), h]
  exact congrFun (D.towerIndex_sub_comp_castSite N K hk) y

/-- **The axial condition on the blocks of `P` reads only the bare links of those blocks**: the
contours of a block stay in it (`blockContours_congr`) and `V_k` on a bond inside a block of level
`k + 1` reads the bare links of that block (`blockField_congr_of_twoBlock`). -/
theorem isBlockAxial_stepField_blockField_congr {k : ℕ} (hk : k < K)
    {U U' : LevelField ι n D.L N K} {P : Finset (ι → ZMod (towerSize D.L N (K - (k + 1))))}
    (h : ∀ y ∈ P, ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      towerIndex D.L N K (K - (k + 1)) l.site = y →
      towerIndex D.L N K (K - (k + 1)) (l.site + Pi.single l.dir 1) = y → U l = U' l) :
    IsBlockAxial D.L (towerSize D.L N (K - (k + 1))) (stepField D.L N K k (D.blockField N K k U))
        P ↔
      IsBlockAxial D.L (towerSize D.L N (K - (k + 1))) (stepField D.L N K k (D.blockField N K k U'))
        P := by
  have key : ∀ x ∈ noncentralSites D.L (towerSize D.L N (K - (k + 1))) P,
      blockContours D.L _ (stepField D.L N K k (D.blockField N K k U)) x =
        blockContours D.L _ (stepField D.L N K k (D.blockField N K k U')) x := by
    intro x hx
    have hxP : torusBlockIndex D.L _ x ∈ P := (Finset.mem_filter.1 hx).2.1
    refine blockContours_congr fun l hl1 hl2 ↦ ?_
    simp only [stepField]
    have hc : ∀ z : BareSite ι D.L N K, towerIndex D.L N K (K - k) z =
        (castLink (D.L * towerSize D.L N (K - (k + 1))) (towerSize D.L N (K - k)) l).site +
          Pi.single l.dir 1 →
        towerIndex D.L N K (K - (k + 1)) z = torusBlockIndex D.L _ x := fun z hz ↦
      (D.towerIndex_succ_eq_of_towerIndex_eq_castSite N K hk
        (hz.trans (castSite_add_single hk l.site l.dir).symm)).trans hl2
    refine D.blockField_congr_of_twoBlock N K k fun l' h1 h2 ↦ h _ hxP l' ?_ ?_
    · rcases h1 with h1 | h1
      · exact (D.towerIndex_succ_eq_of_towerIndex_eq_castSite N K hk h1).trans hl1
      · exact hc _ h1
    · rcases h2 with h2 | h2
      · exact (D.towerIndex_succ_eq_of_towerIndex_eq_castSite N K hk h2).trans hl1
      · exact hc _ h2
  simp only [IsBlockAxial]
  refine forall₂_congr fun x hx ↦ ?_
  unfold contourVariable
  rw [key x hx]

/-- **The core covariance of the axially normalised backgrounds** (YM3_main.tex L33944–33949): a
gauge `s` of level `k + 1`, read on the bare lattice as `g = s ∘ ⌊·⌋`, maps a critical
configuration `U` over `V` in block axial gauge on `P` to `cut(U^g)`, critical over `g·V`
(`mulIndicator_gaugeTransform_mem_criticalClass`), in block axial gauge on `P`
(`isBlockAxial_gaugeTransform_comp_torusBlockIndex_iff`), and whose `V_k` restricted to `S` is the
transform by `s_k` of that of `U` — when the reduced rows of `Ω` have their two-block links inner
(`hblk`), and the links of the blocks of `P` (`hP`) and of the two blocks of the bonds of `S`
(`hS`) are inner bonds of `Ω₀`; under the I-3-37 instance at `ω_M` (`hT`). -/
theorem gaugeTransform_criticalBackground (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L))
    {k : ℕ} (hk : k < K) {Ω : ℕ → Finset (BareSite ι D.L N K)}
    (hblk : ∀ (i : Fin (K + 1)) (c : ↥(reducedRows D.L N K Ω i))
      (l : LatticeLink (BareSite ι D.L N K) ι),
      (towerIndex D.L N K i l.site = c.1.site ∨
        towerIndex D.L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    {V : (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ}
    {r : ℝ} {P : Finset (ι → ZMod (towerSize D.L N (K - (k + 1))))}
    {S : Set (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι)}
    (hP : ∀ y ∈ P, ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      towerIndex D.L N K (K - (k + 1)) l.site = y →
      towerIndex D.L N K (K - (k + 1)) (l.site + Pi.single l.dir 1) = y →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (hS : ∀ b ∈ S, ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      (towerIndex D.L N K (K - k) l.site = b.site ∨
        towerIndex D.L N K (K - k) l.site = b.site + Pi.single b.dir 1) →
      (towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site ∨
        towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site + Pi.single b.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (s : (ι → ZMod (towerSize D.L N (K - (k + 1)))) → Matrix.specialUnitaryGroup n ℂ)
    {U : LevelField ι n D.L N K} (hU : U ∈ criticalClass D.L N K Ω (stepMean D N) V r)
    (hax : IsBlockAxial D.L (towerSize D.L N (K - (k + 1)))
      (stepField D.L N K k (D.blockField N K k U)) P) :
    (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (s ∘ towerIndex D.L N K (K - (k + 1))) U) ∈
        criticalClass D.L N K Ω (stepMean D N)
          (datumGaugeTransform D.L N K (s ∘ towerIndex D.L N K (K - (k + 1))) V) r ∧
      IsBlockAxial D.L (towerSize D.L N (K - (k + 1))) (stepField D.L N K k (D.blockField N K k
        ((↑(innerBonds (Pi.single · 1) (Ω 0)) :
          Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (s ∘ towerIndex D.L N K (K - (k + 1))) U)))) P ∧
      S.mulIndicator (D.blockField N K k
        ((↑(innerBonds (Pi.single · 1) (Ω 0)) :
          Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (s ∘ towerIndex D.L N K (K - (k + 1))) U))) =
        S.mulIndicator (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (s ∘ towerIndex D.L N (K - k) (K - (k + 1)))
          (S.mulIndicator (D.blockField N K k U))) := by
  have hcut : ∀ l ∈ innerBonds (Pi.single · 1) (Ω 0),
      (↑(innerBonds (Pi.single · 1) (Ω 0)) :
        Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (s ∘ towerIndex D.L N K (K - (k + 1))) U) l =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (s ∘ towerIndex D.L N K (K - (k + 1))) U l :=
    fun l hl ↦ Set.mulIndicator_of_mem (Finset.mem_coe.2 hl) _
  refine ⟨mulIndicator_gaugeTransform_mem_criticalClass
    (fun j u U ↦ D.stepMean_gaugeTransform N hT j u U) (D.stepMean_apply_congr N) hblk _ hU, ?_, ?_⟩
  · rw [D.isBlockAxial_stepField_blockField_congr N K hk fun y hy l h1 h2 ↦
        hcut l (hP y hy l h1 h2),
      D.stepField_blockField_gaugeTransform_comp_towerIndex N K hT hk,
      isBlockAxial_gaugeTransform_comp_torusBlockIndex_iff]
    exact hax
  · rw [mulIndicator_gaugeTransform_mulIndicator]
    refine Set.mulIndicator_congr fun b hb ↦ ?_
    rw [D.blockField_congr_of_twoBlock N K k fun l h1 h2 ↦ hcut l (hS b hb l h1 h2),
      D.blockField_gaugeTransform N K hT, D.comp_towerIndex_comp_towerLift N K hk]

/-! ### The geometry of the test cubes -/

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **The bare block of a site of level `m ≤ t` lies in the layer cube of its centre** for the
density cubes of level `t`: the layer side `M₂ Ř_t L^t` is a multiple of the block side `L^m`
(`cubeIndex_eq_of_towerIndex_eq`; YM3_main.tex L33901–33903: "Block membership then puts all
required bare blocks inside `□′^{∼4}`"). -/
theorem mem_densityNbhd_of_towerIndex_eq (x : ℕ → ℝ) {t m a : ℕ} (hmt : m ≤ t) (hmK : m ≤ K)
    (q : D.HistoryCube x N K t) {y : ι → ZMod (towerSize D.L N (K - m))}
    (hy : levelEmbedN D.L N K (K - m) y ∈ D.densityNbhd x (towerSize D.L N K) t a q)
    {z : BareSite ι D.L N K} (hz : towerIndex D.L N K (K - m) z = y) :
    z ∈ D.densityNbhd x (towerSize D.L N K) t a q := by
  have hs : D.L ^ (K - (K - m)) ∣ D.M₂ * D.cellLength x t * D.L ^ t := by
    rw [Nat.sub_sub_self hmK]
    exact dvd_mul_of_dvd_right (pow_dvd_pow D.L hmt) _
  have h := cubeIndex_eq_of_towerIndex_eq
    (C := cubeCount (towerSize D.L N K) (D.M₂ * D.cellLength x t) D.L t) (Nat.sub_le K m) hs
    (hz.trans (towerIndex_levelEmbedN (Nat.sub_le K m) y).symm)
  change D.densityLayer x (towerSize D.L N K) t z ∈ cubeNbhd a
    (D.densityLayer x (towerSize D.L N K) t '' D.densityCube x (towerSize D.L N K) t ⁻¹' {q})
  rw [show D.densityLayer x (towerSize D.L N K) t z =
    D.densityLayer x (towerSize D.L N K) t (levelEmbedN D.L N K (K - m) y) from h]
  exact hy

omit [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **Sites within a layer side lie in touching layer cubes** (YM3_main.tex L33977–33979: "in
centered cube coordinates, touching means that each index differs by at most one";
`cellsTouch_cubeIndex_of_torusSupDist_le`): a site within the layer side of a site of `□^{∼a}`
lies in `□^{∼(1 + a)}`, when the layer side divides the torus. -/
theorem mem_densityNbhd_of_torusSupDist_le (x : ℕ → ℝ) {t a : ℕ} (q : D.HistoryCube x N K t)
    (hside : D.M₂ * D.cellLength x t * D.L ^ t ∣ towerSize D.L N K)
    {z z' : BareSite ι D.L N K}
    (hzz : ZMod.torusSupDist z' z ≤ D.M₂ * D.cellLength x t * D.L ^ t)
    (hz : z ∈ D.densityNbhd x (towerSize D.L N K) t a q) :
    z' ∈ D.densityNbhd x (towerSize D.L N K) t (1 + a) q := by
  have hm : towerSize D.L N K = D.M₂ * D.cellLength x t * D.L ^ t *
      cubeCount (towerSize D.L N K) (D.M₂ * D.cellLength x t) D.L t := by
    unfold cubeCount
    exact (Nat.mul_div_cancel' hside).symm
  have h1 := cellsTouch_iff_mem_cubeNbhd_one.1 (cellsTouch_cubeIndex_of_torusSupDist_le hm hzz)
  change D.densityLayer x (towerSize D.L N K) t z' ∈ cubeNbhd (1 + a) _
  rw [← cubeNbhd_cubeNbhd]
  exact cubeNbhd_mono 1 (Set.singleton_subset_iff.2
    (show D.densityLayer x (towerSize D.L N K) t z ∈ _ from hz)) h1

omit [Fintype n] [DecidableEq n] in
/-- **The centres of adjacent sites of level `m` are within `2 L^{K-m}`**
(`natAbs_valMinAbs_sub_le_of_towerIndex`). -/
theorem torusSupDist_levelEmbedN_add_single_le {m : ℕ} (hm : m ≤ K)
    (y : ι → ZMod (towerSize D.L N m)) (μ : ι) :
    ZMod.torusSupDist (levelEmbedN D.L N K m y) (levelEmbedN D.L N K m (y + Pi.single μ 1)) ≤
      2 * D.L ^ (K - m) := by
  rw [ZMod.torusSupDist_le_iff]
  intro ν
  have h : towerIndex D.L N K m (levelEmbedN D.L N K m (y + Pi.single μ 1)) ν =
      towerIndex D.L N K m (levelEmbedN D.L N K m y) ν +
        (((if ν = μ then 1 else 0 : ℕ)) : ZMod (towerSize D.L N m)) := by
    rw [towerIndex_levelEmbedN hm, towerIndex_levelEmbedN hm]
    by_cases hνμ : ν = μ
    · subst hνμ
      simp
    · simp [hνμ]
  refine (natAbs_valMinAbs_sub_le_of_towerIndex hm ν _ h).trans ?_
  have : (if ν = μ then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> norm_num
  exact Nat.mul_le_mul_right _ (by omega)

omit [Fintype n] [DecidableEq n] in
/-- **A bond with an end point in `□′^{∼2}` has its other end point in `□′^{∼3}`**
(YM3_main.tex L33904–33906, "since its length is `1 < L M₂ Ř_t`"): the bonds `(□′^{∼2})^{(k)*}` of
the `Q`-test are inner to `□′^{∼3}`, when the layer side divides the torus. -/
theorem starLinks_subset_levelInnerLinks (hD : D.HistoryAdmission) (x : ℕ → ℝ) {k : ℕ}
    (hk : k < K) (hside : D.M₂ * D.cellLength x (k + 1) * D.L ^ (k + 1) ∣ towerSize D.L N K)
    (q : D.HistoryCube x N K (k + 1)) :
    starLinks D.L N K k (D.levelSitesOf N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 2 q)) ⊆
      D.levelInnerLinks N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 3 q) := by
  have hL : 2 ≤ D.L := by linarith [hD.thirteen_le_L]
  have hdist : 2 * D.L ^ (K - (K - k)) ≤ D.M₂ * D.cellLength x (k + 1) * D.L ^ (k + 1) := by
    rw [Nat.sub_sub_self hk.le, pow_succ]
    have h1 : 1 ≤ D.M₂ * D.cellLength x (k + 1) := by
      rw [M₂_eq, cellLength_eq_pow]
      exact Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 : 2 * D.L ^ k ≤ D.L ^ k * D.L := by
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left _ hL
    exact h2.trans (Nat.le_mul_of_pos_left _ h1)
  intro b hb y' hy'
  obtain ⟨y, hy, hyS⟩ := hb.1
  have hd : ZMod.torusSupDist (levelEmbedN D.L N K (K - k) y')
      (levelEmbedN D.L N K (K - k) y) ≤ D.M₂ * D.cellLength x (k + 1) * D.L ^ (k + 1) := by
    simp only [linkEnds, Finset.mem_insert, Finset.mem_singleton] at hy hy'
    rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
    · simp [ZMod.torusSupDist]
    · rw [ZMod.torusSupDist_comm]
      exact (D.torusSupDist_levelEmbedN_add_single_le N K (Nat.sub_le K k) _ _).trans hdist
    · exact (D.torusSupDist_levelEmbedN_add_single_le N K (Nat.sub_le K k) _ _).trans hdist
    · simp [ZMod.torusSupDist]
  have h := D.mem_densityNbhd_of_torusSupDist_le N K x q hside hd hyS
  exact h

/-! ### The test backgrounds -/

omit [Fintype n] [DecidableEq n] in
/-- The bottom member of the tower of a test cube is `□′^{∼4}`. -/
theorem testTower_zero (x : ℕ → ℝ) (k : ℕ) (q : D.HistoryCube x N K (k + 1)) :
    D.testTower x N K k q 0 =
      D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) (k + 1) 4 q) := by
  simp only [testTower, cubeTower, truncatedDomains, Nat.zero_le, ↓reduceIte, ruleTower_zero]

omit [Fintype n] [DecidableEq n] in
/-- **The bonds inner to `□′^{∼3}` and the blocks of its top sites read only inner bonds of the
tower of `□′^{∼4}`** (YM3_main.tex L33899–33903: "Block membership then puts all required bare
blocks inside `□′^{∼4}`"; `mem_densityNbhd_of_towerIndex_eq`). -/
theorem mem_innerBonds_testTower_of_twoBlock (x : ℕ → ℝ) {k : ℕ} (hk : k < K)
    (q : D.HistoryCube x N K (k + 1))
    {b : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι}
    (hb : b ∈ D.levelInnerLinks N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 3 q))
    (l : LatticeLink (BareSite ι D.L N K) ι)
    (h1 : towerIndex D.L N K (K - k) l.site = b.site ∨
      towerIndex D.L N K (K - k) l.site = b.site + Pi.single b.dir 1)
    (h2 : towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site ∨
      towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site + Pi.single b.dir 1) :
    l ∈ innerBonds (Pi.single · 1) (D.testTower x N K k q 0) := by
  have hmem : ∀ z : BareSite ι D.L N K, (towerIndex D.L N K (K - k) z = b.site ∨
      towerIndex D.L N K (K - k) z = b.site + Pi.single b.dir 1) →
      z ∈ D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) (k + 1) 4 q) := by
    intro z hz
    simp only [siteFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine D.densityNbhd_mono x _ (k + 1) (by norm_num : 3 ≤ 4) q ?_
    rcases hz with hz | hz
    · exact D.mem_densityNbhd_of_towerIndex_eq N K x (Nat.le_succ k) hk.le q
        (hb _ (site_mem_linkEnds b)) hz
    · exact D.mem_densityNbhd_of_towerIndex_eq N K x (Nat.le_succ k) hk.le q
        (hb _ (by simp [linkEnds])) hz
  rw [D.testTower_zero N K x k q]
  exact (mem_innerBonds _).2 ⟨hmem _ h1, hmem _ h2⟩

omit [Fintype n] [DecidableEq n] in
/-- **The blocks of the top sites of `□′^{∼3}` lie in `□′^{∼4}`** (L33899–33903). -/
theorem mem_innerBonds_testTower_of_top (x : ℕ → ℝ) {k : ℕ} (hk : k < K)
    (q : D.HistoryCube x N K (k + 1)) {y : ι → ZMod (towerSize D.L N (K - (k + 1)))}
    (hy : y ∈ D.topSiteFinset N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 3 q))
    (l : LatticeLink (BareSite ι D.L N K) ι)
    (h1 : towerIndex D.L N K (K - (k + 1)) l.site = y)
    (h2 : towerIndex D.L N K (K - (k + 1)) (l.site + Pi.single l.dir 1) = y) :
    l ∈ innerBonds (Pi.single · 1) (D.testTower x N K k q 0) := by
  have hy' : levelEmbedN D.L N K (K - (k + 1)) y ∈
      D.densityNbhd x (towerSize D.L N K) (k + 1) 3 q := by
    simp only [topSiteFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hy
  have hmem : ∀ z : BareSite ι D.L N K, towerIndex D.L N K (K - (k + 1)) z = y →
      z ∈ D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) (k + 1) 4 q) := by
    intro z hz
    simp only [siteFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact D.densityNbhd_mono x _ (k + 1) (by norm_num : 3 ≤ 4) q
      (D.mem_densityNbhd_of_towerIndex_eq N K x le_rfl (by omega) q hy' hz)
  rw [D.testTower_zero N K x k q]
  exact (mem_innerBonds _).2 ⟨hmem _ h1, hmem _ h2⟩

/-- **The test background transforms as a configuration** (YM3_main.tex L33947–33949:
"Uniqueness of the restrictions just proved therefore makes the background transform as a
configuration"): a defining representative of `V^bg_{k,□′}(V)` is mapped to one of
`V^bg_{k,□′}(V^s)` restricted to the bonds inner to `□′^{∼3}` and transformed by `s_k`
(`gaugeTransform_criticalBackground`), under the admission, the I-3-37 instance at `ω_M` (`hT`)
and `𝔐 ∣ L^K N`. -/
theorem isTestBackground_gaugeTransform (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) (h𝔐 : D.𝔐 ∣ towerSize D.L N K)
    (x : ℕ → ℝ) {k : ℕ} (hk : k < K) (q : D.HistoryCube x N K (k + 1))
    (s : (ι → ZMod (towerSize D.L N (K - (k + 1)))) → Matrix.specialUnitaryGroup n ℂ)
    {V : LevelField ι n D.L N (K - (k + 1))} {W : LevelField ι n D.L N (K - k)}
    (h : D.IsTestBackground x N K k q V W) :
    D.IsTestBackground x N K k q
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) s V)
      ((D.levelInnerLinks N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 3 q)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (s ∘ towerIndex D.L N (K - k) (K - (k + 1))) W)) := by
  obtain ⟨U, hU, hax, rfl⟩ := h
  have hblk := D.mem_innerBonds_of_cubeTower N K hD (k + 1)
    (D.mem_siteFinset_densityNbhd_of_div_eq N K hD x (k + 1) 4 q) h𝔐
  obtain ⟨h1, h2, h3⟩ := D.gaugeTransform_criticalBackground N K hT hk
    (Ω := D.testTower x N K k q) hblk
    (P := D.topSiteFinset N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 3 q))
    (S := D.levelInnerLinks N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 3 q))
    (fun y hy l h1 h2 ↦ D.mem_innerBonds_testTower_of_top N K x hk q hy l h1 h2)
    (fun b hb l h1 h2 ↦ D.mem_innerBonds_testTower_of_twoBlock N K x hk q hb l h1 h2) s hU hax
  refine ⟨_, ?_, h2, h3.symm⟩
  rw [D.liftedDatum_gaugeTransform N K hT]
  exact h1

/-- **Unique existence is transported by maps inverse to each other on the two predicates.** -/
theorem existsUnique_iff_of_inverse {A : Type*} {p q : A → Prop} (f g : A → A)
    (hf : ∀ a, p a → q (f a)) (hg : ∀ b, q b → p (g b)) (hgf : ∀ a, p a → g (f a) = a)
    (hfg : ∀ b, q b → f (g b) = b) : (∃! a, p a) ↔ ∃! b, q b :=
  ⟨fun ⟨a, ha, hu⟩ ↦ ⟨f a, hf a ha, fun b hb ↦
      (hfg b hb).symm.trans (congrArg f (hu _ (hg b hb)))⟩,
    fun ⟨b, hb, hu⟩ ↦ ⟨g b, hg b hb, fun a ha ↦
      (hgf a ha).symm.trans (congrArg g (hu _ (hf a ha)))⟩⟩

/-- A defining representative of a test background is restricted to the bonds inner to
`□′^{∼3}`. -/
theorem mulIndicator_eq_of_isTestBackground (x : ℕ → ℝ) {k : ℕ}
    {q : D.HistoryCube x N K (k + 1)} {V : LevelField ι n D.L N (K - (k + 1))}
    {W : LevelField ι n D.L N (K - k)} (h : D.IsTestBackground x N K k q V W) :
    (D.levelInnerLinks N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 3 q)).mulIndicator W =
      W := by
  obtain ⟨U, -, -, rfl⟩ := h
  rw [Set.mulIndicator_mulIndicator, Set.inter_self]

/-- **The domain of the test background is gauge invariant** (YM3_main.tex L33944–33949): the
minimal orbit of the transformed datum exists iff that of the datum does
(`isMinimalOrbit_datumGaugeTransform_iff`), and the representatives correspond
(`isTestBackground_gaugeTransform` with `s` and `s⁻¹`). -/
theorem testBackgroundDefined_gaugeTransform_iff (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) (h𝔐 : D.𝔐 ∣ towerSize D.L N K)
    (x : ℕ → ℝ) {k : ℕ} (hk : k < K) (q : D.HistoryCube x N K (k + 1))
    (s : (ι → ZMod (towerSize D.L N (K - (k + 1)))) → Matrix.specialUnitaryGroup n ℂ)
    (V : LevelField ι n D.L N (K - (k + 1))) :
    D.testBackgroundDefined x N K k q
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) s V) ↔
      D.testBackgroundDefined x N K k q V := by
  have hblk := D.mem_innerBonds_of_cubeTower N K hD (k + 1)
    (D.mem_siteFinset_densityNbhd_of_div_eq N K hD x (k + 1) 4 q) h𝔐
  have hinv : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) s⁻¹
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) s V) = V :=
    gaugeTransform_inv_gaugeTransform _ _ s V
  have he : s⁻¹ ∘ towerIndex D.L N (K - k) (K - (k + 1)) =
      (s ∘ towerIndex D.L N (K - k) (K - (k + 1)))⁻¹ := rfl
  unfold testBackgroundDefined
  refine and_congr ?_ (existsUnique_iff_of_inverse
    (fun W ↦ (D.levelInnerLinks N K k
      (D.densityNbhd x (towerSize D.L N K) (k + 1) 3 q)).mulIndicator
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (s⁻¹ ∘ towerIndex D.L N (K - k) (K - (k + 1))) W))
    (fun W ↦ (D.levelInnerLinks N K k
      (D.densityNbhd x (towerSize D.L N K) (k + 1) 3 q)).mulIndicator
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (s ∘ towerIndex D.L N (K - k) (K - (k + 1))) W))
    (fun W hW ↦ ?_) (fun W hW ↦ D.isTestBackground_gaugeTransform N K hD hT h𝔐 x hk q s hW)
    (fun W hW ↦ ?_) (fun W hW ↦ ?_))
  · rw [D.liftedDatum_gaugeTransform N K hT]
    exact isMinimalOrbit_datumGaugeTransform_iff
      (fun j u U ↦ D.stepMean_gaugeTransform N hT j u U) (D.stepMean_apply_congr N) hblk _ _ _
  · have h := D.isTestBackground_gaugeTransform N K hD hT h𝔐 x hk q s⁻¹ hW
    rwa [hinv] at h
  · rw [mulIndicator_gaugeTransform_mulIndicator, he, ← gaugeTransform_mul, mul_inv_cancel,
      gaugeTransform_one, D.mulIndicator_eq_of_isTestBackground N K x hW]
  · rw [mulIndicator_gaugeTransform_mulIndicator, he, gaugeTransform_inv_gaugeTransform,
      D.mulIndicator_eq_of_isTestBackground N K x hW]

/-- The test background is a defining representative on its domain. -/
theorem isTestBackground_testBackground (x : ℕ → ℝ) {k : ℕ} {q : D.HistoryCube x N K (k + 1)}
    {V : LevelField ι n D.L N (K - (k + 1))} (h : D.testBackgroundDefined x N K k q V) :
    D.IsTestBackground x N K k q V (D.testBackground x N K k q V) := by
  simp only [testBackground, h, ↓reduceDIte]
  exact h.2.exists.choose_spec

/-- **The test background transforms as a configuration** (YM3_main.tex L33947–33949): on its
domain, `V^bg_{k,□′}(V^s)` is `V^bg_{k,□′}(V)` transformed by `s_k` on the bonds inner to
`□′^{∼3}` (`isTestBackground_gaugeTransform` and the uniqueness of the representative). -/
theorem testBackground_gaugeTransform (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) (h𝔐 : D.𝔐 ∣ towerSize D.L N K)
    (x : ℕ → ℝ) {k : ℕ} (hk : k < K) (q : D.HistoryCube x N K (k + 1))
    (s : (ι → ZMod (towerSize D.L N (K - (k + 1)))) → Matrix.specialUnitaryGroup n ℂ)
    {V : LevelField ι n D.L N (K - (k + 1))} (hV : D.testBackgroundDefined x N K k q V) :
    D.testBackground x N K k q
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) s V) =
      (D.levelInnerLinks N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 3 q)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (s ∘ towerIndex D.L N (K - k) (K - (k + 1))) (D.testBackground x N K k q V)) := by
  have hV' := (D.testBackgroundDefined_gaugeTransform_iff N K hD hT h𝔐 x hk q s V).2 hV
  exact hV'.2.unique (D.isTestBackground_testBackground N K x hV')
    (D.isTestBackground_gaugeTransform N K hD hT h𝔐 x hk q s
      (D.isTestBackground_testBackground N K x hV))

end ConstructionData

/-- The extension by the identity of a gauge transform is continuous. -/
theorem continuous_mulIndicator_gaugeTransform {Lk X G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (src tgt : Lk → X) (u : X → G) (A : Set Lk) :
    Continuous fun W : Lk → G ↦ A.mulIndicator (gaugeTransform src tgt u W) := by
  classical
  refine continuous_pi fun l ↦ ?_
  by_cases hl : l ∈ A
  · simp only [Set.mulIndicator_of_mem hl]
    exact (continuous_apply l).comp (gaugeHomeomorph src tgt u).continuous
  · simp only [Set.mulIndicator_of_notMem hl]
    exact continuous_const

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (N K : ℕ) [NeZero D.L] [NeZero N]

/-- **The `Q`-tests are invariant under the gauges of level `k + 1`** (YM3_main.tex
eq:history-PQ-tests, L33628–33638, and L33937–33950): for a gauge `s` of level `t = k + 1` read on
the bare lattice as `s ∘ ⌊·⌋`, `V_t` transforms by `s` and `V_k` by `s_k`; the test background is
stably defined at `V_t^s` iff at `V_t` (the gauge transformations are homeomorphisms,
`testBackground_gaugeTransform`) and, on the bonds `(□′^{∼2})^{(k)*}` (inner to `□′^{∼3}`,
`starLinks_subset_levelInnerLinks`), `V_k(b) V^bg(b)^{-1}` is conjugated by `s_k(b_-)`; under the
admission, the I-3-37 instance at `ω_M` (`hT`), `𝔐 ∣ L^K N`, `k < K` and the layer side dividing
the torus. -/
theorem gaugeTransform_mem_testQPass_iff (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) (h𝔐 : D.𝔐 ∣ towerSize D.L N K)
    (x : ℕ → ℝ) {k : ℕ} (hk : k < K)
    (hside : D.M₂ * D.cellLength x (k + 1) * D.L ^ (k + 1) ∣ towerSize D.L N K)
    (q : D.HistoryCube x N K (k + 1))
    (s : (ι → ZMod (towerSize D.L N (K - (k + 1)))) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n D.L N K) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (s ∘ towerIndex D.L N K (K - (k + 1))) U ∈ D.testQPass x N K k q ↔
      U ∈ D.testQPass x N K k q := by
  set S := D.levelInnerLinks N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 3 q) with hS
  set sk := s ∘ towerIndex D.L N (K - k) (K - (k + 1)) with hsk
  have hV1 : D.blockField N K (k + 1) (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (s ∘ towerIndex D.L N K (K - (k + 1))) U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) s
        (D.blockField N K (k + 1) U) := by
    rw [D.blockField_gaugeTransform N K hT, D.comp_towerIndex_comp_towerLift_succ N K k s]
  have hV0 : D.blockField N K k (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (s ∘ towerIndex D.L N K (K - (k + 1))) U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) sk
        (D.blockField N K k U) := by
    rw [D.blockField_gaugeTransform N K hT, D.comp_towerIndex_comp_towerLift N K hk s]
  have hstab := isStablyDefinedAt_homeomorph_iff
    (gaugeHomeomorph LatticeLink.site (LatticeLink.target (Pi.single · 1)) s)
    (dom := {V | D.testBackgroundDefined x N K k q V}) (f := D.testBackground x N K k q)
    (x := D.blockField N K (k + 1) U)
    (fun y ↦ D.testBackgroundDefined_gaugeTransform_iff N K hD hT h𝔐 x hk q s y)
    (continuous_mulIndicator_gaugeTransform _ _ sk S)
    (continuous_mulIndicator_gaugeTransform _ _ (s⁻¹ ∘ towerIndex D.L N (K - k) (K - (k + 1))) S)
    (fun z hz ↦ D.testBackground_gaugeTransform N K hD hT h𝔐 x hk q s hz)
    (fun z hz ↦ D.testBackground_gaugeTransform N K hD hT h𝔐 x hk q s⁻¹ hz)
  have hnorm : D.testBackgroundDefined x N K k q (D.blockField N K (k + 1) U) →
      ∀ b ∈ starLinks D.L N K k
        (D.levelSitesOf N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 2 q)),
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) sk
          (D.blockField N K k U) b *
          (D.testBackground x N K k q (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) s (D.blockField N K (k + 1) U)) b)⁻¹ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ =
        ‖((D.blockField N K k U b *
          (D.testBackground x N K k q (D.blockField N K (k + 1) U) b)⁻¹ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ := by
    intro hdef b hb
    rw [D.testBackground_gaugeTransform N K hD hT h𝔐 x hk q s hdef,
      Set.mulIndicator_of_mem (D.starLinks_subset_levelInnerLinks N K hD x hk hside q hb),
      gaugeTransform_apply, gaugeTransform_apply,
      show ∀ a v w c : Matrix.specialUnitaryGroup n ℂ, a * v * c⁻¹ * (a * w * c⁻¹)⁻¹ =
        a * (v * w⁻¹) * a⁻¹ from fun _ _ _ _ ↦ by group,
      norm_coe_specialUnitary_mul_mul_inv_sub_one]
  simp only [testQPass, Set.mem_ofPred_eq, hV1, hV0]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := hstab.1 h1
    have hd : D.testBackgroundDefined x N K k q (D.blockField N K (k + 1) U) :=
      setOf_isStablyDefinedAt_subset {V | D.testBackgroundDefined x N K k q V}
        (D.testBackground x N K k q) h1'
    exact ⟨h1', fun b hb ↦ hnorm hd b hb ▸ h2 b hb⟩
  · rintro ⟨h1, h2⟩
    have hd : D.testBackgroundDefined x N K k q (D.blockField N K (k + 1) U) :=
      setOf_isStablyDefinedAt_subset {V | D.testBackgroundDefined x N K k q V}
        (D.testBackground x N K k q) h1
    exact ⟨hstab.2 h1, fun b hb ↦ (hnorm hd b hb).symm ▸ h2 b hb⟩

end ConstructionData

end LatticeGauge.LargeField
