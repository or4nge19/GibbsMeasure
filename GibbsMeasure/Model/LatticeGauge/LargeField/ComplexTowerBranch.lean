/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AnalyticCore
public import GibbsMeasure.Model.LatticeGauge.LargeField.AveragingIteration
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.BranchTest
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.OperatorNorm
public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryDomainCheck
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvature
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataContinuity
public import GibbsMeasure.Model.LatticeGauge.LargeField.PlainAverageFactorization
public import GibbsMeasure.Model.LatticeGauge.LargeField.PlainAverageStep
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularCoefficient
public import GibbsMeasure.Model.LatticeGauge.TowerLevelField

/-!
# The complex tower is the real tower on a covered small-field region

YM3_main.tex @5d883a6. The complex iterate `𝓜'(𝐔) = M^C_{𝐁'}(𝐔)` uses the complex branch (I-3-53)
at every step, also at real fields (L3873–3876); the real iterate uses the carrier's one-step map
`stepMean` (the Lie-mean extended average, I-3-49). Proposition I-10-101 (L5356–5358): "for the
centered scheme `𝓜^n_m U = 𝓜^n U`, and the small-curvature branch (I-3-49) applies at every
participating bond of every step"; the proof of I-27-78 (L38821–38822): "for real arguments the
complex and real means coincide at each stage".

* `complexLevelAverage_congr_height`, `finestComplexAverage_self`, `finestComplexAverage_succ`:
  the complex average on level `i` of a finest field (`finestComplexAverage`) is the field at the
  finest level and the complex one-step average of the level-`(i + 1)` average below it
  (`complexLevelAverage_succ_left`).
* `coe_finestComplexAverage_eq_finestAverage_of_covered`: for `G = SU(2)`, `d ≤ 3`, on a set `𝖹`
  of bare sites, if at every stage `i ≥ i₀` the real average has every **covered** plaquette (the
  bare blocks over its corners lie in `𝖹`) in the small-field set `S(ω_M)` of the step mean, the
  complex and the real averages agree at every covered bond of every level `i ≥ i₀` (the bare
  blocks over both end points in `𝖹`): one step is the branch identification
  `coe_lieMeanExtendedBlockAverageMap_eq_complexBlockAverage_fin_two` (W118), with the locality
  of the complex average (`complexBlockAverage_congr`) on the double block. REDUCTION to the stage
  curvature hypothesis `hsmall`; the tower curvature estimate that discharges it over a covered
  region is YM3-HIST's `norm_plaquetteHolonomy_finestAverage_sub_one_lt_of_covered`.
* The readings used for the curvature clause of (II-41-62) (L38919–38923): `bareField_zero_zero`,
  `levelBlockField_zero_zero` (`V₀ = 𝓜^k U` is the complex average of `U` on level `K - k`),
  `heq_comp_castLink` (a field read on an equal torus),
  `plaquetteHolonomy_stepBlockField_zero_zero` (the plaquettes of `V₀` on the step torus, through
  YM3-HIST's `plaquetteHolonomy_comp_castLink`), and
  `mem_of_towerIndex_eq_of_mem_box`: under the region hypothesis `hΞ` of
  `exists_gaugeTransform_stepBlockField_eq_expField`, the bare block over every point of the box
  of the pair of blocks of `c` lies in `Ξ` (the box is covered).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### The complex average on level `i` -/

section Tower

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

end Tower

/-! ### The complex and the real towers on a covered region -/

section Branch

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) [NeZero D.L]
  {N K : ℕ} [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- An `SU(n)` element read as a unit is itself. -/
theorem coe_toUnits_toUnitary (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ((Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary g) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℂ) = g := by
  simp [Unitary.val_toUnits_apply]

/-- **The complex and the real averages agree on a covered small-field region** (YM3 I-10-101,
L5356–5358: "`𝓜^n_m U = 𝓜^n U`, and the small-curvature branch (I-3-49) applies at every
participating bond of every step"; L38821–38822; `G = SU(2)`, `d ≤ 3`): if at every stage
`i ≥ i₀` every plaquette of level `i + 1` whose corners have their bare blocks in `𝖹` has real
curvature `< ω_M` (`hsmall`), then at every level `i ≥ i₀` and every bond `b` whose end points have
their bare blocks in `𝖹`, the complex average (`finestComplexAverage`, the complex branch at every
step) of the field read as units is the real average by the step mean (`finestAverage`).
REDUCTION to `hsmall`. -/
theorem coe_finestComplexAverage_eq_finestAverage_of_covered (hd : Fintype.card ι ≤ 3)
    (U : LevelField ι (Fin 2) D.L N K) {Z : Set (ι → ZMod (towerSize D.L N K))} {i₀ : ℕ}
    (hsmall : ∀ i, i₀ ≤ i → i + 1 ≤ K →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N (i + 1))) ι,
        (∀ y ∈ p.corners (Pi.single · 1), ∀ x, towerIndex D.L N K (i + 1) x = y → x ∈ Z) →
          ‖((plaquetteHolonomy (Pi.single · 1)
            (fun b ↦ finestAverage D.L N (i + 1) U b (stepMean D N)) p :
              Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ <
            meanThreshold D.L) :
    ∀ r i, i + r = K → i₀ ≤ i → ∀ b : LatticeLink (ι → ZMod (towerSize D.L N i)) ι,
      (∀ x, towerIndex D.L N K i x = b.site ∨
        towerIndex D.L N K i x = b.site + Pi.single b.dir 1 → x ∈ Z) →
      ((finestComplexAverage D.L N K i
          (fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U l))) b :
          (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (finestAverage D.L N i U b (stepMean D N) : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro r
  induction r with
  | zero =>
    intro i hi _ b _
    obtain rfl : i = K := by omega
    rw [finestComplexAverage_self, finestAverage_self_apply_of_map, coe_toUnits_toUnitary]
  | succ r ih =>
    intro i hi hi₀ b hb
    have hik : i + 1 ≤ K := by omega
    set W₁ : LevelField ι (Fin 2) D.L N (i + 1) :=
      fun b ↦ finestAverage D.L N (i + 1) U b (stepMean D N) with hW₁
    have hreal : finestAverage D.L N i U b (stepMean D N) = stepMean D N i W₁ b :=
      congrFun (finestAverage_succ hik U (stepMean D N)) b
    -- the stage field lies in the small-field set of the step mean at `b`
    have hS' : W₁ ∈ doubleBlockSmallSetOf (Fin 2) D.L (towerSize D.L N i) (‖·‖)
        (meanThreshold D.L) b := by
      intro p hp
      refine hsmall i hi₀ hik p fun y hy x hx ↦ hb x ?_
      rw [← torusBlockIndex_towerIndex_succ hik, hx]
      exact hp hy
    have hS : W₁ ∈ doubleBlockSmallSet (Fin 2) D.L (towerSize D.L N i) (meanThreshold D.L) b :=
      doubleBlockSmallSetOf_norm_subset _ b hS'
    -- the complex stage field is the real one on the double block of `b`
    have hcov : ∀ l : LatticeLink (ι → ZMod (towerSize D.L N (i + 1))) ι,
        (torusBlockIndex D.L (towerSize D.L N i) l.site = b.site ∨
          torusBlockIndex D.L (towerSize D.L N i) l.site = b.site + Pi.single b.dir 1) →
        (torusBlockIndex D.L (towerSize D.L N i) (l.site + Pi.single l.dir 1) = b.site ∨
          torusBlockIndex D.L (towerSize D.L N i) (l.site + Pi.single l.dir 1) =
            b.site + Pi.single b.dir 1) →
        finestComplexAverage D.L N K (i + 1)
            (fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U l))) l =
          Unitary.toUnits (toUnitaryField W₁ l) := by
      intro l h₁ h₂
      refine Units.ext ((ih (i + 1) (by omega) (by omega) l fun x hx ↦ hb x ?_).trans
        (coe_toUnits_toUnitary (W₁ l)).symm)
      rw [← torusBlockIndex_towerIndex_succ hik]
      rcases hx with hx | hx <;> rw [hx]
      · exact h₁
      · exact h₂
    rw [congrFun (finestComplexAverage_succ hik _) b, hreal,
      complexBlockAverage_congr fun l h₁ h₂ ↦ hcov l h₁ h₂]
    exact (coe_lieMeanExtendedBlockAverageMap_eq_complexBlockAverage_fin_two hd
      (meanThreshold_pos (Nat.one_le_iff_ne_zero.2 (NeZero.ne D.L))) le_rfl hS).symm

end Branch

/-! ### Readings on equal tori -/

section Reading

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

omit [Fintype ι] [LinearOrder ι] in
/-- A field read through `castLink` between equal tori is the field. -/
theorem heq_comp_castLink {α : Type*} {a b : ℕ} (h : a = b)
    (W : LatticeLink (ι → ZMod b) ι → α) :
    HEq (fun l : LatticeLink (ι → ZMod a) ι ↦ W (castLink a b l)) W := by
  subst h
  exact heq_of_eq (funext fun l ↦ by rw [castLink_self])

omit [Fintype ι] [LinearOrder ι] in
/-- The pair of a triple with zero forms is its real field read as units. -/
theorem bareField_zero_zero {X : Type*} [AddCommGroup X] (L k : ℕ)
    (U : LatticeLink X ι → Matrix.specialUnitaryGroup n ℂ) :
    bareField n L k ((U, 0, 0) : Triple ι n X) =
      fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U l)) := by
  have h0 : (fun l : LatticeLink X ι ↦
      (((0 : Form ι n X) l : tracelessSubmodule n) : Matrix n n ℂ)) = 0 := rfl
  simp only [bareField, triplePair, h0, twistedField_zero]
  rfl

/-- **The block field of a triple with zero forms is the complex average of its real field**
(`V₀ = 𝓜^k U`, YM3 L38919–38920): `levelBlockField` at `(U, 0, 0)` is `finestComplexAverage` on
level `K - k` of `U` read as units. -/
theorem levelBlockField_zero_zero {K k : ℕ} (hk : k ≤ K)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.specialUnitaryGroup n ℂ) :
    levelBlockField n L N K k ((U, 0, 0) : Triple ι n (ι → ZMod (towerSize L N K))) =
      fun b ↦ finestComplexAverage L N K (K - k)
        (fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U l))) b := by
  funext b
  rw [levelBlockField, bareField_zero_zero]
  unfold finestComplexAverage
  simp only [Nat.sub_le, ↓reduceDIte]
  refine congrFun (complexLevelAverage_congr_height (ι := ι) (L := L) (N := N) (m := K - k)
    (k := k) (k' := K - (K - k)) (by omega) ?_) b
  exact (heq_comp_castLink (congrArg (towerSize L N) (Nat.sub_add_cancel hk))
    (fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U l)))).trans
      (cast_heq _ _).symm

/-- **The plaquette variables of the reference block field of a step** (`V₀ = 𝓜^k U` read on the
fine torus of the step `k → k + 1`, `stepBlockField` at `(U, 0, 0)`) are those of the complex
average of `U` on level `K - k`, at the plaquette read on that (equal) torus. -/
theorem plaquetteHolonomy_stepBlockField_zero_zero {K k : ℕ} (hk : k < K)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.specialUnitaryGroup n ℂ)
    (q : LatticePlaquette (ι → ZMod (L * towerSize L N (K - (k + 1)))) ι) :
    plaquetteHolonomy (Pi.single · 1)
        (stepBlockField n L N K k ((U, 0, 0) : Triple ι n (ι → ZMod (towerSize L N K)))) q =
      plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestComplexAverage L N K (K - k)
        (fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U l))) b)
        ⟨castSite ι _ (towerSize L N (K - k)) q.site, q.dir1, q.dir2, q.dir1_lt_dir2⟩ := by
  have hM : L * towerSize L N (K - (k + 1)) = towerSize L N (K - k) := by
    rw [← towerSize_succ]
    exact congrArg (towerSize L N) (by omega)
  rw [← levelBlockField_zero_zero hk.le]
  exact plaquetteHolonomy_comp_castLink hM _ q

end Reading

/-! ### The box of the pair of blocks of a coarse bond is covered -/

section Cover

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- A point read through `castSite` from an equal torus is its reduction there. -/
theorem castSite_torusCast_eq {M M' : ℕ} (h : M = M') {v : ι → ℤ} {x : ι → ZMod M'}
    (hv : ZMod.torusCast M' v = x) : castSite ι M M' (ZMod.torusCast M v) = x := by
  subst h
  rw [castSite_self, hv]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem blockBoxLow_pow_eq {M : ℕ} (s : ℕ) (w : ι → ZMod M) (ν : ι) :
    blockBoxLow s w ν = (s : ℤ) * (w ν).val := by
  simp only [blockBoxLow, blockCentreLift]
  push_cast
  ring

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem blockBoxHigh_eq {M : ℕ} (s : ℕ) (w : ι → ZMod M) (μ ν : ι) (j : ℕ) :
    blockBoxHigh s w μ j ν = (s : ℤ) * (w ν).val + s - 1 + (Pi.single μ (j : ℤ) : ι → ℤ) ν := by
  have h2 : (s / 2 : ℕ) ≤ s := Nat.div_le_self s 2
  simp only [blockBoxHigh, blockCentreLift]
  push_cast
  ring

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem single_nonneg_apply (μ ν : ι) (j : ℕ) : (0 : ℤ) ≤ (Pi.single μ (j : ℤ) : ι → ℤ) ν := by
  by_cases h : ν = μ
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

omit [Fintype ι] in
/-- **The bare blocks over the box of the pair of blocks of a coarse bond lie in the region**
(YM3 L38799–38800, "a local supremum in this assertion is taken on that tower"): under the region
hypothesis `hΞ` of `exists_gaugeTransform_stepBlockField_eq_expField` (every bare point of the tower
box of every bond of the box of the pair of blocks of `c` lies in `Ξ`), every bare site `x` over the
reading at level `K - k` of a point `z` of that box lies in `Ξ`. Along `c.dir` the box has `2L`
points, so `z` starts a bond of the box (its block is the first of that tower box) or ends one (its
block is the second, through the torus wrap `L^k · towerSize (K - k) = towerSize K`). -/
theorem mem_of_towerIndex_eq_of_mem_box {K k : ℕ} (hk : k < K)
    {Ξ : Set (ι → ZMod (towerSize L N K))}
    {c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι}
    (hΞ : ∀ x ∈ integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L),
      ∀ μ : ι, x + Pi.single μ 1 ∈ integerBox (blockBoxLow L c.site)
          (blockBoxHigh L c.site c.dir L) →
      ∀ y ∈ integerBox
          (blockBoxLow (L ^ k) (castSite ι _ (towerSize L N (K - k))
            (ZMod.torusCast (L * towerSize L N (K - (k + 1))) x)))
          (blockBoxHigh (L ^ k) (castSite ι _ (towerSize L N (K - k))
            (ZMod.torusCast (L * towerSize L N (K - (k + 1))) x)) μ (L ^ k)),
        castSite ι _ (towerSize L N K) (ZMod.torusCast (towerSize L N (K - k + k)) y) ∈ Ξ)
    {z : ι → ℤ} (hz : z ∈ integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L))
    {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K (K - k) x = castSite ι _ (towerSize L N (K - k))
      (ZMod.torusCast (L * towerSize L N (K - (k + 1))) z)) :
    x ∈ Ξ := by
  classical
  set μ := c.dir with hμ
  set y := castSite ι _ (towerSize L N (K - k))
    (ZMod.torusCast (L * towerSize L N (K - (k + 1))) z) with hy
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hval : ∀ ν, (y ν).val = (x ν).val / L ^ k := by
    intro ν
    rw [← hx, val_towerIndex (by omega), show K - (K - k) = k by omega]
  have hlo : ∀ ν, ((L ^ k : ℕ) : ℤ) * (y ν).val ≤ (x ν).val := by
    intro ν
    rw [hval]
    exact_mod_cast Nat.mul_div_le (x ν).val (L ^ k)
  have hhi : ∀ ν, ((x ν).val : ℤ) ≤ ((L ^ k : ℕ) : ℤ) * (y ν).val + (L ^ k : ℕ) - 1 := by
    intro ν
    have h := Nat.lt_mul_div_succ (x ν).val hLk
    rw [Nat.mul_succ, ← hval] at h
    have h' : ((x ν).val : ℤ) < ((L ^ k : ℕ) : ℤ) * (y ν).val + (L ^ k : ℕ) := by exact_mod_cast h
    omega
  have hT : towerSize L N (K - k + k) = towerSize L N K := congrArg (towerSize L N) (by omega)
  have hM : L * towerSize L N (K - (k + 1)) = towerSize L N (K - k) := by
    rw [← towerSize_succ]
    exact congrArg (towerSize L N) (by omega)
  have hTM : ((towerSize L N K : ℕ) : ℤ) =
      ((L ^ k : ℕ) : ℤ) * ((towerSize L N (K - k) : ℕ) : ℤ) := by
    rw [← hT, towerSize_add, towerSize_eq (N := towerSize L N (K - k))]
    push_cast
    ring
  -- the reduction of a lift of `x`
  have hcast : ∀ v : ι → ℤ, (∀ ν, ((v ν : ℤ) : ZMod (towerSize L N K)) = x ν) →
      castSite ι _ (towerSize L N K) (ZMod.torusCast (towerSize L N (K - k + k)) v) = x :=
    fun v hv ↦ castSite_torusCast_eq hT (funext fun ν ↦ by rw [ZMod.torusCast_apply, hv ν])
  have hxval : ∀ ν, (((x ν).val : ℤ) : ZMod (towerSize L N K)) = x ν := fun ν ↦ by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  by_cases hf : z + Pi.single μ 1 ∈
      integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L)
  · -- `z` starts the bond `⟨z, μ⟩` of the box
    have h := hΞ z hz μ hf (fun ν ↦ ((x ν).val : ℤ)) fun ν ↦ by
      rw [blockBoxLow_pow_eq, blockBoxHigh_eq]
      have := single_nonneg_apply μ ν (L ^ k)
      exact ⟨hlo ν, by linarith [hhi ν]⟩
    rwa [hcast _ hxval] at h
  · -- `z` ends the bond `⟨z - e_μ, μ⟩` of the box
    have hwide : blockBoxLow L c.site μ + 1 ≤ blockBoxHigh L c.site c.dir L μ := by
      rw [blockBoxLow_pow_eq, blockBoxHigh_eq, ← hμ, Pi.single_eq_same]
      have : (1 : ℤ) ≤ L := by exact_mod_cast NeZero.one_le
      linarith
    have hzμ : blockBoxLow L c.site μ + 1 ≤ z μ := by
      by_contra hlt
      refine hf fun ν ↦ ?_
      by_cases hν : ν = μ
      · subst hν
        simp only [Pi.add_apply, Pi.single_eq_same]
        exact ⟨by linarith [(hz μ).1], by linarith [(hz μ).1]⟩
      · simpa [Pi.single_eq_of_ne hν] using hz ν
    have h1 : z - Pi.single μ 1 ∈
        integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L) := fun ν ↦ by
      by_cases hν : ν = μ
      · subst hν
        simp only [Pi.sub_apply, Pi.single_eq_same]
        exact ⟨by linarith, by linarith [(hz μ).2]⟩
      · simpa [Pi.single_eq_of_ne hν] using hz ν
    have h2 : z - Pi.single μ 1 + Pi.single μ 1 ∈
        integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L) := by
      rwa [sub_add_cancel]
    set w := castSite ι _ (towerSize L N (K - k))
      (ZMod.torusCast (L * towerSize L N (K - (k + 1))) (z - Pi.single μ 1)) with hw
    have hyw : y = w + Pi.single μ 1 := by
      rw [hy, hw, ← castSite_add_single_of_eq hM, ← ZMod.torusCast_single, ← map_add,
        sub_add_cancel]
    have hyw' : ∀ ν, ν ≠ μ → y ν = w ν := fun ν hν ↦ by
      rw [hyw, Pi.add_apply, Pi.single_eq_of_ne hν, add_zero]
    have hdvd : ((towerSize L N (K - k) : ℕ) : ℤ) ∣ ((w μ).val + 1 - (y μ).val : ℤ) := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hyw, Pi.add_apply, Pi.single_eq_same]
      ring
    have h := hΞ (z - Pi.single μ 1) h1 μ h2
      (fun ν ↦ ((L ^ k : ℕ) : ℤ) * (w ν).val + (((x ν).val : ℤ) - ((L ^ k : ℕ) : ℤ) * (y ν).val) +
        (Pi.single μ ((L ^ k : ℕ) : ℤ) : ι → ℤ) ν) fun ν ↦ by
      rw [blockBoxLow_pow_eq, blockBoxHigh_eq]
      have := single_nonneg_apply μ ν (L ^ k)
      exact ⟨by linarith [hlo ν], by linarith [hhi ν]⟩
    refine (hcast _ fun ν ↦ ?_) ▸ h
    by_cases hν : ν = μ
    · subst hν
      have hz0 : (((((L ^ k : ℕ) : ℤ) * ((w μ).val + 1 - (y μ).val) : ℤ)) :
          ZMod (towerSize L N K)) = 0 := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ?_
        rw [hTM]
        exact mul_dvd_mul_left _ hdvd
      have e : ((L ^ k : ℕ) : ℤ) * (w μ).val + (((x μ).val : ℤ) - ((L ^ k : ℕ) : ℤ) * (y μ).val) +
          (Pi.single μ ((L ^ k : ℕ) : ℤ) : ι → ℤ) μ =
          ((x μ).val : ℤ) + ((L ^ k : ℕ) : ℤ) * ((w μ).val + 1 - (y μ).val) := by
        rw [Pi.single_eq_same]
        ring
      rw [e, Int.cast_add, hz0, add_zero, hxval]
    · have e : ((L ^ k : ℕ) : ℤ) * (w ν).val + (((x ν).val : ℤ) - ((L ^ k : ℕ) : ℤ) * (y ν).val) +
          (Pi.single μ ((L ^ k : ℕ) : ℤ) : ι → ℤ) ν = ((x ν).val : ℤ) := by
        rw [Pi.single_eq_of_ne hν, hyw' ν hν]
        ring
      rw [e, hxval]

end Cover

end LatticeGauge.LargeField
