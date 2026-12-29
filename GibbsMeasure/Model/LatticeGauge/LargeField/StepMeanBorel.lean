/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryBorel
public import GibbsMeasure.Model.LatticeGauge.LargeField.LieMeanLocality
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMeanContinuous
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog.ContinuousOn

/-!
# Proposition I-3-55 at `SU(2)`: the three cases of `𝓜`, their continuity and locality

`YM3/YM3_main.tex` (upstream `5d883a6`), Proposition I-3-55 (L1127–1132) and its proof
(L1142–1153), for the one-step map `𝓜` of (I-3-49)–(I-3-50) (`lieMeanExtendedBlockAverageMap`, at
the construction's threshold `stepMean`). At a positive coarse bond `c` the three sets defining
`𝓜(U)(c)` are `S_c` (`doubleBlockSmallSet`), `𝒱 ∖ (S_c ∪ 𝒩_c)` and `𝒩_c ∖ S_c`, where `𝒩_c`, the
set where some loop `Y_{x,Γ,Γ'}` of (0.4) equals `-1`, is the complement of the domain
`intrinsicBlockAverageDomain` of the second case at `SU(2)`
(`intrinsicBlockAverageDomain_fin_two_eq`).

* `isOpen_intrinsicBlockAverageDomain_fin_two`: "`𝒩_c` is closed" (L1144–1145);
* `measurableSet_lieMeanCases_fin_two`: "The three defining sets are therefore Borel" (L1146);
* `continuousOn_lieMeanExtendedBlockAverageMap_fin_two_of_mem`: continuity on
  `𝒱 ∖ (S_c ∪ 𝒩_c)` ("continuity of the intrinsic logarithm away from `-1`", L1147–1149;
  `Matrix.specialUnitaryGroup.continuousOn_intrinsicLog_fin_two`);
* `continuousOn_lieMeanExtendedBlockAverageMap_of_notMem`: continuity on `𝒩_c ∖ S_c` ("the formula
  is the path product `U[c]`", L1149), at every rank;
* `mem_intrinsicBlockAverageDomain_congr`: the case is local (with `mem_doubleBlockSmallSet_congr`;
  the value is `lieMeanExtendedBlockAverageMap_apply_congr`): "Its value and the applicable case
  depend only on `U|_{P_c}`" (L1131–1132; `P_c` read as the links with both end points in the two
  blocks of `c`, the carrier's locality reading of LieMeanLocality);
* `ConstructionData.measurable_stepMean_and_cases`: **the Borel, continuity and locality clauses
  of Proposition I-3-55 at `SU(2)`, `d ≤ 3`** (Borel measurability, the three Borel sets,
  continuity on each of them, locality of value and case; NOT the real-analyticity on `S_c` nor
  (I-3-56), see below) — the Borel clause is W118's `ConstructionData.measurable_stepMean` and
  the continuity on `S_c` is W118's
  `continuousOn_lieMeanExtendedBlockAverageMap_meanThreshold_fin_two` (the first case,
  L1150–1153, at the source's threshold `ω_M`, `LieMeanContinuous`); the other clauses are
  proved here. `ConstructionData.measurable_blockField_fin_two`: the block fields `ℳ^j` are Borel
  (the `hA` of `measurable_blockField` discharged).

NOT here: the real-analyticity of `𝓜` on `S_c` (L1130–1131) and the gauge covariance (I-3-56).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

section Cases

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ}

/-- **The domain of the second case at `SU(2)` is the set where no loop of (0.4) is `-1`**
(`Matrix.mem_image_intrinsicLogDomain_fin_two_iff`): its complement is YM3's `𝒩_c` (L1077–1079). -/
theorem intrinsicBlockAverageDomain_fin_two_eq [NeZero L] [NeZero N]
    (c : LatticeLink (ι → ZMod N) ι) :
    intrinsicBlockAverageDomain (Fin 2) L N c =
      ⋂ m ∈ (blockOffsets L : Finset (ι → ℤ)), ⋂ Γ ∈ contourFamily m, ⋂ Γ' ∈ contourFamily m,
        {U | ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
          (blockLoopWord L c.dir Γ Γ') : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) = -1}ᶜ := by
  ext U
  simp only [intrinsicBlockAverageDomain, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
  refine forall₂_congr fun m _ ↦ forall₂_congr fun Γ _ ↦ forall₂_congr fun Γ' _ ↦ ?_
  exact (Matrix.mem_image_intrinsicLogDomain_fin_two_iff
    (u := Matrix.specialUnitaryGroup.toUnitary (pathHolonomy (Pi.single · 1) U
      (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ')))).trans
    (and_iff_right (pathHolonomy (Pi.single · 1) U _ _).2)

/-- **`𝒩_c` is closed** (YM3 proof of I-3-55, L1144–1145: "Each `Y_{x,Γ,Γ'}` is continuous and
there are finitely many of them"): the domain of the second case is open at `SU(2)`. -/
theorem isOpen_intrinsicBlockAverageDomain_fin_two [NeZero L] [NeZero N]
    (c : LatticeLink (ι → ZMod N) ι) :
    IsOpen (intrinsicBlockAverageDomain (Fin 2) L N c) := by
  rw [intrinsicBlockAverageDomain_fin_two_eq]
  refine isOpen_biInter_finset fun m _ ↦ isOpen_biInter_finset fun Γ _ ↦
    isOpen_biInter_finset fun Γ' _ ↦ ?_
  exact (isClosed_eq (continuous_subtype_val.comp (continuous_pathHolonomy _ _))
    continuous_const).isOpen_compl

/-- **The three sets defining `𝓜` at `c` are Borel** (YM3 proof of I-3-55, L1142–1146: "`S_c` is
open … `𝒩_c` is closed. The three defining sets are therefore Borel"): `S_c`,
`𝒱 ∖ (S_c ∪ 𝒩_c)` and `𝒩_c ∖ S_c`, at `SU(2)` and every threshold. -/
theorem measurableSet_lieMeanCases_fin_two [NeZero L] [NeZero N] (ω : ℝ)
    (c : LatticeLink (ι → ZMod N) ι) :
    MeasurableSet (doubleBlockSmallSet (Fin 2) L N ω c) ∧
      MeasurableSet ((doubleBlockSmallSet (Fin 2) L N ω c)ᶜ ∩
        intrinsicBlockAverageDomain (Fin 2) L N c) ∧
      MeasurableSet ((doubleBlockSmallSet (Fin 2) L N ω c)ᶜ ∩
        (intrinsicBlockAverageDomain (Fin 2) L N c)ᶜ) := by
  have hS := (isOpen_doubleBlockSmallSet (n := Fin 2) (L := L) (N := N) ω c).measurableSet
  have hD := (isOpen_intrinsicBlockAverageDomain_fin_two (L := L) c).measurableSet
  exact ⟨hS, hS.compl.inter hD, hS.compl.inter hD.compl⟩

/-- **The exponent of the second case is continuous on its domain at `SU(2)`**: a weighted sum of
intrinsic logarithms of loops which avoid `-1` there
(`Matrix.specialUnitaryGroup.continuousOn_intrinsicLog_fin_two`). -/
theorem continuousOn_intrinsicBlockAverageGenerator_fin_two [NeZero L] [NeZero N]
    (c : LatticeLink (ι → ZMod N) ι) :
    ContinuousOn (fun U ↦ intrinsicBlockAverageGenerator L N U c)
      (intrinsicBlockAverageDomain (Fin 2) L N c) := by
  have hterm (m : ι → ℤ) (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) (Γ : List (ι × Bool))
      (hΓ : Γ ∈ contourFamily m) (Γ' : List (ι × Bool)) (hΓ' : Γ' ∈ contourFamily m) :
      ContinuousOn (fun U : LatticeLink (ι → ZMod (L * N)) ι →
          Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
        (Matrix.intrinsicLog ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
          (blockLoopWord L c.dir Γ Γ') : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
        (intrinsicBlockAverageDomain (Fin 2) L N c) := by
    refine Matrix.specialUnitaryGroup.continuousOn_intrinsicLog_fin_two.comp
      (continuous_pathHolonomy _ _).continuousOn fun U hU ↦ ?_
    rw [intrinsicBlockAverageDomain_fin_two_eq] at hU
    simp only [Set.mem_iInter] at hU
    exact hU m hm Γ hΓ Γ' hΓ'
  unfold intrinsicBlockAverageGenerator
  refine continuousOn_finsetSum _ fun m hm ↦ ContinuousOn.fun_const_smul ?_ _
  refine continuousOn_finsetSum _ fun Γ hΓ ↦ ContinuousOn.fun_const_smul ?_ _
  exact continuousOn_finsetSum _ fun Γ' hΓ' ↦ (hterm m hm Γ hΓ Γ' hΓ').fun_const_smul _

/-- **`𝓜` is continuous on `𝒱 ∖ (S_c ∪ 𝒩_c)` at `SU(2)`** (YM3 proof of I-3-55, L1147–1149: "On the
second, continuity follows from continuity of the intrinsic logarithm away from `-1`"). -/
theorem continuousOn_lieMeanExtendedBlockAverageMap_fin_two_of_mem [NeZero L] [NeZero N]
    (ω : ℝ) (c : LatticeLink (ι → ZMod N) ι) :
    ContinuousOn (fun U ↦ lieMeanExtendedBlockAverageMap (ι := ι) (n := Fin 2) ω L N U c)
      ((doubleBlockSmallSet (Fin 2) L N ω c)ᶜ ∩ intrinsicBlockAverageDomain (Fin 2) L N c) := by
  classical
  have hsub : ContinuousOn (fun U : LatticeLink (ι → ZMod (L * N)) ι →
        Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      (⟨_, intrinsicBlockAverageGenerator_mem_selfAdjoint L N U c⟩ :
        selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
      (intrinsicBlockAverageDomain (Fin 2) L N c) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact continuousOn_intrinsicBlockAverageGenerator_fin_two (L := L) c
  have hG : ContinuousOn (fun U : LatticeLink (ι → ZMod (L * N)) ι →
        Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      Matrix.specialUnitaryGroup.expTracelessPart
          ⟨_, intrinsicBlockAverageGenerator_mem_selfAdjoint L N U c⟩ *
        pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
          (List.replicate L (c.dir, true)))
      (intrinsicBlockAverageDomain (Fin 2) L N c) :=
    (Matrix.specialUnitaryGroup.continuous_expTracelessPart.comp_continuousOn hsub).mul
      (continuous_pathHolonomy _ _).continuousOn
  refine (hG.mono inter_subset_right).congr fun U hU ↦ ?_
  have h₁ : U ∉ doubleBlockSmallSet (Fin 2) L N ω c := hU.1
  simp only [lieMeanExtendedBlockAverageMap, h₁, hU.2, ite_false, ite_true]

/-- **`𝓜` is continuous on `𝒩_c ∖ S_c`** (YM3 proof of I-3-55, L1149: "on the third the formula is
the path product `U[c]`"), at every rank. -/
theorem continuousOn_lieMeanExtendedBlockAverageMap_of_notMem {n : Type*} [Fintype n]
    [DecidableEq n] (ω : ℝ) (c : LatticeLink (ι → ZMod N) ι) :
    ContinuousOn (fun U ↦ lieMeanExtendedBlockAverageMap (ι := ι) (n := n) ω L N U c)
      ((doubleBlockSmallSet n L N ω c)ᶜ ∩ (intrinsicBlockAverageDomain n L N c)ᶜ) := by
  classical
  refine (continuous_pathHolonomy (G := Matrix.specialUnitaryGroup n ℂ) (e := (Pi.single · 1))
    (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))).continuousOn.congr
    fun U hU ↦ ?_
  have h₁ : U ∉ doubleBlockSmallSet n L N ω c := hU.1
  have h₂ : U ∉ intrinsicBlockAverageDomain n L N c := hU.2
  simp only [lieMeanExtendedBlockAverageMap, h₁, h₂, ite_false]

/-- **The case of `𝓜` is local**: membership in the domain of the second case reads only the links
with both end points in the two blocks of `c` (YM3 I-3-55, L1131–1132: "the applicable case
depend[s] only on `U|_{P_c}`"; with `mem_doubleBlockSmallSet_congr` for `S_c`). -/
theorem mem_intrinsicBlockAverageDomain_congr {n : Type*} [Fintype n] [DecidableEq n]
    [NeZero L] [NeZero N] {c : LatticeLink (ι → ZMod N) ι}
    {U U' : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (h : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      (torusBlockIndex L N l.site = c.site ∨
        torusBlockIndex L N l.site = c.site + Pi.single c.dir 1) →
      (torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site ∨
        torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      U l = U' l) :
    U ∈ intrinsicBlockAverageDomain n L N c ↔ U' ∈ intrinsicBlockAverageDomain n L N c := by
  have hloop (m : ι → ℤ) (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) (Γ : List (ι × Bool))
      (hΓ : Γ ∈ contourFamily m) (Γ' : List (ι × Bool)) (hΓ' : Γ' ∈ contourFamily m) :
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ') =
        pathHolonomy (Pi.single · 1) U' (torusBlockCenter L N c.site)
          (blockLoopWord L c.dir Γ Γ') :=
    pathHolonomy_congr fun l hl ↦ by
      have hr : l ∈ blockAverageReadLinks L N c :=
        Or.inr ⟨⟨m, Γ, Γ'⟩, mem_loopIndex.2 ⟨hm, hΓ, hΓ'⟩, hl⟩
      exact h l (torusBlockIndex_mem_of_mem_blockAverageReadLinks hr).1
        (torusBlockIndex_mem_of_mem_blockAverageReadLinks hr).2
  constructor
  · intro hU m hm Γ hΓ Γ' hΓ'
    rw [← hloop m hm Γ hΓ Γ' hΓ']
    exact hU m hm Γ hΓ Γ' hΓ'
  · intro hU m hm Γ hΓ Γ' hΓ'
    rw [hloop m hm Γ hΓ Γ' hΓ']
    exact hU m hm Γ hΓ Γ' hΓ'

end Cases

namespace ConstructionData

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) (N : ℕ)
  [NeZero D.L] [NeZero N]

/-- **The Borel, continuity and locality clauses of Proposition I-3-55 at `SU(2)`, `d ≤ 3`**
(YM3_main L1127–1132, proof L1142–1153): every
one-step map `𝓜 = stepMean` is Borel (W118's `measurable_stepMean`), and at every positive coarse
bond `c` the three defining sets `S_c`, `𝒱 ∖ (S_c ∪ 𝒩_c)`, `𝒩_c ∖ S_c` are Borel, `𝓜(·)(c)` is
continuous on each of them (on `S_c` by W118's
`continuousOn_lieMeanExtendedBlockAverageMap_meanThreshold_fin_two`), and its value and its case
depend only on the links with both end points in the two blocks of `c`. Not stated: the
real-analyticity on `S_c` and the gauge covariance (I-3-56). -/
theorem measurable_stepMean_and_cases (hd : Fintype.card ι ≤ 3) (i : ℕ) :
    Measurable (stepMean D N i) ∧
      ∀ c : LatticeLink (ι → ZMod (towerSize D.L N i)) ι,
        (MeasurableSet
            (doubleBlockSmallSet (Fin 2) D.L (towerSize D.L N i) (meanThreshold D.L) c) ∧
          MeasurableSet ((doubleBlockSmallSet (Fin 2) D.L (towerSize D.L N i)
            (meanThreshold D.L) c)ᶜ ∩
              intrinsicBlockAverageDomain (Fin 2) D.L (towerSize D.L N i) c) ∧
          MeasurableSet ((doubleBlockSmallSet (Fin 2) D.L (towerSize D.L N i)
            (meanThreshold D.L) c)ᶜ ∩
              (intrinsicBlockAverageDomain (Fin 2) D.L (towerSize D.L N i) c)ᶜ)) ∧
        ContinuousOn (fun U ↦ stepMean D N i U c)
          (doubleBlockSmallSet (Fin 2) D.L (towerSize D.L N i) (meanThreshold D.L) c) ∧
        ContinuousOn (fun U ↦ stepMean D N i U c)
          ((doubleBlockSmallSet (Fin 2) D.L (towerSize D.L N i) (meanThreshold D.L) c)ᶜ ∩
            intrinsicBlockAverageDomain (Fin 2) D.L (towerSize D.L N i) c) ∧
        ContinuousOn (fun U ↦ stepMean D N i U c)
          ((doubleBlockSmallSet (Fin 2) D.L (towerSize D.L N i) (meanThreshold D.L) c)ᶜ ∩
            (intrinsicBlockAverageDomain (Fin 2) D.L (towerSize D.L N i) c)ᶜ) ∧
        ∀ U U' : LatticeLink (ι → ZMod (D.L * towerSize D.L N i)) ι →
            Matrix.specialUnitaryGroup (Fin 2) ℂ,
          (∀ l : LatticeLink (ι → ZMod (D.L * towerSize D.L N i)) ι,
            (torusBlockIndex D.L (towerSize D.L N i) l.site = c.site ∨
              torusBlockIndex D.L (towerSize D.L N i) l.site = c.site + Pi.single c.dir 1) →
            (torusBlockIndex D.L (towerSize D.L N i) (l.site + Pi.single l.dir 1) = c.site ∨
              torusBlockIndex D.L (towerSize D.L N i) (l.site + Pi.single l.dir 1) =
                c.site + Pi.single c.dir 1) →
            U l = U' l) →
          stepMean D N i U c = stepMean D N i U' c ∧
            (U ∈ doubleBlockSmallSet (Fin 2) D.L (towerSize D.L N i) (meanThreshold D.L) c ↔
              U' ∈ doubleBlockSmallSet (Fin 2) D.L (towerSize D.L N i) (meanThreshold D.L) c) ∧
            (U ∈ intrinsicBlockAverageDomain (Fin 2) D.L (towerSize D.L N i) c ↔
              U' ∈ intrinsicBlockAverageDomain (Fin 2) D.L (towerSize D.L N i) c) :=
  ⟨D.measurable_stepMean N hd i, fun c ↦
    ⟨measurableSet_lieMeanCases_fin_two _ c,
      continuousOn_lieMeanExtendedBlockAverageMap_meanThreshold_fin_two hd c,
      continuousOn_lieMeanExtendedBlockAverageMap_fin_two_of_mem _ c,
      continuousOn_lieMeanExtendedBlockAverageMap_of_notMem _ c,
      fun _ _ h ↦ ⟨lieMeanExtendedBlockAverageMap_apply_congr h,
        mem_doubleBlockSmallSet_congr h, mem_intrinsicBlockAverageDomain_congr h⟩⟩⟩

/-- **The block fields `V_j = ℳ^j U` are Borel** at `SU(2)`, `d ≤ 3` (the premise `hA` of
`measurable_blockField` discharged by the Borel clause of Proposition I-3-55, W118's
`measurable_stepMean`;
YM3_main L1127–1129, II-5-46 L33925–33936). -/
theorem measurable_blockField_fin_two (K : ℕ) (hd : Fintype.card ι ≤ 3) (j : ℕ) :
    Measurable (D.blockField N K j) :=
  D.measurable_blockField N K (D.measurable_stepMean N hd) j

end ConstructionData

end LatticeGauge.LargeField
