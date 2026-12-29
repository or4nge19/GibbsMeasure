/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMeanThreshold
public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryBorel

/-!
# Continuity of the Lie-mean `𝓜` on `S_c`; I-3-55 for `SU(2)` at `ω_M`

`YM3/YM3_main.tex` @5d883a6, Lemma I-3-55 (L1150–1153): "At a positive bond `c` it [`𝓜(U)(c)`]
is continuous on each of the three sets defining it", the first case being the symmetrised
average (I-3-49) on `S_c`. The Lie-mean `𝓜` (`lieMeanExtendedBlockAverageMap`) is branch (a) on
`S_c(ω)` at a threshold of the Lie-mean predicate (`coe_lieMeanExtendedBlockAverageMap_of_mem`);
here its continuity there:

* `continuousAt_contourLieMean_of_isNondegenerate`: the averaged contour variable `𝐔(y, x)`
  (`contourLieMean`, the Lie mean in `sl(n, ℂ)` of the transports along the contours) is
  continuous in the field at every field whose family of transports has a nondegenerate
  barycenter (the mean is analytic there,
  `Matrix.exists_analyticAt_lieExpMean_sl_of_isNondegenerate`, and the transports are
  continuous);
* `continuousAt_lieMeanBlockLoop_of_mem`: the loop `𝐔(c₋, x) U([x, x']) 𝐔(x', c₊) U(-c)` on the
  means is continuous at every field of `S_c(ω)`, at a threshold of the predicate;
* `continuousAt_intrinsicLog_lieMeanBlockLoop_fin_two`: for `SU(2)` its intrinsic logarithm is
  continuous there (on `S_c(ω)` the loop is special unitary and `≠ -1`, so the intrinsic
  logarithm is the principal argument, `Matrix.intrinsicLog_eq_argSelfAdjoint_fin_two`, which is
  continuous on `‖u - 1‖ < 2`, `Unitary.continuousOn_argSelfAdjoint`);
* `continuousOn_lieMeanExtendedBlockAverageMap_fin_two`: **the first case of I-3-55 for `SU(2)`**
  at every threshold of the Lie-mean predicate — `𝓜(·)(c)` is continuous on `S_c(ω)`;
  `continuousOn_lieMeanExtendedBlockAverageMap_meanThreshold_fin_two`: at the source's
  `ω_M = 1/(200L²)` for `d ≤ 3` (`isLieMeanThreshold_meanThreshold_fin_two`);
* `ConstructionData.measurable_stepMean`: **I-3-55 (Borel measurability of `ℳ`) for `SU(2)`,
  `d ≤ 3`** — YM3-HIST's reduction `measurable_stepMean_of_continuousOn` discharged.
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

omit [Fintype ι] in
/-- **The transports of `toUnitaryField U` are those of `U`**, read in the matrices. -/
theorem coe_pathHolonomy_toUnitaryField
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (y : ι → ZMod (L * N)) (w : List (ι × Bool)) :
    ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y w : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) =
      ((pathHolonomy (Pi.single · 1) U y w : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
  rw [pathHolonomy_toUnitaryField, Matrix.specialUnitaryGroup.coe_toUnitary]

omit [Fintype ι] in
/-- **The transports along a path are continuous in the field**, read in the matrices. -/
theorem continuous_coe_pathHolonomy_toUnitaryField (y : ι → ZMod (L * N)) (w : List (ι × Bool)) :
    Continuous fun U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ ↦
      ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y w : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) := by
  have e : (fun U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ ↦
      ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y w : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ)) = fun U ↦
      ((pathHolonomy (Pi.single · 1) U y w : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) :=
    funext fun U ↦ coe_pathHolonomy_toUnitaryField U y w
  rw [e]
  exact continuous_subtype_val.comp (continuous_pathHolonomy _ _)

/-- **The averaged contour variable is continuous where its family is nondegenerate** (YM3
I-3-37, L1055–1061: "Composition with the mean of I-3-28 therefore gives a holomorphic extension
of each contour mean"): at a field `U₀` whose transports along the contours of `contourFamily m`
from `y` have a nondegenerate barycenter in `sl(n, ℂ)`, `U ↦ 𝐔(y, x) = contourLieMean … U y m` is
continuous (the Lie mean is analytic near a nondegenerate family and is the mean of every
determinant-one family there, `Matrix.exists_analyticAt_lieExpMean_sl_of_isNondegenerate`). -/
theorem continuousAt_contourLieMean_of_isNondegenerate (y : ι → ZMod (L * N)) (m : ι → ℤ)
    {U₀ : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (h : ∃ (r : ℝ) (X : contourFamily m → Matrix n n ℂ) (V : Matrix n n ℂ),
      IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r
        (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U₀) y Γ :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ)) X V) :
    ContinuousAt (fun U ↦ contourLieMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
      (Pi.single · 1) (toUnitaryField U) y m) U₀ := by
  set F : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      contourFamily m → Matrix n n ℂ := fun U Γ ↦
    ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ : unitary (Matrix n n ℂ)) :
      Matrix n n ℂ) with hF
  have hFc : Continuous F :=
    continuous_pi fun Γ ↦ continuous_coe_pathHolonomy_toUnitaryField y Γ
  obtain ⟨ψ, -, hev⟩ := Matrix.exists_analyticAt_lieExpMean_sl_of_isNondegenerate h
  have hev' : ∀ᶠ U in 𝓝 U₀, AnalyticAt ℂ ψ (F U) ∧
      lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (F U) = ψ (F U) := by
    filter_upwards [hFc.continuousAt.eventually hev] with U hU
    exact ⟨hU.1, (hU.2 fun Γ ↦ (Matrix.mem_specialUnitaryGroup_iff.1
      (coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _)).2).2⟩
  have hψ : ContinuousAt (fun U ↦ ψ (F U)) U₀ :=
    hev'.self_of_nhds.1.continuousAt.comp hFc.continuousAt
  refine hψ.congr ?_
  filter_upwards [hev'] with U hU
  exact hU.2.symm

/-- **The loop on the means is continuous on `S_c(ω)`** at a threshold of the Lie-mean
predicate: both contour means are continuous (`continuousAt_contourLieMean_of_isNondegenerate`)
and the two straight transports are continuous. -/
theorem continuousAt_lieMeanBlockLoop_of_mem [NeZero N] {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω)
    (c : LatticeLink (ι → ZMod N) ι)
    {U₀ : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU₀ : U₀ ∈ doubleBlockSmallSet n L N ω c) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    ContinuousAt (fun U ↦ lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
      (Pi.single · 1) L (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m) U₀ := by
  obtain ⟨h₁, h₂, -⟩ := hT.2 N c U₀ hU₀ m hm
  have hA := continuousAt_contourLieMean_of_isNondegenerate (torusBlockCenter L N c.site) m h₁
  have hC := continuousAt_contourLieMean_of_isNondegenerate
    (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
      L • (Pi.single c.dir 1 : ι → ZMod (L * N))) (-m) h₂
  have hB := (continuous_coe_pathHolonomy_toUnitaryField (n := n)
    (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)))
    (List.replicate L (c.dir, true))).continuousAt (x := U₀)
  have hD : ContinuousAt (fun U : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ ↦
      (((pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L N c.site)
        (List.replicate L (c.dir, true)))⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) U₀ := by
    have e : (fun U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ ↦
        (((pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L N c.site)
          (List.replicate L (c.dir, true)))⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) =
        fun U ↦ star ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L N c.site) (List.replicate L (c.dir, true)) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) := rfl
    rw [e]
    exact (continuous_star.comp (continuous_coe_pathHolonomy_toUnitaryField _ _)).continuousAt
  unfold lieMeanBlockLoop
  exact ((hA.mul hB).mul hC).mul hD

/-- **For `SU(2)` the intrinsic logarithm of the loop on the means is continuous on `S_c(ω)`**
at a threshold of the Lie-mean predicate: there the loop is special unitary and `≠ -1` (it is
`exp (i Y)` with `Y` in the intrinsic-logarithm domain), so its intrinsic logarithm is the
principal argument (`Matrix.intrinsicLog_eq_argSelfAdjoint_fin_two`), continuous on
`‖u - 1‖ < 2` (`Unitary.continuousOn_argSelfAdjoint`). -/
theorem continuousAt_intrinsicLog_lieMeanBlockLoop_fin_two [NeZero L] [NeZero N] {ω : ℝ}
    (hT : IsLieMeanThreshold ι (Fin 2) L ω) (c : LatticeLink (ι → ZMod N) ι)
    {U₀ : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hU₀ : U₀ ∈ doubleBlockSmallSet (Fin 2) L N ω c) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    ContinuousAt (fun U ↦ Matrix.intrinsicLog (lieMeanBlockLoop
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule (Pi.single · 1) L (toUnitaryField U)
        (torusBlockCenter L N c.site) c.dir m)) U₀ := by
  classical
  set loop : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      Matrix (Fin 2) (Fin 2) ℂ := fun U ↦ lieMeanBlockLoop
    (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule (Pi.single · 1) L (toUnitaryField U)
      (torusBlockCenter L N c.site) c.dir m with hloop
  have hloopc : ContinuousAt loop U₀ := continuousAt_lieMeanBlockLoop_of_mem hT c hU₀ hm
  have hS := isOpen_doubleBlockSmallSet (n := Fin 2) (L := L) (N := N) ω c
  have hmem : ∀ U ∈ doubleBlockSmallSet (Fin 2) L N ω c,
      loop U ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧
        loop U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧ loop U ≠ -1 := by
    intro U hU
    have himg := (hT.2 N c U hU m hm).2.2
    have himg' := himg
    obtain ⟨Y, -, hYU⟩ := himg'
    change exp (Complex.I • (Y : Matrix (Fin 2) (Fin 2) ℂ)) = loop U at hYU
    have hu : loop U ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
      have h := (selfAdjoint.expUnitary Y).2
      rw [selfAdjoint.expUnitary_coe, hYU] at h
      exact h
    have h2 := (Matrix.mem_image_intrinsicLogDomain_fin_two_iff (u := ⟨loop U, hu⟩)).1 himg
    exact ⟨hu, h2.1, h2.2⟩
  set g : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ) := fun U ↦
    if h : loop U ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) then ⟨loop U, h⟩ else 1 with hg
  have hgS : ∀ U (hU : U ∈ doubleBlockSmallSet (Fin 2) L N ω c), g U = ⟨loop U, (hmem U hU).1⟩ :=
    fun U hU ↦ dite_eq_left_of_eq_true (eq_true (hmem U hU).1)
  have hgc : ContinuousAt g U₀ := by
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hloopc.congr ?_)
    filter_upwards [hS.mem_nhds hU₀] with U hU
    simp only [Function.comp_apply, hgS U hU]
  have hball : g U₀ ∈ Metric.ball (1 : unitary (Matrix (Fin 2) (Fin 2) ℂ)) 2 := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, hgS U₀ hU₀]
    exact Matrix.specialUnitaryGroup.norm_sub_one_lt_two_fin_two (u := ⟨loop U₀, (hmem U₀ hU₀).1⟩)
      (hmem U₀ hU₀).2.1 (hmem U₀ hU₀).2.2
  have hargc : ContinuousAt (Unitary.argSelfAdjoint :
      unitary (Matrix (Fin 2) (Fin 2) ℂ) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (g U₀) :=
    Unitary.continuousOn_argSelfAdjoint.continuousAt (Metric.isOpen_ball.mem_nhds hball)
  refine (hargc.comp hgc).congr ?_
  filter_upwards [hS.mem_nhds hU₀] with U hU
  rw [Function.comp_apply, hgS U hU]
  exact (Matrix.intrinsicLog_eq_argSelfAdjoint_fin_two (u := ⟨loop U, (hmem U hU).1⟩)
    (hmem U hU).2.1 (hmem U hU).2.2).symm

/-- **The first case of Lemma I-3-55 for `SU(2)`** (YM3 L1150–1153: `𝓜(U)(c)` "is continuous on
each of the three sets defining it") at every threshold of the Lie-mean predicate: the Lie-mean
`𝓜` on `c` is continuous on `S_c(ω)` — there it is branch (a),
`exp (i ∑ₘ L^{-d} log_G loop_m) U(c)` with continuous logarithms
(`continuousAt_intrinsicLog_lieMeanBlockLoop_fin_two`). -/
theorem continuousOn_lieMeanExtendedBlockAverageMap_fin_two [NeZero L] [NeZero N] {ω : ℝ}
    (hT : IsLieMeanThreshold ι (Fin 2) L ω) (c : LatticeLink (ι → ZMod N) ι) :
    ContinuousOn (fun U ↦ lieMeanExtendedBlockAverageMap ω L N U c)
      (doubleBlockSmallSet (Fin 2) L N ω c) := by
  classical
  have hS := isOpen_doubleBlockSmallSet (n := Fin 2) (L := L) (N := N) ω c
  rw [hS.continuousOn_iff]
  intro U₀ hU₀
  have hev : (fun U ↦ Matrix.specialUnitaryGroup.expTracelessPart
      ⟨_, lieMeanBlockGenerator_mem_selfAdjoint L N U c⟩ *
        pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
          (List.replicate L (c.dir, true))) =ᶠ[𝓝 U₀]
      fun U ↦ lieMeanExtendedBlockAverageMap ω L N U c := by
    filter_upwards [hS.mem_nhds hU₀] with U hU
    simp only [lieMeanExtendedBlockAverageMap, hU, ↓reduceIte]
  refine ContinuousAt.congr ?_ hev
  refine ContinuousAt.mul ?_ (continuous_pathHolonomy _ _).continuousAt
  refine Matrix.specialUnitaryGroup.continuous_expTracelessPart.continuousAt.comp ?_
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
  change ContinuousAt (fun U ↦ lieMeanBlockGenerator L N U c) U₀
  unfold lieMeanBlockGenerator
  refine tendsto_finsetSum (blockOffsets L) fun m hm ↦ ?_
  exact (continuous_subtype_val.continuousAt.comp
    (continuousAt_intrinsicLog_lieMeanBlockLoop_fin_two hT c hU₀ hm)).const_smul
      (((L : ℝ) ^ Fintype.card ι)⁻¹ : ℝ)

/-- **The first case of I-3-55 at the source's threshold `ω_M = 1/(200L²)`** for `SU(2)`, `d ≤ 3`
(`isLieMeanThreshold_meanThreshold_fin_two`). -/
theorem continuousOn_lieMeanExtendedBlockAverageMap_meanThreshold_fin_two [NeZero L] [NeZero N]
    (hd : Fintype.card ι ≤ 3) (c : LatticeLink (ι → ZMod N) ι) :
    ContinuousOn (fun U ↦ lieMeanExtendedBlockAverageMap (LargeField.meanThreshold L) L N U c)
      (doubleBlockSmallSet (Fin 2) L N (LargeField.meanThreshold L) c) :=
  continuousOn_lieMeanExtendedBlockAverageMap_fin_two
    (isLieMeanThreshold_meanThreshold_fin_two hd) c

namespace LargeField.ConstructionData

/-- **Lemma I-3-55 for `SU(2)`, `d ≤ 3`: the one-step maps `ℳ` are Borel** — the reduction
`measurable_stepMean_of_continuousOn` (YM3-HIST) discharged by the continuity of `𝓜` on `S_c` at
`ω_M` (`continuousOn_lieMeanExtendedBlockAverageMap_meanThreshold_fin_two`). -/
theorem measurable_stepMean (D : ConstructionData ι (Fin 2)) (N : ℕ) [NeZero D.L] [NeZero N]
    (hd : Fintype.card ι ≤ 3) (i : ℕ) : Measurable (stepMean D N i) :=
  measurable_stepMean_of_continuousOn D N
    (fun _ c ↦ continuousOn_lieMeanExtendedBlockAverageMap_meanThreshold_fin_two hd c) i

end LargeField.ConstructionData

end LatticeGauge
