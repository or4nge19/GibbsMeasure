/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryMeasures

/-!
# The Borel property of the one-step map at `SU(2)` and of the history tests

`YM3/YM3_main.tex` (upstream `5d883a6`), Proposition I-3-55 (L1150–1172) and Proposition II-5-46's
first clause ("The tests and weights above are Borel", L33847; proof L33925–33936).

* `measurable_intrinsicLog_specialUnitary_fin_two`: the intrinsic logarithm of `SU(2)` is Borel on
  `SU(2)` (the principal argument off `-1`, a constant at `-1`).
* `measurableSet_intrinsicBlockAverageDomain_fin_two`,
  `measurable_intrinsicBlockAverageGenerator_fin_two`: the domain `𝒱 ∖ 𝒩_c` of the second case
  (I-3-50) is Borel ("`𝒩_c` is closed") and its exponent is Borel.
* `measurable_lieMeanExtendedBlockAverageMap_fin_two_of_continuousOn`,
  `measurable_stepMean_of_continuousOn`: **reduction of I-3-55 (Borel measurability of `𝓜`) to
  its continuity on `S_c`** (the clause "it is continuous on each of the three sets defining it,
  and real-analytic on `S_c`"): the second and third cases are Borel on Borel sets, `S_c` is open.
  The continuity of the first case on `S_c` is owed (Divergences YM3-MEAN-ID: the real map
  (I-3-49) is the restriction of the holomorphic (I-3-53) on `S_c`, L1118–1120).
* `measurable_blockField`, `continuous_maxCurvature`, `isOpen_densityPass`,
  `measurableSet_testPPass`, `measurableSet_barePass`: at Borel one-step maps the block fields
  `V_j = ℳ^j U` are Borel, the passing set of the density test `χ_j(□)` is open in `𝒱_j` (the
  stable domain is open and `𝗆_{j,□}` continuous on it, L33925–33929), and the passing sets of
  `χ^P_t(□′)` and of the bare test are Borel in the bare field; `measurableSet_testQPass`: so is
  the passing set of `χ^Q_t(□′)` (open jointly in `(V_k, V_t)`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- **A map continuous on an open set pulls Borel sets back to Borel subsets of it**: the
restriction to the set is continuous, hence Borel, and the open set is Borel. -/
theorem measurableSet_inter_preimage_of_continuousOn {α γ : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace γ] [MeasurableSpace γ]
    [BorelSpace γ] {f : α → γ} {s : Set α} (hf : ContinuousOn f s) (hs : IsOpen s)
    {M : Set γ} (hM : MeasurableSet M) : MeasurableSet (s ∩ f ⁻¹' M) := by
  have h := MeasurableSet.subtype_image hs.measurableSet
    ((continuousOn_iff_continuous_domRestrict.1 hf).measurable hM)
  rwa [Set.domRestrict_eq, Set.preimage_comp, Subtype.image_preimage_coe] at h

/-- **`ZMod m` is countable**: `ℤ` at `m = 0`, `Fin m` otherwise (a Mathlib-level fact used for
the countable intersections of the history tests over the cubes and cells of a step). -/
theorem countable_zmod (m : ℕ) : Countable (ZMod m) := by
  cases m
  · exact (inferInstance : Countable ℤ)
  · exact (inferInstance : Countable (Fin _))

/-- **The holonomy of a plaquette is continuous** in the field (a product of four link variables and
their inverses). -/
theorem _root_.LatticeGauge.continuous_plaquetteHolonomy {X ι G : Type*} [Add X] [LT ι]
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (e : ι → X) (p : LatticePlaquette X ι) :
    Continuous fun U : LatticeLink X ι → G ↦ plaquetteHolonomy e U p := by
  unfold plaquetteHolonomy squareHolonomy
  fun_prop

/-! ### The intrinsic logarithm of `SU(2)` -/

/-- **The intrinsic logarithm of `SU(2)` is Borel** on `SU(2)`: it is the principal argument off
`-1` (`Matrix.intrinsicLog_eq_argSelfAdjoint_fin_two`; Borel on `U(2)`,
`Matrix.measurable_argSelfAdjoint`), and a constant at `-1`. -/
theorem measurable_intrinsicLog_specialUnitary_fin_two :
    Measurable fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      (Matrix.intrinsicLog (g : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  classical
  have hS : MeasurableSet {g : Matrix.specialUnitaryGroup (Fin 2) ℂ |
      (g : Matrix (Fin 2) (Fin 2) ℂ) = -1} :=
    (isClosed_eq continuous_subtype_val continuous_const).measurableSet
  have hA : Measurable fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      (Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g) :
        Matrix (Fin 2) (Fin 2) ℂ) :=
    measurable_subtype_coe.comp (Matrix.measurable_argSelfAdjoint.comp
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.measurable)
  have heq : (fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      (Matrix.intrinsicLog (g : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) =
      {g : Matrix.specialUnitaryGroup (Fin 2) ℂ | (g : Matrix (Fin 2) (Fin 2) ℂ) = -1}.piecewise
        (fun _ ↦ (Matrix.intrinsicLog (-1 : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
        fun g ↦ (Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
    funext g
    by_cases hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = -1
    · have hm : g ∈ {g : Matrix.specialUnitaryGroup (Fin 2) ℂ |
          (g : Matrix (Fin 2) (Fin 2) ℂ) = -1} := hg
      rw [Set.piecewise_eq_of_mem _ _ _ hm, hg]
    · have hm : g ∉ {g : Matrix.specialUnitaryGroup (Fin 2) ℂ |
          (g : Matrix (Fin 2) (Fin 2) ℂ) = -1} := hg
      rw [Set.piecewise_eq_of_notMem _ _ _ hm]
      exact congrArg Subtype.val (Matrix.intrinsicLog_eq_argSelfAdjoint_fin_two
        (u := Matrix.specialUnitaryGroup.toUnitary g) g.2 hg)
  rw [heq]
  exact Measurable.piecewise hS measurable_const hA

/-! ### The one-step map at `SU(2)` -/

section Mean

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ}

/-- **The domain of the second case of `𝓜` is Borel at `SU(2)`** (I-3-55's proof: "`𝒩_c` is
closed"): a loop of (0.4) lies in the image of the intrinsic-logarithm domain iff it is not `-1`
(`Matrix.mem_image_intrinsicLogDomain_fin_two_iff`). -/
theorem measurableSet_intrinsicBlockAverageDomain_fin_two [NeZero L] [NeZero N]
    (c : LatticeLink (ι → ZMod N) ι) :
    MeasurableSet (intrinsicBlockAverageDomain (Fin 2) L N c) := by
  have h : intrinsicBlockAverageDomain (Fin 2) L N c =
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
  rw [h]
  refine Finset.measurableSet_biInter _ fun m _ ↦ Finset.measurableSet_biInter _ fun Γ _ ↦
    Finset.measurableSet_biInter _ fun Γ' _ ↦ ?_
  exact (isClosed_eq (continuous_subtype_val.comp (continuous_pathHolonomy _ _))
    continuous_const).measurableSet.compl

/-- **The exponent of the second case of `𝓜` is Borel at `SU(2)`**: a weighted sum of intrinsic
logarithms of loop transports (`measurable_intrinsicLog_specialUnitary_fin_two`). -/
theorem measurable_intrinsicBlockAverageGenerator_fin_two [NeZero L] [NeZero N]
    (c : LatticeLink (ι → ZMod N) ι) :
    Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      intrinsicBlockAverageGenerator L N U c := by
  have h (m : ι → ℤ) (Γ Γ' : List (ι × Bool)) :
      Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
        (Matrix.intrinsicLog ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
          (blockLoopWord L c.dir Γ Γ') : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) :=
    measurable_intrinsicLog_specialUnitary_fin_two.comp (continuous_pathHolonomy _ _).measurable
  unfold intrinsicBlockAverageGenerator
  exact Finset.measurable_sum _ fun m _ ↦ Measurable.fun_const_smul (Finset.measurable_sum _
    fun Γ _ ↦ Measurable.fun_const_smul (Finset.measurable_sum _
      fun Γ' _ ↦ (h m Γ Γ').fun_const_smul _) _) _

open Classical in
/-- **Reduction of I-3-55 (Borel measurability of `𝓜`) at `SU(2)` to the continuity of `𝓜` on
`S_c`** (L1150–1153: "At a positive bond `c` it is continuous on each of the three sets defining
it"): the second and third cases are Borel on the Borel set `𝒱 ∖ (S_c ∪ 𝒩_c)`, resp. `𝒩_c ∖ S_c`,
and `S_c` is open, so a map continuous on `S_c` is Borel. The continuity on `S_c` is owed
(Divergences YM3-MEAN-ID). -/
theorem measurable_lieMeanExtendedBlockAverageMap_fin_two_of_continuousOn [NeZero L] [NeZero N]
    {ω : ℝ} (hcont : ∀ c : LatticeLink (ι → ZMod N) ι,
      ContinuousOn (fun U ↦ lieMeanExtendedBlockAverageMap ω L N U c)
        (doubleBlockSmallSet (Fin 2) L N ω c)) :
    Measurable (lieMeanExtendedBlockAverageMap (ι := ι) (n := Fin 2) ω L N) := by
  refine Measurable.of_eval fun c ↦ ?_
  have hS := (isOpen_doubleBlockSmallSet (n := Fin 2) (L := L) (N := N) ω c).measurableSet
  refine measurable_of_restrict_of_restrict_compl hS (hcont c).domRestrict.measurable ?_
  have hG : Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      if U ∈ intrinsicBlockAverageDomain (Fin 2) L N c then
        Matrix.specialUnitaryGroup.expTracelessPart
            ⟨_, intrinsicBlockAverageGenerator_mem_selfAdjoint L N U c⟩ *
          pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
            (List.replicate L (c.dir, true))
      else pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
        (List.replicate L (c.dir, true)) :=
    Measurable.ite (measurableSet_intrinsicBlockAverageDomain_fin_two c)
      ((Matrix.specialUnitaryGroup.continuous_expTracelessPart.measurable.comp
        (measurable_intrinsicBlockAverageGenerator_fin_two c).subtype_mk).mul
          (continuous_pathHolonomy _ _).measurable)
      (continuous_pathHolonomy _ _).measurable
  convert hG.comp measurable_subtype_coe using 1
  funext U
  have hU : (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ) ∉
      doubleBlockSmallSet (Fin 2) L N ω c := U.2
  simp only [Function.comp_apply, Set.domRestrict_apply, lieMeanExtendedBlockAverageMap, hU,
    ite_false]

end Mean

namespace ConstructionData

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) (N : ℕ)
  [NeZero D.L] [NeZero N]

/-- **The one-step maps `ℳ` are Borel at `SU(2)` if they are continuous on the small-field sets**
(reduction of I-3-55 at the threshold `ω_M = meanThreshold L`,
`measurable_lieMeanExtendedBlockAverageMap_fin_two_of_continuousOn`). -/
theorem measurable_stepMean_of_continuousOn
    (hcont : ∀ (i : ℕ) (c : LatticeLink (ι → ZMod (towerSize D.L N i)) ι),
      ContinuousOn (fun U ↦ stepMean D N i U c)
        (doubleBlockSmallSet (Fin 2) D.L (towerSize D.L N i) (meanThreshold D.L) c)) (i : ℕ) :
    Measurable (stepMean D N i) :=
  measurable_lieMeanExtendedBlockAverageMap_fin_two_of_continuousOn (hcont i)

end ConstructionData

/-! ### The block fields and the density tests -/

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (N K : ℕ) [NeZero D.L] [NeZero N]

omit [NeZero D.L] [NeZero N] in
/-- **The block fields are Borel at Borel one-step maps** (I-3-55 iterated): `V_j = ℳ^j U`. -/
theorem measurable_blockField (hA : ∀ i, Measurable (stepMean D N i)) (j : ℕ) :
    Measurable (D.blockField N K j) :=
  measurable_finestAverage_of_measurable hA (K - j)

/-- **The largest curvature on a region is continuous** in the field. -/
theorem continuous_maxCurvature (S : Finset (BareSite ι D.L N K)) :
    Continuous fun U : LevelField ι n D.L N K ↦ D.maxCurvature N K U S := by
  classical
  have hp (p : LatticePlaquette (BareSite ι D.L N K) ι) :
      Continuous fun U : LevelField ι n D.L N K ↦
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖₊ :=
    continuous_nnnorm.comp ((continuous_subtype_val.comp
      (continuous_plaquetteHolonomy (Pi.single · 1) p)).sub continuous_const)
  unfold maxCurvature
  exact NNReal.continuous_coe.comp (Continuous.finset_sup_apply fun p _ ↦ hp p)

/-- **The passing set of the density test is open** (L33925–33929): for `j ≥ 1` the stable domain
of `𝗆_{j,□}` is open and `𝗆_{j,□}` is continuous on it (`isOpen_setOf_isStablyDefinedAt`,
`continuousOn_setOf_isStablyDefinedAt`); for `j = 0` the bare curvature is continuous. -/
theorem isOpen_densityPass (x : ℕ → ℝ) (j : ℕ) (q : D.HistoryCube x N K j) :
    IsOpen (D.densityPass N K x j q) := by
  unfold densityPass
  split_ifs with hj
  · exact isOpen_lt ((D.continuous_maxCurvature N K _).comp
      (continuous_pi fun b ↦ continuous_apply _)) continuous_const
  · exact (continuousOn_setOf_isStablyDefinedAt _ _).isOpen_inter_preimage
      (isOpen_setOf_isStablyDefinedAt _ _) isOpen_Iio

/-- **The `P`-tests are Borel** at Borel one-step maps: `χ^P_t(□′) = χ_t(□′)` at `V_t = ℳ^t U`. -/
theorem measurableSet_testPPass (hA : ∀ i, Measurable (stepMean D N i)) (x : ℕ → ℝ) (k : ℕ)
    (q : D.HistoryCube x N K (k + 1)) : MeasurableSet (D.testPPass x N K k q) :=
  (D.isOpen_densityPass N K x (k + 1) q).measurableSet.preimage (D.measurable_blockField N K hA _)

/-- **The bare density tests are Borel** (L33611). -/
theorem measurableSet_barePass (hA : ∀ i, Measurable (stepMean D N i)) (x : ℕ → ℝ)
    (q : D.HistoryCube x N K 0) : MeasurableSet (D.barePass x N K q) :=
  (D.isOpen_densityPass N K x 0 q).measurableSet.preimage (D.measurable_blockField N K hA _)

/-- **The `Q`-tests are Borel** at Borel one-step maps (L33925–33936): jointly in `(V_k, V_t)` the
passing set of `χ^Q_t(□′)` is open (the stable domain of `V^bg_{k,□′}` is open and the background
continuous on it; the bond condition is a finite intersection of strict inequalities), and
`U ↦ (V_k, V_t)` is Borel (`measurable_blockField`). -/
theorem measurableSet_testQPass (hA : ∀ i, Measurable (stepMean D N i)) (x : ℕ → ℝ) (k : ℕ)
    (q : D.HistoryCube x N K (k + 1)) : MeasurableSet (D.testQPass x N K k q) := by
  set St := {V | IsStablyDefinedAt {V | D.testBackgroundDefined x N K k q V}
    (D.testBackground x N K k q) V}
  have hSt : IsOpen St := isOpen_setOf_isStablyDefinedAt _ _
  have hbg : ContinuousOn (D.testBackground x N K k q) St :=
    continuousOn_setOf_isStablyDefinedAt _ _
  set T := starLinks D.L N K k
    (D.levelSitesOf N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 2 q))
  set c := 2 * fluctuationThreshold D.A₀ D.A₁ D.p₀ (Real.sqrt (x k))⁻¹
  set g : LevelField ι n D.L N (K - k) × LevelField ι n D.L N (K - (k + 1)) →
      LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ := fun p b ↦
    ‖((p.1 b * (D.testBackground x N K k q p.2 b)⁻¹ : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖
  have hg : ContinuousOn g (Set.univ ×ˢ St) := by
    refine continuousOn_pi.2 fun b ↦ ?_
    have h2 : ContinuousOn (fun p : LevelField ι n D.L N (K - k) ×
        LevelField ι n D.L N (K - (k + 1)) ↦ D.testBackground x N K k q p.2 b)
          (Set.univ ×ˢ St) :=
      (continuous_apply b).comp_continuousOn (hbg.comp continuousOn_snd fun p hp ↦ hp.2)
    exact continuous_norm.comp_continuousOn ((continuous_subtype_val.comp_continuousOn
      (((continuous_apply b).comp continuous_fst).continuousOn.mul h2.inv)).sub
        continuousOn_const)
  have hO : IsOpen ((Set.univ ×ˢ St) ∩ g ⁻¹' {f | ∀ b ∈ T, f b < c}) :=
    hg.isOpen_inter_preimage (isOpen_univ.prod hSt) (by
      have : {f : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ | ∀ b ∈ T, f b < c} =
          ⋂ b ∈ T, (fun f ↦ f b) ⁻¹' Set.Iio c := by
        ext f
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq]
      rw [this]
      exact (Set.toFinite T).isOpen_biInter fun b _ ↦ isOpen_Iio.preimage (continuous_apply b))
  have hΦ : Measurable fun U : LevelField ι n D.L N K ↦
      (D.blockField N K k U, D.blockField N K (k + 1) U) :=
    (D.measurable_blockField N K hA k).prodMk (D.measurable_blockField N K hA (k + 1))
  convert hO.measurableSet.preimage hΦ using 1
  ext U
  simp only [testQPass, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
    Set.mem_univ, true_and]
  rfl

/-- **The actual datum is Borel** at Borel one-step maps: each entry is a block-field value
`ℳ^i U(b)` (`measurable_finestAverage_of_measurable`). -/
theorem measurable_actualDatum (hA : ∀ i, Measurable (stepMean D N i))
    (Ω : ℕ → Finset (BareSite ι D.L N K)) : Measurable (D.actualDatum N K Ω) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun b ↦
    (measurable_pi_apply b.1).comp (measurable_finestAverage_of_measurable hA (i : ℕ))

/-- **The bond tests are Borel** at Borel one-step maps (L33925–33936: the stable restriction of the
background is continuous, "multiplication and inversion are continuous", the logarithm is Borel):
jointly in `(V_k, datum)` the passing set of `1{|𝒜_k(b)| < δ}` is the part of the open stable
domain of `V_k^{bg◇}` where the relative bond, continuous there, lies in the Borel set
`{u ≠ -1, |arg u| < δ}` (`Matrix.measurable_argSelfAdjoint`); `U ↦ (V_k, datum)` is Borel. This
covers `χ_b` (`δ_k`), `χ_b^0` (`δ_k^♭`) and the bonds of `lo(c)` (`θ_c δ_k`). -/
theorem measurableSet_bondPass (hA : ∀ i, Measurable (stepMean D N i)) (x : ℕ → ℝ)
    (h : D.HistoryRecord x N K) (k : ℕ) (b : D.HistoryBond N K k) (δ : ℝ) :
    MeasurableSet (D.bondPass x N K h k b δ) := by
  set St := {V | IsStablyDefinedAt {V | D.collaredBackgroundDefined x N K k
    (D.collaredDomains x N K h k) (D.historyDomain x N K h k) V}
    (D.collaredBackground x N K k (D.collaredDomains x N K h k) (D.historyDomain x N K h k)) V}
  have hSt : IsOpen St := isOpen_setOf_isStablyDefinedAt _ _
  have hbg : ContinuousOn (D.collaredBackground x N K k (D.collaredDomains x N K h k)
      (D.historyDomain x N K h k)) St :=
    continuousOn_setOf_isStablyDefinedAt _ _
  set g : LevelField ι n D.L N (K - k) × ((i : Fin (K + 1)) →
      ↥(reducedRows D.L N K (D.collaredDomains x N K h k) i) → Matrix.specialUnitaryGroup n ℂ) →
      Matrix.specialUnitaryGroup n ℂ := fun p ↦ p.1 b * (D.collaredBackground x N K k
        (D.collaredDomains x N K h k) (D.historyDomain x N K h k) p.2 b)⁻¹
  have hg : ContinuousOn g (Set.univ ×ˢ St) := by
    have h2 : ContinuousOn (fun p : LevelField ι n D.L N (K - k) × ((i : Fin (K + 1)) →
        ↥(reducedRows D.L N K (D.collaredDomains x N K h k) i) →
          Matrix.specialUnitaryGroup n ℂ) ↦ D.collaredBackground x N K k
            (D.collaredDomains x N K h k) (D.historyDomain x N K h k) p.2 b)
          (Set.univ ×ˢ St) :=
      (continuous_apply b).comp_continuousOn (hbg.comp continuousOn_snd fun p hp ↦ hp.2)
    exact ((continuous_apply b).comp continuous_fst).continuousOn.mul h2.inv
  set M : Set (Matrix.specialUnitaryGroup n ℂ) := {u | (u : Matrix n n ℂ) = -1}ᶜ ∩
    {u | ‖((Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary u) :
      selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ < δ}
  have harg : Measurable fun u : Matrix.specialUnitaryGroup n ℂ ↦
      ‖((Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary u) :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ :=
    continuous_norm.measurable.comp (measurable_subtype_coe.comp
      (Matrix.measurable_argSelfAdjoint.comp
        Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.measurable))
  have hM : MeasurableSet M :=
    (isClosed_eq continuous_subtype_val continuous_const).measurableSet.compl.inter
      (measurableSet_lt harg measurable_const)
  have hO := measurableSet_inter_preimage_of_continuousOn hg (isOpen_univ.prod hSt) hM
  have hΦ : Measurable fun U : LevelField ι n D.L N K ↦
      (D.blockField N K k U, D.actualDatum N K (D.collaredDomains x N K h k) U) :=
    (D.measurable_blockField N K hA k).prodMk (D.measurable_actualDatum N K hA _)
  convert hO.preimage hΦ using 1
  ext U
  simp only [bondPass, fluctuationDefined, Set.mem_ofPred_eq, Set.mem_preimage,
    Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, and_assoc]
  rfl

/-- **The rim tests `lo(c)` are Borel** at Borel one-step maps (L33933–33935): a finite
intersection of bond tests. -/
theorem measurableSet_rimPass (hA : ∀ i, Measurable (stepMean D N i)) (x : ℕ → ℝ)
    (h : D.HistoryRecord x N K) (k : ℕ) (c : D.HistoryCell x N K (k + 1)) :
    MeasurableSet (D.rimPass x N K h k c) :=
  MeasurableSet.biInter (Set.to_countable _) fun b _ ↦ D.measurableSet_bondPass N K hA x h k b _

/-- **The bond-cube tests `χ^{(k)}(□′)` are Borel** at Borel one-step maps (L33933–33935). -/
theorem measurableSet_cubeBondPass (hA : ∀ i, Measurable (stepMean D N i)) (x : ℕ → ℝ)
    (h : D.HistoryRecord x N K) (k : ℕ) (q : D.HistoryCube x N K (k + 1)) :
    MeasurableSet (D.cubeBondPass x N K h k q) :=
  MeasurableSet.biInter (Set.to_countable _) fun b _ ↦ D.measurableSet_bondPass N K hA x h k b _

end ConstructionData

/-! ### The unique group means (lem:unique-group-mean) -/

section GroupMean

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- **The compact sets `K_q`** of lem:unique-group-mean (YM3_main.tex L1708–1714), indexed from
`q + 2 ≥ 2`: the pairs `(𝐕, V)` with `max_i |V_i V⁻¹ - 1| ≤ 1 - (q + 2)⁻¹` and
`∑_i log(V_i V⁻¹) = 0`; every group mean lies in one of them. -/
def groupMeanSet (q : ℕ) :
    Set ((κ → Matrix.specialUnitaryGroup n ℂ) × Matrix.specialUnitaryGroup n ℂ) :=
  {p | (∀ i, ‖((p.1 i * p.2⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      1 - ((q : ℝ) + 2)⁻¹) ∧
    ∑ i, NormedSpace.seriesLog ℂ ((p.1 i * p.2⁻¹ : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) = 0}

theorem inv_nat_add_two_pos (q : ℕ) : (0 : ℝ) < ((q : ℝ) + 2)⁻¹ := by positivity

/-- **The sets `K_q` are compact** (L1714–1715: "the logarithms are continuous on the indicated
closed subdomain of their open domain"). -/
theorem isCompact_groupMeanSet (q : ℕ) : IsCompact (groupMeanSet (n := n) (κ := κ) q) := by
  set r : ℝ := 1 - ((q : ℝ) + 2)⁻¹
  have hr : r < 1 := sub_lt_self 1 (inv_nat_add_two_pos q)
  have hrel (i : κ) : Continuous fun p : (κ → Matrix.specialUnitaryGroup n ℂ) ×
      Matrix.specialUnitaryGroup n ℂ ↦
      ((p.1 i * p.2⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) :=
    continuous_subtype_val.comp (((continuous_apply i).comp continuous_fst).mul
      continuous_snd.inv)
  set A := {p : (κ → Matrix.specialUnitaryGroup n ℂ) × Matrix.specialUnitaryGroup n ℂ |
    ∀ i, ‖((p.1 i * p.2⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ r}
  have hA : IsClosed A := by
    simp only [A, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le
      (continuous_norm.comp ((hrel i).sub continuous_const)) continuous_const
  have hg : ContinuousOn (fun p : (κ → Matrix.specialUnitaryGroup n ℂ) ×
      Matrix.specialUnitaryGroup n ℂ ↦ ∑ i, NormedSpace.seriesLog ℂ
        ((p.1 i * p.2⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)) A :=
    continuousOn_finsetSum _ fun i _ ↦
      (NormedSpace.analyticOnNhd_seriesLog ℂ).continuousOn.comp (hrel i).continuousOn
        fun p hp ↦ by
          rw [Metric.mem_ball, dist_eq_norm]
          exact (hp i).trans_lt hr
  exact (hg.preimage_isClosed_of_isClosed hA isClosed_singleton).isCompact

/-- `(q + 2)⁻¹` is antitone. -/
theorem inv_nat_add_two_le {q q' : ℕ} (h : q ≤ q') :
    ((q' : ℝ) + 2)⁻¹ ≤ ((q : ℝ) + 2)⁻¹ :=
  inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2)

/-- Every positive real exceeds some `(q + 2)⁻¹`. -/
theorem exists_inv_nat_add_two_le {δ : ℝ} (hδ : 0 < δ) : ∃ q : ℕ, ((q : ℝ) + 2)⁻¹ ≤ δ := by
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
  refine ⟨q, le_trans ?_ hq.le⟩
  rw [one_div]
  exact inv_anti₀ (by positivity) (by linarith)

/-- **Every group mean lies in some `K_q`** (L1716: "Every admissible mean belongs to one of these
sets"), and every member of `K_q` is a group mean. -/
theorem isGroupMean_iff_exists_mem_groupMeanSet (V : κ → Matrix.specialUnitaryGroup n ℂ)
    (W : Matrix.specialUnitaryGroup n ℂ) :
    IsGroupMean V W ↔ ∃ q, (V, W) ∈ groupMeanSet q := by
  constructor
  · rintro ⟨h1, h2⟩
    have hq (i : κ) : ∃ q : ℕ, ((q : ℝ) + 2)⁻¹ ≤
        1 - ‖((V i * W⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ :=
      exists_inv_nat_add_two_le (sub_pos.2 (h1 i))
    choose q hq using hq
    refine ⟨∑ i, q i, fun i ↦ ?_, h2⟩
    have := (inv_nat_add_two_le (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (q j))
      (Finset.mem_univ i))).trans (hq i)
    linarith
  · rintro ⟨q, h1, h2⟩
    exact ⟨fun i ↦ (h1 i).trans_lt (sub_lt_self 1 (inv_nat_add_two_pos q)), h2⟩

/-- **The families with exactly one group mean are Borel** (YM3_main.tex lem:unique-group-mean,
L1699–1702, proof L1708–1726): the families with a mean are `⋃_q pr K_q`, those with two distinct
means `⋃_q pr K′_q`, `K′_q` the triples `(𝐕, V, V′)` with `(𝐕, V), (𝐕, V′) ∈ K_q` and
`|V - V′| ≥ (q + 2)⁻¹`; projections of compact sets are compact, hence closed. -/
theorem measurableSet_hasUniqueGroupMean :
    MeasurableSet {V : κ → Matrix.specialUnitaryGroup n ℂ | HasUniqueGroupMean V} := by
  set K' : ℕ → Set ((κ → Matrix.specialUnitaryGroup n ℂ) × Matrix.specialUnitaryGroup n ℂ ×
      Matrix.specialUnitaryGroup n ℂ) := fun q ↦
    {t | (t.1, t.2.1) ∈ groupMeanSet q ∧ (t.1, t.2.2) ∈ groupMeanSet q ∧
      ((q : ℝ) + 2)⁻¹ ≤ ‖(t.2.1 : Matrix n n ℂ) - t.2.2‖}
  have hK' (q : ℕ) : IsCompact (K' q) := by
    have hn : Continuous fun t : (κ → Matrix.specialUnitaryGroup n ℂ) ×
        Matrix.specialUnitaryGroup n ℂ × Matrix.specialUnitaryGroup n ℂ ↦
        ‖(t.2.1 : Matrix n n ℂ) - t.2.2‖ :=
      continuous_norm.comp ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd)).sub
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
    have e : K' q = (fun t ↦ (t.1, t.2.1)) ⁻¹' groupMeanSet q ∩
        ((fun t ↦ (t.1, t.2.2)) ⁻¹' groupMeanSet q ∩
          {t | ((q : ℝ) + 2)⁻¹ ≤ ‖(t.2.1 : Matrix n n ℂ) - t.2.2‖}) := rfl
    rw [e]
    exact IsClosed.isCompact (((isCompact_groupMeanSet q).isClosed.preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
        (((isCompact_groupMeanSet q).isClosed.preimage
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).inter
            (isClosed_le continuous_const hn)))
  have heq : {V : κ → Matrix.specialUnitaryGroup n ℂ | HasUniqueGroupMean V} =
      (⋃ q, Prod.fst '' groupMeanSet q) \ ⋃ q, (fun t ↦ t.1) '' K' q := by
    ext V
    simp only [HasUniqueGroupMean, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion,
      Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, K']
    constructor
    · rintro ⟨W, hW, hu⟩
      obtain ⟨q, hq⟩ := (isGroupMean_iff_exists_mem_groupMeanSet V W).1 hW
      refine ⟨⟨q, W, hq⟩, ?_⟩
      rintro ⟨q', W₁, W₂, h₁, h₂, h₁₂⟩
      have e₁ := hu W₁ ((isGroupMean_iff_exists_mem_groupMeanSet V W₁).2 ⟨q', h₁⟩)
      have e₂ := hu W₂ ((isGroupMean_iff_exists_mem_groupMeanSet V W₂).2 ⟨q', h₂⟩)
      rw [e₁, e₂, sub_self, norm_zero] at h₁₂
      exact absurd h₁₂ (not_le.2 (inv_nat_add_two_pos q'))
    · rintro ⟨⟨q, W, hq⟩, hno⟩
      refine ⟨W, (isGroupMean_iff_exists_mem_groupMeanSet V W).2 ⟨q, hq⟩, fun W' hW' ↦ ?_⟩
      by_contra hne
      obtain ⟨q₁, h₁⟩ := (isGroupMean_iff_exists_mem_groupMeanSet V W').1 hW'
      have hpos : 0 < ‖(W' : Matrix n n ℂ) - W‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hne (Subtype.ext h))
      obtain ⟨q₂, h₂⟩ := exists_inv_nat_add_two_le hpos
      have hmono (a b : ℕ) (hab : a ≤ b) {W₀ : Matrix.specialUnitaryGroup n ℂ}
          (h : (V, W₀) ∈ groupMeanSet a) : (V, W₀) ∈ groupMeanSet b :=
        ⟨fun i ↦ (h.1 i).trans (by linarith [inv_nat_add_two_le hab]), h.2⟩
      refine hno ⟨q + q₁ + q₂, W', W, hmono _ _ (by omega) h₁, hmono _ _ (by omega) hq, ?_⟩
      exact (inv_nat_add_two_le (by omega : q₂ ≤ q + q₁ + q₂)).trans h₂
  rw [heq]
  exact (MeasurableSet.iUnion fun q ↦ ((isCompact_groupMeanSet q).image
    continuous_fst).isClosed.measurableSet).diff
      (MeasurableSet.iUnion fun q ↦ ((hK' q).image continuous_fst).isClosed.measurableSet)

/-- **The unique group mean is Borel** (lem:unique-group-mean, L1722–1726: for closed `F`,
`Av⁻¹(F) = 𝖤_n ∩ ⋃_q pr(K_q ∩ (G^n × F))`); off `𝖤_n` it is the constant `1`. -/
theorem measurable_groupMean :
    Measurable (groupMean : (κ → Matrix.specialUnitaryGroup n ℂ) →
      Matrix.specialUnitaryGroup n ℂ) := by
  refine measurable_of_isClosed fun F hF ↦ ?_
  have heq : groupMean ⁻¹' F =
      ({V : κ → Matrix.specialUnitaryGroup n ℂ | HasUniqueGroupMean V} ∩
        ⋃ q, Prod.fst '' (groupMeanSet q ∩ Set.univ ×ˢ F)) ∪
      ({V : κ → Matrix.specialUnitaryGroup n ℂ | HasUniqueGroupMean V}ᶜ ∩
        {_V | (1 : Matrix.specialUnitaryGroup n ℂ) ∈ F}) := by
    ext V
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
      Prod.exists, exists_and_right, exists_eq_right]
    by_cases hE : HasUniqueGroupMean V
    · simp only [hE, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · intro hF'
        obtain ⟨q, hq⟩ := (isGroupMean_iff_exists_mem_groupMeanSet V _).1
          (isGroupMean_groupMean hE)
        exact ⟨q, groupMean V, hq, hF'⟩
      · rintro ⟨q, W, hq, hW⟩
        rwa [← eq_groupMean hE ((isGroupMean_iff_exists_mem_groupMeanSet V W).2 ⟨q, hq⟩)]
    · simp only [hE, false_and, not_false_eq_true, true_and, false_or, groupMean, ↓reduceDIte]
  rw [heq]
  refine (measurableSet_hasUniqueGroupMean.inter (MeasurableSet.iUnion fun q ↦
    ((isCompact_groupMeanSet q).inter_right (isClosed_univ.prod hF)).image
      continuous_fst |>.isClosed.measurableSet)).union
        (measurableSet_hasUniqueGroupMean.compl.inter (MeasurableSet.const _))

end GroupMean

section GaugeFactor

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **The gauge factor is Borel** in the field (YM3_main.tex I-3-68, L1806: "The factor is bounded
and Borel by lem:unique-group-mean"): its domain is the finite intersection of the preimages of
`𝖤_n` under the continuous contour transports, and each contour variable is `Av` of them. -/
theorem measurable_gaugeFactor (P : Finset (ι → ZMod N)) (xc ε : ℝ) :
    Measurable fun W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ ↦
      gaugeFactor L N W P xc ε := by
  classical
  have hc (x : ι → ZMod (L * N)) : Continuous fun W : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ ↦ blockContours L N W x :=
    continuous_pi fun _ ↦ continuous_pathHolonomy _ _
  have hS : MeasurableSet {W : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ |
      ∀ x ∈ noncentralSites L N P, HasUniqueGroupMean (blockContours L N W x)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_hasUniqueGroupMean.preimage (hc x).measurable
  unfold gaugeFactor
  refine Measurable.ite hS (Finset.measurable_prod _ fun x _ ↦ ?_) measurable_const
  exact ((measurable_gaugeFixing _ _).comp (measurable_subtype_coe.comp
    (measurable_groupMean.comp (hc x).measurable))).div_const _

end GaugeFactor

/-! ### The selectors, the fluctuation factors and the history indicators -/

section Events

variable {Ω T B C : Type*} [MeasurableSpace Ω]

/-- **The selector events are Borel** when the tests are (countable selection domain). -/
theorem measurableSet_selectorEvent [Countable T] {pass : T → Set Ω}
    (hp : ∀ q, MeasurableSet (pass q)) (Q P : Set T) : MeasurableSet (selectorEvent pass Q P) :=
  (MeasurableSet.biInter (Set.to_countable _) fun q _ ↦ (hp q).compl).inter
    (MeasurableSet.biInter (Set.to_countable _) fun q _ ↦ hp q)

/-- **The events of the fluctuation factors `χ^∧(Ξ)` are Borel** when the tests are (II-11-11;
L33935–33936: "`χ_b^1 = χ_b - χ_b^0` is Borel as a difference of Borel functions. Complements and
finite products of these indicators are Borel as well"). -/
theorem measurableSet_explorationEvent [Countable T] [Countable B] [Countable C]
    {passK : T → Set Ω} {pass pass0 : B → Set Ω} {passLo : C → Set Ω}
    (hK : ∀ q, MeasurableSet (passK q)) (hp : ∀ b, MeasurableSet (pass b))
    (hp0 : ∀ b, MeasurableSet (pass0 b)) (hlo : ∀ c, MeasurableSet (passLo c)) (inR : Set T)
    (U ET I : Set B) (EH Rlo : Set C) :
    MeasurableSet (explorationEvent passK inR pass pass0 passLo U ET I EH Rlo) :=
  (((((MeasurableSet.biInter (Set.to_countable _) fun q _ ↦ (hK q).compl).inter
    (MeasurableSet.biInter (Set.to_countable _) fun b _ ↦ hp b)).inter
      (MeasurableSet.biInter (Set.to_countable _) fun b _ ↦ (hp b).diff (hp0 b))).inter
        (MeasurableSet.biInter (Set.to_countable _) fun b _ ↦ hp0 b)).inter
          (MeasurableSet.biInter (Set.to_countable _) fun c _ ↦ (hlo c).compl)).inter
            (MeasurableSet.biInter (Set.to_countable _) fun c _ ↦ hlo c)

end Events

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (N K : ℕ) [NeZero D.L] [NeZero N]

/-- **The outcome indicators `𝟏_t(𝗈_t)` are Borel** at Borel one-step maps (Prop II-5-46, first
clause; L33925–33936): the `P`-, bare and `Q`-selectors and the fluctuation factor are finite
products of Borel tests and their complements. -/
theorem measurableSet_outcomeEvent (hA : ∀ i, Measurable (stepMean D N i)) (x : ℕ → ℝ)
    (h : D.HistoryRecord x N K) (k : ℕ) : MeasurableSet (D.outcomeEvent x N K h k) := by
  have := countable_zmod (cubeCount (towerSize D.L N K) (D.L * D.M₂ * D.cellLength x 0) D.L 0)
  have := countable_zmod
    (cubeCount (towerSize D.L N K) (D.L * D.M₂ * D.cellLength x (k + 1)) D.L (k + 1))
  have := countable_zmod
    (cubeCount (towerSize D.L N K) (D.M * D.cellLength x (k + 1)) D.L (k + 1))
  unfold outcomeEvent
  refine (((measurableSet_selectorEvent (D.measurableSet_testPPass N K hA x k) _ _).inter
    ?_).inter (measurableSet_selectorEvent (D.measurableSet_testQPass N K hA x k) _ _)).inter
      (measurableSet_explorationEvent (D.measurableSet_cubeBondPass N K hA x h k)
        (fun b ↦ D.measurableSet_bondPass N K hA x h k b _)
        (fun b ↦ D.measurableSet_bondPass N K hA x h k b _)
        (D.measurableSet_rimPass N K hA x h k) _ _ _ _ _ _)
  split_ifs
  · exact measurableSet_selectorEvent (D.measurableSet_barePass N K hA x) _ _
  · exact MeasurableSet.univ

/-- **The history indicators `𝟏_h` are Borel** at Borel one-step maps (II-5-14; Prop II-5-46,
first clause). -/
theorem measurableSet_historyEvent (hA : ∀ i, Measurable (stepMean D N i)) (x : ℕ → ℝ)
    (h : D.HistoryRecord x N K) (k : ℕ) : MeasurableSet (D.historyEvent x N K h k) :=
  Finset.measurableSet_biInter _ fun j _ ↦ D.measurableSet_outcomeEvent N K hA x h j

/-- **The gauge factors of the histories are Borel** at Borel one-step maps (II-5-14;
`measurable_gaugeFactor` at the block fields `V_j = ℳ^j U` read on the fine tori of the steps). -/
theorem measurable_historyGaugeFactor (hA : ∀ i, Measurable (stepMean D N i)) (x : ℕ → ℝ)
    (h : D.HistoryRecord x N K) (k : ℕ) : Measurable (D.historyGaugeFactor x N K h k) := by
  unfold historyGaugeFactor stepGaugeFactor
  refine Finset.measurable_prod _ fun j _ ↦ ?_
  exact (measurable_gaugeFactor _ _ _).comp ((Measurable.of_eval fun _ ↦ measurable_pi_apply _).comp
    (D.measurable_blockField N K hA j))

/-- **The history weights `𝔴_h = 𝟏_h 𝔊_h` are Borel** at Borel one-step maps (Prop II-5-46, first
clause: "The tests and weights above are Borel"). -/
theorem measurable_historyWeight (hA : ∀ i, Measurable (stepMean D N i)) (x : ℕ → ℝ)
    (h : D.HistoryRecord x N K) (k : ℕ) : Measurable (D.historyWeight x N K h k) := by
  classical
  have h1 : Measurable ((D.historyEvent x N K h k).indicator
      (1 : LevelField ι n D.L N K → ℝ)) :=
    measurable_one.indicator (D.measurableSet_historyEvent N K hA x h k)
  exact h1.mul (D.measurable_historyGaugeFactor N K hA x h k)

/-- **The Wilson action is continuous** in the bare field (a finite sum of continuous functions of
the plaquette holonomies). -/
theorem continuous_wilsonAction : Continuous (D.wilsonAction N K) := by
  unfold wilsonAction cutoffWilsonAction normalizedWilsonEnergy
  have hU : Continuous fun U : LevelField ι n D.L N K ↦ toUnitaryLevelField U :=
    continuous_pi fun l ↦
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.comp (continuous_apply l)
  refine continuous_finsetSum _ fun p _ ↦ continuous_const.mul ?_
  exact continuous_const.sub (Complex.continuous_re.comp (continuous_const.mul
    ((continuous_subtype_val.comp ((continuous_plaquetteHolonomy _ p).comp hU)).matrix_trace)))

/-- **The density `𝔴_h e^{-βA_K}` of `τ_h` is integrable** at Borel one-step maps and positive
couplings (Prop II-5-46: "Finite pushforwards of the resulting bounded densities"): it is Borel
(`measurable_historyWeight`), `0 ≤ 𝔴_h ≤ ∏_t 𝗓^{-(L^d - 1)#P_t″}` (`historyGaugeFactor_le`) and
`e^{-βA_K}` is continuous on the compact configuration space. -/
theorem integrable_historyWeight_mul_exp (hA : ∀ i, Measurable (stepMean D N i)) (x : ℕ → ℝ)
    (h : D.HistoryRecord x N K) (k : ℕ) (hx : ∀ j < k, 0 < x j) :
    Integrable (fun U ↦ D.historyWeight x N K h k U * Real.exp (-(x 0 * D.wilsonAction N K U)))
      (Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦ specialUnitaryHaar n) := by
  have he : Continuous fun U : LevelField ι n D.L N K ↦ Real.exp (-(x 0 * D.wilsonAction N K U)) :=
    Real.continuous_exp.comp (continuous_const.mul (D.continuous_wilsonAction N K)).neg
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn he.continuousOn
  refine Integrable.of_bound (((D.measurable_historyWeight N K hA x h k).mul
    he.measurable).aestronglyMeasurable) ((∏ j ∈ Finset.range k, (gaugeFixingNormalizer (x j)⁻¹
      (smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹) (specialUnitaryHaar n))⁻¹ ^
        ((D.L ^ Fintype.card ι - 1) * (D.gaugeSites x N K h j).card)) * C)
    (ae_of_all _ fun U ↦ ?_)
  have hw := D.historyWeight_nonneg_and_le x N K h k U
  have hG := D.historyGaugeFactor_le x N K h k hx U
  rw [norm_mul, Real.norm_of_nonneg hw.1]
  exact mul_le_mul (hw.2.trans hG) (hC U (Set.mem_univ U)) (norm_nonneg _)
    ((hw.1.trans hw.2).trans hG)

/-- **`τ_h = τ_h[e^{-βA_K}]`** (YM3_main.tex II-5-15, L33838–33844) on the Borel sets, at Borel
one-step maps and positive couplings: `historyComplexMeasure_exp_apply` with the Borel block map
(`measurable_blockField`) and the integrable density (`integrable_historyWeight_mul_exp`). The
Borel property of `ℳ` is reduced to its continuity on `S_c` (`measurable_stepMean_of_continuousOn`,
owed: Divergences YM3-MEAN-ID). -/
theorem historyComplexMeasure_exp_apply_of_measurable (hA : ∀ i, Measurable (stepMean D N i))
    (x : ℕ → ℝ) (h : D.HistoryRecord x N K) (k : ℕ) (hx : ∀ j < k, 0 < x j)
    {s : Set (LevelField ι n D.L N (K - k))} (hs : MeasurableSet s) :
    D.historyComplexMeasure x N K h k
        (fun U ↦ ((Real.exp (-(x 0 * D.wilsonAction N K U)) : ℝ) : ℂ)) s =
      ((D.historyMeasure x N K h k s).toReal : ℂ) :=
  D.historyComplexMeasure_exp_apply x N K h k (D.measurable_blockField N K hA k)
    (D.integrable_historyWeight_mul_exp N K hA x h k hx) hs

end ConstructionData

end LatticeGauge.LargeField
