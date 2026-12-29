/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassCurvature
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLieMean
public import GibbsMeasure.Model.LatticeGauge.LargeField.AnalyticCoreTrivial
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMeanThreshold
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricConstraint
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog.LocalLog
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMeanMatrix

/-!
# The Lie-mean `𝓜` is a member of `IsBlockAverage`

[CA]'s Lie-mean `𝓜` (`lieMeanExtendedBlockAverageMap ω L`, a reading of CMP 109 §0: the
symmetrised average (0.12) on the inner Lie mean (0.10) in `sl(n, ℂ)`, intrinsic logarithms, on
the small-field set `S_c(ω)`) is a member of `IsBlockAverage` at `M₀ = 3`, at every threshold of
the Lie-mean predicate (`IsLieMeanThreshold`), every rank `n`, every dimension and every `L ≥ 1`.
Thresholds exist at every rank `n ≥ 1` (`isLieMeanThreshold_of_lt`,
`eventually_isLieMeanThreshold`, `LieMeanNondegenerate`).
The four structural fields were proved before (`lieMeanExtendedBlockAverageMap_one`,
`lieMeanExtendedBlockAverageMap_gaugeTransform`, `lieMeanExtendedBlockAverageMap_apply_congr`,
`lieMeanExtendedBlockAverageMap_pattern`); the field `analytic` is proved here with
`G = barycentricCoarseLogC r` (the analytic constraint of (0.12) with averaged contour
variables, at one small radius `r`):

* `eventually_lieExpMean_sl_pathHolonomy_expField_eq` (near end): near the flat field the Lie mean
  in `sl(n, ℂ)` of the transports of `exp (i Z)` along the contours of `contourFamily q` from `y` is
  the barycenter `contourBarycenterC r Z y q` (it exists near `1`, `exists_isExpBarycenter`, and is
  the mean, `Matrix.eventually_lieExpMean_sl_eq`);
* `eventually_lieExpMean_sl_star_pathHolonomy_expField_eq` (far end, CMP 109 (0.5)): for
  Hermitian `Z` the Lie mean of the adjoint (inverse) transports is the inverse of that barycenter
  (`eventually_isExpBarycenter_star`, `eventually_contourBarycenterC_star_uniform`);
* `eventually_lieMeanBlockLoop_unitaryField_eq`: the loop of (0.12) on the means is the loop
  `barycentricBlockLoopC` of the analytic constraint (`contourLieMean_neg` for the reversed
  contours);
* `eventually_coe_lieMeanExtendedBlockAverageMap_specialUnitaryField` (**the assembly**): near
  the flat field, `𝓜 (exp (i Z)) = exp (i barycentricCoarseLogC r Z)` on every coarse link, for
  every small `r` (`S_c(ω)` contains a neighbourhood of `1`; there `𝓜` is branch (a); near `1` the
  intrinsic logarithm of `SU(n)` is the local logarithm,
  `Matrix.eventually_I_smul_intrinsicLog_eq_localLog`);
* `isBlockAverage_lieMeanExtendedBlockAverageMap`: **the member theorem**;
* `exists_norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le`: CMP 98
  Proposition 1 (51) at `𝓜` (the instance of
  `IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le`) for `SU(2)`, `d ≤ 3`, at YM3's
  threshold `meanThreshold L` (witness of the threshold: `isLieMeanThreshold_fin_two_of_le_
  meanThreshold`): the plaquette hypothesis of YM3 (I-10-98)
  (`LargeField.norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le_sq`) and its
  printed leading constant `L²`, with an existential radius and constant (it neither implies nor
  replaces the explicit-constant statement of YM3).

Not proved here: Borel measurability of `𝓜` at general `n` (not a field of the class).
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LatticeGauge

open LargeField

section Inverse

variable {ι X A : Type*} [AddCommGroup X] [CStarAlgebra A]

/-- The inverse transports of the unitary field `exp (i Z)` are those of `expField Z`. -/
theorem coe_pathHolonomy_unitaryField_inv (e : ι → X) (Z : LatticeLink X ι → A)
    (hZ : fieldStar Z = Z) (x : X) (w : List (ι × Bool)) :
    (((pathHolonomy e (unitaryField Z hZ) x w)⁻¹ : unitary A) : A) =
      (((pathHolonomy e (expField Z) x w)⁻¹ : Aˣ) : A) := by
  rw [← toUnits_comp_unitaryField Z hZ, ← map_pathHolonomy, ← map_inv, Unitary.val_toUnits_apply]

end Inverse

section Contour

variable {ι n X : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  [AddCommGroup X] [Finite X] (e : ι → X)

/-- **The near end of (0.12) at `𝓜`**: for every small radius `r`, near the flat field, the Lie
mean in `sl(n, ℂ)` of the transports of a traceless field `exp (i Z)` along the contours of
`contourFamily q` from `y` is the averaged contour variable `contourBarycenterC r Z y q`. -/
theorem eventually_lieExpMean_sl_pathHolonomy_expField_eq (q : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y : X, ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink X ι) →
      lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
        (fun Γ : contourFamily q ↦ ((pathHolonomy e (expField Z) y Γ : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ)) = contourBarycenterC e r Z y q := by
  filter_upwards [Matrix.eventually_lieExpMean_sl_eq (n := n) (ι := contourFamily q),
    self_mem_nhdsWithin] with r hsl hr y
  obtain ⟨δ, hδ, hex⟩ := exists_isExpBarycenter ℂ (A := Matrix n n ℂ) (ι := contourFamily q) hr
  filter_upwards [(Filter.eventually_all_finset (contourFamily q)).2 fun Γ _ ↦
    (tendsto_pathHolonomy_expField_zero e y Γ).eventually
      (Metric.ball_mem_nhds (1 : Matrix n n ℂ) hδ)] with Z hZ htr
  have hb := isExpBarycenter_expBarycenter ((hex (fun Γ : contourFamily q ↦
    ((pathHolonomy e (expField Z) y Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) 1 fun Γ ↦ by
      simpa [dist_eq_norm] using hZ Γ Γ.2).imp fun _ h ↦ h.2)
  exact hsl _ _ (fun Γ ↦ det_pathHolonomy_expField e htr y Γ) hb

/-- **The far end of (0.12) at `𝓜`** (CMP 109 (0.5)): for every small radius `r`, near the flat
field, for a traceless Hermitian field `Z` the Lie mean in `sl(n, ℂ)` of the adjoint (inverse)
transports of `exp (i Z)` along the contours of `contourFamily q` from `y` is the inverse of the
averaged contour variable `contourBarycenterC r Z y q`. -/
theorem eventually_lieExpMean_sl_star_pathHolonomy_expField_eq (q : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y : X, ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → Matrix n n ℂ),
      fieldStar Z = Z → Z ∈ tracelessFields n (LatticeLink X ι) →
      lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
        (fun Γ : contourFamily q ↦ star ((pathHolonomy e (expField Z) y Γ : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ)) = Ring.inverse (contourBarycenterC e r Z y q) := by
  filter_upwards [Matrix.eventually_lieExpMean_sl_eq (n := n) (ι := contourFamily q),
    eventually_isExpBarycenter_star (A := Matrix n n ℂ) (ι := contourFamily q),
    eventually_contourBarycenterC_star_uniform (A := Matrix n n ℂ) (ι := ι) q,
    self_mem_nhdsWithin] with r hsl hst hcs hr y
  obtain ⟨δ, hδ, hex⟩ := exists_isExpBarycenter ℂ (A := Matrix n n ℂ) (ι := contourFamily q) hr
  filter_upwards [(Filter.eventually_all_finset (contourFamily q)).2 fun Γ _ ↦
    (tendsto_pathHolonomy_expField_zero e y Γ).eventually
      (Metric.ball_mem_nhds (1 : Matrix n n ℂ) hδ), hcs X e y] with Z hZ hZs hZh htr
  have hb : IsExpBarycenter r (fun Γ : contourFamily q ↦
      ((pathHolonomy e (expField Z) y Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
      (contourBarycenterC e r Z y q) :=
    isExpBarycenter_expBarycenter ((hex (fun Γ : contourFamily q ↦
      ((pathHolonomy e (expField Z) y Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) 1 fun Γ ↦ by
        simpa [dist_eq_norm] using hZ Γ Γ.2).imp fun _ h ↦ h.2)
  have hunit : ∀ Γ : contourFamily q,
      ((pathHolonomy e (expField Z) y Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
        unitary (Matrix n n ℂ) := fun Γ ↦ by
    rw [← coe_pathHolonomy_unitaryField e Z hZh]
    exact (pathHolonomy e (unitaryField Z hZh) y (Γ : List (ι × Bool))).2
  have hdet : ∀ Γ : contourFamily q,
      (star ((pathHolonomy e (expField Z) y Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)).det = 1 :=
    fun Γ ↦ by
      rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
        det_pathHolonomy_expField e htr y Γ, star_one]
  rw [hsl _ _ hdet (hst _ _ hunit hb)]
  have hZ' : (fun l ↦ star (Z l)) = Z := funext fun l ↦ by
    have := congrFun hZh l
    rwa [fieldStar_apply] at this
  have h1 := hZs.1
  rw [hZ'] at h1
  exact (congrArg star h1).trans (star_star _)

/-- **The loop of (0.12) on the means is the loop of the analytic constraint**: for every small
radius `r`, near the flat field, for a traceless Hermitian field `Z` the loop on the Lie means in
`sl(n, ℂ)` of the unitary field `exp (i Z)` (`lieMeanBlockLoop`) is `barycentricBlockLoopC r`. -/
theorem eventually_lieMeanBlockLoop_unitaryField_eq (L : ℕ) (μ : ι) (q : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y : X, ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → Matrix n n ℂ),
      ∀ hZ : fieldStar Z = Z, Z ∈ tracelessFields n (LatticeLink X ι) →
      lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule e L (unitaryField Z hZ) y μ q =
        barycentricBlockLoopC e r L Z y μ q := by
  filter_upwards [eventually_lieExpMean_sl_pathHolonomy_expField_eq (n := n) e q,
    eventually_lieExpMean_sl_star_pathHolonomy_expField_eq (n := n) e q] with r h₁ h₂ y
  filter_upwards [h₁ y, h₂ (y + L • e μ)] with Z hZ₁ hZ₂ hZ htr
  have hx : y + ∑ ν, q ν • e ν + L • e μ = y + L • e μ + ∑ ν, q ν • e ν := by abel
  have hfam : (fun Γ : contourFamily q ↦ ((pathHolonomy e (unitaryField Z hZ) y Γ :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ)) =
      fun Γ : contourFamily q ↦
        ((pathHolonomy e (expField Z) y Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) :=
    funext fun Γ ↦ coe_pathHolonomy_unitaryField e Z hZ y Γ
  have hfam' : (fun Γ : contourFamily q ↦ star ((pathHolonomy e (unitaryField Z hZ)
      (y + L • e μ) Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) =
      fun Γ : contourFamily q ↦ star ((pathHolonomy e (expField Z) (y + L • e μ) Γ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) :=
    funext fun Γ ↦ by rw [coe_pathHolonomy_unitaryField]
  rw [lieMeanBlockLoop, hx, contourLieMean_neg, contourLieMean, hfam, hfam', hZ₁ htr, hZ₂ hZ htr,
    barycentricBlockLoopC, coe_pathHolonomy_unitaryField, coe_pathHolonomy_unitaryField_inv]

end Contour

section Member

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

/-- **The assembly: near the flat field the Lie-mean `𝓜` is `exp (i barycentricCoarseLogC r)`**:
at a threshold `ω` of the Lie-mean predicate, on every torus, for every small radius `r`, for every
traceless Hermitian field `Z` near `0` and every coarse link `c`,
`𝓜 (exp (i Z)) c = exp (i barycentricCoarseLogC r Z c)`. -/
theorem eventually_coe_lieMeanExtendedBlockAverageMap_specialUnitaryField {ω : ℝ}
    (hT : IsLieMeanThreshold ι n L ω) (M : ℕ) [NeZero M] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))
        (c : LatticeLink (ι → ZMod M) ι),
        (lieMeanExtendedBlockAverageMap ω L M (specialUnitaryField Z hZ htr) c : Matrix n n ℂ) =
          exp (Complex.I • barycentricCoarseLogC L M r Z c) := by
  classical
  have hloop := Filter.eventually_all.2 fun μ : ι ↦
    (Filter.eventually_all_finset (blockOffsets (ι := ι) L)).2 fun m _ ↦
      eventually_lieMeanBlockLoop_unitaryField_eq (n := n) (Pi.single · (1 : ZMod (L * M))) L μ m
  have hlc := Filter.eventually_all.2 fun μ : ι ↦
    (Filter.eventually_all_finset (blockOffsets (ι := ι) L)).2 fun m _ ↦
      eventually_barycentricBlockLoopC (A := Matrix n n ℂ) (Pi.single · (1 : ZMod (L * M))) L μ m
  filter_upwards [hloop, hlc, eventually_exp_barycentricCoarseLogC (A := Matrix n n ℂ) (ι := ι)
    (L := L) (N := M)] with r hloop hlc hexp
  have hlog : ∀ c : LatticeLink (ι → ZMod M) ι, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ),
        barycentricBlockLoopC (Pi.single · 1) r L Z (torusBlockCenter L M c.site) c.dir m ∈
          Matrix.specialUnitaryGroup n ℂ →
        Complex.I • (Matrix.intrinsicLog (barycentricBlockLoopC (Pi.single · 1) r L Z
          (torusBlockCenter L M c.site) c.dir m) : Matrix n n ℂ) =
          localLog ℂ (Matrix n n ℂ) (barycentricBlockLoopC (Pi.single · 1) r L Z
            (torusBlockCenter L M c.site) c.dir m) := fun c m hm ↦ by
    obtain ⟨h0, han, -⟩ := hlc c.dir m hm (torusBlockCenter L M c.site)
    have ht : Tendsto (fun Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ ↦
        barycentricBlockLoopC (Pi.single · 1) r L Z (torusBlockCenter L M c.site) c.dir m)
        (𝓝 0) (𝓝 1) := by
      simpa [h0] using han.continuousAt.tendsto
    exact ht.eventually Matrix.eventually_I_smul_intrinsicLog_eq_localLog
  filter_upwards [Filter.eventually_all.2 fun c : LatticeLink (ι → ZMod M) ι ↦
      (Filter.eventually_all_finset (blockOffsets (ι := ι) L)).2 fun m hm ↦
        hloop c.dir m hm (torusBlockCenter L M c.site),
    Filter.eventually_all.2 fun c : LatticeLink (ι → ZMod M) ι ↦
      (Filter.eventually_all_finset (blockOffsets (ι := ι) L)).2 fun m hm ↦ hlog c m hm,
    hexp, eventually_specialUnitaryField_mem_doubleBlockSmallSet (n := n) (L := L) (N := M) hT.1]
    with Z hZl hZlog hZe hZS hZ htr c
  have hS := hZS hZ htr c
  rw [coe_lieMeanExtendedBlockAverageMap_of_mem hT hS, hZe c, lieMeanBlockAverage,
    barycentricBlockAverageC]
  congr 1
  · congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmem : lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1) L
        (toUnitaryField (specialUnitaryField Z hZ htr)) (torusBlockCenter L M c.site) c.dir m ∈
          Matrix.specialUnitaryGroup n ℂ := by
      obtain ⟨h1, h2⟩ := Matrix.intrinsicLog_mem_and_exp (hT.2 M c _ hS m hm).2.2
      rw [← h2]
      exact Matrix.exp_I_smul_mem_specialUnitaryGroup (Matrix.intrinsicLog _).2 h1.1
    rw [toUnitaryField_specialUnitaryField, hZl c m hm hZ htr] at hmem
    rw [smul_comm, toUnitaryField_specialUnitaryField, hZl c m hm hZ htr, hZlog c m hm hmem]
  · rw [← Matrix.specialUnitaryGroup.coe_toUnitary
      (pathHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) _ _),
      ← pathHolonomy_toUnitaryField, toUnitaryField_specialUnitaryField,
      coe_pathHolonomy_unitaryField]

/-- **The Lie-mean `𝓜` is a member of `IsBlockAverage`** at `M₀ = 3`, at every threshold `ω` of
the Lie-mean predicate, every rank `n`, every dimension and every `L ≥ 1`: `map_one`
(`lieMeanExtendedBlockAverageMap_one`), `gaugeTransform`
(`lieMeanExtendedBlockAverageMap_gaugeTransform`, the use of the threshold), `congr`
(`lieMeanExtendedBlockAverageMap_apply_congr`), `pattern`
(`lieMeanExtendedBlockAverageMap_pattern`, tori of at least three blocks), `analytic` with
`G = barycentricCoarseLogC r` at one small radius `r` (`eventually_barycentricCoarseLogC`: zero,
analytic, linear part `linearAverageC`; the SU clause:
`eventually_coe_lieMeanExtendedBlockAverageMap_specialUnitaryField`). The print's odd `L` is not
used: even `L` and `L ≤ 11` are the carrier's extension of the printed odd `L > 11`. Thresholds
exist at every rank `n ≥ 1` (`isLieMeanThreshold_of_lt`). Steps onto tori of side `< 3` are
outside `M₀ = 3`: lgt's YM4 tower `extendedAverage L ωM 0` maps onto a torus of side `2`, so a
statement for this member along that tower starts at level `1` or treats the last step
separately. -/
theorem isBlockAverage_lieMeanExtendedBlockAverageMap {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω) :
    IsBlockAverage (ι := ι) (n := n) L 3 (lieMeanExtendedBlockAverageMap ω L) where
  map_one _ _ := lieMeanExtendedBlockAverageMap_one ω
  gaugeTransform M _ u U := lieMeanExtendedBlockAverageMap_gaugeTransform hT M u U
  congr _ _ _ _ _ h := lieMeanExtendedBlockAverageMap_apply_congr fun l h₁ h₂ ↦
    h l (mem_doubleBlockLinks.2 ⟨h₁, h₂⟩)
  pattern M M' _ _ hM hM' U U' c c' hdir h :=
    lieMeanExtendedBlockAverageMap_pattern ω M M' hM hM' U U' c c' hdir h
  analytic M _ _ := by
    obtain ⟨r, ⟨h0, han, hlin⟩, hr⟩ := ((eventually_barycentricCoarseLogC (A := Matrix n n ℂ)
      (ι := ι) (L := L) (N := M)).and
        (eventually_coe_lieMeanExtendedBlockAverageMap_specialUnitaryField hT M)).exists
    set p := tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)
    have hT' : Tendsto (fun Z : p ↦ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ))
        (𝓝 0) (𝓝 0) := p.subtypeL.continuous.tendsto' 0 0 rfl
    refine ⟨fun Z ↦ barycentricCoarseLogC L M r Z, by simpa using h0,
      han.comp_of_eq (p.subtypeL.analyticAt 0) rfl, fun h ↦ ?_, ?_⟩
    · have e : (fun t : ℝ ↦ barycentricCoarseLogC L M r ((t • h : p) :
          LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) =
          fun t : ℝ ↦ barycentricCoarseLogC L M r
            (t • (h : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) :=
        funext fun t ↦ by rw [Submodule.coe_smul_of_tower]
      rw [e]
      exact hlin _
    · filter_upwards [hT'.eventually hr] with Z hZ hZs c
      exact hZ hZs Z.2 c

/-- **CMP 98 Proposition 1 (51) at the Lie-mean `𝓜`, `SU(2)`, `d ≤ 3`, at YM3's threshold
`meanThreshold L`** (the instance of `IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le` at
`isBlockAverage_lieMeanExtendedBlockAverageMap`; the threshold by
`isLieMeanThreshold_fin_two_of_le_meanThreshold`): the plaquette hypothesis of YM3 (I-10-98)
(`LargeField.norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le_sq`, `d = 3`,
`N ≥ 3`) and its leading term `L² ϖ`; the radius and the second-order constant are existential,
not explicit, so it neither implies nor replaces that statement. -/
theorem exists_norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le
    (hd : Fintype.card ι ≤ 3) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N →
      ∀ (p' : LatticePlaquette (ι → ZMod N) ι)
        (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ) (ϖ : ℝ),
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x ∈ p'.corners (Pi.single · 1)) →
            ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
              Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ϖ) → ϖ ≤ ϖ₀ →
        ‖((plaquetteHolonomy (Pi.single · 1)
            (lieMeanExtendedBlockAverageMap (meanThreshold L) L N W) p' :
              Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          (L : ℝ) ^ 2 * ϖ + C₀ * ϖ ^ 2 := by
  have hT : IsLieMeanThreshold ι (Fin 2) L (meanThreshold L) :=
    isLieMeanThreshold_fin_two_of_le_meanThreshold hd (meanThreshold_pos NeZero.one_le) le_rfl
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ :=
    (isBlockAverage_lieMeanExtendedBlockAverageMap hT).exists_norm_plaquetteHolonomy_sub_one_le
  exact ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ hN ↦ h N hN hN⟩

end Member

end LatticeGauge
