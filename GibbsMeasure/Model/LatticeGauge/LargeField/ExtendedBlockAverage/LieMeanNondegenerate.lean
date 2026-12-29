/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMean
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.NondegenerateUnitary
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog.NearOne

/-!
# At small thresholds the families read by the Lie-mean predicate are nondegenerate, every `n`

T. Bałaban, CMP 109 (1987), §0 and (0.10)–(0.12), read by [CA] I:L808–812: the mean of the
transports along the contours of a block is an analytic operation. The Lie-mean predicate
`LatticeGauge.IsLieMeanThreshold` asks that the two families of transports read by (0.12) have
nondegenerate barycenters in `sl(n, ℂ)` (so the Lie mean is analytic there,
`LatticeGauge.IsLieMeanThreshold.exists_analyticAt_lieExpMean`). This file proves those two
conjuncts at all small thresholds, for `SU(n)` and every `n`:

* `LatticeGauge.exists_isNondegenerate_contourFamily_neg_fin_two_of_le_pi_div_two` (`SU(2)`, every
  radius `r ≤ π / 2`): if the adjoint transports along the contours of `contourFamily m` from `y`
  have a unique barycenter `W` in `sl(2, ℂ)` within `r`, the transports along the reversed contours
  (`contourFamily (-m)` from `y + ∑ m μ e μ`) have the nondegenerate barycenter `W` within `r`
  (`Matrix.exists_isNondegenerateLieExpBarycenter_sl_fin_two_of_le_pi_div_two`);
* `LatticeGauge.eventually_isNondegenerate_lieMeanFamilies`: for all small `ω`, on every torus,
  for every coarse link `c`, every field of `S_c(ω)` and every offset `m` of a block, both families
  read by (0.12) (the contours of `contourFamily m` from `c₋`, and of `contourFamily (-m)` from
  `x'`) have a nondegenerate barycenter in `sl(n, ℂ)`
  (`NormedSpace.IsNondegenerateLieExpBarycenter`).

The proof: on `S_c(ω)` the contours of each family carry transports within `ε` of each other
(`eventually_doubleBlockSmallSet_subset_barycentricBlockAverageDomain`; the reversed contours by
`pathHolonomy_comp_contourFamilyNegEquiv`), and families of `SU(n)` of small diameter are
nondegenerate (`Matrix.eventually_isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt`).

**At an explicit window (W-n), every `n`:**

* `LatticeGauge.isNondegenerate_of_mem_smallContourSet`: contours whose transports are within
  `1 / (100 n)` of each other carry, with their reversals, nondegenerate unitary barycenters in
  `sl(n, ℂ)` within `1 / 8` (the explicit form of
  `LatticeGauge.eventually_isNondegenerate_of_mem_smallContourSet`);
* `LatticeGauge.isNondegenerate_lieMeanFamilies_of_lt`: if `(2 d L)² √n ω < 1 / (100 n)`, both
  families have a nondegenerate unitary barycenter in `sl(n, ℂ)` within `1 / 8`: on `S_c(ω)` the
  contours of each family carry transports within `(2 d L)² √n ω` of each other
  (`norm_pathHolonomy_sub_le_of_mem_doubleBlockSmallSet`,
  `norm_pathHolonomy_neg_sub_le_of_mem_doubleBlockSmallSet`) and
  `Matrix.isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt` applies;
* `LatticeGauge.lieMeanBlockLoop_mem_and_norm_sub_one_le`: there the loop on the means is special
  unitary and within `8 (2 d L)² √n ω + (2 (d + 1) L)² √n ω` of `1`;
* `LatticeGauge.isLieMeanThreshold_of_lt`: every `ω > 0` with `(2 (d + 1) L)² √n ω < 1 / (200 n)`
  satisfies the Lie-mean predicate (the loop has an intrinsic logarithm,
  `Matrix.mem_image_intrinsicLogDomain_of_norm_sub_one_le`); so
  `LatticeGauge.eventually_isLieMeanThreshold`, the predicate's witness for every `n ≥ 1`;
* `LatticeGauge.norm_sub_one_le_of_specialUnitaryContourLieMean_eq_one`: CMP 99a Lemma 1 on the
  Lie mean at the explicit window `(d L)² δ < 1 / (100 n)` (contour families of diameter
  `< 1 / (100 n)` have their mean as barycenter within `1 / 8`).
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}

/-- **At small thresholds both families read by (0.12) are nondegenerate** (CMP 109 (0.10)–(0.12):
the means are analytic operations), for `SU(n)` and every `n`: for all small `ω`, on every torus,
for every coarse link `c`, every field of `S_c(ω)` and every offset `m` of a block, the transports
along the contours of `contourFamily m` from `c₋` and along those of `contourFamily (-m)` from
`x' = c₋ + ∑ m ν e ν + L e_μ` each have a nondegenerate barycenter in `sl(n, ℂ)` within some
radius. One threshold window for all tori. -/
theorem eventually_isNondegenerate_lieMeanFamilies [NeZero L] :
    ∀ᶠ ω in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι),
      ∀ U ∈ doubleBlockSmallSet n L N ω c, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        (∃ (r : ℝ) (X : contourFamily m → Matrix n n ℂ) (V : Matrix n n ℂ),
          IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r
            (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
              (torusBlockCenter L N c.site) Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) X V) ∧
        (∃ (r : ℝ) (X : contourFamily (-m) → Matrix n n ℂ) (V : Matrix n n ℂ),
          IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r
            (fun Γ : contourFamily (-m) ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
              (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
                L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ : unitary (Matrix n n ℂ)) :
                  Matrix n n ℂ)) X V) := by
  have hδ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      (∀ F : contourFamily m → Matrix n n ℂ, (∀ j, F j ∈ Matrix.specialUnitaryGroup n ℂ) →
        (∀ j k, ‖F j - F k‖ < ε) → ∃ (r : ℝ) (X : contourFamily m → Matrix n n ℂ)
          (V : Matrix n n ℂ), IsNondegenerateLieExpBarycenter ℂ
            (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r F X V) ∧
      (∀ F : contourFamily (-m) → Matrix n n ℂ, (∀ j, F j ∈ Matrix.specialUnitaryGroup n ℂ) →
        (∀ j k, ‖F j - F k‖ < ε) → ∃ (r : ℝ) (X : contourFamily (-m) → Matrix n n ℂ)
          (V : Matrix n n ℂ), IsNondegenerateLieExpBarycenter ℂ
            (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r F X V) :=
    (Filter.eventually_all_finset _).2 fun m _ ↦
      (Matrix.eventually_isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt (n := n)
        (ι := contourFamily m)).and
      (Matrix.eventually_isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt (n := n)
        (ι := contourFamily (-m)))
  obtain ⟨r, hr⟩ := (eventually_doubleBlockSmallSet_subset_barycentricBlockAverageDomain
    (ι := ι) (n := n) (L := L)).exists
  obtain ⟨ε, ⟨hεB, hεδ⟩, hε0⟩ := ((hr.and hδ).and self_mem_nhdsWithin).exists
  have ht (C : ℝ) : Tendsto (fun ω : ℝ ↦ C * (√(Fintype.card n) * ω)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ω : ℝ ↦ C * (√(Fintype.card n) * ω)) (𝓝 0)
        (𝓝 (C * (√(Fintype.card n) * 0))) :=
      (continuous_const.mul (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, (ht _).eventually (gt_mem_nhds (Set.mem_Ioi.1 hε0)),
    (ht _).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ω hω0 h1 h2 N _ c U hU
    m hm
  have hB := hεB ω (le_of_lt (Set.mem_Ioi.1 hω0)) h1 h2 N c U hU m hm
  refine ⟨(hεδ m hm).1 _ (fun Γ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _)
    fun Γ Γ' ↦ hB.1 Γ Γ.2 Γ' Γ'.2, ?_⟩
  have hx : torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
      L • (Pi.single c.dir 1 : ι → ZMod (L * N)) = torusBlockCenter L N c.site +
        L • (Pi.single c.dir 1 : ι → ZMod (L * N)) +
          ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) := by abel
  rw [hx]
  have hneg := pathHolonomy_comp_contourFamilyNegEquiv (Pi.single · 1) (toUnitaryField U)
    (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) m
  refine (hεδ m hm).2 _ (fun Γ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _)
    fun Γ Γ' ↦ ?_
  have hF (Γ : contourFamily (-m)) :
      ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
        (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N)) +
          ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) Γ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) =
        star ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N)))
            ((contourFamilyNegEquiv m).symm Γ) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) := by
    have h := congrFun hneg ((contourFamilyNegEquiv m).symm Γ)
    rwa [Function.comp_apply, Equiv.apply_symm_apply] at h
  rw [hF Γ, hF Γ', ← star_sub, norm_star]
  exact hB.2.1 _ ((contourFamilyNegEquiv m).symm Γ).2 _ ((contourFamilyNegEquiv m).symm Γ').2

/-! ### At an explicit threshold window (W-n) -/

/-- **On `S_c(ω)` the contours from a block centre of `c` carry transports within
`(2 d L)² √n ω` of each other** (the box form of Stokes on the double block of `c`,
`norm_pathHolonomy_sub_le_of_contourFamily_of_box`). -/
theorem norm_pathHolonomy_sub_le_of_mem_doubleBlockSmallSet [NeZero L] {N : ℕ} [NeZero N]
    {ω : ℝ} (hω : 0 ≤ ω) {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : U ∈ doubleBlockSmallSet n L N ω c) {z : ι → ZMod N}
    (hz : z ∈ ({c.site, c.target (Pi.single · 1)} : Set (ι → ZMod N))) {q : ι → ℤ}
    (hq : q ∈ (blockOffsets L : Finset (ι → ℤ))) {Γ Γ' : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily q) (hΓ' : Γ' ∈ contourFamily q) :
    ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L N z) Γ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
      pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L N z) Γ'‖ ≤
        ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω) := by
  have hq' : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ q ν ∧ q ν < L - (L / 2 : ℕ) := mem_blockOffsets.1 hq
  have hch := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := N) z hq'
  have h := norm_pathHolonomy_sub_le_of_contourFamily_of_box
    (isPlaquetteBoundOver_of_mem_doubleBlockSmallSet hU) (mul_nonneg (Real.sqrt_nonneg _) hω)
    (torusBlockCenter L N z + fun ν ↦ (q ν : ZMod (L * N))) c.dir (by rw [hch.1]; exact hz)
    (Γ₁ := Γ) (Γ₂ := Γ') (by rw [hch.2]; exact hΓ) (by rw [hch.2]; exact hΓ')
  rw [hch.1] at h
  exact h

/-- **On `S_c(ω)` the reversed contours from `x' = c₋ + ∑ m ν e ν + L e_μ` carry transports
within `(2 d L)² √n ω` of each other**: they are the adjoints of the transports along the contours
of `contourFamily m` from the centre of the block of `c₊`
(`pathHolonomy_comp_contourFamilyNegEquiv`). -/
theorem norm_pathHolonomy_neg_sub_le_of_mem_doubleBlockSmallSet [NeZero L] {N : ℕ} [NeZero N]
    {ω : ℝ} (hω : 0 ≤ ω) {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : U ∈ doubleBlockSmallSet n L N ω c) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) (Γ Γ' : contourFamily (-m)) :
    ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U)
        (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
          L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) -
      pathHolonomy (Pi.single · 1) (toUnitaryField U)
        (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
          L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ'‖ ≤
        ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω) := by
  have htgt : torusBlockCenter L N (c.target (Pi.single · 1)) =
      torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N)) :=
    torusBlockCenter_add_single c.site c.dir
  have hx : torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
      L • (Pi.single c.dir 1 : ι → ZMod (L * N)) =
        torusBlockCenter L N (c.target (Pi.single · 1)) +
          ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) := by
    rw [htgt]
    abel
  rw [hx]
  have hneg := pathHolonomy_comp_contourFamilyNegEquiv (Pi.single · 1) (toUnitaryField U)
    (torusBlockCenter L N (c.target (Pi.single · 1))) m
  have hF (Γ : contourFamily (-m)) :
      ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
        (torusBlockCenter L N (c.target (Pi.single · 1)) +
          ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) Γ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) =
        star ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L N (c.target (Pi.single · 1)))
            ((contourFamilyNegEquiv m).symm Γ) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) := by
    have h := congrFun hneg ((contourFamilyNegEquiv m).symm Γ)
    rwa [Function.comp_apply, Equiv.apply_symm_apply] at h
  rw [hF Γ, hF Γ', ← star_sub, norm_star]
  exact norm_pathHolonomy_sub_le_of_mem_doubleBlockSmallSet hω hU (Or.inr rfl) hm
    ((contourFamilyNegEquiv m).symm Γ).2 ((contourFamilyNegEquiv m).symm Γ').2

/-- **(M1) on close contours at an explicit window**, `SU(n)`, every `n`: for every offset `m`,
every field `U` and every site `y`, if the contours of `contourFamily m` from `y` carry transports
within `1 / (100 n)` of each other, the family of those transports and that of the transports
along the reversed contours (`contourFamily (-m)` from `y + ∑ m ν e ν`, the adjoints,
`pathHolonomy_comp_contourFamilyNegEquiv`) have nondegenerate unitary barycenters in `sl(n, ℂ)`
within `1 / 8` (`Matrix.isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt`). The explicit form of
`eventually_isNondegenerate_of_mem_smallContourSet`. -/
theorem isNondegenerate_of_mem_smallContourSet {m : ι → ℤ} {N : ℕ}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {y : ι → ZMod (L * N)}
    (hs : toUnitaryField U ∈ smallContourSet (1 / (100 * Fintype.card n)) (Pi.single · 1) y m) :
    (∃ (X : contourFamily m → Matrix n n ℂ) (V : unitary (Matrix n n ℂ)),
      IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (1 / 8)
        (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ)) X V) ∧
    (∃ (X : contourFamily (-m) → Matrix n n ℂ) (V : unitary (Matrix n n ℂ)),
      IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (1 / 8)
        (fun Γ : contourFamily (-m) ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) Γ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ)) X V) := by
  refine ⟨Matrix.isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt
    (fun _ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _)
    fun Γ Γ' ↦ hs Γ Γ.2 Γ' Γ'.2, ?_⟩
  have hneg := pathHolonomy_comp_contourFamilyNegEquiv (Pi.single · 1) (toUnitaryField U) y m
  refine Matrix.isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt
    (fun _ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _) fun Γ Γ' ↦ ?_
  have hF (Γ : contourFamily (-m)) :
      ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
        (y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) Γ : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) =
        star ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y
          ((contourFamilyNegEquiv m).symm Γ) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) := by
    have h := congrFun hneg ((contourFamilyNegEquiv m).symm Γ)
    rwa [Function.comp_apply, Equiv.apply_symm_apply] at h
  rw [hF Γ, hF Γ', ← star_sub, norm_star]
  exact hs _ ((contourFamilyNegEquiv m).symm Γ).2 _ ((contourFamilyNegEquiv m).symm Γ').2

/-- **(M1) at an explicit threshold window (W-n)**, `SU(n)`, every `n`: if
`(2 d L)² √n ω < 1 / (100 n)`, then on every torus, for every coarse link `c`, every field of
`S_c(ω)` and every offset `m` of a block, both families read by (0.12) have a nondegenerate
unitary barycenter in `sl(n, ℂ)` within `1 / 8`
(`Matrix.isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt`). The explicit form of
`eventually_isNondegenerate_lieMeanFamilies`. -/
theorem isNondegenerate_lieMeanFamilies_of_lt [NeZero L] {ω : ℝ} (hω : 0 ≤ ω)
    (hωn : ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω) <
      1 / (100 * Fintype.card n))
    (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (hU : U ∈ doubleBlockSmallSet n L N ω c) (m : ι → ℤ)
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    (∃ (X : contourFamily m → Matrix n n ℂ) (V : unitary (Matrix n n ℂ)),
      IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (1 / 8)
        (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L N c.site) Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) X V) ∧
    (∃ (X : contourFamily (-m) → Matrix n n ℂ) (V : unitary (Matrix n n ℂ)),
      IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (1 / 8)
        (fun Γ : contourFamily (-m) ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
            L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ)) X V) :=
  ⟨Matrix.isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt
      (fun _ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _)
      fun Γ Γ' ↦ (norm_pathHolonomy_sub_le_of_mem_doubleBlockSmallSet hω hU (Or.inl rfl) hm
        Γ.2 Γ'.2).trans_lt hωn,
    Matrix.isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt
      (fun _ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _)
      fun Γ Γ' ↦ (norm_pathHolonomy_neg_sub_le_of_mem_doubleBlockSmallSet hω hU hm Γ
        Γ').trans_lt hωn⟩

/-- **On `S_c(ω)` the loop on the Lie means is special unitary and within
`8 (2 d L)² √n ω + (2 (d + 1) L)² √n ω` of `1`**, if `(2 d L)² √n ω < 1 / (100 n)`: the means
are the unitary barycenters of `isNondegenerate_lieMeanFamilies_of_lt`, each within
`4 (2 d L)² √n ω` of the transport along the axial contour
(`NormedSpace.IsExpBarycenter.norm_coe_sub_le`), and the loop on the axial contours is within
`(2 (d + 1) L)² √n ω` of `1` (`norm_pathHolonomy_blockLoopWord_sub_one_le_of_box`). -/
theorem lieMeanBlockLoop_mem_and_norm_sub_one_le [NeZero L] {ω : ℝ} (hω : 0 ≤ ω)
    (hωn : ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω) <
      1 / (100 * Fintype.card n))
    (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (hU : U ∈ doubleBlockSmallSet n L N ω c) (m : ι → ℤ)
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1) L
        (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m ∈
          Matrix.specialUnitaryGroup n ℂ ∧
      ‖lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1) L
          (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m - 1‖ ≤
        8 * (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω)) +
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω) := by
  obtain ⟨⟨X₁, V₁, h₁⟩, ⟨X₂, V₂, h₂⟩⟩ := isNondegenerate_lieMeanFamilies_of_lt hω hωn N c U hU m hm
  have hM₁ := h₁.mem_lieExpMeanDomain_and_lieExpMean_eq
  have hM₂ := h₂.mem_lieExpMeanDomain_and_lieExpMean_eq
  have hloop : lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1) L
      (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m =
      ((V₁ * pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)))
          (List.replicate L (c.dir, true)) * V₂ *
        (pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L N c.site)
          (List.replicate L (c.dir, true)))⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) := by
    simp only [Submonoid.coe_mul]
    rw [← hM₁.2, ← hM₂.2]
    rfl
  have hV₁ : (V₁ : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ := by
    rw [← hM₁.2]
    exact Matrix.lieExpMean_sl_mem_specialUnitaryGroup hM₁.1
      fun Γ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _
  have hV₂ : (V₂ : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ := by
    rw [← hM₂.2]
    exact Matrix.lieExpMean_sl_mem_specialUnitaryGroup hM₂.1
      fun Γ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _
  have hd₁ : ∀ j k : contourFamily m, ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U)
      (torusBlockCenter L N c.site) j : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
        pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L N c.site) k‖ ≤
          ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω) := fun j k ↦
    norm_pathHolonomy_sub_le_of_mem_doubleBlockSmallSet hω hU (Or.inl rfl) hm j.2 k.2
  have hd₂ := norm_pathHolonomy_neg_sub_le_of_mem_doubleBlockSmallSet hω hU hm
  rw [hloop]
  set V := toUnitaryField U with hV
  set μ := c.dir with hμ
  set y := torusBlockCenter L N c.site with hy
  set Γ₀ := axialWord (Finset.univ : Finset ι).toList m with hΓ₀_def
  have hΓ₀ : Γ₀ ∈ contourFamily m := axialWord_mem_contourFamily m
  set h := pathHolonomy (Pi.single · 1) V
    (y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) (List.replicate L (μ, true)) with hh
  set c' := pathHolonomy (Pi.single · 1) V y (List.replicate L (μ, true)) with hc'
  set a := pathHolonomy (Pi.single · 1) V y Γ₀ with ha
  set b := pathHolonomy (Pi.single · 1) V (y + L • (Pi.single μ 1 : ι → ZMod (L * N))) Γ₀
    with hb
  -- the first mean is within `4 D` of `a`
  have hA : ‖(V₁ : Matrix n n ℂ) - a‖ ≤
      4 * (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω)) := by
    rw [norm_sub_rev]
    exact NormedSpace.IsExpBarycenter.norm_coe_sub_le
      (U := fun Γ : contourFamily m ↦ pathHolonomy (Pi.single · 1) V y Γ) (by norm_num)
      h₁.isLieExpBarycenter.isExpBarycenter hd₁ ⟨Γ₀, hΓ₀⟩
  -- the second mean is within `4 D` of `b⁻¹`
  have hb' : ((pathHolonomy (Pi.single · 1) V
      (y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
        L • (Pi.single μ 1 : ι → ZMod (L * N))) (contourFamilyNegEquiv m ⟨Γ₀, hΓ₀⟩) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) = ((b⁻¹ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) := by
    have hx : y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
        L • (Pi.single μ 1 : ι → ZMod (L * N)) = y + L • (Pi.single μ 1 : ι → ZMod (L * N)) +
          ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) := by abel
    rw [hx]
    have h' := congrFun (pathHolonomy_comp_contourFamilyNegEquiv (Pi.single · 1) V
      (y + L • (Pi.single μ 1 : ι → ZMod (L * N))) m) ⟨Γ₀, hΓ₀⟩
    rw [Function.comp_apply] at h'
    exact h'
  have hB : ‖(V₂ : Matrix n n ℂ) - ((b⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤
      4 * (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω)) := by
    rw [norm_sub_rev, ← hb']
    exact NormedSpace.IsExpBarycenter.norm_coe_sub_le
      (U := fun Γ : contourFamily (-m) ↦ pathHolonomy (Pi.single · 1) V
        (y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
          L • (Pi.single μ 1 : ι → ZMod (L * N))) Γ) (by norm_num)
      h₂.isLieExpBarycenter.isExpBarycenter hd₂ (contourFamilyNegEquiv m ⟨Γ₀, hΓ₀⟩)
  -- the loop on the axial contours
  have hδ : 0 ≤ √(Fintype.card n) * ω := mul_nonneg (Real.sqrt_nonneg _) hω
  have h₃ : ‖((a * h * b⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω) := by
    have hloop' := norm_pathHolonomy_blockLoopWord_sub_one_le_of_box U c.site μ hδ
      (isPlaquetteBoundOver_box (isPlaquetteBoundOver_of_mem_doubleBlockSmallSet hU)
        (Or.inl rfl) (Or.inr rfl) le_rfl) ⟨m, Γ₀, Γ₀⟩
      (Finset.mem_sigma.2 ⟨hm, Finset.mem_product.2 ⟨hΓ₀, hΓ₀⟩⟩)
    have hah : a * h = pathHolonomy (Pi.single · 1) V y (Γ₀ ++ List.replicate L (μ, true)) := by
      rw [pathHolonomy_append, pathEnd_of_mem_contourFamily hΓ₀]
    have hcb : c' * b = pathHolonomy (Pi.single · 1) V y (List.replicate L (μ, true) ++ Γ₀) := by
      rw [pathHolonomy_append, pathEnd_replicate]
    have hend : pathEnd (Pi.single · 1) y (Γ₀ ++ List.replicate L (μ, true)) =
        pathEnd (Pi.single · 1) y (List.replicate L (μ, true) ++ Γ₀) :=
      pathEnd_eq_of_perm List.perm_append_comm y
    have hword : blockLoopWord L μ Γ₀ Γ₀ = (Γ₀ ++ List.replicate L (μ, true)) ++
        FreeGroup.invRev (List.replicate L (μ, true) ++ Γ₀) := by
      simp [blockLoopWord, FreeGroup.invRev_append]
    rw [show a * h * b⁻¹ * c'⁻¹ = (a * h) * (c' * b)⁻¹ by group, hah, hcb,
      ← pathHolonomy_append_invRev V hend, ← hword]
    exact hloop'
  have hu1 : ‖((V₁ * h * V₂ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
      ((a * h * V₂ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ =
        ‖(V₁ : Matrix n n ℂ) - a‖ := by
    have := CStarRing.norm_coe_unitary_mul_mul_sub 1 (h * V₂ * c'⁻¹) V₁ a
    simpa [mul_assoc] using this
  have hu2 : ‖((a * h * V₂ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
      ((a * h * b⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ =
        ‖(V₂ : Matrix n n ℂ) - ((b⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ := by
    have := CStarRing.norm_coe_unitary_mul_mul_sub (a * h) c'⁻¹ V₂ b⁻¹
    simpa [mul_assoc] using this
  refine ⟨?_, ?_⟩
  · have dh : (h : Matrix n n ℂ).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1
      (coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _)).2
    have dc : (c' : Matrix n n ℂ).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1
      (coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _)).2
    have dci : ((c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ).det = 1 := by
      have e := congrArg (fun u : unitary (Matrix n n ℂ) ↦ (u : Matrix n n ℂ).det)
        (inv_mul_cancel c')
      simp only [Submonoid.coe_mul, Matrix.det_mul, dc, mul_one, OneMemClass.coe_one,
        Matrix.det_one] at e
      exact e
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨(V₁ * h * V₂ * c'⁻¹).2, ?_⟩
    simp only [Submonoid.coe_mul, Matrix.det_mul, (Matrix.mem_specialUnitaryGroup_iff.1 hV₁).2,
      (Matrix.mem_specialUnitaryGroup_iff.1 hV₂).2, dh, dci, mul_one]
  · calc ‖((V₁ * h * V₂ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖
        ≤ ‖((V₁ * h * V₂ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
            ((a * h * V₂ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ +
          (‖((a * h * V₂ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
              ((a * h * b⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ +
            ‖((a * h * b⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖) :=
          (norm_sub_le_norm_sub_add_norm_sub _
            ((a * h * V₂ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) _).trans
            (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
      _ ≤ 4 * (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω)) +
          (4 * (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω)) +
            ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω)) := by
          rw [hu1, hu2]
          exact add_le_add hA (add_le_add hB h₃)
      _ = _ := by ring

/-- **Every threshold of an explicit window satisfies the Lie-mean predicate** (W-n), `SU(n)`,
every `n`: if `0 < ω` and `(2 (d + 1) L)² √n ω < 1 / (200 n)` (`d = |ι|`, `n = |n|`), then
`IsLieMeanThreshold ι n L ω`. The two families read by (0.12) are nondegenerate within `1 / 8`
(`isNondegenerate_lieMeanFamilies_of_lt`), and the loop on the means is special unitary within
`9 (2 (d + 1) L)² √n ω < 1 / (12 n)` of `1` (`lieMeanBlockLoop_mem_and_norm_sub_one_le`), so it
has an intrinsic logarithm (`Matrix.mem_image_intrinsicLogDomain_of_norm_sub_one_le`). -/
theorem isLieMeanThreshold_of_lt [NeZero L] {ω : ℝ} (hω : 0 < ω)
    (hωn : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω) <
      1 / (200 * Fintype.card n)) :
    IsLieMeanThreshold ι n L ω := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exfalso
    simp at hωn
  have hn0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hδ : 0 ≤ √(Fintype.card n) * ω := mul_nonneg (Real.sqrt_nonneg _) hω.le
  have hle : ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω) ≤
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω) := by
    have h1 : 2 * Fintype.card ι * L ≤ 2 * (Fintype.card ι + 1) * L :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : ((2 * Fintype.card ι * L : ℕ) : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2) hδ
  have h200 : 1 / (200 * (Fintype.card n : ℝ)) ≤ 1 / (100 * Fintype.card n) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hωn' := hle.trans_lt (hωn.trans_le h200)
  have h12 : 9 * (1 / (200 * (Fintype.card n : ℝ))) ≤ 1 / (12 * Fintype.card n) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ⟨hω, fun N _ c U hU m hm ↦ ?_⟩
  obtain ⟨⟨X₁, V₁, h₁⟩, ⟨X₂, V₂, h₂⟩⟩ := isNondegenerate_lieMeanFamilies_of_lt hω.le hωn' N c U
    hU m hm
  have hloop := lieMeanBlockLoop_mem_and_norm_sub_one_le hω.le hωn' N c U hU m hm
  refine ⟨⟨1 / 8, X₁, V₁, h₁⟩, ⟨1 / 8, X₂, V₂, h₂⟩,
    Matrix.mem_image_intrinsicLogDomain_of_norm_sub_one_le hloop.1 ?_⟩
  linarith [hloop.2]

/-- **The Lie-mean predicate has a witness for every `n ≥ 1`**: every small threshold satisfies
it (`isLieMeanThreshold_of_lt`; for `SU(2)` also `eventually_isLieMeanThreshold_fin_two`). -/
theorem eventually_isLieMeanThreshold [Nonempty n] [NeZero L] :
    ∀ᶠ ω in 𝓝[>] (0 : ℝ), IsLieMeanThreshold ι n L ω := by
  have ht : Tendsto (fun ω : ℝ ↦ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
      (√(Fintype.card n) * ω)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ω : ℝ ↦ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
        (√(Fintype.card n) * ω)) (𝓝 0)
        (𝓝 (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * 0))) :=
      (continuous_const.mul (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hpos : (0 : ℝ) < 1 / (200 * Fintype.card n) := by positivity
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hpos)] with ω hω0 hω
  exact isLieMeanThreshold_of_lt hω0 hω

/-- **CMP 99a Lemma 1 in the gauge of the fluctuation tests, at an explicit window**: CMP 109
(2.2) read on the mean (0.10) in `sl(n, ℂ)` (`specialUnitaryContourLieMean`, the condition of
`levelContourVariable`, `IsDomainStepCritical` and `IsDomainAxialMinimiser`; the Lie-mean reading,
DIFFERENT: DEF-AVERAGE-BRANCH (a)). On every torus, a special unitary field whose averaged contour
variables on the mean are `1` off the block centres, with plaquettes within `δ` of `1`,
`(d L)² δ < 1 / (100 n)`, and averages within `a` of `1`, has every link within
`a + (π + 4) ((d + 1) L)² δ + 16 (d L)² δ` of `1`. The contour families have diameter
`≤ (d L)² δ` (Stokes, `norm_pathHolonomy_sub_le_of_mem_contourFamily`), so their mean is their
exponential barycenter within `1 / 8`
(`Matrix.mem_lieExpMeanDomain_sl_and_isExpBarycenter_of_norm_sub_lt`), and
`norm_sub_le_of_torusSpecialUnitaryBarycentricAxial` applies at `r = 1 / 8`. The explicit form of
`eventually_norm_sub_one_le_of_specialUnitaryContourLieMean_eq_one` (LargeField/ChartGauge). -/
theorem norm_sub_one_le_of_specialUnitaryContourLieMean_eq_one [NeZero L] {N : ℕ} [NeZero N]
    {W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ} {δ a : ℝ}
    (hδ : 0 ≤ δ) (hδn : ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ < 1 / (100 * Fintype.card n))
    (hp : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ)
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    (hax : ∀ x, x ∉ Set.range (torusBlockCenter L N) →
      specialUnitaryContourLieMean W (torusBlockCenter L N (torusBlockIndex L N x))
        (torusBlockOffset L N x) = 1)
    (hM : ∀ c, ‖((torusSpecialUnitaryBlockAverageMap L N W c : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖ ≤ a)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      a + (Real.pi + 4) * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) +
        16 * (((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ) := by
  have h1 : toUnitaryField (1 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ) = 1 := funext fun _ ↦ map_one _
  have hrel (x : ι → ZMod (L * N)) (Γ : List (ι × Bool)) :
      relativeContourVariable 1 W x Γ = pathHolonomy (Pi.single · 1) (toUnitaryField W)
        (torusBlockCenter L N (torusBlockIndex L N x)) Γ := by
    simp [relativeContourVariable, h1, pathHolonomy_one]
  have hax' : ∀ x, IsExpBarycenter (1 / 8)
      (fun Γ : contourFamily (torusBlockOffset L N x) ↦
        ((relativeContourVariable 1 W x Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1 := by
    intro x
    simp only [hrel]
    by_cases hx : x ∈ Set.range (torusBlockCenter L N)
    · -- at a centre every contour is empty
      obtain ⟨z, rfl⟩ := hx
      have hq : torusBlockOffset L N (torusBlockCenter L N z) = 0 :=
        torusBlockOffset_torusBlockCenter z
      refine ⟨fun _ ↦ 0, fun _ ↦ by norm_num, fun Γ ↦ ?_, by simp⟩
      obtain ⟨w, hw⟩ := Γ
      rw [hq] at hw
      obtain ⟨o, -, -, rfl⟩ := mem_contourFamily.1 hw
      simp [axialWord_zero]
    · have hoff := torusBlockOffset_mem_blockOffsets (L := L) (N := N) x
      have hdiam : ∀ Γ₁ Γ₂ : contourFamily (torusBlockOffset L N x),
          ‖((pathHolonomy (Pi.single · 1) (toUnitaryField W)
            (torusBlockCenter L N (torusBlockIndex L N x)) Γ₁ : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ) - pathHolonomy (Pi.single · 1) (toUnitaryField W)
            (torusBlockCenter L N (torusBlockIndex L N x)) Γ₂‖ <
            1 / (100 * Fintype.card n) := fun Γ₁ Γ₂ ↦
        (norm_pathHolonomy_sub_le_of_mem_contourFamily hp hδ hoff Γ₁.2 Γ₂.2 _).trans_lt hδn
      obtain ⟨hD, hB⟩ := Matrix.mem_lieExpMeanDomain_sl_and_isExpBarycenter_of_norm_sub_lt
        (fun Γ : contourFamily (torusBlockOffset L N x) ↦
          coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup W
            (torusBlockCenter L N (torusBlockIndex L N x)) Γ) hdiam
      have hone := congrArg (fun u : Matrix.specialUnitaryGroup n ℂ ↦ (u : Matrix n n ℂ))
        (hax x hx)
      simp only [coe_specialUnitaryContourLieMean_of_mem hD, contourLieMean,
        OneMemClass.coe_one] at hone
      rw [hone] at hB
      exact hB
  have hp₀ : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField
      (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ := fun p ↦ by
    simpa [h1, plaquetteHolonomy, squareHolonomy] using hδ
  have h := norm_sub_le_of_torusSpecialUnitaryBarycentricAxial (r := 1 / 8) (by norm_num) hax'
    hp₀ hp hδ hRM hn (a := a)
    (fun c ↦ by simpa [torusSpecialUnitaryBlockAverageMap_one] using hM c) l
  simpa using h

/-- **The reversed contours at a unique adjoint barycenter are nondegenerate**, for `SU(2)` at
every radius `r ≤ π / 2`: if the adjoint transports along the contours of `contourFamily m` from
`y` have a unique barycenter `W` (unitary) in `sl(2, ℂ)` within `r`, then the transports along
the contours of `contourFamily (-m)` from `y + ∑ m μ e μ` (the reversals,
`pathHolonomy_comp_contourFamilyNegEquiv`) have the nondegenerate barycenter `W` within `r`
(`NormedSpace.isLieExpBarycenter_comp_equiv`,
`Matrix.exists_isNondegenerateLieExpBarycenter_sl_fin_two_of_le_pi_div_two`). -/
theorem exists_isNondegenerate_contourFamily_neg_fin_two_of_le_pi_div_two {Y κ : Type*}
    [Fintype κ] [DecidableEq κ] [AddCommGroup Y] (e : κ → Y)
    (U : LatticeLink Y κ → unitary (Matrix (Fin 2) (Fin 2) ℂ)) (y : Y) (m : κ → ℤ) {r : ℝ}
    (hr : r ≤ Real.pi / 2) {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hL : IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule r
      (fun Γ : contourFamily m ↦ star ((pathHolonomy e U y Γ :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) W)
    (hu : ∀ W', IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule r
      (fun Γ : contourFamily m ↦ star ((pathHolonomy e U y Γ :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) W' → W' = W) :
    ∃ Xl, IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule r
      (fun Γ : contourFamily (-m) ↦ ((pathHolonomy e U (y + ∑ μ, m μ • e μ) Γ :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) Xl W := by
  rw [← pathHolonomy_comp_contourFamilyNegEquiv] at hL hu
  refine Matrix.exists_isNondegenerateLieExpBarycenter_sl_fin_two_of_le_pi_div_two hr
    (fun Γ ↦ (pathHolonomy e U _ Γ).2) hW
    ((isLieExpBarycenter_comp_equiv (contourFamilyNegEquiv m)).1 hL) fun W' hW' ↦
      hu W' ((isLieExpBarycenter_comp_equiv (contourFamilyNegEquiv m)).2 hW')

end LatticeGauge
