/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalSelection
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquetteSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquette
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainStep

/-!
# The iterated averages of a small field stay in the domains of the block averages

The constraint of the critical configurations on the whole torus (`IsDomainStepCritical` at
`Ω_j = T`, `isDomainStepCritical_univ_iff`) at level `m` and step `k` is `M (M^k U) = W`, with
`M^k = levelAverage L N (m + 1) k` from level `m + 1 + k` to level `m + 1` and `M` the block
average from level `m + 1` to level `m`. Each block average is continuous on its domain only
(`continuousOn_torusSpecialUnitaryBlockAverageMap`). This file shows that on the small-field set
of level `m + 1 + k` every intermediate average lies in the domain of the next one, so the
constraint is continuous there (J2 (a) of research note RS12, the input of
`measurableSet_setOf_isMinimalConfiguration_of_continuousOn` at `k ≥ 1`).

* `plaquetteGrowth`: the one-step growth `Φ(δ) = L² δ + 432 κ² (L² δ)²`, `κ = π (d + 1) (2 d + 3)`,
  of the plaquette bound under the block average
  (`norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_near`).
* `mem_domain_and_plaquettes_le`: one step. A field whose plaquettes are within `δ` of `1`, with
  `δ` small, lies in the domain, and the plaquettes of its average are within `Φ(δ)`.
* `mapsTo_levelAverage_and_continuousOn`: `k` steps. On the fields with plaquettes within `Φ^s(a)`
  the `k`-fold average is continuous and maps into the plaquettes within `Φ^{s+k}(a)`, if
  `L ≥ 2`, the torus is large, `432 κ² ε₀ ≤ 1/3`, `4 (|n| + 1) (d + 1)² ε₀ < 1` and
  `L^{2(s+k+1)} a ≤ ε₀` (the arithmetic `iterate_sq_add_le_two_mul`, `mul_iterate_sq_add_le_one`).
* `preimage_subset_domain_and_continuousOn`: **J2 (a).** On a class of fields with plaquettes
  within `ε₀ L^{-2(k+1)}` of `1` (the space (6) of CMP 102b on the torus after `k + 1` steps,
  `domainRegularSet_univ_subset_smallPlaquetteSet`), `M^k U` lies in the
  domain of `M`, and `U ↦ M (M^k U)` and `U ↦ M^k U` are continuous.
* `measurable_contourGaugeFix_levelAverage`: **J2 (c), the contour gauge at level `m`.** If the
  contour gauge is measurable and `sel` is a measurable choice of small fields, the critical
  configuration `W ↦ contourGaugeFix (M^k (sel W))` is measurable.
* `exists_measurable_isDomainStepCritical_of_frame`: **J2 at every level from a covariant frame.**
  Given residual gauges acting on the fields of level `m + 1 + k` (keeping the small-field set, and
  the action and the constraint on it), orbit uniqueness of the minimal configurations of the
  coarse fields of an open set `E` and a covariant frame measurable on the small-field set, the
  critical-configuration clause of `IsDomainStepCritical` at `Ω_j = T` has a Borel solution on the
  data of `E`: a Borel choice on the coarse fields
  (`exists_measurable_isMinimalConfiguration_of_frame_of_mem`, the contour gauge of the averaged
  minimal configuration `isMinimalConfiguration_contourGaugeFix_levelAverage`, and J2 (c)), read on
  the mixed data through the coordinate projection `mixedLevelField`.
* `exists_measurable_isDomainStepCritical_of_orbit_unique`: **J2 from the orbit clause on `E`.**
  The frame is the axial frame `baseFrame` (`AveragePlaquette.lean`) from the block centre
  `levelBlockCentre` of level `m`: covariant under the gauges equal to `1` at the centres
  (`baseFrame_gaugeTransform`), `1` at the centres (`baseFrame_self`) and continuous.
* `exists_measurable_domainStepCriticalFamily_of_orbit_unique`: **BOREL-X** (research note RS14
  §10.3), on every torus, for every `ε₀` and all levels: the contour gauge is the Lie-mean one,
  Borel and in the contour gauge on every torus (`measurable_contourGaugeFix`,
  `isContourGauged_contourGaugeFix`), no tolerance. The family is a Borel choice of the
  critical-configuration clause (CMP 109 (2.2)–(2.3), `IsDomainStepCritical` at `Ω_j = T`) of
  every step of the tower of finest level `K`, on the data of the sets `E m` of the orbit clause.

**These are REDUCTIONS of the D2 clause, NOT the source statement.** CMP 102b Theorem 1 asserts
the unique critical orbit only for data with the curvature bound (7) at `ε₁ ≤ a₁`, for class
thresholds `B₃ε₁ ≤ ε₀ ≤ a₀`; every statement here takes the orbit clause on an open set `E` of
coarse fields and concludes on the data of `E` only. For the set `E` of the coarse fields with (7)
the clause is `orbit_unique_univ` (`…LargeField.CriticalWindow`).

The Borel selectors behind the last two are
`exists_measurable_isMinimalConfiguration_level_of_frame` and
`exists_measurable_isMinimalConfiguration_level_of_orbit_unique`; the critical configuration of a
selector is `exists_measurable_isDomainStepCritical_of_selection`.

**D2, the choice in `domainStepCritical`** (`Ω_j = T`):

* `IsDomainStepCritical.eq_contourGaugeFix_of_orbit_unique`: under the orbit clause on `E` every
  critical configuration is, at the data of `W ∈ E`, the contour gauge of the average of ANY
  minimal configuration of `W`; so `domainStepCritical` does not depend on its `Classical.choose`
  there;
* `measurable_domainStepCritical_univ_of_orbit_unique`: under the orbit clause on `E`,
  `domainStepCritical` restricted to the data of `E` is Borel. Off the data of the clause, the
  value of the choice is not determined by the axioms on data with minimal configurations of
  different contour-gauge-fixed averages, so its measurability is not provable there (Divergences
  D2).
-/

@[expose] public section

open Filter Topology Set
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ}

/-! ### One averaging step -/

variable (ι L) in
/-- **The growth of the plaquette bound under one block average**:
`Φ(δ) = L² δ + 432 κ² (L² δ)²`, `κ = π (d + 1) (2 d + 3)`. -/
noncomputable def plaquetteGrowth (δ : ℝ) : ℝ :=
  L ^ 2 * δ + 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
    (L ^ 2 * δ) ^ 2

omit [LinearOrder ι] in
theorem le_plaquetteGrowth (hL : 1 ≤ L) {δ : ℝ} (hδ : 0 ≤ δ) : δ ≤ plaquetteGrowth ι L δ := by
  have h1 : δ ≤ (L : ℝ) ^ 2 * δ := by
    have : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL)
    nlinarith
  have h2 : 0 ≤ 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * δ) ^ 2 := by positivity
  unfold plaquetteGrowth
  linarith

omit [LinearOrder ι] in
theorem le_iterate_plaquetteGrowth (hL : 1 ≤ L) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) :
    δ ≤ (plaquetteGrowth ι L)^[s] δ := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_plaquetteGrowth hL (hδ.trans ih))

omit [Fintype ι] in
/-- The plaquette of a field of `SU(n)` is that of its image in `U(n)`. -/
theorem coe_plaquetteHolonomy_toUnitary {X : Type*} [AddCommGroup X]
    (U : LatticeLink X ι → Matrix.specialUnitaryGroup n ℂ) (p : LatticePlaquette X ι) (e : ι → X) :
    ((plaquetteHolonomy e (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l)) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
      ((plaquetteHolonomy e U p : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
  have h : plaquetteHolonomy e (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l)) p =
      Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy e U p) := by
    simp only [plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
  rw [h, Matrix.specialUnitaryGroup.coe_toUnitary]

variable [NeZero L]

/-- **One averaging step.** If the plaquettes of `U` are within `δ > 0` of `1`, the torus is large,
`42 κ L² δ ≤ 1`, `|n| (2 (d + 1) L)² δ < 2` and `((d + 1) L)² 2 δ < 1`, then `U` lies in the
domain of the block average and the plaquettes of its average are within `Φ(δ)` of `1`. -/
theorem mem_domain_and_plaquettes_le {N' : ℕ} [NeZero N']
    (U : LatticeLink (ι → ZMod (L * N')) ι → Matrix.specialUnitaryGroup n ℂ) {δ : ℝ}
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖ ≤ δ) (hδ0 : 0 < δ)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N')
    (hδ : 42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) * (L ^ 2 * δ) ≤ 1)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    (hdom : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * δ) < 1) :
    U ∈ torusSpecialUnitaryBlockAverageDomain L N' ∧
      ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (torusSpecialUnitaryBlockAverageMap L N' U) p :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ plaquetteGrowth ι L δ := by
  have hU' : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField U) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ := fun p ↦ by
    have h := coe_plaquetteHolonomy_toUnitary U p (Pi.single · 1)
    change ‖((plaquetteHolonomy (Pi.single · 1)
      (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l)) p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ δ
    rw [h]
    exact hU p
  refine ⟨smallPlaquetteSet_subset_torusBlockAverageDomain (by positivity) hdom
    fun p ↦ (hU' p).trans_lt (by linarith), fun ⟨z, μ, ν, hμν⟩ ↦ ?_⟩
  exact norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_near U z hμν
    (fun p _ ↦ hU' p) hN hδ hn

/-! ### The iterated averages -/

variable [NeZero N]

/-- The fields of a level with all plaquettes within `δ` of `1`. -/
def plaquettesWithin (δ : ℝ) (m : ℕ) : Set (LevelField ι n L N m) :=
  {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
    Matrix n n ℂ) - 1‖ ≤ δ}

omit [LinearOrder ι] [DecidableEq n] [NeZero L] in
/-- **The smallness of each step**: if `L^{2(t+1)} a ≤ ε₀`, the bound `Φ^t(a)` at step `t` is
positive and satisfies the three smallness conditions of `mem_domain_and_plaquettes_le`. -/
theorem iterate_plaquetteGrowth_small (hL : 2 ≤ L) {ε₀ a : ℝ}
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (ha : 0 < a) (t : ℕ) (ht : (L : ℝ) ^ (2 * (t + 1)) * a ≤ ε₀) :
    0 < (plaquetteGrowth ι L)^[t] a ∧
      42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) *
        (L ^ 2 * (plaquetteGrowth ι L)^[t] a) ≤ 1 ∧
      (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
        (plaquetteGrowth ι L)^[t] a) < 2 ∧
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * (plaquetteGrowth ι L)^[t] a) < 1 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  set κ : ℝ := Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) with hκ_def
  have hκ : 1 ≤ κ := by
    have h0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ Fintype.card ι + 1 := by linarith
    have h3 : (3 : ℝ) ≤ 2 * Fintype.card ι + 3 := by linarith
    have hπ : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    rw [hκ_def]
    calc (1 : ℝ) ≤ 3 * 1 * 3 := by norm_num
      _ ≤ _ := by gcongr
  have hpos := ha.trans_le (le_iterate_plaquetteGrowth (ι := ι) (L := L) (by omega) ha.le t)
  have ht' : (L : ℝ) ^ (2 * t) * a ≤ ε₀ :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) ha.le) ht
  have h2 := iterate_sq_add_le_two_mul hL2 (by positivity) hC ha.le ht'
  have h42 := mul_iterate_sq_add_le_one hL2 hκ hC ha.le ht
  have hΦ : (plaquetteGrowth ι L)^[t] a =
      (fun x ↦ (L : ℝ) ^ 2 * x + 432 * κ ^ 2 * ((L : ℝ) ^ 2 * x) ^ 2)^[t] a := rfl
  rw [← hΦ] at h2 h42
  -- `L² Φ^t(a) ≤ 2 L^{2(t+1)} a ≤ 2 ε₀`
  have hL2t : (L : ℝ) ^ 2 * (plaquetteGrowth ι L)^[t] a ≤ 2 * ε₀ := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 2)
    have e : (L : ℝ) ^ 2 * (2 * ((L : ℝ) ^ (2 * t) * a)) = 2 * ((L : ℝ) ^ (2 * (t + 1)) * a) := by
      ring
    linarith
  have hd0 : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) ^ 2 := by positivity
  have hn0 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  refine ⟨hpos, h42, ?_, ?_⟩
  · have e : (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (plaquetteGrowth ι L)^[t] a) =
        4 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * (plaquetteGrowth ι L)^[t] a) := by
      push_cast
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hL2t (by positivity : (0 : ℝ) ≤
      (Fintype.card n : ℝ) * (4 * ((Fintype.card ι : ℝ) + 1) ^ 2))
    nlinarith
  · have e : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * (plaquetteGrowth ι L)^[t] a) =
        2 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * (plaquetteGrowth ι L)^[t] a) := by
      push_cast
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hL2t (by positivity : (0 : ℝ) ≤
      2 * ((Fintype.card ι : ℝ) + 1) ^ 2)
    nlinarith

/-- **The `k`-fold average on small fields** (CMP 98 (1985) 17, Proposition 1 along the tower): on
the fields of level `m + k` with plaquettes within `Φ^s(a)` of `1`, `M^k` is continuous and maps
into the plaquettes within `Φ^{s+k}(a)`, if `L ≥ 2`, the coarse torus `(ℤ/N_m)^ι`,
`N_m = L^m N`, has `2 ((2 d + 3) L + 1) ≤ L N_m`, `432 κ² ε₀ ≤ 1/3`,
`4 (|n| + 1) (d + 1)² ε₀ < 1`, `0 < a` and `L^{2(s+k+1)} a ≤ ε₀`. -/
theorem mapsTo_levelAverage_and_continuousOn (hL : 2 ≤ L) (m : ℕ)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m) {ε₀ a : ℝ}
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (ha : 0 < a) (k s : ℕ) (hk : (L : ℝ) ^ (2 * (s + k + 1)) * a ≤ ε₀) :
    MapsTo (levelAverage (ι := ι) (n := n) L N m k)
        (plaquettesWithin ((plaquetteGrowth ι L)^[s] a) (m + k))
        (plaquettesWithin ((plaquetteGrowth ι L)^[s + k] a) m) ∧
      ContinuousOn (levelAverage (ι := ι) (n := n) L N m k)
        (plaquettesWithin ((plaquetteGrowth ι L)^[s] a) (m + k)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have step := fun t ht ↦ iterate_plaquetteGrowth_small (ι := ι) (n := n) hL hC hεn ha t ht
  induction k generalizing s with
  | zero =>
    refine ⟨fun U hU ↦ hU, ?_⟩
    exact continuous_id.continuousOn
  | succ k ih =>
    obtain ⟨hpos, h42, hn, hdom⟩ := step s (le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hL1 (by omega)) ha.le) hk)
    have hNk : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N (m + k) := by
      refine hN.trans (Nat.mul_le_mul_left _ ?_)
      rw [towerSize_eq, towerSize_eq]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_right m k))
    obtain ⟨ihM, ihC⟩ := ih (s + 1)
      (by rw [show s + 1 + k + 1 = s + (k + 1) + 1 by omega]; exact hk)
    have hstep : ∀ U ∈ plaquettesWithin (ι := ι) (n := n) (L := L) (N := N)
        ((plaquetteGrowth ι L)^[s] a) (m + (k + 1)),
        U ∈ torusSpecialUnitaryBlockAverageDomain L (towerSize L N (m + k)) ∧
        torusSpecialUnitaryBlockAverageMap L (towerSize L N (m + k)) U ∈
          plaquettesWithin ((plaquetteGrowth ι L)^[s + 1] a) (m + k) := by
      intro U hU
      obtain ⟨h1, h2⟩ := mem_domain_and_plaquettes_le (N' := towerSize L N (m + k)) U hU hpos hNk
        h42 hn hdom
      refine ⟨h1, fun p ↦ ?_⟩
      rw [Function.iterate_succ_apply']
      exact h2 p
    refine ⟨fun U hU ↦ ?_, ?_⟩
    · beta_reduce
      rw [levelAverage_succ]
      have := ihM (hstep U hU).2
      rwa [show s + 1 + k = s + (k + 1) by omega] at this
    · have hA : ContinuousOn (torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) L
          (towerSize L N (m + k)))
          (plaquettesWithin ((plaquetteGrowth ι L)^[s] a) (m + (k + 1))) :=
        continuousOn_torusSpecialUnitaryBlockAverageMap.mono fun U hU ↦ (hstep U hU).1
      exact ihC.comp hA fun U hU ↦ (hstep U hU).2

/-! ### The small-field set of a level -/

omit [NeZero L] [NeZero N] [Fintype ι] in
/-- **A class of fields with plaquettes within `δ` of `1` lies in `plaquettesWithin δ`** (the
space (6) of CMP 102b on the torus, `domainRegularSet_univ_subset_smallPlaquetteSet`; the
small-field set of CMP 109, `smallFieldSet_subset_smallPlaquetteSet`). -/
theorem preimage_subset_plaquettesWithin {δ : ℝ} {m : ℕ}
    {R : Set (LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary (Matrix n n ℂ))}
    (hR : R ⊆ smallPlaquetteSet (Pi.single · 1) δ) :
    (R.preimage (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := m))) ⊆
      plaquettesWithin δ m := fun U hU q ↦ by
  have h := hR hU q
  have e := coe_plaquetteHolonomy_toUnitary U q (Pi.single · 1)
  change ‖((plaquetteHolonomy (Pi.single · 1)
    (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l)) q : unitary (Matrix n n ℂ)) :
      Matrix n n ℂ) - 1‖ < δ at h
  rw [e] at h
  exact h.le

/-- **J2 (a)**: on a class of fields of level `m + 1 + k` with plaquettes within `ε₀ L^{-2(k+1)}`
of `1` (the space (6) of CMP 102b on the torus after `k + 1` steps,
`domainRegularSet_univ_subset_smallPlaquetteSet`), the `k`-fold average lies in the
domain of the block average of level `m`, and `U ↦ M^k U` and `U ↦ M (M^k U)` are continuous, if
`L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`, `0 < ε₀`, `432 κ² ε₀ ≤ 1/3` and
`4 (|n| + 1) (d + 1)² ε₀ < 1`. -/
theorem preimage_subset_domain_and_continuousOn (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (m k : ℕ)
    {R : Set (LatticeLink (ι → ZMod (towerSize L N (m + 1 + k))) ι → unitary (Matrix n n ℂ))}
    (hR : R ⊆ smallPlaquetteSet (Pi.single · 1) (ε₀ * levelSpacing L (k + 1) ^ 2)) :
    MapsTo (levelAverage (ι := ι) (n := n) L N (m + 1) k)
        (R.preimage (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := m + 1 + k)))
        (torusSpecialUnitaryBlockAverageDomain L (towerSize L N m)) ∧
      ContinuousOn (levelAverage (ι := ι) (n := n) L N (m + 1) k)
        (R.preimage (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := m + 1 + k))) ∧
      ContinuousOn (fun U ↦ torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) L
          (towerSize L N m) (levelAverage L N (m + 1) k U))
        (R.preimage
          (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := m + 1 + k))) := by
  set a := ε₀ * levelSpacing L (k + 1) ^ 2 with ha_def
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have ha : 0 < a := by
    simp only [ha_def, levelSpacing]
    positivity
  have hka : (L : ℝ) ^ (2 * (0 + k + 1)) * a ≤ ε₀ := by
    simp only [ha_def, levelSpacing]
    rw [inv_pow, ← pow_mul, zero_add, mul_comm (2 : ℕ) (k + 1)]
    rw [mul_comm ε₀, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  obtain ⟨hM, hCont⟩ := mapsTo_levelAverage_and_continuousOn hL (m + 1)
    (hN.trans (Nat.mul_le_mul_left _ (le_towerSize (L := L) (N := N) (m + 1)))) hC hεn ha k 0 hka
  have hsub := preimage_subset_plaquettesWithin (ι := ι) (n := n) (L := L) (N := N) hR
  have hlast : ∀ U ∈ R.preimage
      (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := m + 1 + k)),
      levelAverage L N (m + 1) k U ∈ torusSpecialUnitaryBlockAverageDomain L (towerSize L N m) := by
    intro U hU
    have hU' : levelAverage L N (m + 1) k U ∈
        plaquettesWithin ((plaquetteGrowth ι L)^[k] a) (m + 1) := by
      simpa using hM (hsub hU)
    have hkt : (L : ℝ) ^ (2 * (k + 1)) * a ≤ ε₀ := by simpa using hka
    -- one more step, at level `m`
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hNm : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m :=
      hN.trans (Nat.mul_le_mul_left _ (le_towerSize (L := L) (N := N) m))
    obtain ⟨hpos, h42, hn, hdom⟩ := iterate_plaquetteGrowth_small (ι := ι) (n := n) hL hC hεn ha k
      hkt
    exact (mem_domain_and_plaquettes_le (N' := towerSize L N m) _ (fun p ↦ hU' p)
      hpos hNm h42 hn hdom).1
  refine ⟨hlast, hCont.mono hsub, ?_⟩
  exact continuousOn_torusSpecialUnitaryBlockAverageMap.comp (hCont.mono hsub) hlast

/-! ### The averages of the small-field set of the domains -/

/-- **The averages of a field of the small-field set of the domains have small plaquettes** (T.
Bałaban, CMP 98 (1985), 17, Proposition 1 along the tower, on `domainRegularSet` of CMP 99
(1985), 75, (1.7)–(1.9) and CMP 102b (1985) (2)): if `W` lies in
`domainRegularSet (fun _ ↦ ε₀) εl Ω k` (the constant plaquette thresholds, any link
thresholds `εl`) on the finest level `K`, every plaquette of its average on level `i ≤ K`
(`finestAverage`) is within `2 L^{2(K-i)} ε₀` of `1`, if `L ≥ 2`, the torus of level `i` has
`2 ((2 d + 3) L + 1) ≤ L N_i` (`N_i = L^i N`) and `ε = L^{2(K-i+1)} ε₀` satisfies `432 κ² ε ≤ 1/3`
and `4 (|n| + 1) (d + 1)² ε < 1`, `κ = π (d + 1) (2 d + 3)`. Every plaquette of `W` is within `ε₀`
of `1` (the bound `ε₀ L^{-2j}` of its layer `j`), and `ε₀ > 0` is forced by `W` itself. -/
theorem norm_plaquetteHolonomy_finestAverage_sub_one_le {K : ℕ} (hL : 2 ≤ L) {i : ℕ}
    (hi : i ≤ K) (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N i) {ε₀ : ℝ}
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ (2 * (K - i + 1)) * ε₀) ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 *
      ((L : ℝ) ^ (2 * (K - i + 1)) * ε₀) < 1)
    {εl : ℕ → ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {k : ℕ}
    {W : LevelField ι n L N K} (hW : W ∈
        ((domainRegularSet (Pi.single · 1)
            (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀) εl Ω k
            Set.univ).preimage toUnitaryLevelField))
    (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (finestAverage L N i W) p :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      2 * ((L : ℝ) ^ (2 * (K - i)) * ε₀) := by
  have hL1 : 1 ≤ L := by omega
  -- every plaquette of `W` is within `ε₀ L^{-2j} ≤ ε₀` of `1`
  have hW' : ∀ q, ‖((plaquetteHolonomy (Pi.single · 1) W q : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖ < ε₀ := fun q ↦ by
    have h := (mem_domainRegularSet_univ.1 (Set.mem_preimage.1 hW)).1 q
    beta_reduce at h
    change ‖((plaquetteHolonomy (Pi.single · 1)
      (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (W l)) q : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ < _ at h
    rw [coe_plaquetteHolonomy_toUnitary] at h
    have h1 : levelSpacing L (plaquetteLayer (Pi.single · 1) k Ω q) ≤ 1 := by
      simpa [levelSpacing] using levelSpacing_anti (L := L) hL1 (Nat.zero_le _)
    have h0 := (levelSpacing_pos (NeZero.pos L) (plaquetteLayer (Pi.single · 1) k Ω q)).le
    have hpos := (norm_nonneg _).trans_lt h
    have hε : 0 < ε₀ := by
      nlinarith [sq_nonneg (levelSpacing L (plaquetteLayer (Pi.single · 1) k Ω q))]
    exact h.trans_le (mul_le_of_le_one_right hε.le (pow_le_one₀ h0 h1))
  have hε₀ : 0 < ε₀ := (norm_nonneg _).trans_lt (hW' ⟨0, p.dir1, p.dir2, p.dir1_lt_dir2⟩)
  obtain ⟨k', rfl⟩ : ∃ k', K = i + k' := ⟨K - i, (Nat.add_sub_cancel' hi).symm⟩
  rw [Nat.add_sub_cancel_left] at hC hεn ⊢
  obtain ⟨hM, -⟩ := mapsTo_levelAverage_and_continuousOn (ι := ι) (n := n) (N := N) hL i hN hC
    hεn hε₀ k' 0 (le_of_eq (by rw [zero_add]))
  have key : ∀ (k'' : ℕ) (e : i + k' = i + k''),
      levelAverage L N i k'' (cast (congrArg (LevelField ι n L N) e) W) ∈
        plaquettesWithin ((plaquetteGrowth ι L)^[k'] ε₀) i := by
    intro k'' e
    obtain rfl : k' = k'' := Nat.add_left_cancel e
    rw [cast_eq]
    have h := hM (fun q ↦ (hW' q).le)
    rwa [zero_add] at h
  have hΦ : (plaquetteGrowth ι L)^[k'] ε₀ ≤ 2 * ((L : ℝ) ^ (2 * k') * ε₀) :=
    iterate_sq_add_le_two_mul (by exact_mod_cast hL) (by positivity) hC hε₀.le
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hL1) (by omega)) hε₀.le)
  have hi' : i ≤ i + k' := Nat.le_add_right i k'
  simp only [finestAverage, hi', ↓reduceDIte]
  exact (key (i + k' - i) (Nat.add_sub_cancel' hi').symm p).trans hΦ

/-- **J2 (c): the critical configuration of a measurable choice is measurable** (the contour gauge
at level `m`). The contour gauge of level `m` is measurable (`measurable_contourGaugeFix`); if
`sel` chooses measurably a small field
of level `m + 1 + k` for every `W`, then `W ↦ contourGaugeFix (M^k (sel W))`, the critical
critical configuration on the whole torus, is measurable: `M^k` is continuous on the class of
fields with small plaquettes
(`preimage_subset_domain_and_continuousOn`). -/
theorem measurable_contourGaugeFix_levelAverage (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (m k : ℕ)
    {R : Set (LatticeLink (ι → ZMod (towerSize L N (m + 1 + k))) ι → unitary (Matrix n n ℂ))}
    (hR : R ⊆ smallPlaquetteSet (Pi.single · 1) (ε₀ * levelSpacing L (k + 1) ^ 2))
    {Y : Type*} [MeasurableSpace Y] {sel : Y → LevelField ι n L N (m + 1 + k)}
    (hsel : Measurable sel) (hS : ∀ W, sel W ∈ R.preimage toUnitaryLevelField) :
    Measurable fun W ↦ contourGaugeFix L (towerSize L N m)
      (levelAverage L N (m + 1) k (sel W)) := by
  obtain ⟨-, hCont, -⟩ := preimage_subset_domain_and_continuousOn (ι := ι) (n := n)
    hL hN hε₀ hC hεn m k hR
  have hmeas : Measurable fun W ↦ levelAverage L N (m + 1) k (sel W) :=
    hCont.domRestrict.measurable.comp (hsel.subtype_mk (h := hS))
  exact (measurable_contourGaugeFix (ι := ι) (n := n) (L := L) (N := towerSize L N m)).comp hmeas

/-! ### The Borel critical configurations at every level -/

/-- The Wilson action of a level is continuous. -/
theorem continuous_levelWilsonAction (m : ℕ) :
    Continuous (levelWilsonAction (ι := ι) (n := n) (L := L) (N := N) (m := m)) := by
  have hT : Continuous (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := m)) :=
    continuous_pi fun l ↦
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.comp (continuous_apply l)
  have hE : Continuous (normalizedWilsonEnergy n) := by
    unfold normalizedWilsonEnergy
    fun_prop
  unfold levelWilsonAction EffectiveActionData.plaquetteAction
  refine continuous_finsetSum _ fun p _ ↦ hE.comp ?_
  simp only [plaquetteHolonomy_eq_pathHolonomy]
  exact (continuous_pathHolonomy (G := unitary (Matrix n n ℂ))
    (e := fun x : ι ↦ (Pi.single x 1 : ι → ZMod (towerSize L N m))) p.site
    (plaquetteWord p)).comp hT

/-- **The contour gauge of an averaged minimal configuration is critical** (CMP 109 (2.2)–(2.3)):
the contour gauge of level `m` puts every field in the contour gauge
(`specialUnitaryContourLieMean_contourGaugeFix`), so for every minimal
configuration `U` of `W`, the contour gauge of `M^k U` is `M^k` of the minimal configuration
`w U`, `w` the contour gauge transformation of `M^k U` lifted along the block indices, and all its
averaged contour variables off the centres are `1`. -/
theorem isMinimalConfiguration_contourGaugeFix_levelAverage (m k : ℕ)
    {R : Set (LatticeLink (ι → ZMod (towerSize L N (m + 1 + k))) ι → unitary (Matrix n n ℂ))}
    (hRg : ∀ (u : (ι → ZMod (towerSize L N (m + 1 + k))) → unitary (Matrix n n ℂ)) U,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈ R ↔ U ∈ R) :
      ∀ (W : LevelField ι n L N m) (U : LevelField ι n L N (m + 1 + k)),
        IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) k U)) (R.preimage toUnitaryLevelField) W U →
        ∃ U', IsMinimalConfiguration levelWilsonAction
            (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
              (levelAverage L N (m + 1) k U)) (R.preimage toUnitaryLevelField) W U' ∧
          levelAverage L N (m + 1) k U' =
            contourGaugeFix L (towerSize L N m) (levelAverage L N (m + 1) k U) ∧
          ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
            levelContourVariable L N m
              (contourGaugeFix L (towerSize L N m) (levelAverage L N (m + 1) k U)) x = 1 := by
  intro W U hU
  obtain ⟨hUR, hUM, hUmin⟩ := hU
  have hav : levelAverage L N (m + 1) k
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (contourGauge L (towerSize L N m) (levelAverage L N (m + 1) k U) ∘
          levelIndex L N (m + 1) k) U) =
      contourGaugeFix L (towerSize L N m) (levelAverage L N (m + 1) k U) := by
    rw [levelAverage_gaugeTransform]
    congr 1
    funext z
    exact congrArg (contourGauge L (towerSize L N m) (levelAverage L N (m + 1) k U))
      (levelIndex_levelCenter (L := L) (N := N) (m + 1) k z)
  refine ⟨gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (contourGauge L (towerSize L N m) (levelAverage L N (m + 1) k U) ∘
        levelIndex L N (m + 1) k) U,
    ⟨by rw [Set.mem_preimage, toUnitaryLevelField_gaugeTransform]; exact (hRg _ _).2 hUR, ?_,
      fun U' hU' hM' ↦ ?_⟩, hav,
    fun x hx ↦ specialUnitaryContourLieMean_contourGaugeFix (L := L) (N := towerSize L N m) _ hx⟩
  · beta_reduce
    rw [hav]
    exact (torusSpecialUnitaryBlockAverageMap_contourGaugeFix _).trans hUM
  · rw [levelWilsonAction_gaugeTransform]
    exact hUmin U' hU' hM'

/-- **A Borel choice of minimal configurations of a level from a covariant frame** (the selector
of `exists_measurable_isDomainStepCritical_of_frame`, under its hypotheses): a Borel map with values
in the class (the space (6) of CMP 102b on the torus after `k + 1` steps) chooses, for every coarse
field `W` of level `m` in an open set `E` with a minimal configuration, one of them, if the
minimal configurations of every coarse field of `E` form one orbit
(`exists_measurable_isMinimalConfiguration_of_frame_of_mem`). -/
theorem exists_measurable_isMinimalConfiguration_level_of_frame [Nonempty n] (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (m k : ℕ)
    {𝒢 : Type*} [Group 𝒢] [MeasurableSpace 𝒢] [MeasurableSingletonClass 𝒢]
    (act : 𝒢 → LevelField ι n L N (m + 1 + k) → LevelField ι n L N (m + 1 + k))
    (hact1 : ∀ U, act 1 U = U)
    (hRact : ∀ g U, act g U ∈ ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
        (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) ↔
      U ∈ ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
        (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField))
    (hSact : ∀ g U, U ∈ ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
        (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) →
      levelWilsonAction (act g U) = levelWilsonAction U)
    (hMact : ∀ g U, U ∈ ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
        (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) →
      torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k (act g U)) =
        torusSpecialUnitaryBlockAverageMap L (towerSize L N m) (levelAverage L N (m + 1) k U))
    {E : Set (LevelField ι n L N m)} (hE : IsOpen E)
    (horbit : ∀ W ∈ E, ∀ U U' : LevelField ι n L N (m + 1 + k),
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
          (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) W U →
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
          (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) W U' →
      ∃ g, U' = act g U)
    (frame : LevelField ι n L N (m + 1 + k) → 𝒢) (hcov : ∀ g U, frame (act g U) = frame U * g⁻¹)
    (hframe : Measurable ((((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
        (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
        (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := m + 1 + k)))).domRestrict
          frame)) :
    ∃ sel : LevelField ι n L N m → LevelField ι n L N (m + 1 + k), Measurable sel ∧
      (∀ W, sel W ∈ ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField)) ∧
      ∀ W ∈ E, (∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U) →
        IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W (sel W) := by
  have hRp := domainRegularSet_univ_subset_smallPlaquetteSet
    (X := ι → ZMod (towerSize L N (m + 1 + k))) (A := Matrix n n ℂ) (Pi.single · 1)
    (plaquetteDivergence (Pi.single · 1) 1) L ε₀ (k + 1)
  have hR : IsOpen ((domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
        (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := m + 1 + k))) :=
    (isOpen_domainRegularSet (X := ι → ZMod (towerSize L N (m + 1 + k))) (A := Matrix n n ℂ)
      (Pi.single · 1) (continuous_plaquetteDivergence (Pi.single · 1) 1) L (fun _ ↦ ε₀)
      (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
      (continuous_pi fun l ↦
        Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.comp (continuous_apply l))
  obtain ⟨-, -, hCont⟩ := preimage_subset_domain_and_continuousOn (ι := ι) (n := n)
    hL hN hε₀ hC hεn m k hRp
  have h1 : (1 : LevelField ι n L N (m + 1 + k)) ∈ ((domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) := by
    have e : toUnitaryLevelField (1 : LevelField ι n L N (m + 1 + k)) = 1 := by
      funext l
      simp [toUnitaryLevelField]
    rw [Set.mem_preimage, e]
    exact one_mem_domainRegularSet _ (plaquetteDivergence_one _ 1) (NeZero.pos L) _ _ _
      (fun _ _ ↦ hε₀) fun _ _ ↦ hε₀
  obtain ⟨sel, hsel, hselR, hselmin⟩ := exists_measurable_isMinimalConfiguration_of_frame_of_mem hR
    h1 hCont (continuous_levelWilsonAction (m + 1 + k)) hE act hact1 hRact hSact hMact horbit frame
    hcov hR.measurableSet le_rfl hRact hframe
  exact ⟨sel, hsel, hselR, fun W hWE hW ↦ (hselmin W hWE hW).1⟩

/-- **J2 at every level from a Borel choice of minimal configurations** (the Borel critical
configurations of `IsDomainStepCritical` at `Ω_j = T`, finest level `m + 1 + k`, on a set of
data): if `sel` is Borel, with values in the class, and chooses a minimal configuration of every
coarse field of a set `E` that has one, then the contour gauge of its average, read on the mixed
data through `mixedLevelField`, is Borel and satisfies the critical-configuration clause (in the
form of `isDomainStepCritical_univ_iff`) on the data of `E`
(`measurable_contourGaugeFix_levelAverage`, `isMinimalConfiguration_contourGaugeFix_levelAverage`),
under the smallness of J2 (a). -/
theorem exists_measurable_isDomainStepCritical_of_selection [Nonempty n] (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (m k : ℕ)
    {sel : LevelField ι n L N m → LevelField ι n L N (m + 1 + k)} (hsel : Measurable sel)
    (hselR : ∀ W, sel W ∈ ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField))
    {E : Set (LevelField ι n L N m)}
    (hselmin : ∀ W ∈ E, (∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U) →
        IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W (sel W)) :
    ∃ crit : MixedField ι n L N (m + 1 + k)
        (truncatedDomains (fun _ ↦ Finset.univ) (m + 1 + k - m)) → LevelField ι n L N (m + 1),
      Measurable crit ∧ ∀ W ∈ E,
        (∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U) →
        ∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U ∧
          (fun b ↦ levelAverage L N (m + 1) k U b) = crit (levelMixedField L N m W) ∧
          ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
            levelContourVariable L N m (crit (levelMixedField L N m W)) x = 1 := by
  have hRp := domainRegularSet_univ_subset_smallPlaquetteSet
    (X := ι → ZMod (towerSize L N (m + 1 + k))) (A := Matrix n n ℂ) (Pi.single · 1)
    (plaquetteDivergence (Pi.single · 1) 1) L ε₀ (k + 1)
  refine ⟨(fun W ↦ contourGaugeFix L (towerSize L N m) (levelAverage L N (m + 1) k (sel W))) ∘
      mixedLevelField (K := m + 1 + k) L N (by omega),
    (measurable_contourGaugeFix_levelAverage hL hN hε₀ hC hεn m k hRp hsel hselR).comp
      (measurable_mixedLevelField _), fun W hWE hW ↦ ?_⟩
  obtain ⟨U', hU', hav, hgauge⟩ := isMinimalConfiguration_contourGaugeFix_levelAverage m k
    (fun u U ↦ gaugeTransform_mem_domainRegularSet_iff
      (X := ι → ZMod (towerSize L N (m + 1 + k))) (A := Matrix n n ℂ) (Pi.single · 1)
      (norm_plaquetteDivergence_gaugeTransform (Pi.single · 1) 1) u U) W (sel W)
    (hselmin W hWE hW)
  have e := congrArg (fun V ↦ contourGaugeFix L (towerSize L N m)
    (levelAverage L N (m + 1) k (sel V)))
    (mixedLevelField_levelMixedField (K := m + 1 + k) (L := L) (N := N) (by omega) W)
  exact ⟨U', hU', hav.trans e.symm, fun x hx ↦ (congrArg (fun V : LevelField ι n L N (m + 1) ↦
    levelContourVariable L N m V x = 1) e).mpr (hgauge x hx)⟩

/-- **J2 at every level from a covariant frame** (the Borel critical configurations of
`IsDomainStepCritical` at `Ω_j = T`, finest level `m + 1 + k`): the contour gauge of level `m` being
measurable and putting every field in the contour gauge, if residual gauges `𝒢` act on the fields of
level `m + 1 + k` keeping the class (the space (6) of CMP 102b on the torus after `k + 1` steps,
link observable `D⋆ ∂U`, the class of
`IsDomainStepCritical`), and the action and the constraint on it, the minimal configurations of
every `W` of an open set `E` form one orbit (the form of the uniqueness clause of CMP 102b
Theorem 1; a REDUCTION, the source asserts it on the data with (7) only, `orbit_unique_univ` of
`…LargeField.CriticalWindow`), and a covariant frame `frame (act g U) = frame U * g⁻¹` is
measurable on the class, then the critical-configuration clause of `IsDomainStepCritical` at
`Ω_j = T` has a Borel solution on the data of `E` (read on the coarse fields through
`mixedLevelField`), under the smallness of J2 (a). -/
theorem exists_measurable_isDomainStepCritical_of_frame [Nonempty n] (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (m k : ℕ)
    {𝒢 : Type*} [Group 𝒢] [MeasurableSpace 𝒢] [MeasurableSingletonClass 𝒢]
    (act : 𝒢 → LevelField ι n L N (m + 1 + k) → LevelField ι n L N (m + 1 + k))
    (hact1 : ∀ U, act 1 U = U)
    (hRact : ∀ g U, act g U ∈ ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
        (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) ↔
      U ∈ ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
        (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField))
    (hSact : ∀ g U, U ∈ ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
        (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) →
      levelWilsonAction (act g U) = levelWilsonAction U)
    (hMact : ∀ g U, U ∈ ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
        (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) →
      torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k (act g U)) =
        torusSpecialUnitaryBlockAverageMap L (towerSize L N m) (levelAverage L N (m + 1) k U))
    {E : Set (LevelField ι n L N m)} (hE : IsOpen E)
    (horbit : ∀ W ∈ E, ∀ U U' : LevelField ι n L N (m + 1 + k),
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
          (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) W U →
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
          (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) W U' →
      ∃ g, U' = act g U)
    (frame : LevelField ι n L N (m + 1 + k) → 𝒢) (hcov : ∀ g U, frame (act g U) = frame U * g⁻¹)
    (hframe : Measurable ((((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
        (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
        (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := m + 1 + k)))).domRestrict
          frame)) :
    ∃ crit : MixedField ι n L N (m + 1 + k)
        (truncatedDomains (fun _ ↦ Finset.univ) (m + 1 + k - m)) → LevelField ι n L N (m + 1),
      Measurable crit ∧ ∀ W ∈ E,
        (∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U) →
        ∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U ∧
          (fun b ↦ levelAverage L N (m + 1) k U b) = crit (levelMixedField L N m W) ∧
          ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
            levelContourVariable L N m (crit (levelMixedField L N m W)) x = 1 := by
  obtain ⟨sel, hsel, hselR, hselmin⟩ := exists_measurable_isMinimalConfiguration_level_of_frame hL
    hN hε₀ hC hεn m k act hact1 hRact hSact hMact hE horbit frame hcov hframe
  exact exists_measurable_isDomainStepCritical_of_selection hL hN hε₀ hC hεn m k hsel hselR
    hselmin

/-! ### The axial frame from the block centres -/

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **The axial frame is gauge covariant**: under a gauge transformation `u`, the frame from `y`
at `x` moves by `u y` on the left and `(u x)⁻¹` on the right. -/
theorem _root_.LatticeGauge.baseFrame_gaugeTransform [Fintype ι] {M : ℕ} {G : Type*} [Group G]
    (u : (ι → ZMod M) → G) (U : LatticeLink (ι → ZMod M) ι → G) (y x : ι → ZMod M) :
    baseFrame (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) y x =
      u y * baseFrame U y x * (u x)⁻¹ := by
  rw [baseFrame, pathHolonomy_gaugeTransform, Abelian.pathEnd_axialWord_torusOffset, baseFrame]

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- The axial frame from a site at the site itself is `1`. -/
theorem _root_.LatticeGauge.baseFrame_self [Fintype ι] {M : ℕ} {G : Type*} [Group G]
    (U : LatticeLink (ι → ZMod M) ι → G) (y : ι → ZMod M) : baseFrame U y y = 1 := by
  rw [baseFrame, Abelian.torusOffset_self, axialWord_zero, pathHolonomy_nil]

variable (L N) in
/-- **The block centre of level `m` of a fine site** of level `m + 1 + k`: the fine site of the
centre of the block of level `m` containing it. -/
def levelBlockCentre (m k : ℕ) (x : ι → ZMod (towerSize L N (m + 1 + k))) :
    ι → ZMod (towerSize L N (m + 1 + k)) :=
  levelCenter L N (m + 1) k (torusBlockCenter L (towerSize L N m)
    (torusBlockIndex L (towerSize L N m) (levelIndex L N (m + 1) k x)))

omit [Fintype ι] [LinearOrder ι] in
/-- The block centre of a centre is itself. -/
theorem levelBlockCentre_levelCenter (m k : ℕ) (z : ι → ZMod (towerSize L N m)) :
    levelBlockCentre L N m k (levelCenter L N (m + 1) k (torusBlockCenter L (towerSize L N m) z)) =
      levelCenter L N (m + 1) k (torusBlockCenter L (towerSize L N m) z) := by
  have h : levelIndex L N (m + 1) k (levelCenter L N (m + 1) k
      (torusBlockCenter L (towerSize L N m) z)) = torusBlockCenter L (towerSize L N m) z :=
    levelIndex_levelCenter _ _ _
  exact congrArg (levelCenter L N (m + 1) k ∘ torusBlockCenter L (towerSize L N m))
    ((congrArg (torusBlockIndex L (towerSize L N m)) h).trans
      (torusBlockIndex_torusBlockCenter z))

/-- **A Borel choice of minimal configurations of a level from the orbit clause** (the selector of
`exists_measurable_isDomainStepCritical_of_orbit_unique`): if the minimal configurations of every
coarse field of level `m` in an open set `E` form one orbit of the gauge transformations equal to
`1` at the centres of the blocks of level `m` (the form of the uniqueness clause of CMP 102b
Theorem 1 on `k + 1` levels; a REDUCTION, the source asserts it on the data with (7) only), a
Borel map with values in the class chooses one of them for every coarse field of `E` that has one
(the axial
frame `baseFrame` from the block centre of level `m`,
`exists_measurable_isMinimalConfiguration_level_of_frame`). -/
theorem exists_measurable_isMinimalConfiguration_level_of_orbit_unique [Nonempty n] (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (m k : ℕ)
    {E : Set (LevelField ι n L N m)} (hE : IsOpen E)
    (horbit : ∀ W ∈ E, ∀ U U' : LevelField ι n L N (m + 1 + k),
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U →
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U' →
      ∃ u : (ι → ZMod (towerSize L N (m + 1 + k))) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (levelCenter L N (m + 1) k (torusBlockCenter L (towerSize L N m) z)) = 1) ∧
        U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) :
    ∃ sel : LevelField ι n L N m → LevelField ι n L N (m + 1 + k), Measurable sel ∧
      (∀ W, sel W ∈ ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField)) ∧
      ∀ W ∈ E, (∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U) →
        IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W (sel W) := by
  -- the residual gauges: `1` at the centres of the blocks of level `m`
  let H : Subgroup ((ι → ZMod (towerSize L N (m + 1 + k))) → Matrix.specialUnitaryGroup n ℂ) :=
    { carrier := {u | ∀ z, u (levelCenter L N (m + 1) k (torusBlockCenter L (towerSize L N m) z))
        = 1}
      mul_mem' := fun {a b} ha hb z ↦ by
        change a _ * b _ = 1
        rw [ha z, hb z, one_mul]
      one_mem' := fun z ↦ rfl
      inv_mem' := fun {a} ha z ↦ by
        change (a _)⁻¹ = 1
        rw [ha z, inv_one] }
  have hcen : ∀ g : H, ∀ x, (g : _ → Matrix.specialUnitaryGroup n ℂ)
      (levelBlockCentre L N m k x) = 1 := fun g x ↦
    g.2 (torusBlockIndex L (towerSize L N m) (levelIndex L N (m + 1) k x))
  -- the frame
  let frame : LevelField ι n L N (m + 1 + k) → H := fun U ↦
    ⟨fun x ↦ baseFrame U (levelBlockCentre L N m k x) x, fun z ↦ by
      change baseFrame U (levelBlockCentre L N m k _) _ = 1
      rw [levelBlockCentre_levelCenter, baseFrame_self]⟩
  let act : H → LevelField ι n L N (m + 1 + k) → LevelField ι n L N (m + 1 + k) :=
    fun g U ↦ gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U
  have hcov : ∀ g U, frame (act g U) = frame U * g⁻¹ := fun g U ↦ by
    apply Subtype.ext
    funext x
    change baseFrame (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (g : _ → Matrix.specialUnitaryGroup n ℂ) U) (levelBlockCentre L N m k x) x =
        baseFrame U (levelBlockCentre L N m k x) x * ((g : _ → _) x)⁻¹
    rw [baseFrame_gaugeTransform, hcen g x, one_mul]
  have hframe : Continuous frame := by
    refine Continuous.subtype_mk (continuous_pi fun x ↦ ?_) _
    exact continuous_pathHolonomy (G := Matrix.specialUnitaryGroup n ℂ) _ _
  refine exists_measurable_isMinimalConfiguration_level_of_frame hL hN hε₀ hC hεn m k (𝒢 := H)
    act
    (fun U ↦ gaugeTransform_one _ _ U)
    (fun g U ↦ gaugeTransform_mem_preimage_domainRegularSet_iff
      (norm_plaquetteDivergence_gaugeTransform _ 1) _ U)
    (fun g U _ ↦ levelWilsonAction_gaugeTransform _ U) (fun g U _ ↦ ?_) hE ?_ frame hcov
    (hframe.comp continuous_subtype_val).measurable
  · have key : ∀ (u : (ι → ZMod (L * towerSize L N m)) → Matrix.specialUnitaryGroup n ℂ)
        (V : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix.specialUnitaryGroup n ℂ),
        (∀ z, u (torusBlockCenter L (towerSize L N m) z) = 1) →
        torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) =
        torusSpecialUnitaryBlockAverageMap L (towerSize L N m) V := fun u V hu ↦ by
      rw [torusSpecialUnitaryBlockAverageMap_gaugeTransform,
        show u ∘ torusBlockCenter L (towerSize L N m) = 1 from funext hu, gaugeTransform_one]
    change torusSpecialUnitaryBlockAverageMap L (towerSize L N m) (levelAverage L N (m + 1) k
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (g : _ → Matrix.specialUnitaryGroup n ℂ) U)) = _
    rw [levelAverage_gaugeTransform]
    exact key _ _ g.2
  · intro W hW U U' hU hU'
    obtain ⟨u, hu, rfl⟩ := horbit W hW U U' hU hU'
    exact ⟨⟨u, hu⟩, rfl⟩

/-- **J2 at every level from the orbit clause** (the Borel critical configurations of
`IsDomainStepCritical` at `Ω_j = T` at every `k`, on a set of data; a REDUCTION of the D2 clause,
NOT the source statement): under the smallness of J2 (a), if the minimal configurations of every
coarse field of level `m` in an open set `E` form one orbit of the gauge transformations equal to
`1` at the centres of the blocks of level `m`, the critical-configuration clause of
`IsDomainStepCritical` at `Ω_j = T` has a Borel solution on the data of `E`. CMP 102b Theorem 1
asserts the clause on the data with (7) at `ε₁ ≤ a₁`, for `B₃ε₁ ≤ ε₀ ≤ a₀`, only (on the coarse
fields with (7): `orbit_unique_univ`, `…LargeField.CriticalWindow`). The frame is the
axial frame `baseFrame` from the block centre of level `m` (CMP 98 (1985), 17, the gauge
`V₀ = V^{v₀}`): it is covariant (`baseFrame_gaugeTransform`), `1` at the centres
(`baseFrame_self`) and continuous. The Borel graph is that of the frame-fixed minimal
configurations, whose sections are singletons, so its projection is Borel (Lusin–Souslin); every
intermediate average stays in its block-average domain (J2 (a)). -/
theorem exists_measurable_isDomainStepCritical_of_orbit_unique [Nonempty n] (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (m k : ℕ)
    {E : Set (LevelField ι n L N m)} (hE : IsOpen E)
    (horbit : ∀ W ∈ E, ∀ U U' : LevelField ι n L N (m + 1 + k),
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U →
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U' →
      ∃ u : (ι → ZMod (towerSize L N (m + 1 + k))) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (levelCenter L N (m + 1) k (torusBlockCenter L (towerSize L N m) z)) = 1) ∧
        U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) :
    ∃ crit : MixedField ι n L N (m + 1 + k)
        (truncatedDomains (fun _ ↦ Finset.univ) (m + 1 + k - m)) → LevelField ι n L N (m + 1),
      Measurable crit ∧ ∀ W ∈ E,
        (∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U) →
        ∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U ∧
          (fun b ↦ levelAverage L N (m + 1) k U b) = crit (levelMixedField L N m W) ∧
          ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
            levelContourVariable L N m (crit (levelMixedField L N m W)) x = 1 := by
  obtain ⟨sel, hsel, hselR, hselmin⟩ :=
    exists_measurable_isMinimalConfiguration_level_of_orbit_unique hL hN hε₀ hC hεn m k hE horbit
  exact exists_measurable_isDomainStepCritical_of_selection hL hN hε₀ hC hεn m k hsel hselR
    hselmin

/-- **BOREL-X, the family of critical configurations** (research note RS14 §10.3; a REDUCTION of
the D2 clause of CMP 102b Theorem 1, NOT the source statement): on every torus with
`L N ≥ 2 ((2 d + 3) L + 1)`, for every admissible `ε₀` and every finest level `K`, if at every
step `m < K` of the tower the minimal configurations of every coarse field of an open set `E m`
form one orbit of the gauge transformations equal to `1` at the block centres, there is a family
of Borel critical configurations of the mixed data of the whole torus: the critical-configuration
clause of `IsDomainStepCritical ε₀ (fun _ ↦ univ) m (crit m)` (CMP 109 (2.2)–(2.3) at `Ω_j = T`,
in the form of `isDomainStepCritical_univ_iff`) holds on the data of `E m` for every `m < K`
(`exists_measurable_isDomainStepCritical_of_orbit_unique` at every step). CMP 102b asserts the
clause only on the data with (7) at `ε₁ ≤ a₁`, for `B₃ε₁ ≤ ε₀ ≤ a₀` (on the coarse fields with (7):
`orbit_unique_univ`, `…LargeField.CriticalWindow`). No tolerance: the contour
gauge is the Lie-mean one, Borel on every torus (`measurable_contourGaugeFix`). -/
theorem exists_measurable_domainStepCriticalFamily_of_orbit_unique [Nonempty n]
    (hL : 2 ≤ L) :
    ∀ (N : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → ∀ ε₀ : ℝ, 0 < ε₀ →
      432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
      4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1 → ∀ K : ℕ,
      ∀ E : (m : ℕ) → Set (LevelField ι n L N m), (∀ m, IsOpen (E m)) →
      (∀ m < K, ∀ W ∈ E m, ∀ U U' : LevelField ι n L N (m + 1 + (K - (m + 1))),
        IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) (K - (m + 1)) U))
          ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (K - (m + 1) + 1) Set.univ).preimage
              toUnitaryLevelField) W U →
        IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) (K - (m + 1)) U))
          ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (K - (m + 1) + 1) Set.univ).preimage
              toUnitaryLevelField) W U' →
        ∃ u : (ι → ZMod (towerSize L N (m + 1 + (K - (m + 1))))) →
            Matrix.specialUnitaryGroup n ℂ,
          (∀ z, u (levelCenter L N (m + 1) (K - (m + 1))
            (torusBlockCenter L (towerSize L N m) z)) = 1) ∧
          U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) →
      ∃ crit : (m : ℕ) → MixedField ι n L N K (truncatedDomains (fun _ ↦ Finset.univ) (K - m)) →
          LevelField ι n L N (m + 1),
        ∀ m < K, Measurable (crit m) ∧ ∀ W ∈ E m,
          (∃ U, IsMinimalConfiguration levelWilsonAction
            (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
              (levelAverage L N (m + 1) (K - (m + 1)) U))
            ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (K - (m + 1) + 1) Set.univ).preimage
              toUnitaryLevelField) W U) →
          ∃ U, IsMinimalConfiguration levelWilsonAction
            (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
              (levelAverage L N (m + 1) (K - (m + 1)) U))
            ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (K - (m + 1) + 1) Set.univ).preimage
              toUnitaryLevelField) W U ∧
            (fun b ↦ levelAverage L N (m + 1) (K - (m + 1)) U b) =
              crit m (levelMixedField L N m W) ∧
            ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
              levelContourVariable L N m (crit m (levelMixedField L N m W)) x = 1 := by
  intro N _ hN ε₀ hε₀ hC hεn K E hE horbit
  have hex : ∀ m, ∃ crit : MixedField ι n L N K (truncatedDomains (fun _ ↦ Finset.univ) (K - m)) →
      LevelField ι n L N (m + 1), m < K → Measurable crit ∧ ∀ W ∈ E m,
        (∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) (K - (m + 1)) U))
          ((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
            (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (K - (m + 1) + 1) Set.univ).preimage
            toUnitaryLevelField) W U) →
        ∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) (K - (m + 1)) U))
          ((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
            (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (K - (m + 1) + 1) Set.univ).preimage
            toUnitaryLevelField) W U ∧
          (fun b ↦ levelAverage L N (m + 1) (K - (m + 1)) U b) = crit (levelMixedField L N m W) ∧
          ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
            levelContourVariable L N m (crit (levelMixedField L N m W)) x = 1 := fun m ↦ by
    by_cases hm : m < K
    · have hm' := horbit m hm
      generalize hj : K - (m + 1) = j at hm' ⊢
      obtain rfl : K = m + 1 + j := by omega
      obtain ⟨crit, hcrit⟩ := exists_measurable_isDomainStepCritical_of_orbit_unique (N := N) hL hN
        hε₀ hC hεn m j (hE m) hm'
      exact ⟨crit, fun _ ↦ hcrit⟩
    · exact ⟨fun _ ↦ 1, fun h ↦ absurd h hm⟩
  choose crit hcrit using hex
  exact ⟨crit, fun m hm ↦ hcrit m hm⟩

/-! ### D2: the chosen critical configuration of the whole torus is Borel under the orbit clause

`domainStepCritical` reads one minimal configuration of the region problem by `Classical.choose`.
Without a uniqueness statement its value is not determined by the axioms on data with several
minimal configurations of different contour-gauge-fixed averages, so no measurability of it can be
proved there (any proof would hold for every value of the choice). On the data `E` of the orbit
clause (CMP 102b Theorem 1 asserts it on the data with (7) only; `orbit_unique_univ`) the
choice does not matter: every critical configuration of the whole torus is the contour gauge of
the average of any minimal configuration
(`IsDomainStepCritical.eq_contourGaugeFix_of_orbit_unique`), and `domainStepCritical` restricted
to those data is Borel (`measurable_domainStepCritical_univ_of_orbit_unique`). These are REDUCTIONS
to the clause on `E`, NOT the source statement. -/

/-- **`levelMixedField` inverts `mixedLevelField`**: the mixed data of the whole torus after
`K - m` steps retain no bond off level `m`. -/
theorem levelMixedField_mixedLevelField {K m : ℕ} (hm : m ≤ K)
    (Φ : MixedField ι n L N K (truncatedDomains (fun _ ↦ Finset.univ) (K - m))) :
    levelMixedField L N m (mixedLevelField L N hm Φ) = Φ := by
  funext i b
  by_cases h : (i : ℕ) = m
  · obtain ⟨i, hi⟩ := i
    simp only at h
    subst h
    simp [levelMixedField, mixedLevelField]
  · exfalso
    have key : ∀ z, z ∈ levelSites L N K
        (truncatedDomains (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) (K - m))
          i → False := by
      intro z hz
      obtain ⟨x, hx, -⟩ := Finset.mem_image.1 hz
      have hl := (Finset.mem_filter.1 hx).2
      rw [layer_truncatedDomains_univ (by omega)] at hl
      have := i.2
      omega
    exact ((mem_retainedBonds).1 b.2).1.elim (key _) (key _)

/-- **The region problem of the whole torus is the minimal-configuration problem of the level**:
at the data `levelMixedField W`, a finest field is a minimiser of the region problem of
`IsDomainStepCritical` iff it is a minimal configuration of `W` in the class (the space (6) of
CMP 102b on the torus after `k + 1` steps). -/
theorem isDomainMinimiser_levelMixedField_iff {ε₀ : ℝ} {m k : ℕ} (W : LevelField ι n L N m)
    (U : LevelField ι n L N (m + 1 + k)) :
    IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains (fun _ ↦ Finset.univ) (m + 1 + k - m))
        (m + 1 + k - m)
        (truncatedDomains
          (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N (m + 1 + k)))))
          (m + 1 + k - m) 0 : Set (ι → ZMod (towerSize L N (m + 1 + k))))
      (levelMixedField L N m W) U ↔
    IsMinimalConfiguration levelWilsonAction
      (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
        (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
          (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
          toUnitaryLevelField) W U := by
  have hS : ((domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (truncatedDomains (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N (m + 1 + k)))))
        (m + 1 + k - m)) (m + 1 + k - m) Set.univ).preimage toUnitaryLevelField :
        Set (LevelField ι n L N (m + 1 + k))) = (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField := by
    rw [domainRegularSet_truncatedDomains_self, show m + 1 + k - m = k + 1 by omega]
  simp only [IsDomainMinimiser, IsMinimalConfiguration, coe_truncatedDomains_univ_zero,
    domainWilsonAction_univ, hS, mixedData_truncatedDomains_univ_eq_levelMixedField_iff]

/-- **Under the orbit clause every critical configuration of the whole torus is the contour gauge
of the average of any minimal configuration** (CMP 109 (2.2)–(2.3) at `Ω_j = T`; the choice in
`domainStepCritical` does not matter there): if the minimal configurations of every coarse field
of level `m` in a set `E` form one orbit of the gauge transformations equal to `1` at the centres
of the blocks of level `m` (the form of the clause of CMP 102b Theorem 1, which the source
asserts on the data with (7) only), and `crit` is critical, then for every `W ∈ E` and minimal
configuration `U` of `W`, `crit (levelMixedField W) = contourGaugeFix (M^k U)`: the critical
average is a gauge transform of `M^k U` by a transformation `1` at the block centres, in the
contour gauge (`eq_contourGaugeFix`). -/
theorem IsDomainStepCritical.eq_contourGaugeFix_of_orbit_unique {ε₀ : ℝ} {m k : ℕ}
    {crit : MixedField ι n L N (m + 1 + k) (truncatedDomains (fun _ ↦ Finset.univ) (m + 1 + k - m))
      → LevelField ι n L N (m + 1)}
    (hcrit : IsDomainStepCritical ε₀ (fun _ ↦ Finset.univ) m crit)
    {E : Set (LevelField ι n L N m)}
    (horbit : ∀ W ∈ E, ∀ U U' : LevelField ι n L N (m + 1 + k),
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
          (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) W U →
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
          (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) W U' →
      ∃ u : (ι → ZMod (towerSize L N (m + 1 + k))) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (levelCenter L N (m + 1) k (torusBlockCenter L (towerSize L N m) z)) = 1) ∧
        U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
    (W : LevelField ι n L N m) (hW : W ∈ E) (U : LevelField ι n L N (m + 1 + k))
    (hU : IsMinimalConfiguration levelWilsonAction
      (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
        (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
          (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
          toUnitaryLevelField) W U) :
    crit (levelMixedField L N m W) =
      contourGaugeFix L (towerSize L N m) (levelAverage L N (m + 1) k U) := by
  obtain ⟨U', hU', hav, hgauge⟩ := (isDomainStepCritical_univ_iff crit).1 hcrit W ⟨U, hU⟩
  obtain ⟨u, hu, rfl⟩ := horbit W hW U U' hU hU'
  have e : crit (levelMixedField L N m W) = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (u ∘ levelCenter L N (m + 1) k)
        (levelAverage L N (m + 1) k U) :=
    hav.symm.trans (levelAverage_gaugeTransform (m + 1) k u U)
  refine e.trans (eq_contourGaugeFix _ _ (fun z ↦ hu z) fun x hx ↦ ?_)
  have h := hgauge x hx
  rw [e] at h
  exact h

open Classical in
/-- **Under the orbit clause the chosen critical configuration of the whole torus is the contour
gauge of the average of any selected minimal configuration**, on the data of the clause: for a
choice `sel` of minimal configurations (one for every coarse field `W` of `E` that has one),
`domainStepCritical` at the data of `W ∈ E` is `contourGaugeFix (M^k (sel W))` if `sel W` is
minimal for `W`, and `1` otherwise (then `W` has no minimal configuration). -/
theorem domainStepCritical_levelMixedField_of_orbit_unique {ε₀ : ℝ} {m k : ℕ}
    {E : Set (LevelField ι n L N m)}
    (horbit : ∀ W ∈ E, ∀ U U' : LevelField ι n L N (m + 1 + k),
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
          (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) W U →
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
          (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) W U' →
      ∃ u : (ι → ZMod (towerSize L N (m + 1 + k))) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (levelCenter L N (m + 1) k (torusBlockCenter L (towerSize L N m) z)) = 1) ∧
        U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
    {sel : LevelField ι n L N m → LevelField ι n L N (m + 1 + k)}
    (hselmin : ∀ W ∈ E, (∃ U, IsMinimalConfiguration levelWilsonAction
      (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
        (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
          (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
          toUnitaryLevelField) W U) →
      IsMinimalConfiguration levelWilsonAction
      (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
        (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
          (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
          toUnitaryLevelField) W (sel W))
    (W : LevelField ι n L N m) (hWE : W ∈ E) :
    domainStepCritical L N (ι := ι) (n := n) (K := m + 1 + k) ε₀ (fun _ ↦ Finset.univ) m
        (levelMixedField L N m W) =
      if IsMinimalConfiguration levelWilsonAction
      (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
        (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
          (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
          toUnitaryLevelField) W (sel W) then
        contourGaugeFix L (towerSize L N m) (levelAverage L N (m + 1) k (sel W))
      else 1 := by
  split_ifs with hW
  · exact IsDomainStepCritical.eq_contourGaugeFix_of_orbit_unique
      (isDomainStepCritical_univ (m + 1 + k) ε₀ m (by omega)) horbit W hWE (sel W) hW
  · have hne : ¬ ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ)
        (Pi.single · 1) 1) (fun _ ↦ ε₀) (fun _ ↦ ε₀)
        (truncatedDomains (fun _ ↦ Finset.univ) (m + 1 + k - m)) (m + 1 + k - m)
        (truncatedDomains
          (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N (m + 1 + k)))))
          (m + 1 + k - m) 0 : Set (ι → ZMod (towerSize L N (m + 1 + k))))
        (levelMixedField L N m W) U := fun ⟨U, hU⟩ ↦
      hW (hselmin W hWE ⟨U, (isDomainMinimiser_levelMixedField_iff W U).1 hU⟩)
    unfold domainStepCritical
    exact dite_eq_right hne

section Generic

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [PerfectlyNormalSpace X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y] [MeasurableEq Y]

/-- **The data at which a Borel selector is minimal form a Borel set**: the preimage of the Borel
set of pairs (`measurableSet_setOf_isMinimalConfiguration_of_continuousOn`) under
`W ↦ (W, sel W)`. -/
theorem measurableSet_setOf_isMinimalConfiguration_apply {R : Set X} (hR : IsOpen R)
    {M : X → Y} (hM : ContinuousOn M R) {S : X → ℝ} (hS : Continuous S) {sel : Y → X}
    (hsel : Measurable sel) : MeasurableSet {W | IsMinimalConfiguration S M R W (sel W)} :=
  (measurableSet_setOf_isMinimalConfiguration_of_continuousOn hR hM hS).preimage
    (measurable_id.prodMk hsel)

end Generic

open Classical in
/-- **A Borel branch on a Borel set, read through a Borel map, is Borel**:
`a ↦ if p (g a) then f (g a) else c`. -/
theorem measurable_ite_comp_of_measurableSet {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {p : β → Prop} (hp : MeasurableSet {b | p b})
    {g : α → β} (hg : Measurable g) {f : β → γ} (hf : Measurable f) (c : γ) :
    Measurable fun a ↦ if p (g a) then f (g a) else c :=
  Measurable.ite (hp.preimage hg) (hf.comp hg) measurable_const

/-- **The coarse fields at which a Borel selector is minimal form a Borel set**
(`measurableSet_setOf_isMinimalConfiguration_of_continuousOn` along `W ↦ (W, sel W)`). -/
theorem measurableSet_setOf_isMinimalConfiguration_sel (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (m k : ℕ)
    {sel : LevelField ι n L N m → LevelField ι n L N (m + 1 + k)} (hsel : Measurable sel) :
    MeasurableSet {W : LevelField ι n L N m | IsMinimalConfiguration levelWilsonAction
      (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
        (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
          (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
          toUnitaryLevelField) W (sel W)} := by
  have hRp := domainRegularSet_univ_subset_smallPlaquetteSet
    (X := ι → ZMod (towerSize L N (m + 1 + k))) (A := Matrix n n ℂ) (Pi.single · 1)
    (plaquetteDivergence (Pi.single · 1) 1) L ε₀ (k + 1)
  have hR : IsOpen ((domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
        (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := m + 1 + k))) :=
    (isOpen_domainRegularSet (X := ι → ZMod (towerSize L N (m + 1 + k))) (A := Matrix n n ℂ)
      (Pi.single · 1) (continuous_plaquetteDivergence (Pi.single · 1) 1) L (fun _ ↦ ε₀)
      (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
      (continuous_pi fun l ↦
        Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.comp (continuous_apply l))
  have hCont := (preimage_subset_domain_and_continuousOn (ι := ι) (n := n)
    hL hN hε₀ hC hεn m k hRp).2.2
  have h := measurableSet_setOf_isMinimalConfiguration_apply hR hCont
    (continuous_levelWilsonAction (m + 1 + k)) hsel
  exact h

open Classical in
/-- **The critical configuration of a Borel selector, `1` off the data it does not solve, is
Borel**: for a Borel choice `sel` of fields of the class, the map sending the mixed data of the
whole torus to `contourGaugeFix (M^k (sel W))` when `sel W` is minimal for `W = mixedLevelField Φ`,
and to `1` otherwise, is Borel: the set where `sel` is minimal is Borel
(`measurableSet_setOf_isMinimalConfiguration_of_continuousOn`) and the contour gauge of the
average is Borel (`measurable_contourGaugeFix_levelAverage`). -/
theorem measurable_ite_contourGaugeFix_levelAverage (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (m k : ℕ)
    {sel : LevelField ι n L N m → LevelField ι n L N (m + 1 + k)} (hsel : Measurable sel)
    (hselR : ∀ W, sel W ∈ ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
          (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
          toUnitaryLevelField)) (hm : m ≤ m + 1 + k) :
    Measurable fun Φ ↦ (if IsMinimalConfiguration levelWilsonAction
      (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
        (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
          (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage
          toUnitaryLevelField) (mixedLevelField L N hm Φ) (sel (mixedLevelField L N hm Φ)) then
        contourGaugeFix L (towerSize L N m)
          (levelAverage L N (m + 1) k (sel (mixedLevelField L N hm Φ)))
      else 1 : LevelField ι n L N (m + 1)) := by
  have hRp := domainRegularSet_univ_subset_smallPlaquetteSet
    (X := ι → ZMod (towerSize L N (m + 1 + k))) (A := Matrix n n ℂ) (Pi.single · 1)
    (plaquetteDivergence (Pi.single · 1) 1) L ε₀ (k + 1)
  have hE := measurableSet_setOf_isMinimalConfiguration_sel hL hN hε₀ hC hεn m k hsel
  have hcm := measurable_contourGaugeFix_levelAverage hL hN hε₀ hC hεn m k hRp hsel hselR
  have h := measurable_ite_comp_of_measurableSet hE (measurable_mixedLevelField hm) hcm 1
  exact h

open Classical in
/-- **D2 at `Ω_j = T`: the chosen critical configuration is Borel on the data of the orbit
clause** (a REDUCTION of the D2 clause of CMP 102b Theorem 1, NOT the source statement): on
every torus with `L N ≥ 2 ((2 d + 3) L + 1)`, for every admissible `ε₀`, if the minimal
configurations of every coarse field of level `m` in an open set `E` form one orbit of the gauge
transformations equal to `1` at the centres of the blocks of level `m`, then `domainStepCritical`
of the whole torus, finest level `m + 1 + k`, restricted to the data of `E` (extended by `1`) is a
Borel function of the mixed data. On the data of `E` it is `1` off a Borel set (the data at which
a Borel selector, `exists_measurable_isMinimalConfiguration_level_of_orbit_unique`, is minimal,
`measurableSet_setOf_isMinimalConfiguration_of_continuousOn`), and there the contour gauge of the
average of the selected one (`IsDomainStepCritical.eq_contourGaugeFix_of_orbit_unique`,
`isDomainStepCritical_univ`), Borel by `measurable_contourGaugeFix_levelAverage`. CMP 102b
asserts the clause only on the data with (7) at `ε₁ ≤ a₁`, for `B₃ε₁ ≤ ε₀ ≤ a₀` (on the coarse
fields with (7): `orbit_unique_univ`, `…LargeField.CriticalWindow`; the theorem on every domain
sequence is `measurable_domainStepCritical_window` there). Off
those data the value of the choice is not determined by the axioms (several minimal
configurations of different contour-gauge-fixed averages), and its measurability there is not
provable. -/
theorem measurable_domainStepCritical_univ_of_orbit_unique [Nonempty n] (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (m k : ℕ)
    {E : Set (LevelField ι n L N m)} (hE : IsOpen E)
    (horbit : ∀ W ∈ E, ∀ U U' : LevelField ι n L N (m + 1 + k),
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
          (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) W U →
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
          (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) W U' →
      ∃ u : (ι → ZMod (towerSize L N (m + 1 + k))) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (levelCenter L N (m + 1) k (torusBlockCenter L (towerSize L N m) z)) = 1) ∧
        U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) :
    Measurable fun Φ ↦ if mixedLevelField L N (by omega : m ≤ m + 1 + k) Φ ∈ E then
      domainStepCritical L N (ι := ι) (n := n) (K := m + 1 + k) ε₀ (fun _ ↦ Finset.univ) m Φ
      else 1 := by
  have key := exists_measurable_isMinimalConfiguration_level_of_orbit_unique hL hN hε₀ hC hεn m k
    hE horbit
  refine key.elim fun sel hs ↦ ?_
  have hm : m ≤ m + 1 + k := by omega
  have hite := measurable_ite_contourGaugeFix_levelAverage hL hN hε₀ hC hεn m k hs.1 hs.2.1 hm
  have hEm : MeasurableSet {Φ | mixedLevelField (ι := ι) (n := n) L N hm Φ ∈ E} :=
    hE.measurableSet.preimage (measurable_mixedLevelField hm)
  obtain ⟨f, hf, hfe⟩ : ∃ f : MixedField ι n L N (m + 1 + k)
      (truncatedDomains (fun _ ↦ Finset.univ) (m + 1 + k - m)) → LevelField ι n L N (m + 1),
      Measurable f ∧ ∀ Φ, mixedLevelField L N hm Φ ∈ E →
        domainStepCritical L N (ι := ι) (n := n) (K := m + 1 + k) ε₀ (fun _ ↦ Finset.univ) m Φ =
          f Φ := by
    refine ⟨_, hite, fun Φ hΦ ↦ ?_⟩
    have h := domainStepCritical_levelMixedField_of_orbit_unique horbit hs.2.2
      (mixedLevelField L N hm Φ) hΦ
    rwa [levelMixedField_mixedLevelField hm Φ] at h
  have e : (fun Φ ↦ if mixedLevelField L N hm Φ ∈ E then
      domainStepCritical L N (ι := ι) (n := n) (K := m + 1 + k) ε₀ (fun _ ↦ Finset.univ) m Φ
      else 1) = fun Φ ↦ if mixedLevelField L N hm Φ ∈ E then f Φ else 1 := by
    funext Φ
    by_cases hΦ : mixedLevelField L N hm Φ ∈ E
    · exact if_congr Iff.rfl (hfe Φ hΦ) rfl
    · exact (ite_eq_right hΦ).trans (ite_eq_right hΦ).symm
  rw [e]
  exact Measurable.ite hEm hf measurable_const

end LatticeGauge.LargeField
