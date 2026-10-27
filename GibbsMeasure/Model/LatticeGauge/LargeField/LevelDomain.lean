/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalSelection
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquetteSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound

/-!
# The iterated averages of a small field stay in the domains of the block averages

The constraint of `IsStepCritical` at level `m` and step `k` is `M (M^k U) = W`, with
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
* `levelSmallFieldSet_subset_domain_and_continuousOn`: **J2 (a).** On
  `levelSmallFieldSet L N ε₀ (k + 1)` (plaquettes within `ε₀ L^{-2(k+1)}`), `M^k U` lies in the
  domain of `M`, and `U ↦ M (M^k U)` and `U ↦ M^k U` are continuous.
* `eventually_measurable_contourGaugeFix_levelAverage`: **J2 (c), the contour gauge at level
  `m`.** For small `r`, `ε`, if `sel` is a measurable choice of small fields, the critical
  configuration `W ↦ contourGaugeFix (M^k (sel W))` of `IsStepCritical` is measurable.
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
into the plaquettes within `Φ^{s+k}(a)`, if `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`,
`432 κ² ε₀ ≤ 1/3`, `4 (|n| + 1) (d + 1)² ε₀ < 1`, `0 < a` and `L^{2(s+k+1)} a ≤ ε₀`. -/
theorem mapsTo_levelAverage_and_continuousOn (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {ε₀ a : ℝ}
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (ha : 0 < a) (m k s : ℕ) (hk : (L : ℝ) ^ (2 * (s + k + 1)) * a ≤ ε₀) :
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
    have hNk : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N (m + k) :=
      hN.trans (Nat.mul_le_mul_left _ (le_towerSize (L := L) (N := N) (m + k)))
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
    · rw [levelAverage_succ]
      have := ihM (hstep U hU).2
      rwa [show s + 1 + k = s + (k + 1) by omega] at this
    · have hA : ContinuousOn (torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) L
          (towerSize L N (m + k)))
          (plaquettesWithin ((plaquetteGrowth ι L)^[s] a) (m + (k + 1))) :=
        continuousOn_torusSpecialUnitaryBlockAverageMap.mono fun U hU ↦ (hstep U hU).1
      exact ihC.comp hA fun U hU ↦ (hstep U hU).2

/-! ### The small-field set of a level -/

omit [NeZero L] [NeZero N] in
/-- **The small-field set lies in the plaquettes within `ε₀ η²`.** -/
theorem levelSmallFieldSet_subset_plaquettesWithin {ε₀ : ℝ} {p m : ℕ} :
    levelSmallFieldSet (ι := ι) (n := n) L N ε₀ p (m := m) ⊆
      plaquettesWithin (ε₀ * levelSpacing L p ^ 2) m := fun U hU q ↦ by
  have h := (smallFieldSet_subset_smallPlaquetteSet _ _ hU) q
  have e := coe_plaquetteHolonomy_toUnitary U q (Pi.single · 1)
  change ‖((plaquetteHolonomy (Pi.single · 1)
    (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l)) q : unitary (Matrix n n ℂ)) :
      Matrix n n ℂ) - 1‖ < ε₀ * levelSpacing L p ^ 2 at h
  rw [e] at h
  exact h.le

/-- **J2 (a)**: on the small-field set of level `m + 1 + k`, the `k`-fold average lies in the
domain of the block average of level `m`, and `U ↦ M^k U` and `U ↦ M (M^k U)` are continuous, if
`L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`, `0 < ε₀`, `432 κ² ε₀ ≤ 1/3` and
`4 (|n| + 1) (d + 1)² ε₀ < 1`. -/
theorem levelSmallFieldSet_subset_domain_and_continuousOn (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (m k : ℕ) :
    MapsTo (levelAverage (ι := ι) (n := n) L N (m + 1) k)
        (levelSmallFieldSet L N ε₀ (k + 1) (m := m + 1 + k))
        (torusSpecialUnitaryBlockAverageDomain L (towerSize L N m)) ∧
      ContinuousOn (levelAverage (ι := ι) (n := n) L N (m + 1) k)
        (levelSmallFieldSet L N ε₀ (k + 1) (m := m + 1 + k)) ∧
      ContinuousOn (fun U ↦ torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) L
          (towerSize L N m) (levelAverage L N (m + 1) k U))
        (levelSmallFieldSet L N ε₀ (k + 1) (m := m + 1 + k)) := by
  set a := ε₀ * levelSpacing L (k + 1) ^ 2 with ha_def
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have ha : 0 < a := by
    simp only [ha_def, levelSpacing]
    positivity
  have hka : (L : ℝ) ^ (2 * (0 + k + 1)) * a ≤ ε₀ := by
    simp only [ha_def, levelSpacing]
    rw [inv_pow, ← pow_mul, zero_add, mul_comm (2 : ℕ) (k + 1)]
    rw [mul_comm ε₀, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  obtain ⟨hM, hCont⟩ := mapsTo_levelAverage_and_continuousOn hL hN hC hεn ha (m + 1) k 0 hka
  have hsub := levelSmallFieldSet_subset_plaquettesWithin (ι := ι) (n := n) (L := L) (N := N)
    (ε₀ := ε₀) (p := k + 1) (m := m + 1 + k)
  have hlast : ∀ U ∈ levelSmallFieldSet (ι := ι) (n := n) L N ε₀ (k + 1) (m := m + 1 + k),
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

/-- **J2 (c): the critical configuration of a measurable choice is measurable** (the contour gauge
at level `m`). For small `r`, `ε`, if `sel` chooses measurably a small field of level
`m + 1 + k` for every `W`, then `W ↦ contourGaugeFix (M^k (sel W))`, the critical configuration
of `IsStepCritical`, is measurable: `M^k` is continuous on the small-field set
(`levelSmallFieldSet_subset_domain_and_continuousOn`) and the contour gauge of level `m` is
measurable (`eventually_measurable_contourGaugeFix` at `N = towerSize L N m`). -/
theorem eventually_measurable_contourGaugeFix_levelAverage (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1)
    (m k : ℕ) {Y : Type*} [MeasurableSpace Y] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ sel : Y → LevelField ι n L N (m + 1 + k), Measurable sel →
        (∀ W, sel W ∈ levelSmallFieldSet L N ε₀ (k + 1)) →
        Measurable fun W ↦ contourGaugeFix L (towerSize L N m) r ε
          (levelAverage L N (m + 1) k (sel W)) := by
  filter_upwards [eventually_measurable_contourGaugeFix (ι := ι) (n := n) (L := L)
    (N := towerSize L N m)] with r hr
  filter_upwards [hr] with ε hε
  intro sel hsel hS
  obtain ⟨-, hCont, -⟩ := levelSmallFieldSet_subset_domain_and_continuousOn (ι := ι) (n := n)
    hL hN hε₀ hC hεn m k
  have hmeas : Measurable fun W ↦ levelAverage L N (m + 1) k (sel W) :=
    hCont.domRestrict.measurable.comp (hsel.subtype_mk (h := hS))
  exact hε.comp hmeas

end LatticeGauge.LargeField
