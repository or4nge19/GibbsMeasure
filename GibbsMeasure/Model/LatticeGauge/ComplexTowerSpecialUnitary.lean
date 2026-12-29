/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRelative
public import GibbsMeasure.Model.LatticeGauge.CovariantStep
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryUniform
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquetteSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvature

/-!
# The special unitary tower in logarithmic coordinates, uniformly (AVG-X (a))

The `k`-step average of CMP 98 Proposition 4 on the carrier is stated for the analytic constraint
`iterCoarseLogC` (`-i log M(exp (i ·))` composed level by level). This file identifies it with the
actual special unitary averages `levelAverage` (`torusSpecialUnitaryBlockAverageMap`, CMP 109 (0.4)
for `SU(n)`) on fields `exp (i Z)`, `Z` Hermitian and traceless, with constants independent of the
volume and the depth (obligation AVG-X (a) of RS14).

* `exists_coarseLogC_eq_arg_of_norm_le`: there is `R > 0`, depending on `d`, `L`, `A` only, such
  that on every torus, for a Hermitian field with links at most `R`,
  `-i log M(exp (i Z)) = arg M(U)` on every coarse link, `U` the unitary field `exp (i Z)` and
  `M` the carrier's double-contour average (`torusBlockAverageMap`), with `‖M(U) - 1‖ < 2`.
  The fixed-volume form is
  `eventually_coarseLogC_eq_arg`; the radii here come from the local logarithm and the loops of
  the average (the loops have at most `2 (d + 1) L` steps).
* `exists_torusSpecialUnitaryBlockAverageMap_specialUnitaryField_of_le`: one step for `SU(n)`:
  for a Hermitian traceless field with links at most `R` and plaquettes within `δ`,
  `n (2 (d + 1) L)² δ < 2`, the coarse field `-i log M(exp (i Z))` is Hermitian and traceless and
  `M_{SU}(exp (i Z)) = exp (i (-i log M(exp (i Z))))` (the generator is traceless,
  `trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_near`; tracelessness of the coarse field on
  the uniform ball of analyticity, `coarseLogC_mem_tracelessFields_of_analyticOnNhd`).
* `exists_torusBlockAverageMap_unitaryField_of_norm_le`, `exists_levelField_unitaryField`: **the
  unitary tower in logarithmic coordinates**, uniformly: the average of the unitary field
  `exp (i Z)` is `exp (i coarseLogC Z)`, and the averaged field of every level `j` of the tower
  (`levelField`) is `exp (i levelLogC Z j)`, under the hypotheses of Proposition 1 along the tower.
* `exists_levelAverage_specialUnitaryField`, `exists_finestAverage_specialUnitaryField`: **the
  tower** under the hypotheses of Proposition 1 along the tower (`exists_norm_iterCoarseLogC_le`:
  links at most `η a`, plaquettes within `η² b`, `a + κ_a S ≤ a₁`, `b e^{κ_b S} ≤ b₁`): the
  `k`-step special unitary average of `exp (i Z)` is `exp (i iterCoarseLogC Z)` link by link, the
  constants independent of the volume and the depth. With `exists_relativeIterCoarseLogC_curlBall`
  this makes CMP 98 Proposition 4 a statement about the actual `SU(n)` averages.
-/

@[expose] public section

open Complex Metric Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### One step, uniformly -/

section OneStep

variable {L : ℕ} [NeZero L]

variable (A L) in
/-- **The constraint is the argument of the coarse field, uniformly in the volume**: for a
Hermitian field `Z` with every link at most `R`, `-i log M(exp (i Z)) = arg M(U)` on every coarse
link and `‖M(U) - 1‖ < 2`, `U = exp (i Z)` unitary, `M = torusBlockAverageMap`. -/
theorem exists_coarseLogC_eq_arg_of_norm_le : ∃ R > 0, ∀ (N : ℕ) [NeZero N]
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (hZ : fieldStar Z = Z), (∀ l, ‖Z l‖ ≤ R) →
    ∀ c, coarseLogC L N Z c =
        (Unitary.argSelfAdjoint (torusBlockAverageMap L N (unitaryField Z hZ) c) : A) ∧
      ‖(torusBlockAverageMap L N (unitaryField Z hZ) c : A) - 1‖ < 2 := by
  obtain ⟨ρu, hρu, hu⟩ :=
    Metric.eventually_nhds_iff.1 (NormedSpace.eventually_localLog_coe_unitary A)
  obtain ⟨ρ, hρ, -, hlog⟩ := NormedSpace.exists_norm_localLog_le A
  set τ : ℝ := min (ρ / 2) (min ρu 2) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (lt_min hρu two_pos)
  have hτρ : τ ≤ ρ / 2 := min_le_left _ _
  have hτu : τ ≤ ρu := (min_le_right _ _).trans (min_le_left _ _)
  have hτ2 : τ ≤ 2 := (min_le_right _ _).trans (min_le_right _ _)
  set K : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  set φ : ℝ → ℝ := fun r ↦ max (Real.exp (K * r) - 1)
    (Real.exp (2 / ρ * (Real.exp (K * r) - 1) + K * r) - 1) with hφ
  have hφc : ContinuousAt φ 0 := by
    simp only [hφ]
    fun_prop
  have hφ0 : φ 0 = 0 := by simp [hφ]
  obtain ⟨R, hR, hRφ⟩ := exists_pos_forall_lt_of_tendsto hφc hφ0 hτ0
  refine ⟨R, hR, fun N _ Z hZ hZR c ↦ ?_⟩
  have hφR := hRφ R hR.le le_rfl
  have h₁ : Real.exp (K * R) - 1 < τ := (le_max_left _ _).trans_lt hφR
  have h₂ : Real.exp (2 / ρ * (Real.exp (K * R) - 1) + K * R) - 1 < τ :=
    (le_max_right _ _).trans_lt hφR
  set y := torusBlockCenter L N c.site with hy
  set μ := c.dir with hμ
  -- the loops of the average
  have hloop (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) (ht : t ∈ loopIndex L) :
      ‖((pathHolonomy (Pi.single · 1) (expField Z) y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) :
        A) - 1‖ ≤ Real.exp (K * R) - 1 := by
    refine (norm_pathHolonomy_expField_sub_one_le _ Z y _ hZR).trans ?_
    have hl : ((blockLoopWord L μ t.2.1 t.2.2).length : ℝ) ≤ K := by
      rw [hK]
      exact_mod_cast length_blockLoopWord_le_of_mem ht μ
    gcongr
  have hlogarg (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) (ht : t ∈ loopIndex L) :
      NormedSpace.localLog ℂ A ((pathHolonomy (Pi.single · 1) (expField Z) y
        (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A) =
        I • (Unitary.argSelfAdjoint (pathHolonomy (Pi.single · 1) (unitaryField Z hZ) y
          (blockLoopWord L μ t.2.1 t.2.2)) : A) :=
    hu (by rw [dist_eq_norm]; linarith [hloop t ht]) _
      (coe_pathHolonomy_unitaryField _ Z hZ y _)
  -- the analytic average is the double-contour average of the unitary field
  have hM : blockAverageC (Pi.single · 1) L Z y μ =
      (blockAverage (Pi.single · 1) L (unitaryField Z hZ) y μ : A) := by
    rw [blockAverage_eq_expUnitary_sum, Submonoid.coe_mul, selfAdjoint.expUnitary_coe,
      coe_pathHolonomy_unitaryField, blockAverageC, averageLogC]
    congr 2
    rw [AddSubmonoidClass.coe_finsetSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hlogarg t ht, selfAdjoint.val_smul, smul_comm, Complex.coe_smul]
  -- the average is near `1`
  have hY : ‖averageLogC (Pi.single · 1) L Z y μ‖ ≤ 2 / ρ * (Real.exp (K * R) - 1) := by
    unfold averageLogC
    refine (norm_sum_le _ _).trans ?_
    have hw (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) (ht : t ∈ loopIndex L) :
        ‖((loopWeight L t : ℂ)) • NormedSpace.localLog ℂ A ((pathHolonomy (Pi.single · 1)
          (expField Z) y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A)‖ ≤
          loopWeight L t * (2 / ρ * (Real.exp (K * R) - 1)) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (loopWeight_pos (NeZero.pos L) t)]
      refine mul_le_mul_of_nonneg_left ?_ (loopWeight_pos (NeZero.pos L) t).le
      refine (hlog _ ((hloop t ht).trans (h₁.le.trans hτρ))).trans ?_
      exact mul_le_mul_of_nonneg_left (hloop t ht) (by positivity)
    refine (Finset.sum_le_sum hw).trans_eq ?_
    rw [← Finset.sum_mul, sum_loopWeight (NeZero.pos L), one_mul]
  have hS : ‖((pathHolonomy (Pi.single · 1) (expField Z) y (List.replicate L (μ, true)) :
      Aˣ) : A) - 1‖ ≤ Real.exp (K * R) - 1 := by
    refine (norm_pathHolonomy_expField_sub_one_le _ Z y _ hZR).trans ?_
    rw [List.length_replicate]
    have hLK : (L : ℝ) ≤ K := by
      rw [hK]
      push_cast
      nlinarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι),
        (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    gcongr
  have hMb : ‖blockAverageC (Pi.single · 1) L Z y μ - 1‖ < τ := by
    have hE := NormedSpace.norm_exp_sub_one_le (averageLogC (Pi.single · 1) L Z y μ)
    unfold blockAverageC
    refine (NormedSpace.norm_mul_sub_one_le _ _).trans_lt (lt_of_le_of_lt ?_ h₂)
    have hYe : Real.exp ‖averageLogC (Pi.single · 1) L Z y μ‖ ≤
        Real.exp (2 / ρ * (Real.exp (K * R) - 1)) := Real.exp_le_exp.2 hY
    calc (1 + ‖NormedSpace.exp (averageLogC (Pi.single · 1) L Z y μ) - 1‖) *
          (1 + ‖((pathHolonomy (Pi.single · 1) (expField Z) y (List.replicate L (μ, true)) :
            Aˣ) : A) - 1‖) - 1
        ≤ Real.exp (2 / ρ * (Real.exp (K * R) - 1)) * Real.exp (K * R) - 1 := by
          have := mul_le_mul (show 1 + ‖NormedSpace.exp (averageLogC (Pi.single · 1) L Z y μ)
            - 1‖ ≤ Real.exp (2 / ρ * (Real.exp (K * R) - 1)) by linarith)
            (show 1 + ‖((pathHolonomy (Pi.single · 1) (expField Z) y
              (List.replicate L (μ, true)) : Aˣ) : A) - 1‖ ≤ Real.exp (K * R) by linarith)
            (by positivity) (by positivity)
          linarith
      _ = Real.exp (2 / ρ * (Real.exp (K * R) - 1) + K * R) - 1 := by rw [Real.exp_add]
  have hMc : (torusBlockAverageMap L N (unitaryField Z hZ) c : A) =
      blockAverageC (Pi.single · 1) L Z y μ := hM.symm
  refine ⟨?_, by rw [hMc]; linarith⟩
  have hl := hu (show dist (blockAverageC (Pi.single · 1) L Z y μ) 1 < ρu by
    rw [dist_eq_norm]; linarith) (torusBlockAverageMap L N (unitaryField Z hZ) c) hMc
  rw [coarseLogC, ← hy, ← hμ, hl, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]


variable (A L) in
/-- **One step of the unitary average in logarithmic coordinates, uniformly**: there is `R > 0`,
depending on `d`, `L`, `A` only, such that on every torus, for a Hermitian field `Z` with links
at most `R`, the coarse field `-i log M(exp (i Z))` is Hermitian and the average of the unitary
field `exp (i Z)` is its exponential. -/
theorem exists_torusBlockAverageMap_unitaryField_of_norm_le : ∃ R > 0, ∀ (N : ℕ) [NeZero N]
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (hZ : fieldStar Z = Z), (∀ l, ‖Z l‖ ≤ R) →
    ∃ hZ' : fieldStar (coarseLogC L N Z) = coarseLogC L N Z,
      torusBlockAverageMap L N (unitaryField Z hZ) = unitaryField (coarseLogC L N Z) hZ' := by
  obtain ⟨R, hR, H⟩ := exists_coarseLogC_eq_arg_of_norm_le (ι := ι) A L
  refine ⟨R, hR, fun N _ Z hZ hZl ↦ ?_⟩
  have hc := H N Z hZ hZl
  have hZ' : fieldStar (coarseLogC L N Z) = coarseLogC L N Z := by
    funext c
    rw [fieldStar_apply, (hc c).1]
    exact (Unitary.argSelfAdjoint (torusBlockAverageMap L N (unitaryField Z hZ) c)).2
  refine ⟨hZ', funext fun c ↦ Subtype.ext ?_⟩
  rw [coe_unitaryField, (hc c).1, ← selfAdjoint.expUnitary_coe]
  exact congrArg Subtype.val (expUnitary_argSelfAdjoint (hc c).2).symm

end OneStep

/-! ### The unitary tower, uniformly -/

section UnitaryTower

variable {L : ℕ} [NeZero L]

omit [Fintype ι] [LinearOrder ι] in
/-- The unitary fields of two equal Hermitian fields are equal. -/
theorem exists_unitaryField_eq_of_eq {Y : Type*} {Z W : Y → A} (hZ : fieldStar Z = Z)
    (h : W = Z) : ∃ hW : fieldStar W = W, unitaryField Z hZ = unitaryField W hW := by
  subst h
  exact ⟨hZ, rfl⟩

variable (A L) in
/-- **The unitary tower in logarithmic coordinates, uniformly in the volume and the depth**: there
are constants, depending on `d`, `L`, `A` only, such that for a Hermitian field `Z` on the finest
torus of the tower with links at most `η a` and plaquettes of `exp (i Z)` within `η² b` of `1`
(the hypotheses of Proposition 1 along the tower, `exists_norm_iterCoarseLogC_le`, with `a`, `b`
small), the averaged fields of every level `j` of the unitary field `exp (i Z)` (`levelField`) are
`exp (i levelLogC Z j)`, with `levelLogC Z j` Hermitian. -/
theorem exists_levelField_unitaryField : ∃ a₁ > 0, ∃ b₁ > 0, ∃ κa ≥ 0, ∃ κb ≥ 0,
    ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → ∀ (k : ℕ)
      (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (hZ : fieldStar Z = Z)
      (η a b : ℝ), 0 ≤ η → (L : ℝ) ^ k * η ≤ 1 → 0 ≤ a →
      0 ≤ b → a + κa * towerSpacingSum L k η ≤ a₁ →
      b * Real.exp (κb * towerSpacingSum L k η) ≤ b₁ → (∀ l, ‖Z l‖ ≤ η * a) →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ ≤ η ^ 2 * b) →
      ∀ j, ∃ hj : fieldStar (levelLogC A L N k Z j) = levelLogC A L N k Z j,
        levelField A L N k (unitaryField Z hZ) j = unitaryField (levelLogC A L N k Z j) hj := by
  obtain ⟨a₀, ha₀, -, b₀, hb₀, κa, hκa, -, κb, hκb, hstep⟩ := exists_towerStep (ι := ι) A L
  obtain ⟨R, hR, hU⟩ := exists_torusBlockAverageMap_unitaryField_of_norm_le (ι := ι) A L
  refine ⟨min a₀ R, lt_min ha₀ hR, b₀, hb₀, κa, hκa, κb, hκb, fun N _ hN k ↦ ?_⟩
  induction k with
  | zero =>
    intro Z hZ η a b _ _ _ _ _ _ _ _ j
    obtain rfl : j = Fin.last 0 := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
    rw [levelField_last]
    exact exists_unitaryField_eq_of_eq hZ (levelLogC_last 0 Z)
  | succ k ih =>
    intro Z hZ η a b hη0 hη1 ha0 hb0 ha hb hZl hp j
    induction j using Fin.lastCases with
    | last =>
      rw [levelField_last]
      exact exists_unitaryField_eq_of_eq hZ (levelLogC_last (k + 1) Z)
    | cast i =>
      have hLk : (1 : ℝ) ≤ (L : ℝ) ^ (k + 1) := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
      have hη1' : η ≤ 1 := by nlinarith
      have hS := towerSpacingSum_succ L k η
      have hS0 := towerSpacingSum_nonneg L (k + 1) hη0
      have haa : a ≤ min a₀ R := by
        have := mul_nonneg hκa hS0
        linarith
      have hbb : b ≤ b₀ := by
        have := Real.one_le_exp (mul_nonneg hκb hS0)
        nlinarith
      have hNk : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * towerSize L N k := by
        refine hN.trans (Nat.mul_le_mul_left L ?_)
        rw [towerSize_eq]
        exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) k)
      have hstepx (x : ι → ZMod (towerSize L N k)) :=
        hstep (towerSize L N k) Z η a b hNk hη0 hη1' ha0 (haa.trans (min_le_left _ _)) hb0
          hbb hZl x fun p _ ↦ hp p
      have hlink (c : LatticeLink (ι → ZMod (towerSize L N k)) ι) :
          ‖coarseLogC L (towerSize L N k) Z c‖ ≤ L * η * (a + κa * η) :=
        (hstepx c.site).2.1 c.dir
      have hplaq (P : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) :
          ‖((plaquetteHolonomy (Pi.single · 1) (expField (coarseLogC L (towerSize L N k) Z)) P :
            Aˣ) : A) - 1‖ ≤ (L * η) ^ 2 * (b * Real.exp (κb * η)) := by
        obtain ⟨x, μ, ν, hμν⟩ := P
        exact (hstepx x).2.2 μ ν hμν
      obtain ⟨hZ', heq⟩ := hU (towerSize L N k) Z hZ
        (fun l ↦ (hZl l).trans ((mul_le_of_le_one_left ha0 hη1').trans
          (haa.trans (min_le_right _ _))))
      have hη1'' : (L : ℝ) ^ k * (L * η) ≤ 1 := by rw [← mul_assoc, ← pow_succ]; exact hη1
      have e₂ : a + κa * η + κa * towerSpacingSum L k (L * η) =
          a + κa * towerSpacingSum L (k + 1) η := by
        rw [hS]
        ring
      have e₃ : b * Real.exp (κb * η) * Real.exp (κb * towerSpacingSum L k (L * η)) =
          b * Real.exp (κb * towerSpacingSum L (k + 1) η) := by
        rw [hS, mul_add, Real.exp_add]
        ring
      obtain ⟨hi, hi'⟩ := ih (coarseLogC L (towerSize L N k) Z) hZ' (L * η)
        (a + κa * η) (b * Real.exp (κb * η)) (by positivity) hη1'' (by positivity) (by positivity)
        (by rw [e₂]; exact ha) (by rw [e₃]; exact hb) hlink hplaq i
      obtain ⟨hj, hj'⟩ := exists_unitaryField_eq_of_eq hi (levelLogC_succ_castSucc k Z i)
      refine ⟨hj, ?_⟩
      rw [← hj', levelField_succ_castSucc]
      exact (congrArg (fun U ↦ levelField A L N k U i) heq).trans hi'

end UnitaryTower

/-! ### One step of the special unitary average, uniformly -/

section SpecialUnitary

variable {n : Type*} [Fintype n] [DecidableEq n] {L : ℕ} [NeZero L]

open scoped Matrix.Norms.L2Operator

variable (n L) in
/-- **One step of the special unitary average in logarithmic coordinates, uniformly**: there is
`R > 0`, depending on `d`, `L`, `n` only, such that on every torus not too small, for a Hermitian
traceless field `Z` with links at most `R` and plaquettes of `exp (i Z)` within `δ` of `1`,
`n (2 (d + 1) L)² δ < 2`, the coarse field `-i log M(exp (i Z))` is Hermitian and traceless and
the special unitary average of `exp (i Z)` is its exponential. -/
theorem exists_torusSpecialUnitaryBlockAverageMap_specialUnitaryField_of_le : ∃ R > 0,
    ∀ (N : ℕ) [NeZero N] (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)
      (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (δ : ℝ), 0 ≤ δ →
      2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2 →
      (∀ l, ‖Z l‖ ≤ R) →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ ≤ δ) →
      ∃ (hZ' : fieldStar (coarseLogC L N Z) = coarseLogC L N Z)
        (htr' : coarseLogC L N Z ∈ tracelessFields n _),
        torusSpecialUnitaryBlockAverageMap L N (specialUnitaryField Z hZ htr) =
          specialUnitaryField (coarseLogC L N Z) hZ' htr' := by
  obtain ⟨R₀, hR₀, harg⟩ := exists_coarseLogC_eq_arg_of_norm_le (ι := ι) (Matrix n n ℂ) L
  obtain ⟨Rb, hRb, hball⟩ := exists_ball_coarseLogC (ι := ι) (A := Matrix n n ℂ) L
  refine ⟨min R₀ (Rb / 2), lt_min hR₀ (by positivity),
    fun N _ Z hZ htr δ hδ hRM hn hZR hp ↦ ?_⟩
  have hZR₀ (l : LatticeLink (ι → ZMod (L * N)) ι) : ‖Z l‖ ≤ R₀ :=
    (hZR l).trans (min_le_left _ _)
  have hargc := harg N Z hZ hZR₀
  -- the coarse field is Hermitian
  have hZ' : fieldStar (coarseLogC L N Z) = coarseLogC L N Z := by
    funext c
    change star (coarseLogC L N Z c) = coarseLogC L N Z c
    rw [(hargc c).1]
    exact (Unitary.argSelfAdjoint _).2
  -- and traceless
  have hZb : ‖Z‖ < Rb := by
    have h : ‖Z‖ ≤ Rb / 2 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ (hZR l).trans (min_le_right _ _)
    linarith
  have htr' : coarseLogC L N Z ∈ tracelessFields n _ :=
    coarseLogC_mem_tracelessFields_of_analyticOnNhd (fun c ↦ (hball N c).1) htr hZb
  refine ⟨hZ', htr', ?_⟩
  -- the plaquettes of the special unitary field
  have hpu (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField (specialUnitaryField Z hZ htr)) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ := by
    rw [toUnitaryField_specialUnitaryField, plaquetteHolonomy_eq_pathHolonomy,
      coe_pathHolonomy_unitaryField, ← plaquetteHolonomy_eq_pathHolonomy]
    exact hp p
  funext c
  apply Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective
  rw [toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero _ c
    (trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_near _ c hδ hRM (fun p _ ↦ hpu p) hn),
    toUnitaryField_specialUnitaryField, toUnitary_specialUnitaryField]
  obtain ⟨h₁, h₂⟩ := hargc c
  rw [← expUnitary_argSelfAdjoint h₂]
  congr 1
  exact Subtype.ext h₁.symm

end SpecialUnitary

/-! ### The tower -/

section Tower

variable {n : Type*} [Fintype n] [DecidableEq n] {L : ℕ} [NeZero L]

open scoped Matrix.Norms.L2Operator

variable (n L) in
/-- **The special unitary tower in logarithmic coordinates, uniformly in the volume and the depth**
(AVG-X (a)): there are constants, depending on `d`, `L`, `n` only, such that for a Hermitian
traceless field `Z` on the finest torus of the tower with links at most `η a` and plaquettes of
`exp (i Z)` within `η² b` of `1` (the hypotheses of Proposition 1 along the tower,
`exists_norm_iterCoarseLogC_le`, with `a`, `b` small), the `k`-step constraint
`iterCoarseLogC` is Hermitian and traceless and the `k`-step special unitary average
(`levelAverage`) of `exp (i Z)` is `exp (i iterCoarseLogC Z)`, link by link. -/
theorem exists_levelAverage_specialUnitaryField : ∃ a₁ > 0, ∃ b₁ > 0, ∃ κa ≥ 0, ∃ κb ≥ 0,
    ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → ∀ (k : ℕ)
      (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
      (htr : Z ∈ tracelessFields n _) (η a b : ℝ), 0 ≤ η → (L : ℝ) ^ k * η ≤ 1 → 0 ≤ a →
      0 ≤ b → a + κa * towerSpacingSum L k η ≤ a₁ →
      b * Real.exp (κb * towerSpacingSum L k η) ≤ b₁ → (∀ l, ‖Z l‖ ≤ η * a) →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ ≤ η ^ 2 * b) →
      fieldStar (iterCoarseLogC (Matrix n n ℂ) L N k Z) = iterCoarseLogC (Matrix n n ℂ) L N k Z ∧
      iterCoarseLogC (Matrix n n ℂ) L N k Z ∈ tracelessFields n _ ∧
      ∀ U : LevelField ι n L N (0 + k), HEq U (specialUnitaryField Z hZ htr) →
        ∀ c, (levelAverage L N 0 k U c : Matrix n n ℂ) =
          NormedSpace.exp (I • iterCoarseLogC (Matrix n n ℂ) L N k Z c) := by
  obtain ⟨a₀, ha₀, -, b₀, hb₀, κa, hκa, -, κb, hκb, hstep⟩ :=
    exists_towerStep (ι := ι) (Matrix n n ℂ) L
  obtain ⟨R, hR, hSU⟩ :=
    exists_torusSpecialUnitaryBlockAverageMap_specialUnitaryField_of_le (ι := ι) n L
  set K : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) with hK
  set b₁ : ℝ := min b₀ (1 / ((Fintype.card n : ℝ) * K ^ 2 + 1)) with hb₁
  have hb₁0 : 0 < b₁ := lt_min hb₀ (by positivity)
  refine ⟨min a₀ R, lt_min ha₀ hR, b₁, hb₁0, κa, hκa, κb, hκb, fun N _ hN k ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  induction k with
  | zero =>
    intro Z hZ htr η a b _ _ _ _ _ _ _ _
    refine ⟨hZ, htr, fun U hU c ↦ ?_⟩
    have h : U = specialUnitaryField Z hZ htr := eq_of_heq hU
    subst h
    rfl
  | succ k ih =>
    intro Z hZ htr η a b hη0 hη1 ha0 hb0 ha hb hZl hp
    have hLk : (1 : ℝ) ≤ (L : ℝ) ^ (k + 1) := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
    have hη1' : η ≤ 1 := by nlinarith
    have hS := towerSpacingSum_succ L k η
    have hS0 := towerSpacingSum_nonneg L (k + 1) hη0
    have haa : a ≤ min a₀ R := by
      have := mul_nonneg hκa hS0
      linarith
    have hbb : b ≤ b₁ := by
      have := Real.one_le_exp (mul_nonneg hκb hS0)
      nlinarith
    have hNk : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * towerSize L N k := by
      refine hN.trans (Nat.mul_le_mul_left L ?_)
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) k)
    have hstepx (x : ι → ZMod (towerSize L N k)) :=
      hstep (towerSize L N k) Z η a b hNk hη0 hη1' ha0 (haa.trans (min_le_left _ _)) hb0
        (hbb.trans (min_le_left _ _)) hZl x fun p _ ↦ hp p
    have hlink (c : LatticeLink (ι → ZMod (towerSize L N k)) ι) :
        ‖coarseLogC L (towerSize L N k) Z c‖ ≤ L * η * (a + κa * η) :=
      (hstepx c.site).2.1 c.dir
    have hplaq (P : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) :
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (coarseLogC L (towerSize L N k) Z)) P :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ (L * η) ^ 2 * (b * Real.exp (κb * η)) := by
      obtain ⟨x, μ, ν, hμν⟩ := P
      exact (hstepx x).2.2 μ ν hμν
    -- the special unitary step
    have hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * towerSize L N k := by
      refine le_trans ?_ hNk
      unfold coarsePlaquetteRadius
      nlinarith
    have hδ : 0 ≤ η ^ 2 * b := by positivity
    have hn : (Fintype.card n : ℝ) * (K ^ 2 * (η ^ 2 * b)) < 2 := by
      have hη2 : η ^ 2 * b ≤ b := by
        have : η ^ 2 ≤ 1 := pow_le_one₀ hη0 hη1'
        nlinarith
      have hb' : b ≤ 1 / ((Fintype.card n : ℝ) * K ^ 2 + 1) := hbb.trans (min_le_right _ _)
      have hc : (0 : ℝ) ≤ (Fintype.card n : ℝ) * K ^ 2 := by positivity
      have h1 : (Fintype.card n : ℝ) * K ^ 2 * b ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hb'
        nlinarith
      nlinarith
    obtain ⟨hZ', htr', heq⟩ := hSU (towerSize L N k) Z hZ htr (η ^ 2 * b) hδ hRM hn
      (fun l ↦ (hZl l).trans ((mul_le_of_le_one_left ha0 hη1').trans
        (haa.trans (min_le_right _ _)))) hp
    have hη1'' : (L : ℝ) ^ k * (L * η) ≤ 1 := by rw [← mul_assoc, ← pow_succ]; exact hη1
    have e₂ : a + κa * η + κa * towerSpacingSum L k (L * η) =
        a + κa * towerSpacingSum L (k + 1) η := by
      rw [hS]
      ring
    have e₃ : b * Real.exp (κb * η) * Real.exp (κb * towerSpacingSum L k (L * η)) =
        b * Real.exp (κb * towerSpacingSum L (k + 1) η) := by
      rw [hS, mul_add, Real.exp_add]
      ring
    obtain ⟨ih₀, ih₁, ih₂⟩ := ih (coarseLogC L (towerSize L N k) Z) hZ' htr' (L * η)
      (a + κa * η) (b * Real.exp (κb * η)) (by positivity) hη1'' (by positivity) (by positivity)
      (by rw [e₂]; exact ha) (by rw [e₃]; exact hb) hlink hplaq
    refine ⟨ih₀, ih₁, fun U hU c ↦ ?_⟩
    rw [levelAverage_succ_apply]
    refine ih₂ _ ?_ c
    rw [← heq]
    exact LargeField.heq_torusSpecialUnitaryBlockAverageMap (Nat.zero_add k) hU

variable (n L) in
/-- **The average on level `0` of a finest special unitary field, in logarithmic coordinates**:
the form of `exists_levelAverage_specialUnitaryField` with the average `finestAverage` of a field
of the finest level `k` (the object of the domain predicates). -/
theorem exists_finestAverage_specialUnitaryField : ∃ a₁ > 0, ∃ b₁ > 0, ∃ κa ≥ 0, ∃ κb ≥ 0,
    ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → ∀ (k : ℕ)
      (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
      (htr : Z ∈ tracelessFields n _) (η a b : ℝ), 0 ≤ η → (L : ℝ) ^ k * η ≤ 1 → 0 ≤ a →
      0 ≤ b → a + κa * towerSpacingSum L k η ≤ a₁ →
      b * Real.exp (κb * towerSpacingSum L k η) ≤ b₁ → (∀ l, ‖Z l‖ ≤ η * a) →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ ≤ η ^ 2 * b) →
      ∀ c, (LargeField.finestAverage L N 0 (specialUnitaryField Z hZ htr) c : Matrix n n ℂ) =
        NormedSpace.exp (I • iterCoarseLogC (Matrix n n ℂ) L N k Z c) := by
  obtain ⟨a₁, ha₁, b₁, hb₁, κa, hκa, κb, hκb, h⟩ := exists_levelAverage_specialUnitaryField
    (ι := ι) n L
  refine ⟨a₁, ha₁, b₁, hb₁, κa, hκa, κb, hκb,
    fun N _ hN k Z hZ htr η a b hη0 hη1 ha0 hb0 ha hb hZl hp c ↦ ?_⟩
  obtain ⟨-, -, h₂⟩ := h N hN k Z hZ htr η a b hη0 hη1 ha0 hb0 ha hb hZl hp
  set U := specialUnitaryField Z hZ htr with hU
  have e : LevelField ι n L N k = LevelField ι n L N (0 + k) :=
    congrArg (LevelField ι n L N) (Nat.zero_add k).symm
  have hf : LargeField.finestAverage L N 0 U c = levelAverage L N 0 k (cast e U) c := by
    unfold LargeField.finestAverage
    simp only [Nat.zero_le, ↓reduceDIte]
    exact congrFun (eq_of_heq (LargeField.heq_levelAverage rfl (Nat.sub_zero k)
      ((cast_heq _ U).trans (cast_heq e U).symm))) c
  rw [hf]
  exact h₂ _ (cast_heq e U) c

end Tower

end LatticeGauge
