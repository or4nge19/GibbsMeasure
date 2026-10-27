/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexLinkStep
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Tower

/-!
# Holomorphic CMP 98 Proposition 1 along the tower, uniformly in the depth

The `k`-step analytic average `iterCoarseLogC A L N k` of a complexified field `exp (i Z)` on the
finest torus `(ℤ/L^k N)^ι`, at spacing `η` (so the coarsest torus has spacing `L^k η`), with
`‖Z‖ ≤ η a` and every plaquette within `η² b` of `1`, satisfies on the coarsest torus

  `‖iterCoarseLogC k Z‖ ≤ L^k η (a + κ_a S)`,  plaquettes within `(L^k η)² b e^{κ_b S}` of `1`,

`S = towerSpacingSum L k η = ∑_{j < k} L^j η` the sum of the spacings of the levels traversed
(`exists_norm_iterCoarseLogC_le`), with `a₀, b₀, κ_a, κ_b` depending on `d`, `L` and `A` only,
provided `a + κ_a S ≤ a₀` and `b e^{κ_b S} ≤ b₀`. For `L ≥ 2` and coarsest spacing `L^k η ≤ 1`,
`S ≤ 1 / (L - 1) ≤ 1` (`towerSpacingSum_le`): the bounds and the hypotheses are uniform in `k`
and `N`.

The proof is the one-step recursion of the scaled quantities `ρ = η a`, `δ = η² b`
(`exists_norm_coarseLogC_le`, `exists_norm_plaquetteHolonomy_coarseLogC_sub_one_le`):
`a' ≤ a + κ_a η` and `b' ≤ b e^{κ_b η}` at the next spacing `L η`
(`tower_link_le`, `tower_plaquette_le`), summed along the tower. The gauge-invariant plaquettes,
not the linear curl, are propagated: see `GibbsMeasure.Model.LatticeGauge.ComplexAveragePlaquette`.
-/

@[expose] public section

open Complex Finset

namespace LatticeGauge

/-! ### The spacings of the levels -/

section Spacing

/-- **The sum of the spacings of the levels traversed by `k` averaging steps** from spacing `η`:
`∑_{j < k} L^j η`. -/
noncomputable def towerSpacingSum (L k : ℕ) (η : ℝ) : ℝ :=
  ∑ j ∈ range k, (L : ℝ) ^ j * η

@[simp]
theorem towerSpacingSum_zero (L : ℕ) (η : ℝ) : towerSpacingSum L 0 η = 0 := by
  simp [towerSpacingSum]

/-- One step at spacing `η`, then `k` steps from spacing `L η`. -/
theorem towerSpacingSum_succ (L k : ℕ) (η : ℝ) :
    towerSpacingSum L (k + 1) η = η + towerSpacingSum L k (L * η) := by
  simp only [towerSpacingSum]
  rw [sum_range_succ', pow_zero, one_mul, add_comm]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  ring

theorem towerSpacingSum_nonneg (L k : ℕ) {η : ℝ} (hη : 0 ≤ η) : 0 ≤ towerSpacingSum L k η :=
  sum_nonneg fun _ _ ↦ by positivity

/-- **The sum of the spacings is uniform in the depth**: for `L ≥ 2`,
`∑_{j < k} L^j η ≤ L^k η / (L - 1)`. -/
theorem towerSpacingSum_le {L : ℕ} (hL : 2 ≤ L) (k : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    towerSpacingSum L k η ≤ (L : ℝ) ^ k * η / (L - 1) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  rw [le_div_iff₀ (by linarith)]
  induction k with
  | zero => simp [hη]
  | succ k ih =>
    rw [towerSpacingSum, sum_range_succ, ← towerSpacingSum, add_mul]
    have h : (L : ℝ) ^ k * η * (L - 1) = (L : ℝ) ^ (k + 1) * η - (L : ℝ) ^ k * η := by ring
    rw [h]
    linarith

end Spacing

/-! ### The arithmetic of one step -/

section Arith

/-- **The links of one step, scaled**: `L η a + C_S η² b + C (η a)² ≤ L η (a + κ_a η)`,
`κ_a = (C_S b₀ + C a₀²) / L`. -/
theorem tower_link_le {L CS C η a b a₀ b₀ : ℝ} (hL : 0 < L) (hCS : 0 ≤ CS) (hC : 0 ≤ C)
    (ha0 : 0 ≤ a) (ha : a ≤ a₀) (hb : b ≤ b₀) :
    L * (η * a) + CS * (η ^ 2 * b) + C * (η * a) ^ 2 ≤
      L * η * (a + (CS * b₀ + C * a₀ ^ 2) / L * η) := by
  have e : L * η * (a + (CS * b₀ + C * a₀ ^ 2) / L * η) =
      L * (η * a) + CS * (η ^ 2 * b₀) + C * (η ^ 2 * a₀ ^ 2) := by
    field_simp
    ring
  rw [e]
  have h1 : CS * (η ^ 2 * b) ≤ CS * (η ^ 2 * b₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (sq_nonneg η)) hCS
  have h2 : C * (η * a) ^ 2 ≤ C * (η ^ 2 * a₀ ^ 2) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha0 ha 2) (sq_nonneg η)) hC
  linarith

/-- **The plaquettes of one step, scaled**: `L² e^{2 R η a} η² b + C (η² b)² ≤
(L η)² b e^{κ_b η}`, `κ_b = 2 R a₀ + C b₀ / L²`, for `0 ≤ η ≤ 1`. -/
theorem tower_plaquette_le {L R C η a b a₀ b₀ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ha0 : 0 ≤ a) (ha : a ≤ a₀) (hb0 : 0 ≤ b) (hb : b ≤ b₀) :
    L ^ 2 * Real.exp (2 * R * (η * a)) * (η ^ 2 * b) + C * (η ^ 2 * b) ^ 2 ≤
      (L * η) ^ 2 * (b * Real.exp ((2 * R * a₀ + C * b₀ / L ^ 2) * η)) := by
  have ha₀ : 0 ≤ a₀ := ha0.trans ha
  set y := 2 * R * a₀ * η with hy
  set t := C * b₀ / L ^ 2 * η with ht
  have ht0 : 0 ≤ t := by
    rw [ht]
    have : 0 ≤ b₀ := hb0.trans hb
    positivity
  have hsplit : (2 * R * a₀ + C * b₀ / L ^ 2) * η = y + t := by rw [hy, ht]; ring
  rw [hsplit, Real.exp_add]
  have hxy : Real.exp (2 * R * (η * a)) ≤ Real.exp y := by
    refine Real.exp_le_exp.2 ?_
    rw [hy]
    have : η * a ≤ a₀ * η := by nlinarith
    nlinarith
  have hy1 : 0 < Real.exp y := Real.exp_pos y
  have het : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hηb : 0 ≤ η ^ 2 * b := by positivity
  -- the leading term
  have h1 : L ^ 2 * Real.exp (2 * R * (η * a)) * (η ^ 2 * b) ≤
      L ^ 2 * Real.exp y * (η ^ 2 * b) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (sq_nonneg L)) hηb
  -- the quadratic term
  have hη43 : η ^ 4 ≤ η ^ 3 := pow_le_pow_of_le_one hη0 hη1 (by norm_num)
  have hbb : b * b ≤ b₀ * b := mul_le_mul_of_nonneg_right hb hb0
  have h2 : C * (η ^ 2 * b) ^ 2 ≤ C * b₀ * b * η ^ 3 * Real.exp y := by
    have e : C * (η ^ 2 * b) ^ 2 = C * (η ^ 4 * (b * b)) := by ring
    rw [e]
    have h3 : C * (η ^ 4 * (b * b)) ≤ C * (η ^ 3 * (b₀ * b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hη43 hbb (by positivity) (by positivity)) hC
    have h4 : C * (η ^ 3 * (b₀ * b)) ≤ C * (η ^ 3 * (b₀ * b)) * Real.exp y :=
      le_mul_of_one_le_right (by have := hb0.trans hb; positivity)
        (Real.one_le_exp (by rw [hy]; positivity))
    nlinarith
  -- the exponential of the quadratic coefficient
  have e : (L * η) ^ 2 * (b * (Real.exp y * (1 + t))) =
      L ^ 2 * Real.exp y * (η ^ 2 * b) + C * b₀ * b * η ^ 3 * Real.exp y := by
    rw [ht]
    field_simp
  have hmono : (L * η) ^ 2 * (b * (Real.exp y * (1 + t))) ≤
      (L * η) ^ 2 * (b * (Real.exp y * Real.exp t)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left het hy1.le) hb0) (sq_nonneg _)
  linarith

end Arith

/-! ### The tower -/

section Tower

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- **Holomorphic CMP 98 Proposition 1 along the tower**: see the module documentation. -/
theorem exists_norm_iterCoarseLogC_le :
    ∃ a₀ > 0, ∃ b₀ > 0, ∃ κa ≥ 0, ∃ κb ≥ 0, ∀ (N : ℕ) [NeZero N] (k : ℕ)
      (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (η a b : ℝ),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → 0 ≤ η → (L : ℝ) ^ k * η ≤ 1 → 0 ≤ a →
      0 ≤ b → a + κa * towerSpacingSum L k η ≤ a₀ →
      b * Real.exp (κb * towerSpacingSum L k η) ≤ b₀ →
      (∀ l, ‖Z l‖ ≤ η * a) →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ ≤ η ^ 2 * b) →
      (∀ c, ‖iterCoarseLogC A L N k Z c‖ ≤
        (L : ℝ) ^ k * η * (a + κa * towerSpacingSum L k η)) ∧
      ∀ P, ‖((plaquetteHolonomy (Pi.single · 1) (expField (iterCoarseLogC A L N k Z)) P :
          Aˣ) : A) - 1‖ ≤
        ((L : ℝ) ^ k * η) ^ 2 * (b * Real.exp (κb * towerSpacingSum L k η)) := by
  obtain ⟨ρ₀, hρ₀, δ₀, hδ₀, C, hC, hP⟩ :=
    exists_norm_plaquetteHolonomy_coarseLogC_sub_one_le (ι := ι) A L
  obtain ⟨ρ₁, hρ₁, C', hC', hQ⟩ := exists_norm_coarseLogC_le (ι := ι) A L
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hCS := linkStokesConstant_nonneg (ι := ι) L
  obtain ⟨a₀, ha₀⟩ : ∃ a, a = min ρ₀ ρ₁ := ⟨_, rfl⟩
  have ha₀0 : 0 < a₀ := ha₀ ▸ lt_min hρ₀ hρ₁
  have ha₀ρ : a₀ ≤ ρ₀ := ha₀ ▸ min_le_left _ _
  have ha₀ρ' : a₀ ≤ ρ₁ := ha₀ ▸ min_le_right _ _
  set R : ℝ := ((coarsePlaquetteRadius ι L : ℕ) : ℝ) with hR
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hκa : 0 ≤ (linkStokesConstant ι L * δ₀ + C' * a₀ ^ 2) / L :=
    div_nonneg (add_nonneg (mul_nonneg hCS hδ₀.le) (mul_nonneg hC' (sq_nonneg _))) hL0.le
  have hκb : 0 ≤ 2 * R * a₀ + C * δ₀ / L ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two hR0) ha₀0.le)
      (div_nonneg (mul_nonneg hC hδ₀.le) (sq_nonneg _))
  refine ⟨a₀, ha₀0, δ₀, hδ₀, (linkStokesConstant ι L * δ₀ + C' * a₀ ^ 2) / L, hκa,
    2 * R * a₀ + C * δ₀ / L ^ 2, hκb, fun N _ k ↦ ?_⟩
  induction k with
  | zero =>
    intro Z η a b _ _ _ _ _ _ _ hZ hp
    simp only [pow_zero, one_mul, towerSpacingSum_zero, mul_zero, add_zero, Real.exp_zero,
      mul_one]
    exact ⟨hZ, hp⟩
  | succ k ih =>
    intro Z η a b hN hη0 hη1 ha0 hb0 ha hb hZ hp
    -- the spacings
    have hLk : (1 : ℝ) ≤ (L : ℝ) ^ (k + 1) := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
    have hη1' : η ≤ 1 := by nlinarith
    have hS := towerSpacingSum_succ L k η
    have hS0 := towerSpacingSum_nonneg L k (mul_nonneg hL0.le hη0)
    have haa : a ≤ a₀ := by
      have := mul_nonneg hκa (towerSpacingSum_nonneg L (k + 1) hη0)
      linarith
    have hbb : b ≤ δ₀ := by
      have := Real.one_le_exp (mul_nonneg hκb (towerSpacingSum_nonneg L (k + 1) hη0))
      nlinarith
    -- one step at the finest level
    have hNk : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * towerSize L N k := by
      refine hN.trans (Nat.mul_le_mul_left L ?_)
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) k)
    have hηa : η * a ≤ a := by nlinarith
    have hρ : η * a ≤ ρ₀ := by linarith
    have hρ' : η * a ≤ ρ₁ := by linarith
    have hδ : η ^ 2 * b ≤ δ₀ := by
      have : η ^ 2 ≤ 1 := pow_le_one₀ hη0 hη1'
      nlinarith
    set Z' := coarseLogC L (towerSize L N k) Z with hZ'
    have hlink (c) : ‖Z' c‖ ≤ L * η * (a + (linkStokesConstant ι L * δ₀ + C' * a₀ ^ 2) / L * η) :=
      (hQ (towerSize L N k) Z c (η * a) (η ^ 2 * b) (by positivity) hρ' (by positivity) hZ
        fun p _ ↦ hp p).trans (tower_link_le hL0 hCS hC' ha0 haa hbb)
    have hplaq (P : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) :
        ‖((plaquetteHolonomy (Pi.single · 1) (expField Z') P : Aˣ) : A) - 1‖ ≤
          (L * η) ^ 2 * (b * Real.exp ((2 * R * a₀ + C * δ₀ / L ^ 2) * η)) := by
      obtain ⟨z, μ, ν, hμν⟩ := P
      exact (hP (towerSize L N k) Z z μ ν hμν (η * a) (η ^ 2 * b) hNk (by positivity)
        (by positivity) hρ hδ hZ fun p _ ↦ hp p).trans
        (tower_plaquette_le hL0 hR0 hC hη0 hη1' ha0 haa hb0 hbb)
    -- the remaining `k` steps from spacing `L η`
    have hη1'' : (L : ℝ) ^ k * (L * η) ≤ 1 := by rw [← mul_assoc, ← pow_succ]; exact hη1
    have e₁ : (L : ℝ) ^ k * (L * η) = (L : ℝ) ^ (k + 1) * η := by ring
    have e₂ : a + (linkStokesConstant ι L * δ₀ + C' * a₀ ^ 2) / L * η +
        (linkStokesConstant ι L * δ₀ + C' * a₀ ^ 2) / L * towerSpacingSum L k (L * η) =
        a + (linkStokesConstant ι L * δ₀ + C' * a₀ ^ 2) / L * towerSpacingSum L (k + 1) η := by
      rw [hS]
      ring
    have e₃ : b * Real.exp ((2 * R * a₀ + C * δ₀ / L ^ 2) * η) *
        Real.exp ((2 * R * a₀ + C * δ₀ / L ^ 2) * towerSpacingSum L k (L * η)) =
        b * Real.exp ((2 * R * a₀ + C * δ₀ / L ^ 2) * towerSpacingSum L (k + 1) η) := by
      rw [hS, mul_add, Real.exp_add]
      ring
    have ha' : a + (linkStokesConstant ι L * δ₀ + C' * a₀ ^ 2) / L * η +
        (linkStokesConstant ι L * δ₀ + C' * a₀ ^ 2) / L * towerSpacingSum L k (L * η) ≤ a₀ := by
      rw [e₂]
      exact ha
    have hb' : b * Real.exp ((2 * R * a₀ + C * δ₀ / L ^ 2) * η) *
        Real.exp ((2 * R * a₀ + C * δ₀ / L ^ 2) * towerSpacingSum L k (L * η)) ≤ δ₀ := by
      rw [e₃]
      exact hb
    obtain ⟨ih₁, ih₂⟩ := ih Z' (L * η) (a + (linkStokesConstant ι L * δ₀ + C' * a₀ ^ 2) / L * η)
      (b * Real.exp ((2 * R * a₀ + C * δ₀ / L ^ 2) * η)) hN (by positivity) hη1''
      (by positivity) (by positivity) ha' hb' hlink hplaq
    refine ⟨fun c ↦ ?_, fun P ↦ ?_⟩
    · have h := ih₁ c
      rw [e₁, e₂] at h
      exact h
    · have h := ih₂ P
      rw [e₁, e₃] at h
      exact h

end Tower

end LatticeGauge
