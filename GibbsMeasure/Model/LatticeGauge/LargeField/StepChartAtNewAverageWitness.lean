/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverageBound

/-!
# The bound on `B_n` under the first inequality alone at its own constants: a witness

Said first, what this does NOT show: ONE datum (`d = 2` (any index type of cardinality 2),
`L = 2`, `A = ℂ`, `M₀ = N = 16`, depth `K = 1`, level `i = 0`); the FLAT background `U = 1`, at
which the level-background premises hold with `Y_m = 0`, `α_m = 0` (no curved or regular
background is witnessed here); a CONSTANT Hermitian field `Y = (c₀ / 2) 1`.

What it shows: the hypotheses of `exists_norm_levelFieldN_twistField_sub_le_of_firstInequality`
(the loops of the levels within `ρ / 2`, the level backgrounds `exp (i Y_m)` with `‖Y_m‖ ≤ r₀`, the
plaquette bounds and the growth premise, the first inequality of CMP 99b (3.37) as `‖Y‖ ≤ e` with
`e L^{K-i} ≤ c₀`) hold JOINTLY at the theorem's own constants `c₀`, `C` (the ones chosen by its
proof, `Exists.choose`), at a NON-ZERO field, and the theorem then bounds every link of every
level of the torus.

* `norm_levelFieldN_twistField_sub_le_of_firstInequality_witness`
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-- Said first: ONE datum (`d = 2`, `L = 2`, `A = ℂ`, `M₀ = N = 16`, `K = 1`, `i = 0`), the flat
background `U = 1` (level backgrounds `Y_m = 0`, plaquette bounds `α_m = 0`) and a constant field;
it does not show the bound at a curved or a regular background.

**The bound on `B_n` under the first inequality of CMP 99b (3.37) alone, applied at its own
constants** (p. 406): with `c₀`, `C` the constants of
`exists_norm_levelFieldN_twistField_sub_le_of_firstInequality` (taken from the theorem itself),
the constant Hermitian field `Y = (c₀ / 2) 1` is non-zero, `e = c₀ / 2` meets `e L^{K-i} ≤ c₀`, and
every link `b` of the levels `m ≤ 1` has
`‖Ū^{1-m}(exp (i Y))(b) - Ū^{1-m}(1)(b)‖ ≤ C (c₀ / 2) 2^{1-m}`. -/
theorem norm_levelFieldN_twistField_sub_le_of_firstInequality_witness {ι : Type*} [Fintype ι]
    [LinearOrder ι] (hι : Fintype.card ι = 2) :
    (fun _ ↦ ((1 / 2 : ℝ) * (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality
        (ι := ι) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose_spec.2.choose) •
        (1 : selfAdjoint ℂ) : FineField ι ℂ 2 16 1) ≠ 0 ∧
    ∀ m, m ≤ 1 → ∀ b : LatticeLink (ι → ZMod (towerSize 2 16 m)) ι,
      ‖((levelFieldN ℂ 2 16 1 (twistField 1 (fun _ ↦ ((1 / 2 : ℝ) *
          (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality (ι := ι) (A := ℂ)
            (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose_spec.2.choose) •
          (1 : selfAdjoint ℂ) : FineField ι ℂ 2 16 1)) m b : unitary ℂ) : ℂ) -
          levelFieldN ℂ 2 16 1 1 m b‖ ≤
        (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality (ι := ι) (A := ℂ)
            (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2.choose *
          ((1 / 2 : ℝ) * (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality
            (ι := ι) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose_spec.2.choose) *
          (2 : ℝ) ^ (1 - m) := by
  obtain ⟨C, hCe⟩ : ∃ C : ℝ, C = (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality
      (ι := ι) (A := ℂ)
      (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2.choose :=
    ⟨_, rfl⟩
  have H0 := (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality (ι := ι) (A := ℂ)
      (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec
  rw [← hCe] at H0 ⊢
  obtain ⟨c₀, hc₀e⟩ : ∃ c₀ : ℝ, c₀ = (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality
      (ι := ι) (A := ℂ)
      (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose_spec.2.choose :=
    ⟨_, rfl⟩
  have hc₀ := (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality (ι := ι) (A := ℂ)
      (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.1
  rw [← hc₀e] at H0 hc₀ ⊢
  obtain ⟨ρ, hρe⟩ : ∃ ρ : ℝ, ρ = (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality
      (ι := ι) (A := ℂ)
      (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose := ⟨_, rfl⟩
  have hρ := (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality (ι := ι) (A := ℂ)
      (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose_spec.1
  rw [← hρe] at H0 hρ
  obtain ⟨C₁', hC₁'e⟩ : ∃ C₁' : ℝ,
      C₁' = (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality
      (ι := ι) (A := ℂ)
      (L := 2) le_rfl).choose_spec.2.choose := ⟨_, rfl⟩
  rw [← hC₁'e] at H0
  obtain ⟨r₀, hr₀e⟩ : ∃ r₀ : ℝ, r₀ = (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality
      (ι := ι) (A := ℂ)
      (L := 2) le_rfl).choose := ⟨_, rfl⟩
  have hr₀ := (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality (ι := ι) (A := ℂ)
      (L := 2) le_rfl).choose_spec.1
  rw [← hr₀e] at H0 hr₀
  clear hCe hc₀e hρe hC₁'e hr₀e
  obtain ⟨-, H⟩ := H0
  have hc₀2 : (0 : ℝ) < 1 / 2 * c₀ := mul_pos (by norm_num) hc₀
  obtain ⟨Y, hY⟩ : ∃ Y : FineField ι ℂ 2 16 1,
      Y = fun _ ↦ ((1 / 2 : ℝ) * c₀) • (1 : selfAdjoint ℂ) := ⟨_, rfl⟩
  rw [← hY]
  have hYl : ∀ l, ((Y l : selfAdjoint ℂ) : ℂ) = (((1 / 2 : ℝ) * c₀ : ℝ) : ℂ) := by
    intro l
    rw [hY]
    simp only [selfAdjoint.val_smul, selfAdjoint.val_one, Complex.real_smul, mul_one]
  refine ⟨fun h ↦ ?_, fun m hm b ↦ ?_⟩
  · obtain ⟨μ₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have h1 := hYl ⟨0, μ₀⟩
    rw [h, Pi.zero_apply, ZeroMemClass.coe_zero] at h1
    have h2 : ((1 / 2 : ℝ) * c₀ : ℝ) = 0 := by exact_mod_cast h1.symm
    exact hc₀2.ne' h2
  · have hYn : ∀ l : LatticeLink (ι → ZMod (towerSize 2 16 1)) ι,
        ‖((Y l : selfAdjoint ℂ) : ℂ)‖ ≤ 1 / 2 * c₀ := fun l ↦ by
      rw [hYl l, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀2]
    have hW : ∀ n, 0 ≤ n → n ≤ 1 → Unitary.toUnits ∘ levelFieldN ℂ 2 16 1
        (1 : LatticeLink (ι → ZMod (towerSize 2 16 1)) ι → unitary ℂ) n =
          expField (0 : LatticeLink (ι → ZMod (towerSize 2 16 n)) ι → ℂ) := by
      intro n _ _
      rw [levelFieldN_one, expField_zero]
      funext l
      simp
    have hρ2 : Real.exp ((2 * Fintype.card ι * ((2 : ℕ) : ℝ) + 2 * ((2 : ℕ) : ℝ)) * 0) - 1 <
        ρ / 2 := by
      rw [mul_zero, Real.exp_zero, sub_self]
      exact half_pos hρ
    have hloops := norm_loop_sub_one_lt_of_toUnits_levelFieldN_eq
      (1 : LatticeLink (ι → ZMod (towerSize 2 16 1)) ι → unitary ℂ)
      (fun n ↦ (0 : LatticeLink (ι → ZMod (towerSize 2 16 n)) ι → ℂ)) le_rfl hW
      (fun n _ _ l ↦ by rw [Pi.zero_apply, norm_zero]) hρ2
    have hYb : ∀ n, 0 < n → n ≤ 1 → ∀ l : LatticeLink (ι → ZMod (towerSize 2 16 n)) ι,
        Unitary.toUnits (levelFieldN ℂ 2 16 1
          (1 : LatticeLink (ι → ZMod (towerSize 2 16 1)) ι → unitary ℂ) n l) =
            expField (0 : LatticeLink (ι → ZMod (towerSize 2 16 n)) ι → ℂ) l ∧
          star ((0 : LatticeLink (ι → ZMod (towerSize 2 16 n)) ι → ℂ) l) =
            (0 : LatticeLink (ι → ZMod (towerSize 2 16 n)) ι → ℂ) l ∧
          ‖(0 : LatticeLink (ι → ZMod (towerSize 2 16 n)) ι → ℂ) l‖ ≤ r₀ := by
      intro n hn hn1 l
      refine ⟨congrFun (hW n hn.le hn1) l, by rw [Pi.zero_apply, star_zero], ?_⟩
      rw [Pi.zero_apply, norm_zero]
      exact hr₀.le
    have hp : ∀ n, 0 < n → n ≤ 1 → ∀ p : LatticePlaquette (ι → ZMod (towerSize 2 16 n)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1)
          (expField (0 : LatticeLink (ι → ZMod (towerSize 2 16 n)) ι → ℂ)) p : ℂˣ) : ℂ) - 1‖ ≤
          (0 : ℕ → ℝ) n := by
      intro n _ _ p
      rw [expField_zero]
      simp [plaquetteHolonomy, squareHolonomy]
    have hΛ : ∀ n, 0 ≤ n → n ≤ 1 →
        ∏ l ∈ Ico n 1, (((2 : ℕ) : ℝ) + 2 * Fintype.card ι * (C₁' * (0 : ℕ → ℝ) (l + 1))) ≤
          2 * ((2 : ℕ) : ℝ) ^ (1 - n) := by
      intro n _ _
      simp only [Pi.zero_apply, mul_zero, add_zero, prod_const, Nat.card_Ico]
      exact le_mul_of_one_le_left (pow_nonneg (by norm_num) _) (by norm_num)
    have he : 1 / 2 * c₀ * ((2 : ℕ) : ℝ) ^ (1 - 0) ≤ c₀ :=
      le_of_eq (by rw [Nat.sub_zero, pow_one]; push_cast; ring)
    have h := H 16 (by norm_num [coarsePlaquetteRadius, hι]) (by norm_num) 16 1 le_rfl 1 0 hloops
      (fun n ↦ 0) 0 hYb (fun _ _ _ ↦ le_rfl) hp hΛ Y (1 / 2 * c₀) hc₀2.le hYn he m
      (Nat.zero_le m) hm b
    simpa only [Nat.cast_ofNat] using h

end LatticeGauge
