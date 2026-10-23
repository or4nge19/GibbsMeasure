/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength

/-!
# The step counter of the large-field regions: the pre-payment induction

T. Bałaban, CMP 122 (1989) 355, pp. 383–387, (1.80)–(1.89) (checked on the original): the
large-field factor of a component `Z` of the large-field region of level `j` is written
`exp (-κ_j(Z) - 2 p₀(g_{j(Z)}))`, the numbers `κ_j(Z)` being defined inductively along the steps
((1.82) a fresh region, (1.83) a step creating no large field, p. 386 a component re-created by
the operation `𝐑`, (1.84)–(1.85) a join), and the statement (1.80) is that `κ_j(Z)` pays for the
growth of the region during the steps it still has to wait. The printed induction has known
defects (the step counter `K` is defined as a least positive integer but used with `K = 0`, the
linear size `d′_j` is not defined, the slow variation of `p₀` is used without proof: errata
ER-197, ER-198 of the review E10); the companion account [CA] III, §9.2, rewrites it in cell
counts with an explicit clock and core, Proposition `9.2:prop-prepayment-induction`, whose proof
is complete. This file formalizes that proposition at the level of its data.

**Data** (`LineageEvent`; [CA] Defs `9.2:def-construction-outcomes`, `9.2:def-histories-ages`,
`9.2:def-prepayment-numbers`). Members `Z` of a lineage at levels `lev Z`; each member arises by
an event from members of the previous level: a **join** (creation or join: old constituents `v`
of the previous level and new constituents `W` created at the level, `(m, q′) ≠ (1, 0)`), a
**quiet** step, or a **re-creation** (the predecessor was re-created by `𝐑`). Each member carries
the linear size `y Z = d′(𝒞(Z))` of its core, its charged volume `size Z = √d |Z|`, its clock
`K Z` and its first index `jidx Z`; each new constituent carries the linear size `dW W`.

**The pre-payment numbers** satisfy the recursion (κ1)–(κ3) of [CA] (9.2), with charges
`c_n (= C M^d R_n^{d+1})`, deposits `D_n` and incomes `P_n = p₀(g_n)`:
* join: `κ Z = ∑_v (κ v + 2 P_{j(v)}) + ∑_W (D_n (dW W + 1) + 2 P_n) - c_n size Z - 2 P_{j(Z)}`;
* quiet: `κ Z = κ Z₀ - c_n size Z`;
* re-creation: `κ Z = κ Z₀ + P_{n-1} - c_n size Z`.

**Theorem** (`prepayment_induction`, [CA] Prop `9.2:prop-prepayment-induction`): under the
geometric facts of the construction ((b) cores and connectors, (c) the clock, the coarsening of
the linear size `d′(π A) ≤ d′(A)/ℓ_n`), the flow facts ((C0a) slow variation of the incomes,
(C0b) monotone charges and lengths, (C0c) coarsening ratios `ℓ_n ∈ {1, L}`, `L ≥ 5`, never two
consecutive `1`s) and the numerical conditions (d), every member has

  `κ Z ≥ Γ′_n c_n (y Z + 1) + 4 Γ c_n K Z`,  `Γ′_n = Γ` if `ℓ_n = L`, `3 Γ` if `ℓ_n = 1`,

in particular `κ Z ≥ Γ c_n > 0` (`le_of_prepayment_bound`), which gives the large-field factor
`exp (-κ - 2 P_j) < exp (-2 P_j)` (`exp_neg_prepayment_lt`): Bałaban's fundamental inequality
(1.89) `𝐓′_k(X) 1 ≤ exp (-2 (1 + β₀)⁻¹ p₀(g_k))` in the cell units of [CA] Cor
`9.2:cor-fundamental-inequality`.

**Cells** ([CA] III Def `9.2:def-cells-coarsening`). The cells of a level are indexed by `ℤ^ι`;
the coarsening map `π_n A = ⌊A / ℓ_n⌋` (`coarsenCells`), the neighbourhoods `A^{~s}`
(`cellNbhd`), Bałaban's ten-layer operation `S_n(A) = (π_n A)^{~10}` (`tenLayerStep`) and the
unconstrained linear size `d′(A)` (`cellLinearSize`, the carrier's `treeLength` with the whole
space as ambient set, below the constrained `d′_P`: `cellLinearSize_le_treeLength`). **Proved**:
the scaling step `d′(π_n A) ≤ d′(A)/ℓ_n` ([CA] III Lemma `9.2:lem-linear-size-properties` (b);
`cellLinearSize_coarsenCells_le`, by the argument of the carrier's `treeLength_coarse_le`), in
real numbers for finite `d′(A)` (`toReal_cellLinearSize_coarsenCells_le`), which is finite for
wall-connected `A` (`cellLinearSize_ne_top`). This is the hypothesis `hcore_quiet` of the
induction for `y Z = d′(𝒞(Z))`, since a quiet step coarsens the core.

The other geometric facts and the flow facts are hypotheses on the data: they are lemmas about
the construction (the lemma on cores and connectors, the clock lemma, the flow facts of clause
(0)), owed by the large-field lane where the construction is formalized.
-/

@[expose] public section

open Finset
open scoped ENNReal NNReal

namespace LatticeGauge.LargeField

/-- **The event producing a member of a lineage** ([CA] Def `9.2:def-construction-outcomes`):
a creation or join with old constituents `old` (members of the previous level) and new
constituents `new` (creation components of the level); a quiet step from `prev`; or a step from
`prev` after `prev` was re-created by the operation `𝐑`. -/
inductive LineageEvent (Mem New : Type*)
  | join (old : Finset Mem) (new : Finset New)
  | quiet (prev : Mem)
  | recreation (prev : Mem)

variable {Mem New : Type*}

section Arithmetic

/-- The weight `Γ′_n`: `Γ` if the coarsening ratio is `L`, `3 Γ` if it is `1`. -/
noncomputable def prepaymentWeight (Γ L : ℝ) (ℓ : ℝ) : ℝ :=
  if ℓ = L then Γ else 3 * Γ

theorem le_prepaymentWeight {Γ L ℓ : ℝ} (hΓ : 0 ≤ Γ) : Γ ≤ prepaymentWeight Γ L ℓ := by
  unfold prepaymentWeight
  split_ifs <;> linarith

theorem prepaymentWeight_le {Γ L ℓ : ℝ} (hΓ : 0 ≤ Γ) : prepaymentWeight Γ L ℓ ≤ 3 * Γ := by
  unfold prepaymentWeight
  split_ifs <;> linarith

/-- **The linear terms of a join** ([CA] proof of Prop `9.2:prop-prepayment-induction`): the
subtracted income `2 P_{j(Z)}` cancels one of the `m + q′` incomes, and each remaining one is at
least `2 (1 + β₀)⁻¹ P_n` by the slow variation of the incomes. -/
theorem sum_two_mul_income_sub_le {P : ℕ → ℝ} {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (hP : ∀ n, 0 ≤ P n)
    (hC0a : ∀ i n, i ≤ n → (1 + β₀)⁻¹ * P n ≤ P i) {jidx : Mem → ℕ} {old : Finset Mem}
    {new : Finset New} {n jZ : ℕ} (hold : ∀ v ∈ old, jidx v ≤ n)
    (hj : (∃ v ∈ old, jZ = jidx v) ∨ (new.Nonempty ∧ jZ = n)) :
    ((old.card + new.card : ℕ) - 1 : ℝ) * (2 * ((1 + β₀)⁻¹ * P n)) ≤
      ∑ v ∈ old, 2 * P (jidx v) + ∑ _W ∈ new, 2 * P n - 2 * P jZ := by
  classical
  set a := (1 + β₀)⁻¹ * P n with ha
  have ha0 : 0 ≤ a := mul_nonneg (inv_nonneg.2 (by linarith)) (hP n)
  have haP : a ≤ P n := by
    have h1 : (1 + β₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc a = (1 + β₀)⁻¹ * P n := rfl
      _ ≤ 1 * P n := mul_le_mul_of_nonneg_right h1 (hP n)
      _ = P n := one_mul _
  have hold' : ∀ v ∈ old, 2 * a ≤ 2 * P (jidx v) := fun v hv ↦ by
    linarith [hC0a (jidx v) n (hold v hv)]
  have hnew : (new.card : ℝ) * (2 * a) ≤ ∑ _W ∈ new, 2 * P n := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  rcases hj with ⟨v₀, hv₀, rfl⟩ | ⟨hne, rfl⟩
  · have hrest : ((old.card - 1 : ℕ) : ℝ) * (2 * a) ≤ ∑ v ∈ old.erase v₀, 2 * P (jidx v) := by
      rw [← card_erase_of_mem hv₀, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v hv ↦ hold' v (mem_of_mem_erase hv)
    have hsplit := add_sum_erase old (fun v ↦ 2 * P (jidx v)) hv₀
    have hcard : (1 : ℕ) ≤ old.card := card_pos.2 ⟨v₀, hv₀⟩
    have hcast : ((old.card + new.card : ℕ) - 1 : ℝ) =
        ((old.card - 1 : ℕ) : ℝ) + new.card := by
      push_cast [Nat.cast_sub hcard]
      ring
    rw [hcast]
    nlinarith
  · have hcard : (1 : ℕ) ≤ new.card := card_pos.2 hne
    have hnew' : ((new.card - 1 : ℕ) : ℝ) * (2 * a) + 2 * P jZ ≤ ∑ _W ∈ new, 2 * P jZ := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_sub hcard]
      push_cast
      have h1 : (0 : ℝ) ≤ (new.card : ℝ) - 1 := by
        have : (1 : ℝ) ≤ new.card := by exact_mod_cast hcard
        linarith
      have h2 : ((new.card : ℝ) - 1) * (2 * a) ≤ ((new.card : ℝ) - 1) * (2 * P jZ) :=
        mul_le_mul_of_nonneg_left (by linarith) h1
      linarith
    have hold'' : (old.card : ℝ) * (2 * a) ≤ ∑ v ∈ old, 2 * P (jidx v) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum hold'
    have hcast : ((old.card + new.card : ℕ) - 1 : ℝ) =
        (old.card : ℝ) + ((new.card - 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hcard]
      ring
    rw [hcast]
    nlinarith

end Arithmetic

section Induction

/-- **One old constituent of a join** ([CA] proof of Prop `9.2:prop-prepayment-induction`): with
`G = Γ′_{n+1} + 2 Γ ≤ 5 Γ` (and `G = 3 Γ` when the coarsening ratio of the constituent's level is
`1`), the charge of the coarsened core of an old constituent `v` is paid by `κ v` up to `4 Γ c′`. -/
theorem prepayment_old_le {Γ L G c' cv yv ℓv κv : ℝ} {Kv : ℕ} (hΓ : 0 ≤ Γ) (hc' : 0 ≤ c')
    (hcv : c' ≤ cv) (hy : 0 ≤ yv) (hL : 5 ≤ L) (hℓ : ℓv = 1 ∨ ℓv = L) (hG5 : G ≤ 5 * Γ)
    (hG3 : ℓv = 1 → G = 3 * Γ)
    (hIH : prepaymentWeight Γ L ℓv * cv * (yv + 1) + 4 * Γ * cv * Kv ≤ κv) :
    G * c' * (yv / ℓv + 1) ≤ κv + 4 * Γ * c' := by
  have hK : 0 ≤ 4 * Γ * cv * Kv := by
    have : 0 ≤ cv := hc'.trans hcv
    positivity
  rcases hℓ with h1 | hLv
  · have hW : prepaymentWeight Γ L ℓv = 3 * Γ := by
      have : ℓv ≠ L := by rw [h1]; linarith
      simp [prepaymentWeight, this]
    rw [hW] at hIH
    rw [h1, div_one, hG3 h1]
    have h3 : 3 * Γ * c' * (yv + 1) ≤ 3 * Γ * cv * (yv + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcv (by positivity)) (by positivity)
    have : 0 ≤ 4 * Γ * c' := by positivity
    linarith
  · have hW : prepaymentWeight Γ L ℓv = Γ := by simp [prepaymentWeight, hLv]
    rw [hW] at hIH
    rw [hLv]
    have hdiv : yv / L ≤ yv / 5 := div_le_div_of_nonneg_left hy (by norm_num) hL
    have h0 : 0 ≤ yv / L + 1 := by
      have : 0 ≤ yv / L := div_nonneg hy (by linarith)
      linarith
    have h1 : G * c' * (yv / L + 1) ≤ 5 * Γ * c' * (yv / L + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG5 hc') h0
    have h2 : 5 * Γ * c' * (yv / L + 1) ≤ 5 * Γ * c' * (yv / 5 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 5 * Γ * c' * (yv / 5 + 1) = Γ * c' * (yv + 1) + 4 * Γ * c' := by ring
    have h4 : Γ * c' * (yv + 1) ≤ Γ * cv * (yv + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcv hΓ) (by positivity)
    linarith

/-- **One new constituent of a join**: its charge is paid by its deposit, leaving
`D - 5 Γ c′ ≥ 0` over. -/
theorem prepayment_new_le {Γ G c' D w : ℝ} (hc' : 0 ≤ c') (hw : 0 ≤ w) (hG5 : G ≤ 5 * Γ)
    (hD5 : 5 * Γ * c' ≤ D) : G * c' * (w + 1) ≤ D * (w + 1) - (D - 5 * Γ * c') := by
  have h1 : G * c' * (w + 1) ≤ 5 * Γ * c' * (w + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG5 hc') (by linarith)
  have h2 : (D - 5 * Γ * c') * 1 ≤ (D - 5 * Γ * c') * (w + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- **The comparison closing a join** ([CA] (9.2.c) in the proof of Prop
`9.2:prop-prepayment-induction`): `4 m Γ c′ + 5 (N - 1) σ Γ c′ + 4 Γ c′ (c₀ + R)` is at most
`(N - 1) 2 a + q′ (D - 5 Γ c′)`, for `a ≥ Γ c′ (5 σ + 4 B + 4 c₀ + 4 R + 48)`,
`D ≥ Γ c′ (9 + 4 c₀ + 4 R)` and `(m, q′) ≠ (1, 0)`, `N = m + q′ ≥ 1`. -/
theorem prepayment_join_comparison {Γ c' σ c₀ R B a D : ℝ} {m q : ℕ} (hΓ : 0 < Γ)
    (hc' : 0 < c') (hσ : 0 ≤ σ) (hc₀ : 0 ≤ c₀) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (ha : Γ * c' * (5 * σ + 4 * B + 4 * c₀ + 4 * R + 48) ≤ a)
    (hD : Γ * c' * (9 + 4 * c₀ + 4 * R) ≤ D) (hN : (m, q) ≠ (1, 0)) (hN1 : 1 ≤ m + q) :
    4 * Γ * c' * m + 5 * Γ * c' * ((m + q : ℕ) - 1 : ℝ) * σ + 4 * Γ * c' * (c₀ + R) ≤
      ((m + q : ℕ) - 1 : ℝ) * (2 * a) + q * (D - 5 * Γ * c') := by
  have hΓc : 0 < Γ * c' := mul_pos hΓ hc'
  have hD5 : 0 ≤ D - 5 * Γ * c' := by
    have : 0 ≤ Γ * c' * (4 * c₀ + 4 * R) := by positivity
    nlinarith
  have hqD : 0 ≤ (q : ℝ) * (D - 5 * Γ * c') := mul_nonneg (Nat.cast_nonneg _) hD5
  by_cases h2 : 2 ≤ m + q
  · set x : ℝ := ((m + q : ℕ) - 1 : ℝ) with hx
    have hx1 : 1 ≤ x := by
      have : (2 : ℝ) ≤ ((m + q : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have hm : (m : ℝ) ≤ 2 * x := by
      have h1 : (m : ℝ) ≤ ((m + q : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m q
      have h2' : (2 : ℝ) ≤ ((m + q : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have ha' : Γ * c' * (8 + 5 * σ + 4 * c₀ + 4 * R) ≤ a := by
      have : Γ * c' * (8 + 5 * σ + 4 * c₀ + 4 * R) ≤
          Γ * c' * (5 * σ + 4 * B + 4 * c₀ + 4 * R + 48) :=
        mul_le_mul_of_nonneg_left (by linarith) hΓc.le
      linarith
    have ha0 : 0 ≤ a := le_trans (by positivity) ha'
    have e1 : 4 * Γ * c' * m ≤ 4 * Γ * c' * (2 * x) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have e2 : 4 * Γ * c' * (c₀ + R) * 1 ≤ 4 * Γ * c' * (c₀ + R) * x :=
      mul_le_mul_of_nonneg_left hx1 (by positivity)
    have e3 : x * (Γ * c' * (8 + 5 * σ + 4 * c₀ + 4 * R)) ≤ x * a :=
      mul_le_mul_of_nonneg_left ha' (by linarith)
    have e4 : x * a ≤ x * (2 * a) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e5 : 4 * Γ * c' * (2 * x) + 5 * Γ * c' * x * σ + 4 * Γ * c' * (c₀ + R) * x =
        x * (Γ * c' * (8 + 5 * σ + 4 * c₀ + 4 * R)) := by ring
    linarith
  · have hsum : m + q = 1 := by omega
    have hm0 : m = 0 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exact h
      · exfalso
        apply hN
        have hq : q = 0 := by omega
        have hm1 : m = 1 := by omega
        rw [hm1, hq]
    have hq1 : q = 1 := by omega
    rw [hsum, hm0, hq1]
    have : 4 * Γ * c' * (c₀ + R) ≤ D - 5 * Γ * c' := by nlinarith
    push_cast
    linarith


/-- **The quiet step of the pre-payment induction** ([CA] proof of Prop
`9.2:prop-prepayment-induction`, quiet step; CMP 122 (1989) 355, (1.83)): the charge of the
descendant and the decrease of the clock are paid by the margin of the predecessor. -/
theorem prepayment_quiet_step {Γ L c c' x yZ size κ₀ κZ : ℝ} {ℓn ℓn' : ℝ} {K₀ KZ : ℕ}
    (hΓ : 0 ≤ Γ) (hc' : 0 ≤ c') (hcc : c' ≤ c) (hx : 0 ≤ x) (hyZ : 0 ≤ yZ) (hL : 5 ≤ L)
    (hℓ : ℓn = 1 ∨ ℓn = L) (hℓ1 : ℓn = 1 → ℓn' = L)
    (hy : yZ ≤ x / ℓn) (hsize : size ≤ Γ * (yZ + 1)) (hK : KZ + 1 ≤ K₀)
    (hκ : κZ = κ₀ - c' * size)
    (hIH : prepaymentWeight Γ L ℓn * c * (x + 1) + 4 * Γ * c * K₀ ≤ κ₀) :
    prepaymentWeight Γ L ℓn' * c' * (yZ + 1) + 4 * Γ * c' * KZ ≤ κZ := by
  have hK' : (KZ : ℝ) + 1 ≤ K₀ := by exact_mod_cast hK
  have hc0 : 0 ≤ c := hc'.trans hcc
  have hW' := prepaymentWeight_le (L := L) (ℓ := ℓn') hΓ
  have hΓc' : 0 ≤ Γ * c' := mul_nonneg hΓ hc'
  have hΓc : 0 ≤ Γ * c := mul_nonneg hΓ hc0
  -- the clock: `4 Γ c K₀ ≥ 4 Γ c' KZ + 4 Γ c'`
  have hclock : 4 * Γ * c' * KZ + 4 * Γ * c' ≤ 4 * Γ * c * K₀ := by
    have h1 : 4 * Γ * c' * (KZ + 1) ≤ 4 * Γ * c' * K₀ :=
      mul_le_mul_of_nonneg_left hK' (by positivity)
    have h2 : 4 * Γ * c' * K₀ ≤ 4 * Γ * c * K₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcc (by positivity))
        (by linarith)
    linarith
  have hchg : c' * size ≤ Γ * c' * (yZ + 1) := by
    have := mul_le_mul_of_nonneg_left hsize hc'
    linarith
  rcases hℓ with h1 | hLn
  · -- `ℓ_n = 1`: `Γ′_n = 3 Γ`, `Γ′_{n+1} = Γ`
    have hWn : prepaymentWeight Γ L ℓn = 3 * Γ := by
      have : ℓn ≠ L := by rw [h1]; linarith
      simp [prepaymentWeight, this]
    have hWn' : prepaymentWeight Γ L ℓn' = Γ := by simp [prepaymentWeight, hℓ1 h1]
    rw [hWn] at hIH
    rw [hWn', hκ]
    rw [h1, div_one] at hy
    have hyx : Γ * c' * (yZ + 1) ≤ Γ * c * (x + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hcc hΓ) (by linarith) (by linarith) hΓc
    have h3 : 0 ≤ Γ * c * (x + 1) := mul_nonneg hΓc (by linarith)
    linarith
  · -- `ℓ_n = L ≥ 5`: `Γ′_n = Γ`, `Γ′_{n+1} ≤ 3 Γ`
    have hWn : prepaymentWeight Γ L ℓn = Γ := by simp [prepaymentWeight, hLn]
    rw [hWn] at hIH
    rw [hLn] at hy
    have hyx : yZ + 1 ≤ x / 5 + 1 := by
      have : x / L ≤ x / 5 := div_le_div_of_nonneg_left hx (by norm_num) hL
      linarith
    have hA : (prepaymentWeight Γ L ℓn' + Γ) * c' * (yZ + 1) ≤ 4 * Γ * c' * (x / 5 + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hc') hyx (by linarith)
        (by positivity)
    have hB : Γ * c' * x ≤ Γ * c * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcc hΓ) hx
    have hB0 : 0 ≤ Γ * c' * x := mul_nonneg hΓc' hx
    rw [hκ]
    linarith

/-- **The re-creation step of the pre-payment induction** ([CA] proof of Prop
`9.2:prop-prepayment-induction`, re-creation; CMP 122 (1989) 355, p. 386): a component re-created
by `𝐑` fits in a cube of `101` cells per axis, so its core has `d′ + 1 ≤ B = √d 101^d` and its
clock is at most `10 + R`; the income `P_n` of the re-creation pays its charge and clock. -/
theorem prepayment_recreation_step {Γ L c c' P R R' B yZ size κ₀ κZ β₀ σ c₀ : ℝ} {ℓn' : ℝ}
    {KZ : ℕ} (hΓ : 0 ≤ Γ) (hc' : 0 ≤ c') (hcc : c' ≤ c) (hRR : R' ≤ R) (hβ₀ : 0 ≤ β₀)
    (hσ : 0 ≤ σ) (hc₀ : 0 ≤ c₀) (hP : 0 ≤ P) (hy : yZ + 1 ≤ B) (hy0 : 0 ≤ yZ + 1)
    (hsize : size ≤ Γ * (yZ + 1)) (hK : (KZ : ℝ) ≤ 10 + R') (hκ₀ : 0 ≤ κ₀)
    (hκ : κZ = κ₀ + P - c' * size)
    (hPd : Γ * c * (5 * σ + 4 * B + 4 * c₀ + 4 * R + 48) ≤ (1 + β₀)⁻¹ * P) :
    prepaymentWeight Γ L ℓn' * c' * (yZ + 1) + 4 * Γ * c' * KZ ≤ κZ := by
  have hW' := prepaymentWeight_le (L := L) (ℓ := ℓn') hΓ
  have hPP : (1 + β₀)⁻¹ * P ≤ P := by
    have h1 : (1 + β₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith
  have hchg : c' * size ≤ Γ * c' * (yZ + 1) := by
    have := mul_le_mul_of_nonneg_left hsize hc'
    linarith
  have h1 : prepaymentWeight Γ L ℓn' * c' * (yZ + 1) ≤ 3 * Γ * c' * (yZ + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW' hc') hy0
  have h2 : 4 * Γ * c' * KZ ≤ 4 * Γ * c' * (10 + R') :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have h3 : 4 * Γ * c' * (yZ + 1) ≤ 4 * Γ * c' * B :=
    mul_le_mul_of_nonneg_left hy (by positivity)
  have hB0 : 0 ≤ B := hy0.trans hy
  have hR'0 : 0 ≤ 10 + R' := le_trans (by positivity) (Nat.cast_nonneg KZ |>.trans hK)
  have h4 : 4 * Γ * c' * (B + 10 + R') ≤ Γ * c * (5 * σ + 4 * B + 4 * c₀ + 4 * R + 48) := by
    have e1 : Γ * c' * (4 * B + 40 + 4 * R') ≤ Γ * c * (4 * B + 40 + 4 * R') :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcc hΓ) (by linarith)
    have e2 : Γ * c * (4 * B + 40 + 4 * R') ≤ Γ * c * (5 * σ + 4 * B + 4 * c₀ + 4 * R + 48) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hΓ (hc'.trans hcc))
    nlinarith
  rw [hκ]
  nlinarith

variable {lev : Mem → ℕ} {κ y size : Mem → ℝ} {K jidx : Mem → ℕ} {dW : New → ℝ}
  {c P D R ℓ : ℕ → ℝ} {Γ L β₀ σ c₀ B : ℝ}

/-- **The join step of the pre-payment induction** ([CA] proof of Prop
`9.2:prop-prepayment-induction`, creation or join; CMP 122 (1989) 355, (1.84)–(1.88)). -/
theorem prepayment_join_step {Z : Mem} {old : Finset Mem} {new : Finset New}
    (hold : ∀ v ∈ old, lev v + 1 = lev Z) (hN : (old.card, new.card) ≠ (1, 0))
    (hN1 : 1 ≤ old.card + new.card)
    (hj : (∃ v ∈ old, jidx Z = jidx v) ∨ (new.Nonempty ∧ jidx Z = lev Z))
    (hj_le : ∀ v ∈ old, jidx v ≤ lev v)
    (hκ : κ Z = ∑ v ∈ old, (κ v + 2 * P (jidx v)) +
      ∑ W ∈ new, (D (lev Z) * (dW W + 1) + 2 * P (lev Z)) - c (lev Z) * size Z -
      2 * P (jidx Z))
    (hIH : ∀ v ∈ old, prepaymentWeight Γ L (ℓ (lev v)) * c (lev v) * (y v + 1) +
      4 * Γ * c (lev v) * K v ≤ κ v)
    (hy0 : ∀ v ∈ old, 0 ≤ y v) (hdW0 : ∀ W ∈ new, 0 ≤ dW W)
    (hsize : size Z ≤ Γ * (y Z + 1))
    (hcore : y Z + 1 ≤ ∑ v ∈ old, (y v / ℓ (lev v) + 1) + ∑ W ∈ new, (dW W + 1) +
      ((old.card + new.card : ℕ) - 1 : ℝ) * σ)
    (hclock : (K Z : ℝ) ≤ (y Z + 1) / 4 + c₀ + R (lev Z))
    (hP0 : ∀ n, 0 ≤ P n) (hβ₀ : 0 ≤ β₀) (hC0a : ∀ i n, i ≤ n → (1 + β₀)⁻¹ * P n ≤ P i)
    (hc : ∀ n, 0 < c n) (hc_anti : ∀ n, c (n + 1) ≤ c n) (hR0 : ∀ n, 0 ≤ R n)
    (hℓ : ∀ n, ℓ n = 1 ∨ ℓ n = L) (hℓ1 : ∀ n, ℓ n = 1 → ℓ (n + 1) = L) (hL : 5 ≤ L)
    (hΓ : 0 < Γ) (hσ : 0 ≤ σ) (hc₀ : 0 ≤ c₀) (hB : 0 ≤ B)
    (hD : Γ * c (lev Z) * (9 + 4 * c₀ + 4 * R (lev Z)) ≤ D (lev Z))
    (hPd : Γ * c (lev Z) * (5 * σ + 4 * B + 4 * c₀ + 4 * R (lev Z) + 48) ≤
      (1 + β₀)⁻¹ * P (lev Z)) :
    prepaymentWeight Γ L (ℓ (lev Z)) * c (lev Z) * (y Z + 1) + 4 * Γ * c (lev Z) * K Z ≤
      κ Z := by
  have hc' := hc (lev Z)
  have hΓ'3 : prepaymentWeight Γ L (ℓ (lev Z)) ≤ 3 * Γ := prepaymentWeight_le hΓ.le
  have hΓ'1 : Γ ≤ prepaymentWeight Γ L (ℓ (lev Z)) := le_prepaymentWeight hΓ.le
  have hG5 : prepaymentWeight Γ L (ℓ (lev Z)) + 2 * Γ ≤ 5 * Γ := by linarith
  have hG0 : 0 ≤ prepaymentWeight Γ L (ℓ (lev Z)) + 2 * Γ := by linarith
  have hold_step : ∀ v ∈ old, (prepaymentWeight Γ L (ℓ (lev Z)) + 2 * Γ) * c (lev Z) *
      (y v / ℓ (lev v) + 1) ≤ κ v + 4 * Γ * c (lev Z) := by
    intro v hv
    refine prepayment_old_le hΓ.le hc'.le ?_ (hy0 v hv) hL (hℓ (lev v)) hG5 ?_ (hIH v hv)
    · rw [← hold v hv]; exact hc_anti _
    · intro h1
      have hℓm : ℓ (lev Z) = L := by rw [← hold v hv]; exact hℓ1 _ h1
      simp [prepaymentWeight, hℓm]
      ring
  have hD5 : 5 * Γ * c (lev Z) ≤ D (lev Z) := by
    have : 0 ≤ Γ * c (lev Z) * (4 * c₀ + 4 * R (lev Z)) := by have := hR0 (lev Z); positivity
    nlinarith
  have hnew_step : ∀ W ∈ new, (prepaymentWeight Γ L (ℓ (lev Z)) + 2 * Γ) * c (lev Z) *
      (dW W + 1) ≤ D (lev Z) * (dW W + 1) - (D (lev Z) - 5 * Γ * c (lev Z)) :=
    fun W hW ↦ prepayment_new_le hc'.le (hdW0 W hW) hG5 hD5
  have hlin := sum_two_mul_income_sub_le (New := New) hβ₀ hP0 hC0a (old := old) (new := new)
    (n := lev Z) (jZ := jidx Z) (fun v hv ↦ (hj_le v hv).trans (by rw [← hold v hv]; omega)) hj
  have hcomp := prepayment_join_comparison (m := old.card) (q := new.card) hΓ hc' hσ hc₀
    (hR0 (lev Z)) hB hPd hD hN hN1
  have hold_sum := sum_le_sum hold_step
  have hnew_sum := sum_le_sum hnew_step
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hold_sum
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hnew_sum
  have hcore' := mul_le_mul_of_nonneg_left hcore (mul_nonneg hG0 hc'.le)
  have hexp : (prepaymentWeight Γ L (ℓ (lev Z)) + 2 * Γ) * c (lev Z) *
      (∑ v ∈ old, (y v / ℓ (lev v) + 1) + ∑ W ∈ new, (dW W + 1) +
        ((old.card + new.card : ℕ) - 1 : ℝ) * σ) =
      ∑ v ∈ old, (prepaymentWeight Γ L (ℓ (lev Z)) + 2 * Γ) * c (lev Z) *
          (y v / ℓ (lev v) + 1) +
        ∑ W ∈ new, (prepaymentWeight Γ L (ℓ (lev Z)) + 2 * Γ) * c (lev Z) * (dW W + 1) +
        (prepaymentWeight Γ L (ℓ (lev Z)) + 2 * Γ) * c (lev Z) *
          (((old.card + new.card : ℕ) - 1 : ℝ) * σ) := by
    rw [mul_add, mul_add, mul_sum, mul_sum]
  rw [hexp] at hcore'
  have hNr0 : (0 : ℝ) ≤ ((old.card + new.card : ℕ) - 1 : ℝ) := by
    have : (1 : ℝ) ≤ ((old.card + new.card : ℕ) : ℝ) := by exact_mod_cast hN1
    linarith
  have hσ' : (prepaymentWeight Γ L (ℓ (lev Z)) + 2 * Γ) * c (lev Z) *
      ((old.card + new.card : ℕ) - 1 : ℝ) * σ ≤
      5 * Γ * c (lev Z) * ((old.card + new.card : ℕ) - 1 : ℝ) * σ := by
    have := mul_le_mul_of_nonneg_right hG5
      (by positivity : (0 : ℝ) ≤ c (lev Z) * (((old.card + new.card : ℕ) - 1 : ℝ) * σ))
    calc _ = (prepaymentWeight Γ L (ℓ (lev Z)) + 2 * Γ) *
          (c (lev Z) * (((old.card + new.card : ℕ) - 1 : ℝ) * σ)) := by ring
      _ ≤ 5 * Γ * (c (lev Z) * (((old.card + new.card : ℕ) - 1 : ℝ) * σ)) := this
      _ = _ := by ring
  have hsizec : c (lev Z) * size Z ≤ Γ * c (lev Z) * (y Z + 1) := by
    have := mul_le_mul_of_nonneg_left hsize hc'.le
    linarith
  have hclockc : 4 * Γ * c (lev Z) * K Z ≤
      4 * Γ * c (lev Z) * ((y Z + 1) / 4 + c₀ + R (lev Z)) :=
    mul_le_mul_of_nonneg_left hclock (by positivity)
  have hκ' : κ Z = ∑ v ∈ old, κ v + ∑ W ∈ new, D (lev Z) * (dW W + 1) +
      (∑ v ∈ old, 2 * P (jidx v) + ∑ _W ∈ new, 2 * P (lev Z) - 2 * P (jidx Z)) -
      c (lev Z) * size Z := by
    rw [hκ, sum_add_distrib, sum_add_distrib]
    ring
  have hcσ : (prepaymentWeight Γ L (ℓ (lev Z)) + 2 * Γ) * c (lev Z) *
      (((old.card + new.card : ℕ) - 1 : ℝ) * σ) =
      (prepaymentWeight Γ L (ℓ (lev Z)) + 2 * Γ) * c (lev Z) *
        ((old.card + new.card : ℕ) - 1 : ℝ) * σ := by ring
  rw [hκ']
  linarith

variable {ev : Mem → LineageEvent Mem New}

/-- **The pre-payment induction** ([CA] Prop `9.2:prop-prepayment-induction`; the step counter
of CMP 122 (1989) 355, (1.80)–(1.88)): along a lineage whose members satisfy the recursion
(κ1)–(κ3) of the pre-payment numbers, the geometric facts of the construction (cores and
connectors (b), the clock (c)), the flow facts (C0a)–(C0c) and the numerical conditions (d),
every member `Z` of level `n` has `κ Z ≥ Γ′_n c_n (d′(𝒞(Z)) + 1) + 4 Γ c_n K(Z)`. -/
theorem prepayment_induction
    -- the structure of the lineage
    (hjoin_lev : ∀ Z old new, ev Z = .join old new → ∀ v ∈ old, lev v + 1 = lev Z)
    (hjoin_N : ∀ Z old new, ev Z = .join old new → (old.card, new.card) ≠ (1, 0))
    (hjoin_N1 : ∀ Z old new, ev Z = .join old new → 1 ≤ old.card + new.card)
    (hjoin_j : ∀ Z old new, ev Z = .join old new →
      (∃ v ∈ old, jidx Z = jidx v) ∨ (new.Nonempty ∧ jidx Z = lev Z))
    (hquiet_lev : ∀ Z Z₀, ev Z = .quiet Z₀ → lev Z₀ + 1 = lev Z)
    (hrec_lev : ∀ Z Z₀, ev Z = .recreation Z₀ → lev Z₀ + 1 = lev Z)
    (hj_le : ∀ Z, jidx Z ≤ lev Z)
    -- the recursion (κ1)–(κ3)
    (hκ_join : ∀ Z old new, ev Z = .join old new → κ Z = ∑ v ∈ old, (κ v + 2 * P (jidx v)) +
      ∑ W ∈ new, (D (lev Z) * (dW W + 1) + 2 * P (lev Z)) - c (lev Z) * size Z -
      2 * P (jidx Z))
    (hκ_quiet : ∀ Z Z₀, ev Z = .quiet Z₀ → κ Z = κ Z₀ - c (lev Z) * size Z)
    (hκ_rec : ∀ Z Z₀, ev Z = .recreation Z₀ → κ Z = κ Z₀ + P (lev Z₀) - c (lev Z) * size Z)
    -- the geometric facts (b), (c)
    (hy0 : ∀ Z, 0 ≤ y Z) (hdW0 : ∀ W, 0 ≤ dW W) (hsize : ∀ Z, size Z ≤ Γ * (y Z + 1))
    (hcore_join : ∀ Z old new, ev Z = .join old new →
      y Z + 1 ≤ ∑ v ∈ old, (y v / ℓ (lev v) + 1) + ∑ W ∈ new, (dW W + 1) +
        ((old.card + new.card : ℕ) - 1 : ℝ) * σ)
    (hcore_quiet : ∀ Z Z₀, ev Z = .quiet Z₀ → y Z ≤ y Z₀ / ℓ (lev Z₀))
    (hclock_join : ∀ Z old new, ev Z = .join old new →
      (K Z : ℝ) ≤ (y Z + 1) / 4 + c₀ + R (lev Z))
    (hclock_quiet : ∀ Z Z₀, ev Z = .quiet Z₀ → K Z + 1 ≤ K Z₀)
    (hrec_core : ∀ Z Z₀, ev Z = .recreation Z₀ → y Z + 1 ≤ B)
    (hrec_clock : ∀ Z Z₀, ev Z = .recreation Z₀ → (K Z : ℝ) ≤ 10 + R (lev Z))
    -- the flow facts (C0a)–(C0c)
    (hP0 : ∀ n, 0 ≤ P n) (hβ₀ : 0 ≤ β₀) (hC0a : ∀ i n, i ≤ n → (1 + β₀)⁻¹ * P n ≤ P i)
    (hc : ∀ n, 0 < c n) (hc_anti : ∀ n, c (n + 1) ≤ c n) (hR0 : ∀ n, 0 ≤ R n)
    (hR_anti : ∀ n, R (n + 1) ≤ R n)
    (hℓ : ∀ n, ℓ n = 1 ∨ ℓ n = L) (hℓ1 : ∀ n, ℓ n = 1 → ℓ (n + 1) = L) (hL : 5 ≤ L)
    -- the numerical conditions (d)
    (hΓ : 0 < Γ) (hσ : 0 ≤ σ) (hc₀ : 0 ≤ c₀) (hB : 0 ≤ B)
    (hD : ∀ n, Γ * c n * (9 + 4 * c₀ + 4 * R n) ≤ D n)
    (hPd : ∀ n, Γ * c n * (5 * σ + 4 * B + 4 * c₀ + 4 * R n + 48) ≤ (1 + β₀)⁻¹ * P n)
    (Z : Mem) :
    prepaymentWeight Γ L (ℓ (lev Z)) * c (lev Z) * (y Z + 1) + 4 * Γ * c (lev Z) * K Z ≤ κ Z := by
  induction h : lev Z using Nat.strong_induction_on generalizing Z with
  | _ n ih =>
  subst h
  match hZ : ev Z with
  | .join old new =>
    have hIH : ∀ v ∈ old, prepaymentWeight Γ L (ℓ (lev v)) * c (lev v) * (y v + 1) +
        4 * Γ * c (lev v) * K v ≤ κ v := fun v hv ↦
      ih (lev v) (by have := hjoin_lev Z old new hZ v hv; omega) v rfl
    exact prepayment_join_step (hjoin_lev Z old new hZ) (hjoin_N Z old new hZ)
      (hjoin_N1 Z old new hZ) (hjoin_j Z old new hZ) (fun v _ ↦ hj_le v) (hκ_join Z old new hZ)
      hIH (fun v _ ↦ hy0 v) (fun W _ ↦ hdW0 W) (hsize Z) (hcore_join Z old new hZ)
      (hclock_join Z old new hZ) hP0 hβ₀ hC0a hc hc_anti hR0 hℓ hℓ1 hL hΓ hσ hc₀ hB
      (hD (lev Z)) (hPd (lev Z))
  | .quiet Z₀ =>
    have hlev := hquiet_lev Z Z₀ hZ
    have hIH := ih (lev Z₀) (by omega) Z₀ rfl
    refine prepayment_quiet_step hΓ.le (hc _).le ?_ (hy0 Z₀) (hy0 Z) hL (hℓ _) ?_
      (hcore_quiet Z Z₀ hZ) (hsize Z) (hclock_quiet Z Z₀ hZ) (hκ_quiet Z Z₀ hZ) hIH
    · rw [← hlev]; exact hc_anti _
    · intro h1; rw [← hlev]; exact hℓ1 _ h1
  | .recreation Z₀ =>
    have hlev := hrec_lev Z Z₀ hZ
    have hIH := ih (lev Z₀) (by omega) Z₀ rfl
    have hκ₀ : 0 ≤ κ Z₀ := by
      refine le_trans ?_ hIH
      have hW0 : 0 ≤ prepaymentWeight Γ L (ℓ (lev Z₀)) :=
        hΓ.le.trans (le_prepaymentWeight hΓ.le)
      have hc0 := (hc (lev Z₀)).le
      have hy := hy0 Z₀
      have hK : (0 : ℝ) ≤ K Z₀ := Nat.cast_nonneg _
      exact add_nonneg (mul_nonneg (mul_nonneg hW0 hc0) (by linarith))
        (mul_nonneg (mul_nonneg (by linarith) hc0) hK)
    refine prepayment_recreation_step (L := L) hΓ.le (hc _).le ?_ ?_ hβ₀ hσ hc₀ (hP0 _)
      (hrec_core Z Z₀ hZ) (by linarith [hy0 Z]) (hsize Z) (hrec_clock Z Z₀ hZ) hκ₀
      (hκ_rec Z Z₀ hZ) (hPd (lev Z₀))
    · rw [← hlev]; exact hc_anti _
    · rw [← hlev]; exact hR_anti _

end Induction

/-- **The pre-payment number is at least `Γ c_n > 0`** ([CA] Prop
`9.2:prop-prepayment-induction`, last sentence). -/
theorem le_of_prepayment_bound {Γ L ℓ c y K κ : ℝ} (hΓ : 0 ≤ Γ) (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hK : 0 ≤ K) (h : prepaymentWeight Γ L ℓ * c * (y + 1) + 4 * Γ * c * K ≤ κ) :
    Γ * c ≤ κ := by
  have h1 := le_prepaymentWeight (L := L) (ℓ := ℓ) hΓ
  have h2 : Γ * c * 1 ≤ prepaymentWeight Γ L ℓ * c * (y + 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 hc) (by linarith) zero_le_one
      (mul_nonneg (hΓ.trans h1) hc)
  have h3 : 0 ≤ 4 * Γ * c * K := by positivity
  linarith

/-- **The fundamental inequality** ([CA] Cor `9.2:cor-fundamental-inequality`; CMP 122 (1989) 355,
(1.89)): a pre-payment number `κ ≥ Γ c > 0` makes the large-field factor
`exp (-κ - 2 P_j)` at most `exp (-Γ c - 2 P_j) < exp (-2 P_j)`. -/
theorem exp_neg_prepayment_lt {Γ c κ P : ℝ} (hΓ : 0 < Γ) (hc : 0 < c) (h : Γ * c ≤ κ) :
    Real.exp (-κ - 2 * P) ≤ Real.exp (-(Γ * c) - 2 * P) ∧
      Real.exp (-(Γ * c) - 2 * P) < Real.exp (-(2 * P)) := by
  refine ⟨Real.exp_le_exp.2 (by linarith), Real.exp_lt_exp.2 ?_⟩
  have := mul_pos hΓ hc
  linarith

/-! ### Cells, coarsening and the linear size -/

section Cells

open EuclideanSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The coarsening map** `π_n` ([CA] III Def `9.2:def-cells-coarsening`): the cells of the next
level containing the cells of `A`, `x ↦ ⌊x / ℓ⌋` coordinatewise. -/
def coarsenCells (ℓ : ℕ) (A : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  A.image fun k i ↦ k i / (ℓ : ℤ)

/-- **The `s`-layer neighbourhood** `A^{~s}` of a set of cells: the cells at sup-distance at most
`s` from `A`. -/
def cellNbhd (s : ℕ) (A : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  A.biUnion fun x ↦ Fintype.piFinset fun i ↦ Finset.Icc (x i - s) (x i + s)

theorem mem_cellNbhd {s : ℕ} {A : Finset (ι → ℤ)} {y : ι → ℤ} :
    y ∈ cellNbhd s A ↔ ∃ x ∈ A, ∀ i, |y i - x i| ≤ s := by
  simp only [cellNbhd, Finset.mem_biUnion, Fintype.mem_piFinset, Finset.mem_Icc]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [abs_sub_le_iff]
  omega

/-- **Bałaban's ten-layer operation** `S_n(A) = (π_n A)^{~10}` ([CA] III (9.2.1); CMP 122 (1989)
355: cover the region by the smallest union of `L M R_{n+1}`-cubes and add ten layers). -/
def tenLayerStep (ℓ : ℕ) (A : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  cellNbhd 10 (coarsenCells ℓ A)

theorem coarsenCells_subset_tenLayerStep (ℓ : ℕ) (A : Finset (ι → ℤ)) :
    coarsenCells ℓ A ⊆ tenLayerStep ℓ A :=
  fun y hy ↦ mem_cellNbhd.2 ⟨y, hy, fun i ↦ by simp⟩

/-- **The unconstrained linear size** `d′(A)` ([CA] III (9.2.a)): the least length of a finite
connected union of segments meeting the closed cell of every member of `A`, in cell units. -/
noncomputable def cellLinearSize (A : Finset (ι → ℤ)) : ℝ≥0∞ :=
  treeLength Set.univ (unitCube '' (A : Set (ι → ℤ)))

omit [DecidableEq ι] in
/-- **`d′ ≤ d′_P`** ([CA] III (9.2.2)): the constrained linear size of Bałaban's construction,
with the trees inside the cells of `A` (the carrier's linear size), is at least `d′`. -/
theorem cellLinearSize_le_treeLength (A : Finset (ι → ℤ)) :
    cellLinearSize A ≤ treeLength (⋃ k ∈ A, unitCube k) (unitCube '' (A : Set (ι → ℤ))) :=
  treeLength_anti (Set.subset_univ _)

/-- **The linear size of a wall-connected set of cells is finite**: `d′(A) ≤ #A - 1`. -/
theorem cellLinearSize_ne_top {A : Finset (ι → ℤ)}
    (hA : ((SimpleGraph.addCayley (Set.range fun i : ι ↦ Pi.single i (1 : ℤ))).induce
      (A : Set (ι → ℤ))).Connected) : cellLinearSize A ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top A.card)
    ((cellLinearSize_le_treeLength A).trans (le_self_add.trans (treeLength_add_one_le_card hA)))

omit [DecidableEq ι] in
/-- **Scaling of the linear size** ([CA] III Lemma `9.2:lem-linear-size-properties` (b); CMP 116
(1.31)): `d′(π A) ≤ d′(A)/ℓ`, lengths in the cell units of each level. A network meeting the cells
of `A`, scaled by `ℓ⁻¹`, meets the cells of `π A` (the argument of `treeLength_coarse_le`). -/
theorem cellLinearSize_coarsenCells_le {ℓ : ℕ} (hℓ : 0 < ℓ) (A : Finset (ι → ℤ)) :
    cellLinearSize (coarsenCells ℓ A) ≤ (ℓ : ℝ≥0∞)⁻¹ * cellLinearSize A := by
  classical
  have hL₀ : (ℓ : ℝ≥0) ≠ 0 := by exact_mod_cast hℓ.ne'
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := (ℓ : ℝ)⁻¹ • LinearMap.id
  have hf_apply : ⇑f = ((ℓ : ℝ)⁻¹ • ·) := rfl
  have hf : LipschitzWith (ℓ : ℝ≥0)⁻¹ f := by
    have := lipschitzWith_smul (β := EuclideanSpace ℝ ι) ((ℓ : ℝ)⁻¹)
    rwa [nnnorm_inv, Real.nnnorm_natCast] at this
  calc cellLinearSize (coarsenCells ℓ A)
      ≤ treeLength (f '' Set.univ) ((f '' ·) '' (unitCube '' (A : Set (ι → ℤ)))) := by
        unfold cellLinearSize coarsenCells
        refine treeLength_le_treeLength (Set.subset_univ _) ?_
        rintro _ ⟨n, hn, rfl⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hn)
        exact ⟨f '' unitCube k, Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hk),
          hf_apply ▸ image_inv_smul_unitCube_subset hℓ k⟩
    _ ≤ ((ℓ : ℝ≥0)⁻¹ : ℝ≥0) * cellLinearSize A :=
        treeLength_image_le f.toAffineMap (inv_ne_zero hL₀) hf
    _ = (ℓ : ℝ≥0∞)⁻¹ * cellLinearSize A := by rw [ENNReal.coe_inv hL₀, ENNReal.coe_natCast]

omit [DecidableEq ι] in
/-- **The scaling step in real numbers**: for `d′(A) < ∞`,
`d′(π A) ≤ d′(A)/ℓ` (the hypothesis `hcore_quiet` of `prepayment_induction`). -/
theorem toReal_cellLinearSize_coarsenCells_le {ℓ : ℕ} (hℓ : 0 < ℓ) {A : Finset (ι → ℤ)}
    (hA : cellLinearSize A ≠ ⊤) :
    (cellLinearSize (coarsenCells ℓ A)).toReal ≤ (cellLinearSize A).toReal / ℓ := by
  have hfin : (ℓ : ℝ≥0∞)⁻¹ * cellLinearSize A ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast hℓ.ne')) hA
  calc (cellLinearSize (coarsenCells ℓ A)).toReal
      ≤ ((ℓ : ℝ≥0∞)⁻¹ * cellLinearSize A).toReal :=
        ENNReal.toReal_mono hfin (cellLinearSize_coarsenCells_le hℓ A)
    _ = (cellLinearSize A).toReal / ℓ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]

end Cells

end LatticeGauge.LargeField
