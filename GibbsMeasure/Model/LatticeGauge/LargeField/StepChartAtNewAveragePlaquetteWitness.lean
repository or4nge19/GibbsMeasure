/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAveragePlaquette
public import GibbsMeasure.Model.LatticeGauge.ConstantCurvatureTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationCounterexample
public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorantTower
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary

/-!
# Witnesses of the bound at one row at the plaquette bound (52), with every hypothesis shown

A witness of `exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le` (the
bound on the moves of the averages under the first inequality of CMP 99b (3.37), PDF p. 406:
"Denoting Ũ′ⁿ = exp iB_n, we have |B_n| < O(1)α₁Lⁿξ"), in the form that names that theorem's
constants by choice and shows each of its hypotheses at the displayed datum. NOT a witness of CMP
99b (3.81): the second inequality of (3.37), the block-sum averages `Q_j` and the argument `A′` of
(3.81) do not occur in this statement. The left side is shown positive at the finest level `m = K`
only, where the average is the field itself (`levelFieldN_self`); no average of a level `m < K` is
shown to move. The row of the positive side is `⟨towerIndex 2 56 2 1 0, 0⟩` with `y = 0`: its first
cone condition and `towerIndex … y = c.site` hold by reflexivity and are not displayed. The colour
algebra is `ℂ`.

Said first, what this does NOT show: a non-commutative colour algebra (here `A = ℂ`); more than one
datum per statement (`d = 2` with the index type `Fin 2`, `L = 2`, `N = 56`, depth `K = 2`,
level `1`); a non-constant twist (`Y = s 1`, `s = min c₀ 1 / 4`); a non-zero left side at a level
other than the finest one (the left side is shown positive at the level `K = 2` only); the region
forms and the bound on the logarithm `levelCoord` are not applied here.

What it shows, for `exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le`
(CMP 99b p. 406 at one row, at the plaquette bound (52) on a ball) at its own constants `ε`, `c₀`,
`C` (named by their defining equations, the choices of its own proof): every hypothesis of
the theorem at the displayed datum, as a conjunct (the two volume conditions, the level, the
plaquette bound at `ε` on the ball of every row, `0 ≤ e`, `‖Y‖ ≤ e` on the cone of every row,
`e 2 ≤ c₀`),
the conclusion, and a link of a cone at which its left side is positive; at a background with a
NON-TRIVIAL PLAQUETTE (one link carries the angle `min ε 1 / 16`), and at the constant background of
the earlier application `norm_levelFieldN_twistField_sub_le_of_plaquette_le_witness` (every link
`exp (i)`, every plaquette `1`), with `s = min c₀ 1 / 4` in the place of its `c₀ / 4`.

* `norm_expUnitary_smul_one_sub_one_pos`, `norm_levelFieldN_twistField_smul_one_sub_pos`: the
  non-zero side;
* `norm_levelFieldN_twistField_sub_le_of_plaquette_le_witness_curved`: the witness at a background
  with a non-trivial plaquette;
* `norm_levelFieldN_twistField_sub_le_of_plaquette_le_witness_flat`: the witness at the constant
  background, every plaquette `1`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-- Said first: elementary (no printed counterpart). **A twist by `s 1` with `0 < s ≤ 1` moves
`1`**: `0 < ‖exp (i s 1) - 1‖` in `ℂ`, since `‖exp (i x) - 1‖² = 2 (1 - cos ‖x‖)` and
`cos s < 1`. -/
theorem norm_expUnitary_smul_one_sub_one_pos {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    0 < ‖((selfAdjoint.expUnitary (s • (1 : selfAdjoint ℂ)) : ℂ) - 1)‖ := by
  have hone : ‖(1 : selfAdjoint ℂ)‖ = 1 := by
    change ‖((1 : selfAdjoint ℂ) : ℂ)‖ = 1
    rw [selfAdjoint.val_one, norm_one]
  have hn : ‖s • (1 : selfAdjoint ℂ)‖ = s := by
    rw [norm_smul, hone, mul_one, Real.norm_eq_abs, abs_of_pos hs]
  have hsq := selfAdjoint.norm_sq_expUnitary_sub_one (x := s • (1 : selfAdjoint ℂ))
    (by rw [hn]; linarith [Real.pi_gt_three])
  rw [hn] at hsq
  have hcos : Real.cos s < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_gt_three]) hs
    rwa [Real.cos_zero] at h
  have h2 : 0 < ‖((selfAdjoint.expUnitary (s • (1 : selfAdjoint ℂ)) : ℂ) - 1)‖ ^ 2 := by
    rw [hsq]
    linarith
  rcases (norm_nonneg ((selfAdjoint.expUnitary (s • (1 : selfAdjoint ℂ)) : ℂ) - 1)).lt_or_eq
    with h | h
  · exact h
  · rw [← h] at h2
    norm_num at h2

/-- Said first: about the carrier's `levelFieldN` at the finest level, where it is the field
itself (no printed counterpart). **At the finest level a twist by `s 1`, `0 < s ≤ 1`, moves every
link**: `0 < ‖Ū^K(e^{i s 1} U)(b) - Ū^K(U)(b)‖`. -/
theorem norm_levelFieldN_twistField_smul_one_sub_pos {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L N K : ℕ} [NeZero L] [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary ℂ) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    0 < ‖((levelFieldN ℂ L N K (twistField U (fun _ ↦ s • (1 : selfAdjoint ℂ))) K b :
        unitary ℂ) : ℂ) - levelFieldN ℂ L N K U K b‖ := by
  rw [levelFieldN_self, levelFieldN_self]
  have h : ((twistField U (fun _ ↦ s • (1 : selfAdjoint ℂ)) b : unitary ℂ) : ℂ) - U b =
      ((selfAdjoint.expUnitary (s • (1 : selfAdjoint ℂ)) : ℂ) - 1) * (U b : ℂ) := by
    change ((selfAdjoint.expUnitary (s • (1 : selfAdjoint ℂ)) : ℂ) * (U b : ℂ)) - U b = _
    ring
  rw [h, CStarRing.norm_mul_coe_unitary]
  exact norm_expUnitary_smul_one_sub_one_pos hs hs1

/-- A witness of `exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le` (the
bound on the moves of the averages under the first inequality of CMP 99b (3.37), PDF p. 406:
"Denoting Ũ′ⁿ = exp iB_n, we have |B_n| < O(1)α₁Lⁿξ"), in the form that names that theorem's
constants by choice and shows each of its hypotheses at the displayed datum. NOT a witness of CMP
99b (3.81): the second inequality of (3.37), the block-sum averages `Q_j` and the argument `A′` of
(3.81) do not occur in this statement. The left side is shown positive at the finest level `m = K`
only, where the average is the field itself (`levelFieldN_self`); no average of a level `m < K` is
shown to move. The row of the positive side is `⟨towerIndex 2 56 2 1 0, 0⟩` with `y = 0`: its first
cone condition and `towerIndex … y = c.site` hold by reflexivity and are not displayed. The colour
algebra is `ℂ`.

Said first, what it does NOT show: the colour algebra is `ℂ` (commutative); one datum; the
twist is the constant field `s 1`, `s = min c₀ 1 / 4`; the left side is shown positive at the
finest level `m = 2` only; the region forms and the logarithm are not applied.

**A witness, in the form that names the constants and shows every hypothesis, of the bound at one
row at the plaquette bound (52) at a background with a NON-TRIVIAL PLAQUETTE** (CMP 99b p. 406):
with `ε`, `c₀`, `C` the constants of
`exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le` (its own choices,
named by the equations `hε`, `hc₀`, `hC`), at `ι = Fin 2`, `L = 2`, `A = ℂ`, `N = 56`, `K = 2`,
level `1`, the background `U₀ = exp (i θ 1)` with `θ = min ε 1 / 16` on the link `⟨0, 0⟩` and `0`
elsewhere, and `Y = s 1`, `e = s = min c₀ 1 / 4`: the plaquette `⟨0; 0, 1⟩` of `U₀` is not `1`;
the two volume conditions, `1 ≤ 2`, the plaquette bound at `ε` on the ball of every row, `0 ≤ e`,
`‖Y‖ ≤ e` on the cone of every row and `e 2^{2-1} ≤ c₀` hold; the conclusion holds for every row,
level and link of its cone; and at the row `⟨0, 0⟩` of level `1`, `y = 0`, the link `⟨0, 0⟩` of
level `2` lies in its cone and the left side there is positive. -/
theorem norm_levelFieldN_twistField_sub_le_of_plaquette_le_witness_curved (ε c₀ C : ℝ)
    (hε : ε = (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose)
    (hc₀ : c₀ = (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose)
    (hC : C = (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose) :
    plaquetteHolonomy (Pi.single · 1) (lineField (1 : selfAdjoint ℂ)
        (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
          if l = ⟨0, 0⟩ then min ε 1 / 16 else 0)) ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
    2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 56 ∧
    12 * Fintype.card (Fin 2) ^ 2 + 2 * Fintype.card (Fin 2) + 4 ≤ 56 ∧ 1 ≤ 2 ∧
    (∀ (c : LatticeLink (Fin 2 → ZMod (towerSize 2 56 1)) (Fin 2))
        (y : Fin 2 → ZMod (towerSize 2 56 2)), towerIndex 2 56 2 1 y = c.site →
      ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
        torusDist p.site y ≤
          ((Fintype.card (Fin 2) * (3 * (2 * Fintype.card (Fin 2) * 2 ^ (2 - 1))) + 1 : ℕ) :
            ℝ) + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) (lineField (1 : selfAdjoint ℂ)
            (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
              if l = ⟨0, 0⟩ then min ε 1 / 16 else 0)) p : unitary ℂ) : ℂ) - 1‖ ≤
          ε * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2) ∧
    0 ≤ min c₀ 1 / 4 ∧
    (∀ (c : LatticeLink (Fin 2 → ZMod (towerSize 2 56 1)) (Fin 2))
        (l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2)),
      towerIndex 2 56 2 1 l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex 2 56 2 1 (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ‖(((fun _ ↦ (min c₀ 1 / 4) • (1 : selfAdjoint ℂ)) : FineField (Fin 2) ℂ 2 56 2) l :
        ℂ)‖ ≤ min c₀ 1 / 4) ∧
    min c₀ 1 / 4 * ((2 : ℕ) : ℝ) ^ (2 - 1) ≤ c₀ ∧
    (∀ (c : LatticeLink (Fin 2 → ZMod (towerSize 2 56 1)) (Fin 2))
        (y : Fin 2 → ZMod (towerSize 2 56 2)), towerIndex 2 56 2 1 y = c.site →
      ∀ m, 1 ≤ m → m ≤ 2 → ∀ b : LatticeLink (Fin 2 → ZMod (towerSize 2 56 m)) (Fin 2),
        towerIndex 2 56 m 1 b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex 2 56 m 1 (b.site + Pi.single b.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖((levelFieldN ℂ 2 56 2 (twistField (lineField (1 : selfAdjoint ℂ)
            (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
              if l = ⟨0, 0⟩ then min ε 1 / 16 else 0))
            (fun _ ↦ (min c₀ 1 / 4) • (1 : selfAdjoint ℂ))) m b : unitary ℂ) : ℂ) -
          levelFieldN ℂ 2 56 2 (lineField (1 : selfAdjoint ℂ)
            (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
              if l = ⟨0, 0⟩ then min ε 1 / 16 else 0)) m b‖ ≤
          C * (min c₀ 1 / 4) * ((2 : ℕ) : ℝ) ^ (2 - m)) ∧
    towerIndex 2 56 2 1 ((0 : Fin 2 → ZMod (towerSize 2 56 2)) + Pi.single 0 1) ∈
      ({towerIndex 2 56 2 1 0, towerIndex 2 56 2 1 0 + Pi.single 0 1} : Finset _) ∧
    0 < ‖((levelFieldN ℂ 2 56 2 (twistField (lineField (1 : selfAdjoint ℂ)
          (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
            if l = ⟨0, 0⟩ then min ε 1 / 16 else 0))
          (fun _ ↦ (min c₀ 1 / 4) • (1 : selfAdjoint ℂ))) 2 ⟨0, 0⟩ : unitary ℂ) : ℂ) -
        levelFieldN ℂ 2 56 2 (lineField (1 : selfAdjoint ℂ)
          (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
            if l = ⟨0, 0⟩ then min ε 1 / 16 else 0)) 2 ⟨0, 0⟩‖ := by
  have H0 := (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
    (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose_spec
  have hc₀0 : 0 < c₀ := by
    rw [hc₀]
    exact (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.1
  have hε0 : 0 < ε := by
    rw [hε]
    exact (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.1
  rw [← hC, ← hc₀, ← hε] at H0
  clear hC hc₀ hε
  obtain ⟨-, H⟩ := H0
  have : Fact (1 < towerSize 2 56 2) := ⟨by decide⟩
  have hone : ‖(1 : selfAdjoint ℂ)‖ = 1 := by
    change ‖((1 : selfAdjoint ℂ) : ℂ)‖ = 1
    rw [selfAdjoint.val_one, norm_one]
  have ht0 : 0 < min ε 1 / 16 := div_pos (lt_min hε0 one_pos) (by norm_num)
  have ht1 : min ε 1 / 16 ≤ 1 := by
    have := min_le_right ε 1
    linarith
  have hs0 : 0 < min c₀ 1 / 4 := div_pos (lt_min hc₀0 one_pos) (by norm_num)
  have hs1 : min c₀ 1 / 4 ≤ 1 := by
    have := min_le_right c₀ 1
    linarith
  -- the plaquettes of a field along `1`: `|curl θ| ≤ 4 t` when `|θ| ≤ t`
  have hlf : ∀ (θ : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) → ℝ) (t : ℝ),
      (∀ l, |θ l| ≤ t) → ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1) (lineField (1 : selfAdjoint ℂ) θ) p : unitary ℂ) :
        ℂ) - 1‖ ≤ 4 * t := by
    intro θ t hθ p
    rw [plaquetteHolonomy_lineField]
    refine (Unitary.norm_expUnitary_sub_one_le _).trans ?_
    rw [norm_smul, hone, mul_one, Real.norm_eq_abs, Abelian.curl_apply]
    have key : ∀ a b c d : ℝ, |a| ≤ t → |b| ≤ t → |c| ≤ t → |d| ≤ t →
        |a + b - c - d| ≤ 4 * t := by
      intro a b c d ha hb hc hd
      obtain ⟨ha1, ha2⟩ := abs_le.1 ha
      obtain ⟨hb1, hb2⟩ := abs_le.1 hb
      obtain ⟨hc1, hc2⟩ := abs_le.1 hc
      obtain ⟨hd1, hd2⟩ := abs_le.1 hd
      exact abs_le.2 ⟨by linarith, by linarith⟩
    exact key _ _ _ _ (hθ _) (hθ _) (hθ _) (hθ _)
  have hθ : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      |(if l = ⟨0, 0⟩ then min ε 1 / 16 else 0)| ≤ min ε 1 / 16 := by
    intro l
    split_ifs
    · exact (abs_of_pos ht0).le
    · rw [abs_zero]
      exact ht0.le
  have e2 : (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2 = 1 / 4 := by norm_num
  have e3 : ((2 : ℕ) : ℝ) ^ (2 - 1) = 2 := by norm_num
  have h52 : ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1) (lineField (1 : selfAdjoint ℂ)
          (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
            if l = ⟨0, 0⟩ then min ε 1 / 16 else 0)) p : unitary ℂ) : ℂ) - 1‖ ≤
        ε * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2 := by
    intro p
    refine (hlf _ _ hθ p).trans ?_
    rw [e2]
    have := min_le_left ε 1
    linarith
  have hY : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖(((fun _ ↦ (min c₀ 1 / 4) • (1 : selfAdjoint ℂ)) : FineField (Fin 2) ℂ 2 56 2) l :
        ℂ)‖ ≤ min c₀ 1 / 4 := by
    intro l
    change ‖(((min c₀ 1 / 4) • (1 : selfAdjoint ℂ) : selfAdjoint ℂ) : ℂ)‖ ≤ min c₀ 1 / 4
    rw [selfAdjoint.val_smul, selfAdjoint.val_one, Complex.real_smul, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs0]
  have he : min c₀ 1 / 4 * ((2 : ℕ) : ℝ) ^ (2 - 1) ≤ c₀ := by
    rw [e3]
    have := min_le_left c₀ 1
    linarith
  have hv1 : 2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 56 := by
    norm_num [coarsePlaquetteRadius]
  have hv2 : 12 * Fintype.card (Fin 2) ^ 2 + 2 * Fintype.card (Fin 2) + 4 ≤ 56 := by
    norm_num
  -- the plaquette `⟨0; 0, 1⟩` carries the angle `min ε 1 / 16`
  have hne : (Pi.single (1 : Fin 2) (1 : ZMod (towerSize 2 56 2)) :
      Fin 2 → ZMod (towerSize 2 56 2)) ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp at h1
  have hcurl : Abelian.curl (Pi.single · 1)
      (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
        if l = ⟨0, 0⟩ then min ε 1 / 16 else 0) ⟨0, 0, 1, Fin.zero_lt_one⟩ = min ε 1 / 16 := by
    rw [Abelian.curl_apply]
    simp [hne]
  refine ⟨fun h ↦ ?_, hv1, hv2, by norm_num, fun _ _ _ p _ ↦ h52 p, hs0.le,
    fun _ l _ _ ↦ hY l, he, fun c y hy m hm1 hm2 b hb1 hb2 ↦ ?_, ?_,
    norm_levelFieldN_twistField_smul_one_sub_pos _ hs0 hs1 _⟩
  · rw [plaquetteHolonomy_lineField, hcurl] at h
    have h2 := norm_expUnitary_smul_one_sub_one_pos ht0 ht1
    rw [h] at h2
    simp at h2
  · exact H 56 2 hv1 hv2 _ 1 (by norm_num) c y hy (fun p _ ↦ h52 p) _ (min c₀ 1 / 4) hs0.le
      (fun l _ _ ↦ hY l) he m hm1 hm2 b hb1 hb2
  · rcases towerIndex_add_single_eq_or (by norm_num : 1 ≤ 2)
      (0 : Fin 2 → ZMod (towerSize 2 56 2)) 0 with h | h
    · exact Finset.mem_insert.2 (Or.inl h)
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h))

/-- A witness of `exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le` (the
bound on the moves of the averages under the first inequality of CMP 99b (3.37), PDF p. 406:
"Denoting Ũ′ⁿ = exp iB_n, we have |B_n| < O(1)α₁Lⁿξ"), in the form that names that theorem's
constants by choice and shows each of its hypotheses at the displayed datum. NOT a witness of CMP
99b (3.81): the second inequality of (3.37), the block-sum averages `Q_j` and the argument `A′` of
(3.81) do not occur in this statement. The left side is shown positive at the finest level `m = K`
only, where the average is the field itself (`levelFieldN_self`); no average of a level `m < K` is
shown to move. The row of the positive side is `⟨towerIndex 2 56 2 1 0, 0⟩` with `y = 0`: its first
cone condition and `towerIndex … y = c.site` hold by reflexivity and are not displayed. The colour
algebra is `ℂ`.

Said first, what it does NOT show: a background with non-trivial plaquettes (here every link is
`exp (i)` and every plaquette is `1`, so the plaquette bound (52) holds at every `ε`); the colour
algebra is `ℂ`; one datum; the twist is the constant field `s 1`, `s = min c₀ 1 / 4` (the earlier
application took `c₀ / 4`; the minimum keeps `s ≤ 1`, so that the left side is shown positive); the
left side is shown positive at the finest level `m = 2` only.

**A witness, in the form that names the constants and shows every hypothesis, of the bound at one
row at the plaquette bound (52) at the constant background `exp (i)`** (CMP 99b p. 406): with `ε`,
`c₀`, `C` the constants of
`exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le` (named by the
equations `hε`, `hc₀`, `hC`), at `ι = Fin 2`, `L = 2`, `A = ℂ`, `N = 56`, `K = 2`, level `1`, the
background `U₁ = lineField 1 (fun _ ↦ 1)` and `Y = s 1`, `e = s`: no link of `U₁` is `1`; the two
volume conditions, `1 ≤ 2`, the plaquette bound at `ε` on the ball of every row, `0 ≤ e`,
`‖Y‖ ≤ e` on the cone of every row and `e 2^{2-1} ≤ c₀` hold; the conclusion holds for every row,
level and link of its cone; and at the row `⟨0, 0⟩` of level `1`, `y = 0`, the link `⟨0, 0⟩` of
level `2` lies in its cone and the left side there is positive. -/
theorem norm_levelFieldN_twistField_sub_le_of_plaquette_le_witness_flat (ε c₀ C : ℝ)
    (hε : ε = (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose)
    (hc₀ : c₀ = (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose)
    (hC : C = (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose) :
    (∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      lineField (1 : selfAdjoint ℂ) (fun _ ↦ (1 : ℝ)) l ≠ 1) ∧
    2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 56 ∧
    12 * Fintype.card (Fin 2) ^ 2 + 2 * Fintype.card (Fin 2) + 4 ≤ 56 ∧ 1 ≤ 2 ∧
    (∀ (c : LatticeLink (Fin 2 → ZMod (towerSize 2 56 1)) (Fin 2))
        (y : Fin 2 → ZMod (towerSize 2 56 2)), towerIndex 2 56 2 1 y = c.site →
      ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
        torusDist p.site y ≤
          ((Fintype.card (Fin 2) * (3 * (2 * Fintype.card (Fin 2) * 2 ^ (2 - 1))) + 1 : ℕ) :
            ℝ) + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) (lineField (1 : selfAdjoint ℂ)
            (fun _ ↦ (1 : ℝ))) p : unitary ℂ) : ℂ) - 1‖ ≤
          ε * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2) ∧
    0 ≤ min c₀ 1 / 4 ∧
    (∀ (c : LatticeLink (Fin 2 → ZMod (towerSize 2 56 1)) (Fin 2))
        (l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2)),
      towerIndex 2 56 2 1 l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex 2 56 2 1 (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ‖(((fun _ ↦ (min c₀ 1 / 4) • (1 : selfAdjoint ℂ)) : FineField (Fin 2) ℂ 2 56 2) l :
        ℂ)‖ ≤ min c₀ 1 / 4) ∧
    min c₀ 1 / 4 * ((2 : ℕ) : ℝ) ^ (2 - 1) ≤ c₀ ∧
    (∀ (c : LatticeLink (Fin 2 → ZMod (towerSize 2 56 1)) (Fin 2))
        (y : Fin 2 → ZMod (towerSize 2 56 2)), towerIndex 2 56 2 1 y = c.site →
      ∀ m, 1 ≤ m → m ≤ 2 → ∀ b : LatticeLink (Fin 2 → ZMod (towerSize 2 56 m)) (Fin 2),
        towerIndex 2 56 m 1 b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex 2 56 m 1 (b.site + Pi.single b.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖((levelFieldN ℂ 2 56 2 (twistField (lineField (1 : selfAdjoint ℂ) (fun _ ↦ (1 : ℝ)))
            (fun _ ↦ (min c₀ 1 / 4) • (1 : selfAdjoint ℂ))) m b : unitary ℂ) : ℂ) -
          levelFieldN ℂ 2 56 2 (lineField (1 : selfAdjoint ℂ) (fun _ ↦ (1 : ℝ))) m b‖ ≤
          C * (min c₀ 1 / 4) * ((2 : ℕ) : ℝ) ^ (2 - m)) ∧
    towerIndex 2 56 2 1 ((0 : Fin 2 → ZMod (towerSize 2 56 2)) + Pi.single 0 1) ∈
      ({towerIndex 2 56 2 1 0, towerIndex 2 56 2 1 0 + Pi.single 0 1} : Finset _) ∧
    0 < ‖((levelFieldN ℂ 2 56 2 (twistField (lineField (1 : selfAdjoint ℂ)
          (fun _ : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦ (1 : ℝ)))
          (fun _ ↦ (min c₀ 1 / 4) • (1 : selfAdjoint ℂ))) 2 ⟨0, 0⟩ : unitary ℂ) : ℂ) -
        levelFieldN ℂ 2 56 2 (lineField (1 : selfAdjoint ℂ)
          (fun _ : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦ (1 : ℝ))) 2
          ⟨0, 0⟩‖ := by
  have H0 := (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
    (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose_spec
  have hc₀0 : 0 < c₀ := by
    rw [hc₀]
    exact (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.1
  have hε0 : 0 < ε := by
    rw [hε]
    exact (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.1
  rw [← hC, ← hc₀, ← hε] at H0
  clear hC hc₀ hε
  obtain ⟨-, H⟩ := H0
  have hs0 : 0 < min c₀ 1 / 4 := div_pos (lt_min hc₀0 one_pos) (by norm_num)
  have hs1 : min c₀ 1 / 4 ≤ 1 := by
    have := min_le_right c₀ 1
    linarith
  -- every plaquette of the constant field is `1`
  have hp1 : ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      plaquetteHolonomy (Pi.single · 1) (lineField (1 : selfAdjoint ℂ) (fun _ ↦ (1 : ℝ))) p =
        1 := by
    intro p
    rw [plaquetteHolonomy_lineField, Abelian.curl_apply]
    norm_num [selfAdjoint.expUnitary_zero]
  have h52 : ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1) (lineField (1 : selfAdjoint ℂ)
          (fun _ ↦ (1 : ℝ))) p : unitary ℂ) : ℂ) - 1‖ ≤
        ε * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2 := by
    intro p
    rw [hp1 p, OneMemClass.coe_one, sub_self, norm_zero]
    exact mul_nonneg hε0.le (by positivity)
  have hY : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖(((fun _ ↦ (min c₀ 1 / 4) • (1 : selfAdjoint ℂ)) : FineField (Fin 2) ℂ 2 56 2) l :
        ℂ)‖ ≤ min c₀ 1 / 4 := by
    intro l
    change ‖(((min c₀ 1 / 4) • (1 : selfAdjoint ℂ) : selfAdjoint ℂ) : ℂ)‖ ≤ min c₀ 1 / 4
    rw [selfAdjoint.val_smul, selfAdjoint.val_one, Complex.real_smul, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs0]
  have e3 : ((2 : ℕ) : ℝ) ^ (2 - 1) = 2 := by norm_num
  have he : min c₀ 1 / 4 * ((2 : ℕ) : ℝ) ^ (2 - 1) ≤ c₀ := by
    rw [e3]
    have := min_le_left c₀ 1
    linarith
  have hv1 : 2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 56 := by
    norm_num [coarsePlaquetteRadius]
  have hv2 : 12 * Fintype.card (Fin 2) ^ 2 + 2 * Fintype.card (Fin 2) + 4 ≤ 56 := by
    norm_num
  -- no link of the background is `1`: `‖exp (i) - 1‖ > 0`
  have hUl : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      lineField (1 : selfAdjoint ℂ) (fun _ ↦ (1 : ℝ)) l ≠ 1 := by
    intro l h
    have h2 := norm_expUnitary_smul_one_sub_one_pos (s := 1) one_pos le_rfl
    have h3 : selfAdjoint.expUnitary ((1 : ℝ) • (1 : selfAdjoint ℂ)) = 1 := h
    rw [h3] at h2
    simp at h2
  refine ⟨hUl, hv1, hv2, by norm_num, fun _ _ _ p _ ↦ h52 p, hs0.le,
    fun _ l _ _ ↦ hY l, he, fun c y hy m hm1 hm2 b hb1 hb2 ↦ ?_, ?_,
    norm_levelFieldN_twistField_smul_one_sub_pos _ hs0 hs1 _⟩
  · exact H 56 2 hv1 hv2 _ 1 (by norm_num) c y hy (fun p _ ↦ h52 p) _ (min c₀ 1 / 4) hs0.le
      (fun l _ _ ↦ hY l) he m hm1 hm2 b hb1 hb2
  · rcases towerIndex_add_single_eq_or (by norm_num : 1 ≤ 2)
      (0 : Fin 2 → ZMod (towerSize 2 56 2)) 0 with h | h
    · exact Finset.mem_insert.2 (Or.inl h)
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h))

end LatticeGauge
