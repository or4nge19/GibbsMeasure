/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAveragePlaquette
public import GibbsMeasure.Model.LatticeGauge.ConstantCurvatureTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationCounterexample

/-!
# The bound on `B_n` at the plaquette bound (52) at its own constants: an application off `U = 1`

Said first, what this does NOT show: a background with NON-TRIVIAL PLAQUETTES (the background
here is constant and abelian, every plaquette equal to `1`, so the plaquette bound (52) holds at
every `ε`); ONE datum (`d = 2` (any index type of cardinality 2), `L = 2`, `A = ℂ`, `N = 56`,
depth `K = 2`, level `j = 1`); a CONSTANT Hermitian field `Y = (c₀ / 4) 1`.

What it shows: the hypotheses of
`exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le` (the volume, the
plaquette bound on the ball around the row, the first inequality of CMP 99b (3.37) as `‖Y‖ ≤ e`
with `e L^{K-j} ≤ c₀`) hold JOINTLY at the theorem's own constants `c₀`, `C` (the ones chosen by
its proof, `Exists.choose`), at a background that is NOT `1` (every link `exp (i)`), at depth
`2` and level `1 < 2`, at a NON-ZERO field, and the theorem then bounds every link of the cone of
every row of level `1` at the levels `1` and `2`.

* `norm_levelFieldN_twistField_sub_le_of_plaquette_le_witness`
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-- NOT YET A WITNESS. An application of
`exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le` (the bound at ONE
ROW) at that theorem's own constants `c₀`, `C`, named by choice, at one displayed datum: `d = 2`, `L
= 2`, `A = ℂ`, `N = 56`, depth `2`, level `1`, the background with every link `exp (i)`, the
constant field `Y = (c₀ / 4) 1`. The statement displays the datum, that no link of the background is
`1`, that `Y ≠ 0`, and the instantiated conclusion. It does not display the theorem's hypotheses at
the datum — the two volume conditions, the plaquette bound at `ε` on the ball of the row, `‖Y‖ ≤ c₀
/ 4`, `(c₀ / 4) · 2 ≤ c₀` — which are discharged in its proof; and no side of the conclusion is
shown non-zero, nor the right side below `2`. Not shown: a background with non-trivial plaquettes
(the algebra is commutative and every plaquette is `1`); the bound on the logarithm `levelCoord` and
the region forms are not applied here.

The name is historical; this statement is an application.

Said first: a constant abelian background (`A = ℂ`, every link `exp (i)`, every plaquette `1`): a
background with non-trivial plaquettes is NOT witnessed; one datum (`d = 2`, `L = 2`, `N = 56`, `K =
2`, `j = 1`) and a constant field.

**The bound on `B_n` at the plaquette bound (52), applied at its own constants off the flat
background** (CMP 99b p. 406): with `c₀`, `C` the constants of
`exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le` (the choices of
its own proof), the background `U = lineField 1 (fun _ ↦ 1)` has no link equal to `1`, the
constant Hermitian field `Y = (c₀ / 4) 1` is non-zero, and for every row `c` of level `1`, every
fine site `y` of the block of `c₋`, every level `m ∈ [1, 2]` and every link `b` of the cone of
`c`, `‖Ū^m(exp (i Y) U)(b) - Ū^m(U)(b)‖ ≤ C (c₀ / 4) 2^{2-m}`. -/
theorem norm_levelFieldN_twistField_sub_le_of_plaquette_le_witness {ι : Type*} [Fintype ι]
    [LinearOrder ι] (hι : Fintype.card ι = 2) :
    (∀ l : LatticeLink (ι → ZMod (towerSize 2 56 2)) ι,
      lineField (1 : selfAdjoint ℂ) (fun _ ↦ (1 : ℝ)) l ≠ 1) ∧
    (fun _ ↦ ((1 / 4 : ℝ) *
        (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
          (ι := ι) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose) •
        (1 : selfAdjoint ℂ) : FineField ι ℂ 2 56 2) ≠ 0 ∧
    ∀ (c : LatticeLink (ι → ZMod (towerSize 2 56 1)) ι) (y : ι → ZMod (towerSize 2 56 2)),
      towerIndex 2 56 2 1 y = c.site →
      ∀ m, 1 ≤ m → m ≤ 2 → ∀ b : LatticeLink (ι → ZMod (towerSize 2 56 m)) ι,
        towerIndex 2 56 m 1 b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex 2 56 m 1 (b.site + Pi.single b.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖((levelFieldN ℂ 2 56 2 (twistField (lineField (1 : selfAdjoint ℂ) (fun _ ↦ (1 : ℝ)))
            (fun _ ↦ ((1 / 4 : ℝ) *
              (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
                (ι := ι) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose) •
              (1 : selfAdjoint ℂ))) m b : unitary ℂ) : ℂ) -
          levelFieldN ℂ 2 56 2 (lineField (1 : selfAdjoint ℂ) (fun _ ↦ (1 : ℝ))) m b‖ ≤
        (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
            (ι := ι) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose *
          ((1 / 4 : ℝ) *
            (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
              (ι := ι) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose) *
          (2 : ℝ) ^ (2 - m) := by
  obtain ⟨C, hCe⟩ : ∃ C : ℝ,
      C = (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
        (ι := ι) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose := ⟨_, rfl⟩
  have H0 := (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
    (ι := ι) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose_spec
  rw [← hCe] at H0 ⊢
  obtain ⟨c₀, hc₀e⟩ : ∃ c₀ : ℝ,
      c₀ = (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
        (ι := ι) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose := ⟨_, rfl⟩
  have hc₀ := (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
    (ι := ι) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.1
  rw [← hc₀e] at H0 hc₀ ⊢
  obtain ⟨ε, hεe⟩ : ∃ ε : ℝ,
      ε = (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
        (ι := ι) (A := ℂ) (L := 2) le_rfl).choose := ⟨_, rfl⟩
  have hε := (exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
    (ι := ι) (A := ℂ) (L := 2) le_rfl).choose_spec.1
  rw [← hεe] at H0 hε
  clear hCe hc₀e hεe
  obtain ⟨-, H⟩ := H0
  have hc₀4 : (0 : ℝ) < 1 / 4 * c₀ := mul_pos (by norm_num) hc₀
  obtain ⟨Y, hY⟩ : ∃ Y : FineField ι ℂ 2 56 2,
      Y = fun _ ↦ ((1 / 4 : ℝ) * c₀) • (1 : selfAdjoint ℂ) := ⟨_, rfl⟩
  rw [← hY]
  have hYl : ∀ l, ((Y l : selfAdjoint ℂ) : ℂ) = (((1 / 4 : ℝ) * c₀ : ℝ) : ℂ) := by
    intro l
    rw [hY]
    simp only [selfAdjoint.val_smul, selfAdjoint.val_one, Complex.real_smul, mul_one]
  -- the background is not `1`: `‖exp (i) - 1‖² = 2 (1 - cos 1) > 0`
  have hx : ‖((1 : ℝ) • (1 : selfAdjoint ℂ))‖ = 1 := by
    rw [one_smul]
    change ‖((1 : selfAdjoint ℂ) : ℂ)‖ = 1
    rw [selfAdjoint.val_one, norm_one]
  have hUl : ∀ l : LatticeLink (ι → ZMod (towerSize 2 56 2)) ι,
      lineField (1 : selfAdjoint ℂ) (fun _ ↦ (1 : ℝ)) l ≠ 1 := by
    intro l h
    have hsq := selfAdjoint.norm_sq_expUnitary_sub_one (x := (1 : ℝ) • (1 : selfAdjoint ℂ))
      (by rw [hx]; linarith [Real.pi_gt_three])
    have hl : selfAdjoint.expUnitary ((1 : ℝ) • (1 : selfAdjoint ℂ)) = 1 := h
    rw [hl, hx, OneMemClass.coe_one, sub_self, norm_zero, zero_pow two_ne_zero] at hsq
    linarith [Real.cos_one_le]
  -- its plaquettes are `1` (the curl of a constant field vanishes)
  have hp : ∀ p : LatticePlaquette (ι → ZMod (towerSize 2 56 2)) ι,
      plaquetteHolonomy (Pi.single · 1) (lineField (1 : selfAdjoint ℂ) (fun _ ↦ (1 : ℝ))) p =
        1 := by
    intro p
    rw [plaquetteHolonomy_lineField, Abelian.curl_apply]
    norm_num [selfAdjoint.expUnitary_zero]
  refine ⟨hUl, fun h ↦ ?_, fun c y hy m hm1 hm2 b hb1 hb2 ↦ ?_⟩
  · obtain ⟨μ₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have h1 := hYl ⟨0, μ₀⟩
    rw [h, Pi.zero_apply, ZeroMemClass.coe_zero] at h1
    have h2 : ((1 / 4 : ℝ) * c₀ : ℝ) = 0 := by exact_mod_cast h1.symm
    exact hc₀4.ne' h2
  · have hYn : ∀ l : LatticeLink (ι → ZMod (towerSize 2 56 2)) ι,
        towerIndex 2 56 2 1 l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex 2 56 2 1 (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖((Y l : selfAdjoint ℂ) : ℂ)‖ ≤ 1 / 4 * c₀ := fun l _ _ ↦ by
      rw [hYl l, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀4]
    have h21 : ((2 : ℕ) : ℝ) ^ (2 - 1) = 2 := by norm_num
    have he : 1 / 4 * c₀ * ((2 : ℕ) : ℝ) ^ (2 - 1) ≤ c₀ := by
      rw [h21]
      linarith
    have h := H 56 2 (by norm_num [coarsePlaquetteRadius, hι]) (by norm_num [hι])
      (lineField (1 : selfAdjoint ℂ) (fun _ ↦ (1 : ℝ))) 1 (by norm_num) c y hy
      (fun p _ ↦ by
        rw [hp p, OneMemClass.coe_one, sub_self, norm_zero]
        exact mul_nonneg hε.le (by positivity))
      Y (1 / 4 * c₀) hc₀4.le hYn he m hm1 hm2 b hb1 hb2
    simpa only [Nat.cast_ofNat] using h

end LatticeGauge
