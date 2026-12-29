/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineDomain
public import GibbsMeasure.Model.LatticeGauge.Abelian.LoopCurvature

/-!
# The base-point gauge with linear growth

The base-point gauge `B = A - ∇λ` of `LatticeGauge.Abelian.LineLocalGauge` (`λ` the path sum of
`A` along the axial path from `z₀`, `basePointPotential`) grows at most linearly in the distance
to `z₀` when `|curl A| ≤ p` (QED3.tex 31a47c5 L5889–5926):

* **Inner links** (`abs_sub_gradient_basePointPotential_le_sum_natAbs`,
  eq:photon-inner-basepoint-bound, L5900–5902): off the seam,
  `|B(z, μ)| ≤ (∑_{ν ≠ μ} |(z - z₀)_ν|) p`. Moving the final step through the later portion of
  the axial path sweeps one strip per later direction (`abs_pathSum_true_sub_axialSum_le` of
  `LatticeGauge.Abelian.LoopCurvature`, pulled back to the torus along `y ↦ z₀ + y`).
* **Holonomies** (`lineHolonomy`): constant along their own direction
  (`lineHolonomy_add_single_self`), so for a field of mean zero in the direction `μ` only the
  `d - 1` transverse coordinates count: `|hol| ≤ (d - 1) N² p / 2`
  (`abs_lineHolonomy_le_transverse`, L5911–5916, with the transverse distance `≤ (d - 1) N / 2`
  where the source averages to `(d - 1) N / 4`).
* **Seam links** (`abs_sub_gradient_basePointPotential_le_of_seam_linear`, the form of
  eq:photon-seam-basepoint-bound, L5919–5923): `|B(z, μ)| ≤ (d - 1) N² p`, the holonomy minus
  the `N - 1` inner links of the line. For `d = 3` this is `2 N² p` where the source prints
  `(3/2) N² p`; the printed `C_B` absorbs the difference (`photonLocalConst`,
  `AbelianGauge.isLocallyRegular_lineLandauMinimizer_sub_gradient_photonLocalConst`).
* **Bond sums** (`sum_exp_neg_mul_norm_valMinAbs_link_le`): `∑_b e^{-g |u - x_b|_∞} ≤
  d (1 + 2d/g)^d` uniformly in the torus (`x_b` the initial point of `b`), from
  `(1 + e^{-a}) / (1 - e^{-a}) ≤ 1 + 2/a` (`one_add_exp_neg_div_one_sub_exp_neg_le`).
* `isLocallyRegular_ofReal`: the three norms of `IsLocallyRegular` for a real field from its
  real bounds.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {N : ℕ} [NeZero N]

/-! ### Inner links -/

/-- **The inner base-point bound, linear in the distance** (QED3.tex 31a47c5
eq:photon-inner-basepoint-bound, L5900–5902): if `|curl A| ≤ p` and the link `(z, μ)` does not
cross the seam, `|A(z, μ) - ∇λ(z, μ)| ≤ (∑_{ν ≠ μ} |(z - z₀)_ν|) p`. -/
theorem abs_sub_gradient_basePointPotential_le_sum_natAbs (A : LatticeLink (ι → ZMod N) ι → ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : ∀ P, |curl (Pi.single · 1) A P| ≤ p) (z₀ z : ι → ZMod N)
    (μ : ι) (h : 2 * ((z μ - z₀ μ).valMinAbs + 1) ≤ N) :
    |A ⟨z, μ⟩ - gradient (Pi.single · 1) (basePointPotential A z₀) ⟨z, μ⟩| ≤
      ((∑ ν ∈ univ.erase μ, (torusOffset z₀ z ν).natAbs : ℕ) : ℝ) * p := by
  set φ : (ι → ℤ) → ι → ZMod N := fun y ↦ z₀ + fun σ ↦ (y σ : ZMod N) with hφ_def
  have hφ : ∀ (y : ι → ℤ) (ν : ι), φ (y + Pi.single ν 1) = φ y + Pi.single ν 1 := by
    intro y ν
    funext σ
    simp only [φ, Pi.add_apply]
    rcases eq_or_ne σ ν with rfl | hσ
    · simp only [Pi.single_eq_same]
      push_cast
      ring
    · simp only [Pi.single_eq_of_ne hσ]
      push_cast
      ring
  set A' : LatticeLink (ι → ℤ) ι → ℝ := fun l ↦ A ⟨φ l.site, l.dir⟩ with hA'_def
  have hA' : ∀ P, |curl (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A' P| ≤ p := by
    intro P
    have e : curl (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A' P =
        curl (Pi.single · 1) A ⟨φ P.site, P.dir1, P.dir2, P.dir1_lt_dir2⟩ := by
      simp only [curl_apply, A', hφ]
    rw [e]
    exact hp _
  have key := abs_pathSum_true_sub_axialSum_le hp0 hA' (nodup_toList (univ : Finset ι))
    (fun ν ↦ mem_toList.2 (mem_univ ν)) 0 (torusOffset z₀ z) μ
  have hz : φ (torusOffset z₀ z) = z := by
    funext σ
    simp [φ, torusOffset, ZMod.coe_valMinAbs]
  have hpot : ∀ m : ι → ℤ, axialSum (univ : Finset ι).toList 0 A' m =
      pathSum (Pi.single · 1) A z₀ (axialWord (univ : Finset ι).toList m) := by
    intro m
    have e := pathSum_comp_of_map_add φ hφ A 0 (axialWord (univ : Finset ι).toList m)
    have h0 : φ 0 = z₀ := by
      funext σ
      simp [φ]
    rw [h0] at e
    exact e
  have h1 : pathSum (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A' (0 + torusOffset z₀ z) [(μ, true)] =
      A ⟨z, μ⟩ := by
    simp only [pathSum_cons, pathSum_nil, ↓reduceIte, add_zero, zero_add, A', hz]
  have h2 : axialSum (univ : Finset ι).toList 0 A' (torusOffset z₀ z + Pi.single μ 1) -
      axialSum (univ : Finset ι).toList 0 A' (torusOffset z₀ z) =
      gradient (Pi.single · 1) (basePointPotential A z₀) ⟨z, μ⟩ := by
    rw [hpot, hpot, gradient_apply, ← torusOffset_add_single z₀ z μ h]
    rfl
  rw [h1, h2] at key
  exact key

/-! ### Holonomies -/

omit [Fintype ι] [NeZero N] in
/-- **A holonomy is constant along its own direction.** -/
theorem lineHolonomy_add_single_self (A : LatticeLink (ι → ZMod N) ι → ℝ) (μ : ι)
    (z : ι → ZMod N) : lineHolonomy A μ (z + Pi.single μ 1) = lineHolonomy A μ z := by
  have h := lineHolonomy_add_single_sub A μ μ z
  have h2 : ∑ j ∈ range N, (A ⟨z + j • Pi.single μ 1 + Pi.single μ 1, μ⟩ -
      A ⟨z + j • Pi.single μ 1, μ⟩) = 0 := by
    have e := sum_range_sub_line (fun x ↦ A ⟨x, μ⟩) z μ
    simpa only [succ_nsmul, add_assoc] using e
  linarith

omit [Fintype ι] [NeZero N] in
theorem lineHolonomy_add_nsmul_single_self (A : LatticeLink (ι → ZMod N) ι → ℝ) (μ : ι)
    (z : ι → ZMod N) (k : ℕ) :
    lineHolonomy A μ (z + k • Pi.single μ 1) = lineHolonomy A μ z := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ← add_assoc, lineHolonomy_add_single_self, ih]

omit [LinearOrder ι] in
/-- A coordinate sum of periodic distances over the directions other than `μ` is at most
`(d - 1) ⌊N / 2⌋`. -/
theorem sum_erase_natAbs_valMinAbs_le [DecidableEq ι] (μ : ι) (v : ι → ZMod N) :
    ∑ ν ∈ univ.erase μ, (v ν).valMinAbs.natAbs ≤ (Fintype.card ι - 1) * (N / 2) := by
  refine (sum_le_card_nsmul _ _ (N / 2) fun ν _ ↦ ZMod.natAbs_valMinAbs_le _).trans ?_
  rw [card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]

/-- **Holonomies of transverse translates**: the lines through `z` and `z'` in the direction
`μ` have holonomies within `N p (d - 1) ⌊N / 2⌋`, moving `z'` along `μ` first. -/
theorem abs_lineHolonomy_sub_le_transverse (A : LatticeLink (ι → ZMod N) ι → ℝ)
    {p : ℝ} (hp : ∀ P, |curl (Pi.single · 1) A P| ≤ p) (hp0 : 0 ≤ p) (μ : ι)
    (z z' : ι → ZMod N) :
    |lineHolonomy A μ z - lineHolonomy A μ z'| ≤
      N * p * (((Fintype.card ι - 1) * (N / 2) : ℕ) : ℝ) := by
  set z'' := z' + (z μ - z' μ).val • (Pi.single μ 1 : ι → ZMod N)
  rw [← lineHolonomy_add_nsmul_single_self A μ z' (z μ - z' μ).val]
  refine (abs_lineHolonomy_sub_le A hp hp0 μ z z'').trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hμ' : z'' μ = z μ := by
    change z' μ + (z μ - z' μ).val • (Pi.single μ (1 : ZMod N) : ι → ZMod N) μ = z μ
    rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    ring
  have hμ : (z μ - z'' μ).valMinAbs.natAbs = 0 := by
    rw [hμ', sub_self, ZMod.valMinAbs_zero]
    rfl
  have e : torusDist z z'' = (((∑ ν ∈ univ.erase μ, (z ν - z'' ν).valMinAbs.natAbs) : ℕ) : ℝ) := by
    change ∑ ν, (((z ν - z'' ν).valMinAbs.natAbs : ℕ) : ℝ) = _
    rw [← add_sum_erase _ _ (mem_univ μ), hμ]
    push_cast
    ring
  rw [e]
  exact Nat.cast_le.2 (sum_erase_natAbs_valMinAbs_le μ (z - z''))

/-- **Averaging a function of mean zero**: if `∑ g = 0` and `|g z - g z'| ≤ b` for every `z'`,
then `|g z| ≤ b`. -/
theorem abs_le_of_sum_eq_zero_of_abs_sub_le {g : (ι → ZMod N) → ℝ} {b : ℝ} (hg : ∑ z, g z = 0)
    (z : ι → ZMod N) (hb : ∀ z', |g z - g z'| ≤ b) : |g z| ≤ b := by
  have hc : (0 : ℝ) < Fintype.card (ι → ZMod N) := Nat.cast_pos.2 Fintype.card_pos
  have key : (Fintype.card (ι → ZMod N) : ℝ) * g z = ∑ z', (g z - g z') := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hg, sub_zero]
  have h2 : (Fintype.card (ι → ZMod N) : ℝ) * |g z| ≤ (Fintype.card (ι → ZMod N) : ℝ) * b := by
    rw [← abs_of_pos hc, ← abs_mul, key, abs_of_pos hc]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z' _ ↦ hb z').trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  exact le_of_mul_le_mul_left h2 hc

/-- **A field of mean zero has holonomies at most `(d - 1) N² p / 2`** (QED3.tex 31a47c5
L5911–5916; the source averages the transverse distance to `(d - 1) N / 4` and prints
`N² p / 2` at `d = 3`): the holonomies average to zero, are constant along the line, and vary by
at most `N p` per transverse step. -/
theorem abs_lineHolonomy_le_transverse (A : LatticeLink (ι → ZMod N) ι → ℝ) {p : ℝ}
    (hp : ∀ P, |curl (Pi.single · 1) A P| ≤ p) (hp0 : 0 ≤ p) (μ : ι)
    (hA : ∑ z, A ⟨z, μ⟩ = 0) (z : ι → ZMod N) :
    |lineHolonomy A μ z| ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * N ^ 2 * p / 2 := by
  have hsum : ∑ z, lineHolonomy A μ z = 0 := by rw [sum_lineHolonomy, hA, mul_zero]
  refine abs_le_of_sum_eq_zero_of_abs_sub_le hsum z fun z' ↦
    (abs_lineHolonomy_sub_le_transverse A hp hp0 μ z z').trans ?_
  have hN2 : ((N / 2 : ℕ) : ℝ) ≤ N / 2 := Nat.cast_div_le
  have hd : (0 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Nat.cast_mul]
  calc (N : ℝ) * p * (((Fintype.card ι - 1 : ℕ) : ℝ) * ((N / 2 : ℕ) : ℝ))
      ≤ N * p * (((Fintype.card ι - 1 : ℕ) : ℝ) * (N / 2)) := by gcongr
    _ = _ := by ring

/-! ### Seam links -/

/-- **The seam base-point bound, quadratic in the side** (the form of
eq:photon-seam-basepoint-bound, QED3.tex 31a47c5 L5919–5923): for a field of mean zero in the
direction `μ` with `|curl A| ≤ p`, a link crossing the seam has `|A - ∇λ| ≤ (d - 1) N² p`: its
holonomy (`abs_lineHolonomy_le_transverse`) minus the `N - 1` inner links of its line, each at
most `(d - 1) ⌊N / 2⌋ p` (`abs_sub_gradient_basePointPotential_le_sum_natAbs`). The source has
`(3/2) N² p` at `d = 3`. -/
theorem abs_sub_gradient_basePointPotential_le_of_seam_linear
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (z₀ z : ι → ZMod N) (μ : ι) {p : ℝ}
    (hp : ∀ P, |curl (Pi.single · 1) A P| ≤ p) (hp0 : 0 ≤ p) (hA : ∑ z, A ⟨z, μ⟩ = 0)
    (h : ¬ 2 * ((z μ - z₀ μ).valMinAbs + 1) ≤ N) :
    |A ⟨z, μ⟩ - gradient (Pi.single · 1) (basePointPotential A z₀) ⟨z, μ⟩| ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * N ^ 2 * p := by
  set χ := basePointPotential A z₀
  set B : LatticeLink (ι → ZMod N) ι → ℝ := fun c ↦ A c - gradient (Pi.single · 1) χ c with hB
  set b : ℝ := ((Fintype.card ι - 1 : ℕ) : ℝ)
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hN2 : ((N / 2 : ℕ) : ℝ) ≤ N / 2 := Nat.cast_div_le
  have hsum : ∑ j ∈ range N, B ⟨z + j • Pi.single μ 1, μ⟩ = lineHolonomy A μ z := by
    simp only [hB, sum_sub_distrib, sum_range_gradient_line, sub_zero]
    rfl
  rw [← add_sum_erase _ _ (mem_range.2 (NeZero.pos N))] at hsum
  have h0 : B ⟨z + (0 : ℕ) • Pi.single μ 1, μ⟩ = B ⟨z, μ⟩ := by simp
  rw [h0] at hsum
  have hinner : ∀ j ∈ (range N).erase 0, |B ⟨z + j • Pi.single μ 1, μ⟩| ≤ b * (N / 2) * p := by
    intro j hj
    obtain ⟨hj0, hjN⟩ := mem_erase.1 hj
    refine (abs_sub_gradient_basePointPotential_le_sum_natAbs A hp0 hp z₀ _ μ
      (le_of_not_le_valMinAbs z₀ z μ h (Nat.pos_of_ne_zero hj0) (mem_range.1 hjN))).trans ?_
    have hs := sum_erase_natAbs_valMinAbs_le μ (z + j • Pi.single μ 1 - z₀)
    have hs' : ((∑ ν ∈ univ.erase μ, (torusOffset z₀ (z + j • Pi.single μ 1) ν).natAbs : ℕ) : ℝ)
        ≤ b * (N / 2) := by
      calc ((∑ ν ∈ univ.erase μ, (torusOffset z₀ (z + j • Pi.single μ 1) ν).natAbs : ℕ) : ℝ)
          ≤ (((Fintype.card ι - 1) * (N / 2) : ℕ) : ℝ) := Nat.cast_le.2 hs
        _ ≤ b * (N / 2) := by
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left hN2 hb0
    exact mul_le_mul_of_nonneg_right hs' hp0
  have hcard : (#((range N).erase 0) : ℝ) ≤ N - 1 := by
    rw [card_erase_of_mem (mem_range.2 (NeZero.pos N)), card_range,
      Nat.cast_sub (NeZero.one_le), Nat.cast_one]
  have heq : B ⟨z, μ⟩ = lineHolonomy A μ z -
      ∑ j ∈ (range N).erase 0, B ⟨z + j • Pi.single μ 1, μ⟩ := by linarith
  change |B ⟨z, μ⟩| ≤ _
  rw [heq]
  have hhol := abs_lineHolonomy_le_transverse A hp hp0 μ hA z
  have hrest : |∑ j ∈ (range N).erase 0, B ⟨z + j • Pi.single μ 1, μ⟩| ≤
      (N - 1) * (b * (N / 2) * p) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hinner).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (mul_nonneg hb0 (by positivity)) hp0)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hbp : 0 ≤ b * p := mul_nonneg hb0 hp0
  calc |lineHolonomy A μ z - ∑ j ∈ (range N).erase 0, B ⟨z + j • Pi.single μ 1, μ⟩|
      ≤ b * N ^ 2 * p / 2 + (N - 1) * (b * (N / 2) * p) :=
        (abs_sub _ _).trans (add_le_add hhol hrest)
    _ ≤ b * N ^ 2 * p := by nlinarith [mul_nonneg hbp hN]

/-! ### Bond sums -/

/-- `(1 + e^{-a}) / (1 - e^{-a}) ≤ 1 + 2/a` for `a > 0`: `e^{-a}(1 + a) ≤ 1`. -/
theorem one_add_exp_neg_div_one_sub_exp_neg_le {a : ℝ} (ha : 0 < a) :
    (1 + Real.exp (-a)) / (1 - Real.exp (-a)) ≤ 1 + 2 / a := by
  have hr1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hr : Real.exp (-a) * (1 + a) ≤ 1 := by
    calc Real.exp (-a) * (1 + a) ≤ Real.exp (-a) * Real.exp a :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp a]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have ha0 : a ≠ 0 := ha.ne'
  rw [div_le_iff₀ (by linarith)]
  have e : (1 + 2 / a) * (1 - Real.exp (-a)) - (1 + Real.exp (-a)) =
      2 / a * (1 - Real.exp (-a) * (1 + a)) := by
    field_simp
    ring
  have h2a : 0 ≤ 2 / a := by positivity
  nlinarith [mul_nonneg h2a (sub_nonneg.2 hr), e]

omit [LinearOrder ι] in
/-- **The bond sum of a sup-distance exponential** is bounded uniformly in the torus:
`∑_b e^{-g |u - x_b|_∞} ≤ d (1 + 2d/g)^d` for `g > 0` (`|·|_∞ ≥ |·|₁ / d`, and the periodic
sum in one coordinate is at most `(1 + e^{-g/d}) / (1 - e^{-g/d})`). -/
theorem sum_exp_neg_mul_norm_valMinAbs_link_le [DecidableEq ι] [Nonempty ι] (u : ι → ZMod N)
    {g : ℝ} (hg : 0 < g) :
    ∑ c : LatticeLink (ι → ZMod N) ι, Real.exp (-(g * ‖fun σ ↦ (u σ - c.site σ).valMinAbs‖)) ≤
      Fintype.card ι * (1 + 2 * Fintype.card ι / g) ^ Fintype.card ι := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have ha : 0 < g / Fintype.card ι := div_pos hg hd
  have hpt : ∀ x : ι → ZMod N, Real.exp (-(g * ‖fun σ ↦ (u σ - x σ).valMinAbs‖)) ≤
      Real.exp (-(g / Fintype.card ι * torusDist u x)) := fun x ↦ by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h1 := torusDist_le_card_mul_norm u x
    calc g / Fintype.card ι * torusDist u x
        ≤ g / Fintype.card ι * (Fintype.card ι * ‖fun σ ↦ (u σ - x σ).valMinAbs‖) :=
          mul_le_mul_of_nonneg_left h1 ha.le
      _ = g * ‖fun σ ↦ (u σ - x σ).valMinAbs‖ := by rw [← mul_assoc, div_mul_cancel₀ g hd.ne']
  have hS : ∑ x : ι → ZMod N, Real.exp (-(g * ‖fun σ ↦ (u σ - x σ).valMinAbs‖)) ≤
      (1 + 2 * Fintype.card ι / g) ^ Fintype.card ι := by
    refine (sum_le_sum fun x _ ↦ hpt x).trans
      ((sum_exp_neg_mul_torusDist_le_one_add_div u ha).trans (pow_le_pow_left₀ ?_ ?_ _))
    · have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ha)
      exact div_nonneg (by positivity) (by linarith)
    · refine (one_add_exp_neg_div_one_sub_exp_neg_le ha).trans (le_of_eq ?_)
      rw [div_div_eq_mul_div]
  rw [sum_latticeLink_eq (fun c : LatticeLink (ι → ZMod N) ι ↦
    Real.exp (-(g * ‖fun σ ↦ (u σ - c.site σ).valMinAbs‖)))]
  calc ∑ _μ : ι, ∑ x : ι → ZMod N, Real.exp (-(g * ‖fun σ ↦ (u σ - x σ).valMinAbs‖))
      ≤ ∑ _μ : ι, (1 + 2 * Fintype.card ι / g) ^ Fintype.card ι := sum_le_sum fun _ _ ↦ hS
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-! ### Regularity of real fields -/

section Real

variable {m : ℕ}

omit [NeZero N] in
/-- **Local regularity of a real field** from its three real bounds, the first two read at a
site of `S` (and its neighbour along `α`) only. -/
theorem isLocallyRegular_ofReal {n : ℕ} {S : Set (ι → ZMod m)} {θ t₁ t₂ t₃ : ℝ}
    {G : LatticeLink (ι → ZMod m) ι → ℝ} (h1 : ∀ y ∈ S, ∀ μ, (n : ℝ) * |G ⟨y, μ⟩| ≤ t₁)
    (h2 : ∀ y ∈ S, ∀ α, y + Pi.single α 1 ∈ S → ∀ μ,
      (n : ℝ) * |(n : ℝ) * (G ⟨y + Pi.single α 1, μ⟩ - G ⟨y, μ⟩)| ≤ t₂)
    (h3 : ∀ (y : ι → ZMod m) (r : ι → ℤ) (α μ : ι), ‖r‖ ≤ n → y ∈ S →
      y + Pi.single α 1 ∈ S → y + (fun σ ↦ (r σ : ZMod m)) ∈ S →
      y + (fun σ ↦ (r σ : ZMod m)) + Pi.single α 1 ∈ S →
      (n : ℝ) * |(n : ℝ) * (G ⟨y + (fun σ ↦ (r σ : ZMod m)) + Pi.single α 1, μ⟩ -
          G ⟨y + fun σ ↦ (r σ : ZMod m), μ⟩) -
        (n : ℝ) * (G ⟨y + Pi.single α 1, μ⟩ - G ⟨y, μ⟩)| ≤ t₃ * (‖r‖ / n) ^ θ) :
    IsLocallyRegular n S θ t₁ t₂ t₃ fun l ↦ (G l : ℂ) := by
  refine ⟨fun y hy μ _ ↦ ?_, fun y hy α hyα μ _ _ ↦ ?_,
    fun y r α μ hr hy hyα hyr hyrα _ _ _ _ ↦ ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact h1 y hy μ
  · have e : (n : ℂ) * ((G ⟨y + Pi.single α 1, μ⟩ : ℂ) - (G ⟨y, μ⟩ : ℂ)) =
        (((n : ℝ) * (G ⟨y + Pi.single α 1, μ⟩ - G ⟨y, μ⟩) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact h2 y hy α hyα μ
  · set rZ : ι → ZMod m := fun σ ↦ (r σ : ZMod m)
    have e : (n : ℂ) * ((G ⟨y + rZ + Pi.single α 1, μ⟩ : ℂ) - (G ⟨y + rZ, μ⟩ : ℂ)) -
        (n : ℂ) * ((G ⟨y + Pi.single α 1, μ⟩ : ℂ) - (G ⟨y, μ⟩ : ℂ)) =
        (((n : ℝ) * (G ⟨y + rZ + Pi.single α 1, μ⟩ - G ⟨y + rZ, μ⟩) -
          (n : ℝ) * (G ⟨y + Pi.single α 1, μ⟩ - G ⟨y, μ⟩) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact h3 y r α μ hr hy hyα hyr hyrα

end Real

end LatticeGauge.Abelian
