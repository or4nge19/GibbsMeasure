/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeRow
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.RayBound

/-!
# The complex row bound of the linear tower on the backward cone of a link

T. Bałaban, CMP 98 (1985) 17, (52) on a ball, (130)–(131), PDF pp. 26, 37–38: the `ℂ`-linear part
`a_m(c)` of the tower coordinate `W ↦ z_m(W)(c)` on the cone of a row is bounded on complex fields,
since (131) and (130) are of degrees one and two in the field.

* `exists_norm_fderiv_towerNewCoordC_apply_le_of_cone_of_ball` — the complex row bound.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The complex row bound of the linear tower on the backward cone of a link** (CMP 98 (52) on
a ball, (130)–(131)): with the constants and the plaquette premise of
`exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_ball`, if `‖Z_l‖ ≤ s` on the cone of the
finest level then `‖a_m(c) Z‖ ≤ 2 L^{K-m} Γ s` at every link `c` of the cone of level
`m ∈ [j, K]`. -/
theorem exists_norm_fderiv_towerNewCoordC_apply_le_of_cone_of_ball [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ a₀ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
        (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) (a lam : ℝ), 0 ≤ a → a ≤ a₀ →
      0 < lam → lam ≤ (L : ℝ) ^ j →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K j c₀.site) ≤
          (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (s : ℝ), 0 ≤ s →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖Z l‖ ≤ s) →
      ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        ‖fderiv ℂ (fun W ↦ towerNewCoordC contourFamily U m W c) 0 Z‖ ≤
          2 * ((L : ℝ) ^ (K - m) *
            Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * s := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁, a₀, ha₀, H⟩ :=
    exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_ball (ι := ι) A hL
  refine ⟨α₀, hα₀, C₁', hC₁', a₀, ha₀, fun M₀ hM₀ hM₀4 N K _ hN U j c₀ a lam ha haa₀ hlam0
    hlamj hU Z s hs hZ m hjm hmK c hc ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg r)
  obtain ⟨e₀, he₀, he₀ρ, he₀m⟩ := exists_pos_le_half_forall_mul_le hρ₁
    (a := 8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) *
      Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))))
    (b := 2 * ((L : ℝ) ^ (K - (j + 1)) *
      Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))))
    (c := (L : ℝ) ^ 2) (d := r / 4)
    (mul_nonneg (mul_nonneg (by norm_num) hK₂) (by positivity)) (by positivity) (pow_pos hL0 2)
    (div_pos hr (by norm_num))
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  refine ContinuousLinearMap.norm_apply_le_of_norm_le_of_norm_sub_le_sq _
    (fun W ↦ towerNewCoordC contourFamily U m W c) Z (t₀ := e₀ / (s + 1))
    (K := 2 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - m) *
      Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) ^ 2)
    (div_pos he₀ hs1) fun t ht0 htt₀ ↦ ?_
  have hts : t * s ≤ e₀ := by
    have h1 := (le_div_iff₀ hs1).1 htt₀
    nlinarith
  have hts0 : 0 ≤ t * s := mul_nonneg ht0.le hs
  have he := he₀m (t * s) hts0 hts
  have hnorm : ∀ l, ‖((RCLike.ofReal t : ℂ) • Z) l‖ = t * ‖Z l‖ := fun l ↦ by
    rw [Pi.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos ht0]
  have hZt : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖((RCLike.ofReal t : ℂ) • Z) l‖ ≤ t * s ∧ ‖((RCLike.ofReal t : ℂ) • Z) l‖ < ρ₁ :=
    fun l h1 h2 ↦ by
      rw [hnorm]
      have h3 := mul_le_mul_of_nonneg_left (hZ l h1 h2) ht0.le
      exact ⟨h3, h3.trans_lt (hts.trans_lt (by linarith))⟩
  have g := H M₀ hM₀ hM₀4 N K hN U j c₀ a lam ha haa₀ hlam0 hlamj hU
    ((RCLike.ofReal t : ℂ) • Z) (t * s) hts0 hZt he.1 he.2 m hjm hmK c hc
  exact ⟨g.2.1, g.2.2⟩

end LatticeGauge

/-- info:
'LatticeGauge.exists_norm_fderiv_towerNewCoordC_apply_le_of_cone_of_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_fderiv_towerNewCoordC_apply_le_of_cone_of_ball
