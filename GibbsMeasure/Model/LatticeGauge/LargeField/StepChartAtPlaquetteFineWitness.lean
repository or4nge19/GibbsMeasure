/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteFine
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationCounterexample
public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary

/-!
# A witness of the growth (131) along the levels, carrier's form, at a curved background

NOT SHOWN HERE, said first: the algebra is `ℂ` (commutative: the plaquettes of the background
enter only through their norms and the gauge acts trivially on them); the curvature sits on the
plaquettes through ONE link; one level (`K = 1`), one torus, `d = 2`, `L = 2`; the field is
constant; the left side `‖z₀‖` of the fourth conclusion at the level `0 < K` is not shown
non-zero (only its bound is).

What it shows, in the witness form with the constants named by choice: at the constants
`r, B, α₀, C₁′, a₀, ρ₁` of `exists_norm_towerNewCoordC_le_of_fine_plaquette` (T. Bałaban, CMP 98
(1985) 17, (131) and (150) along the levels from the plaquette bound (52), PDF pp. 26, 37–38,
in the carrier's form: the factor `L^{K-m} Γ` where the print has `L^{K-m} e^{O(1) α₀}`),
at a DISPLAYED background `U` (the gauge transform, by `g = -1` at the site `0`, of the field
`exp (i θ)` with `θ = ε` on the link `⟨0, 0⟩` and `0` elsewhere, `ε = min a₀ 1 / 16`) whose
plaquette `⟨0, 0, 1⟩` is not `1` and whose link `⟨0, 1⟩` is `-1`, and at the displayed non-zero
constant field `Z = e`, every hypothesis of the theorem holds and is a conjunct of the statement:
`2 ≤ L`, the threshold, the volume, `0 ≤ a ≤ a₀` and (52) at `a = min a₀ 1`, the four smallness
conditions and the level conditions `j ≤ m ≤ K`, `m < K` at `j = m = 0`, `K = 1` (the classes
`NeZero 2`, `NeZero 15` and `FiniteDimensional ℂ ℂ` are found by the elaborator); then the four
conclusions at the level `0`, with the bound of the fourth shown positive.

* `exists_norm_towerNewCoordC_le_of_fine_plaquette_witness`
-/

@[expose] public section

namespace LatticeGauge

/-- NOT SHOWN, said first: the algebra is `ℂ`; the curvature sits on the plaquettes through one
link; one level, `d = 2`, `L = 2`, `N = 15`; the field is constant; the left side of the fourth
conclusion at the level `0` is not shown non-zero (its bound is shown positive).

**Witness of `exists_norm_towerNewCoordC_le_of_fine_plaquette`, the carrier's form of the growth
(131) and the bridge (150) along the levels from the plaquette bound (52), at a background with
non-zero curvature that is not link-small** (CMP 98 (52), (131), (150), PDF pp. 26, 37–38, 40;
the factor `L^{K-m} Γ` where the print has `L^{K-m} e^{O(1) α₀}`).
With `r, B, α₀, C₁′, a₀, ρ₁` the constants of
`exists_norm_towerNewCoordC_le_of_fine_plaquette` at `ι = Fin 2`, `A = ℂ`, `L = 2` (named by
choice), `Γ = exp (4 d C₁′ α₀ / (L (L² - 1)))`, `a = min a₀ 1`, `ε = a / 16` and
`e = min (ρ₁ / 2) (min (4 / (16 (8 B / r²) Γ + 1)) ((r / 4) / (2 Γ + 1)))`: the background
`U = g · exp (i θ) · g⁻¹` on the torus `(ℤ/30)²` (`N = 15`, depth `1`), `θ = ε` on `⟨0, 0⟩` and
`0` elsewhere, `g = -1` at `0` and `1` elsewhere, has the plaquette `⟨0, 0, 1⟩` different from
`1` and the link `⟨0, 1⟩` at distance `2` from `1`; the constant field `Z = e` is non-zero; the
threshold `M₀ = 15`, the volume, `0 ≤ a ≤ a₀`, the plaquette bound (52) at `a`, `‖Z‖ ≤ e`,
`‖Z‖ < ρ₁`, the two smallness conditions at the level `j = 0`, `2 ≤ L` and the level conditions
`0 ≤ 0 ≤ 1`, `0 < 1` hold; and the four conclusions hold at the level `0`, the bound `2 L Γ e`
of the fourth being positive. -/
theorem exists_norm_towerNewCoordC_le_of_fine_plaquette_witness :
    let H := exists_norm_towerNewCoordC_le_of_fine_plaquette (ι := Fin 2) ℂ (L := 2) le_rfl
    let r := H.choose
    let H₁ := H.choose_spec.2
    let B := H₁.choose
    let H₂ := H₁.choose_spec.2
    let α₀ := H₂.choose
    let H₃ := H₂.choose_spec.2
    let C₁' := H₃.choose
    let H₄ := H₃.choose_spec.2
    let a₀ := H₄.choose
    let H₅ := H₄.choose_spec.2
    let ρ₁ := H₅.choose
    let Γ := Real.exp (4 * Fintype.card (Fin 2) * C₁' * α₀ /
      (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2 - 1)))
    let a := min a₀ 1
    let ε := a / 16
    let e := min (ρ₁ / 2) (min (4 / (16 * (8 * B / r ^ 2) * Γ + 1)) (r / 4 / (2 * Γ + 1)))
    let θ : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) → ℝ := fun l ↦
      if l = ⟨0, 0⟩ then ε else 0
    let g : (Fin 2 → ZMod (towerSize 2 15 1)) → unitary ℂ := fun x ↦ if x = 0 then -1 else 1
    let U : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) → unitary ℂ :=
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g
        (lineField (1 : selfAdjoint ℂ) θ)
    let Z : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) → ℂ := fun _ ↦ (e : ℂ)
    plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
    ‖((U ⟨0, 1⟩ : unitary ℂ) : ℂ) - 1‖ = 2 ∧ Z ≠ 0 ∧ 0 < e ∧
    (2 : ℕ) ≤ 2 ∧ 2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 15 ∧ 4 ≤ 15 ∧ 15 ≤ 15 ∧
    2 * ((2 * Fintype.card (Fin 2) + 3) * 2 + 1) ≤ 2 * 15 ∧ 0 ≤ a ∧ a ≤ a₀ ∧
    (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary ℂ) : ℂ) - 1‖ ≤
      a * ((((2 : ℕ) : ℝ) ^ 1)⁻¹) ^ 2) ∧
    ‖Z‖ ≤ e ∧ ‖Z‖ < ρ₁ ∧
    8 * (8 * B / r ^ 2) * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) * e ≤ ((2 : ℕ) : ℝ) ^ 2 ∧
    2 * (((2 : ℕ) : ℝ) ^ (1 - (0 + 1)) * Γ) * e ≤ r / 4 ∧
    (0 : ℕ) ≤ 0 ∧ (0 : ℕ) ≤ 1 ∧ (0 : ℕ) < 1 ∧
    towerNewCoordC contourFamily U 0 Z = (fun c ↦
      -(Complex.I • NormedSpace.localLog ℂ ℂ
        ((stepNewAverageUnits contourFamily 2 (towerSize 2 15 0)
          (Unitary.toUnits ∘ levelFieldN ℂ 2 15 1 U (0 + 1))
          (expField (towerNewCoordC contourFamily U (0 + 1) Z) *
            (Unitary.toUnits ∘ levelFieldN ℂ 2 15 1 U (0 + 1))) c *
        (stepNewAverageUnits contourFamily 2 (towerSize 2 15 0)
          (Unitary.toUnits ∘ levelFieldN ℂ 2 15 1 U (0 + 1))
          (Unitary.toUnits ∘ levelFieldN ℂ 2 15 1 U (0 + 1)) c)⁻¹ : ℂˣ) : ℂ))) ∧
    (∀ c : LatticeLink (Fin 2 → ZMod (towerSize 2 15 0)) (Fin 2),
      NormedSpace.exp (NormedSpace.localLog ℂ ℂ
        ((towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U)) 0 c : ℂ) *
          (((levelFieldN ℂ 2 15 1 U 0 c)⁻¹ : unitary ℂ) : ℂ))) =
        (towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U)) 0 c : ℂ) *
          (((levelFieldN ℂ 2 15 1 U 0 c)⁻¹ : unitary ℂ) : ℂ)) ∧
    ((2 : ℕ) : ℝ) ^ 2 * ‖towerNewCoordC contourFamily U 0 Z‖ ≤
      ((2 : ℕ) : ℝ) ^ 2 * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) * e +
        8 * (8 * B / r ^ 2) * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) ^ 2 * e ^ 2 ∧
    ‖towerNewCoordC contourFamily U 0 Z‖ ≤ 2 * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) * e ∧
    0 < 2 * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) * e := by
  intro H r H₁ B H₂ α₀ H₃ C₁' H₄ a₀ H₅ ρ₁ Γ a ε e θ g U Z
  have hr : 0 < r := H.choose_spec.1
  have hB : 0 ≤ B := H₁.choose_spec.1
  have ha₀ : 0 < a₀ := H₄.choose_spec.1
  have hρ₁ : 0 < ρ₁ := H₅.choose_spec.1
  have Hm := H₅.choose_spec.2
  have hΓ : 0 < Γ := Real.exp_pos _
  have hx : 0 ≤ 8 * B / r ^ 2 := div_nonneg (mul_nonneg (by norm_num) hB) (pow_nonneg hr.le 2)
  have ha : 0 < a := lt_min ha₀ one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have haa₀ : a ≤ a₀ := min_le_left _ _
  have hεd : ε = a / 16 := rfl
  have hε : 0 < ε := by rw [hεd]; exact div_pos ha (by norm_num)
  have hD1 : 0 < 16 * (8 * B / r ^ 2) * Γ + 1 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hx) hΓ.le
    linarith
  have hD2 : 0 < 2 * Γ + 1 := by linarith
  have hr4 : 0 < r / 4 := div_pos hr (by norm_num)
  have he : 0 < e :=
    lt_min (half_pos hρ₁) (lt_min (div_pos (by norm_num) hD1) (div_pos hr4 hD2))
  have he1 : e ≤ ρ₁ / 2 := min_le_left _ _
  have he2 : e ≤ 4 / (16 * (8 * B / r ^ 2) * Γ + 1) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ r / 4 / (2 * Γ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hθd : ∀ l, θ l = if l = ⟨0, 0⟩ then ε else 0 := fun _ ↦ rfl
  have hθ : ∀ l, 0 ≤ θ l ∧ θ l ≤ ε := fun l ↦ by
    rw [hθd]
    split_ifs
    · exact ⟨hε.le, le_rfl⟩
    · exact ⟨le_rfl, hε.le⟩
  have hU : U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g
      (lineField (1 : selfAdjoint ℂ) θ) := rfl
  have h30 : towerSize 2 15 1 = 30 := rfl
  have hne : (0 : Fin 2 → ZMod (towerSize 2 15 1)) + Pi.single 1 1 ≠ 0 := by
    intro h
    have h' := congrFun h 1
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Pi.single_eq_same] at h'
    have := ZMod.one_eq_zero_iff.1 h'
    omega
  have e1 : θ ⟨0, 0⟩ = ε := ite_eq_left rfl
  have e2 : θ ⟨0 + Pi.single 0 1, 1⟩ = 0 :=
    ite_eq_right fun h ↦ absurd (congrArg LatticeLink.dir h) (by decide)
  have e3 : θ ⟨0 + Pi.single 1 1, 0⟩ = 0 :=
    ite_eq_right fun h ↦ hne (congrArg LatticeLink.site h)
  have e4 : θ ⟨0, 1⟩ = 0 := ite_eq_right fun h ↦ absurd (congrArg LatticeLink.dir h) (by decide)
  -- the plaquette bound (52) at `a`: `‖U(∂p) - 1‖ = ‖exp (i curl θ p) - 1‖ ≤ |curl θ p| ≤ 4 ε`
  have h52 : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary ℂ) : ℂ) - 1‖ ≤
      a * ((((2 : ℕ) : ℝ) ^ 1)⁻¹) ^ 2 := fun p ↦ by
    rw [hU, norm_plaquetteHolonomy_gaugeTransform_sub_one, plaquetteHolonomy_lineField]
    refine (Unitary.norm_expUnitary_sub_one_le _).trans ?_
    have hn : ‖Abelian.curl (Pi.single · 1) θ p • (1 : selfAdjoint ℂ)‖ =
        |Abelian.curl (Pi.single · 1) θ p| := by
      change ‖((Abelian.curl (Pi.single · 1) θ p • (1 : selfAdjoint ℂ) : selfAdjoint ℂ) : ℂ)‖ =
        |Abelian.curl (Pi.single · 1) θ p|
      rw [selfAdjoint.val_smul, selfAdjoint.val_one, norm_smul, norm_one, mul_one,
        Real.norm_eq_abs]
    have h4 : a * ((((2 : ℕ) : ℝ) ^ 1)⁻¹) ^ 2 = 4 * ε := by
      rw [hεd]
      push_cast
      ring
    rw [hn, h4, Abelian.curl_apply, abs_le]
    obtain ⟨h1, h1'⟩ := hθ ⟨p.site, p.dir1⟩
    obtain ⟨h2, h2'⟩ := hθ ⟨p.site + Pi.single p.dir1 1, p.dir2⟩
    obtain ⟨h3, h3'⟩ := hθ ⟨p.site + Pi.single p.dir2 1, p.dir1⟩
    obtain ⟨h4, h4'⟩ := hθ ⟨p.site, p.dir2⟩
    constructor <;> linarith
  -- the plaquette `⟨0, 0, 1⟩` is `exp (i ε) ≠ 1`
  have hc : Abelian.curl (Pi.single · 1) θ ⟨0, 0, 1, Fin.zero_lt_one⟩ = ε := by
    rw [Abelian.curl_apply]
    dsimp only
    rw [e1, e2, e3, e4]
    ring
  have hεn : ‖ε • (1 : selfAdjoint ℂ)‖ = ε := by
    change ‖((ε • (1 : selfAdjoint ℂ) : selfAdjoint ℂ) : ℂ)‖ = ε
    rw [selfAdjoint.val_smul, selfAdjoint.val_one, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg hε.le]
  have hεπ : ε ≤ Real.pi := by
    have : ε ≤ 1 / 16 := by rw [hεd]; linarith
    linarith [Real.pi_gt_three]
  have hp0 : plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
    intro h1
    have h2 := norm_plaquetteHolonomy_gaugeTransform_sub_one (A := ℂ) (e := (Pi.single · 1)) g
      (lineField (1 : selfAdjoint ℂ) θ) ⟨0, 0, 1, Fin.zero_lt_one⟩
    rw [← hU, h1, OneMemClass.coe_one, sub_self, norm_zero, plaquetteHolonomy_lineField, hc]
      at h2
    have hsq := selfAdjoint.norm_sq_expUnitary_sub_one (x := ε • (1 : selfAdjoint ℂ))
      (by rw [hεn]; exact hεπ)
    rw [← h2, hεn, zero_pow two_ne_zero] at hsq
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hεπ hε
    rw [Real.cos_zero] at hcos
    linarith
  -- the link `⟨0, 1⟩` is `-1`
  have hU01 : U ⟨0, 1⟩ = -1 := by
    have h1 : g 0 = -1 := ite_eq_left rfl
    have h2 : g (0 + Pi.single 1 1) = 1 := ite_eq_right hne
    have h3 : lineField (1 : selfAdjoint ℂ) θ ⟨0, 1⟩ = 1 := by
      change selfAdjoint.expUnitary (θ ⟨0, 1⟩ • (1 : selfAdjoint ℂ)) = 1
      rw [e4, zero_smul, selfAdjoint.expUnitary_zero]
    change g 0 * lineField (1 : selfAdjoint ℂ) θ ⟨0, 1⟩ * (g (0 + Pi.single 1 1))⁻¹ = -1
    rw [h1, h2, h3, mul_one, inv_one, mul_one]
  have hU02 : ‖((U ⟨0, 1⟩ : unitary ℂ) : ℂ) - 1‖ = 2 := by
    rw [hU01, Unitary.coe_neg, OneMemClass.coe_one]
    have h2 : (-1 : ℂ) - 1 = -((2 : ℝ) • (1 : ℂ)) := by
      rw [two_smul]
      abel
    rw [h2, norm_neg, norm_smul, norm_one, mul_one, Real.norm_of_nonneg zero_le_two]
  -- the field
  have hZl : ∀ l, Z l = ((e : ℝ) : ℂ) := fun _ ↦ rfl
  have hZn : ‖Z‖ ≤ e := (pi_norm_le_iff_of_nonneg he.le).2 fun l ↦ by
    rw [hZl l, Complex.norm_real, Real.norm_of_nonneg he.le]
  have hZρ : ‖Z‖ < ρ₁ := hZn.trans_lt (he1.trans_lt (half_lt_self hρ₁))
  have hZ0 : Z ≠ 0 := fun h ↦ by
    have h' : ((e : ℝ) : ℂ) = 0 := by rw [← hZl ⟨0, 0⟩, h, Pi.zero_apply]
    exact he.ne' (Complex.ofReal_eq_zero.1 h')
  -- the two smallness conditions
  have hp1 : ((2 : ℕ) : ℝ) ^ (1 - 0) = 2 := by norm_num
  have hp2 : ((2 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
  have hp0' : ((2 : ℕ) : ℝ) ^ (1 - (0 + 1)) = 1 := by norm_num
  have hh1 : 8 * (8 * B / r ^ 2) * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) * e ≤ ((2 : ℕ) : ℝ) ^ 2 := by
    have h := (le_div_iff₀ hD1).1 he2
    rw [hp1, hp2]
    nlinarith
  have hh2 : 2 * (((2 : ℕ) : ℝ) ^ (1 - (0 + 1)) * Γ) * e ≤ r / 4 := by
    have h := (le_div_iff₀ hD2).1 he3
    rw [hp0']
    nlinarith
  have hpos : 0 < 2 * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) * e := by
    rw [hp1]
    exact mul_pos (mul_pos two_pos (mul_pos two_pos hΓ)) he
  have hthr : 2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 15 := by
    norm_num [coarsePlaquetteRadius, Fintype.card_fin]
  have hvol : 2 * ((2 * Fintype.card (Fin 2) + 3) * 2 + 1) ≤ 2 * 15 := by
    norm_num [Fintype.card_fin]
  obtain ⟨c1, c2, c3, c4⟩ := Hm 15 hthr (by norm_num) 15 1 le_rfl hvol U a ha.le haa₀ h52 0 Z e
    hZn hZρ hh1 hh2 0 le_rfl zero_le_one
  exact ⟨hp0, hU02, hZ0, he, le_rfl, hthr, by norm_num, le_rfl, hvol, ha.le, haa₀, h52, hZn,
    hZρ, hh1, hh2, le_rfl, zero_le_one, zero_lt_one, c1 zero_lt_one, c2, c3, c4, hpos⟩

end LatticeGauge
