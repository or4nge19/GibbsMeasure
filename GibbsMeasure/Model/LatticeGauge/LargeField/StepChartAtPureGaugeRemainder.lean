/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPureGauge
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexCurlBallLogs
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLog
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# A non-zero remainder of the chart of one step of (0.4)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, (121)–(125) (extract 1103942283 D l.9–45) and CMP 109 (0.4): the
chart `z ↦ (1/i) log V̄₁(z)_c` of one step at `V₀ = 1` is not equal to its linear part at `0` on
any ball: for the colour algebra of the complex `2 × 2` matrices there are fields of arbitrarily
small norm at which the chart and its linear part differ at one row.

The argument. For a site `x₀` and `x₁ = x₀ + e_μ` of the block of `c₋` (`μ` the direction of `c`),
neither the centre, the fields `z_k = -i log 1^{g_k}` of the pure gauges `g₁ = exp X` at `x₀`,
`g₂ = exp Y` at `x₁` and `g = g₁ g₂` satisfy `z_g - z_{g₁} - z_{g₂} = E δ_{⟨x₀, μ⟩}`,
`E = -i (log (e^X e^{-Y}) - X + Y)` (`fun_gaugeTransform_mul_sub_sub_eq_single`). The chart is
additive on these three fields (`stepChartAt_zero_stepNewAverageUnits_of_expField_eq`: it is
`-i L^{-d} ∑_n h(y₋ + n)`), and its linear part does not vanish on `E δ_{⟨x₀, μ⟩}` unless `E = 0`
(`fderiv_stepChart_stepNewAverageUnits_one_single_eq_zero_iff`). So a chart equal to its linear
part at the three fields gives `e^X e^{-Y} = e^{X - Y}`
(`exp_mul_exp_neg_eq_exp_sub_of_stepChartAt_eq_fderiv`), which fails for `X = t E₁₂`,
`Y = -t E₂₁`, `t ≠ 0` (`exp_smul_mul_exp_smul_ne_exp_smul_add`).

* `fun_gaugeTransform_mul_sub_sub_eq_single` — the field identity.
* `norm_exp_mul_exp_neg_sub_one_le`, `norm_gaugeTransform_expUnit_one_sub_one_le`,
  `norm_sum_blockOffsets_smul_le` — the bounds.
* `stepChartAt_stepNewAverageUnits_zero_eq` — the flat chart as a function.
* `stepChartAt_zero_eq_of_pureGaugeLog` — the chart at the field `-i log 1^g`.
* `exp_mul_exp_neg_eq_exp_sub_of_stepChartAt_eq_fderiv` — the product formula from a zero remainder.
* `exists_norm_lt_stepChartAt_ne_fderiv` — THE WITNESS.
-/

@[expose] public section

open Complex Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The pure gauge of two one-site gauges, link by link** (at the flat background (U₀ = 1), the
§F use of CMP 102b; the regular-background form is owed — the field identity of the witness): on
the torus `(ℤ/n)^ι`, with `x₁ = x₀ + e_μ`, `y + e_ν ≠ y`, `x₁ + e_ν ≠ x₀` and `x₀ + e_ν = x₁`
only for `ν = μ`, for gauges `G₁` equal to `1` off `x₀` and `G₂` equal to `1` off `x₁`, and every
`Λ` with `Λ 1 = 0`, the fields `l ↦ Λ (1^G(l))` of `G₁ G₂`, `G₁` and `G₂` satisfy
`Λ ∘ 1^{G₁ G₂} − Λ ∘ 1^{G₁} − Λ ∘ 1^{G₂} = E δ_{⟨x₀, μ⟩}` with
`E = Λ (G₁(x₀) G₂(x₁)⁻¹) − Λ (G₁(x₀)) − Λ (G₂(x₁)⁻¹)`: a link touching one of the two sites
carries the value of one gauge only, and `⟨x₀, μ⟩` is the only link touching both. -/
theorem fun_gaugeTransform_mul_sub_sub_eq_single {n : ℕ} {G : Type*} [Group G] (Λ : G → A)
    (hΛ : Λ 1 = 0) (G₁ G₂ : (ι → ZMod n) → G) {x₀ : ι → ZMod n} {μ : ι}
    (hG₁ : ∀ y, y ≠ x₀ → G₁ y = 1) (hG₂ : ∀ y, y ≠ x₀ + Pi.single μ 1 → G₂ y = 1)
    (h3 : ∀ (y : ι → ZMod n) (ν : ι), y + Pi.single ν 1 ≠ y)
    (h1 : ∀ ν, x₀ + Pi.single μ 1 + Pi.single ν 1 ≠ x₀)
    (h2 : ∀ ν, x₀ + Pi.single ν 1 = x₀ + Pi.single μ 1 → ν = μ) :
    ((fun l ↦ Λ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (G₁ * G₂) 1 l)) -
      (fun l ↦ Λ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) G₁ 1 l)) -
      fun l ↦ Λ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) G₂ 1 l)) =
      Pi.single (⟨x₀, μ⟩ : LatticeLink (ι → ZMod n) ι)
        (Λ (G₁ x₀ * (G₂ (x₀ + Pi.single μ 1))⁻¹) - Λ (G₁ x₀) -
          Λ (G₂ (x₀ + Pi.single μ 1))⁻¹) := by
  have h01 : x₀ ≠ x₀ + Pi.single μ 1 := fun h ↦ h3 x₀ μ h.symm
  funext l
  obtain ⟨y, ν⟩ := l
  simp only [Pi.sub_apply, gaugeTransform_apply, LatticeLink.target_mk, Pi.mul_apply,
    Pi.one_apply, mul_one]
  by_cases hy0 : y = x₀
  · subst hy0
    by_cases hν : ν = μ
    · subst hν
      rw [Pi.single_eq_same, hG₁ _ h01.symm, hG₂ _ h01]
      simp only [mul_one, one_mul, inv_one]
    · have hne : (⟨y, ν⟩ : LatticeLink (ι → ZMod n) ι) ≠ ⟨y, μ⟩ := fun h ↦
        hν (congrArg LatticeLink.dir h)
      have ht1 : y + Pi.single ν 1 ≠ y + Pi.single μ 1 := fun h ↦ hν (h2 ν h)
      rw [Pi.single_eq_of_ne hne, hG₁ _ (h3 y ν), hG₂ _ ht1, hG₂ _ h01]
      simp only [mul_one, inv_one, hΛ, sub_self]
  · have hne : (⟨y, ν⟩ : LatticeLink (ι → ZMod n) ι) ≠ ⟨x₀, μ⟩ := fun h ↦
      hy0 (congrArg LatticeLink.site h)
    rw [Pi.single_eq_of_ne hne, hG₁ _ hy0]
    by_cases hy1 : y = x₀ + Pi.single μ 1
    · have ht0 : y + Pi.single ν 1 ≠ x₀ := by
        rw [hy1]
        exact h1 ν
      have ht1 : y + Pi.single ν 1 ≠ x₀ + Pi.single μ 1 := by
        rw [← hy1]
        exact h3 y ν
      rw [hG₁ _ ht0, hG₂ _ ht1]
      simp only [mul_one, inv_one, one_mul, hΛ, sub_zero, sub_self]
    · rw [hG₂ _ hy1]
      by_cases ht0 : y + Pi.single ν 1 = x₀
      · rw [ht0, hG₂ _ h01]
        simp only [mul_one, one_mul, hΛ, sub_self, inv_one]
      · rw [hG₁ _ ht0]
        by_cases ht1 : y + Pi.single ν 1 = x₀ + Pi.single μ 1
        · rw [ht1]
          simp only [mul_one, one_mul, hΛ, sub_self, inv_one, sub_zero]
        · rw [hG₂ _ ht1]
          simp only [mul_one, inv_one, hΛ, sub_self]

/-- **Two exponentials near `1`**: `‖e^a e^{-b} − 1‖ ≤ e^{‖a‖ + ‖b‖} − 1`. -/
theorem norm_exp_mul_exp_neg_sub_one_le (a b : A) :
    ‖exp a * exp (-b) - 1‖ ≤ Real.exp (‖a‖ + ‖b‖) - 1 :=
  norm_mul_sub_one_le_exp_add (NormedSpace.norm_exp_sub_one_le a)
    (by simpa only [norm_neg] using NormedSpace.norm_exp_sub_one_le (-b))

omit [Fintype ι] in
/-- **A pure gauge of a small field is near `1`** (at the flat background (U₀ = 1), the §F use of
CMP 102b; the regular-background form is owed): if `‖h(x)‖ ≤ b` at every site, every link of
`1^g`, `g = exp h`, is within `e^{2b} − 1` of `1`. -/
theorem norm_gaugeTransform_expUnit_one_sub_one_le {n : ℕ} (h : (ι → ZMod n) → A) {b : ℝ}
    (hb : ∀ x, ‖h x‖ ≤ b) (l : LatticeLink (ι → ZMod n) ι) :
    ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun x ↦ expUnit (h x)) 1 l : Aˣ) : A) - 1‖ ≤ Real.exp (2 * b) - 1 := by
  simp only [gaugeTransform_apply, Pi.one_apply, mul_one, Units.val_mul, coe_expUnit,
    coe_expUnit_inv]
  refine (norm_exp_mul_exp_neg_sub_one_le _ _).trans ?_
  have := hb l.site
  have := hb (LatticeLink.target (Pi.single · 1) l)
  have hle : ‖h l.site‖ + ‖h (LatticeLink.target (Pi.single · 1) l)‖ ≤ 2 * b := by linarith
  linarith [Real.exp_le_exp.2 hle]

/-- **The block average of a bounded function** (the normalised sum over the `L^d` offsets of a
block): if `‖f n‖ ≤ b` on the offsets, `‖∑_n L^{-d} f n‖ ≤ b`. -/
theorem norm_sum_blockOffsets_smul_le {L : ℕ} [NeZero L] (f : (ι → ℤ) → A) {b : ℝ}
    (hf : ∀ n ∈ blockOffsets L, ‖f n‖ ≤ b) :
    ‖∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • f n‖ ≤ b := by
  have hL : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))) _
  calc ‖∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • f n‖
      ≤ ∑ n ∈ blockOffsets L, ‖((L : ℝ) ^ Fintype.card ι)⁻¹ • f n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ * b := by
        refine sum_le_sum fun n hn ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le)]
        exact mul_le_mul_of_nonneg_left (hf n hn) (inv_nonneg.2 hL.le)
    _ = b := by
        rw [sum_const, card_blockOffsets, nsmul_eq_mul]
        push_cast
        rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

/-- **The flat chart of one step of (0.4) as a function** (at the flat background (U₀ = 1), the §F
use of CMP 102b; the regular-background form is owed): `stepChartAt (stepNewAverageUnits F L) M 0`
is `w ↦ (c ↦ -i log Ū(e^{iw})_c)`. -/
theorem stepChartAt_stepNewAverageUnits_zero_eq (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (L M : ℕ) [NeZero L] [NeZero M] :
    stepChartAt (stepNewAverageUnits (A := A) F L) M 0 =
      fun (w : LatticeLink (ι → ZMod (L * M)) ι → A) (c' : LatticeLink (ι → ZMod M) ι) ↦
        -(I • localLog ℂ A (stepNewAverageUnits F L M 1 (expField w) c' : A)) := by
  funext w c'
  rw [stepChartAt, expField_zero, mul_one, stepNewAverageUnits_one_one F L M, inv_one, mul_one]

/-- **A single value is bounded by its value**: `‖δ_x a (p)‖ ≤ ‖a‖`. -/
theorem norm_pi_single_apply_le {X : Type*} [DecidableEq X] (x p : X) (a : A) :
    ‖(Pi.single x a : X → A) p‖ ≤ ‖a‖ := by
  rw [Pi.single_apply]
  split_ifs
  · exact le_rfl
  · simp

/-- **The flat chart at the field `-i log 1^g` of a small pure gauge supported in the block of
`c₋`** (at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed; CMP 98 (121) at `V₀ = 1`, extract 1103942283 D l.9–45; CMP 109 (0.4) — step (e3a) with its
field): if `log` inverts `exp` on the ball `ρ₁` about `0`, `exp` inverts `log` on the ball `ρ₂`
about `1`, `‖h(x)‖ ≤ b < ρ₁` at every site with `e^{2b} − 1 < ρ₂`, and `h` vanishes at the centre
of the block of `c₋` and on the block of `c₊`, then the field `z = -i log 1^g` (`g = exp h`, link
by link) has `exp (i z) = 1^g`, and the chart at `z` is `-i L^{-d} ∑_n h(y₋ + n)`. -/
theorem stepChartAt_zero_eq_of_pureGaugeLog {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) {L M : ℕ} [NeZero L] [NeZero M] {ρ₁ ρ₂ b : ℝ}
    (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    (hρ₂ : ∀ a : A, ‖a - 1‖ < ρ₂ → exp (localLog ℂ A a) = a)
    (h : (ι → ZMod (L * M)) → A) (c : LatticeLink (ι → ZMod M) ι)
    (hc : h (torusBlockCenter L M c.site) = 0)
    (hcR : ∀ n ∈ blockOffsets L,
      h (torusBlockCenter L M (c.target (Pi.single · 1)) + ∑ ν, n ν • Pi.single ν 1) = 0)
    (hb : ∀ x, ‖h x‖ ≤ b) (hbρ : b < ρ₁) (hb2 : Real.exp (2 * b) - 1 < ρ₂) :
    stepChartAt (stepNewAverageUnits F L) M 0 (fun l ↦ -(I • localLog ℂ A
        ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun x ↦ expUnit (h x)) 1 l : Aˣ) : A))) c =
      -(I • ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        h (torusBlockCenter L M c.site + ∑ ν, n ν • Pi.single ν 1)) := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  have hρ₁0 : 0 < ρ₁ := lt_of_le_of_lt hb0 hbρ
  refine stepChartAt_zero_stepNewAverageUnits_of_expField_eq hF hρ₁ hρ₁0 h c hc hcR
    (fun n _ ↦ (hb _).trans_lt hbρ) _ ?_
    ((norm_sum_blockOffsets_smul_le _ fun n _ ↦ hb _).trans_lt hbρ)
  funext l
  refine Units.ext ?_
  simp only [coe_expField, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  exact hρ₂ _ ((norm_gaugeTransform_expUnit_one_sub_one_le h hb l).trans_lt hb2)

/-- **A chart equal to its linear part at three pure-gauge fields forces the product formula**
(at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed;
CMP 98 (121)–(125) at `V₀ = 1`, extract 1103942283 D l.9–45; CMP 109 (0.4)): let `μ` be the
direction of the row `c`, `x₀` and `x₁ = x₀ + e_μ` sites of the block of `c₋`, neither its centre,
with the torus geometry of `fun_gaugeTransform_mul_sub_sub_eq_single` (the block of `c₊` is
another block), `‖X‖ + ‖Y‖ < ρ₁` and `e^{2(‖X‖ + ‖Y‖)} − 1 < ρ₂`. If at `c` the flat chart
`Φ = stepChartAt (stepNewAverageUnits contourFamily L) M 0` equals its linear part `Φ′(0)` at the
three fields `z h = -i log 1^{exp h}` of `h = X δ_{x₀} + Y δ_{x₁}`, `X δ_{x₀}` and `Y δ_{x₁}`,
then `e^X e^{-Y} = e^{X - Y}`. DOES NOT SHOW: that the hypotheses can be met with the conclusion
false (`exists_norm_lt_stepChartAt_ne_fderiv`, in `M₂(ℂ)`). -/
theorem exp_mul_exp_neg_eq_exp_sub_of_stepChartAt_eq_fderiv {L M : ℕ} [NeZero L] [NeZero M]
    {ρ₁ ρ₂ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    (hρ₂ : ∀ a : A, ‖a - 1‖ < ρ₂ → exp (localLog ℂ A a) = a)
    (c : LatticeLink (ι → ZMod M) ι) (x₀ : ι → ZMod (L * M))
    (h3 : ∀ (y : ι → ZMod (L * M)) (ν : ι), y + Pi.single ν 1 ≠ y)
    (h1 : ∀ ν, x₀ + Pi.single c.dir 1 + Pi.single ν 1 ≠ x₀)
    (h2 : ∀ ν, x₀ + Pi.single ν 1 = x₀ + Pi.single c.dir 1 → ν = c.dir)
    (hb0 : torusBlockIndex L M x₀ = c.site)
    (hb1 : torusBlockIndex L M (x₀ + Pi.single c.dir 1) = c.site)
    (hcs : c.site + Pi.single c.dir 1 ≠ c.site)
    (hy0 : torusBlockCenter L M c.site ≠ x₀)
    (hy1 : torusBlockCenter L M c.site ≠ x₀ + Pi.single c.dir 1)
    (X Y : A) (hXY : ‖X‖ + ‖Y‖ < ρ₁) (hXY2 : Real.exp (2 * (‖X‖ + ‖Y‖)) - 1 < ρ₂)
    (z : ((ι → ZMod (L * M)) → A) → LatticeLink (ι → ZMod (L * M)) ι → A)
    (hz : ∀ h l, z h l = -(I • localLog ℂ A ((gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (fun x ↦ expUnit (h x)) 1 l : Aˣ) : A)))
    (Hg : stepChartAt (stepNewAverageUnits (A := A) contourFamily L) M 0
        (z (Pi.single x₀ X + Pi.single (x₀ + Pi.single c.dir 1) Y)) c =
      fderiv ℂ (stepChartAt (stepNewAverageUnits (A := A) contourFamily L) M 0) 0
        (z (Pi.single x₀ X + Pi.single (x₀ + Pi.single c.dir 1) Y)) c)
    (H1 : stepChartAt (stepNewAverageUnits (A := A) contourFamily L) M 0 (z (Pi.single x₀ X)) c =
      fderiv ℂ (stepChartAt (stepNewAverageUnits (A := A) contourFamily L) M 0) 0
        (z (Pi.single x₀ X)) c)
    (H2 : stepChartAt (stepNewAverageUnits (A := A) contourFamily L) M 0
        (z (Pi.single (x₀ + Pi.single c.dir 1) Y)) c =
      fderiv ℂ (stepChartAt (stepNewAverageUnits (A := A) contourFamily L) M 0) 0
        (z (Pi.single (x₀ + Pi.single c.dir 1) Y)) c) :
    exp X * exp (-Y) = exp (X - Y) := by
  have h01 : x₀ ≠ x₀ + Pi.single c.dir 1 := fun h ↦ h3 x₀ c.dir h.symm
  have hR : ∀ x, torusBlockIndex L M x = c.site → ∀ n ∈ blockOffsets L,
      torusBlockCenter L M (c.target (Pi.single · 1)) + ∑ ν, n ν • Pi.single ν 1 ≠ x := by
    intro x hx n hn he
    have hi := torusBlockIndex_torusBlockCenter_add_sum (L := L) (N := M)
      (c.target (Pi.single · 1)) hn
    rw [he, hx] at hi
    exact hcs hi.symm
  have hX : ‖X‖ < ρ₁ := lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg Y)) hXY
  have hY : ‖-Y‖ < ρ₁ := by
    rw [norm_neg]
    exact lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg X)) hXY
  have hbX : ∀ p, ‖(Pi.single x₀ X : (ι → ZMod (L * M)) → A) p‖ ≤ ‖X‖ + ‖Y‖ := fun p ↦
    (norm_pi_single_apply_le _ _ _).trans (le_add_of_nonneg_right (norm_nonneg Y))
  have hbY : ∀ p, ‖(Pi.single (x₀ + Pi.single c.dir 1) Y : (ι → ZMod (L * M)) → A) p‖ ≤
      ‖X‖ + ‖Y‖ := fun p ↦
    (norm_pi_single_apply_le _ _ _).trans (le_add_of_nonneg_left (norm_nonneg X))
  have hbg : ∀ p, ‖(Pi.single x₀ X + Pi.single (x₀ + Pi.single c.dir 1) Y :
      (ι → ZMod (L * M)) → A) p‖ ≤ ‖X‖ + ‖Y‖ :=
    fun p ↦ by
      rw [Pi.add_apply]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_pi_single_apply_le _ _ _) (norm_pi_single_apply_le _ _ _))
  have Vg := stepChartAt_zero_eq_of_pureGaugeLog isContourChoice_contourFamily hρ₁ hρ₂
    (Pi.single x₀ X + Pi.single (x₀ + Pi.single c.dir 1) Y) c
    (by rw [Pi.add_apply, Pi.single_eq_of_ne hy0, Pi.single_eq_of_ne hy1, add_zero])
    (fun n hn ↦ by
      rw [Pi.add_apply, Pi.single_eq_of_ne (hR _ hb0 n hn), Pi.single_eq_of_ne (hR _ hb1 n hn),
        add_zero])
    hbg hXY hXY2
  have V1 := stepChartAt_zero_eq_of_pureGaugeLog isContourChoice_contourFamily hρ₁ hρ₂
    (Pi.single x₀ X) c (Pi.single_eq_of_ne hy0 _)
    (fun n hn ↦ Pi.single_eq_of_ne (hR _ hb0 n hn) _)
    hbX hXY hXY2
  have V2 := stepChartAt_zero_eq_of_pureGaugeLog isContourChoice_contourFamily hρ₁ hρ₂
    (Pi.single (x₀ + Pi.single c.dir 1) Y) c (Pi.single_eq_of_ne hy1 _)
    (fun n hn ↦ Pi.single_eq_of_ne (hR _ hb1 n hn) _) hbY hXY hXY2
  have ez : ∀ h, z h = fun l ↦ -(I • localLog ℂ A ((gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (fun x ↦ expUnit (h x)) 1 l : Aˣ) : A)) :=
    fun h ↦ funext (hz h)
  have hΦ : stepChartAt (stepNewAverageUnits (A := A) contourFamily L) M 0
        (z (Pi.single x₀ X + Pi.single (x₀ + Pi.single c.dir 1) Y)) c -
      stepChartAt (stepNewAverageUnits (A := A) contourFamily L) M 0 (z (Pi.single x₀ X)) c -
      stepChartAt (stepNewAverageUnits (A := A) contourFamily L) M 0
        (z (Pi.single (x₀ + Pi.single c.dir 1) Y)) c = 0 := by
    simp only [ez]
    rw [Vg, V1, V2]
    simp only [Pi.add_apply, smul_add, sum_add_distrib]
    abel
  have hG : ((fun x ↦ expUnit ((Pi.single x₀ X : (ι → ZMod (L * M)) → A) x)) *
      fun x ↦ expUnit ((Pi.single (x₀ + Pi.single c.dir 1) Y : (ι → ZMod (L * M)) → A) x)) =
      fun x ↦ expUnit ((Pi.single x₀ X + Pi.single (x₀ + Pi.single c.dir 1) Y :
        (ι → ZMod (L * M)) → A) x) := by
    funext p
    rw [Pi.mul_apply, Pi.add_apply]
    by_cases hp : p = x₀
    · rw [hp, Pi.single_eq_same, Pi.single_eq_of_ne h01, expUnit_zero, mul_one, add_zero]
    · rw [Pi.single_eq_of_ne hp, expUnit_zero, one_mul, zero_add]
  have hW1 := fun_gaugeTransform_mul_sub_sub_eq_single
    (fun u : Aˣ ↦ -(I • localLog ℂ A (u : A))) (by simp [(localLog_spec ℂ A).2.1])
    (fun x ↦ expUnit ((Pi.single x₀ X : (ι → ZMod (L * M)) → A) x))
    (fun x ↦ expUnit ((Pi.single (x₀ + Pi.single c.dir 1) Y : (ι → ZMod (L * M)) → A) x))
    (fun y hy ↦ by rw [Pi.single_eq_of_ne hy, expUnit_zero])
    (fun y hy ↦ by rw [Pi.single_eq_of_ne hy, expUnit_zero]) h3 h1 h2
  rw [hG] at hW1
  simp only [Pi.single_eq_same] at hW1
  have hW2 : z (Pi.single x₀ X + Pi.single (x₀ + Pi.single c.dir 1) Y) - z (Pi.single x₀ X) -
      z (Pi.single (x₀ + Pi.single c.dir 1) Y) = Pi.single (⟨x₀, c.dir⟩ : LatticeLink _ ι)
        (-(I • localLog ℂ A ((expUnit X * (expUnit Y)⁻¹ : Aˣ) : A)) -
          -(I • localLog ℂ A (expUnit X : A)) -
          -(I • localLog ℂ A (((expUnit Y)⁻¹ : Aˣ) : A))) := by
    rw [ez, ez, ez]
    exact hW1
  have hD := congrArg (fun w ↦ fderiv ℂ (stepChartAt (stepNewAverageUnits (A := A)
    contourFamily L) M 0) 0 w c) hW2
  simp only [map_sub, Pi.sub_apply] at hD
  rw [← Hg, ← H1, ← H2, hΦ, stepChartAt_stepNewAverageUnits_zero_eq] at hD
  have hE := (fderiv_stepChart_stepNewAverageUnits_one_single_eq_zero_iff c ⟨x₀, c.dir⟩ hb0 rfl
    _).1 hD.symm
  simp only [Units.val_mul, coe_expUnit, coe_expUnit_inv] at hE
  rw [hρ₁ X hX, hρ₁ (-Y) hY] at hE
  have h' : I • (localLog ℂ A (exp X * exp (-Y)) - (X - Y)) =
      -(-(I • localLog ℂ A (exp X * exp (-Y))) - -(I • X) - -(I • -Y)) := by
    simp only [smul_sub, smul_neg]
    abel
  rw [hE, neg_zero] at h'
  have hl : localLog ℂ A (exp X * exp (-Y)) = X - Y :=
    sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_left Complex.I_ne_zero)
  have hn : ‖exp X * exp (-Y) - 1‖ < ρ₂ := by
    refine (norm_exp_mul_exp_neg_sub_one_le X Y).trans_lt (lt_of_le_of_lt ?_ hXY2)
    have h2' : ‖X‖ + ‖Y‖ ≤ 2 * (‖X‖ + ‖Y‖) := by
      have := add_nonneg (norm_nonneg X) (norm_nonneg Y)
      linarith
    linarith [Real.exp_le_exp.2 h2']
  rw [← hρ₂ _ hn, hl]

open scoped Matrix.Norms.L2Operator in
/-- **THE WITNESS: the chart of one step of (0.4) differs from its linear part on every ball** (at
the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed; CMP 98
(121)–(125) at `V₀ = 1`, extract 1103942283 D l.9–45; CMP 109 (0.4)): for the colour algebra of
the complex `2 × 2` matrices (the `L²` operator norm), `d = 2`, `L = 3`, the torus `(ℤ/9)²` over
`(ℤ/3)²`, the print's contours `contourFamily` and the row `c = ⟨0, 0⟩`, for every `ε > 0` there
is a field `z` with `‖z‖ < ε` at which the flat chart
`Φ = stepChartAt (stepNewAverageUnits contourFamily 3) 3 0` and its linear part `Φ′(0)` differ
at `c`. The field is one of the three fields `-i log 1^g` of
`exp_mul_exp_neg_eq_exp_sub_of_stepChartAt_eq_fderiv` at `x₀ = (1, 2)`, `X = t E₁₂`,
`Y = -t E₂₁`, `t > 0` small, against `exp_smul_mul_exp_smul_ne_exp_smul_add`. DOES NOT SHOW:
which of the three fields; a lower bound of the remainder (of order `‖z‖²`); a background other
than `1`; another dimension, block side or colour algebra; that `C₁′ > 0` is needed in the
bundle. -/
theorem exists_norm_lt_stepChartAt_ne_fderiv {ε : ℝ} (hε : 0 < ε) :
    ∃ z : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ, ‖z‖ < ε ∧
      stepChartAt (stepNewAverageUnits (A := Matrix (Fin 2) (Fin 2) ℂ) contourFamily 3) 3 0 z
          ⟨0, 0⟩ ≠
        fderiv ℂ (stepChartAt (stepNewAverageUnits (A := Matrix (Fin 2) (Fin 2) ℂ)
          contourFamily 3) 3 0) 0 z ⟨0, 0⟩ := by
  obtain ⟨ρ₁, hρ₁0, hρ₁⟩ := Metric.eventually_nhds_iff_ball.1
    (localLog_spec ℂ (Matrix (Fin 2) (Fin 2) ℂ)).2.2.2.1
  obtain ⟨ρ₂, hρ₂0, hρ₂⟩ := Metric.eventually_nhds_iff_ball.1
    (localLog_spec ℂ (Matrix (Fin 2) (Fin 2) ℂ)).2.2.2.2
  obtain ⟨ρ₃, hρ₃0, -, hρ₃⟩ := NormedSpace.exists_norm_localLog_le (Matrix (Fin 2) (Fin 2) ℂ)
  have hlog : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, ‖x‖ < ρ₁ →
      localLog ℂ (Matrix (Fin 2) (Fin 2) ℂ) (exp x) = x :=
    fun x hx ↦ hρ₁ x (by rwa [Metric.mem_ball, dist_zero_right])
  have hexp : ∀ a : Matrix (Fin 2) (Fin 2) ℂ, ‖a - 1‖ < ρ₂ →
      exp (localLog ℂ (Matrix (Fin 2) (Fin 2) ℂ) a) = a :=
    fun a ha ↦ hρ₂ a (by rwa [Metric.mem_ball, dist_eq_norm])
  obtain ⟨x, hx0, hx⟩ := exists_pos_lt_of_continuous (f := fun x ↦ Real.exp (2 * x) - 1)
    (by fun_prop) (by simp)
    (lt_min (lt_min hρ₂0 (half_pos hρ₃0)) (by positivity : 0 < ε * ρ₃ / 2))
  have hx' : Real.exp (2 * x) - 1 < min (min ρ₂ (ρ₃ / 2)) (ε * ρ₃ / 2) := hx
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ‖!![(0 : ℂ), 1; 0, 0]‖ + ‖!![(0 : ℂ), 0; 1, 0]‖ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by
    rw [hm]
    positivity
  have hxρ : 0 < min x (ρ₁ / 2) := lt_min hx0 (half_pos hρ₁0)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min x (ρ₁ / 2) / (m + 1) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact div_pos hxρ (by linarith)
  have hsm : s * m < min x (ρ₁ / 2) := by
    have h1 : s * (m + 1) = min x (ρ₁ / 2) := by
      rw [hs, div_mul_cancel₀ _ (by linarith : m + 1 ≠ 0)]
    nlinarith
  have ht0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hnorm : ‖(s : ℂ) • !![(0 : ℂ), 1; 0, 0]‖ + ‖-((s : ℂ) • !![(0 : ℂ), 0; 1, 0])‖ =
      s * m := by
    rw [norm_neg, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0.le, hm]
    ring
  have hb : ‖(s : ℂ) • !![(0 : ℂ), 1; 0, 0]‖ + ‖-((s : ℂ) • !![(0 : ℂ), 0; 1, 0])‖ < x := by
    rw [hnorm]
    exact hsm.trans_le (min_le_left _ _)
  have hb1 : ‖(s : ℂ) • !![(0 : ℂ), 1; 0, 0]‖ + ‖-((s : ℂ) • !![(0 : ℂ), 0; 1, 0])‖ < ρ₁ := by
    rw [hnorm]
    exact hsm.trans_le ((min_le_right _ _).trans (half_le_self hρ₁0.le))
  have hb2 : Real.exp (2 * (‖(s : ℂ) • !![(0 : ℂ), 1; 0, 0]‖ +
      ‖-((s : ℂ) • !![(0 : ℂ), 0; 1, 0])‖)) - 1 < min (min ρ₂ (ρ₃ / 2)) (ε * ρ₃ / 2) := by
    have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hb.le (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  have h3 : ∀ (y : Fin 2 → ZMod (3 * 3)) (ν : Fin 2), y + Pi.single ν 1 ≠ y := by
    intro y ν h
    have h' := congrFun h ν
    rw [Pi.add_apply, Pi.single_eq_same] at h'
    have h1' : (1 : ZMod (3 * 3)) = 0 := by linear_combination h'
    exact absurd h1' (by decide)
  have h1 : ∀ ν : Fin 2, (![1, 2] : Fin 2 → ZMod (3 * 3)) + Pi.single 0 1 + Pi.single ν 1 ≠
      ![1, 2] := by
    intro ν
    fin_cases ν <;> decide
  have h2 : ∀ ν : Fin 2, (![1, 2] : Fin 2 → ZMod (3 * 3)) + Pi.single ν 1 =
      ![1, 2] + Pi.single 0 1 → ν = 0 := by
    intro ν
    fin_cases ν <;> decide
  have hsing : ∀ (y p : Fin 2 → ZMod (3 * 3)) (a : Matrix (Fin 2) (Fin 2) ℂ),
      ‖(Pi.single y a : (Fin 2 → ZMod (3 * 3)) → Matrix (Fin 2) (Fin 2) ℂ) p‖ ≤ ‖a‖ :=
    fun y p a ↦ norm_pi_single_apply_le y p a
  obtain ⟨z, hz⟩ : ∃ z : ((Fin 2 → ZMod (3 * 3)) → Matrix (Fin 2) (Fin 2) ℂ) →
      LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ,
      z = fun h l ↦ -(I • localLog ℂ (Matrix (Fin 2) (Fin 2) ℂ)
        ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun x ↦ expUnit (h x)) 1 l : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
            Matrix (Fin 2) (Fin 2) ℂ)) := ⟨_, rfl⟩
  have hzn : ∀ h : (Fin 2 → ZMod (3 * 3)) → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ p, ‖h p‖ ≤ ‖(s : ℂ) • !![(0 : ℂ), 1; 0, 0]‖ + ‖-((s : ℂ) • !![(0 : ℂ), 0; 1, 0])‖) →
      ‖z h‖ < ε := by
    intro h hh
    refine (pi_norm_lt_iff hε).2 fun l ↦ ?_
    have hg1 := norm_gaugeTransform_expUnit_one_sub_one_le h hh l
    have hg2 : Real.exp (2 * (‖(s : ℂ) • !![(0 : ℂ), 1; 0, 0]‖ +
        ‖-((s : ℂ) • !![(0 : ℂ), 0; 1, 0])‖)) - 1 < ρ₃ / 2 :=
      hb2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hg3 : Real.exp (2 * (‖(s : ℂ) • !![(0 : ℂ), 1; 0, 0]‖ +
        ‖-((s : ℂ) • !![(0 : ℂ), 0; 1, 0])‖)) - 1 < ε * ρ₃ / 2 :=
      hb2.trans_le (min_le_right _ _)
    simp only [hz, norm_neg, norm_smul, Complex.norm_I, one_mul]
    calc ‖localLog ℂ (Matrix (Fin 2) (Fin 2) ℂ) ((gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (fun x ↦ expUnit (h x)) 1 l :
            (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ)‖
        ≤ 2 / ρ₃ * ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (fun x ↦ expUnit (h x)) 1 l : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
              Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := hρ₃ _ (hg1.trans hg2.le)
      _ < 2 / ρ₃ * (ε * ρ₃ / 2) :=
          mul_lt_mul_of_pos_left (hg1.trans_lt hg3) (by positivity)
      _ = ε := by
          field_simp
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have key := exp_mul_exp_neg_eq_exp_sub_of_stepChartAt_eq_fderiv (L := 3) (M := 3) hlog hexp
    (⟨0, 0⟩ : LatticeLink (Fin 2 → ZMod 3) (Fin 2)) ![1, 2] h3 h1 h2 (by decide) (by decide)
    (by decide) (by decide) (by decide) ((s : ℂ) • !![(0 : ℂ), 1; 0, 0])
    (-((s : ℂ) • !![(0 : ℂ), 0; 1, 0])) hb1
    (hb2.trans_le ((min_le_left _ _).trans (min_le_left _ _))) z (fun h l ↦ by rw [hz])
    (hcon _ (hzn _ fun p ↦ by
      rw [Pi.add_apply]
      exact (norm_add_le _ _).trans (add_le_add (hsing _ _ _) (hsing _ _ _))))
    (hcon _ (hzn _ fun p ↦ (hsing _ _ _).trans (le_add_of_nonneg_right (norm_nonneg _))))
    (hcon _ (hzn _ fun p ↦ (hsing _ _ _).trans (le_add_of_nonneg_left (norm_nonneg _))))
  rw [neg_neg, sub_neg_eq_add, ← smul_add] at key
  exact exp_smul_mul_exp_smul_ne_exp_smul_add ht0 key

end LatticeGauge
