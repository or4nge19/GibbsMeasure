/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAt
public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPair
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartNormaliser
public import GibbsMeasure.Model.LatticeGauge.NewAveragePureGauge
public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSquareZero

/-!
# The chart of (0.4) at a pure gauge is linear; the product formula fails in `M₂(ℂ)`

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, (63), (89), (105), (121)–(125) (extract 1103942283 C l.103, l.259,
l.369; D l.9–45) and CMP 109 (0.4): three steps of the witness of a non-zero remainder of the chart
of one step. (e3a) For a gauge `g = exp h` that is `1` at the centre `y₋` of the block of `c₋` and
on the whole block of `c₊`, the new average of `1^g` at `c` is `exp (L^{-d} ∑_n h(y₋ + n))`, so the
chart at the flat background, at any field `z` with `exp (i z) = 1^g`, is `-i L^{-d} ∑_n h(y₋ + n)`:
LINEAR in `h`. (e3c) The linear part of the chart at `0` (the line sums) does not vanish on the
field `E` carried by one link in the direction of `c` with its site in the block of `c₋` unless
`E = 0`. (e3d) The product formula fails in `M₂(ℂ)`: for the square-zero `X = E₁₂`, `Y = E₂₁` and
every `t ≠ 0`, `exp (t X) exp (t Y) ≠ exp (t (X + Y))`. NOT COMPILED HERE (the last step): with
`g` equal to `exp (t X)` at a site `x₀` and to `exp (-t Y)` at `x₀ + e_μ`, both in the block of
`c₋`, the field `-i log 1^g` is the sum of the fields of the two one-site gauges plus `E_t` on the
link `⟨x₀, μ⟩`, `E_t = -i (log (exp (t X) exp (t Y)) - t (X + Y))`; the chart is additive on these
by (e3a), so a chart equal to its linear part would give `E_t = 0` by (e3c), against (e3d).

* `stepNewAverageUnits_one_gaugeTransform_expUnit` — (e3a), the new average.
* `stepChartAt_zero_stepNewAverageUnits_of_expField_eq` — (e3a), the chart value.
* `fderiv_stepChart_stepNewAverageUnits_one_single_eq_zero_iff` — (e3c), one link.
* `exp_smul_mul_exp_smul_ne_exp_smul_add` — (e3d) in `M₂(ℂ)`.
-/

@[expose] public section

open Complex Finset NormedSpace

namespace LatticeGauge

/-- **The product formula fails in `M₂(ℂ)`** (at the flat background (U₀ = 1), the §F use of CMP
102b; the regular-background form is owed — step (e3d) of the witness): for the square-zero
matrices `X = E₁₂`, `Y = E₂₁` and every `t ≠ 0`, `exp (t X) exp (t Y) ≠ exp (t (X + Y))`. With
`exp (t X) = 1 + t X`, `exp (t Y) = 1 + t Y` and `exp (t P)` commuting with `P = X + Y`, the entry
`(0, 1)` of `P Q = Q P` for `Q = (1 + t X)(1 + t Y)` reads `1 = 1 + t²`. DOES NOT SHOW: the
non-zero remainder of the chart (it is the algebraic input of that step). -/
theorem exp_smul_mul_exp_smul_ne_exp_smul_add {t : ℂ} (ht : t ≠ 0) :
    NormedSpace.exp (t • !![(0 : ℂ), 1; 0, 0]) * NormedSpace.exp (t • !![(0 : ℂ), 0; 1, 0]) ≠
      NormedSpace.exp (t • (!![(0 : ℂ), 1; 0, 0] + !![(0 : ℂ), 0; 1, 0])) := by
  intro h
  have hX : (t • !![(0 : ℂ), 1; 0, 0]) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hY : (t • !![(0 : ℂ), 0; 1, 0]) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hP : Commute (!![(0 : ℂ), 1; 0, 0] + !![(0 : ℂ), 0; 1, 0])
      ((1 + t • !![(0 : ℂ), 1; 0, 0]) * (1 + t • !![(0 : ℂ), 0; 1, 0])) := by
    rw [← NormedSpace.exp_eq_one_add_of_sq_eq_zero hX,
      ← NormedSpace.exp_eq_one_add_of_sq_eq_zero hY, h]
    exact ((Commute.refl _).smul_right t).exp_right
  have h01 := congrFun (congrFun hP.eq 0) 1
  exact ht (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01)

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The new average of a pure gauge `exp h` supported in the block of `c₋`** (at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed; CMP 98 (63),
(89), (105), extract 1103942283 C l.103, l.259, l.369; CMP 109 (0.4) — step (e3a) of the witness):
for every contour choice `F`, every `ρ₁ > 0` on which `log` inverts `exp`, and every `h` on the
fine torus with `h = 0` at the centre `y₋` of the block of `c₋` and on the whole block of `c₊`, and
`‖h(y₋ + n)‖ < ρ₁` on the block of `c₋`, the new average of `1^g`, `g = exp h`, at `c` is
`exp (L^{-d} ∑_{n ∈ blockOffsets L} h(y₋ + n))` (`stepNewAverageUnits_one_gaugeTransform_one`: the
relative contour average of `y₋` is `-L^{-d} ∑_n h(y₋ + n)`, that of `y₊` is `0`, and the block
average is `g(y₋) g(y₊)⁻¹ = 1`). DOES NOT SHOW: a non-zero remainder; that `C₁′ > 0` is needed. -/
theorem stepNewAverageUnits_one_gaugeTransform_expUnit {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) {L M : ℕ} [NeZero L] [NeZero M] {ρ₁ : ℝ}
    (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (NormedSpace.exp x) = x) (hρ₁0 : 0 < ρ₁)
    (h : (ι → ZMod (L * M)) → A) (c : LatticeLink (ι → ZMod M) ι)
    (hc : h (torusBlockCenter L M c.site) = 0)
    (hcR : ∀ n ∈ blockOffsets L,
      h (torusBlockCenter L M (c.target (Pi.single · 1)) + ∑ ν, n ν • Pi.single ν 1) = 0)
    (hs : ∀ n ∈ blockOffsets L,
      ‖h (torusBlockCenter L M c.site + ∑ ν, n ν • Pi.single ν 1)‖ < ρ₁) :
    stepNewAverageUnits F L M 1
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun x ↦ expUnit (h x)) 1) c =
      expUnit (∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        h (torusBlockCenter L M c.site + ∑ ν, n ν • Pi.single ν 1)) := by
  have hlog1 : localLog ℂ A 1 = 0 := by
    have h0 := hρ₁ 0 (by rw [norm_zero]; exact hρ₁0)
    rwa [NormedSpace.exp_zero] at h0
  have hR0 : h (torusBlockCenter L M (c.target (Pi.single · 1))) = 0 := by
    have h0 := hcR 0 zero_mem_blockOffsets
    simpa using h0
  have hsumL : ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      localLog ℂ A ((expUnit (h (torusBlockCenter L M c.site)) *
        (expUnit (h (torusBlockCenter L M c.site + ∑ ν, n ν • Pi.single ν 1)))⁻¹ : Aˣ) : A) =
      -∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        h (torusBlockCenter L M c.site + ∑ ν, n ν • Pi.single ν 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hc, expUnit_zero, one_mul, ← expUnit_neg, coe_expUnit,
      hρ₁ (-h (torusBlockCenter L M c.site + ∑ ν, n ν • Pi.single ν 1))
        (by rw [norm_neg]; exact hs n hn), smul_neg]
  have hsumR : ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      localLog ℂ A ((expUnit (h (torusBlockCenter L M (c.target (Pi.single · 1)))) *
        (expUnit (h (torusBlockCenter L M (c.target (Pi.single · 1)) +
          ∑ ν, n ν • Pi.single ν 1)))⁻¹ : Aˣ) : A) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [hR0, hcR n hn, expUnit_zero, inv_one, mul_one, Units.val_one, hlog1, smul_zero]
  have hmid : expUnit (h (torusBlockCenter L M c.site)) *
      (expUnit (h (torusBlockCenter L M c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * M)))))⁻¹ =
      1 := by
    rw [← torusBlockCenter_add_single c.site c.dir]
    have hR0' : h (torusBlockCenter L M (c.site + Pi.single c.dir 1)) = 0 := hR0
    rw [hc, hR0', expUnit_zero, inv_one, mul_one]
  rw [stepNewAverageUnits_one_gaugeTransform_one hF L M, hsumL, hsumR, hmid, neg_neg,
    expUnit_zero, mul_one, mul_one]

/-- **The chart of one step at the flat background, at a field whose exponential is a pure gauge
`exp h` supported in the block of `c₋`, is linear in `h`** (at the flat background (U₀ = 1), the §F
use of CMP 102b; the regular-background form is owed; CMP 98 (121) at `V₀ = 1`, extract 1103942283
D l.9–45; CMP 109 (0.4) — step (e3a) of the witness): under the premises of
`stepNewAverageUnits_one_gaugeTransform_expUnit`, for every field `z` of the fine torus with
`exp (i z) = 1^g` (`expField z`), `g = exp h`, and `‖L^{-d} ∑_n h(y₋ + n)‖ < ρ₁`, the chart
`stepChartAt (stepNewAverageUnits F L) M 0 z c` is `-i L^{-d} ∑_{n ∈ blockOffsets L} h(y₋ + n)`
(for `h = i t H` it is `t L^{-d} ∑_n H(y₋ + n)`, linear in `t`). DOES NOT SHOW: that such a `z`
exists (it is `-i log` of `1^g` link by link, for `h` small); the value of the linear part at `z`;
a non-zero remainder; that `C₁′ > 0` is needed. -/
theorem stepChartAt_zero_stepNewAverageUnits_of_expField_eq
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {L M : ℕ} [NeZero L]
    [NeZero M] {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (NormedSpace.exp x) = x)
    (hρ₁0 : 0 < ρ₁) (h : (ι → ZMod (L * M)) → A) (c : LatticeLink (ι → ZMod M) ι)
    (hc : h (torusBlockCenter L M c.site) = 0)
    (hcR : ∀ n ∈ blockOffsets L,
      h (torusBlockCenter L M (c.target (Pi.single · 1)) + ∑ ν, n ν • Pi.single ν 1) = 0)
    (hs : ∀ n ∈ blockOffsets L,
      ‖h (torusBlockCenter L M c.site + ∑ ν, n ν • Pi.single ν 1)‖ < ρ₁)
    (z : LatticeLink (ι → ZMod (L * M)) ι → A)
    (hz : expField z = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (fun x ↦ expUnit (h x)) 1)
    (hS : ‖∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      h (torusBlockCenter L M c.site + ∑ ν, n ν • Pi.single ν 1)‖ < ρ₁) :
    stepChartAt (stepNewAverageUnits F L) M 0 z c =
      -(I • ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        h (torusBlockCenter L M c.site + ∑ ν, n ν • Pi.single ν 1)) := by
  rw [stepChartAt, expField_zero, mul_one, stepNewAverageUnits_one_one F L M, inv_one, mul_one,
    hz, stepNewAverageUnits_one_gaugeTransform_expUnit hF hρ₁ hρ₁0 h c hc hcR hs, coe_expUnit,
    hρ₁ _ hS]


/-- **The linear part of the flat chart of one step of (0.4) does not vanish on one link of the
lines of the block** (at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed; CMP 98 (122), (124)–(125) at `V₀ = 1` through
`fderiv_stepChart_stepNewAverageUnits_one` — step (e3c) of the witness): for a link `l` in the
direction of `c` whose site lies in the block of `c₋` and every `E : A`, the linear part at `0`
applied to the field equal to `E` on `l` and `0` elsewhere is `L^{-d} n E`, `n ≥ 1` the number of
`(x, s)` with `x` in the block, `s < L` and `⟨x + s e_μ, μ⟩ = l`; it vanishes iff `E = 0`. DOES NOT
SHOW: the value of `n` (it is `p + 1`, `p` the position of `l₋` along `μ` in the block, by hand); a
non-zero remainder. -/
theorem fderiv_stepChart_stepNewAverageUnits_one_single_eq_zero_iff {L M : ℕ} [NeZero L]
    [NeZero M] (c : LatticeLink (ι → ZMod M) ι) (l : LatticeLink (ι → ZMod (L * M)) ι)
    (hl : torusBlockIndex L M l.site = c.site) (hdir : l.dir = c.dir) (E : A) :
    fderiv ℂ (fun (w : LatticeLink (ι → ZMod (L * M)) ι → A) (c' : LatticeLink (ι → ZMod M) ι) ↦
        -(I • localLog ℂ A (stepNewAverageUnits contourFamily L M 1 (expField w) c' : A))) 0
        (Pi.single l E) c = 0 ↔ E = 0 := by
  rw [fderiv_stepChart_stepNewAverageUnits_one]
  have hite : ∀ (P : Prop) [Decidable P],
      (if P then E else 0) = (if P then (1 : ℂ) else 0) • E := by
    intro P _
    split_ifs <;> simp
  have hpos : ∀ (s : Finset (ι → ZMod (L * M))) (P : (ι → ZMod (L * M)) → ℕ → Prop)
      [∀ x t, Decidable (P x t)], (∃ x ∈ s, ∃ t ∈ range L, P x t) →
      (∑ x ∈ s, ∑ t ∈ range L, if P x t then (1 : ℂ) else 0) ≠ 0 := by
    intro s P _ ⟨x₀, hx₀, t₀, ht₀, hP₀⟩
    have hcast : (∑ x ∈ s, ∑ t ∈ range L, if P x t then (1 : ℂ) else 0) =
        ((∑ x ∈ s, ∑ t ∈ range L, if P x t then 1 else 0 : ℕ) : ℂ) := by
      norm_cast
    rw [hcast, Nat.cast_ne_zero]
    have h1 : 1 ≤ ∑ t ∈ range L, (if P x₀ t then 1 else 0) :=
      le_trans (by simp [hP₀]) (Finset.single_le_sum (f := fun t ↦ if P x₀ t then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) ht₀)
    have h2 : 1 ≤ ∑ x ∈ s, ∑ t ∈ range L, (if P x t then 1 else 0) :=
      h1.trans (Finset.single_le_sum (f := fun x ↦ ∑ t ∈ range L, if P x t then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) hx₀)
    omega
  have hP : (⟨l.site + (0 : ℕ) • Pi.single c.dir 1, c.dir⟩ : LatticeLink (ι → ZMod (L * M)) ι) =
      l := by
    rw [zero_nsmul, add_zero, ← hdir]
  have hL0 : ((L : ℂ) ^ Fintype.card ι)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)))
  simp only [Pi.single_apply, hite, ← Finset.sum_smul, smul_smul, smul_eq_zero]
  constructor
  · rintro (h | h)
    · refine absurd h (mul_ne_zero hL0 (hpos _ _ ?_))
      exact ⟨l.site, mem_filter.2 ⟨mem_univ _, hl⟩, 0, mem_range.2 (NeZero.pos L), hP⟩
    · exact h
  · exact Or.inr
end LatticeGauge
