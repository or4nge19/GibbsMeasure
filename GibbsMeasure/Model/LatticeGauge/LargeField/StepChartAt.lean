/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepAtBackground

/-!
# The one-step hypotheses at a link-small background (D3)

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, first paragraph, (109), (121)–(123), (139)–(140): the first
object of the background tier (the one-step hypotheses at backgrounds `exp (i Y)` with `Y` small
in the links; the docstrings of the two definitions are their certified labels). Its witness at the
step of
CMP 109 (0.4) is `isStepChartAt_stepNewAverageUnits` (`StepChartAtNewAverage`).

* `stepChartAt S M Y z c` — the logarithmic chart of a two-argument step at `exp (i Y)` (121).
* `IsStepChartAt L M₀ S r B r₀ C₁′` — the one-step hypotheses of CMP 98 Propositions 3–5 at
  link-small backgrounds.
* `stepChartAt_zero_of_apply_one`, `IsStepChartAt.stepChartAt_zero` — the restriction at `Y = 0`:
  the chart is the flat chart `stepChart (fun M ↦ S M 1)`.

## Main definitions

* `stepChartAt`
* `IsStepChartAt`
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
/-- **The logarithmic chart of a two-argument step at the background `exp (i Y)`** (CMP 98 (121):
the function `Q(V₀, A, c) = (1/i) log (V̄₁)_c` with `V₀ = exp (i Y)`, `V₁ = exp (i z)`):
`-i log (S M V₀ (exp (i z) V₀) c · (S M V₀ V₀ c)⁻¹)` (notation only). For the absolute step of the
carrier, `S(V₀, V)_c = n(c₋)⁻¹ M(V)_c n(c₊)` (`stepNewAverageUnits`), the quotient is the print's
`V̄₁` of (120) (by hand: `R̃_{0,c}` is the conjugation by `M(V₀)_c`); for a general two-argument
`S` it is a READING. Total through `localLog`: where `log` does not invert `exp` the value is
junk, read only under the field `exp_localLog` of `IsStepChartAt`. At `Y = 0` and `S M 1 1 = 1`
it is `stepChart (fun M ↦ S M 1)`. -/
noncomputable def stepChartAt {L : ℕ}
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (M : ℕ) (Y z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) : A :=
  -(I • localLog ℂ A ((S M (expField Y) (expField z * expField Y) c *
    (S M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A))

/-- **The one-step hypotheses of CMP 98 Propositions 3–5 at a LINK-SMALL background** (§D, first
paragraph, (109), (121)–(123), (139)–(140); rulings 8 and 21). AT LINK-SMALL BACKGROUNDS ONLY:
`V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the
plaquette bound (109); the regular-background form is owed (T2′ per row). A hypothesis class on a
variable two-argument step, a READING: no field is a conclusion about a fixed step. Fields:
`flat` — the restriction to `V₀ = 1` is `IsStepChart` (the flat tier, the §F use of CMP 102b);
(s1) at every such background the chart `stepChartAt S M Y` is holomorphic and bounded by `B` on
the ball of radius `r` ((121)–(123), by Cauchy); (s1′) `log` is a right inverse of `exp` at its
values (a READING of (120)–(121)); `norm_fderiv_le` — the linear part is bounded by the line sums
of the norms plus `C₁′ α Q″|w|`, `Q″` of (140), whenever every plaquette of `exp (i Y)` with all
corners in the double block of `c` is within `α` of `1`: (139)–(140) in SUMMED form (the print's
two inequalities for `Q_{V₀}` and `Q″(V₀)` are not separate fields, and the formulas (124), (125)
of the linear part at a background are not fields); `C₁′` stands for the print's `C₁′ L³` (the
factor `L` of (122) and `L²` of (139)); (s3) `S M V₀ V c` reads `V₀` and `V` only on the double
block of `c`. NOT IN THE BUNDLE: the linear part at a background as a formula; analyticity in the
background (CMP 98 §E); any background that is not link-small. The numbers `r`, `B`, `r₀`, `C₁′`
are parameters (at the witness they depend on the algebra: a READING of "depend on d and L
only"). The bundle alone is also satisfied by the background-blind step `S(V₀, V) = S₀(V · V₀⁻¹)`
with `C₁′ = 0` (by hand, reviews RV107 and RV122; not compiled): it does not by itself tie `S` to
the print's step; the witness `isStepChartAt_stepNewAverageUnits` (the step of CMP 109 (0.4),
constants before the torus) does. NOT WITNESSED: that `C₁′ > 0` is needed at (0.4) (for a
commutative algebra the pair chart does not depend on the background). THE GAUGE STEP IS EXERCISED
at pure-gauge backgrounds along one Hermitian direction, `Y_l = (θ(l₋) − θ(l₊)) H` with `‖Y‖ ≤ r₀`
(`exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_pureGauge`: plaquettes
equal to 1, links not zero where `θ` jumps and `H ≠ 0`, the bound without remainder — the compiled
(139) at `α = 0`; that the chart at such a background differs from the flat chart for a non-central
`H` is by hand, not compiled); NOT WITNESSED: a background whose plaquettes are small and not 1
while its links are larger (the remainder term `C₁′ α Q″|w|` at `0 < α < 8 ‖Y‖`). -/
structure IsStepChartAt (L M₀ : ℕ) [NeZero L]
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (r B r₀ C₁' : ℝ) : Prop where
  /-- The restriction to the flat background (98/D (121)–(125) at `V₀ = 1`). -/
  flat : IsStepChart L M₀ (fun M ↦ S M 1) r B
  /-- The background radius is positive. -/
  pos_r₀ : 0 < r₀
  /-- (s1) at the background: holomorphic on the ball (98/D (121)–(122), Proposition 3 at
  `V₀`). -/
  analyticOnNhd : ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ Y : LatticeLink (ι → ZMod (L * M)) ι → A,
    fieldStar Y = Y → ‖Y‖ ≤ r₀ → AnalyticOnNhd ℂ (stepChartAt S M Y) (ball 0 r)
  /-- (s1) at the background: bounded on the ball (gives (123) by Cauchy). -/
  norm_le : ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ Y : LatticeLink (ι → ZMod (L * M)) ι → A,
    fieldStar Y = Y → ‖Y‖ ≤ r₀ → ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
      ‖stepChartAt S M Y z‖ ≤ B
  /-- (s1′) at the background: `log` is a right inverse of `exp` at the values (a READING of
  (120)–(121)). -/
  exp_localLog : ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ Y : LatticeLink (ι → ZMod (L * M)) ι → A,
    fieldStar Y = Y → ‖Y‖ ≤ r₀ → ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
      ∀ c : LatticeLink (ι → ZMod M) ι,
      NormedSpace.exp (localLog ℂ A ((S M (expField Y) (expField z * expField Y) c *
        (S M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A)) =
        ((S M (expField Y) (expField z * expField Y) c * (S M (expField Y) (expField Y) c)⁻¹ :
          Aˣ) : A)
  /-- (139)–(140) in SUMMED form: the linear part at the background is the line sums of the norms
  plus `C₁′ α` times the double-block average of the norms, `α` a bound of the plaquettes of the
  background with all corners in the double block of `c` (98/D (124), (139)); `C₁′` stands for
  the print's `C₁′ L³` (the factor `L` of (122) and `L²` of (139)). -/
  norm_fderiv_le : ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ Y : LatticeLink (ι → ZMod (L * M)) ι → A,
    fieldStar Y = Y → ‖Y‖ ≤ r₀ → ∀ (c : LatticeLink (ι → ZMod M) ι) (α : ℝ), 0 ≤ α →
    (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField Y) p : Aˣ) : A) - 1‖ ≤ α) →
    ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A,
      ‖fderiv ℂ (stepChartAt S M Y) 0 w c‖ ≤
        ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
        C₁' * α * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖)
  /-- (s3) in both arguments (98/D first paragraph: "involves only the gauge fields `U_{1,b}`,
  `U_{0,b}` at bonds `b ⊂ B^k(c₋) ∪ B^k(c₊)`"). -/
  congr : ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ (V₀ V₀' V V' : LatticeLink (ι → ZMod (L * M)) ι → Aˣ)
    (c : LatticeLink (ι → ZMod M) ι),
    (∀ l ∈ LargeField.doubleBlockLinks L M c, V₀ l = V₀' l ∧ V l = V' l) →
      S M V₀ V c = S M V₀' V' c

omit [Fintype ι] [LinearOrder ι] in
/-- **The chart at the background `0` is the flat chart** (AT LINK-SMALL BACKGROUNDS ONLY: the
background `Y = 0` of the tier, where the print's (121) at `V₀ = 1` is CMP 98 (121)–(122) at the
flat background): if `S M 1 1 = 1`, then `stepChartAt S M 0 = stepChart (fun M ↦ S M 1) M`. -/
theorem stepChartAt_zero_of_apply_one {L : ℕ}
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (M : ℕ) (h : S M 1 1 = 1) : stepChartAt S M 0 = stepChart (fun M ↦ S M 1) M := by
  funext z c
  simp only [stepChartAt, stepChart, expField_zero, mul_one, h, Pi.one_apply, inv_one]

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L]
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
    (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B r₀ C₁' : ℝ}

/-- **The restriction lemma at `Y = 0`** (AT LINK-SMALL BACKGROUNDS ONLY; (121) at `V₀ = 1`): for
a step with the bundle, `flat.map_zero` and `flat.exp_localLog` at `z = 0` give `S M 1 1 = 1`
(`IsStepChart.apply_one`), so on every torus `M ≥ M₀` the chart at the background `0` is the
chart `stepChart (fun M ↦ S M 1) M` of the flat bundle `flat`. -/
theorem stepChartAt_zero (hS : IsStepChartAt L M₀ S r B r₀ C₁') {M : ℕ} [NeZero M]
    (hM : M₀ ≤ M) : stepChartAt S M 0 = stepChart (fun M ↦ S M 1) M :=
  stepChartAt_zero_of_apply_one S M (hS.flat.apply_one hM)

end IsStepChartAt

end LatticeGauge
