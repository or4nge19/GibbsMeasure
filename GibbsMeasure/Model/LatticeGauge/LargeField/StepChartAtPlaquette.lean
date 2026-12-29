/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteBackground
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverage

/-!
# The one-step hypotheses at a background with the plaquette bound (109)

AT A BACKGROUND WITH THE PLAQUETTE BOUND (109) ON THE DOUBLE BLOCK: the print's backgrounds of
CMP 98 Propositions 3–5 (T. Bałaban, CMP 98 (1985) 17, (109) PDF p. 34; (121)–(123) and
Proposition 3, PDF p. 36; (139)–(140), PDF p. 39) — unitary configurations `V₀` whose plaquettes
with all corners in `B(c₋) ∪ B(c₊)` are within `α₀` of `1`; no logarithm of the background and no
smallness of its links. On the print's route to Proposition 5 these are the hypotheses at the
ROOT averages `Ū₀ʲ` (single bar), which Proposition 2 supplies (PDF p. 37); the proof (139)–(155)
consumes them level by level, the statement is (156)–(157). This file is one step of that route.

READING of (109): the print states `|V₀(∂p) − 1| < α₀` for every plaquette `p ⊂ Ω′` (CMP 98 (109),
PDF p. 34). Here each field is asked under the bound, with `≤`, only on the plaquettes with all
corners in `B(c₋) ∪ B(c₊)` for the coarse link `c` at hand: more is asked of the step than the
print's sentence, on the strength of the first sentence of §D (the average at `c` involves only the
bonds of `B(c₋) ∪ B(c₊)`), and the instance proves it. THE LETTERS: `α₀` here is the print's
threshold `c₃` of Proposition 3 ('for α₀, α₁ ≤ c₃', PDF p. 36) and `r` its threshold for `α₁`; the
`α ≤ α₀` of `norm_fderiv_le` is the print's `α₀` of (109), the plaquette bound of the background
itself (as (139) is used at the levels, PDF pp. 37, 40); `B` has no printed letter (it stands for
(122)–(123) with (126), by Cauchy). A background-blind step `S(V₀, V) = S₀(V V₀⁻¹)` built on a step
with `IsStepChart` satisfies the bundle with `C₁′ = 0`, its chart at every background being the flat
chart (by hand): the consequences of the bundle are statements about the carrier's step only through
the instance.

The chart is the print's (121), `Q(V₀, z, c) = -i log (V̿₁)_c` with `V₁ = e^{iz}`, written inline:
`-i localLog (S(V₀, e^{iz} V₀)_c S(V₀, V₀)_c⁻¹)` with `V₀` read as units.

* `IsStepChartAtPlaquette L M₀ S r B α₀ C₁′` — the one-step hypotheses at such backgrounds, on a
  variable two-argument step `S` (a definition).
* `exists_stepNewAverageUnits_mul_inv_eq_conj_of_plaquette_le` — the units form of the transport
  of `exists_stepNewAverageUnits_pairChart_eq_conj_of_plaquette_le`: the quotient
  `S(V₀, e^{iz} V₀)_c S(V₀, V₀)_c⁻¹` is conjugate to the quotient at a link-small background.
* `exists_analyticAt_stepNewAverageUnits_pairChart_of_plaquette_le`,
  `exists_norm_le_stepNewAverageUnits_pairChart_of_plaquette_le`,
  `exists_exp_localLog_stepNewAverageUnits_of_plaquette_le` — the chart at such a background is
  holomorphic and bounded on a ball, and `log` inverts `exp` at its values (the transported
  analyticity).
* `isStepChartAtPlaquette_stepNewAverageUnits` — the instance at the carrier's step (the root
  average CMP 109 (0.4) with the mean over its contour family), constants before the threshold.

## Main definitions

* `IsStepChartAtPlaquette`
-/

@[expose] public section

open Complex Metric NormedSpace
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The one-step hypotheses of CMP 98 Propositions 3–5 at a background with the plaquette bound
(109)** (§D, first paragraph; (109), PDF p. 34; (121)–(123) and Proposition 3, PDF p. 36;
(139)–(140), PDF p. 39).

READING of (109): the print states `|V₀(∂p) − 1| < α₀` for every plaquette `p ⊂ Ω′` (CMP 98 (109),
PDF p. 34). Here each field is asked under the bound, with `≤`, only on the plaquettes with all
corners in `B(c₋) ∪ B(c₊)` for the coarse link `c` at hand: more is asked of the step than the
print's sentence, on the strength of the first sentence of §D (the average at `c` involves only the
bonds of `B(c₋) ∪ B(c₊)`), and the instance proves it. THE LETTERS: `α₀` here is the print's
threshold `c₃` of Proposition 3 ('for α₀, α₁ ≤ c₃', PDF p. 36) and `r` its threshold for `α₁`; the
`α ≤ α₀` of `norm_fderiv_le` is the print's `α₀` of (109), the plaquette bound of the background
itself (as (139) is used at the levels, PDF pp. 37, 40); `B` has no printed letter (it stands for
(122)–(123) with (126), by Cauchy). A background-blind step `S(V₀, V) = S₀(V V₀⁻¹)` built on a step
with `IsStepChart` satisfies the bundle with `C₁′ = 0`, its chart at every background being the flat
chart (by hand): the consequences of the bundle are statements about the carrier's step only through
the instance.

The print's backgrounds: unitary configurations `V₀` whose plaquettes with all corners in `B(c₋) ∪
B(c₊)` are within `α₀` of `1` — no logarithm of the background, no smallness of its links. A
hypothesis class on a variable two-argument step, a READING: no field is a conclusion about a fixed
step. The chart is (121), `Q(V₀, z, c)` = `-i log (S(V₀, e^{iz} V₀)_c S(V₀, V₀)_c⁻¹)` with `V₀` read
as units, written inline (for `V₀ = exp (i Y)` it is `stepChartAt S M Y z c`). Fields: `flat` — the
restriction to `V₀ = 1` is `IsStepChart` (the flat tier); (s1) at every such background and coarse
link `c` the map `z ↦ Q(V₀, z, c)` is holomorphic and bounded by `B` on the ball of radius `r`
(Proposition 3; (123) by Cauchy); (s1′) `log` is a right inverse of `exp` at the values (a READING
of (120)–(121)); `norm_fderiv_le` — (139)–(140) in SUMMED form at a background whose plaquettes on
the double block are within `α ≤ α₀` of `1`: the line sums of the norms plus `C₁′ α` times the
double-block average (the print's two inequalities are not separate fields; `C₁′` stands for `C₁′
L³` with the `C₁′` of (139), the factor `L` of (122) and `L²` of (139); (144) writes that letter
without the `L²`); (s3) `S M V₀ V c` reads `V₀` and `V` only on the double block of `c`. (148) is
NOT a field: it follows from (s1) and (s3) by Cauchy. NOT IN THE BUNDLE: the linear part at a
background as a formula ((124), (125)); analyticity in the background (Sect. E). The numbers `r`,
`B`, `α₀`, `C₁′` are parameters (at the instance they depend on `d`, `L` and the algebra: a READING
of "depend on d and L only"). The bundle alone is also satisfied by background-blind steps (by hand,
as for `IsStepChartAt`); the instance `isStepChartAtPlaquette_stepNewAverageUnits` ties it to the
carrier's step. NOT WITNESSED: a background with non-zero curvature that is not link-small. -/
structure IsStepChartAtPlaquette (L M₀ : ℕ) [NeZero L]
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (r B α₀ C₁' : ℝ) : Prop where
  /-- The restriction to the flat background (CMP 98 (121)–(125) at `V₀ = 1`). -/
  flat : IsStepChart L M₀ (fun M ↦ S M 1) r B
  /-- The plaquette threshold is positive. -/
  pos_α₀ : 0 < α₀
  /-- (s1) at the background: holomorphic on the ball (CMP 98 (121)–(122), Proposition 3 at
  `V₀` with (109) on the double block). -/
  analyticOnNhd : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
    ∀ (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι),
    (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α₀) →
    AnalyticOnNhd ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
      -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) (ball 0 r)
  /-- (s1) at the background: bounded on the ball (gives (123) by Cauchy). -/
  norm_le : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
    ∀ (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι),
    (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α₀) →
    ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
      ‖-(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))‖ ≤ B
  /-- (s1′) at the background: `log` is a right inverse of `exp` at the values (a READING of
  (120)–(121)). -/
  exp_localLog : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
    ∀ (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι),
    (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α₀) →
    ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
      exp (localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)) =
        ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)
  /-- (139)–(140) in SUMMED form at a background with (109) on the double block: the linear part
  is the line sums of the norms plus `C₁′ α` times the double-block average of the norms
  (CMP 98 (124), (139), PDF p. 39); `C₁′` stands for `C₁′ L³` with the `C₁′` of (139). -/
  norm_fderiv_le : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
    ∀ (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
      (α : ℝ), 0 ≤ α → α ≤ α₀ →
    (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
    ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A,
      ‖fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
          -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀)
            (expField z * (Unitary.toUnits ∘ V₀)) c *
            (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 w‖ ≤
        ((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ∑ x ∈ Finset.univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
              ∑ t ∈ Finset.range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
          C₁' * α * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖)
  /-- (s3) in both arguments (CMP 98 §D, first paragraph). -/
  congr : ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ (V₀ V₀' V V' : LatticeLink (ι → ZMod (L * M)) ι → Aˣ)
    (c : LatticeLink (ι → ZMod M) ι),
    (∀ l ∈ LargeField.doubleBlockLinks L M c, V₀ l = V₀' l ∧ V l = V' l) →
      S M V₀ V c = S M V₀' V' c

variable (A) in
/-- **The quotient of one step at a background with the plaquette bound (109) is conjugate to the
quotient at a link-small background** (CMP 98 §D: (109), PDF p. 34; (120)–(121), PDF p. 36; the
covariance of the step and its locality, §D first paragraph; the comb gauge of the double block,
a device inside ONE step). The units form of
`exists_stepNewAverageUnits_pairChart_eq_conj_of_plaquette_le`, with the same hypotheses. WEAKER
THAN THE PRINT, said first: `α` small through `(π / 2) (d - 1) (2 L - 1) α ≤ r₀`, `r₀` depending
on `d`, `L` and the algebra; the step is the carrier's reading of the new average (the root
average CMP 109 (0.4) with the mean over its contour family, where CMP 98 has (15) and one contour
per block point). There are a gauge `h` and a Hermitian field `Y` with
`‖Y‖ ≤ (π / 2) (d - 1) (2 L - 1) α` and `e^{iY} = V₀^h` on the double block such that for every
field `z` with `‖z‖ < r₀`
`S(V₀, e^{iz} V₀)_c S(V₀, V₀)_c⁻¹ = h(c₋′)⁻¹ S(e^{iY}, e^{i z^h} e^{iY})_c S(e^{iY}, e^{iY})_c⁻¹
h(c₋′)`, `c₋′` the centre of the block of `c₋`, `z^h(l) = h(l₋) z(l) h(l₋)⁻¹`. Proof: the comb
gauge of the double block, the units covariance `stepNewAverageUnits_gaugeTransform` of the step in
both arguments at the link-small side, then the locality of the step. -/
theorem exists_stepNewAverageUnits_mul_inv_eq_conj_of_plaquette_le (L : ℕ) [NeZero L] :
    ∃ r₀ > 0, ∀ (M : ℕ) [NeZero M], 4 ≤ M → ∀ (c : LatticeLink (ι → ZMod M) ι)
      (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (α : ℝ), 0 ≤ α →
      π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ≤ r₀ →
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
          torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
      ∃ (h : (ι → ZMod (L * M)) → unitary A) (Y : LatticeLink (ι → ZMod (L * M)) ι → A),
        fieldStar Y = Y ∧ ‖Y‖ ≤ π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ∧
        (∀ l ∈ LargeField.doubleBlockLinks L M c, exp (I • Y l) =
          ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V₀ l :
            unitary A) : A)) ∧
        ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r₀,
          ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (expField z * (Unitary.toUnits ∘ V₀)) c *
            (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A) =
          ((star (h (torusBlockCenter L M c.site)) : unitary A) : A) *
            ((stepNewAverageUnits contourFamily L M (expField Y)
                (expField (fun l ↦ (h l.site : A) * z l * ((star (h l.site) : unitary A) : A)) *
                  expField Y) c *
              (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A) *
            (h (torusBlockCenter L M c.site) : A) := by
  obtain ⟨ρc, hρc, _C, -, hconj⟩ := exists_localLog_conj A
  obtain ⟨ρL, hρL, -, hlogL⟩ := exists_ball_localLog A
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min ρc ρL := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ lt_min hρc hρL
  have hρc' : ρ ≤ ρc := hρ ▸ min_le_left _ _
  have hρL' : ρ ≤ ρL := hρ ▸ min_le_right _ _
  have hlog : ∀ a : A, ‖a - 1‖ < ρ → ‖localLog ℂ A a‖ ≤ 2 / ρ * ‖a - 1‖ := fun a ha ↦
    ((hlogL a (ha.trans_le hρL')).2).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) hρ0 hρL') (norm_nonneg _))
  have hcov : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A) :=
    fun a ha u hu ↦ (hconj a (ha.trans_le hρc')).2.2 u (hu.trans_le hρc')
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 2 * (Fintype.card ι + 1) * L + 2 * (Fintype.card ι * L) + L :=
    ⟨_, rfl⟩
  obtain ⟨r₁, hr₁, hfr₁⟩ := exists_pos_lt_of_continuous
    (f := fun s : ℝ ↦ Real.exp (2 / ρ * ((1 + (Real.exp s * Real.exp s - 1)) ^ D - 1)) ^ 4 *
      (1 + ((1 + (Real.exp s * Real.exp s - 1)) ^ D - 1)) ^ 2 - 1)
    (by fun_prop) (by simp) (half_pos hρ0)
  refine ⟨min r₁ 1, lt_min hr₁ one_pos, fun M _ hM4 c V₀ α hα hsmall hplaq ↦ ?_⟩
  classical
  obtain ⟨ρα, hρα⟩ : ∃ ρα : ℝ, ρα = π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) :=
    ⟨_, rfl⟩
  have hKα : 0 ≤ (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) * α :=
    mul_nonneg (Nat.cast_nonneg _) hα
  have hρα0 : 0 ≤ ρα := by
    rw [hρα]
    exact mul_nonneg (by positivity) hKα
  have hρα1 : ρα ≤ min r₁ 1 := hρα ▸ hsmall
  have h2 : (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) * α < 2 := by
    have h1 : π / 2 * ((((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) * α) ≤ 1 :=
      hsmall.trans (min_le_right _ _)
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.2 Real.pi_gt_three.le) hKα]
  have ho : (Finset.univ : Finset ι).toList.Nodup := Finset.nodup_toList _
  have ho' : ∀ μ, μ ∈ (Finset.univ : Finset ι).toList :=
    fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)
  have hc := fun (b : LatticeLink (ι → ZMod (L * M)) ι)
      (hb : b ∈ LargeField.doubleBlockLinks L M c) ↦
    exp_argSelfAdjoint_gaugeTransform_combGauge_of_mem_doubleBlockLinks hM4 ho ho' V₀ c hα hplaq
      h2 hb
  generalize combGauge (Finset.univ : Finset ι).toList
    (ZMod.torusCast (L * M) fun κ ↦ (L : ℤ) * (c.site κ).val) V₀ = h at hc
  obtain ⟨Y, hY⟩ : ∃ Y : LatticeLink (ι → ZMod (L * M)) ι → A, ∀ l, Y l =
      if l ∈ LargeField.doubleBlockLinks L M c then
        (Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) h V₀ l) : A) else 0 :=
    ⟨fun l ↦ if l ∈ LargeField.doubleBlockLinks L M c then
      (Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) h V₀ l) : A) else 0, fun l ↦ rfl⟩
  have hYn : ‖Y‖ ≤ ρα := (pi_norm_le_iff_of_nonneg hρα0).2 fun l ↦ by
    by_cases hl : l ∈ LargeField.doubleBlockLinks L M c
    · rw [hY l, ite_eq_left hl, hρα]
      exact (hc l hl).2
    · rw [hY l, ite_eq_right hl, norm_zero]
      exact hρα0
  have hYs : fieldStar Y = Y := funext fun l ↦ by
    rw [fieldStar_apply, hY l]
    split_ifs
    · exact selfAdjoint.mem_iff.1 (Unitary.argSelfAdjoint _).2
    · exact star_zero A
  have hYdb : ∀ l ∈ LargeField.doubleBlockLinks L M c, exp (I • Y l) =
      ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V₀ l :
        unitary A) : A) :=
    fun l hl ↦ by
      rw [hY l, ite_eq_left hl]
      exact (hc l hl).1
  refine ⟨h, Y, hYs, hρα ▸ hYn, hYdb, fun z hz ↦ ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : (ι → ZMod (L * M)) → Aˣ, u = fun x ↦ (Unitary.toUnits (h x))⁻¹ :=
    ⟨_, rfl⟩
  have hu1 : ∀ V : unitary A, ‖(V : A)‖ ≤ 1 := fun V ↦ by
    by_cases hA : Nontrivial A
    · exact (CStarRing.norm_coe_unitary V).le
    · have hs : Subsingleton A := not_nontrivial_iff_subsingleton.1 hA
      rw [Subsingleton.elim (V : A) 0, norm_zero]
      exact zero_le_one
  have hucoe : ∀ x, (u x : A) = ((star (h x) : unitary A) : A) := fun x ↦ by
    rw [hu, Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv]
  have hucoe' : ∀ x, (((u x)⁻¹ : Aˣ) : A) = (h x : A) := fun x ↦ by
    rw [hu, inv_inv, Unitary.val_toUnits_apply]
  have huu : ∀ x, ‖(u x : A)‖ * ‖(((u x)⁻¹ : Aˣ) : A)‖ ≤ 1 := fun x ↦ by
    rw [hucoe, hucoe']
    exact (mul_le_mul (hu1 _) (hu1 _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  obtain ⟨Tz, hTz⟩ : ∃ Tz : LatticeLink (ι → ZMod (L * M)) ι → A,
      Tz = fun l ↦ (h l.site : A) * z l * ((star (h l.site) : unitary A) : A) := ⟨_, rfl⟩
  have hnTz : ∀ l, ‖Tz l‖ = ‖z l‖ := fun l ↦ by
    rw [hTz, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hr1 : min r₁ 1 ≤ r₁ := min_le_left _ _
  have hY' : ∀ l, ‖Y l‖ ≤ r₁ := fun l ↦ ((norm_le_pi_norm Y l).trans hYn).trans (hρα1.trans hr1)
  have hz' : ∀ l, ‖Tz l‖ ≤ r₁ := fun l ↦ by
    rw [hnTz l]
    exact ((norm_le_pi_norm z l).trans (mem_ball_zero_iff.1 hz).le).trans hr1
  have hδ : 0 ≤ Real.exp r₁ * Real.exp r₁ - 1 := by
    have h1 : 1 ≤ Real.exp r₁ := Real.one_le_exp hr₁.le
    nlinarith
  have hlinks := norm_coe_expField_pair_sub_one_le hY' hz'
  obtain ⟨hl1, hl0, hrel, -⟩ := stepNewAverageUnits_estimates_of_links contourFamily L M
    isContourChoice_contourFamily
    (fun _ hn _ hΓ ↦ length_le_of_mem_contourFamily_blockOffsets hn hΓ) hρ0 hlog hδ
    (fun l ↦ (hlinks l).1) (fun l ↦ (hlinks l).2) (by rw [← hD]; exact hfr₁) c
  have hzu : (fun l ↦ (u l.site : A) * Tz l * (((u l.site)⁻¹ : Aˣ) : A)) = z := funext fun l ↦ by
    rw [hucoe, hucoe', hTz, Unitary.coe_star]
    have e1 : star (h l.site : A) * (h l.site : A) = 1 := Unitary.star_mul_self_of_mem (h l.site).2
    have e2 : (h l.site : A) * star (h l.site : A) = 1 := Unitary.mul_star_self_of_mem (h l.site).2
    calc star (h l.site : A) * ((h l.site : A) * z l * star (h l.site : A)) * (h l.site : A) =
        (star (h l.site : A) * (h l.site : A)) * z l * (star (h l.site : A) * (h l.site : A)) := by
          simp only [mul_assoc]
      _ = z l := by rw [e1, one_mul, mul_one]
  have hWV : ∀ l ∈ LargeField.doubleBlockLinks L M c,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u (expField Y) l =
        (Unitary.toUnits ∘ V₀) l := fun l hl ↦ by
    have he : expField Y l = Unitary.toUnits (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) h V₀ l) := by
      refine Units.ext ?_
      rw [Unitary.val_toUnits_apply, coe_expField, hY l, ite_eq_left hl]
      exact (hc l hl).1
    rw [gaugeTransform_apply, he, gaugeTransform_apply, map_mul, map_mul, map_inv, hu,
      Function.comp_apply]
    group
  have hlt : ∀ (x : ι → ZMod (L * M)) {a : A}, ‖a - 1‖ < ρ →
      ‖(u x : A)‖ * ‖(((u x)⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ :=
    fun x a ha ↦ lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (huu x)) ha
  have hS := stepNewAverageUnits_gaugeTransform contourFamily hcov (expField Y)
    (expField Tz * expField Y) u c (fun t ht ↦ ⟨hl1 t ht, hlt _ (hl1 t ht)⟩)
    fun x _ n hn Γ hΓ ↦ ⟨hrel x n hn Γ hΓ, hlt _ (hrel x n hn Γ hΓ)⟩
  have hS₀ := stepNewAverageUnits_gaugeTransform contourFamily hcov (expField Y) (expField Y) u c
    (fun t ht ↦ ⟨hl0 t ht, hlt _ (hl0 t ht)⟩) fun x _ n hn Γ hΓ ↦ by
      rw [mul_inv_cancel, Units.val_one, sub_self, norm_zero, mul_zero]
      exact ⟨hρ0, hρ0⟩
  rw [gaugeTransform_expField_mul (Pi.single · 1) u Tz (expField Y), hzu,
    stepNewAverageUnits_contourFamily_congr_doubleBlockLinks
      (V₀' := Unitary.toUnits ∘ V₀) (V' := expField z * (Unitary.toUnits ∘ V₀))
      fun l hl ↦ ⟨hWV l hl, by rw [Pi.mul_apply, Pi.mul_apply, hWV l hl]⟩] at hS
  rw [stepNewAverageUnits_contourFamily_congr_doubleBlockLinks
      (V₀' := Unitary.toUnits ∘ V₀) (V' := Unitary.toUnits ∘ V₀)
      fun l hl ↦ ⟨hWV l hl, hWV l hl⟩] at hS₀
  have hgrp : ∀ a x y b : Aˣ, a * x * b⁻¹ * (a * y * b⁻¹)⁻¹ = a * (x * y⁻¹) * a⁻¹ :=
    fun a x y b ↦ by group
  have hcoe : ∀ a x : Aˣ, ((a * x * a⁻¹ : Aˣ) : A) = (a : A) * (x : A) * ((a⁻¹ : Aˣ) : A) :=
    fun a x ↦ by rw [Units.val_mul, Units.val_mul]
  rw [hS, hS₀, hgrp, hcoe, hucoe, hucoe', hTz]

variable (A) in
/-- **The chart of one step at a background with the plaquette bound (109) is holomorphic on a
ball** (CMP 98 Proposition 3, PDF p. 36: "the function Q(V₀, A) = (1/i) log V̿₁ is an
analytic function of A"; (109), PDF p. 34; (121); §D first paragraph). WEAKER THAN THE PRINT, said
first: the radius `r` and the threshold `α₀` depend on `d`, `L` and the algebra; the step is the
carrier's reading of the new average (the root average CMP 109 (0.4) with the mean over its contour
family, where CMP 98 has (15) and one contour per block point). There are `r > 0`, `α₀ > 0` such
that for every coarse side `M ≥ 4`, unitary background `V₀`, coarse link `c` and `0 ≤ α ≤ α₀` with
every plaquette of `V₀` with all corners in `B(c₋) ∪ B(c₊)` within `α` of `1`, the chart
`z ↦ Q(V₀, z, c)` of (121) is holomorphic at every `z` with `‖z‖ < r`. Proof: the transport
`exists_stepNewAverageUnits_pairChart_eq_conj_of_plaquette_le` writes
the chart on a ball as `Ad ∘ Q(e^{iY}, ·, c) ∘ T` with `T`, `Ad` linear isometries (conjugations by
unitaries), and the chart at the link-small background is holomorphic
(`exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChart`). -/
theorem exists_analyticAt_stepNewAverageUnits_pairChart_of_plaquette_le
    (L : ℕ) [NeZero L] :
    ∃ r > 0, ∃ α₀ > 0, ∀ (M : ℕ) [NeZero M], 4 ≤ M →
      ∀ (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
        (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
          torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
        AnalyticAt ℂ (fun v : LatticeLink (ι → ZMod (L * M)) ι → A ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (expField v * (Unitary.toUnits ∘ V₀)) c *
            (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) z := by
  obtain ⟨ra, hra, Ha⟩ :=
    exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChart (ι := ι) A L
  obtain ⟨r₁, hr₁, HT⟩ := exists_stepNewAverageUnits_pairChart_eq_conj_of_plaquette_le (ι := ι) A L
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (ra / 2) r₁ := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ lt_min (half_pos hra) hr₁
  have hmra : m ≤ ra / 2 := hm ▸ min_le_left _ _
  have hmr₁ : m ≤ r₁ := hm ▸ min_le_right _ _
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := hKr ▸ Nat.cast_nonneg _
  have hden : 0 < π / 2 * Kr + 1 := by positivity
  refine ⟨m, hm0, m / (π / 2 * Kr + 1), div_pos hm0 hden,
    fun M _ hM4 V₀ c α hα hαα₀ hp z hz ↦ ?_⟩
  have hKa : π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ≤ m := by
    rw [← hKr]
    have h1 : (π / 2 * Kr + 1) * α ≤ m :=
      calc (π / 2 * Kr + 1) * α ≤ (π / 2 * Kr + 1) * (m / (π / 2 * Kr + 1)) :=
            mul_le_mul_of_nonneg_left hαα₀ hden.le
        _ = m := mul_div_cancel₀ m hden.ne'
    nlinarith
  have hzr : ‖z‖ < m := mem_ball_zero_iff.1 hz
  have hz₁ : z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r₁ :=
    mem_ball_zero_iff.2 (hzr.trans_le hmr₁)
  obtain ⟨h, Y, -, hYn, -, hev⟩ := HT M hM4 c V₀ α hα (hKa.trans hmr₁) hp
  have hYm : ‖Y‖ ≤ m := hYn.trans hKa
  obtain ⟨T, hT⟩ : ∃ T : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (L * M)) ι → A), ∀ v l, T v l =
        (h l.site : A) * v l * ((star (h l.site) : unitary A) : A) :=
    ⟨ContinuousLinearMap.pi fun l ↦ ((ContinuousLinearMap.mul ℂ A (h l.site : A)).comp
        ((ContinuousLinearMap.mul ℂ A).flip ((star (h l.site) : unitary A) : A))).comp
          (ContinuousLinearMap.proj l), fun v l ↦ by simp [mul_assoc]⟩
  obtain ⟨Ad, hAd⟩ : ∃ Ad : A →L[ℂ] A, ∀ a, Ad a =
      ((star (h (torusBlockCenter L M c.site)) : unitary A) : A) * a *
        (h (torusBlockCenter L M c.site) : A) :=
    ⟨(ContinuousLinearMap.mul ℂ A ((star (h (torusBlockCenter L M c.site)) : unitary A) :
        A)).comp ((ContinuousLinearMap.mul ℂ A).flip (h (torusBlockCenter L M c.site) : A)),
      fun a ↦ by simp [mul_assoc]⟩
  have hnormT : ∀ v l, ‖T v l‖ = ‖v l‖ := fun v l ↦ by
    rw [hT, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hTle : ∀ v : LatticeLink (ι → ZMod (L * M)) ι → A, ‖T v‖ ≤ ‖v‖ := fun v ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun l ↦
      (hnormT v l).trans_le (norm_le_pi_norm v l)
  have hEq : ∀ v ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r₁,
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
          (expField v * (Unitary.toUnits ∘ V₀)) c *
          (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)) =
        Ad (-(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
          (expField (T v) * expField Y) c *
          (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A))) :=
    fun v hv ↦ by
      have hTv : T v = fun l ↦ (h l.site : A) * v l * ((star (h l.site) : unitary A) : A) :=
        funext (hT v)
      rw [hev v hv, hAd, hTv]
  have hmem : (Y, T z) ∈ Metric.ball (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
      (LatticeLink (ι → ZMod (L * M)) ι → A)) ra := by
    rw [mem_ball_zero_iff, Prod.norm_mk]
    exact max_lt ((hYm.trans hmra).trans_lt (half_lt_self hra))
      ((((hTle z).trans_lt hzr).trans_le hmra).trans (half_lt_self hra))
  have hΦ := (Ha M c).1 (Y, T z) hmem
  have hpair : AnalyticAt ℂ (fun w : LatticeLink (ι → ZMod (L * M)) ι → A ↦ (Y, w)) (T z) :=
    analyticAt_const.prod analyticAt_id
  have hgY0 := hΦ.comp_of_eq hpair rfl
  have hgY : AnalyticAt ℂ (fun w : LatticeLink (ι → ZMod (L * M)) ι → A ↦
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
        (expField w * expField Y) c *
        (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A))) (T z) :=
    hgY0
  have hA0 := (Ad.analyticAt _).comp_of_eq (hgY.comp_of_eq (T.analyticAt z) rfl) rfl
  have hA : AnalyticAt ℂ (fun v : LatticeLink (ι → ZMod (L * M)) ι → A ↦
      Ad (-(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
        (expField (T v) * expField Y) c *
        (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A)))) z :=
    hA0
  exact hA.congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₁) fun v hv ↦ (hEq v hv).symm)

variable (A) in
/-- **The chart of one step at a background with the plaquette bound (109) is bounded on a ball**
(CMP 98 Proposition 3, PDF p. 36, the bound behind (123) by Cauchy; (109), PDF p. 34; (121); §D
first paragraph). WEAKER THAN THE PRINT, said
first: the radius `r` and the threshold `α₀` depend on `d`, `L` and the algebra; the step is the
carrier's reading of the new average (the root average CMP 109 (0.4) with the mean over its contour
family, where CMP 98 has (15) and one contour per block point). There are `r > 0`, `α₀ > 0` such
that for every coarse side `M ≥ 4`, unitary background `V₀`, coarse link `c` and `0 ≤ α ≤ α₀` with
every plaquette of `V₀` with all corners in `B(c₋) ∪ B(c₊)` within `α` of `1`, the chart
`Q(V₀, z, c)` of (121) satisfies `‖Q(V₀, z, c)‖ ≤ 1` at every `z` with `‖z‖ < r`. Proof: the
transport `exists_stepNewAverageUnits_pairChart_eq_conj_of_plaquette_le` writes
the chart on a ball as `Ad ∘ Q(e^{iY}, ·, c) ∘ T` with `T`, `Ad` linear isometries (conjugations by
unitaries), and the chart at the link-small background is bounded by `1`
(`exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChart`). -/
theorem exists_norm_le_stepNewAverageUnits_pairChart_of_plaquette_le
    (L : ℕ) [NeZero L] :
    ∃ r > 0, ∃ α₀ > 0, ∀ (M : ℕ) [NeZero M], 4 ≤ M →
      ∀ (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
        (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
          torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
        ‖-(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (expField z * (Unitary.toUnits ∘ V₀)) c *
            (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))‖ ≤ 1 := by
  obtain ⟨ra, hra, Ha⟩ :=
    exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChart (ι := ι) A L
  obtain ⟨r₁, hr₁, HT⟩ := exists_stepNewAverageUnits_pairChart_eq_conj_of_plaquette_le (ι := ι) A L
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (ra / 2) r₁ := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ lt_min (half_pos hra) hr₁
  have hmra : m ≤ ra / 2 := hm ▸ min_le_left _ _
  have hmr₁ : m ≤ r₁ := hm ▸ min_le_right _ _
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := hKr ▸ Nat.cast_nonneg _
  have hden : 0 < π / 2 * Kr + 1 := by positivity
  refine ⟨m, hm0, m / (π / 2 * Kr + 1), div_pos hm0 hden,
    fun M _ hM4 V₀ c α hα hαα₀ hp z hz ↦ ?_⟩
  have hKa : π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ≤ m := by
    rw [← hKr]
    have h1 : (π / 2 * Kr + 1) * α ≤ m :=
      calc (π / 2 * Kr + 1) * α ≤ (π / 2 * Kr + 1) * (m / (π / 2 * Kr + 1)) :=
            mul_le_mul_of_nonneg_left hαα₀ hden.le
        _ = m := mul_div_cancel₀ m hden.ne'
    nlinarith
  have hzr : ‖z‖ < m := mem_ball_zero_iff.1 hz
  have hz₁ : z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r₁ :=
    mem_ball_zero_iff.2 (hzr.trans_le hmr₁)
  obtain ⟨h, Y, -, hYn, -, hev⟩ := HT M hM4 c V₀ α hα (hKa.trans hmr₁) hp
  have hYm : ‖Y‖ ≤ m := hYn.trans hKa
  obtain ⟨T, hT⟩ : ∃ T : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (L * M)) ι → A), ∀ v l, T v l =
        (h l.site : A) * v l * ((star (h l.site) : unitary A) : A) :=
    ⟨ContinuousLinearMap.pi fun l ↦ ((ContinuousLinearMap.mul ℂ A (h l.site : A)).comp
        ((ContinuousLinearMap.mul ℂ A).flip ((star (h l.site) : unitary A) : A))).comp
          (ContinuousLinearMap.proj l), fun v l ↦ by simp [mul_assoc]⟩
  obtain ⟨Ad, hAd⟩ : ∃ Ad : A →L[ℂ] A, ∀ a, Ad a =
      ((star (h (torusBlockCenter L M c.site)) : unitary A) : A) * a *
        (h (torusBlockCenter L M c.site) : A) :=
    ⟨(ContinuousLinearMap.mul ℂ A ((star (h (torusBlockCenter L M c.site)) : unitary A) :
        A)).comp ((ContinuousLinearMap.mul ℂ A).flip (h (torusBlockCenter L M c.site) : A)),
      fun a ↦ by simp [mul_assoc]⟩
  have hnormT : ∀ v l, ‖T v l‖ = ‖v l‖ := fun v l ↦ by
    rw [hT, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hnormAd : ∀ a, ‖Ad a‖ = ‖a‖ := fun a ↦ by
    rw [hAd, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hTle : ∀ v : LatticeLink (ι → ZMod (L * M)) ι → A, ‖T v‖ ≤ ‖v‖ := fun v ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun l ↦
      (hnormT v l).trans_le (norm_le_pi_norm v l)
  have hEq : ∀ v ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r₁,
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
          (expField v * (Unitary.toUnits ∘ V₀)) c *
          (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)) =
        Ad (-(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
          (expField (T v) * expField Y) c *
          (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A))) :=
    fun v hv ↦ by
      have hTv : T v = fun l ↦ (h l.site : A) * v l * ((star (h l.site) : unitary A) : A) :=
        funext (hT v)
      rw [hev v hv, hAd, hTv]
  have hmem : (Y, T z) ∈ Metric.ball (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
      (LatticeLink (ι → ZMod (L * M)) ι → A)) ra := by
    rw [mem_ball_zero_iff, Prod.norm_mk]
    exact max_lt ((hYm.trans hmra).trans_lt (half_lt_self hra))
      ((((hTle z).trans_lt hzr).trans_le hmra).trans (half_lt_self hra))
  have hb := (Ha M c).2 (Y, T z) hmem
  rw [hEq z hz₁, hnormAd]
  exact hb


variable (A) in
/-- **`log` inverts `exp` at the values of one step at a background with the plaquette bound
(109)** (CMP 98 (120)–(121), PDF p. 36; (109), PDF p. 34; a READING: `log` a right inverse of
`exp` at `V̿₁`). WEAKER THAN THE PRINT, said first: `r`, `α₀` depend on `d`, `L` and the algebra;
the step is the carrier's reading of the new average (the root average CMP 109 (0.4) with the mean
over its contour family, where CMP 98 has (15) and one contour per block point). There are
`r > 0`, `α₀ > 0` such that for every `M ≥ 4`, unitary `V₀`, coarse link `c` and `0 ≤ α ≤ α₀` with
the plaquettes of `V₀` on `B(c₋) ∪ B(c₊)` within `α` of `1`, and every `‖z‖ < r`, the quotient
`W = S(V₀, e^{iz} V₀)_c S(V₀, V₀)_c⁻¹` satisfies `exp (log W) = W`. Proof: by the units transport
`exists_stepNewAverageUnits_mul_inv_eq_conj_of_plaquette_le`, `W − 1` is conjugate by a unitary to
`W′ − 1` at a link-small background, and `‖W′ − 1‖ < ρ / 2` there (W4,
`exists_norm_stepNewAverageUnits_contourFamily_pair_sub_one_lt`). -/
theorem exists_exp_localLog_stepNewAverageUnits_of_plaquette_le (L : ℕ) [NeZero L] :
    ∃ r > 0, ∃ α₀ > 0, ∀ (M : ℕ) [NeZero M], 4 ≤ M →
      ∀ (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
        (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
          torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
        exp (localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (expField z * (Unitary.toUnits ∘ V₀)) c *
            (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)) =
          ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (expField z * (Unitary.toUnits ∘ V₀)) c *
            (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A) := by
  obtain ⟨ρw, hρw, hexpw, rW, hrW, HW⟩ :=
    exists_norm_stepNewAverageUnits_contourFamily_pair_sub_one_lt (ι := ι) A L
  obtain ⟨r₂, hr₂, HU⟩ := exists_stepNewAverageUnits_mul_inv_eq_conj_of_plaquette_le (ι := ι) A L
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (rW / 2) r₂ := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ lt_min (half_pos hrW) hr₂
  have hmrW : m ≤ rW / 2 := hm ▸ min_le_left _ _
  have hmr₂ : m ≤ r₂ := hm ▸ min_le_right _ _
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := hKr ▸ Nat.cast_nonneg _
  have hden : 0 < π / 2 * Kr + 1 := by positivity
  refine ⟨m, hm0, m / (π / 2 * Kr + 1), div_pos hm0 hden,
    fun M _ hM4 V₀ c α hα hαα₀ hp z hz ↦ ?_⟩
  have hKa : π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ≤ m := by
    rw [← hKr]
    have h1 : (π / 2 * Kr + 1) * α ≤ m :=
      calc (π / 2 * Kr + 1) * α ≤ (π / 2 * Kr + 1) * (m / (π / 2 * Kr + 1)) :=
            mul_le_mul_of_nonneg_left hαα₀ hden.le
        _ = m := mul_div_cancel₀ m hden.ne'
    nlinarith
  have hzr : ‖z‖ < m := mem_ball_zero_iff.1 hz
  have hz₂ : z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r₂ :=
    mem_ball_zero_iff.2 (hzr.trans_le hmr₂)
  have hsub : ∀ (u : unitary A) (a : A), ((star u : unitary A) : A) * a * (u : A) - 1 =
      ((star u : unitary A) : A) * (a - 1) * (u : A) := fun u a ↦ by
    rw [mul_sub, sub_mul, mul_one, Unitary.coe_star, Unitary.star_mul_self_of_mem u.2]
  obtain ⟨h', Y', -, hY'n, -, hev'⟩ := HU M hM4 c V₀ α hα (hKa.trans hmr₂) hp
  have hT'le : ‖(fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
      (h' l.site : A) * z l * ((star (h' l.site) : unitary A) : A))‖ ≤ ‖z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun l ↦ by
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
      exact norm_le_pi_norm z l
  have hmemW : (Y', fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
      (h' l.site : A) * z l * ((star (h' l.site) : unitary A) : A)) ∈
      Metric.ball (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
        (LatticeLink (ι → ZMod (L * M)) ι → A)) rW := by
    rw [mem_ball_zero_iff, Prod.norm_mk]
    exact max_lt (((hY'n.trans hKa).trans hmrW).trans_lt (half_lt_self hrW))
      ((hT'le.trans_lt hzr).trans_le (hmrW.trans (half_lt_self hrW).le))
  have hW' := HW M c _ hmemW
  dsimp only at hW'
  refine hexpw _ ?_
  rw [hev' z hz₂, hsub, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  exact hW'.trans (half_lt_self hρw)

variable {L : ℕ} [NeZero L]

variable (A L) in
/-- **The instance: the step of (0.4) has the one-step hypotheses at backgrounds with the plaquette
bound (109), with constants before the threshold** (CMP 98 §D, first paragraph; (109), PDF p. 34;
(121)–(123) and Proposition 3, PDF p. 36; (139)–(140), PDF p. 39; the new average is the carrier's
reading: the root average CMP 109 (0.4) with the mean over its contour family, where CMP 98 has
(15) and one contour per block point). WEAKER THAN THE PRINT, said first: the constants `r`, `B`,
`α₀`, `C₁′` depend on `d`, `L` and the algebra `A` (the print: on `d` and `L`); the coarse side is
`M ≥ M₀ ≥ 4` with `2 (R + 1) ≤ L M₀` (`R = coarsePlaquetteRadius`); `C₁′` stands for `C₁′ L³` with
the `C₁′` of (139), PDF p. 39. For `2 ≤ L` and finite-dimensional `A` there are `r > 0`, `B ≥ 0`,
`α₀ > 0` and `C₁′ ≥ 0` such that for every threshold `M₀ ≥ 4` with `2 (R + 1) ≤ L M₀` the step
`stepNewAverageUnits contourFamily L` satisfies `IsStepChartAtPlaquette L M₀ _ r B α₀ C₁′`:
`flat` from `isStepChart_stepNewAverageUnits`; (s1) from
`exists_analyticAt_stepNewAverageUnits_pairChart_of_plaquette_le` and
`exists_norm_le_stepNewAverageUnits_pairChart_of_plaquette_le`; (s1′) from
`exists_exp_localLog_stepNewAverageUnits_of_plaquette_le`; `norm_fderiv_le` is
`exists_norm_fderiv_stepNewAverageUnits_pairChart_apply_le_of_plaquette_le`; `congr` from
`stepNewAverageUnits_contourFamily_congr_doubleBlockLinks`. -/
theorem isStepChartAtPlaquette_stepNewAverageUnits [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ →
      IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (ι := ι) (A := A) contourFamily L)
        r B α₀ C₁' := by
  obtain ⟨rf, hrf, Bf, -, Hf⟩ := isStepChart_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨r₃, hr₃, α₃, hα₃, HA⟩ :=
    exists_analyticAt_stepNewAverageUnits_pairChart_of_plaquette_le (ι := ι) A L
  obtain ⟨r₅, hr₅, α₅, hα₅, HB⟩ :=
    exists_norm_le_stepNewAverageUnits_pairChart_of_plaquette_le (ι := ι) A L
  obtain ⟨r₄, hr₄, α₄, hα₄, HE⟩ :=
    exists_exp_localLog_stepNewAverageUnits_of_plaquette_le (ι := ι) A L
  obtain ⟨Ck, hCk, αk, hαk, HK⟩ :=
    exists_norm_fderiv_stepNewAverageUnits_pairChart_apply_le_of_plaquette_le (ι := ι) A hL
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min rf (min r₃ (min r₄ r₅)) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ lt_min hrf (lt_min hr₃ (lt_min hr₄ hr₅))
  have hrf' : r ≤ rf := hr ▸ min_le_left _ _
  have hr₃' : r ≤ r₃ := hr ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hr₄' : r ≤ r₄ :=
    hr ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₅' : r ≤ r₅ :=
    hr ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = min αk (min α₃ (min α₄ α₅)) := ⟨_, rfl⟩
  have hα₀0 : 0 < α₀ := hα₀ ▸ lt_min hαk (lt_min hα₃ (lt_min hα₄ hα₅))
  have hα₀k : α₀ ≤ αk := hα₀ ▸ min_le_left _ _
  have hα₀₃ : α₀ ≤ α₃ := hα₀ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hα₀₄ : α₀ ≤ α₄ :=
    hα₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₀₅ : α₀ ≤ α₅ :=
    hα₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r, hr0, max Bf 1, le_max_of_le_right zero_le_one, α₀, hα₀0, Ck, hCk,
    fun M₀ hM₀ hM₀4 ↦ ?_⟩
  exact
    { flat := (Hf M₀ hM₀).mono le_rfl hr0 hrf' (le_max_left _ _)
      pos_α₀ := hα₀0
      analyticOnNhd := fun M _ hM V₀ c hp ↦ by
        intro z hz
        exact HA M (hM₀4.trans hM) V₀ c α₀ hα₀0.le hα₀₃ hp z (ball_subset_ball hr₃' hz)
      norm_le := fun M _ hM V₀ c hp z hz ↦
        (HB M (hM₀4.trans hM) V₀ c α₀ hα₀0.le hα₀₅ hp z (ball_subset_ball hr₅' hz)).trans
          (le_max_right _ _)
      exp_localLog := fun M _ hM V₀ c hp z hz ↦
        HE M (hM₀4.trans hM) V₀ c α₀ hα₀0.le hα₀₄ hp z (ball_subset_ball hr₄' hz)
      norm_fderiv_le := fun M _ hM V₀ c α hα hαα₀ hp w ↦
        HK M₀ hM₀ M hM (hM₀4.trans hM) c V₀ α hα (hαα₀.trans hα₀k) hp w
      congr := fun M _ _ V₀ V₀' V V' c h ↦
        stepNewAverageUnits_contourFamily_congr_doubleBlockLinks h }

end LatticeGauge
