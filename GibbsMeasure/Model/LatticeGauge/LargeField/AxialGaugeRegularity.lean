/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialGaugeAverageUnitary
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLog

/-!
# CMP 99a (1.75)–(1.77): the regularity of the second gauge transformation

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 99a (1985), §D, PDF pp. 89–90 (read as images): the gauge transformation `u′`
which transforms `U₁` into `U₁^{u′⁻¹}` satisfies (1.75) ("(1.62) and (1.69) imply" a bound on its
relative gradient) and (1.76) ("Reasoning as in (1.70)–(1.72) we have
`|u′u₁ − 1| < 16dB₁(α₀ + α₁)`. From the inequality (1.72) for `u₁` we get
`|u′ − 1| < 32dB₁(α₀ + α₁)`"); the class (1.77) of `u′ = e^{iλ}` "imply the regularity
conditions (176), (177) [3] ... with `4α₄` instead of `α₄`", as in CMP 98 (207), p. 50.

* `gaugeGradientLE_and_gaugeValueLE_expGauge_four_mul`: CMP 98 (207), CMP 99a (1.77): the bounds
  `‖λ‖ ≤ a`, `‖D_U λ‖ ≤ a η` give (176), (177) for `e^{iλ}` with `4 a`, for `a ≤ 1/5`.
* `gaugeGradientLE_one_of_norm_gaugeTransform_inv_sub_one_le`: (1.75) at the unit background.
* `exists_norm_sub_one_le_add_of_norm_mul_sub_one_le_of_axial_of_curlBall`: (1.76) for a given
  axial gauge, a reduction with the premise `‖u′ u − 1‖ ≤ β` named first.

**Weaker than the print, said first.** `≤` in place of `<`; every link of one lattice of spacing
`η`, where the print works on `Ω_j` at the levels `j`; the bounds (1.62), (1.69) of (1.75) are
displayed hypotheses; (1.76) is a reduction, its premise `‖u′ u − 1‖ ≤ β` (which the print obtains
"reasoning as in (1.70)–(1.72)") a hypothesis.
-/

@[expose] public section

namespace LatticeGauge

/-! ### (1.77) and (1.75) -/

section Regularity

variable {ι A : Type*} [CStarAlgebra A]

/-- WEAKER THAN THE PRINT, said first: `a ≤ 1/5` for the print's "`α₄` sufficiently small"; `≤` in
place of `<`; one lattice of spacing `η` (the print: `Ω_j` at the level `j`).

**CMP 98 (207), CMP 99a (1.77)** (p. 50 of CMP 98 and PDF p. 90 of CMP 99a, read as images: the
conditions "imply the regularity conditions (176), (177) ... with `4α₄` instead of `α₄`"): if
`‖λ(x)‖ ≤ a` and `‖(D_U λ)(l)‖ ≤ a η` with `0 ≤ a ≤ 1/5` and `0 ≤ η ≤ 1`, then `e^{iλ}` has gauge
gradient at most `η (4 a)` at `U` (CMP 98 (177)) and values within `4 a` of `1` (CMP 98 (176)).
The proof is `gaugeGradientLE_expGauge` (`η e^{5a} a` with `e^{5a} ≤ e < 4`) and
`gaugeValueLE_expGauge` (`e^a − 1 ≤ 2 a`). -/
theorem gaugeGradientLE_and_gaugeValueLE_expGauge_four_mul {X : Type*} [AddCommGroup X]
    (e : ι → X) (U : LatticeLink X ι → unitary A) {ω : X → A} {a η : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / 5) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hω : ∀ x, ‖ω x‖ ≤ a)
    (hD : ∀ l, ‖covariantDiffC e U ω l‖ ≤ a * η) :
    GaugeGradientLE e (Unitary.toUnits ∘ U) (expGaugeC ω) (η * (4 * a)) ∧
      GaugeValueLE (expGaugeC ω) (4 * a) := by
  have h4 : Real.exp (5 * a) ≤ 4 :=
    (Real.exp_le_exp.2 (by linarith)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hg := gaugeGradientLE_expGauge e U hη1 hω hD
  have hle : η * (Real.exp (5 * a) * a) ≤ η * (4 * a) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 ha0) hη0
  refine ⟨fun l ↦ ⟨(hg l).1.trans hle, (hg l).2.trans hle⟩, (gaugeValueLE_expGauge hω).mono ?_⟩
  have h2 := Real.abs_exp_sub_one_le (x := a) (by rw [abs_of_nonneg ha0]; linarith)
  rw [abs_of_nonneg ha0] at h2
  linarith [le_abs_self (Real.exp a - 1)]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT, said first: `≤` in place of `<`; every link of one lattice (the print:
`Ω_j`); the bounds of `U₁^{u′⁻¹}` (the print's (1.62)) and of `U₁` (the print's (1.69)) are
displayed hypotheses `c₁`, `c₂`.

**CMP 99a (1.75)** (PDF p. 89, read as an image): if the links of a unitary field `U₁` are within
`c₂` of `1` and those of its transform by `u′⁻¹`, `u′(b₋)⁻¹ U₁(b) u′(b₊)` (the print's
`U₁^{u′⁻¹}`, CMP 99a (1.81)), within `c₁` of `1`, then the unitary gauge transformation `u′` has
gauge gradient at most `c₁ + c₂` at the unit background, in both forms of CMP 98 (177). The proof
is the print's triangle inequality `|u′⁻¹(b₋) u′(b₊) − 1| ≤ |u′⁻¹(b₋) U₁(b) u′(b₊) − 1| +
|u′⁻¹(b₋) (U₁(b) − 1) u′(b₊)|`; the second form is the adjoint of the first. -/
theorem gaugeGradientLE_one_of_norm_gaugeTransform_inv_sub_one_le {X : Type*} [AddCommGroup X]
    (e : ι → X) (U₁ : LatticeLink X ι → unitary A) (u' : X → unitary A) {c₁ c₂ : ℝ}
    (h₁ : ∀ l, ‖((gaugeTransform LatticeLink.site (LatticeLink.target e) (fun x ↦ (u' x)⁻¹) U₁ l :
      unitary A) : A) - 1‖ ≤ c₁)
    (h₂ : ∀ l, ‖((U₁ l : unitary A) : A) - 1‖ ≤ c₂) :
    GaugeGradientLE e 1 (Unitary.toUnits ∘ u') (c₁ + c₂) := by
  have hinv : ∀ W : unitary A, ‖((W⁻¹ : unitary A) : A) - 1‖ = ‖(W : A) - 1‖ := fun W ↦ by
    rw [show ((W⁻¹ : unitary A) : A) = star (W : A) from rfl,
      show star (W : A) - 1 = star ((W : A) - 1) by rw [star_sub, star_one], norm_star]
  intro l
  have hw : ‖(((u' l.site)⁻¹ * u' (l.target e) : unitary A) : A) - 1‖ ≤ c₁ + c₂ := by
    have e1 : (((u' l.site)⁻¹ * u' (l.target e) : unitary A) : A) - 1 =
        ((((u' l.site)⁻¹ * U₁ l * ((u' (l.target e))⁻¹)⁻¹ : unitary A) : A) - 1) -
          (((u' l.site)⁻¹ : unitary A) : A) * (((U₁ l : unitary A) : A) - 1) *
            ((u' (l.target e) : unitary A) : A) := by
      simp only [inv_inv, Submonoid.coe_mul]
      noncomm_ring
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add (h₁ l) ?_)
    have hc₂ : 0 ≤ c₂ := (norm_nonneg _).trans (h₂ l)
    calc ‖(((u' l.site)⁻¹ : unitary A) : A) * (((U₁ l : unitary A) : A) - 1) *
          ((u' (l.target e) : unitary A) : A)‖
        ≤ ‖(((u' l.site)⁻¹ : unitary A) : A)‖ * ‖((U₁ l : unitary A) : A) - 1‖ *
          ‖((u' (l.target e) : unitary A) : A)‖ := norm_mul₃_le
      _ ≤ 1 * c₂ * 1 :=
        mul_le_mul (mul_le_mul (norm_coe_unitary_le_one _) (h₂ l) (norm_nonneg _) zero_le_one)
          (norm_coe_unitary_le_one _) (norm_nonneg _) (mul_nonneg zero_le_one hc₂)
      _ = c₂ := by ring
  refine ⟨?_, ?_⟩
  · have h1e : ((Unitary.toUnits ∘ u') l.site)⁻¹ * (1 : LatticeLink X ι → Aˣ) l *
        (Unitary.toUnits ∘ u') (l.target e) * ((1 : LatticeLink X ι → Aˣ) l)⁻¹ =
        Unitary.toUnits ((u' l.site)⁻¹ * u' (l.target e)) := by
      simp
    rw [h1e, Unitary.val_toUnits_apply]
    exact hw
  · have h2e : (1 : LatticeLink X ι → Aˣ) l * ((Unitary.toUnits ∘ u') (l.target e))⁻¹ *
        ((1 : LatticeLink X ι → Aˣ) l)⁻¹ * (Unitary.toUnits ∘ u') l.site =
        Unitary.toUnits (((u' l.site)⁻¹ * u' (l.target e))⁻¹) := by
      simp
    rw [h2e, Unitary.val_toUnits_apply, hinv]
    exact hw

end Regularity

/-! ### (1.76) for a given axial gauge -/

section Axial

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A REDUCTION, its premise named first: `‖u′(x) u(x) − 1‖ ≤ β` (the print obtains
`|u′u₁ − 1| < 16dB₁(α₀ + α₁)` "reasoning as in (1.70)–(1.72)"). WEAKER THAN THE PRINT, said
first: as `exists_mem_unitary_and_norm_sub_one_le_of_axial_of_curlBall` (the whole torus; `≤` for
`<`; the field condition on all fine links and plaquettes; the root average CMP 109 (0.4)
iterated; `C` existential; the loops of the root averages of `(e^{iY})^u` within `ρ` of `1`).

**CMP 99a (1.76) for a given axial gauge** (PDF p. 89, read as an image: "From the inequality
(1.72) for `u₁` we get `|u′ − 1| < 32dB₁(α₀ + α₁)`"): with the constants of
`exists_mem_unitary_and_norm_sub_one_le_of_axial_of_curlBall` and its hypotheses on `Y` and on the
unitary gauge `u` (the print's `u₁`), every `u′` with `‖u′(x) u(x) − 1‖ ≤ β` at a site `x` has
`‖u′(x) − 1‖ ≤ 8 d C s + β`, by (1.72) for `u` and `norm_sub_one_le_add_of_norm_mul_sub_one_le`.
BINDERS: `ρ`, `r`, `C` before `N`, `o`, `K`, `η`, `Y`, `s`, `u`, `u′`, `β`, `x`. -/
theorem exists_norm_sub_one_le_add_of_norm_mul_sub_one_le_of_axial_of_curlBall (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N],
    2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) → ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
    ∀ (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (hY : fieldStar Y = Y) (s : ℝ),
      0 < s → s ≤ r → (∀ l, ‖Y l‖ ≤ η * s) → (∀ p, ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * s) →
    ∀ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ j < K, ∀ z : ι → ZMod (towerSize L N j), ∀ q ∈ blockOffsets (ι := ι) L,
        pathHolonomy (Pi.single · 1) (levelFieldN A L N K
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (unitaryField Y hY)) (j + 1))
          (torusBlockCenter L (towerSize L N j) z) (axialWord o q) = 1) →
      (∀ j < K, ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (unitaryField Y hY)) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ < ρ) →
      finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
          (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) 0
          (Unitary.toUnits ∘ u) = 1 →
      ∀ (u' : (ι → ZMod (towerSize L N K)) → A) (β : ℝ) (x : ι → ZMod (towerSize L N K)),
        ‖u' x * ((u x : unitary A) : A) - 1‖ ≤ β →
        ‖u' x - 1‖ ≤ 8 * (Fintype.card ι : ℝ) * C * s + β := by
  obtain ⟨ρ, hρ, r, hr, C, hC, H⟩ :=
    exists_mem_unitary_and_norm_sub_one_le_of_axial_of_curlBall (ι := ι) A L hL
  refine ⟨ρ, hρ, r, hr, C, hC, ?_⟩
  intro N _ hN o ho ho' K η hη hσ Y hY s hs hsr hYl hYc u hax hloop h81 u' β x hβ
  obtain ⟨-, -, h72, -, -⟩ := H N hN o ho ho' K η hη hσ Y hY s hs hsr hYl hYc u hax hloop h81
  exact norm_sub_one_le_add_of_norm_mul_sub_one_le (u x).prop (h72 x) hβ

end Axial

end LatticeGauge
