/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClassMeets
public import GibbsMeasure.Model.LatticeGauge.RegularClassOrbit
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.UnitaryPerturbation

/-!
# The class on the intersecting plaquettes excludes an edge contact at every representative

T. Bałaban, CMP 109 (1987) 249, (1.10)–(1.13), read on the plaquettes INTERSECTING the domain
(`IsRegularDecompositionMeets`, the text of review RV117 A3: a READING, R3 of RV117 A1). At an edge
contact (`A = z + e ν`, `B = z + e μ`, `A + e κ`, `B + e κ` in `Ξ`, the link `A → A + e μ`
carrying a unitary `w` and the five other links of the plaquettes `p₁ = ⟨A, μ, κ⟩`,
`p₂ = ⟨B, ν, κ⟩` that meet `Ξ` carrying `1`), the route of review RV117 A1 (iii) through clause
(i), condition (1.11), at a GENERAL `w`:

* the six-link loop `A → A + e μ → B → B + e κ → A + e μ + e κ → A + e κ → A` avoids the free link
  `A + e μ → A + e μ + e κ` (which does not meet `Ξ`); for a unitary field `U` it is the product
  `c ∂U(p₂)⁻¹ c⁻¹ ∂U(p₁)`, within `‖∂U(p₁) - 1‖ + ‖∂U(p₂) - 1‖` of `1`;
* on its six links (all meeting `Ξ`) `𝐔 = exp (i ξ A′) U` with `|A′| ≤ α₁` moves the loop by at
  most `e^{6 |ξ| α₁} - 1` (`norm_coe_twistedField_sub_le`,
  `CStarRing.norm_mul_sub_coe_unitary_mul_le_pow`);
* if `𝐔 = u · V` on these links for a gauge `u` with values in the units, the loop of `𝐔` is
  `u(A) w u(A)⁻¹`, at distance at least `‖w - 1‖` from `1`
  (`Unitary.norm_sub_one_le_norm_units_conj`).

Hence `norm_sub_one_le_of_edge_of_twistedField`: `‖w - 1‖ ≤ ‖∂U(p₁) - 1‖ + ‖∂U(p₂) - 1‖ +
(e^{6 |ξ| α₁} - 1)` for every representative and every decomposition, and
`not_isRegularDecompositionMeets_pairGaugeTransform_of_edge`: no representative of the orbit of
`(V, J)` has a decomposition in the class once `‖w - 1‖ ≥ 2 α₀ ξ² + e^{6 |ξ| α₁} - 1` (at `ξ ≥ 0`
the threshold of review RV117). The (1.14) extension clause is not used: there the free link of
the extension takes values in `G^c`, where conjugation is not isometric, while here `U` is unitary
on the whole torus.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [LinearOrder ι] [CStarAlgebra A] (e : ι → X)

omit [AddCommGroup X] [LinearOrder ι] in
/-- **The factors of a twisted configuration** (CMP 109 (1.10), `𝐔 = U′ U`, `U′ = exp (i ξ A′)`):
`exp (i ξ A′) U` is within `e^{|ξ| ‖A′‖} - 1` of `U`, and its inverse within the same distance of
`U⁻¹`. -/
theorem norm_coe_twistedField_sub_le (ξ : ℝ) (A' : LatticeLink X ι → A)
    (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    ‖((twistedField ξ A' U l : Aˣ) : A) - U l‖ ≤ Real.exp (|ξ| * ‖A' l‖) - 1 ∧
      ‖(((twistedField ξ A' U l)⁻¹ : Aˣ) : A) - (((U l)⁻¹ : unitary A) : A)‖ ≤
        Real.exp (|ξ| * ‖A' l‖) - 1 := by
  have hn : ‖(ξ : ℂ) • I • A' l‖ = |ξ| * ‖A' l‖ := by
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hn' : ‖-((ξ : ℂ) • I • A' l)‖ = |ξ| * ‖A' l‖ := by rw [norm_neg, hn]
  constructor
  · have h := Unitary.norm_exp_mul_coe_sub_le ((ξ : ℂ) • I • A' l) (U l)
    rw [hn] at h
    simpa only [twistedField, Units.val_mul, coe_expUnit, Unitary.val_toUnits_apply] using h
  · have h := Unitary.norm_coe_mul_exp_sub_le (U l)⁻¹ (-((ξ : ℂ) • I • A' l))
    rw [hn'] at h
    simpa only [twistedField, mul_inv_rev, Units.val_mul, coe_expUnit_inv,
      Unitary.val_inv_toUnits_apply] using h

/-- **An edge contact stays away from `1` along the complexified orbit, through (1.11)** (CMP 109
(1.10)–(1.13); reading R3 of review RV117 A1, the class on the intersecting plaquettes; the route
of RV117 A1 (iii) at a GENERAL unitary `w`). Let `A = z + e ν`, `B = z + e μ`, `A + e κ`,
`B + e κ` lie in `Ξ` (`μ, ν < κ`), let `V` carry `w` on the link `A → A + e μ` and `1` on the
links `A + e κ → ·` in direction `μ`, `A → ·` in direction `κ`, `B → ·` in direction `ν`,
`B + e κ → ·` in direction `ν`, `B → ·` in direction `κ`. For every gauge `u : X → Aˣ` and every
decomposition `u · V = exp (i ξ A′) U` on the links meeting `Ξ` with `U` unitary on the torus and
`‖A′‖ ≤ α₁` there:
`‖w - 1‖ ≤ ‖∂U(⟨A, μ, κ⟩) - 1‖ + ‖∂U(⟨B, ν, κ⟩) - 1‖ + (e^{6 |ξ| α₁} - 1)`. -/
theorem norm_sub_one_le_of_edge_of_twistedField {Ξ : Set X} {μ ν κ : ι} (hμκ : μ < κ)
    (hνκ : ν < κ) {z : X} (hA : z + e ν ∈ Ξ) (hB : z + e μ ∈ Ξ) (hAκ : z + e ν + e κ ∈ Ξ)
    (hBκ : z + e μ + e κ ∈ Ξ) {V : LatticeLink X ι → Aˣ} {w : unitary A}
    (h1 : V ⟨z + e ν, μ⟩ = Unitary.toUnits w) (h2 : V ⟨z + e ν + e κ, μ⟩ = 1)
    (h3 : V ⟨z + e ν, κ⟩ = 1) (h4 : V ⟨z + e μ, ν⟩ = 1) (h5 : V ⟨z + e μ + e κ, ν⟩ = 1)
    (h6 : V ⟨z + e μ, κ⟩ = 1) (u : X → Aˣ) {ξ α₁ : ℝ} {U : LatticeLink X ι → unitary A}
    {A' : LatticeLink X ι → A}
    (hdec : ∀ l, l.Meets e Ξ →
      gaugeTransform LatticeLink.site (LatticeLink.target e) u V l = twistedField ξ A' U l)
    (hA' : ∀ l, l.Meets e Ξ → ‖A' l‖ ≤ α₁) :
    ‖(w : A) - 1‖ ≤
      ‖((plaquetteHolonomy e (Unitary.toUnits ∘ U) ⟨z + e ν, μ, κ, hμκ⟩ : Aˣ) : A) - 1‖ +
        ‖((plaquetteHolonomy e (Unitary.toUnits ∘ U) ⟨z + e μ, ν, κ, hνκ⟩ : Aˣ) : A) - 1‖ +
          (Real.exp (6 * (|ξ| * α₁)) - 1) := by
  have hy : z + e μ + e ν = z + e ν + e μ := add_right_comm _ _ _
  have hyA : z + e ν + e κ + e μ = z + e ν + e μ + e κ := add_right_comm _ _ _
  have hyB : z + e μ + e κ + e ν = z + e ν + e μ + e κ := by abel
  have hα₁ : 0 ≤ α₁ := (norm_nonneg _).trans (hA' ⟨z + e ν, μ⟩ (Or.inl hA))
  obtain ⟨T, hT⟩ : ∃ T : LatticeLink X ι → Aˣ, T = twistedField ξ A' U := ⟨_, rfl⟩
  -- the twisted field on the six links of the loop, read through the gauge
  have e1 : T ⟨z + e ν, μ⟩ = u (z + e ν) * Unitary.toUnits w * (u (z + e ν + e μ))⁻¹ := by
    rw [hT, ← hdec ⟨z + e ν, μ⟩ (Or.inl hA), gaugeTransform_apply, h1]
    rfl
  have e2 : T ⟨z + e μ, ν⟩ = u (z + e μ) * (u (z + e ν + e μ))⁻¹ := by
    rw [hT, ← hdec ⟨z + e μ, ν⟩ (Or.inl hB), gaugeTransform_apply, h4, mul_one, ← hy]
    rfl
  have e3 : T ⟨z + e μ, κ⟩ = u (z + e μ) * (u (z + e μ + e κ))⁻¹ := by
    rw [hT, ← hdec ⟨z + e μ, κ⟩ (Or.inl hB), gaugeTransform_apply, h6, mul_one]
    rfl
  have e4 : T ⟨z + e μ + e κ, ν⟩ = u (z + e μ + e κ) * (u (z + e ν + e μ + e κ))⁻¹ := by
    rw [hT, ← hdec ⟨z + e μ + e κ, ν⟩ (Or.inl hBκ), gaugeTransform_apply, h5, mul_one, ← hyB]
    rfl
  have e5 : T ⟨z + e ν + e κ, μ⟩ = u (z + e ν + e κ) * (u (z + e ν + e μ + e κ))⁻¹ := by
    rw [hT, ← hdec ⟨z + e ν + e κ, μ⟩ (Or.inl hAκ), gaugeTransform_apply, h2, mul_one, ← hyA]
    rfl
  have e6 : T ⟨z + e ν, κ⟩ = u (z + e ν) * (u (z + e ν + e κ))⁻¹ := by
    rw [hT, ← hdec ⟨z + e ν, κ⟩ (Or.inl hA), gaugeTransform_apply, h3, mul_one]
    rfl
  -- the loop of the representative is a conjugate of `w`
  have hΛ : T ⟨z + e ν, μ⟩ * (T ⟨z + e μ, ν⟩)⁻¹ * T ⟨z + e μ, κ⟩ * T ⟨z + e μ + e κ, ν⟩ *
      (T ⟨z + e ν + e κ, μ⟩)⁻¹ * (T ⟨z + e ν, κ⟩)⁻¹ =
        u (z + e ν) * Unitary.toUnits w * (u (z + e ν))⁻¹ := by
    rw [e1, e2, e3, e4, e5, e6]
    group
  have hlow : ‖(w : A) - 1‖ ≤ ‖((T ⟨z + e ν, μ⟩ * (T ⟨z + e μ, ν⟩)⁻¹ * T ⟨z + e μ, κ⟩ *
      T ⟨z + e μ + e κ, ν⟩ * (T ⟨z + e ν + e κ, μ⟩)⁻¹ * (T ⟨z + e ν, κ⟩)⁻¹ : Aˣ) : A) - 1‖ := by
    have hc : ((u (z + e ν) * Unitary.toUnits w * (u (z + e ν))⁻¹ : Aˣ) : A) - 1 =
        (u (z + e ν) : A) * ((w : A) - 1) * (((u (z + e ν))⁻¹ : Aˣ) : A) := by
      simp only [Units.val_mul, Unitary.val_toUnits_apply, mul_sub, sub_mul, mul_one,
        Units.mul_inv]
    rw [hΛ, hc]
    exact Unitary.norm_sub_one_le_norm_units_conj w.2 _
  -- the loop of `U`: the free link cancels between the two plaquettes
  have hid : U ⟨z + e ν, μ⟩ * (U ⟨z + e μ, ν⟩)⁻¹ * U ⟨z + e μ, κ⟩ * U ⟨z + e μ + e κ, ν⟩ *
      (U ⟨z + e ν + e κ, μ⟩)⁻¹ * (U ⟨z + e ν, κ⟩)⁻¹ =
        ((U ⟨z + e ν, μ⟩ * (U ⟨z + e μ, ν⟩)⁻¹)⁻¹)⁻¹ *
          (plaquetteHolonomy e U ⟨z + e μ, ν, κ, hνκ⟩)⁻¹ *
            (U ⟨z + e ν, μ⟩ * (U ⟨z + e μ, ν⟩)⁻¹)⁻¹ *
              plaquetteHolonomy e U ⟨z + e ν, μ, κ, hμκ⟩ := by
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [hy]
    group
  have hup : ‖(((U ⟨z + e ν, μ⟩ * (U ⟨z + e μ, ν⟩)⁻¹ * U ⟨z + e μ, κ⟩ * U ⟨z + e μ + e κ, ν⟩ *
      (U ⟨z + e ν + e κ, μ⟩)⁻¹ * (U ⟨z + e ν, κ⟩)⁻¹ : unitary A)) : A) - 1‖ ≤
        ‖((plaquetteHolonomy e U ⟨z + e μ, ν, κ, hνκ⟩ : unitary A) : A) - 1‖ +
          ‖((plaquetteHolonomy e U ⟨z + e ν, μ, κ, hμκ⟩ : unitary A) : A) - 1‖ := by
    rw [hid]
    have k := CStarRing.norm_coe_unitary_mul_sub_mul_le
      (((U ⟨z + e ν, μ⟩ * (U ⟨z + e μ, ν⟩)⁻¹)⁻¹)⁻¹ *
        (plaquetteHolonomy e U ⟨z + e μ, ν, κ, hνκ⟩)⁻¹ * (U ⟨z + e ν, μ⟩ * (U ⟨z + e μ, ν⟩)⁻¹)⁻¹)
      1 (plaquetteHolonomy e U ⟨z + e ν, μ, κ, hμκ⟩) 1
    rw [mul_one, OneMemClass.coe_one, CStarRing.norm_coe_unitary_inv_mul_mul_sub_one,
      CStarRing.norm_coe_unitary_inv_sub_one] at k
    exact k
  -- the twist moves each of the six factors by at most `e^{|ξ| α₁} - 1`
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Real.exp (|ξ| * α₁) - 1 := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by
    rw [hd, sub_nonneg]
    exact Real.one_le_exp (mul_nonneg (abs_nonneg ξ) hα₁)
  have hfac : ∀ l, l.Meets e Ξ → ‖((T l : Aˣ) : A) - U l‖ ≤ (1 + d) ^ 1 - 1 ∧
      ‖(((T l)⁻¹ : Aˣ) : A) - (((U l)⁻¹ : unitary A) : A)‖ ≤ (1 + d) ^ 1 - 1 := fun l hl ↦ by
    have hle : Real.exp (|ξ| * ‖A' l‖) - 1 ≤ (1 + d) ^ 1 - 1 := by
      rw [hd, pow_one, add_sub_cancel, sub_le_sub_iff_right]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hA' l hl) (abs_nonneg ξ))
    rw [hT]
    exact ⟨(norm_coe_twistedField_sub_le ξ A' U l).1.trans hle,
      (norm_coe_twistedField_sub_le ξ A' U l).2.trans hle⟩
  have c2 := CStarRing.norm_mul_sub_coe_unitary_mul_le_pow hd0
    (hfac ⟨z + e ν, μ⟩ (Or.inl hA)).1 (hfac ⟨z + e μ, ν⟩ (Or.inl hB)).2
  have c3 := CStarRing.norm_mul_sub_coe_unitary_mul_le_pow hd0 c2
    (hfac ⟨z + e μ, κ⟩ (Or.inl hB)).1
  have c4 := CStarRing.norm_mul_sub_coe_unitary_mul_le_pow hd0 c3
    (hfac ⟨z + e μ + e κ, ν⟩ (Or.inl hBκ)).1
  have c5 := CStarRing.norm_mul_sub_coe_unitary_mul_le_pow hd0 c4
    (hfac ⟨z + e ν + e κ, μ⟩ (Or.inl hAκ)).2
  have c6 := CStarRing.norm_mul_sub_coe_unitary_mul_le_pow hd0 c5
    (hfac ⟨z + e ν, κ⟩ (Or.inl hA)).2
  have hpow : (1 + d) ^ (1 + 1 + 1 + 1 + 1 + 1) = Real.exp (6 * (|ξ| * α₁)) := by
    rw [hd, add_sub_cancel, ← Real.exp_nat_mul]
    norm_num
  rw [hpow] at c6
  -- the holonomies of `U` read as units
  have hp : ∀ q, plaquetteHolonomy e (Unitary.toUnits ∘ U) q =
      Unitary.toUnits (plaquetteHolonomy e U q) := fun q ↦ by
    simp only [plaquetteHolonomy, squareHolonomy, Function.comp_apply, map_mul, map_inv]
  rw [hp, hp, Unitary.val_toUnits_apply, Unitary.val_toUnits_apply]
  have htri := norm_sub_le_norm_sub_add_norm_sub
    ((T ⟨z + e ν, μ⟩ * (T ⟨z + e μ, ν⟩)⁻¹ * T ⟨z + e μ, κ⟩ * T ⟨z + e μ + e κ, ν⟩ *
      (T ⟨z + e ν + e κ, μ⟩)⁻¹ * (T ⟨z + e ν, κ⟩)⁻¹ : Aˣ) : A)
    (((U ⟨z + e ν, μ⟩ * (U ⟨z + e μ, ν⟩)⁻¹ * U ⟨z + e μ, κ⟩ * U ⟨z + e μ + e κ, ν⟩ *
      (U ⟨z + e ν + e κ, μ⟩)⁻¹ * (U ⟨z + e ν, κ⟩)⁻¹ : unitary A)) : A) 1
  simp only [Units.val_mul] at htri hlow
  linarith

/-- **Companion 4 of the class on the intersecting plaquettes, at a GENERAL `w`: an edge contact
has no representative in the class** (reviews RV114 F3, RV117 A1 (iii), A3; coordinator ruling 38
item 2). A READING throughout: `IsRegularDecompositionMeets` is the reading R3 of CMP 109
(1.11)–(1.14) on the intersecting plaquettes. Under the hypotheses of
`norm_sub_one_le_of_edge_of_twistedField`, if `‖w - 1‖ ≥ 2 α₀ ξ² + e^{6 |ξ| α₁} - 1` (at `ξ ≥ 0`
the threshold of review RV117), then for every gauge `u : X → Aˣ` and every current `J`, NO
decomposition `(U, A′)` makes the transformed pair `u · (V, J)` a member of the class: (1.11) on
`⟨A, μ, κ⟩` and `⟨B, ν, κ⟩` and the twist bound `|A′| < α₁` (1.13) are incompatible with the
loop of `u · V`. -/
theorem not_isRegularDecompositionMeets_pairGaugeTransform_of_edge [Fintype ι]
    {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))} {Ξ : Set X} {μ ν κ : ι}
    (hμκ : μ < κ) (hνκ : ν < κ) {z : X} (hA : z + e ν ∈ Ξ) (hB : z + e μ ∈ Ξ)
    (hAκ : z + e ν + e κ ∈ Ξ) (hBκ : z + e μ + e κ ∈ Ξ) {V : LatticeLink X ι → Aˣ} {w : unitary A}
    (h1 : V ⟨z + e ν, μ⟩ = Unitary.toUnits w) (h2 : V ⟨z + e ν + e κ, μ⟩ = 1)
    (h3 : V ⟨z + e ν, κ⟩ = 1) (h4 : V ⟨z + e μ, ν⟩ = 1) (h5 : V ⟨z + e μ + e κ, ν⟩ = 1)
    (h6 : V ⟨z + e μ, κ⟩ = 1) {ξ α₀ α₁ γ₀ : ℝ} {side : ℕ} {b : ℝ}
    (hw : 2 * (α₀ * ξ ^ 2) + (Real.exp (6 * (|ξ| * α₁)) - 1) ≤ ‖(w : A) - 1‖) (u : X → Aˣ)
    (J : LatticeLink X ι → A) (U : LatticeLink X ι → unitary A) (A' : LatticeLink X ι → A) :
    ¬ IsRegularDecompositionMeets e G hG Ξ ξ α₀ α₁ γ₀ side b U A'
      (pairGaugeTransform e u (V, J)) := by
  rintro ⟨-, hdec, ⟨h11, -⟩, ⟨htw, -⟩, -, -⟩
  have H := norm_sub_one_le_of_edge_of_twistedField e hμκ hνκ hA hB hAκ hBκ h1 h2 h3 h4 h5 h6 u
    (fun l hl ↦ (hdec l hl).2) fun l hl ↦ (htw l hl).le
  have k₁ := h11 ⟨z + e ν, μ, κ, hμκ⟩ (Or.inl hA)
  have k₂ := h11 ⟨z + e μ, ν, κ, hνκ⟩ (Or.inl hB)
  linarith

end LatticeGauge
