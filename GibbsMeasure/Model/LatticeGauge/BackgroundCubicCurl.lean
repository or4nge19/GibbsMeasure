/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundQuarticRemainder
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianCurvature

/-!
# The cubic Wilson term at a background in covariant-curl form

At a unitary background `W` of any flux, the cubic part `T₄ - T₃` (`List.expProdTaylor`) of the
plaquette term `τ (∏ exp zₐ · W(∂p))` of the chart `exp (i Y) W` is read through the four
transported increments `R_p = (a₁, a₂, a₃, a₄)` of `p` (`curlIncrements`, rs19 (R4-2)), whose sum
is the covariant curl `T_p Y` (`covariantSquareCurl`), not through the carrier's generators
`z_p = i (a₃, a₄, Ad_P a₁, Ad_P a₂)` (`backgroundGenerators_squareWord_eq`), whose sum is the
linearised holonomy.

## Main statements

* `trace_expProdTaylor_four_sub_three_unitaryConj_rotate`: inside a cyclic trace, the last two
  generators `Ad_P v₁, Ad_P v₂` of a word based at `P` rotate to the front in the cubic part:
  `τ ((T₄ - T₃)[w₁, w₂, Ad_P v₁, Ad_P v₂] P) = τ ((T₄ - T₃)[v₁, v₂, w₁, w₂] P)` (research note
  rs70 (5.2)–(5.3); the degree-two analogue is `trace_expProdDeriv₂_unitaryConj_rotate`).
* `trace_cubicTerm_squareWord_eq` (**rs70 (5.4), background holonomy kept**): for a cyclic,
  star-invariant `τ` and a self-adjoint field `Y`,
  `τ ((T₄ - T₃)(z_p) W_p) = -τ (T_p Y · i K_p)/2 + τ ((T₄ - T₃)(i R_p) (W_p - 1))`,
  `K_p = f″(R_p) - (T_p Y)² = ∑_{a<b} [aₐ, a_b]`: the flat-trace cubic of the covariant curl plus
  a background-defect term.
* `exists_hasDerivAt_trace_cubicTerm_squareWord`: its derivative along a line at one plaquette
  (rs70 (3.1)–(3.3), (5.5)).
* `abs_deriv_cubicTerm_single_le_seminorm` (**reduction of rs70 (6.1)** to `D⋆(1_P K)`, by the
  covariant summation by parts `sum_trace_covariantSquareCurl_single_mul`): the derivative at the
  link `b` of `∑_{p ∈ P} τ ((T₄ - T₃)(z_p) W_p)` in the direction `z` is at most
  `ν z (‖D⋆(1_P K)(b)‖/2 + ∑_p n_p(b) (3 a ‖T_p Y‖ + 8 a² ‖W_p - 1‖))`.
* `norm_skewPlaquette_expProdDeriv₂_sub_unitaryConj_le` (rs70 (4.3)–(4.4)): the paired
  difference of `f″(R_p) - (T_p Y)²` across a link is at most `16 a g + 4 g²`
  (`expProdDeriv₂_curlIncrements_sub_eq`: `2 [Y₁, Y₄]` plus first-order terms).
* `abs_deriv_cubicTerm_single_le_of_stencil` (**rs70 (6.1)**, background holonomy kept, in
  lattice units, with the stencil bounds `a`, `g`, `δ` as hypotheses):
  `≤ ν z ((d - 1)(20 a g + 2 g² + 16 δ a²) + 6 a² β)`, `β` the boundary count of `b` in `P`;
  for `U(n)` with the trace norm, the gradient (`existsUnique_re_trace_mul_eq_deriv_cubicTerm`)
  and twice it for its traceless part: `norm_le_of_re_trace_mul_eq_deriv_cubicTerm`; on a full
  star at scale `s` (`a = r/s`, `g = r/s²`, `δ = κ/s²`) `≤ (22 + 16 κ)(d - 1) r² s⁻³`
  (`norm_le_of_re_trace_mul_eq_deriv_cubicTerm_of_scale`, the scale form of rs70 (5.8) for the
  holonomy-kept cubic, NOT rs70's flat-trace object).
* `abs_deriv_flatCubicTerm_single_le_of_stencil` (**rs70 (6.1) for its native flat-trace cubic**
  `τ ((T₄ - T₃)(z_p))`, without the background holonomy): `≤ ν z ((d - 1)(20 a g + 2 g² +
  32 δ a²) + 6 a² β)`; for `U(n)` `norm_le_of_re_trace_mul_eq_deriv_flatCubicTerm`, and on a full
  star at scale `s` `≤ (22 + 32 κ)(d - 1) r² s⁻³`
  (`norm_le_of_re_trace_mul_eq_deriv_flatCubicTerm_of_scale`, rs70 (5.8) with `22` for `30`).
* `abs_deriv_cubicTerm_single_le_of_norm_le` (**rs75 (5.1)**, the crude marked-cubic bound on any
  plaquette set, holonomy kept): `≤ 16 (d - 1) a² ν z` for `‖Y‖ ≤ a` on the plaquettes of `P`
  through `b`; for `U(n)` `norm_le_of_re_trace_mul_eq_deriv_cubicTerm_of_norm_le` (traceless
  `32 (d - 1) a²`). Its instance on the contained selection of `domainWilsonAction` with the Landau
  chart bounds is `norm_le_of_re_trace_mul_eq_deriv_cubicTerm_of_isChartRegular`
  (`LargeField/DomainCubicTerm.lean`).

The statement of rs70 (6.1) on the source chart (identification of the outer exterior data,
rs70 §7.2, §10 (7), rs75, rs77) is not proved here (Divergences row CMP102b-P4-C4).
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-- **The cyclic rotation of the cubic part** (research note rs70 (5.2)–(5.3)): inside a cyclic
trace, the generators `Ad_P v₁`, `Ad_P v₂` at the end of a word based at `P` rotate to the front:
`τ ((T₄ - T₃)[w₁, w₂, Ad_P v₁, Ad_P v₂] P) = τ ((T₄ - T₃)[v₁, v₂, w₁, w₂] P)`. -/
theorem trace_expProdTaylor_four_sub_three_unitaryConj_rotate (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (P : unitary A) (w₁ w₂ v₁ v₂ : A) :
    τ ((List.expProdTaylor 4 [w₁, w₂, unitaryConj P v₁, unitaryConj P v₂] -
        List.expProdTaylor 3 [w₁, w₂, unitaryConj P v₁, unitaryConj P v₂]) * P) =
      τ ((List.expProdTaylor 4 [v₁, v₂, w₁, w₂] - List.expProdTaylor 3 [v₁, v₂, w₁, w₂]) * P) := by
  have hPP : star (P : A) * P = 1 := Unitary.coe_star_mul_self P
  have k (Z v : A) : τ (Z * unitaryConj P v * P) = τ (v * Z * P) := by
    rw [unitaryConj_apply, show Z * (P * v * star (P : A)) * P = Z * P * v by
      rw [mul_assoc, mul_assoc, mul_assoc, hPP, mul_one, ← mul_assoc]]
    rw [hτ (Z * P) v, mul_assoc]
  simp only [List.expProdTaylor_four_sub_three_cons, List.expProdDeriv₂, List.sum_cons,
    List.sum_nil, List.expProdTaylor_nil, OfNat.ofNat_ne_zero, ↓reduceIte, sub_self, add_zero,
    mul_zero, zero_add, mul_add, add_mul, smul_mul_assoc, map_add, map_smul, ← mul_assoc, k,
    smul_eq_mul]
  ring

/-- A seminorm of the sum of a list is at most the sum of the seminorms. -/
theorem seminorm_list_sum_map_le (ν : Seminorm ℂ A) {β : Type*} (f : β → A) (L : List β) :
    ν (L.map f).sum ≤ (L.map fun q ↦ ν (f q)).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (map_add_le_add ν _ _).trans (add_le_add_right ih _)

/-- The sum of a line of generators has derivative the sum of the directions. -/
theorem hasDerivAt_list_sum_map_line (L : List (A × A)) :
    HasDerivAt (fun t : ℝ ↦ (L.map fun q ↦ q.1 + t • q.2).sum) (L.map fun q ↦ q.2).sum 0 := by
  have e : (fun t : ℝ ↦ (L.map fun q ↦ q.1 + t • q.2).sum) =
      fun t ↦ (L.map fun q ↦ q.1).sum + t • (L.map fun q ↦ q.2).sum := by
    funext t
    rw [List.sum_map_add, List.smul_sum, List.map_map]
    rfl
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (L.map fun q ↦ q.2).sum).const_add
    (L.map fun q ↦ q.1).sum

/-- **The commutator part along a line** (the derivative of `K_p` in research note rs70 (3.1)):
for pairs `(xᵢ, hᵢ)` with `‖xᵢ‖ ≤ a`, the commutator part
`C(t) = f″(x + t h) - (∑ (x + t h))² = ∑_{i<j} [xᵢ + t hᵢ, xⱼ + t hⱼ]` has a derivative `C'` at
`0` with `ν C' ≤ 2 (m - 1) a ∑ ν hᵢ`, `m` the number of pairs, for a seminorm with
`ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`: each `hᵢ` meets the `m - 1` other generators in two
products. -/
theorem exists_hasDerivAt_expProdDeriv₂_sub_line {ν : Seminorm ℂ A}
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) {a : ℝ}
    (L : List (A × A)) (hL : ∀ q ∈ L, ‖q.1‖ ≤ a) :
    ∃ C' : A, HasDerivAt (fun t : ℝ ↦ List.expProdDeriv₂ (L.map fun q ↦ q.1 + t • q.2) -
        (L.map fun q ↦ q.1 + t • q.2).sum * (L.map fun q ↦ q.1 + t • q.2).sum) C' 0 ∧
      ν C' ≤ 2 * ((L.length - 1 : ℕ) : ℝ) * a * (L.map fun q ↦ ν q.2).sum := by
  induction L with
  | nil =>
    refine ⟨0, ?_, by simp⟩
    simpa [List.expProdDeriv₂] using hasDerivAt_const (0 : ℝ) (0 : A)
  | cons q L ih =>
    obtain ⟨C', hC', hν⟩ := ih fun r hr ↦ hL r (List.mem_cons_of_mem _ hr)
    have hq : ‖q.1‖ ≤ a := hL q List.mem_cons_self
    have hS := hasDerivAt_list_sum_map_line L
    have hx : HasDerivAt (fun t : ℝ ↦ q.1 + t • q.2) q.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q.2).const_add q.1
    have h0 : (L.map fun q ↦ q.1 + (0 : ℝ) • q.2) = L.map fun q ↦ q.1 := by simp
    refine ⟨q.2 * (L.map fun q ↦ q.1).sum + q.1 * (L.map fun q ↦ q.2).sum -
      ((L.map fun q ↦ q.2).sum * q.1 + (L.map fun q ↦ q.1).sum * q.2) + C', ?_, ?_⟩
    · have e (t : ℝ) := expProdDeriv₂_sub_sum_mul_sum_eq (q.1 + t • q.2)
        (L.map fun q ↦ q.1 + t • q.2)
      simp only [List.map_cons]
      simp only [e]
      have := ((hx.fun_mul hS).fun_sub (hS.fun_mul hx)).fun_add hC'
      simpa only [zero_smul, add_zero, h0] using this
    · have hSn : ‖(L.map fun q ↦ q.1).sum‖ ≤ L.length * a :=
        List.norm_sum_map_le_length_mul L _ fun r hr ↦ hL r (List.mem_cons_of_mem _ hr)
      have hSν : ν (L.map fun q ↦ q.2).sum ≤ (L.map fun q ↦ ν q.2).sum :=
        seminorm_list_sum_map_le ν _ L
      have ha : 0 ≤ a := (norm_nonneg _).trans hq
      have hν0 : 0 ≤ ν q.2 := apply_nonneg ν _
      have hsum : 0 ≤ (L.map fun q ↦ ν q.2).sum :=
        List.sum_nonneg fun x hx ↦ by
          obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
          exact apply_nonneg ν _
      have h1 := (hr q.2 (L.map fun q ↦ q.1).sum).trans (mul_le_mul_of_nonneg_left hSn hν0)
      have h2 := (hl q.1 (L.map fun q ↦ q.2).sum).trans
        (mul_le_mul hq hSν (apply_nonneg ν _) ha)
      have h3 := (hr (L.map fun q ↦ q.2).sum q.1).trans (mul_le_mul hSν hq (norm_nonneg _) hsum)
      have h4 := (hl (L.map fun q ↦ q.1).sum q.2).trans
        (mul_le_mul_of_nonneg_right hSn hν0)
      have hlen : ((L.length - 1 : ℕ) : ℝ) + 1 ≤ L.length ∨ L = [] := by
        rcases L with _ | ⟨r, L⟩
        · exact Or.inr rfl
        · left; simp
      simp only [List.length_cons, Nat.add_sub_cancel, List.map_cons, List.sum_cons]
      calc ν (q.2 * (L.map fun q ↦ q.1).sum + q.1 * (L.map fun q ↦ q.2).sum -
            ((L.map fun q ↦ q.2).sum * q.1 + (L.map fun q ↦ q.1).sum * q.2) + C')
          ≤ ν (q.2 * (L.map fun q ↦ q.1).sum) + ν (q.1 * (L.map fun q ↦ q.2).sum) +
            (ν ((L.map fun q ↦ q.2).sum * q.1) + ν ((L.map fun q ↦ q.1).sum * q.2)) + ν C' :=
          (map_add_le_add ν _ _).trans (add_le_add_left ((map_sub_le_add ν _ _).trans
            (add_le_add (map_add_le_add ν _ _) (map_add_le_add ν _ _))) _)
        _ ≤ 2 * L.length * a * ν q.2 + 2 * a * (L.map fun q ↦ ν q.2).sum +
            2 * ((L.length - 1 : ℕ) : ℝ) * a * (L.map fun q ↦ ν q.2).sum := by
          nlinarith
        _ ≤ 2 * (L.length : ℝ) * a * (ν q.2 + (L.map fun q ↦ ν q.2).sum) := by
          rcases hlen with hlen | rfl
          · nlinarith [mul_nonneg ha hsum]
          · simp

/-- The commutator part of four generators bounded by `a` is at most `12 a²`: six commutators,
each at most `2 a²`. -/
theorem norm_expProdDeriv₂_four_sub_sum_mul_sum_le {x₁ x₂ x₃ x₄ : A} {a : ℝ} (h₁ : ‖x₁‖ ≤ a)
    (h₂ : ‖x₂‖ ≤ a) (h₃ : ‖x₃‖ ≤ a) (h₄ : ‖x₄‖ ≤ a) :
    ‖List.expProdDeriv₂ [x₁, x₂, x₃, x₄] - [x₁, x₂, x₃, x₄].sum * [x₁, x₂, x₃, x₄].sum‖ ≤
      12 * a ^ 2 := by
  have e : List.expProdDeriv₂ [x₁, x₂, x₃, x₄] - [x₁, x₂, x₃, x₄].sum * [x₁, x₂, x₃, x₄].sum =
      (x₁ * x₂ - x₂ * x₁) + (x₁ * x₃ - x₃ * x₁) + (x₁ * x₄ - x₄ * x₁) + (x₂ * x₃ - x₃ * x₂) +
        (x₂ * x₄ - x₄ * x₂) + (x₃ * x₄ - x₄ * x₃) := by
    simp only [List.expProdDeriv₂, List.sum_cons, List.sum_nil]
    noncomm_ring
  have ha : 0 ≤ a := (norm_nonneg _).trans h₁
  have k {x y : A} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) : ‖x * y - y * x‖ ≤ 2 * a ^ 2 :=
    (norm_mul_sub_mul_le x y).trans (by nlinarith [norm_nonneg x, norm_nonneg y])
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  have := k h₁ h₂; have := k h₁ h₃; have := k h₁ h₄; have := k h₂ h₃; have := k h₂ h₄
  have := k h₃ h₄
  have := norm_add_le (x₁ * x₂ - x₂ * x₁) (x₁ * x₃ - x₃ * x₁)
  have := norm_add_le (x₁ * x₂ - x₂ * x₁ + (x₁ * x₃ - x₃ * x₁)) (x₁ * x₄ - x₄ * x₁)
  have := norm_add_le (x₁ * x₂ - x₂ * x₁ + (x₁ * x₃ - x₃ * x₁) + (x₁ * x₄ - x₄ * x₁))
    (x₂ * x₃ - x₃ * x₂)
  linarith

/-- **The paired difference of two transported commutators** (research note rs70 (4.3)): for a
unitary `u`, `‖B‖, ‖A₋‖ ≤ a`, `‖Ad_u A - A₋‖, ‖Ad_u B - B₋‖ ≤ g` and `‖E‖, ‖E₋‖ ≤ c`,
`‖(2 [A, B] + E) - Ad_u⁻¹ (2 [A₋, B₋] + E₋)‖ ≤ 8 a g + 2 c`. -/
theorem norm_two_commutator_add_sub_unitaryConj_inv_le (u : unitary A) {A' B' Am Bm E Em : A}
    {a g c : ℝ} (hB : ‖B'‖ ≤ a) (hAm : ‖Am‖ ≤ a) (hA : ‖unitaryConj u A' - Am‖ ≤ g)
    (hB' : ‖unitaryConj u B' - Bm‖ ≤ g) (hE : ‖E‖ ≤ c) (hEm : ‖Em‖ ≤ c) :
    ‖((2 : ℝ) • (A' * B' - B' * A') + E) -
        unitaryConj u⁻¹ ((2 : ℝ) • (Am * Bm - Bm * Am) + Em)‖ ≤ 8 * a * g + 2 * c := by
  have hu : star (u : A) * u = 1 := Unitary.coe_star_mul_self u
  have hm (x y : A) : unitaryConj u (x * y) = unitaryConj u x * unitaryConj u y := by
    simp only [unitaryConj_apply]
    calc (u : A) * (x * y) * star (u : A) = (u : A) * x * (star (u : A) * u) * y * star (u : A) :=
          by rw [hu, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have hui (z : A) : unitaryConj u (unitaryConj u⁻¹ z) = z := by
    simpa using unitaryConj_inv_unitaryConj u⁻¹ z
  rw [← norm_unitaryConj_apply u, map_sub, hui]
  have e : unitaryConj u ((2 : ℝ) • (A' * B' - B' * A') + E) -
      ((2 : ℝ) • (Am * Bm - Bm * Am) + Em) =
      (2 : ℝ) • ((unitaryConj u A' - Am) * unitaryConj u B' -
          unitaryConj u B' * (unitaryConj u A' - Am) +
        (Am * (unitaryConj u B' - Bm) - (unitaryConj u B' - Bm) * Am)) +
        (unitaryConj u E - Em) := by
    rw [map_add, map_smul, map_sub, hm, hm]
    simp only [two_smul]
    noncomm_ring
  rw [e]
  have k1 := norm_mul_sub_mul_le (unitaryConj u A' - Am) (unitaryConj u B')
  have k2 := norm_mul_sub_mul_le Am (unitaryConj u B' - Bm)
  rw [norm_unitaryConj_apply] at k1
  have hg : 0 ≤ g := (norm_nonneg _).trans hA
  have ha : 0 ≤ a := (norm_nonneg _).trans hB
  have p1 : ‖unitaryConj u A' - Am‖ * ‖B'‖ ≤ g * a := mul_le_mul hA hB (norm_nonneg _) hg
  have p2 : ‖Am‖ * ‖unitaryConj u B' - Bm‖ ≤ a * g := mul_le_mul hAm hB' (norm_nonneg _) ha
  have hX := norm_add_le ((unitaryConj u A' - Am) * unitaryConj u B' -
    unitaryConj u B' * (unitaryConj u A' - Am)) (Am * (unitaryConj u B' - Bm) -
      (unitaryConj u B' - Bm) * Am)
  have hY := norm_sub_le (unitaryConj u E) Em
  rw [norm_unitaryConj_apply] at hY
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_two]
  linarith

variable [AddCommGroup X] [LinearOrder ι] (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- **The cubic plaquette term in covariant-curl form, background holonomy kept** (research note
rs70 (5.2)–(5.4)): for a cyclic, star-invariant `τ` and a self-adjoint field `Y`, with the
increments `R_p` of `p` (`curlIncrements`), `T_p Y = ∑ R_p` (`covariantSquareCurl`) and
`K_p = f″(R_p) - (T_p Y)² = ∑_{a<b} [aₐ, a_b]`,
`τ ((T₄ - T₃)(z_p) W_p) = -τ (T_p Y · i K_p)/2 + τ ((T₄ - T₃)(i R_p) (W_p - 1))`, `z_p` the
carrier's generators (`backgroundGenerators`) and `W_p` the plaquette holonomy. -/
theorem trace_cubicTerm_squareWord_eq (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hτs : ∀ a, τ (star a) = τ a) (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) :
    τ ((List.expProdTaylor 4 (backgroundGenerators e W Y p.site (squareWord p)) -
        List.expProdTaylor 3 (backgroundGenerators e W Y p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary A) : A)) =
      -τ (covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 *
          (I • (List.expProdDeriv₂ (curlIncrements e W Y p) -
            covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 *
              covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2))) / 2 +
        τ ((List.expProdTaylor 4 ((curlIncrements e W Y p).map (I • ·)) -
            List.expProdTaylor 3 ((curlIncrements e W Y p).map (I • ·))) *
          (((plaquetteHolonomy e W p : unitary A) : A) - 1)) := by
  have hrot : τ ((List.expProdTaylor 4 (backgroundGenerators e W Y p.site (squareWord p)) -
      List.expProdTaylor 3 (backgroundGenerators e W Y p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary A) : A)) =
      τ ((List.expProdTaylor 4 ((curlIncrements e W Y p).map (I • ·)) -
        List.expProdTaylor 3 ((curlIncrements e W Y p).map (I • ·))) *
          ((plaquetteHolonomy e W p : unitary A) : A)) := by
    rw [backgroundGenerators_squareWord_eq]
    simp only [List.map_cons, List.map_nil]
    rw [← unitaryConj_I_smul (plaquetteHolonomy e W p),
      ← unitaryConj_I_smul (plaquetteHolonomy e W p)]
    exact trace_expProdTaylor_four_sub_three_unitaryConj_rotate τ hτ _ _ _ _ _
  have hflat := neg_trace_expProdTaylor_four_sub_three_map_I_smul τ hτ hτs
    (isSelfAdjoint_of_mem_curlIncrements e W Y p)
  rw [sum_curlIncrements] at hflat
  rw [hrot, mul_sub, mul_one, map_sub]
  linarith

/-- The increments of `Y + t h` are those of `Y` plus `t` times those of `h`. -/
theorem curlIncrements_add_smul (Y h : LatticeLink X ι → selfAdjoint A) (t : ℝ)
    (p : LatticePlaquette X ι) :
    curlIncrements e W (Y + t • h) p =
      ((curlIncrements e W Y p).zip (curlIncrements e W h p)).map fun q ↦ q.1 + t • q.2 := by
  simp only [curlIncrements, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    Pi.add_apply, Pi.smul_apply, AddSubgroup.coe_add, selfAdjoint.val_smul, map_add, map_smul,
    neg_add, smul_neg]

/-- **The derivative of the cubic plaquette term along a line, in covariant-curl form** (research
note rs70 (3.1)–(3.3) and (5.5) at one plaquette): for `ν`, `τ` as in
`abs_deriv_cubicTerm_mul_sub_one_le_seminorm`, a cyclic, star-invariant `τ`, self-adjoint `Y`,
`h`, and increments of `Y` bounded by `a`, the derivative at `0` of
`t ↦ τ ((T₄ - T₃)(z_p(Y + t h)) W_p)` is `-(τ (T_p h · i K_p) + τ (T_p Y · i K'))/2 + D`, with
`K_p = f″(R_p) - (T_p Y)²`, `ν K' ≤ 6 a ∑ ν (R_p h)` (the derivative of `K_p`) and
`|D| ≤ ‖W_p - 1‖ (∑ ν (R_p h)) (∑ ‖R_p Y‖)²/2` (the background-defect term). -/
theorem exists_hasDerivAt_trace_cubicTerm_squareWord {ν : Seminorm ℂ A} (hν : Continuous ν)
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖)
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτs : ∀ a, τ (star a) = τ a)
    (hτν : ∀ a, |τ a| ≤ ν a) (Y h : LatticeLink X ι → selfAdjoint A) (p : LatticePlaquette X ι)
    {a : ℝ} (ha : ∀ r ∈ curlIncrements e W Y p, ‖r‖ ≤ a) :
    ∃ (C' : A) (D : ℝ), HasDerivAt (fun t : ℝ ↦ τ ((List.expProdTaylor 4
        (backgroundGenerators e W (Y + t • h) p.site (squareWord p)) - List.expProdTaylor 3
          (backgroundGenerators e W (Y + t • h) p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary A) : A)))
      (-(τ (covariantSquareCurl e W (fun l ↦ (h l : A)) p.site p.dir1 p.dir2 *
          (I • (List.expProdDeriv₂ (curlIncrements e W Y p) -
            covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 *
              covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2))) +
        τ (covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 * (I • C'))) / 2 +
          D) 0 ∧
      ν C' ≤ 6 * a * ((curlIncrements e W h p).map fun r ↦ ν r).sum ∧
      |D| ≤ ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
        ((curlIncrements e W h p).map fun r ↦ ν r).sum *
          ((curlIncrements e W Y p).map fun r ↦ ‖r‖).sum ^ 2 / 2 := by
  obtain ⟨L, hL⟩ : ∃ L, L = (curlIncrements e W Y p).zip (curlIncrements e W h p) := ⟨_, rfl⟩
  have hlen : (curlIncrements e W Y p).length = (curlIncrements e W h p).length := rfl
  have hfst : (L.map fun q ↦ q.1) = curlIncrements e W Y p := by
    rw [hL]; exact List.map_fst_zip hlen.le
  have hsnd : (L.map fun q ↦ q.2) = curlIncrements e W h p := by
    rw [hL]; exact List.map_snd_zip hlen.ge
  have h0 : (L.map fun q ↦ q.1 + (0 : ℝ) • q.2) = curlIncrements e W Y p := by
    simpa using hfst
  have hline (t : ℝ) : curlIncrements e W (Y + t • h) p = L.map fun q ↦ q.1 + t • q.2 := by
    rw [hL]; exact curlIncrements_add_smul e W Y h t p
  obtain ⟨L', hL'⟩ : ∃ L', L' = L.map fun q ↦ (I • q.1, I • q.2) := ⟨_, rfl⟩
  have hline' (t : ℝ) : (L.map fun q ↦ q.1 + t • q.2).map (I • ·) =
      L'.map fun q ↦ q.1 + t • q.2 := by
    rw [hL', List.map_map, List.map_map]
    exact List.map_congr_left fun q _ ↦ by simp [smul_add, smul_comm I t]
  have hf : (fun t : ℝ ↦ τ ((List.expProdTaylor 4
      (backgroundGenerators e W (Y + t • h) p.site (squareWord p)) - List.expProdTaylor 3
        (backgroundGenerators e W (Y + t • h) p.site (squareWord p))) *
      ((plaquetteHolonomy e W p : unitary A) : A))) = fun t ↦
      -τ ((L.map fun q ↦ q.1 + t • q.2).sum * (I • (List.expProdDeriv₂
        (L.map fun q ↦ q.1 + t • q.2) - (L.map fun q ↦ q.1 + t • q.2).sum *
          (L.map fun q ↦ q.1 + t • q.2).sum))) / 2 +
      τ ((List.expProdTaylor 4 (L'.map fun q ↦ q.1 + t • q.2) -
        List.expProdTaylor 3 (L'.map fun q ↦ q.1 + t • q.2)) *
          (((plaquetteHolonomy e W p : unitary A) : A) - 1)) := by
    funext t
    rw [trace_cubicTerm_squareWord_eq e W τ hτ hτs, ← sum_curlIncrements, hline, hline']
  obtain ⟨C', hC', hC'ν⟩ := exists_hasDerivAt_expProdDeriv₂_sub_line hl hr L
    fun q hq ↦ ha _ (hfst ▸ List.mem_map_of_mem hq)
  have hflat := ((τ.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_list_sum_map_line L).fun_mul (hC'.const_smul I))).neg).div_const 2
  have hD : HasDerivAt (fun t : ℝ ↦ τ ((List.expProdTaylor 4 (L'.map fun q ↦ q.1 + t • q.2) -
      List.expProdTaylor 3 (L'.map fun q ↦ q.1 + t • q.2)) *
        (((plaquetteHolonomy e W p : unitary A) : A) - 1)))
      (τ (deriv (fun t : ℝ ↦ List.expProdTaylor 4 (L'.map fun q ↦ q.1 + t • q.2) -
        List.expProdTaylor 3 (L'.map fun q ↦ q.1 + t • q.2)) 0 *
          (((plaquetteHolonomy e W p : unitary A) : A) - 1))) 0 :=
    τ.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((((List.differentiable_expProdTaylor_line 4 L').fun_sub
        (List.differentiable_expProdTaylor_line 3 L')) 0).hasDerivAt.mul_const _)
  refine ⟨C', τ (deriv (fun t : ℝ ↦ List.expProdTaylor 4 (L'.map fun q ↦ q.1 + t • q.2) -
    List.expProdTaylor 3 (L'.map fun q ↦ q.1 + t • q.2)) 0 *
      (((plaquetteHolonomy e W p : unitary A) : A) - 1)), ?_, ?_, ?_⟩
  · rw [hf]
    refine (hflat.add hD).congr_deriv ?_
    simp only [Pi.smul_apply, h0, hsnd, sum_curlIncrements, map_add]
  · refine hC'ν.trans_eq ?_
    have e0 : (L.map fun q ↦ ν q.2) = (curlIncrements e W h p).map fun r ↦ ν r := by
      rw [← hsnd, List.map_map]
      rfl
    have h4 : (curlIncrements e W h p).length = 4 := rfl
    rw [e0, hL, List.length_zip, hlen, min_self, h4]
    norm_num
  · rcases subsingleton_or_nontrivial A with hA | hA
    · rw [Subsingleton.elim (_ * _ : A) 0, map_zero, abs_zero]
      have h1 : 0 ≤ ((curlIncrements e W h p).map fun r ↦ ν r).sum :=
        List.sum_nonneg fun x hx ↦ by
          obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
          exact apply_nonneg ν _
      positivity
    have hB := List.seminorm_deriv_expProdTaylor_four_sub_three_line_le (ν.restrictScalars ℝ)
      hν hl hr L'
    simp only [Seminorm.coe_restrictScalars] at hB
    have e1 : (L'.map fun q ↦ ν q.2) = (curlIncrements e W h p).map fun r ↦ ν r := by
      rw [hL', List.map_map, ← hsnd, List.map_map]
      exact List.map_congr_left fun q _ ↦ by
        change ν (I • q.2) = ν q.2
        rw [map_smul_eq_mul, Complex.norm_I, one_mul]
    have e2 : (L'.map fun q ↦ ‖q.1‖) = (curlIncrements e W Y p).map fun r ↦ ‖r‖ := by
      rw [hL', List.map_map, ← hfst, List.map_map]
      exact List.map_congr_left fun q _ ↦ by simp [norm_smul]
    rw [e1, e2] at hB
    refine (hτν _).trans ((hr _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_right hB (norm_nonneg _)).trans_eq (by ring)

/-- **The commutator part of a plaquette in covariant differences** (research note rs70 (4.1),
in the order of the increments `R_p`): `f″(R_p) - (T_p Y)² - 2 [Y₁, Y₄] = [Y₁, v] + [u, Y₄] +
[u, v]`, `Y₁ = Y(x, μ)`, `Y₄ = Y(x, ν)`, with the covariant differences across the plaquette
`u = Ad_{W(x, μ)} Y(x + e μ, ν) - Y(x, ν)`, `v = Ad_{W(x, ν)} Y(x + e ν, μ) - Y(x, μ)`. -/
theorem expProdDeriv₂_curlIncrements_sub_eq (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) :
    List.expProdDeriv₂ (curlIncrements e W Y p) -
        covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 *
          covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 -
        (2 : ℝ) • ((Y ⟨p.site, p.dir1⟩ : A) * Y ⟨p.site, p.dir2⟩ -
          (Y ⟨p.site, p.dir2⟩ : A) * Y ⟨p.site, p.dir1⟩) =
      ((Y ⟨p.site, p.dir1⟩ : A) *
          (unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) - Y ⟨p.site, p.dir1⟩) -
        (unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) - Y ⟨p.site, p.dir1⟩) *
          Y ⟨p.site, p.dir1⟩) +
      ((unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) - Y ⟨p.site, p.dir2⟩) *
          Y ⟨p.site, p.dir2⟩ - (Y ⟨p.site, p.dir2⟩ : A) *
          (unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) - Y ⟨p.site, p.dir2⟩)) +
      ((unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) - Y ⟨p.site, p.dir2⟩) *
          (unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) - Y ⟨p.site, p.dir1⟩) -
        (unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) - Y ⟨p.site, p.dir1⟩) *
          (unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) -
            Y ⟨p.site, p.dir2⟩)) := by
  simp only [curlIncrements, List.expProdDeriv₂, List.sum_cons, List.sum_nil,
    covariantSquareCurl_apply, two_smul]
  noncomm_ring

/-- The bound `‖f″(R_p) - (T_p Y)² - 2 [Y₁, Y₄]‖ ≤ 4 a g + 2 g²` for `‖Y₁‖, ‖Y₄‖ ≤ a` and
covariant differences `u, v` across the plaquette bounded by `g` (rs70 (4.2) in the order of
`R_p`). -/
theorem norm_expProdDeriv₂_curlIncrements_sub_sub_le (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) {a g : ℝ} (h₁ : ‖(Y ⟨p.site, p.dir1⟩ : A)‖ ≤ a)
    (h₄ : ‖(Y ⟨p.site, p.dir2⟩ : A)‖ ≤ a)
    (hu : ‖unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) -
      (Y ⟨p.site, p.dir2⟩ : A)‖ ≤ g)
    (hv : ‖unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) -
      (Y ⟨p.site, p.dir1⟩ : A)‖ ≤ g) :
    ‖List.expProdDeriv₂ (curlIncrements e W Y p) -
        covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 *
          covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 -
        (2 : ℝ) • ((Y ⟨p.site, p.dir1⟩ : A) * Y ⟨p.site, p.dir2⟩ -
          (Y ⟨p.site, p.dir2⟩ : A) * Y ⟨p.site, p.dir1⟩)‖ ≤ 4 * a * g + 2 * g ^ 2 := by
  rw [expProdDeriv₂_curlIncrements_sub_eq]
  have k1 := norm_mul_sub_mul_le (Y ⟨p.site, p.dir1⟩ : A)
    (unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) - Y ⟨p.site, p.dir1⟩)
  have k2 := norm_mul_sub_mul_le
    (unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) - Y ⟨p.site, p.dir2⟩)
    (Y ⟨p.site, p.dir2⟩ : A)
  have k3 := norm_mul_sub_mul_le
    (unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) - Y ⟨p.site, p.dir2⟩)
    (unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) - Y ⟨p.site, p.dir1⟩)
  have hg : 0 ≤ g := (norm_nonneg _).trans hu
  have m1 := mul_le_mul h₁ hv (norm_nonneg _) ((norm_nonneg _).trans h₁)
  have m2 := mul_le_mul hu h₄ (norm_nonneg _) hg
  have m3 := mul_le_mul hu hv (norm_nonneg _) hg
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  nlinarith

/-- `‖f″(R_p) - (T_p Y)²‖ ≤ 12 a²` when the increments of `p` are bounded by `a` (rs70 (4.2):
six commutators). -/
theorem norm_expProdDeriv₂_curlIncrements_sub_le (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) {a : ℝ} (ha : ∀ r ∈ curlIncrements e W Y p, ‖r‖ ≤ a) :
    ‖List.expProdDeriv₂ (curlIncrements e W Y p) -
        covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 *
          covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2‖ ≤ 12 * a ^ 2 := by
  rw [← sum_curlIncrements]
  exact norm_expProdDeriv₂_four_sub_sum_mul_sum_le (ha _ (by simp [curlIncrements]))
    (ha _ (by simp [curlIncrements])) (ha _ (by simp [curlIncrements]))
    (ha _ (by simp [curlIncrements]))

omit [AddCommGroup X] [LinearOrder ι] in
theorem two_smul_commutator_add_neg_sub (a b F : A) :
    (2 : ℝ) • (a * b - b * a) + -(F - (2 : ℝ) • (b * a - a * b)) = -F := by
  rw [smul_sub, smul_sub]
  abel

/-- **The paired difference of the commutator part across a link** (research note rs70 (4.3),
(4.4)): for the link `(x, μ)` and a direction `ν ≠ μ`, with `F_p = f″(R_p) - (T_p Y)²` and `F̃` its
oriented extension (`skewPlaquette`),
`‖F̃(x; μ, ν) - Ad_{W(x - e ν, ν)}⁻¹ F̃(x - e ν; μ, ν)‖ ≤ 16 a g + 4 g²` when the field values
`Y(x, μ), Y(x, ν), Y(x - e ν, μ), Y(x - e ν, ν)` are bounded by `a` and five covariant
differences by `g`: the two cross differences of each square through the link (`h₁`–`h₄`) and
`Ad_{W(x - e ν, ν)} Y(x, ν) - Y(x - e ν, ν)` (`h₅`). -/
theorem norm_skewPlaquette_expProdDeriv₂_sub_unitaryConj_le
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) {μ ν : ι} (hμν : μ ≠ ν) {a g : ℝ}
    (hxμ : ‖(Y ⟨x, μ⟩ : A)‖ ≤ a) (hxν : ‖(Y ⟨x, ν⟩ : A)‖ ≤ a)
    (hyμ : ‖(Y ⟨x - e ν, μ⟩ : A)‖ ≤ a) (hyν : ‖(Y ⟨x - e ν, ν⟩ : A)‖ ≤ a)
    (h₁ : ‖unitaryConj (W ⟨x, μ⟩) (Y ⟨x + e μ, ν⟩) - (Y ⟨x, ν⟩ : A)‖ ≤ g)
    (h₂ : ‖unitaryConj (W ⟨x, ν⟩) (Y ⟨x + e ν, μ⟩) - (Y ⟨x, μ⟩ : A)‖ ≤ g)
    (h₃ : ‖unitaryConj (W ⟨x - e ν, μ⟩) (Y ⟨x - e ν + e μ, ν⟩) - (Y ⟨x - e ν, ν⟩ : A)‖ ≤ g)
    (h₄ : ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, μ⟩) - (Y ⟨x - e ν, μ⟩ : A)‖ ≤ g)
    (h₅ : ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, ν⟩) - (Y ⟨x - e ν, ν⟩ : A)‖ ≤ g) :
    ‖skewPlaquette (fun p ↦ List.expProdDeriv₂ (curlIncrements e W Y p) -
        covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 *
          covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2) x μ ν -
      unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (skewPlaquette (fun p ↦
        List.expProdDeriv₂ (curlIncrements e W Y p) -
          covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 *
            covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2) (x - e ν) μ ν)‖ ≤
      16 * a * g + 4 * g ^ 2 := by
  have hs : x - e ν + e ν = x := sub_add_cancel x (e ν)
  have h₄' : ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x - e ν + e ν, μ⟩) - (Y ⟨x - e ν, μ⟩ : A)‖ ≤ g := by
    rwa [hs]
  rcases lt_or_gt_of_ne hμν with h | h
  · have E₁ := norm_expProdDeriv₂_curlIncrements_sub_sub_le e W Y ⟨x, μ, ν, h⟩ hxμ hxν h₁ h₂
    have E₂ := norm_expProdDeriv₂_curlIncrements_sub_sub_le e W Y ⟨x - e ν, μ, ν, h⟩ hyμ hyν h₃
      h₄'
    dsimp only at E₁ E₂
    have key := norm_two_commutator_add_sub_unitaryConj_inv_le (W ⟨x - e ν, ν⟩) hxν hyμ h₄ h₅
      E₁ E₂
    rw [add_sub_cancel, add_sub_cancel] at key
    simp only [skewPlaquette, dite_eq_left h]
    linarith
  · have E₁ := norm_expProdDeriv₂_curlIncrements_sub_sub_le e W Y ⟨x, ν, μ, h⟩ hxν hxμ h₂ h₁
    have E₂ := norm_expProdDeriv₂_curlIncrements_sub_sub_le e W Y ⟨x - e ν, ν, μ, h⟩ hyν hyμ h₄'
      h₃
    dsimp only at E₁ E₂
    rw [← norm_neg] at E₁ E₂
    have key := norm_two_commutator_add_sub_unitaryConj_inv_le (W ⟨x - e ν, ν⟩) hxν hyμ h₄ h₅
      E₁ E₂
    rw [two_smul_commutator_add_neg_sub, two_smul_commutator_add_neg_sub] at key
    simp only [skewPlaquette, dite_eq_right (not_lt.2 h.le), dite_eq_left h]
    linarith

/-- The links of the square word of a plaquette `(x; μ, ν)`: `(x, μ)`, `(x + e μ, ν)`,
`(x + e ν, μ)`, `(x, ν)`. -/
theorem pathLinks_squareWord (p : LatticePlaquette X ι) :
    pathLinks e p.site (squareWord p) = [⟨p.site, p.dir1⟩, ⟨p.site + e p.dir1, p.dir2⟩,
      ⟨p.site + e p.dir2, p.dir1⟩, ⟨p.site, p.dir2⟩] := by
  obtain ⟨x, μ, ν, h⟩ := p
  have hs₁ : x + e μ + e ν - e μ = x + e ν := by abel
  have hs₂ : x + e ν - e ν = x := by abel
  simp only [squareWord, pathLinks, stepLink, stepTarget, ↓reduceIte, Bool.false_eq_true, hs₁,
    hs₂]

/-- The `ν`-mass of the increments of `Pi.single b z` on a plaquette is at most `ν z` times the
number of occurrences of `b` on its boundary. -/
theorem sum_seminorm_curlIncrements_single_le [DecidableEq X] {ν : Seminorm ℂ A}
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖)
    (b : LatticeLink X ι) (z : selfAdjoint A) (p : LatticePlaquette X ι) :
    ((curlIncrements e W (Pi.single b z : LatticeLink X ι → selfAdjoint A) p).map
        fun r ↦ ν r).sum ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) := by
  rw [← sum_seminorm_single ν b z, pathLinks_squareWord]
  simp only [curlIncrements, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, map_neg_eq_map]
  have h1 := seminorm_unitaryConj_apply_le hl hr (W ⟨p.site, p.dir2⟩)
    ((Pi.single b z : LatticeLink X ι → selfAdjoint A) ⟨p.site + e p.dir2, p.dir1⟩ : A)
  have h2 := seminorm_unitaryConj_apply_le hl hr (W ⟨p.site, p.dir1⟩)
    ((Pi.single b z : LatticeLink X ι → selfAdjoint A) ⟨p.site + e p.dir1, p.dir2⟩ : A)
  linarith

/-- **The derivative of a plaquette sum in the direction of one link, by summation by parts**
(research note rs70 (2.2), (3.2)): on a finite lattice, for a cyclic `τ`, the pairing of the
covariant curl of `Pi.single b z` with a plaquette field `F` over `P` is
`τ (z · D⋆(1_P F)(b))`. -/
theorem sum_trace_covariantSquareCurl_single_mul [Finite X] [DecidableEq X] [Fintype ι]
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι))
    (b : LatticeLink X ι) (z : selfAdjoint A) (F : LatticePlaquette X ι → A) :
    ∑ p ∈ P, τ (covariantSquareCurl e W
        (fun l ↦ ((Pi.single b z : LatticeLink X ι → selfAdjoint A) l : A)) p.site p.dir1 p.dir2 *
        F p) =
      τ ((z : A) * covariantCurlAdjoint e W (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) • F p) b) := by
  have := Fintype.ofFinite X
  have hs : (fun l ↦ ((Pi.single b z : LatticeLink X ι → selfAdjoint A) l : A)) =
      Pi.single b (z : A) := funext fun l ↦ by
    by_cases hl : l = b
    · subst hl; simp
    · simp [hl]
  have hB := sum_bilinear_covariantExtCurl e W ((LinearMap.mul ℝ A).compr₂ (τ : A →ₗ[ℝ] ℝ))
    (fun u v w ↦ by
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', ContinuousLinearMap.coe_coe,
        unitaryConj_apply]
      have hu : star (u : A) * u = 1 := Unitary.coe_star_mul_self u
      have e : (u : A) * v * star (u : A) * ((u : A) * w * star (u : A)) =
          (u : A) * (v * w * star (u : A)) := by
        calc _ = (u : A) * v * (star (u : A) * u) * w * star (u : A) := by
              simp only [mul_assoc]
          _ = _ := by rw [hu, mul_one]; simp only [mul_assoc]
      rw [e, hτ, mul_assoc, hu, mul_one])
    (Pi.single b (z : A)) (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) • F p)
  simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', ContinuousLinearMap.coe_coe] at hB
  rw [Fintype.sum_eq_single b fun l hl ↦ by rw [Pi.single_eq_of_ne hl, zero_mul, map_zero],
    Pi.single_eq_same] at hB
  rw [hs, ← hB, ← Finset.sum_subset (Finset.subset_univ P) fun p _ hp ↦ by
    rw [ite_eq_right hp, zero_smul, mul_zero, map_zero]]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [ite_eq_left hp, one_smul, covariantExtCurl_apply]

omit [AddCommGroup X] [LinearOrder ι] in
/-- `|∑ (-(x + y)/2 + d)| ≤ |∑ x|/2 + ∑ (|y|/2 + |d|)`. -/
theorem abs_sum_neg_add_div_two_add_le {β : Type*} (s : Finset β) (x y d : β → ℝ) :
    |∑ p ∈ s, (-(x p + y p) / 2 + d p)| ≤ |∑ p ∈ s, x p| / 2 + ∑ p ∈ s, (|y p| / 2 + |d p|) := by
  have e : ∑ p ∈ s, (-(x p + y p) / 2 + d p) =
      -(∑ p ∈ s, x p) / 2 + ∑ p ∈ s, (-(y p) / 2 + d p) := by
    rw [Finset.sum_congr rfl fun p _ ↦ show -(x p + y p) / 2 + d p =
      -(x p) / 2 + (-(y p) / 2 + d p) by ring, Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib, Finset.sum_div]
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add (le_of_eq (by rw [abs_div, abs_neg, abs_two])) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  exact (abs_add_le _ _).trans (le_of_eq (by rw [abs_div, abs_neg, abs_two]))

/-- **The derivative of the cubic Wilson term at one link, by covariant summation by parts**
(research note rs70 (3.3), (4.5), (5.5)–(5.6), background holonomy kept; reduction of rs70 (6.1)
to the codifferential of `1_P K`): on a finite lattice, for `ν`, `τ` as in
`exists_hasDerivAt_trace_cubicTerm_squareWord`, a finite plaquette set `P`, a self-adjoint `Y`
whose increments are bounded by `a` on the plaquettes of `P` through `b`, and a background of any
flux, the derivative in the direction `z` at `b` of `∑_{p ∈ P} τ ((T₄ - T₃)(z_p) W_p)` is at most
`ν z (‖D⋆(1_P K)(b)‖/2 + ∑_{p ∈ P} n_p(b) (3 a ‖T_p Y‖ + 8 a² ‖W_p - 1‖))`, `K_p = i (f″(R_p) -
(T_p Y)²)` and `n_p(b)` the number of occurrences of `b` on the boundary of `p`. The power of the
lattice spacing that a direct bound loses sits in `D⋆(1_P K)`, a sum of paired differences
(`covariantCurlAdjoint_smul_eq_paired_add_boundary`). -/
theorem abs_deriv_cubicTerm_single_le_seminorm [Finite X] [DecidableEq X] [Fintype ι]
    {ν : Seminorm ℂ A} (hν : Continuous ν)
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖)
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτs : ∀ a, τ (star a) = τ a)
    (hτν : ∀ a, |τ a| ≤ ν a) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint A) (b : LatticeLink X ι) {a : ℝ}
    (ha : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ∀ r ∈ curlIncrements e W Y p, ‖r‖ ≤ a) (z : selfAdjoint A) :
    |deriv (fun t : ℝ ↦ ∑ p ∈ P, τ ((List.expProdTaylor 4 (backgroundGenerators e W
        (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint A)) p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators e W
            (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint A)) p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary A) : A))) 0| ≤
      ν (z : A) * (‖covariantCurlAdjoint e W (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) •
          (I • (List.expProdDeriv₂ (curlIncrements e W Y p) -
            covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 *
              covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2))) b‖ / 2 +
        ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).count b : ℝ) *
          (3 * a * ‖covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2‖ +
            8 * a ^ 2 * ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖)) := by
  classical
  have hνz := apply_nonneg ν (z : A)
  have hsn (p : LatticePlaquette X ι) : 0 ≤ ((curlIncrements e W Y p).map fun r ↦ ‖r‖).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      exact norm_nonneg _
  have hap (p : LatticePlaquette X ι) : ∀ r ∈ curlIncrements e W Y p,
      ‖r‖ ≤ if p ∈ P ∧ b ∈ pathLinks e p.site (squareWord p) then a
        else ((curlIncrements e W Y p).map fun r ↦ ‖r‖).sum := fun r hr ↦ by
    split_ifs with h
    · exact ha p h.1 h.2 r hr
    · exact List.single_le_sum (fun x hx ↦ by
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
        exact norm_nonneg _) _ (List.mem_map_of_mem hr)
  choose C' D hd hC hD using fun p ↦ exists_hasDerivAt_trace_cubicTerm_squareWord e W hν hl hr
    τ hτ hτs hτν Y (Pi.single b z) p (hap p)
  rw [(HasDerivAt.fun_sum fun p _ ↦ hd p).deriv]
  refine (abs_sum_neg_add_div_two_add_le P _ _ _).trans ?_
  rw [sum_trace_covariantSquareCurl_single_mul e W τ hτ P b z, mul_add, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun p hp ↦ ?_)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((hτν _).trans (hr _ _)) (by norm_num)
  have hcnt := sum_seminorm_curlIncrements_single_le e W hl hr b z p
  have hs0 : 0 ≤ ((curlIncrements e W (Pi.single b z : LatticeLink X ι → selfAdjoint A) p).map
      fun r ↦ ν r).sum := List.sum_nonneg fun x hx ↦ by
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    exact apply_nonneg ν _
  have hy : |τ (covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 * (I • C' p))| ≤
      ‖covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2‖ * ν (C' p) := by
    refine (hτν _).trans ((hl _ _).trans_eq ?_)
    rw [map_smul_eq_mul, Complex.norm_I, one_mul]
  have hT := norm_nonneg (covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2)
  have hW := norm_nonneg (((plaquetteHolonomy e W p : unitary A) : A) - 1)
  by_cases hb : b ∈ pathLinks e p.site (squareWord p)
  · have hif : (p ∈ P ∧ b ∈ pathLinks e p.site (squareWord p)) := ⟨hp, hb⟩
    have hCp := hC p
    rw [ite_eq_left hif] at hCp
    have h4 : ((curlIncrements e W Y p).map fun r ↦ ‖r‖).sum ≤ 4 * a := by
      have hlen4 : (curlIncrements e W Y p).length = 4 := rfl
      have := List.norm_sum_map_le_length_mul (curlIncrements e W Y p) (fun r ↦ ‖r‖)
        (C := a) fun r hr ↦ by simpa using ha p hp hb r hr
      rw [hlen4] at this
      simpa [abs_of_nonneg (hsn p)] using this
    have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha p hp hb _ (List.mem_cons_self ..))
    have hsq : ((curlIncrements e W Y p).map fun r ↦ ‖r‖).sum ^ 2 ≤ (4 * a) ^ 2 :=
      pow_le_pow_left₀ (hsn p) h4 2
    have hc0 : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) :=
      mul_nonneg (Nat.cast_nonneg _) hνz
    have hD' : |D p| ≤ ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
        (((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A)) * (4 * a) ^ 2 / 2 := by
      refine (hD p).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hcnt hW) hsq (sq_nonneg _)
        (mul_nonneg hW hc0)
    have hC'' : ν (C' p) ≤ 6 * a *
        (((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A)) :=
      hCp.trans (mul_le_mul_of_nonneg_left hcnt (by positivity))
    have hy' := hy.trans (mul_le_mul_of_nonneg_left hC'' hT)
    linarith [hy', hD']
  · have h0 : ((pathLinks e p.site (squareWord p)).count b : ℝ) = 0 := by
      exact_mod_cast List.count_eq_zero.2 hb
    rw [h0, zero_mul] at hcnt
    have he : ((curlIncrements e W (Pi.single b z : LatticeLink X ι → selfAdjoint A) p).map
        fun r ↦ ν r).sum = 0 := le_antisymm hcnt hs0
    have hCp := hC p
    rw [he, mul_zero] at hCp
    have hDp := hD p
    rw [he, mul_zero, zero_mul, zero_div] at hDp
    rw [h0, zero_mul, mul_zero]
    have := hy.trans (mul_nonpos_of_nonneg_of_nonpos hT hCp)
    linarith [abs_nonneg (D p), abs_nonneg (τ (covariantSquareCurl e W (fun l ↦ (Y l : A))
      p.site p.dir1 p.dir2 * (I • C' p)))]

omit [AddCommGroup X] in
/-- The symmetric extension of the indicator of a plaquette set lies in `[0, 1]`. -/
theorem symmPlaquette_indicator_mem_Icc [DecidableEq X] (P : Finset (LatticePlaquette X ι))
    (x : X) (μ ν : ι) :
    symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν ∈ Set.Icc 0 1 := by
  unfold symmPlaquette
  split_ifs <;> (try dsimp only) <;> (try split_ifs) <;> norm_num

/-- A square of positive weight at `x` in the directions `μ, ν` is a plaquette of `P` through
`(x, μ)`, and the oriented extension of a field there has the norm of the field on it. -/
theorem exists_mem_of_symmPlaquette_pos [DecidableEq X] (P : Finset (LatticePlaquette X ι))
    (F : LatticePlaquette X ι → A) {x : X} {μ ν : ι}
    (hq : 0 < symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν) :
    ∃ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) ∧
      ‖skewPlaquette F x μ ν‖ = ‖F p‖ := by
  unfold symmPlaquette at hq
  split_ifs at hq with h h'
  · refine ⟨⟨x, μ, ν, h⟩, ?_, ?_, ?_⟩
    · by_contra hp; simp [hp] at hq
    · rw [pathLinks_squareWord]; simp
    · simp only [skewPlaquette, dite_eq_left h]
  · refine ⟨⟨x, ν, μ, h'⟩, ?_, ?_, ?_⟩
    · by_contra hp; simp [hp] at hq
    · rw [pathLinks_squareWord]; simp
    · simp only [skewPlaquette, dite_eq_right h, dite_eq_left h', norm_neg]
  · exact (lt_irrefl _ hq).elim

/-- A square of positive weight at `x - e ν` in the directions `μ, ν` is a plaquette of `P`
through `(x, μ)`, and the oriented extension of a field there has the norm of the field on it. -/
theorem exists_mem_of_symmPlaquette_sub_pos [DecidableEq X] (P : Finset (LatticePlaquette X ι))
    (F : LatticePlaquette X ι → A) {x : X} {μ ν : ι}
    (hq : 0 < symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) :
    ∃ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) ∧
      ‖skewPlaquette F (x - e ν) μ ν‖ = ‖F p‖ := by
  have hs : x - e ν + e ν = x := sub_add_cancel x (e ν)
  unfold symmPlaquette at hq
  split_ifs at hq with h h'
  · refine ⟨⟨x - e ν, μ, ν, h⟩, ?_, ?_, ?_⟩
    · by_contra hp; simp [hp] at hq
    · rw [pathLinks_squareWord]; simp [hs]
    · simp only [skewPlaquette, dite_eq_left h]
  · refine ⟨⟨x - e ν, ν, μ, h'⟩, ?_, ?_, ?_⟩
    · by_contra hp; simp [hp] at hq
    · rw [pathLinks_squareWord]; simp [hs]
    · simp only [skewPlaquette, dite_eq_right h, dite_eq_left h', norm_neg]
  · exact (lt_irrefl _ hq).elim

/-- The covariant curl of a plaquette is the difference `u - v` of its two cross differences. -/
theorem covariantSquareCurl_eq_sub (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) :
    covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 =
      (unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) - Y ⟨p.site, p.dir2⟩) -
        (unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) -
          Y ⟨p.site, p.dir1⟩) := by
  rw [covariantSquareCurl_apply]
  abel

/-- **The gradient bound of the cubic Wilson term at one link, with no lost power of the
spacing** (research note rs70 (6.1), background holonomy kept, explicit finite-bound version in
lattice units: `Y = η A`, `a = η a_b`, `g = η² g_b`): on a finite lattice, for `ν`, `τ` as in
`abs_deriv_cubicTerm_single_le_seminorm`, a plaquette set `P`, the link `b = (x, μ)` and a
background of any flux, if on the plaquettes of `P` through `b` the increments are bounded by
`a`, the two cross differences by `g` and `‖W_p - 1‖` by `δ`, and on every paired direction `ν`
(both squares through `b` in `P`) the field values and differences of
`norm_skewPlaquette_expProdDeriv₂_sub_unitaryConj_le` by `a` and `g`, then the derivative in
the direction `z` at `b` of `∑_{p ∈ P} τ ((T₄ - T₃)(z_p) W_p)` is at most
`ν z ((d - 1)(20 a g + 2 g² + 16 δ a²) + 6 a² β)`, `β = ∑_ν |q_ν - q₋_ν|` the boundary count of
`b` in `P` (`symmPlaquette` of its indicator). In the order of the increments the first-order
part of the commutators is `4 a g + 2 g²` (`norm_expProdDeriv₂_curlIncrements_sub_sub_le`),
whence `20` in place of rs70's `28`; keeping the holonomy gives one defect term `16 δ` (rs70's
flat-trace split has two). -/
theorem abs_deriv_cubicTerm_single_le_of_stencil [Finite X] [DecidableEq X] [Fintype ι]
    {ν : Seminorm ℂ A} (hν : Continuous ν)
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖)
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτs : ∀ a, τ (star a) = τ a)
    (hτν : ∀ a, |τ a| ≤ ν a) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (μ : ι) {a g δ : ℝ} (ha0 : 0 ≤ a)
    (hg0 : 0 ≤ g) (hδ0 : 0 ≤ δ)
    (ha : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ∀ r ∈ curlIncrements e W Y p, ‖r‖ ≤ a)
    (hg : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) -
          (Y ⟨p.site, p.dir2⟩ : A)‖ ≤ g ∧
        ‖unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) -
          (Y ⟨p.site, p.dir1⟩ : A)‖ ≤ g)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ)
    (hpair : ∀ ν, 0 < min (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν)
        (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) →
      ‖(Y ⟨x, μ⟩ : A)‖ ≤ a ∧ ‖(Y ⟨x, ν⟩ : A)‖ ≤ a ∧ ‖(Y ⟨x - e ν, μ⟩ : A)‖ ≤ a ∧
      ‖(Y ⟨x - e ν, ν⟩ : A)‖ ≤ a ∧
      ‖unitaryConj (W ⟨x, μ⟩) (Y ⟨x + e μ, ν⟩) - (Y ⟨x, ν⟩ : A)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x, ν⟩) (Y ⟨x + e ν, μ⟩) - (Y ⟨x, μ⟩ : A)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, μ⟩) (Y ⟨x - e ν + e μ, ν⟩) - (Y ⟨x - e ν, ν⟩ : A)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, μ⟩) - (Y ⟨x - e ν, μ⟩ : A)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, ν⟩) - (Y ⟨x - e ν, ν⟩ : A)‖ ≤ g)
    (z : selfAdjoint A) :
    |deriv (fun t : ℝ ↦ ∑ p ∈ P, τ ((List.expProdTaylor 4 (backgroundGenerators e W
        (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint A)) p.site
          (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
            (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint A)) p.site
              (squareWord p))) * ((plaquetteHolonomy e W p : unitary A) : A))) 0| ≤
      ν (z : A) * (((Fintype.card ι - 1 : ℕ) : ℝ) * (20 * a * g + 2 * g ^ 2 + 16 * δ * a ^ 2) +
        6 * a ^ 2 * ∑ ν, |symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν -
          symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν|) := by
  refine (abs_deriv_cubicTerm_single_le_seminorm e W hν hl hr τ hτ hτs hτν P Y ⟨x, μ⟩ ha
    z).trans (mul_le_mul_of_nonneg_left ?_ (apply_nonneg ν _))
  obtain ⟨χ, hχ⟩ : ∃ χ : LatticePlaquette X ι → ℝ, χ = fun p ↦ if p ∈ P then (1 : ℝ) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : LatticePlaquette X ι → A, F = fun p ↦
      List.expProdDeriv₂ (curlIncrements e W Y p) -
        covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 *
          covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 := ⟨_, rfl⟩
  have hK : (fun p ↦ (if p ∈ P then (1 : ℝ) else 0) • (I •
      (List.expProdDeriv₂ (curlIncrements e W Y p) -
        covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 *
          covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2))) =
      fun p ↦ χ p • (I • F) p := by rw [hχ, hF]; rfl
  rw [hK, ← hχ]
  -- the codifferential
  have hq01 (y : X) (ν : ι) : symmPlaquette χ y μ ν ∈ Set.Icc 0 1 := by
    rw [hχ]; exact symmPlaquette_indicator_mem_Icc P y μ ν
  have hDν (ν : ι) :
      |min (symmPlaquette χ x μ ν) (symmPlaquette χ (x - e ν) μ ν)| *
          ‖skewPlaquette (I • F) x μ ν -
            unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (skewPlaquette (I • F) (x - e ν) μ ν)‖ +
        (symmPlaquette χ x μ ν - min (symmPlaquette χ x μ ν) (symmPlaquette χ (x - e ν) μ ν)) *
          ‖skewPlaquette (I • F) x μ ν‖ +
        (symmPlaquette χ (x - e ν) μ ν -
          min (symmPlaquette χ x μ ν) (symmPlaquette χ (x - e ν) μ ν)) *
          ‖skewPlaquette (I • F) (x - e ν) μ ν‖ ≤
      |min (symmPlaquette χ x μ ν) (symmPlaquette χ (x - e ν) μ ν)| * (16 * a * g + 4 * g ^ 2) +
        12 * a ^ 2 * |symmPlaquette χ x μ ν - symmPlaquette χ (x - e ν) μ ν| := by
    simp only [skewPlaquette_smul, unitaryConj_I_smul, ← smul_sub, norm_smul, Complex.norm_I,
      one_mul]
    have hq0 := (hq01 x ν).1
    have hr0 := (hq01 (x - e ν) ν).1
    generalize hq : symmPlaquette χ x μ ν = q at *
    generalize hr : symmPlaquette χ (x - e ν) μ ν = r at *
    have hm0 : 0 ≤ min q r := le_min hq0 hr0
    have hqr : (q - min q r) + (r - min q r) = |q - r| := by
      rcases le_total q r with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
    have h1 : |min q r| * ‖skewPlaquette F x μ ν -
        unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (skewPlaquette F (x - e ν) μ ν)‖ ≤
        |min q r| * (16 * a * g + 4 * g ^ 2) := by
      rcases hm0.lt_or_eq with hm | hm
      · obtain ⟨b₁, b₂, b₃, b₄, c₁, c₂, c₃, c₄, c₅⟩ := hpair ν (by rw [← hχ, hq, hr]; exact hm)
        have hμν : μ ≠ ν := by
          rintro rfl
          have : q = 0 := by rw [← hq]; simp [symmPlaquette]
          rw [this] at hm
          exact (lt_irrefl _ (hm.trans_le (min_le_left 0 r)))
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [hF]
        exact norm_skewPlaquette_expProdDeriv₂_sub_unitaryConj_le e W Y x hμν b₁ b₂ b₃ b₄ c₁ c₂ c₃
          c₄ c₅
      · rw [← hm, abs_zero, zero_mul, zero_mul]
    have h2 : (q - min q r) * ‖skewPlaquette F x μ ν‖ ≤ (q - min q r) * (12 * a ^ 2) := by
      rcases (sub_nonneg.2 (min_le_left q r)).lt_or_eq with hpos | hpos
      · obtain ⟨p, hp, hb, hn⟩ := exists_mem_of_symmPlaquette_pos e P F
          (show 0 < symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν by
            rw [← hχ, hq]; linarith [min_le_right q r])
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        rw [hn, hF]
        exact norm_expProdDeriv₂_curlIncrements_sub_le e W Y p (ha p hp hb)
      · rw [← hpos, zero_mul, zero_mul]
    have h3 : (r - min q r) * ‖skewPlaquette F (x - e ν) μ ν‖ ≤ (r - min q r) * (12 * a ^ 2) := by
      rcases (sub_nonneg.2 (min_le_right q r)).lt_or_eq with hpos | hpos
      · obtain ⟨p, hp, hb, hn⟩ := exists_mem_of_symmPlaquette_sub_pos e P F
          (show 0 < symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν by
            rw [← hχ, hr]; linarith [min_le_left q r])
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        rw [hn, hF]
        exact norm_expProdDeriv₂_curlIncrements_sub_le e W Y p (ha p hp hb)
      · rw [← hpos, zero_mul, zero_mul]
    rw [← hqr]
    linarith
  have hD : ‖covariantCurlAdjoint e W (fun p ↦ χ p • (I • F) p) ⟨x, μ⟩‖ ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (16 * a * g + 4 * g ^ 2) +
        12 * a ^ 2 * ∑ ν, |symmPlaquette χ x μ ν - symmPlaquette χ (x - e ν) μ ν| := by
    refine (norm_covariantCurlAdjoint_smul_le e W χ (I • F) ⟨x, μ⟩).trans ?_
    refine (Finset.sum_le_sum fun ν _ ↦ hDν ν).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    gcongr ?_ * _ + _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]
    have h0 : symmPlaquette χ x μ μ = 0 := by simp [symmPlaquette]
    rw [h0, min_eq_left (hq01 (x - e μ) μ).1, abs_zero, zero_add]
    calc ∑ ν ∈ Finset.univ.erase μ,
          |min (symmPlaquette χ x μ ν) (symmPlaquette χ (x - e ν) μ ν)| ≤
          ∑ ν ∈ Finset.univ.erase μ, (1 : ℝ) := Finset.sum_le_sum fun ν _ ↦ by
            rw [abs_of_nonneg (le_min (hq01 x ν).1 (hq01 _ ν).1)]
            exact (min_le_left _ _).trans (hq01 x ν).2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ,
          nsmul_eq_mul, mul_one]
  have hS : ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).count ⟨x, μ⟩ : ℝ) *
      (3 * a * ‖covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2‖ +
        8 * a ^ 2 * ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖) ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (12 * a * g + 16 * δ * a ^ 2) := by
    have := Fintype.ofFinite X
    calc _ ≤ ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).count ⟨x, μ⟩ : ℝ) *
          (6 * a * g + 8 * a ^ 2 * δ) := Finset.sum_le_sum fun p hp ↦ by
          by_cases hb : (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p)
          · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hT : ‖covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2‖ ≤
                2 * g := by
              rw [covariantSquareCurl_eq_sub]
              have := hg p hp hb
              exact (norm_sub_le _ _).trans (by linarith)
            have hW := hδ p hp hb
            have h1 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 3 * a)
            have h2 := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ 8 * a ^ 2)
            linarith
          · rw [show (((pathLinks e p.site (squareWord p)).count ⟨x, μ⟩ : ℕ) : ℝ) = 0 by
              exact_mod_cast List.count_eq_zero.2 hb, zero_mul, zero_mul]
      _ = (∑ p ∈ P, ((pathLinks e p.site (squareWord p)).count ⟨x, μ⟩ : ℝ)) *
          (6 * a * g + 8 * a ^ 2 * δ) := by rw [Finset.sum_mul]
      _ ≤ (∑ p, ((pathLinks e p.site (squareWord p)).count ⟨x, μ⟩ : ℝ)) *
          (6 * a * g + 8 * a ^ 2 * δ) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ P) fun _ _ _ ↦ Nat.cast_nonneg _) (by positivity)
      _ = _ := by
        rw [← Nat.cast_sum, sum_count_pathLinks_squareWord]
        push_cast
        ring
  linarith

/-- The boundary links of a plaquette carry the norms of its four increments: a bound on the
increments (`curlIncrements`) bounds the field on the boundary links. -/
theorem norm_le_of_mem_pathLinks_of_curlIncrements {Y : LatticeLink X ι → selfAdjoint A}
    {p : LatticePlaquette X ι} {a : ℝ} (ha : ∀ r ∈ curlIncrements e W Y p, ‖r‖ ≤ a) :
    ∀ l ∈ pathLinks e p.site (squareWord p), ‖(Y l : A)‖ ≤ a := by
  intro l hl
  rw [pathLinks_squareWord] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ha _ (by simp [curlIncrements])
  · have h := ha (unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩))
      (by simp [curlIncrements])
    rwa [norm_unitaryConj_apply] at h
  · have h := ha (-unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩))
      (by simp [curlIncrements])
    rwa [norm_neg, norm_unitaryConj_apply] at h
  · have h := ha (-(Y ⟨p.site, p.dir2⟩ : A)) (by simp [curlIncrements])
    rwa [norm_neg] at h

/-- The cubic plaquette sum with factors `B_p` is differentiable along every line. -/
theorem differentiable_sum_trace_cubicTerm_mul (τ : A →L[ℝ] ℝ)
    (P : Finset (LatticePlaquette X ι)) (Y h : LatticeLink X ι → selfAdjoint A)
    (B : LatticePlaquette X ι → A) :
    Differentiable ℝ fun t : ℝ ↦ ∑ p ∈ P, τ ((List.expProdTaylor 4
      (backgroundGenerators e W (Y + t • h) p.site (squareWord p)) - List.expProdTaylor 3
        (backgroundGenerators e W (Y + t • h) p.site (squareWord p))) * B p) := by
  simp only [backgroundGenerators_add_smul e W Y h]
  exact Differentiable.fun_sum fun p _ ↦ τ.differentiable.comp
    (((List.differentiable_expProdTaylor_line 4 _).fun_sub
      (List.differentiable_expProdTaylor_line 3 _)).mul_const _)

/-- **The crude marked-cubic bound of the cubic Wilson term at one link** (research note rs75
(5.1), background holonomy kept, lattice units): on a finite lattice, for `ν`, `τ` as in
`abs_deriv_quarticRemainder_le_seminorm`, any plaquette set `P` and a background of any flux, if
the field is bounded by `a` on the boundary links of the plaquettes of `P` through `b`, the
derivative in the direction `z` at `b` of `∑_{p ∈ P} τ ((T₄ - T₃)(z_p) W_p)` is at most
`16 (d - 1) a² ν z`. It needs no difference bounds; against
`abs_deriv_cubicTerm_single_le_of_stencil` it loses one power of the scale. -/
theorem abs_deriv_cubicTerm_single_le_of_norm_le [Finite X] [DecidableEq X] [Fintype ι]
    {ν : Seminorm ℂ A} (hν : Continuous ν) (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a)
    (P : Finset (LatticePlaquette X ι)) (Y : LatticeLink X ι → selfAdjoint A)
    (b : LatticeLink X ι) {a : ℝ}
    (ha : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖(Y l : A)‖ ≤ a) (z : selfAdjoint A) :
    |deriv (fun t : ℝ ↦ ∑ p ∈ P, τ ((List.expProdTaylor 4 (backgroundGenerators e W
        (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint A)) p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators e W
            (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint A)) p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary A) : A))) 0| ≤
      16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * a ^ 2 * ν (z : A) := by
  have h := abs_deriv_cubicTerm_mul_single_le_of_stencil e W hν hl hr τ hτ P
    (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A)) Y b zero_le_one ha
    (fun p _ _ ↦ by
      rcases subsingleton_or_nontrivial A with hA | hA
      · simp [Subsingleton.elim ((plaquetteHolonomy e W p : unitary A) : A) 0]
      · exact (CStarRing.norm_coe_unitary _).le) z
  rwa [mul_one] at h

/-- **The flat-trace cubic Wilson term at one link, with no lost power of the spacing** (research
note rs70 (6.1) for its native flat-trace cubic `τ ((T₄ - T₃)(z_p))`, the plaquette term without
the background holonomy, explicit finite-bound version in lattice units): under the hypotheses of
`abs_deriv_cubicTerm_single_le_of_stencil`, the derivative in the direction `z` at `b = (x, μ)`
of `∑_{p ∈ P} τ ((T₄ - T₃)(z_p))` is at most
`ν z ((d - 1)(20 a g + 2 g² + 32 δ a²) + 6 a² β)`. Proof: `τ (T₃) = τ (T₃ W_p) - τ (T₃ (W_p - 1))`
(rs70 (5.4)), the holonomy-kept bound and `abs_deriv_cubicTerm_mul_single_le_of_stencil` for the
defect (`16 δ a²` per direction, rs70 (5.6)); `20` in place of rs70's `28`. -/
theorem abs_deriv_flatCubicTerm_single_le_of_stencil [Finite X] [DecidableEq X] [Fintype ι]
    {ν : Seminorm ℂ A} (hν : Continuous ν)
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖)
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτs : ∀ a, τ (star a) = τ a)
    (hτν : ∀ a, |τ a| ≤ ν a) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (μ : ι) {a g δ : ℝ} (ha0 : 0 ≤ a)
    (hg0 : 0 ≤ g) (hδ0 : 0 ≤ δ)
    (ha : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ∀ r ∈ curlIncrements e W Y p, ‖r‖ ≤ a)
    (hg : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) -
          (Y ⟨p.site, p.dir2⟩ : A)‖ ≤ g ∧
        ‖unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) -
          (Y ⟨p.site, p.dir1⟩ : A)‖ ≤ g)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ)
    (hpair : ∀ ν, 0 < min (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν)
        (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) →
      ‖(Y ⟨x, μ⟩ : A)‖ ≤ a ∧ ‖(Y ⟨x, ν⟩ : A)‖ ≤ a ∧ ‖(Y ⟨x - e ν, μ⟩ : A)‖ ≤ a ∧
      ‖(Y ⟨x - e ν, ν⟩ : A)‖ ≤ a ∧
      ‖unitaryConj (W ⟨x, μ⟩) (Y ⟨x + e μ, ν⟩) - (Y ⟨x, ν⟩ : A)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x, ν⟩) (Y ⟨x + e ν, μ⟩) - (Y ⟨x, μ⟩ : A)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, μ⟩) (Y ⟨x - e ν + e μ, ν⟩) - (Y ⟨x - e ν, ν⟩ : A)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, μ⟩) - (Y ⟨x - e ν, μ⟩ : A)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, ν⟩) - (Y ⟨x - e ν, ν⟩ : A)‖ ≤ g)
    (z : selfAdjoint A) :
    |deriv (fun t : ℝ ↦ ∑ p ∈ P, τ (List.expProdTaylor 4 (backgroundGenerators e W
        (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint A)) p.site
          (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
            (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint A)) p.site
              (squareWord p)))) 0| ≤
      ν (z : A) * (((Fintype.card ι - 1 : ℕ) : ℝ) * (20 * a * g + 2 * g ^ 2 + 32 * δ * a ^ 2) +
        6 * a ^ 2 * ∑ ν, |symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν -
          symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν|) := by
  have hsplit : (fun t : ℝ ↦ ∑ p ∈ P, τ (List.expProdTaylor 4 (backgroundGenerators e W
      (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint A)) p.site
        (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
          (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint A)) p.site
            (squareWord p)))) = fun t : ℝ ↦
      (∑ p ∈ P, τ ((List.expProdTaylor 4 (backgroundGenerators e W
        (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint A)) p.site
          (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
            (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint A)) p.site
              (squareWord p))) * ((plaquetteHolonomy e W p : unitary A) : A))) -
      ∑ p ∈ P, τ ((List.expProdTaylor 4 (backgroundGenerators e W
        (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint A)) p.site
          (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
            (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint A)) p.site
              (squareWord p))) * (((plaquetteHolonomy e W p : unitary A) : A) - 1)) :=
    funext fun t ↦ by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← map_sub, mul_sub, mul_one, sub_sub_cancel]
  rw [hsplit, deriv_fun_sub ((differentiable_sum_trace_cubicTerm_mul e W τ P Y _ _) 0)
    ((differentiable_sum_trace_cubicTerm_mul e W τ P Y _ _) 0)]
  have h1 := abs_deriv_cubicTerm_single_le_of_stencil e W hν hl hr τ hτ hτs hτν P Y x μ ha0 hg0
    hδ0 ha hg hδ hpair z
  have h2 := abs_deriv_cubicTerm_mul_single_le_of_stencil e W hν hl hr τ hτν P
    (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A) - 1) Y ⟨x, μ⟩ hδ0
    (fun p hp hb ↦ norm_le_of_mem_pathLinks_of_curlIncrements e W (ha p hp hb)) hδ z
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

section Matrix

open scoped Matrix.Norms.L2Operator

/-- **The gradient bound of the cubic `U(n)` Wilson term at one link, with no lost power of the
spacing** (research note rs70 (6.1) and its traceless form, background holonomy kept, in the
trace normalization and lattice units): on a finite lattice, if `G` is the gradient at
`b = (x, μ)` in the trace pairing of `∑_{p ∈ P} re tr ((T₄ - T₃)(z_p) W_p)`
(`existsUnique_re_trace_mul_eq_deriv_cubicTerm`) and the stencil bounds of
`abs_deriv_cubicTerm_single_le_of_stencil` hold in operator norm, then
`‖G‖ ≤ (d - 1)(20 a g + 2 g² + 16 δ a²) + 6 a² β` and the traceless part, the gradient in
`su(n)`, is at most twice this, independently of `n`. -/
theorem norm_le_of_re_trace_mul_eq_deriv_cubicTerm {n : Type*} [Fintype n] [DecidableEq n]
    [Finite X] [DecidableEq X] [Fintype ι] (W : LatticeLink X ι → unitary (Matrix n n ℂ))
    (P : Finset (LatticePlaquette X ι)) (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))
    (x : X) (μ : ι) {a g δ : ℝ} (ha0 : 0 ≤ a) (hg0 : 0 ≤ g) (hδ0 : 0 ≤ δ)
    (ha : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ∀ r ∈ curlIncrements e W Y p, ‖r‖ ≤ a)
    (hg : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) -
          (Y ⟨p.site, p.dir2⟩ : Matrix n n ℂ)‖ ≤ g ∧
        ‖unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) -
          (Y ⟨p.site, p.dir1⟩ : Matrix n n ℂ)‖ ≤ g)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ)
    (hpair : ∀ ν, 0 < min (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν)
        (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) →
      ‖(Y ⟨x, μ⟩ : Matrix n n ℂ)‖ ≤ a ∧ ‖(Y ⟨x, ν⟩ : Matrix n n ℂ)‖ ≤ a ∧
      ‖(Y ⟨x - e ν, μ⟩ : Matrix n n ℂ)‖ ≤ a ∧ ‖(Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ a ∧
      ‖unitaryConj (W ⟨x, μ⟩) (Y ⟨x + e μ, ν⟩) - (Y ⟨x, ν⟩ : Matrix n n ℂ)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x, ν⟩) (Y ⟨x + e ν, μ⟩) - (Y ⟨x, μ⟩ : Matrix n n ℂ)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, μ⟩) (Y ⟨x - e ν + e μ, ν⟩) -
        (Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, μ⟩) - (Y ⟨x - e ν, μ⟩ : Matrix n n ℂ)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, ν⟩) - (Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ g)
    {G : selfAdjoint (Matrix n n ℂ)} (hG : ∀ z : selfAdjoint (Matrix n n ℂ),
      ((G : Matrix n n ℂ) * z).trace.re =
        deriv (fun t : ℝ ↦ ∑ p ∈ P, reTrace n ((List.expProdTaylor 4 (backgroundGenerators e W
          (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
            (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
              (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)))
                p.site (squareWord p))) *
          ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) 0) :
    ‖(G : Matrix n n ℂ)‖ ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) *
        (20 * a * g + 2 * g ^ 2 + 16 * δ * a ^ 2) + 6 * a ^ 2 *
          ∑ ν, |symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν -
            symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν| ∧
      ‖(G : Matrix n n ℂ) - ((G : Matrix n n ℂ).trace.re / Fintype.card n) • 1‖ ≤
        2 * (((Fintype.card ι - 1 : ℕ) : ℝ) * (20 * a * g + 2 * g ^ 2 + 16 * δ * a ^ 2) +
          6 * a ^ 2 * ∑ ν, |symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν -
            symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν|) := by
  refine Matrix.norm_le_of_forall_re_trace_mul_eq hG (by positivity) fun z ↦ ?_
  refine (abs_deriv_cubicTerm_single_le_of_stencil e W (ν := Matrix.traceNormSeminorm)
    Matrix.continuous_traceNormSeminorm Matrix.traceNorm_mul_le_norm_mul
    Matrix.traceNorm_mul_le_mul_norm (reTrace n) reTrace_mul_comm (fun F ↦ by
      rw [reTrace_apply, reTrace_apply, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose,
        Complex.star_def, Complex.conj_re]) Matrix.abs_re_trace_le_traceNorm P Y x μ ha0 hg0 hδ0
    ha hg hδ hpair z).trans_eq (mul_comm _ _)

/-- **The cubic `U(n)` gradient on a full star at scale `s`** (the scale form of research note
rs70 (5.8), background holonomy kept; NOT the source statement, which bounds the flat-trace
native cubic without `W_p`): in lattice units, with the stencil bounds `a = r/s`, `g = r/s²`,
`δ = κ/s²`, `1 ≤ s`, and no boundary term at `b` (`q_ν = q₋_ν` for every `ν`, as on a full star),
`‖G‖ ≤ (22 + 16 κ)(d - 1) r² s⁻³` and its traceless part at most twice this: one power of the
scale below the direct bound `a² = r² s⁻²`. -/
theorem norm_le_of_re_trace_mul_eq_deriv_cubicTerm_of_scale {n : Type*} [Fintype n]
    [DecidableEq n] [Finite X] [DecidableEq X] [Fintype ι]
    (W : LatticeLink X ι → unitary (Matrix n n ℂ)) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) (x : X) (μ : ι) {r s κ : ℝ}
    (hr : 0 ≤ r) (hs : 1 ≤ s) (hκ : 0 ≤ κ)
    (ha : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ∀ y ∈ curlIncrements e W Y p, ‖y‖ ≤ r / s)
    (hg : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) -
          (Y ⟨p.site, p.dir2⟩ : Matrix n n ℂ)‖ ≤ r / s ^ 2 ∧
        ‖unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) -
          (Y ⟨p.site, p.dir1⟩ : Matrix n n ℂ)‖ ≤ r / s ^ 2)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ κ / s ^ 2)
    (hpair : ∀ ν, 0 < min (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν)
        (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) →
      ‖(Y ⟨x, μ⟩ : Matrix n n ℂ)‖ ≤ r / s ∧ ‖(Y ⟨x, ν⟩ : Matrix n n ℂ)‖ ≤ r / s ∧
      ‖(Y ⟨x - e ν, μ⟩ : Matrix n n ℂ)‖ ≤ r / s ∧ ‖(Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ r / s ∧
      ‖unitaryConj (W ⟨x, μ⟩) (Y ⟨x + e μ, ν⟩) - (Y ⟨x, ν⟩ : Matrix n n ℂ)‖ ≤ r / s ^ 2 ∧
      ‖unitaryConj (W ⟨x, ν⟩) (Y ⟨x + e ν, μ⟩) - (Y ⟨x, μ⟩ : Matrix n n ℂ)‖ ≤ r / s ^ 2 ∧
      ‖unitaryConj (W ⟨x - e ν, μ⟩) (Y ⟨x - e ν + e μ, ν⟩) -
        (Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ r / s ^ 2 ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, μ⟩) - (Y ⟨x - e ν, μ⟩ : Matrix n n ℂ)‖ ≤ r / s ^ 2 ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, ν⟩) - (Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ r / s ^ 2)
    (hfull : ∀ ν, symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν =
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν)
    {G : selfAdjoint (Matrix n n ℂ)} (hG : ∀ z : selfAdjoint (Matrix n n ℂ),
      ((G : Matrix n n ℂ) * z).trace.re =
        deriv (fun t : ℝ ↦ ∑ p ∈ P, reTrace n ((List.expProdTaylor 4 (backgroundGenerators e W
          (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
            (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
              (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)))
                p.site (squareWord p))) *
          ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) 0) :
    ‖(G : Matrix n n ℂ)‖ ≤ (22 + 16 * κ) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (r ^ 2 / s ^ 3) ∧
      ‖(G : Matrix n n ℂ) - ((G : Matrix n n ℂ).trace.re / Fintype.card n) • 1‖ ≤
        2 * ((22 + 16 * κ) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (r ^ 2 / s ^ 3)) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have h := norm_le_of_re_trace_mul_eq_deriv_cubicTerm e W P Y x μ (div_nonneg hr hs0.le)
    (div_nonneg hr (by positivity)) (div_nonneg hκ (by positivity)) ha hg hδ hpair hG
  simp only [hfull, sub_self, abs_zero, Finset.sum_const_zero, mul_zero, add_zero] at h
  have hu : 0 ≤ r ^ 2 / s ^ 3 := by positivity
  have hC : 20 * (r / s) * (r / s ^ 2) + 2 * (r / s ^ 2) ^ 2 + 16 * (κ / s ^ 2) * (r / s) ^ 2 ≤
      (22 + 16 * κ) * (r ^ 2 / s ^ 3) := by
    have e1 : 20 * (r / s) * (r / s ^ 2) = 20 * (r ^ 2 / s ^ 3) := by
      field_simp
    have e2 : 2 * (r / s ^ 2) ^ 2 = 2 * ((r ^ 2 / s ^ 3) / s) := by
      field_simp
    have e3 : 16 * (κ / s ^ 2) * (r / s) ^ 2 = 16 * κ * ((r ^ 2 / s ^ 3) / s) := by
      field_simp
    have hd := div_le_self hu hs
    rw [e1, e2, e3]
    nlinarith
  have hD : (0 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfin := mul_le_mul_of_nonneg_left hC hD
  exact ⟨h.1.trans (by linarith), h.2.trans (by linarith)⟩

/-- **The crude cubic `U(n)` gradient at one link** (research note rs75 (5.1) and its traceless
form, background holonomy kept, trace normalization, lattice units): on a finite lattice, for any
plaquette set `P` and a background of any flux, if `G` is the gradient at `b` in the trace pairing
of `∑_{p ∈ P} re tr ((T₄ - T₃)(z_p) W_p)` and the field is bounded by `a` in operator norm on the
boundary links of the plaquettes of `P` through `b`, then `‖G‖ ≤ 16 (d - 1) a²` and its traceless
part is at most `32 (d - 1) a²`, independently of `n`. -/
theorem norm_le_of_re_trace_mul_eq_deriv_cubicTerm_of_norm_le {n : Type*} [Fintype n]
    [DecidableEq n] [Finite X] [DecidableEq X] [Fintype ι]
    (W : LatticeLink X ι → unitary (Matrix n n ℂ)) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) (b : LatticeLink X ι) {a : ℝ}
    (ha : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖(Y l : Matrix n n ℂ)‖ ≤ a)
    {G : selfAdjoint (Matrix n n ℂ)} (hG : ∀ z : selfAdjoint (Matrix n n ℂ),
      ((G : Matrix n n ℂ) * z).trace.re =
        deriv (fun t : ℝ ↦ ∑ p ∈ P, reTrace n ((List.expProdTaylor 4 (backgroundGenerators e W
          (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
            (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
              (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)))
                p.site (squareWord p))) *
          ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) 0) :
    ‖(G : Matrix n n ℂ)‖ ≤ 16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * a ^ 2 ∧
      ‖(G : Matrix n n ℂ) - ((G : Matrix n n ℂ).trace.re / Fintype.card n) • 1‖ ≤
        2 * (16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * a ^ 2) :=
  Matrix.norm_le_of_forall_re_trace_mul_eq hG (by positivity) fun z ↦
    abs_deriv_cubicTerm_single_le_of_norm_le e W (ν := Matrix.traceNormSeminorm)
      Matrix.continuous_traceNormSeminorm Matrix.traceNorm_mul_le_norm_mul
      Matrix.traceNorm_mul_le_mul_norm (reTrace n) Matrix.abs_re_trace_le_traceNorm P Y b ha z

/-- **The flat-trace cubic `U(n)` gradient at one link** (research note rs70 (6.1) for its native
flat-trace cubic, the plaquette term without the background holonomy, and its traceless form, trace
normalization, lattice units): under the hypotheses of `norm_le_of_re_trace_mul_eq_deriv_cubicTerm`,
if `G` is the gradient at `b = (x, μ)` in the trace pairing of `∑_{p ∈ P} re tr ((T₄ - T₃)(z_p))`,
then `‖G‖ ≤ (d - 1)(20 a g + 2 g² + 32 δ a²) + 6 a² β` and its traceless part is at most twice
this, independently of `n`. -/
theorem norm_le_of_re_trace_mul_eq_deriv_flatCubicTerm {n : Type*} [Fintype n] [DecidableEq n]
    [Finite X] [DecidableEq X] [Fintype ι] (W : LatticeLink X ι → unitary (Matrix n n ℂ))
    (P : Finset (LatticePlaquette X ι)) (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))
    (x : X) (μ : ι) {a g δ : ℝ} (ha0 : 0 ≤ a) (hg0 : 0 ≤ g) (hδ0 : 0 ≤ δ)
    (ha : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ∀ r ∈ curlIncrements e W Y p, ‖r‖ ≤ a)
    (hg : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) -
          (Y ⟨p.site, p.dir2⟩ : Matrix n n ℂ)‖ ≤ g ∧
        ‖unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) -
          (Y ⟨p.site, p.dir1⟩ : Matrix n n ℂ)‖ ≤ g)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ)
    (hpair : ∀ ν, 0 < min (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν)
        (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) →
      ‖(Y ⟨x, μ⟩ : Matrix n n ℂ)‖ ≤ a ∧ ‖(Y ⟨x, ν⟩ : Matrix n n ℂ)‖ ≤ a ∧
      ‖(Y ⟨x - e ν, μ⟩ : Matrix n n ℂ)‖ ≤ a ∧ ‖(Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ a ∧
      ‖unitaryConj (W ⟨x, μ⟩) (Y ⟨x + e μ, ν⟩) - (Y ⟨x, ν⟩ : Matrix n n ℂ)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x, ν⟩) (Y ⟨x + e ν, μ⟩) - (Y ⟨x, μ⟩ : Matrix n n ℂ)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, μ⟩) (Y ⟨x - e ν + e μ, ν⟩) -
        (Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, μ⟩) - (Y ⟨x - e ν, μ⟩ : Matrix n n ℂ)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, ν⟩) - (Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ g)
    {G : selfAdjoint (Matrix n n ℂ)} (hG : ∀ z : selfAdjoint (Matrix n n ℂ),
      ((G : Matrix n n ℂ) * z).trace.re =
        deriv (fun t : ℝ ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4 (backgroundGenerators e W
          (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
            (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
              (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)))
                p.site (squareWord p)))) 0) :
    ‖(G : Matrix n n ℂ)‖ ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) *
        (20 * a * g + 2 * g ^ 2 + 32 * δ * a ^ 2) + 6 * a ^ 2 *
          ∑ ν, |symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν -
            symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν| ∧
      ‖(G : Matrix n n ℂ) - ((G : Matrix n n ℂ).trace.re / Fintype.card n) • 1‖ ≤
        2 * (((Fintype.card ι - 1 : ℕ) : ℝ) * (20 * a * g + 2 * g ^ 2 + 32 * δ * a ^ 2) +
          6 * a ^ 2 * ∑ ν, |symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν -
            symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν|) := by
  refine Matrix.norm_le_of_forall_re_trace_mul_eq hG (by positivity) fun z ↦ ?_
  refine (abs_deriv_flatCubicTerm_single_le_of_stencil e W (ν := Matrix.traceNormSeminorm)
    Matrix.continuous_traceNormSeminorm Matrix.traceNorm_mul_le_norm_mul
    Matrix.traceNorm_mul_le_mul_norm (reTrace n) reTrace_mul_comm (fun F ↦ by
      rw [reTrace_apply, reTrace_apply, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose,
        Complex.star_def, Complex.conj_re]) Matrix.abs_re_trace_le_traceNorm P Y x μ ha0 hg0 hδ0
    ha hg hδ hpair z).trans_eq (mul_comm _ _)

/-- **The flat-trace cubic `U(n)` gradient on a full star at scale `s`** (research note rs70 (5.8)
in lattice units, with `22` in place of rs70's `30`): with the stencil bounds `a = r/s`,
`g = r/s²`, `δ = κ/s²`, `1 ≤ s`, and no boundary term at `b` (`q_ν = q₋_ν` for every `ν`, as on a
full star), the gradient of `∑_{p ∈ P} re tr ((T₄ - T₃)(z_p))` at `b` has
`‖G‖ ≤ (22 + 32 κ)(d - 1) r² s⁻³` and its traceless part at most twice this. -/
theorem norm_le_of_re_trace_mul_eq_deriv_flatCubicTerm_of_scale {n : Type*} [Fintype n]
    [DecidableEq n] [Finite X] [DecidableEq X] [Fintype ι]
    (W : LatticeLink X ι → unitary (Matrix n n ℂ)) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) (x : X) (μ : ι) {r s κ : ℝ}
    (hr : 0 ≤ r) (hs : 1 ≤ s) (hκ : 0 ≤ κ)
    (ha : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ∀ y ∈ curlIncrements e W Y p, ‖y‖ ≤ r / s)
    (hg : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) -
          (Y ⟨p.site, p.dir2⟩ : Matrix n n ℂ)‖ ≤ r / s ^ 2 ∧
        ‖unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) -
          (Y ⟨p.site, p.dir1⟩ : Matrix n n ℂ)‖ ≤ r / s ^ 2)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ κ / s ^ 2)
    (hpair : ∀ ν, 0 < min (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν)
        (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) →
      ‖(Y ⟨x, μ⟩ : Matrix n n ℂ)‖ ≤ r / s ∧ ‖(Y ⟨x, ν⟩ : Matrix n n ℂ)‖ ≤ r / s ∧
      ‖(Y ⟨x - e ν, μ⟩ : Matrix n n ℂ)‖ ≤ r / s ∧ ‖(Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ r / s ∧
      ‖unitaryConj (W ⟨x, μ⟩) (Y ⟨x + e μ, ν⟩) - (Y ⟨x, ν⟩ : Matrix n n ℂ)‖ ≤ r / s ^ 2 ∧
      ‖unitaryConj (W ⟨x, ν⟩) (Y ⟨x + e ν, μ⟩) - (Y ⟨x, μ⟩ : Matrix n n ℂ)‖ ≤ r / s ^ 2 ∧
      ‖unitaryConj (W ⟨x - e ν, μ⟩) (Y ⟨x - e ν + e μ, ν⟩) -
        (Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ r / s ^ 2 ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, μ⟩) - (Y ⟨x - e ν, μ⟩ : Matrix n n ℂ)‖ ≤ r / s ^ 2 ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, ν⟩) - (Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ r / s ^ 2)
    (hfull : ∀ ν, symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν =
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν)
    {G : selfAdjoint (Matrix n n ℂ)} (hG : ∀ z : selfAdjoint (Matrix n n ℂ),
      ((G : Matrix n n ℂ) * z).trace.re =
        deriv (fun t : ℝ ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4 (backgroundGenerators e W
          (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
            (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
              (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)))
                p.site (squareWord p)))) 0) :
    ‖(G : Matrix n n ℂ)‖ ≤ (22 + 32 * κ) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (r ^ 2 / s ^ 3) ∧
      ‖(G : Matrix n n ℂ) - ((G : Matrix n n ℂ).trace.re / Fintype.card n) • 1‖ ≤
        2 * ((22 + 32 * κ) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (r ^ 2 / s ^ 3)) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have h := norm_le_of_re_trace_mul_eq_deriv_flatCubicTerm e W P Y x μ (div_nonneg hr hs0.le)
    (div_nonneg hr (by positivity)) (div_nonneg hκ (by positivity)) ha hg hδ hpair hG
  simp only [hfull, sub_self, abs_zero, Finset.sum_const_zero, mul_zero, add_zero] at h
  have hu : 0 ≤ r ^ 2 / s ^ 3 := by positivity
  have hC : 20 * (r / s) * (r / s ^ 2) + 2 * (r / s ^ 2) ^ 2 + 32 * (κ / s ^ 2) * (r / s) ^ 2 ≤
      (22 + 32 * κ) * (r ^ 2 / s ^ 3) := by
    have e1 : 20 * (r / s) * (r / s ^ 2) = 20 * (r ^ 2 / s ^ 3) := by
      field_simp
    have e2 : 2 * (r / s ^ 2) ^ 2 = 2 * ((r ^ 2 / s ^ 3) / s) := by
      field_simp
    have e3 : 32 * (κ / s ^ 2) * (r / s) ^ 2 = 32 * κ * ((r ^ 2 / s ^ 3) / s) := by
      field_simp
    have hd := div_le_self hu hs
    rw [e1, e2, e3]
    nlinarith
  have hD : (0 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfin := mul_le_mul_of_nonneg_left hC hD
  exact ⟨h.1.trans (by linarith), h.2.trans (by linarith)⟩

end Matrix

end LatticeGauge
