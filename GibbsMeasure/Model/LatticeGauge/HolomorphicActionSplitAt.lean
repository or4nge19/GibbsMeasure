/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCubicTerm
public import GibbsMeasure.Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# The holomorphic Wilson action at a background, split by degree

T. Bałaban, CMP 102 (1985) 277, §B (24)–(26), (29)–(30), (34)–(36) and the separation
`Re U₀(∂p) = 1 + (Re U₀(∂p) − 1)` before (38)–(39) (B.md:23–35, :53, :59, :95–111, :119), for `A`
in the complexified Lie algebra (B.md:61; Proposition 4, D.md:157), at a unitary background
`W` of any flux: the action of `exp (i Z) W` is the action of `W`, minus the half-sums of the
degree-one and degree-two parts, the flat-form cubic of the covariant generators, the cubic
part carrying `W_p − 1`, and the remainder of degree `≥ 4`, EXACTLY, for every complex field `Z`
and every plaquette weight `c`.

* `weightedWilsonActionC_zero_eq`: the action at the field `0` is `∑_p c_p (τ 1 − ½ (τ W_p +
  τ W_p⁻¹))`, the action of the background itself.
* `weightedWilsonActionC_eq_sub_linear_sub_quadratic_sub_cubic_sub_quartic`: the split.

The degree-one and degree-two parts are left as Taylor half-sums: their identification with
`⟨A, J⟩` of (27) and with `½ ⟨A, Δ A⟩` of (26) is not made here. The flat-background form, with
the degree-two part `½ τ (F_p²)`, is `weightedWilsonActionC_one_eq_sub_cubic_sub_quartic`.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
  [LinearOrder ι] (e : ι → X)

/-- **The holomorphic Wilson action at the field `0` is the action of the background**: for a
unitary background `W`, a trace functional `τ` and plaquette weights `c`,
`𝒜_W(0) = ∑_p c_p (τ 1 − ½ (τ W(∂p) + τ W(∂p)⁻¹))` (the print's `A(U₀)` of (26), B.md:35, in
the holomorphic half-sum form). -/
theorem weightedWilsonActionC_zero_eq (τ : A →L[ℂ] ℂ) (c : LatticePlaquette X ι → ℂ)
    (W : LatticeLink X ι → unitary A) :
    weightedWilsonActionC e τ c W 0 =
      ∑ p : LatticePlaquette X ι, c p * (τ 1 - (τ ((plaquetteHolonomy e W p : unitary A) : A) +
        τ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) / 2) := by
  rw [weightedWilsonActionC, expField_zero, one_mul, MonoidHom.toHomUnits_smulOneHom_unitary]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h : plaquetteHolonomy e (Unitary.toUnits ∘ W) p =
      Unitary.toUnits (plaquetteHolonomy e W p) := by
    simp [plaquetteHolonomy, squareHolonomy]
  rw [h, ← map_inv, Unitary.val_toUnits_apply, Unitary.val_toUnits_apply]

/-- **The complex split of the holomorphic Wilson action at a background** (the expansion by
degree behind CMP 102b (26), (29)–(30), B.md:35, :53, :59, at a background `U₀` of any flux, for
`A` in the complexified Lie algebra, B.md:61; the cubic part separated as
`Re U₀(∂p) = 1 + (Re U₀(∂p) − 1)` before (38)–(39), B.md:119). Said first: an identity, not a
bound; the degree-one and degree-two parts are the Taylor half-sums, NOT identified here with
`⟨A, J⟩` of (27) and `½ ⟨A, Δ A⟩` of (26). For a unitary background `W`, a trace functional
`τ`, plaquette weights `c` and EVERY complex field `Z`,
`𝒜_W(Z) = 𝒜_W(0) − ∑_p c_p ½ (τ ((T₂ − T₁)(y) W_p) + τ (W_p⁻¹ (T₂ − T₁)(y′)))
− ∑_p c_p ½ (τ ((T₃ − T₂)(y) W_p) + τ (W_p⁻¹ (T₃ − T₂)(y′)))
− ∑_p c_p ½ (τ ((T₄ − T₃)(y)) + τ ((T₄ − T₃)(y′)))
− ∑_p c_p ½ (τ ((T₄ − T₃)(y) (W_p − 1)) + τ ((W_p⁻¹ − 1) (T₄ − T₃)(y′)))
− ∑_p c_p ½ (τ (R₄(y) W_p) + τ (W_p⁻¹ R₄(y′)))`, `𝒜_W = weightedWilsonActionC e τ c W`,
`y = i g`, `y′ = −i g^{rev}`, `g = covPathGens e W Z` on `∂p`, `W_p` the background holonomy,
`T_k = List.expProdTaylor k`, `R₄ = ∏ exp − T₄`: the action of the background (the first term,
`weightedWilsonActionC_zero_eq`), the degree-one and degree-two parts, the flat-form cubic of the
covariant generators, the cubic part carrying `W_p − 1` and the remainder of degree `≥ 4`
(`trace_plaquetteHolonomy_expField_smul_add_inv_eq` at `t = 1`). -/
theorem weightedWilsonActionC_eq_sub_linear_sub_quadratic_sub_cubic_sub_quartic
    (τ : A →L[ℂ] ℂ) (c : LatticePlaquette X ι → ℂ) (W : LatticeLink X ι → unitary A)
    (Z : LatticeLink X ι → A) :
    weightedWilsonActionC e τ c W Z =
      weightedWilsonActionC e τ c W 0 -
      ∑ p, c p * ((2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 2 ((covPathGens e W Z p.site (squareWord p)).map
              (Complex.I • ·)) -
            List.expProdTaylor 1 ((covPathGens e W Z p.site (squareWord p)).map
              (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
            (List.expProdTaylor 2 ((covPathGens e W Z p.site (squareWord p)).reverse.map
                ((-Complex.I) • ·)) -
              List.expProdTaylor 1 ((covPathGens e W Z p.site (squareWord p)).reverse.map
                ((-Complex.I) • ·)))))) -
      ∑ p, c p * ((2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 3 ((covPathGens e W Z p.site (squareWord p)).map
              (Complex.I • ·)) -
            List.expProdTaylor 2 ((covPathGens e W Z p.site (squareWord p)).map
              (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
            (List.expProdTaylor 3 ((covPathGens e W Z p.site (squareWord p)).reverse.map
                ((-Complex.I) • ·)) -
              List.expProdTaylor 2 ((covPathGens e W Z p.site (squareWord p)).reverse.map
                ((-Complex.I) • ·)))))) -
      ∑ p, c p * ((2 : ℂ)⁻¹ *
        (τ (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
              (Complex.I • ·)) -
            List.expProdTaylor 3 ((covPathGens e W Z p.site (squareWord p)).map
              (Complex.I • ·))) +
          τ (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)) -
            List.expProdTaylor 3 ((covPathGens e W Z p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·))))) -
      ∑ p, c p * ((2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
              (Complex.I • ·)) -
            List.expProdTaylor 3 ((covPathGens e W Z p.site (squareWord p)).map
              (Complex.I • ·))) * (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
          τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
                ((-Complex.I) • ·)) -
              List.expProdTaylor 3 ((covPathGens e W Z p.site (squareWord p)).reverse.map
                ((-Complex.I) • ·)))))) -
      ∑ p, c p * ((2 : ℂ)⁻¹ *
        (τ (((((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
            List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
              (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
            ((((covPathGens e W Z p.site (squareWord p)).reverse.map
                ((-Complex.I) • ·)).map exp).prod -
              List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
                ((-Complex.I) • ·)))))) := by
  rw [weightedWilsonActionC_zero_eq, weightedWilsonActionC,
    MonoidHom.toHomUnits_smulOneHom_unitary]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [← mul_sub]
  congr 1
  obtain ⟨g, hg⟩ : ∃ g : List A, g = covPathGens e W Z p.site (squareWord p) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : A, P = ((plaquetteHolonomy e W p : unitary A) : A) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : A, P' = (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) :=
    ⟨_, rfl⟩
  have hsplit := trace_plaquetteHolonomy_expField_smul_add_inv_eq e τ W Z 1 p
    (y := g.map (Complex.I • ·)) (y' := g.reverse.map ((-Complex.I) • ·))
    (by rw [hg]; rfl) (by rw [hg]; rfl)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Complex.ofReal_one, one_pow, one_mul, one_smul, List.map_id', Nat.reduceAdd] at hsplit
  rw [← hg, ← hP, ← hP']
  rw [← hP, ← hP'] at hsplit
  have h0 : τ ((List.expProdTaylor 1 (g.map (Complex.I • ·)) -
      List.expProdTaylor 0 (g.map (Complex.I • ·))) * P) = τ P := by
    rw [List.expProdTaylor_one, List.expProdTaylor_zero, sub_zero, one_mul]
  have h0' : τ (P' * (List.expProdTaylor 1 (g.reverse.map ((-Complex.I) • ·)) -
      List.expProdTaylor 0 (g.reverse.map ((-Complex.I) • ·)))) = τ P' := by
    rw [List.expProdTaylor_one, List.expProdTaylor_zero, sub_zero, mul_one]
  have hc : τ ((List.expProdTaylor 4 (g.map (Complex.I • ·)) -
      List.expProdTaylor 3 (g.map (Complex.I • ·))) * P) =
      τ (List.expProdTaylor 4 (g.map (Complex.I • ·)) -
        List.expProdTaylor 3 (g.map (Complex.I • ·))) +
      τ ((List.expProdTaylor 4 (g.map (Complex.I • ·)) -
        List.expProdTaylor 3 (g.map (Complex.I • ·))) * (P - 1)) := by
    rw [← map_add τ]
    congr 1
    rw [mul_sub, mul_one]
    abel
  have hc' : τ (P' * (List.expProdTaylor 4 (g.reverse.map ((-Complex.I) • ·)) -
      List.expProdTaylor 3 (g.reverse.map ((-Complex.I) • ·)))) =
      τ (List.expProdTaylor 4 (g.reverse.map ((-Complex.I) • ·)) -
        List.expProdTaylor 3 (g.reverse.map ((-Complex.I) • ·))) +
      τ ((P' - 1) * (List.expProdTaylor 4 (g.reverse.map ((-Complex.I) • ·)) -
        List.expProdTaylor 3 (g.reverse.map ((-Complex.I) • ·)))) := by
    rw [← map_add τ]
    congr 1
    rw [sub_mul, one_mul]
    abel
  rw [h0, h0', hc, hc'] at hsplit
  rw [hsplit]
  ring

end LatticeGauge
