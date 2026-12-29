/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Plaquettes along the complexified gauge orbit

T. Bałaban, CMP 109 (1987), (1.10): the spaces `𝒰^c_j(X, α₀, α₁)` are unions of orbits of the
gauge transformations `(𝐔, 𝐉)^u = (u₋ 𝐔 u₊⁻¹, R(u₋) 𝐉)` with values in the complexification
`G^c`, and conditions (1.11), (1.14) bound `|∂𝐔 - 1|` on the plaquettes of `X`. A gauge
transformation conjugates the holonomy of a plaquette by the frame at its base site
(`plaquetteHolonomy_gaugeTransform`), and conjugation by a unit cannot bring a unitary closer to
`1` (`Unitary.norm_sub_one_le_norm_units_conj`: the spectral radius of the normal element `w - 1`).
So a plaquette far from `1` in a unitary configuration stays far from `1` at EVERY representative of
its orbit under the units `Aˣ` (a fortiori under `G^c`).

* `norm_sub_one_le_norm_plaquetteHolonomy_pairGaugeTransform`: for a unitary field `U`, every
  current `J`, every gauge `u : X → Aˣ` and every plaquette `q`,
  `‖∂U(q) - 1‖ ≤ ‖∂(u · (U, J)).1 (q) - 1‖`.
* `two_le_norm_plaquetteHolonomy_sub_one_add_of_edge`: at an edge contact (sites `A = z + e ν`,
  `B = z + e μ`, `A + e κ`, `B + e κ` in `Ξ`) with the link `A → A + e μ` carrying `-1` and the
  five other links of the plaquettes at `A` in `(μ, κ)` and at `B` in `(ν, κ)` that meet `Ξ`
  carrying `1`: every field `E` equal to a gauge transform `u · V` on the links meeting `Ξ` (with
  ANY values on the other links) has `‖∂E(p₁) - 1‖ + ‖∂E(p₂) - 1‖ ≥ 2` on these two plaquettes,
  which meet `Ξ` (the free link `A + e μ → A + e μ + e κ` is shared; a point of the spectrum of the
  transported free link gives the two bounds).
-/

@[expose] public section

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [LinearOrder ι] [CStarAlgebra A] (e : ι → X)

/-- **A plaquette stays as far from `1` along the complexified gauge orbit** (CMP 109 (1.10) with
(1.11), (1.14)): for a unitary field `U`, a current `J` and every gauge transformation
`u : X → Aˣ` (values in all units, a fortiori in `G^c`), the holonomy of the first component of
`(u · (U, J))` around `q` is at least as far from `1` as that of `U`. -/
theorem norm_sub_one_le_norm_plaquetteHolonomy_pairGaugeTransform
    (U : LatticeLink X ι → unitary A) (J : LatticeLink X ι → A) (u : X → Aˣ)
    (q : LatticePlaquette X ι) :
    ‖((plaquetteHolonomy e U q : unitary A) : A) - 1‖ ≤
      ‖((plaquetteHolonomy e (pairGaugeTransform e u (Unitary.toUnits ∘ U, J)).1 q : Aˣ) : A) -
        1‖ := by
  have h0 : plaquetteHolonomy e (Unitary.toUnits ∘ U) q =
      Unitary.toUnits (plaquetteHolonomy e U q) := by
    simp only [plaquetteHolonomy, squareHolonomy, Function.comp_apply, map_mul, map_inv]
  have h1 : plaquetteHolonomy e (pairGaugeTransform e u (Unitary.toUnits ∘ U, J)).1 q =
      u q.site * Unitary.toUnits (plaquetteHolonomy e U q) * (u q.site)⁻¹ := by
    change plaquetteHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u
      (Unitary.toUnits ∘ U)) q = _
    rw [plaquetteHolonomy_gaugeTransform, h0]
  have h2 : (((u q.site * Unitary.toUnits (plaquetteHolonomy e U q) * (u q.site)⁻¹ : Aˣ)) : A) -
      1 = (u q.site : A) * (((plaquetteHolonomy e U q : unitary A) : A) - 1) *
        (((u q.site)⁻¹ : Aˣ) : A) := by
    simp only [Units.val_mul, Unitary.val_toUnits_apply, mul_sub, sub_mul, mul_one,
      Units.mul_inv]
  rw [h1, h2]
  exact Unitary.norm_sub_one_le_norm_units_conj (plaquetteHolonomy e U q).2 _

/-- **Two plaquettes at an edge contact stay away from `1` together, for every extension**
(CMP 109 (1.10), (1.14); the plaquettes intersecting `Ξ` read through an extension off the links
meeting `Ξ`: the reading R3 of review RV117 A1, a READING). Let `A = z + e ν`, `B = z + e μ`,
`A + e κ`, `B + e κ` lie in `Ξ`
(`μ, ν < κ`), let `V` carry `-1` on the link `A → A + e μ` and `1` on the links `A + e κ → ·` in
direction `μ`, `A → ·` in direction `κ`, `B → ·` in direction `ν`, `B + e κ → ·` in direction `ν`
and `B → ·` in direction `κ`. For every gauge `u : X → Aˣ` and every field `E` equal to
`u · V` on the links meeting `Ξ`, the plaquettes at `A` in `(μ, κ)` and at `B` in `(ν, κ)` meet
`Ξ` and `‖∂E(p₁) - 1‖ + ‖∂E(p₂) - 1‖ ≥ 2`: with `g` the free link at `A + e μ = B + e ν` read in
the frames of its ends, `∂E(p₁) = u_A (-g) u_A⁻¹` and `∂E(p₂) = u_B g u_B⁻¹`
(`spectrum.norm_sub_le_norm_units_conj_add` at `c = -1`, `c' = 1`). -/
theorem two_le_norm_plaquetteHolonomy_sub_one_add_of_edge [Nontrivial A] {Ξ : Set X} {μ ν κ : ι}
    (hμκ : μ < κ) (hνκ : ν < κ) {z : X} (hA : z + e ν ∈ Ξ) (hB : z + e μ ∈ Ξ)
    (hAκ : z + e ν + e κ ∈ Ξ) (hBκ : z + e μ + e κ ∈ Ξ) {V : LatticeLink X ι → Aˣ}
    (h1 : ((V ⟨z + e ν, μ⟩ : Aˣ) : A) = -1) (h2 : V ⟨z + e ν + e κ, μ⟩ = 1)
    (h3 : V ⟨z + e ν, κ⟩ = 1) (h4 : V ⟨z + e μ, ν⟩ = 1) (h5 : V ⟨z + e μ + e κ, ν⟩ = 1)
    (h6 : V ⟨z + e μ, κ⟩ = 1) (u : X → Aˣ) {E : LatticeLink X ι → Aˣ}
    (hE : ∀ l, l.Meets e Ξ → E l = gaugeTransform LatticeLink.site (LatticeLink.target e) u V l) :
    (⟨z + e ν, μ, κ, hμκ⟩ : LatticePlaquette X ι).Meets e Ξ ∧
      (⟨z + e μ, ν, κ, hνκ⟩ : LatticePlaquette X ι).Meets e Ξ ∧
      2 ≤ ‖((plaquetteHolonomy e E ⟨z + e ν, μ, κ, hμκ⟩ : Aˣ) : A) - 1‖ +
        ‖((plaquetteHolonomy e E ⟨z + e μ, ν, κ, hνκ⟩ : Aˣ) : A) - 1‖ := by
  refine ⟨Or.inl hA, Or.inl hB, ?_⟩
  have hy : z + e μ + e ν = z + e ν + e μ := add_right_comm _ _ _
  have hyA : z + e ν + e κ + e μ = z + e ν + e μ + e κ := add_right_comm _ _ _
  have hyB : z + e μ + e κ + e ν = z + e ν + e μ + e κ := by abel
  obtain ⟨g, hg⟩ : ∃ g : Aˣ, g = (u (z + e ν + e μ))⁻¹ * E ⟨z + e ν + e μ, κ⟩ *
      u (z + e ν + e μ + e κ) := ⟨_, rfl⟩
  have e1 : E ⟨z + e ν, μ⟩ = u (z + e ν) * V ⟨z + e ν, μ⟩ * (u (z + e ν + e μ))⁻¹ :=
    hE _ (Or.inl hA)
  have e2 : E ⟨z + e ν + e κ, μ⟩ = u (z + e ν + e κ) * (u (z + e ν + e μ + e κ))⁻¹ := by
    rw [hE _ (Or.inl hAκ), gaugeTransform_apply, h2, mul_one, ← hyA]
    rfl
  have e3 : E ⟨z + e ν, κ⟩ = u (z + e ν) * (u (z + e ν + e κ))⁻¹ := by
    rw [hE _ (Or.inl hA), gaugeTransform_apply, h3, mul_one]
    rfl
  have e4 : E ⟨z + e μ, ν⟩ = u (z + e μ) * (u (z + e ν + e μ))⁻¹ := by
    rw [hE _ (Or.inl hB), gaugeTransform_apply, h4, mul_one, ← hy]
    rfl
  have e5 : E ⟨z + e μ + e κ, ν⟩ = u (z + e μ + e κ) * (u (z + e ν + e μ + e κ))⁻¹ := by
    rw [hE _ (Or.inl hBκ), gaugeTransform_apply, h5, mul_one, ← hyB]
    rfl
  have e6 : E ⟨z + e μ, κ⟩ = u (z + e μ) * (u (z + e μ + e κ))⁻¹ := by
    rw [hE _ (Or.inl hB), gaugeTransform_apply, h6, mul_one]
    rfl
  have H1 : plaquetteHolonomy e E ⟨z + e ν, μ, κ, hμκ⟩ =
      u (z + e ν) * (V ⟨z + e ν, μ⟩ * g) * (u (z + e ν))⁻¹ := by
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [e1, e2, e3, hg]
    group
  have H2 : plaquetteHolonomy e E ⟨z + e μ, ν, κ, hνκ⟩ = u (z + e μ) * g * (u (z + e μ))⁻¹ := by
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [hy, e4, e5, e6, hg]
    group
  have K1 : ((plaquetteHolonomy e E ⟨z + e ν, μ, κ, hμκ⟩ : Aˣ) : A) - 1 =
      -((u (z + e ν) : A) * ((g : A) - algebraMap ℂ A (-1)) * ((u (z + e ν))⁻¹ : Aˣ)) := by
    rw [H1, map_neg, map_one, sub_neg_eq_add, mul_add, add_mul, mul_one, Units.mul_inv]
    simp only [Units.val_mul, h1, neg_mul, one_mul, mul_neg, neg_add, sub_eq_add_neg]
  have K2 : ((plaquetteHolonomy e E ⟨z + e μ, ν, κ, hνκ⟩ : Aˣ) : A) - 1 =
      (u (z + e μ) : A) * ((g : A) - algebraMap ℂ A 1) * ((u (z + e μ))⁻¹ : Aˣ) := by
    rw [H2, map_one, mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]
  have H := spectrum.norm_sub_le_norm_units_conj_add (g : A) (-1) 1 (u (z + e ν)) (u (z + e μ))
  rw [K1, K2, norm_neg]
  refine le_of_eq_of_le ?_ H
  norm_num

end LatticeGauge
