/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionLegRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.MarkDerivativeCauchy
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.MapDerivTwoGenerators
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormPolymerSum
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedCauchyGain

/-!
# The mixed placements of the polymer interaction: the bound of `K₄`

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms, the mixed derivative
(l.18697-18756). On an activity kernel with its legs the two mark derivatives act on two legs, on
the same leg, on the kernel and a leg, or both on the kernel (l.18709-18712); `K₄` collects these
placements over the polymers.

* `AbelianGauge.sum_legMixedDeriv_le_of_chain`: the summed mixed differentiated leg
  `2 C_H² ε_c ε_{c'} s_F³ e^{-(γ/2) d₀} (e^{-(γ/2) d₁} + e^{-(γ/2) d₂})` (l.18715-18720) from the
  chain majorant eq:interacting-leg-mixed (l.17498-17503).
* `AbelianGauge.treeSumNorm_one_mapDeriv_le_of_rows`,
  `AbelianGauge.treeSumNorm_one_sum_ι_mul_mapDeriv_le_of_rows`,
  `AbelianGauge.treeSumNorm_one_map_add_norm_algebraMapInv_le`: one polymer at weight one, with a
  derivative on one leg, on two legs, or on the kernel together with its constant term.
* `AbelianGauge.treeSumNorm_mixedPlacements_add_norm_le`: the bound
  `N_G(K₄; 1) + |∂_c ∂_{c'} V₀| ≤ 256 C_H² s_F⁴ K_pol p_β q_x² e^{-ϑ₀(d_sep - 4M - 4)}`
  (l.18753-18756), a REDUCTION; its conclusion is the premise `hK₄` of
  `treeNorms_polymerInteraction_le_of_mixedSplit`.
-/

@[expose] public section

noncomputable section

open Function Metric Finset Module ExteriorAlgebra

namespace AbelianGauge

section Rows

variable {R N J M I : Type*} [SeminormedCommRing R] [AddCommGroup N] [Module R N] [Fintype J]
  [LinearOrder J] [AddCommGroup M] [Module R M] [Fintype I] [LinearOrder I]

omit [LinearOrder J] [Fintype I] [LinearOrder I] in
/-- **The summed mixed differentiated leg at weight one** (QED3.tex 31a47c5, proof of
prop:interacting-differentiated-norms, l.18715-18720:
`2 C_H² ε_c ε_{c'} s_F³ e^{-(γ/2) d₀} (e^{-(γ/2) d₁} + e^{-(γ/2) d₂})`, `d₀ = d(P_c⁺, P_{c'}⁺)`,
`d₁ = d(X⁺, P_c⁺)`, `d₂ = d(X⁺, P_{c'}⁺)`, l.18698-18700). PREMISES, named first: the chain
majorant of the mixed leg derivative eq:interacting-leg-mixed (l.17498-17503) at `E = e^{-γ d}`
with the positions as a pair and the two orders of the chains; the comparisons `d₁ ≤ d(w_k, z)`,
`d₂ ≤ d(w_k, z')` for the positions `w_k` and `z ∈ P_c⁺`, `z' ∈ P_{c'}⁺`, and `d₀ ≤ d(z, z')`,
`d₀ ≤ d(z', z)`; the lattice sum at the rate `γ/2` (l.17444-17447) and `d ≥ 0`. CONCLUSION:
`∑ⱼ |G(bᵢ)ⱼ| ≤ 2 C_H² ε_c ε_{c'} s_F³ e^{-(γ/2) d₀} (e^{-(γ/2) d₁} + e^{-(γ/2) d₂})`. -/
theorem sum_legMixedDeriv_le_of_chain {P Y : Type*} [Fintype Y] [DecidableEq Y]
    (b : Basis I R M) (b' : Basis J R N) (G : M →ₗ[R] N) (𝒳 : Finset P) (supp : P → Finset I)
    (d₁ d₂ : P → ℝ) (d₀ : ℝ) (Pc Pc' : Finset Y) (π' : J → Y) (pos : I → Fin 2 → Y)
    (d : Y → Y → ℝ) {γ CH εc εc' sF : ℝ} (hγ : 0 ≤ γ) (hεc : 0 ≤ εc) (hεc' : 0 ≤ εc')
    (hd0 : ∀ x y, 0 ≤ d x y)
    (hsum : ∀ x, ∑ y, Real.exp (-(γ / 2 * d x y)) ≤ sF)
    (hmaj : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ y',
      ∑ j ∈ univ.filter (fun j ↦ π' j = y'), ‖b'.repr (G (b i)) j‖ ≤
        CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pc, ∑ z' ∈ Pc',
          (Real.exp (-(γ * d (pos i k) z)) * Real.exp (-(γ * d z z')) *
              Real.exp (-(γ * d z' y')) +
            Real.exp (-(γ * d (pos i k) z')) * Real.exp (-(γ * d z' z)) *
              Real.exp (-(γ * d z y'))))
    (hd₁ : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k, ∀ z ∈ Pc, d₁ X ≤ d (pos i k) z)
    (hd₂ : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k, ∀ z' ∈ Pc', d₂ X ≤ d (pos i k) z')
    (hd₀ : ∀ z ∈ Pc, ∀ z' ∈ Pc', d₀ ≤ d z z' ∧ d₀ ≤ d z' z) :
    ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∑ j, ‖b'.repr (G (b i)) j‖ ≤
      2 * CH ^ 2 * εc * εc' * sF ^ 3 * Real.exp (-(γ / 2 * d₀)) *
        (Real.exp (-(γ / 2 * d₁ X)) + Real.exp (-(γ / 2 * d₂ X))) := by
  intro X hX i hi
  have he : ∀ u : ℝ, 0 ≤ Real.exp u := fun u ↦ (Real.exp_pos u).le
  have hC0 : 0 ≤ CH ^ 2 * εc * εc' := mul_nonneg (mul_nonneg (sq_nonneg CH) hεc) hεc'
  have hsF0 : 0 ≤ sF :=
    (sum_nonneg fun y _ ↦ he (-(γ / 2 * d (pos i 0) y))).trans (hsum (pos i 0))
  have hrow : ∀ z, ∑ y', Real.exp (-(γ * d z y')) ≤ sF := fun z ↦
    (sum_le_sum fun y' _ ↦ Real.exp_le_exp.2 (by nlinarith [mul_nonneg hγ (hd0 z y')])).trans
      (hsum z)
  have hsub : ∀ (S : Finset Y) (x : Y), ∑ z ∈ S, Real.exp (-(γ / 2 * d x z)) ≤ sF :=
    fun S x ↦ (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun z _ _ ↦ he _).trans (hsum x)
  have hsplit : ∀ a u : ℝ, a ≤ u →
      Real.exp (-(γ * u)) ≤ Real.exp (-(γ / 2 * a)) * Real.exp (-(γ / 2 * u)) := by
    intro a u h
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left h hγ]
  have hA₁ : ∀ k, ∑ z ∈ Pc, ∑ z' ∈ Pc', ∑ y', Real.exp (-(γ * d (pos i k) z)) *
      Real.exp (-(γ * d z z')) * Real.exp (-(γ * d z' y')) ≤
      Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₁ X)) * sF ^ 3 := by
    intro k
    calc ∑ z ∈ Pc, ∑ z' ∈ Pc', ∑ y', Real.exp (-(γ * d (pos i k) z)) *
          Real.exp (-(γ * d z z')) * Real.exp (-(γ * d z' y'))
        ≤ ∑ z ∈ Pc, ∑ z' ∈ Pc', Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₁ X)) * sF *
          (Real.exp (-(γ / 2 * d (pos i k) z)) * Real.exp (-(γ / 2 * d z z'))) := by
          refine sum_le_sum fun z hz ↦ sum_le_sum fun z' hz' ↦ ?_
          rw [← mul_sum]
          calc Real.exp (-(γ * d (pos i k) z)) * Real.exp (-(γ * d z z')) *
                ∑ y', Real.exp (-(γ * d z' y'))
              ≤ Real.exp (-(γ / 2 * d₁ X)) * Real.exp (-(γ / 2 * d (pos i k) z)) *
                (Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d z z'))) * sF :=
                mul_le_mul (mul_le_mul (hsplit _ _ (hd₁ X hX i hi k z hz))
                  (hsplit _ _ (hd₀ z hz z' hz').1) (he _) (mul_nonneg (he _) (he _)))
                  (hrow z') (sum_nonneg fun _ _ ↦ he _)
                  (mul_nonneg (mul_nonneg (he _) (he _)) (mul_nonneg (he _) (he _)))
            _ = _ := by ring
      _ = ∑ z ∈ Pc, Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₁ X)) * sF *
          Real.exp (-(γ / 2 * d (pos i k) z)) * ∑ z' ∈ Pc', Real.exp (-(γ / 2 * d z z')) := by
          refine sum_congr rfl fun z _ ↦ ?_
          rw [mul_sum]
          exact sum_congr rfl fun z' _ ↦ by ring
      _ ≤ ∑ z ∈ Pc, Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₁ X)) * sF *
          Real.exp (-(γ / 2 * d (pos i k) z)) * sF :=
          sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hsub Pc' z)
            (mul_nonneg (mul_nonneg (mul_nonneg (he _) (he _)) hsF0) (he _))
      _ = Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₁ X)) * sF * sF *
          ∑ z ∈ Pc, Real.exp (-(γ / 2 * d (pos i k) z)) := by
          rw [mul_sum]
          exact sum_congr rfl fun z _ ↦ by ring
      _ ≤ Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₁ X)) * sF * sF * sF :=
          mul_le_mul_of_nonneg_left (hsub Pc (pos i k))
            (mul_nonneg (mul_nonneg (mul_nonneg (he _) (he _)) hsF0) hsF0)
      _ = Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₁ X)) * sF ^ 3 := by ring
  have hA₂ : ∀ k, ∑ z ∈ Pc, ∑ z' ∈ Pc', ∑ y', Real.exp (-(γ * d (pos i k) z')) *
      Real.exp (-(γ * d z' z)) * Real.exp (-(γ * d z y')) ≤
      Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₂ X)) * sF ^ 3 := by
    intro k
    calc ∑ z ∈ Pc, ∑ z' ∈ Pc', ∑ y', Real.exp (-(γ * d (pos i k) z')) *
          Real.exp (-(γ * d z' z)) * Real.exp (-(γ * d z y'))
        ≤ ∑ z ∈ Pc, ∑ z' ∈ Pc', Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₂ X)) * sF *
          (Real.exp (-(γ / 2 * d (pos i k) z')) * Real.exp (-(γ / 2 * d z' z))) := by
          refine sum_le_sum fun z hz ↦ sum_le_sum fun z' hz' ↦ ?_
          rw [← mul_sum]
          calc Real.exp (-(γ * d (pos i k) z')) * Real.exp (-(γ * d z' z)) *
                ∑ y', Real.exp (-(γ * d z y'))
              ≤ Real.exp (-(γ / 2 * d₂ X)) * Real.exp (-(γ / 2 * d (pos i k) z')) *
                (Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d z' z))) * sF :=
                mul_le_mul (mul_le_mul (hsplit _ _ (hd₂ X hX i hi k z' hz'))
                  (hsplit _ _ (hd₀ z hz z' hz').2) (he _) (mul_nonneg (he _) (he _)))
                  (hrow z) (sum_nonneg fun _ _ ↦ he _)
                  (mul_nonneg (mul_nonneg (he _) (he _)) (mul_nonneg (he _) (he _)))
            _ = _ := by ring
      _ = ∑ z' ∈ Pc', ∑ z ∈ Pc, Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₂ X)) * sF *
          (Real.exp (-(γ / 2 * d (pos i k) z')) * Real.exp (-(γ / 2 * d z' z))) := sum_comm
      _ = ∑ z' ∈ Pc', Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₂ X)) * sF *
          Real.exp (-(γ / 2 * d (pos i k) z')) * ∑ z ∈ Pc, Real.exp (-(γ / 2 * d z' z)) := by
          refine sum_congr rfl fun z' _ ↦ ?_
          rw [mul_sum]
          exact sum_congr rfl fun z _ ↦ by ring
      _ ≤ ∑ z' ∈ Pc', Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₂ X)) * sF *
          Real.exp (-(γ / 2 * d (pos i k) z')) * sF :=
          sum_le_sum fun z' _ ↦ mul_le_mul_of_nonneg_left (hsub Pc z')
            (mul_nonneg (mul_nonneg (mul_nonneg (he _) (he _)) hsF0) (he _))
      _ = Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₂ X)) * sF * sF *
          ∑ z' ∈ Pc', Real.exp (-(γ / 2 * d (pos i k) z')) := by
          rw [mul_sum]
          exact sum_congr rfl fun z' _ ↦ by ring
      _ ≤ Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₂ X)) * sF * sF * sF :=
          mul_le_mul_of_nonneg_left (hsub Pc' (pos i k))
            (mul_nonneg (mul_nonneg (mul_nonneg (he _) (he _)) hsF0) hsF0)
      _ = Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₂ X)) * sF ^ 3 := by ring
  calc ∑ j, ‖b'.repr (G (b i)) j‖
      = ∑ y', ∑ j ∈ univ.filter (fun j ↦ π' j = y'), ‖b'.repr (G (b i)) j‖ :=
        (sum_fiberwise univ π' _).symm
    _ ≤ ∑ y', CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pc, ∑ z' ∈ Pc',
          (Real.exp (-(γ * d (pos i k) z)) * Real.exp (-(γ * d z z')) *
              Real.exp (-(γ * d z' y')) +
            Real.exp (-(γ * d (pos i k) z')) * Real.exp (-(γ * d z' z)) *
              Real.exp (-(γ * d z y'))) := sum_le_sum fun y' _ ↦ hmaj X hX i hi y'
    _ = CH ^ 2 * εc * εc' * ∑ k, ∑ y', ∑ z ∈ Pc, ∑ z' ∈ Pc',
          (Real.exp (-(γ * d (pos i k) z)) * Real.exp (-(γ * d z z')) *
              Real.exp (-(γ * d z' y')) +
            Real.exp (-(γ * d (pos i k) z')) * Real.exp (-(γ * d z' z)) *
              Real.exp (-(γ * d z y'))) := by
        rw [← mul_sum]
        congr 1
        exact sum_comm
    _ = CH ^ 2 * εc * εc' * ∑ k,
          ((∑ z ∈ Pc, ∑ z' ∈ Pc', ∑ y', Real.exp (-(γ * d (pos i k) z)) *
              Real.exp (-(γ * d z z')) * Real.exp (-(γ * d z' y'))) +
            ∑ z ∈ Pc, ∑ z' ∈ Pc', ∑ y', Real.exp (-(γ * d (pos i k) z')) *
              Real.exp (-(γ * d z' z)) * Real.exp (-(γ * d z y'))) := by
        congr 1
        refine sum_congr rfl fun k _ ↦ ?_
        calc ∑ y', ∑ z ∈ Pc, ∑ z' ∈ Pc',
              (Real.exp (-(γ * d (pos i k) z)) * Real.exp (-(γ * d z z')) *
                  Real.exp (-(γ * d z' y')) +
                Real.exp (-(γ * d (pos i k) z')) * Real.exp (-(γ * d z' z)) *
                  Real.exp (-(γ * d z y')))
            = ∑ z ∈ Pc, ∑ y', ∑ z' ∈ Pc',
              (Real.exp (-(γ * d (pos i k) z)) * Real.exp (-(γ * d z z')) *
                  Real.exp (-(γ * d z' y')) +
                Real.exp (-(γ * d (pos i k) z')) * Real.exp (-(γ * d z' z)) *
                  Real.exp (-(γ * d z y'))) := sum_comm
          _ = ∑ z ∈ Pc, ∑ z' ∈ Pc', ∑ y',
              (Real.exp (-(γ * d (pos i k) z)) * Real.exp (-(γ * d z z')) *
                  Real.exp (-(γ * d z' y')) +
                Real.exp (-(γ * d (pos i k) z')) * Real.exp (-(γ * d z' z)) *
                  Real.exp (-(γ * d z y'))) := sum_congr rfl fun z _ ↦ sum_comm
          _ = _ := by simp only [sum_add_distrib]
    _ ≤ CH ^ 2 * εc * εc' * ∑ _k : Fin 2,
          (Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₁ X)) * sF ^ 3 +
            Real.exp (-(γ / 2 * d₀)) * Real.exp (-(γ / 2 * d₂ X)) * sF ^ 3) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ add_le_add (hA₁ k) (hA₂ k)) hC0
    _ = 2 * CH ^ 2 * εc * εc' * sF ^ 3 * Real.exp (-(γ / 2 * d₀)) *
          (Real.exp (-(γ / 2 * d₁ X)) + Real.exp (-(γ / 2 * d₂ X))) := by
        rw [Fin.sum_univ_two]
        ring

/-- **One differentiated leg at weight one** (QED3.tex 31a47c5, proof of
prop:interacting-differentiated-norms, l.18727-18728): if the legs of the generators in `supp`
satisfy `∑ⱼ ‖f(bᵢ)ⱼ‖ ≤ h_L` and `∑ⱼ ‖g(bᵢ)ⱼ‖ ≤ ρ` with `h_L ≥ 1`, and the monomials of `x` lie in
`supp`, then `N_G(mapDeriv f g x; 1) ≤ ρ ‖x‖_{5 h_L h_G}` (`treeSumNorm_mapDeriv_le` at `a = 2`,
and the count `n 2ⁿ h_Gⁿ h_L^{n-1} ≤ (5 h_L h_G)ⁿ`). -/
theorem treeSumNorm_one_mapDeriv_le_of_rows (b : Basis I R M) (b' : Basis J R N)
    (f g : M →ₗ[R] N) (supp : Finset I) {hL hG ρ : ℝ} (hhL : 1 ≤ hL) (hhG : 0 ≤ hG)
    (hρ : 0 ≤ ρ) (hf : ∀ i ∈ supp, ∑ j, ‖b'.repr (f (b i)) j‖ ≤ hL)
    (hg : ∀ i ∈ supp, ∑ j, ‖b'.repr (g (b i)) j‖ ≤ ρ) (x : ExteriorAlgebra R M)
    (hx : ∀ s, b.ExteriorAlgebra.repr x s ≠ 0 → s ⊆ supp) :
    treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv f g x) ≤
      ρ * weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) x := by
  have hL0 : 0 ≤ hL := zero_le_one.trans hhL
  have hrow : ∀ (φ : M →ₗ[R] N) (i : I),
      ∑ j, ‖b'.repr (φ (b i)) j‖ * (2 * hG * 1) = 2 * hG * ∑ j, ‖b'.repr (φ (b i)) j‖ :=
    fun φ i ↦ by
      rw [mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
  obtain ⟨w, hw_in, hw_out⟩ : ∃ w : I → ℝ, (∀ i ∈ supp, w i = 2 * hG * hL) ∧
      (∀ i ∉ supp, w i = ∑ j, ‖b'.repr (f (b i)) j‖ * (2 * hG * 1)) :=
    ⟨fun i ↦ if i ∈ supp then 2 * hG * hL else ∑ j, ‖b'.repr (f (b i)) j‖ * (2 * hG * 1),
      fun i hi ↦ ite_eq_left hi, fun i hi ↦ ite_eq_right hi⟩
  obtain ⟨δ, hδ_in, hδ_out⟩ : ∃ δ : I → ℝ, (∀ i ∈ supp, δ i = 2 * hG * ρ) ∧
      (∀ i ∉ supp, δ i = ∑ j, ‖b'.repr (g (b i)) j‖ * (2 * hG * 1)) :=
    ⟨fun i ↦ if i ∈ supp then 2 * hG * ρ else ∑ j, ‖b'.repr (g (b i)) j‖ * (2 * hG * 1),
      fun i hi ↦ ite_eq_left hi, fun i hi ↦ ite_eq_right hi⟩
  have hf' : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * (2 * hG * 1) ≤ w i := by
    intro i
    by_cases hi : i ∈ supp
    · rw [hw_in i hi, hrow f i]
      exact mul_le_mul_of_nonneg_left (hf i hi) (mul_nonneg zero_le_two hhG)
    · rw [hw_out i hi]
  have hg' : ∀ i, ∑ j, ‖b'.repr (g (b i)) j‖ * (2 * hG * 1) ≤ δ i := by
    intro i
    by_cases hi : i ∈ supp
    · rw [hδ_in i hi, hrow g i]
      exact mul_le_mul_of_nonneg_left (hg i hi) (mul_nonneg zero_le_two hhG)
    · rw [hδ_out i hi]
  have h2n : ∀ n : ℕ, (n : ℝ) ≤ 2 ^ n := fun n ↦ by exact_mod_cast n.lt_two_pow_self.le
  have hmain := treeSumNorm_mapDeriv_le b b' (a := 2) (c := 1) (W := fun _ ↦ 1)
    (ω := fun _ ↦ 1) hhG zero_le_one (fun _ ↦ zero_le_one) (fun s ↦ by simp) h2n hf' hg' x
  have hid : ∑ i, δ i * weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord i) x) =
      ∑ s, ‖b.ExteriorAlgebra.repr x s‖ * ∑ i ∈ s, δ i * ∏ k ∈ s.erase i, w k :=
    sum_mul_setWeightedCoeffNorm_contractLeft_coord b (fun t ↦ ∏ k ∈ t, w k) δ x
  have hdeg : ∀ n : ℕ, (n : ℝ) * (2 * hG * (2 * hG * hL) ^ (n - 1)) ≤ (5 * hL * hG) ^ n := by
    intro n
    rcases n with _ | m
    · simp
    · have h1 : ((m + 1 : ℕ) : ℝ) ≤ 2 ^ (m + 1) := by exact_mod_cast (m + 1).lt_two_pow_self.le
      have key : ((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1) ≤ 5 ^ (m + 1) :=
        calc ((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1) ≤ 2 ^ (m + 1) * 2 ^ (m + 1) :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num) _)
          _ = 4 ^ (m + 1) := by rw [← mul_pow]; norm_num
          _ ≤ 5 ^ (m + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h2 : hL ^ m ≤ hL ^ (m + 1) := pow_le_pow_right₀ hhL (Nat.le_succ m)
      calc ((m + 1 : ℕ) : ℝ) * (2 * hG * (2 * hG * hL) ^ (m + 1 - 1))
          = ((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1) * (hG ^ (m + 1) * hL ^ m) := by
            rw [Nat.add_sub_cancel]
            ring
        _ ≤ 5 ^ (m + 1) * (hG ^ (m + 1) * hL ^ (m + 1)) :=
            mul_le_mul key (mul_le_mul_of_nonneg_left h2 (pow_nonneg hhG _))
              (mul_nonneg (pow_nonneg hhG _) (pow_nonneg hL0 _)) (pow_nonneg (by norm_num) _)
        _ = (5 * hL * hG) ^ (m + 1) := by ring
  have hterm : ∀ s, ‖b.ExteriorAlgebra.repr x s‖ * ∑ i ∈ s, δ i * ∏ k ∈ s.erase i, w k ≤
      ρ * (‖b.ExteriorAlgebra.repr x s‖ * ∏ _i ∈ s, (5 * hL * hG)) := by
    intro s
    by_cases h0 : b.ExteriorAlgebra.repr x s = 0
    · simp [h0]
    · have hs := hx s h0
      have hi_eq : ∀ i ∈ s, δ i * ∏ k ∈ s.erase i, w k =
          2 * hG * ρ * (2 * hG * hL) ^ (s.card - 1) := fun i hi ↦ by
        rw [hδ_in i (hs hi), prod_congr rfl fun k hk ↦ hw_in k (hs (mem_of_mem_erase hk)),
          prod_const, card_erase_of_mem hi]
      rw [sum_congr rfl hi_eq, sum_const, nsmul_eq_mul, prod_const]
      have h := mul_le_mul_of_nonneg_left (hdeg s.card)
        (mul_nonneg hρ (norm_nonneg (b.ExteriorAlgebra.repr x s)))
      calc ‖b.ExteriorAlgebra.repr x s‖ *
            ((s.card : ℝ) * (2 * hG * ρ * (2 * hG * hL) ^ (s.card - 1)))
          = ρ * ‖b.ExteriorAlgebra.repr x s‖ *
            ((s.card : ℝ) * (2 * hG * (2 * hG * hL) ^ (s.card - 1))) := by ring
        _ ≤ ρ * ‖b.ExteriorAlgebra.repr x s‖ * (5 * hL * hG) ^ s.card := h
        _ = ρ * (‖b.ExteriorAlgebra.repr x s‖ * (5 * hL * hG) ^ s.card) := by ring
  calc treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv f g x)
      ≤ 1 * ∑ i, δ i * weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord i) x) :=
        hmain
    _ = ∑ s, ‖b.ExteriorAlgebra.repr x s‖ * ∑ i ∈ s, δ i * ∏ k ∈ s.erase i, w k := by
        rw [one_mul, hid]
    _ ≤ ∑ s, ρ * (‖b.ExteriorAlgebra.repr x s‖ * ∏ _i ∈ s, (5 * hL * hG)) :=
        sum_le_sum fun s _ ↦ hterm s
    _ = ρ * weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) x := by
        rw [weightedCoeffNorm, mul_sum]

/-- **Two differentiated legs at weight one** (QED3.tex 31a47c5, proof of
prop:interacting-differentiated-norms, l.18727-18728): if the legs of the generators in `supp`
satisfy `∑ⱼ ‖f(bᵢ)ⱼ‖ ≤ h_L`, `∑ⱼ ‖g(bᵢ)ⱼ‖ ≤ ρ` and `∑ⱼ ‖g'(bᵢ)ⱼ‖ ≤ ρ'` with `h_L ≥ 1`, and the
monomials of `x` lie in `supp`, then
`N_G(∑ᵢ ι(g bᵢ) mapDeriv f g' (∂ᵢ x); 1) ≤ ρ ρ' ‖x‖_{5 h_L h_G}`
(`treeSumNorm_sum_ι_mul_mapDeriv_le` at `a = 2`, and the count
`n (n - 1) 2ⁿ h_Gⁿ h_L^{n-2} ≤ (5 h_L h_G)ⁿ` from `n (n - 1) ≤ 2ⁿ`). -/
theorem treeSumNorm_one_sum_ι_mul_mapDeriv_le_of_rows (b : Basis I R M) (b' : Basis J R N)
    (f g g' : M →ₗ[R] N) (supp : Finset I) {hL hG ρ ρ' : ℝ} (hhL : 1 ≤ hL) (hhG : 0 ≤ hG)
    (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') (hf : ∀ i ∈ supp, ∑ j, ‖b'.repr (f (b i)) j‖ ≤ hL)
    (hg : ∀ i ∈ supp, ∑ j, ‖b'.repr (g (b i)) j‖ ≤ ρ)
    (hg' : ∀ i ∈ supp, ∑ j, ‖b'.repr (g' (b i)) j‖ ≤ ρ') (x : ExteriorAlgebra R M)
    (hx : ∀ s, b.ExteriorAlgebra.repr x s ≠ 0 → s ⊆ supp) :
    treeSumNorm b' hG (fun _ ↦ 1)
        (∑ i, ι R (g (b i)) * mapDeriv f g' (CliffordAlgebra.contractLeft (b.coord i) x)) ≤
      ρ * ρ' * weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) x := by
  have hL0 : 0 ≤ hL := zero_le_one.trans hhL
  have h5 : 0 ≤ 5 * hL * hG := mul_nonneg (mul_nonneg (by norm_num) hL0) hhG
  have hrow : ∀ (φ : M →ₗ[R] N) (i : I),
      ∑ j, ‖b'.repr (φ (b i)) j‖ * (2 * hG * 1) = 2 * hG * ∑ j, ‖b'.repr (φ (b i)) j‖ :=
    fun φ i ↦ by
      rw [mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
  obtain ⟨w, hw_in, hw_out⟩ : ∃ w : I → ℝ, (∀ i ∈ supp, w i = 2 * hG * hL) ∧
      (∀ i ∉ supp, w i = ∑ j, ‖b'.repr (f (b i)) j‖ * (2 * hG * 1)) :=
    ⟨fun i ↦ if i ∈ supp then 2 * hG * hL else ∑ j, ‖b'.repr (f (b i)) j‖ * (2 * hG * 1),
      fun i hi ↦ ite_eq_left hi, fun i hi ↦ ite_eq_right hi⟩
  obtain ⟨δ, hδ_in, hδ_out⟩ : ∃ δ : I → ℝ, (∀ i ∈ supp, δ i = 2 * hG * ρ) ∧
      (∀ i ∉ supp, δ i = ∑ j, ‖b'.repr (g (b i)) j‖ * (2 * hG * 1)) :=
    ⟨fun i ↦ if i ∈ supp then 2 * hG * ρ else ∑ j, ‖b'.repr (g (b i)) j‖ * (2 * hG * 1),
      fun i hi ↦ ite_eq_left hi, fun i hi ↦ ite_eq_right hi⟩
  obtain ⟨δ', hδ'_in, hδ'_out⟩ : ∃ δ' : I → ℝ, (∀ i ∈ supp, δ' i = 2 * hG * ρ') ∧
      (∀ i ∉ supp, δ' i = ∑ j, ‖b'.repr (g' (b i)) j‖ * (2 * hG * 1)) :=
    ⟨fun i ↦ if i ∈ supp then 2 * hG * ρ' else ∑ j, ‖b'.repr (g' (b i)) j‖ * (2 * hG * 1),
      fun i hi ↦ ite_eq_left hi, fun i hi ↦ ite_eq_right hi⟩
  have hf' : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * (2 * hG * 1) ≤ w i := by
    intro i
    by_cases hi : i ∈ supp
    · rw [hw_in i hi, hrow f i]
      exact mul_le_mul_of_nonneg_left (hf i hi) (mul_nonneg zero_le_two hhG)
    · rw [hw_out i hi]
  have hg₁ : ∀ i, ∑ j, ‖b'.repr (g (b i)) j‖ * (2 * hG * 1) ≤ δ i := by
    intro i
    by_cases hi : i ∈ supp
    · rw [hδ_in i hi, hrow g i]
      exact mul_le_mul_of_nonneg_left (hg i hi) (mul_nonneg zero_le_two hhG)
    · rw [hδ_out i hi]
  have hg₂ : ∀ i, ∑ j, ‖b'.repr (g' (b i)) j‖ * (2 * hG * 1) ≤ δ' i := by
    intro i
    by_cases hi : i ∈ supp
    · rw [hδ'_in i hi, hrow g' i]
      exact mul_le_mul_of_nonneg_left (hg' i hi) (mul_nonneg zero_le_two hhG)
    · rw [hδ'_out i hi]
  have h2n : ∀ n : ℕ, (n : ℝ) ≤ 2 ^ n := fun n ↦ by exact_mod_cast n.lt_two_pow_self.le
  have hmain := treeSumNorm_sum_ι_mul_mapDeriv_le b b' (a := 2) (c := 1) (W := fun _ ↦ 1)
    (ω := fun _ ↦ 1) hhG zero_le_one (fun _ ↦ zero_le_one) (fun s ↦ by simp) h2n hf' hg₁ hg₂ x
  have hid : ∑ i, δ i * ∑ k, δ' k * weightedCoeffNorm b w (CliffordAlgebra.contractLeft
      (b.coord k) (CliffordAlgebra.contractLeft (b.coord i) x)) =
      ∑ s, ‖b.ExteriorAlgebra.repr x s‖ *
        ∑ i ∈ s, δ i * ∑ k ∈ s.erase i, δ' k * ∏ l ∈ (s.erase i).erase k, w l :=
    sum_mul_sum_mul_setWeightedCoeffNorm_contractLeft_coord b (fun t ↦ ∏ l ∈ t, w l) δ δ' x
  have hpair : ∀ m : ℕ, ((m : ℝ) + 2) * ((m : ℝ) + 1) ≤ 2 ^ (m + 2) := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      have hk : k + 2 ≤ 2 ^ (k + 1) := by
        have := (k + 1).lt_two_pow_self
        omega
      have hk' : (k : ℝ) + 2 ≤ 2 ^ (k + 1) := by exact_mod_cast hk
      have e : (2 : ℝ) ^ (k + 1 + 2) = 2 ^ (k + 2) + 2 * 2 ^ (k + 1) := by ring
      rw [e]
      push_cast
      nlinarith [ih, hk']
  have hdeg2 : ∀ n : ℕ, (n : ℝ) * (2 * hG * (((n - 1 : ℕ) : ℝ) *
      (2 * hG * (2 * hG * hL) ^ (n - 1 - 1)))) ≤ (5 * hL * hG) ^ n := by
    intro n
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have h01 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) = 0 := by
        interval_cases n <;> simp
      calc (n : ℝ) * (2 * hG * (((n - 1 : ℕ) : ℝ) * (2 * hG * (2 * hG * hL) ^ (n - 1 - 1))))
          = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (2 * hG * (2 * hG * (2 * hG * hL) ^ (n - 1 - 1))) := by
            ring
        _ = 0 := by rw [h01, zero_mul]
        _ ≤ (5 * hL * hG) ^ n := pow_nonneg h5 n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have e1 : m + 2 - 1 - 1 = m := by omega
      have e2 : m + 2 - 1 = m + 1 := by omega
      rw [e1, e2]
      have hP : 0 ≤ hG ^ (m + 2) * hL ^ m := mul_nonneg (pow_nonneg hhG _) (pow_nonneg hL0 _)
      calc ((m + 2 : ℕ) : ℝ) * (2 * hG * (((m + 1 : ℕ) : ℝ) * (2 * hG * (2 * hG * hL) ^ m)))
          = ((m : ℝ) + 2) * ((m : ℝ) + 1) * 2 ^ (m + 2) * (hG ^ (m + 2) * hL ^ m) := by
            push_cast
            ring
        _ ≤ 2 ^ (m + 2) * 2 ^ (m + 2) * (hG ^ (m + 2) * hL ^ m) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hpair m) (by positivity)) hP
        _ = 4 ^ (m + 2) * (hG ^ (m + 2) * hL ^ m) := by rw [← mul_pow]; norm_num
        _ ≤ 5 ^ (m + 2) * (hG ^ (m + 2) * hL ^ (m + 2)) :=
            mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hhL (by omega)) (pow_nonneg hhG _))
              hP (by positivity)
        _ = (5 * hL * hG) ^ (m + 2) := by ring
  have hterm : ∀ s, ‖b.ExteriorAlgebra.repr x s‖ *
      ∑ i ∈ s, δ i * ∑ k ∈ s.erase i, δ' k * ∏ l ∈ (s.erase i).erase k, w l ≤
      ρ * ρ' * (‖b.ExteriorAlgebra.repr x s‖ * ∏ _i ∈ s, (5 * hL * hG)) := by
    intro s
    by_cases h0 : b.ExteriorAlgebra.repr x s = 0
    · simp [h0]
    · have hs := hx s h0
      have hi_eq : ∀ i ∈ s, δ i * ∑ k ∈ s.erase i, δ' k * ∏ l ∈ (s.erase i).erase k, w l =
          2 * hG * ρ * (((s.card - 1 : ℕ) : ℝ) *
            (2 * hG * ρ' * (2 * hG * hL) ^ (s.card - 1 - 1))) := fun i hi ↦ by
        have hk_eq : ∀ k ∈ s.erase i, δ' k * ∏ l ∈ (s.erase i).erase k, w l =
            2 * hG * ρ' * (2 * hG * hL) ^ (s.card - 1 - 1) := fun k hk ↦ by
          rw [hδ'_in k (hs (mem_of_mem_erase hk)), prod_congr rfl fun l hl ↦
            hw_in l (hs (mem_of_mem_erase (mem_of_mem_erase hl))), prod_const,
            card_erase_of_mem hk, card_erase_of_mem hi]
        rw [hδ_in i (hs hi), sum_congr rfl hk_eq, sum_const, nsmul_eq_mul, card_erase_of_mem hi]
      rw [sum_congr rfl hi_eq, sum_const, nsmul_eq_mul, prod_const]
      have h := mul_le_mul_of_nonneg_left (hdeg2 s.card)
        (mul_nonneg (mul_nonneg hρ hρ') (norm_nonneg (b.ExteriorAlgebra.repr x s)))
      calc ‖b.ExteriorAlgebra.repr x s‖ * ((s.card : ℝ) * (2 * hG * ρ *
            (((s.card - 1 : ℕ) : ℝ) * (2 * hG * ρ' * (2 * hG * hL) ^ (s.card - 1 - 1)))))
          = ρ * ρ' * ‖b.ExteriorAlgebra.repr x s‖ * ((s.card : ℝ) * (2 * hG *
            (((s.card - 1 : ℕ) : ℝ) * (2 * hG * (2 * hG * hL) ^ (s.card - 1 - 1))))) := by
            ring
        _ ≤ ρ * ρ' * ‖b.ExteriorAlgebra.repr x s‖ * (5 * hL * hG) ^ s.card := h
        _ = ρ * ρ' * (‖b.ExteriorAlgebra.repr x s‖ * (5 * hL * hG) ^ s.card) := by ring
  calc treeSumNorm b' hG (fun _ ↦ 1)
        (∑ i, ι R (g (b i)) * mapDeriv f g' (CliffordAlgebra.contractLeft (b.coord i) x))
      ≤ 1 * ∑ i, δ i * ∑ k, δ' k * weightedCoeffNorm b w (CliffordAlgebra.contractLeft
          (b.coord k) (CliffordAlgebra.contractLeft (b.coord i) x)) := hmain
    _ = ∑ s, ‖b.ExteriorAlgebra.repr x s‖ *
          ∑ i ∈ s, δ i * ∑ k ∈ s.erase i, δ' k * ∏ l ∈ (s.erase i).erase k, w l := by
        rw [one_mul, hid]
    _ ≤ ∑ s, ρ * ρ' * (‖b.ExteriorAlgebra.repr x s‖ * ∏ _i ∈ s, (5 * hL * hG)) :=
        sum_le_sum fun s _ ↦ hterm s
    _ = ρ * ρ' * weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) x := by
        rw [weightedCoeffNorm, mul_sum]

end Rows

section Placements

variable {M I N J : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  [AddCommGroup N] [Module ℂ N] [Fintype J] [LinearOrder J]

/-- **Both derivatives on the kernel, at weight one, with the constant term** (QED3.tex 31a47c5,
proof of prop:interacting-differentiated-norms, l.18721-18728 and l.18750-18752): if the legs of
the generators in `supp` satisfy `∑ⱼ ‖f(bᵢ)ⱼ‖ ≤ h_L` with `h_L ≥ 1` and the monomials of `x` lie
in `supp`, then `N_G(map f x; 1) + |x_∅| ≤ 2 ‖x‖_{5 h_L h_G}` (`treeSumNorm_map_le` at `a = 2`;
the constant coefficient `x_∅ = algebraMapInv x`). -/
theorem treeSumNorm_one_map_add_norm_algebraMapInv_le (b : Basis I ℂ M) (b' : Basis J ℂ N)
    (f : M →ₗ[ℂ] N) (supp : Finset I) {hL hG : ℝ} (hhL : 1 ≤ hL) (hhG : 0 ≤ hG)
    (hf : ∀ i ∈ supp, ∑ j, ‖b'.repr (f (b i)) j‖ ≤ hL) (x : ExteriorAlgebra ℂ M)
    (hx : ∀ s, b.ExteriorAlgebra.repr x s ≠ 0 → s ⊆ supp) :
    treeSumNorm b' hG (fun _ ↦ 1) (ExteriorAlgebra.map f x) + ‖algebraMapInv x‖ ≤
      2 * weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) x := by
  have hL0 : 0 ≤ hL := zero_le_one.trans hhL
  have h5 : 0 ≤ 5 * hL * hG := mul_nonneg (mul_nonneg (by norm_num) hL0) hhG
  have hrow : ∀ i : I,
      ∑ j, ‖b'.repr (f (b i)) j‖ * (2 * hG * 1) = 2 * hG * ∑ j, ‖b'.repr (f (b i)) j‖ :=
    fun i ↦ by
      rw [mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
  obtain ⟨w, hw_in, hw_out⟩ : ∃ w : I → ℝ, (∀ i ∈ supp, w i = 2 * hG * hL) ∧
      (∀ i ∉ supp, w i = ∑ j, ‖b'.repr (f (b i)) j‖ * (2 * hG * 1)) :=
    ⟨fun i ↦ if i ∈ supp then 2 * hG * hL else ∑ j, ‖b'.repr (f (b i)) j‖ * (2 * hG * 1),
      fun i hi ↦ ite_eq_left hi, fun i hi ↦ ite_eq_right hi⟩
  have hf' : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * (2 * hG * 1) ≤ w i := by
    intro i
    by_cases hi : i ∈ supp
    · rw [hw_in i hi, hrow i]
      exact mul_le_mul_of_nonneg_left (hf i hi) (mul_nonneg zero_le_two hhG)
    · rw [hw_out i hi]
  have h2n : ∀ n : ℕ, (n : ℝ) ≤ 2 ^ n := fun n ↦ by exact_mod_cast n.lt_two_pow_self.le
  have hmain := treeSumNorm_map_le b b' (a := 2) (c := 1) (W := fun _ ↦ 1)
    (ω := fun _ ↦ 1) hhG zero_le_one (fun _ ↦ zero_le_one) (fun s ↦ by simp) h2n hf' x
  have hcmp : weightedCoeffNorm b w x ≤ 1 * weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) x :=
    weightedCoeffNorm_le_mul_of_prod_le b fun s hs ↦ by
      show ∏ i ∈ s, w i ≤ 1 * ∏ _i ∈ s, (5 * hL * hG)
      rw [prod_congr rfl fun i hi ↦ hw_in i (hx s hs hi), prod_const, prod_const, one_mul]
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two hhG) hL0)
        (by nlinarith [mul_nonneg hhG hL0]) _
  have hconst : ‖algebraMapInv x‖ ≤ weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) x := by
    rw [← repr_empty_eq_algebraMapInv b x]
    exact norm_repr_empty_le_weightedCoeffNorm b (fun _ ↦ h5) x
  linarith

/-- **The bound of `K₄`, a REDUCTION** (QED3.tex 31a47c5, proof of
prop:interacting-differentiated-norms, l.18697-18756). WEAKER THAN THE PRINT: one mark `t` with
`|t_c| ≤ t_x/2`, `|t_{c'}| ≤ t_x/2` and `|t|_∞ ≤ t_x`, `c ≠ c'` (the print: `|t|_∞ ≤ t_x/2`,
l.18546-18547); the derivatives are coefficientwise data: `DE X z` the `t_c`-derivative at
`t_{c'} = z` on the closed disc `|z - t_{c'}| ≤ t_x/2`, with coefficients holomorphic in `z`
there (the regularity premise of the Cauchy step in two marks), `DE' X` the `t_{c'}`-derivative,
`DDE X` the `t_{c'}`-derivative of `DE X`, and `g(t_{c'}) = ∂_c F`, `g' = ∂_{c'} F`,
`G' = ∂_{c'} ∂_c F` for the leg substitution `F`. PREMISES, named first:
eq:interacting-absorbed-activity at `a_w = 5 h_L h_G` on the closed polydisc (l.18481-18486) with
the monomials of `E`, `DE`, `DE'`, `DDE` in `supp X` (l.18555-18560); the summed undifferentiated
legs (l.18580-18581); locality (l.18721-18723): `∂_c E^a(X) = 0` off the polymers `𝒳c`,
`∂_{c'} E^a(X) = 0` off `𝒳c'`, the mixed derivative off either, `d₁ = 0` on `𝒳c` and `d₂ = 0` on
`𝒳c'`; the chain majorants of eq:interacting-leg-first at `c` and at `c'` and of
eq:interacting-leg-mixed (l.17494-17503) at `E = e^{-γ d}` with the positions as a pair; the
comparisons of `d₀, d₁, d₂` (l.18698-18700) with the chain points, a nearest site of `P_c⁺` and
of `P_{c'}⁺`, the triangle inequality through `X⁺` (l.18736-18737) and `d₀ ≥ d_sep - 2M - 2`
(l.18702); the lattice sum at the rate `γ/2` (l.17444-17447); eq:interacting-rooted-polymer-sum
(l.18594-18596) at the sites of `P_c⁺` and of `P_{c'}⁺`; `|P_c⁺|, |P_{c'}⁺| ≤ p_β`;
`ε_c, ε_{c'} ≤ q_x`, `w_*^E ≤ 1/8`, `C_H ≥ 2`, `s_F ≥ 1`, `ϑ₀ ≤ γ/8`, `ϑ₀ M ≤ 1`,
`d_sep ≥ 6M + 8`; and `∂_c ∂_{c'} V₀ = ∑_X (∂_c ∂_{c'} E^a(X))_∅` (l.18750-18752). The degree
count is made per placement (`n 2ⁿ` and `n (n - 1) 2ⁿ` against `5ⁿ`) in place of
`p (p + 1)² ≤ 5^p` (l.18749-18750); the constant reached is `144`. CONCLUSION:
`N_G(K₄; 1) + |∂_c ∂_{c'} V₀| ≤ 256 C_H² s_F⁴ K_pol p_β q_x² e^{-ϑ₀(d_sep - 4M - 4)}`
(l.18753-18756), the premise `hK₄` of `treeNorms_polymerInteraction_le_of_mixedSplit`. -/
theorem treeSumNorm_mixedPlacements_add_norm_le {P C Z : Type*} [Finite C] [DecidableEq C]
    [Fintype Z] [DecidableEq Z]
    (b : Basis I ℂ M) (b' : Basis J ℂ N) (F : (C → ℂ) → M →ₗ[ℂ] N)
    (g : ℂ → M →ₗ[ℂ] N) (g' G' : M →ₗ[ℂ] N) (𝒳 𝒳c 𝒳c' : Finset P)
    (E : P → (C → ℂ) → ExteriorAlgebra ℂ M) (DE : P → ℂ → ExteriorAlgebra ℂ M)
    (DE' DDE : P → ExteriorAlgebra ℂ M) (supp : P → Finset I) (eX : P → J → ℕ) (dM : P → ℝ)
    (Pc Pc' : Finset Z) (dZ : Z → P → ℝ) (π' : J → Z) (pos : I → Fin 2 → Z)
    (dY : Z → Z → ℝ) (d₁ d₂ : P → ℝ) (d₀ : ℝ) (DDV₀ : ℂ)
    {hL hG ϑ γ κ Kpol eS ε M₀ CH sF qx εc εc' pβ dsep tx : ℝ} {t : C → ℂ}
    (c c' : C) (hcc : c ≠ c') (hsep : 6 * M₀ + 8 ≤ dsep) (hsF : 1 ≤ sF) (hhL : 1 ≤ hL)
    (hhG : 0 ≤ hG) (hϑ : 0 ≤ ϑ) (hγ : 0 ≤ γ) (hKpol : 0 ≤ Kpol) (heS : 0 < eS) (hM : 0 ≤ M₀)
    (hϑγ : ϑ ≤ γ / 8) (hϑM : ϑ * M₀ ≤ 1) (htx : 0 < tx) (hqx : qx = 2 / tx)
    (hεc0 : 0 ≤ εc) (hεc'0 : 0 ≤ εc')
    (hEan : ∀ X ∈ 𝒳, ∀ S, DifferentiableOn ℂ (fun u ↦ b.ExteriorAlgebra.repr (E X u) S)
      (Set.univ.pi fun _ ↦ closedBall 0 tx))
    (hE : ∀ X ∈ 𝒳, ∀ u ∈ Set.univ.pi (fun _ : C ↦ closedBall (0 : ℂ) tx),
      weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (E X u) ≤
        eS ^ (1 / 4 - 7 * ε) * Real.exp (-(κ * dM X)))
    (htc : ‖t c‖ ≤ tx / 2) (htc' : ‖t c'‖ ≤ tx / 2) (ht : ∀ c', ‖t c'‖ ≤ tx)
    (hsupp : ∀ X ∈ 𝒳, ∀ s, b.ExteriorAlgebra.repr (E X t) s ≠ 0 → s ⊆ supp X)
    (hleg : ∀ X ∈ 𝒳, ∀ i ∈ supp X,
      ∑ j, ‖b'.repr (F t (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ hL)
    (hloc : ∀ X ∈ 𝒳, X ∉ 𝒳c → DE X (t c') = 0)
    (hsuppD : ∀ X ∈ 𝒳c, ∀ s, b.ExteriorAlgebra.repr (DE X (t c')) s ≠ 0 → s ⊆ supp X)
    (hloc' : ∀ X ∈ 𝒳, X ∉ 𝒳c' → DE' X = 0)
    (hsuppD' : ∀ X ∈ 𝒳c', ∀ s, b.ExteriorAlgebra.repr (DE' X) s ≠ 0 → s ⊆ supp X)
    (hlocDD : ∀ X ∈ 𝒳, X ∉ 𝒳c ∨ X ∉ 𝒳c' → DDE X = 0)
    (hsuppDD : ∀ X ∈ 𝒳c, ∀ s, b.ExteriorAlgebra.repr (DDE X) s ≠ 0 → s ⊆ supp X)
    (h𝒳c₁ : ∀ X ∈ 𝒳c, d₁ X = 0) (h𝒳c'₂ : ∀ X ∈ 𝒳c', d₂ X = 0)
    (hDEb : ∀ z ∈ closedBall (t c') (tx / 2), ∀ X ∈ 𝒳, ∀ S, HasDerivAt
      (fun w ↦ b.ExteriorAlgebra.repr (E X (update (update t c' z) c w)) S)
      (b.ExteriorAlgebra.repr (DE X z) S) (t c))
    (hDEd : ∀ X ∈ 𝒳, ∀ S, DifferentiableOn ℂ (fun z ↦ b.ExteriorAlgebra.repr (DE X z) S)
      (closedBall (t c') (tx / 2)))
    (hDE' : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (E X (update t c' w)) S)
      (b.ExteriorAlgebra.repr (DE' X) S) (t c'))
    (hDDE : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (DE X w) S)
      (b.ExteriorAlgebra.repr (DDE X) S) (t c'))
    (hdY0 : ∀ x y, 0 ≤ dY x y) (hsumY : ∀ x, ∑ y, Real.exp (-(γ / 2 * dY x y)) ≤ sF)
    (hmaj : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ y',
      ∑ j ∈ univ.filter (fun j ↦ π' j = y'), ‖b'.repr (g (t c') (b i)) j‖ ≤
        CH * εc * ∑ k, ∑ z ∈ Pc, Real.exp (-(γ * dY (pos i k) z)) * Real.exp (-(γ * dY z y')))
    (hmaj' : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ y',
      ∑ j ∈ univ.filter (fun j ↦ π' j = y'), ‖b'.repr (g' (b i)) j‖ ≤
        CH * εc' * ∑ k, ∑ z ∈ Pc',
          Real.exp (-(γ * dY (pos i k) z)) * Real.exp (-(γ * dY z y')))
    (hmajM : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ y',
      ∑ j ∈ univ.filter (fun j ↦ π' j = y'), ‖b'.repr (G' (b i)) j‖ ≤
        CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pc, ∑ z' ∈ Pc',
          (Real.exp (-(γ * dY (pos i k) z)) * Real.exp (-(γ * dY z z')) *
              Real.exp (-(γ * dY z' y')) +
            Real.exp (-(γ * dY (pos i k) z')) * Real.exp (-(γ * dY z' z)) *
              Real.exp (-(γ * dY z y'))))
    (hd₁ : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k, ∀ z ∈ Pc, d₁ X ≤ dY (pos i k) z)
    (hd₂ : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k, ∀ z ∈ Pc', d₂ X ≤ dY (pos i k) z)
    (hd₀ : ∀ z ∈ Pc, ∀ z' ∈ Pc', d₀ ≤ dY z z' ∧ d₀ ≤ dY z' z)
    (hd₁Z : ∀ X ∈ 𝒳, ∃ z ∈ Pc, dZ z X ≤ d₁ X) (hd₂Z : ∀ X ∈ 𝒳, ∃ z ∈ Pc', dZ z X ≤ d₂ X)
    (hd₁0 : ∀ X ∈ 𝒳, 0 ≤ d₁ X) (hd₂0 : ∀ X ∈ 𝒳, 0 ≤ d₂ X) (hdM0 : ∀ X ∈ 𝒳, 0 ≤ dM X)
    (htri : ∀ X ∈ 𝒳, d₀ ≤ d₁ X + d₂ X + M₀ * dM X + 2 * M₀ + 2)
    (hd₀sep : dsep - 2 * M₀ - 2 ≤ d₀)
    (hpol₁ : ∀ z ∈ Pc,
      ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * dZ z X)) * Real.exp (-((κ - 1) * dM X)) ≤ 32 * Kpol)
    (hpol₂ : ∀ z ∈ Pc',
      ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * dZ z X)) * Real.exp (-((κ - 1) * dM X)) ≤ 32 * Kpol)
    (hPc : (Pc.card : ℝ) ≤ pβ) (hPc' : (Pc'.card : ℝ) ≤ pβ) (hεc : εc ≤ qx) (hεc' : εc' ≤ qx)
    (hwE : eS ^ (1 / 4 - 7 * ε) ≤ 1 / 8) (hCH : 2 ≤ CH)
    (hDDV₀ : DDV₀ = ∑ X ∈ 𝒳, algebraMapInv (DDE X)) :
    treeSumNorm b' hG (fun _ ↦ 1)
        ((∑ X ∈ 𝒳, (ExteriorAlgebra.map (F t) (DDE X) + mapDeriv (F t) g' (DE X (t c'))) -
            algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (DDE X))) +
          ∑ X ∈ 𝒳, (mapDeriv (F t) G' (E X t) + mapDeriv (F t) (g (t c')) (DE' X) +
            ∑ i, ι ℂ (g (t c') (b i)) *
              mapDeriv (F t) g' (CliffordAlgebra.contractLeft (b.coord i) (E X t)))) + ‖DDV₀‖ ≤
      256 * CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2 * Real.exp (-(ϑ * (dsep - 4 * M₀ - 4))) := by
  have he : ∀ u : ℝ, 0 ≤ Real.exp u := fun u ↦ (Real.exp_pos u).le
  obtain ⟨wE, hwEd⟩ : ∃ wE, wE = eS ^ (1 / 4 - 7 * ε) := ⟨_, rfl⟩
  rw [← hwEd] at hE hwE
  have hw0 : 0 ≤ wE := by
    rw [hwEd]
    exact (Real.rpow_pos_of_pos heS _).le
  have hL0 : 0 ≤ hL := zero_le_one.trans hhL
  have hsF0 : 0 ≤ sF := zero_le_one.trans hsF
  have hCH0 : 0 ≤ CH := zero_le_two.trans hCH
  have hqx0 : 0 ≤ qx := hεc0.trans hεc
  have hpβ0 : 0 ≤ pβ := (Nat.cast_nonneg _).trans hPc
  have hd₀0 : 0 ≤ d₀ := by linarith only [hd₀sep, hsep, hM]
  have hεε : εc * εc' ≤ qx ^ 2 := by
    rw [sq]
    exact mul_le_mul hεc hεc' hεc'0 hqx0
  have hCH2 : 4 ≤ CH ^ 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ CH * CH := mul_le_mul hCH hCH zero_le_two hCH0
      _ = CH ^ 2 := (sq CH).symm
  have hA4 : 4 ≤ CH ^ 2 * sF ^ 4 := by
    calc (4 : ℝ) = 4 * 1 := by norm_num
      _ ≤ CH ^ 2 * sF ^ 4 := mul_le_mul hCH2 (one_le_pow₀ hsF) zero_le_one (sq_nonneg CH)
  have hCs2 : 2 * CH * sF ^ 2 ≤ CH ^ 2 * sF ^ 4 := by
    have h1 : 2 * CH ≤ CH ^ 2 := by
      calc 2 * CH ≤ CH * CH := mul_le_mul_of_nonneg_right hCH hCH0
        _ = CH ^ 2 := (sq CH).symm
    exact mul_le_mul h1 (pow_le_pow_right₀ hsF (by norm_num)) (sq_nonneg sF) (sq_nonneg CH)
  have hCs3 : 2 * CH ^ 2 * sF ^ 3 ≤ 2 * (CH ^ 2 * sF ^ 4) := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hsF (show 3 ≤ 4 by norm_num))
      (sq_nonneg CH)
    linarith
  -- the undifferentiated legs at weight one
  have hrowF : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∑ j, ‖b'.repr (F t (b i)) j‖ ≤ hL := by
    intro X hX i hi
    refine le_trans (sum_le_sum fun j _ ↦ ?_) (hleg X hX i hi)
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hϑ (Nat.cast_nonneg _)))
  -- the differentiated leg rows
  have hρ := sum_legDeriv_le_of_chain b b' (g (t c')) 𝒳 supp d₁ Pc π' pos dY hγ hCH0 hεc0 hdY0
    hsumY hmaj hd₁
  have hρ' := sum_legDeriv_le_of_chain b b' g' 𝒳 supp d₂ Pc' π' pos dY hγ hCH0 hεc'0 hdY0
    hsumY hmaj' hd₂
  have hρM := sum_legMixedDeriv_le_of_chain b b' G' 𝒳 supp d₁ d₂ d₀ Pc Pc' π' pos dY hγ
    hεc0 hεc'0 hdY0 hsumY hmajM hd₁ hd₂ hd₀
  have hρ0 : ∀ X, 0 ≤ 2 * CH * εc * sF ^ 2 * Real.exp (-(γ / 2 * d₁ X)) := fun X ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCH0) hεc0) (sq_nonneg sF)) (he _)
  have hρ'0 : ∀ X, 0 ≤ 2 * CH * εc' * sF ^ 2 * Real.exp (-(γ / 2 * d₂ X)) := fun X ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCH0) hεc'0) (sq_nonneg sF))
      (he _)
  have hρM0 : ∀ X, 0 ≤ 2 * CH ^ 2 * εc * εc' * sF ^ 3 * Real.exp (-(γ / 2 * d₀)) *
      (Real.exp (-(γ / 2 * d₁ X)) + Real.exp (-(γ / 2 * d₂ X))) := fun X ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (sq_nonneg CH)) hεc0) hεc'0) (pow_nonneg hsF0 3)) (he _)) (add_nonneg (he _) (he _))
  -- the four kernel types (the Cauchy steps)
  have hW5 : (0 : Finset I → ℝ) ≤ fun s ↦ ∏ _i ∈ s, (5 * hL * hG) := fun s ↦
    prod_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (by norm_num) hL0) hhG
  have hP : t ∈ Set.univ.pi (fun _ : C ↦ closedBall (0 : ℂ) tx) :=
    Set.mem_univ_pi.2 fun c'' ↦ mem_closedBall_zero_iff.2 (ht c'')
  have nE : ∀ X ∈ 𝒳, weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (E X t) ≤
      wE * Real.exp (-(κ * dM X)) := fun X hX ↦ hE X hX t hP
  have nDE : ∀ X ∈ 𝒳, weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (DE X (t c')) ≤
      qx * (wE * Real.exp (-(κ * dM X))) := by
    intro X hX
    have hx : ∀ S, HasDerivAt (fun z ↦ b.ExteriorAlgebra.repr (E X (update t c z)) S)
        (b.ExteriorAlgebra.repr (DE X (t c')) S) (t c) := by
      intro S
      have h := hDEb (t c') (mem_closedBall_self (half_pos htx).le) X hX S
      simpa only [update_eq_self] using h
    have h := setWeightedCoeffNorm_markDeriv_le b hW5 htx (hEan X hX)
      (fun u hu ↦ hE X hX u hu) c htc ht hx
    rw [hqx]
    exact h
  have nDE' : ∀ X ∈ 𝒳, weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (DE' X) ≤
      qx * (wE * Real.exp (-(κ * dM X))) := by
    intro X hX
    have h := setWeightedCoeffNorm_markDeriv_le b hW5 htx (hEan X hX)
      (fun u hu ↦ hE X hX u hu) c' htc' ht (hDE' X hX)
    rw [hqx]
    exact h
  have nDDE : ∀ X ∈ 𝒳, weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (DDE X) ≤
      qx ^ 2 * (wE * Real.exp (-(κ * dM X))) := by
    intro X hX
    have h := setWeightedCoeffNorm_markDeriv_markDeriv_le b hW5 htx (hEan X hX)
      (fun u hu ↦ hE X hX u hu) hcc htc htc' ht (fun z hz S ↦ hDEb z hz X hX S) (hDEd X hX)
      (hDDE X hX)
    rw [hqx]
    exact h
  -- the tree sum norm at weight one
  have hW1 : (0 : Finset J → ℝ) ≤ fun _ ↦ 1 := fun _ ↦ zero_le_one
  have hz0 : treeSumNorm b' hG (fun _ ↦ 1) (0 : ExteriorAlgebra ℂ N) = 0 := by
    simp [treeSumNorm, setWeightedCoeffNorm]
  have hadd : ∀ x y : ExteriorAlgebra ℂ N, treeSumNorm b' hG (fun _ ↦ 1) (x + y) ≤
      treeSumNorm b' hG (fun _ ↦ 1) x + treeSumNorm b' hG (fun _ ↦ 1) y :=
    treeSumNorm_add_le b' hhG hW1
  have hconst : ∀ (Y : ExteriorAlgebra ℂ N) (a : ℂ), treeSumNorm b' hG (fun _ ↦ 1)
      (Y - algebraMap ℂ (ExteriorAlgebra ℂ N) a) = treeSumNorm b' hG (fun _ ↦ 1) Y := by
    intro Y a
    rw [treeSumNorm, treeSumNorm, setWeightedCoeffNorm, setWeightedCoeffNorm]
    refine sum_congr rfl fun s _ ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [map_sub, Finsupp.sub_apply, Algebra.algebraMap_eq_smul_one, ← basis_empty b',
        map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        ite_eq_right hs.ne_empty.symm, smul_zero, sub_zero]
  -- the mixed decay factor
  obtain ⟨D, hD⟩ : ∃ D : P → ℝ, ∀ X, D X = Real.exp (-(γ / 2 * (d₁ X + d₂ X))) +
      Real.exp (-(γ / 2 * d₀)) * (Real.exp (-(γ / 2 * d₁ X)) + Real.exp (-(γ / 2 * d₂ X))) :=
    ⟨fun X ↦ Real.exp (-(γ / 2 * (d₁ X + d₂ X))) +
      Real.exp (-(γ / 2 * d₀)) * (Real.exp (-(γ / 2 * d₁ X)) + Real.exp (-(γ / 2 * d₂ X))),
      fun X ↦ rfl⟩
  have hD12 : ∀ X, Real.exp (-(γ / 2 * d₁ X)) * Real.exp (-(γ / 2 * d₂ X)) ≤ D X := by
    intro X
    rw [hD X, ← Real.exp_add,
      show -(γ / 2 * d₁ X) + -(γ / 2 * d₂ X) = -(γ / 2 * (d₁ X + d₂ X)) by ring]
    exact le_add_of_nonneg_right (mul_nonneg (he _) (add_nonneg (he _) (he _)))
  have hD0 : ∀ X, Real.exp (-(γ / 2 * d₀)) *
      (Real.exp (-(γ / 2 * d₁ X)) + Real.exp (-(γ / 2 * d₂ X))) ≤ D X := by
    intro X
    rw [hD X]
    exact le_add_of_nonneg_left (he _)
  have hDnn : ∀ X, 0 ≤ D X := fun X ↦ (mul_nonneg (he _) (he _)).trans (hD12 X)
  -- the five placements on one polymer
  have k1 : ∀ X ∈ 𝒳, treeSumNorm b' hG (fun _ ↦ 1) (ExteriorAlgebra.map (F t) (DDE X)) +
      ‖algebraMapInv (DDE X)‖ ≤ 2 * (qx ^ 2 * (wE * Real.exp (-(κ * dM X))) * D X) := by
    intro X hX
    have hK : 0 ≤ qx ^ 2 * (wE * Real.exp (-(κ * dM X))) :=
      mul_nonneg (sq_nonneg qx) (mul_nonneg hw0 (he _))
    by_cases hXcc : X ∈ 𝒳c ∧ X ∈ 𝒳c'
    · have hD1 : 1 ≤ D X := by
        have h := hD12 X
        rwa [h𝒳c₁ X hXcc.1, h𝒳c'₂ X hXcc.2, mul_zero, neg_zero, Real.exp_zero, one_mul] at h
      have h1 := treeSumNorm_one_map_add_norm_algebraMapInv_le b b' (F t) (supp X) hhL hhG
        (hrowF X hX) (DDE X) (hsuppDD X hXcc.1)
      have h2 := mul_le_mul_of_nonneg_left hD1 hK
      linarith [nDDE X hX]
    · rw [hlocDD X hX (not_and_or.1 hXcc), map_zero, map_zero, norm_zero, hz0, add_zero]
      exact mul_nonneg zero_le_two (mul_nonneg hK (hDnn X))
  have k2 : ∀ X ∈ 𝒳, treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) g' (DE X (t c'))) ≤
      2 * CH * sF ^ 2 * (qx ^ 2 * (wE * Real.exp (-(κ * dM X))) * D X) := by
    intro X hX
    by_cases hXc : X ∈ 𝒳c
    · have he₂ : Real.exp (-(γ / 2 * d₂ X)) ≤ D X := by
        have h := hD12 X
        rwa [h𝒳c₁ X hXc, mul_zero, neg_zero, Real.exp_zero, one_mul] at h
      have hq : εc' * qx ≤ qx ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hεc' hqx0
      have hp : εc' * qx * Real.exp (-(γ / 2 * d₂ X)) ≤ qx ^ 2 * D X :=
        mul_le_mul hq he₂ (he _) (sq_nonneg qx)
      calc treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) g' (DE X (t c')))
          ≤ 2 * CH * εc' * sF ^ 2 * Real.exp (-(γ / 2 * d₂ X)) *
            weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (DE X (t c')) :=
            treeSumNorm_one_mapDeriv_le_of_rows b b' (F t) g' (supp X) hhL hhG (hρ'0 X)
              (hrowF X hX) (hρ' X hX) (DE X (t c')) (hsuppD X hXc)
        _ ≤ 2 * CH * εc' * sF ^ 2 * Real.exp (-(γ / 2 * d₂ X)) *
            (qx * (wE * Real.exp (-(κ * dM X)))) :=
            mul_le_mul_of_nonneg_left (nDE X hX) (hρ'0 X)
        _ = 2 * CH * sF ^ 2 * (wE * Real.exp (-(κ * dM X))) *
            (εc' * qx * Real.exp (-(γ / 2 * d₂ X))) := by ring
        _ ≤ 2 * CH * sF ^ 2 * (wE * Real.exp (-(κ * dM X))) * (qx ^ 2 * D X) :=
            mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCH0)
              (sq_nonneg sF)) (mul_nonneg hw0 (he _)))
        _ = 2 * CH * sF ^ 2 * (qx ^ 2 * (wE * Real.exp (-(κ * dM X))) * D X) := by ring
    · rw [hloc X hX hXc, map_zero, hz0]
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCH0) (sq_nonneg sF))
        (mul_nonneg (mul_nonneg (sq_nonneg qx) (mul_nonneg hw0 (he _))) (hDnn X))
  have k3 : ∀ X ∈ 𝒳, treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) (g (t c')) (DE' X)) ≤
      2 * CH * sF ^ 2 * (qx ^ 2 * (wE * Real.exp (-(κ * dM X))) * D X) := by
    intro X hX
    by_cases hXc' : X ∈ 𝒳c'
    · have he₁ : Real.exp (-(γ / 2 * d₁ X)) ≤ D X := by
        have h := hD12 X
        rwa [h𝒳c'₂ X hXc', mul_zero, neg_zero, Real.exp_zero, mul_one] at h
      have hq : εc * qx ≤ qx ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hεc hqx0
      have hp : εc * qx * Real.exp (-(γ / 2 * d₁ X)) ≤ qx ^ 2 * D X :=
        mul_le_mul hq he₁ (he _) (sq_nonneg qx)
      calc treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) (g (t c')) (DE' X))
          ≤ 2 * CH * εc * sF ^ 2 * Real.exp (-(γ / 2 * d₁ X)) *
            weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (DE' X) :=
            treeSumNorm_one_mapDeriv_le_of_rows b b' (F t) (g (t c')) (supp X) hhL hhG (hρ0 X)
              (hrowF X hX) (hρ X hX) (DE' X) (hsuppD' X hXc')
        _ ≤ 2 * CH * εc * sF ^ 2 * Real.exp (-(γ / 2 * d₁ X)) *
            (qx * (wE * Real.exp (-(κ * dM X)))) :=
            mul_le_mul_of_nonneg_left (nDE' X hX) (hρ0 X)
        _ = 2 * CH * sF ^ 2 * (wE * Real.exp (-(κ * dM X))) *
            (εc * qx * Real.exp (-(γ / 2 * d₁ X))) := by ring
        _ ≤ 2 * CH * sF ^ 2 * (wE * Real.exp (-(κ * dM X))) * (qx ^ 2 * D X) :=
            mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCH0)
              (sq_nonneg sF)) (mul_nonneg hw0 (he _)))
        _ = 2 * CH * sF ^ 2 * (qx ^ 2 * (wE * Real.exp (-(κ * dM X))) * D X) := by ring
    · rw [hloc' X hX hXc', map_zero, hz0]
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCH0) (sq_nonneg sF))
        (mul_nonneg (mul_nonneg (sq_nonneg qx) (mul_nonneg hw0 (he _))) (hDnn X))
  have k4 : ∀ X ∈ 𝒳, treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) G' (E X t)) ≤
      2 * CH ^ 2 * sF ^ 3 * (qx ^ 2 * (wE * Real.exp (-(κ * dM X))) * D X) := by
    intro X hX
    have hp : εc * εc' * (Real.exp (-(γ / 2 * d₀)) *
        (Real.exp (-(γ / 2 * d₁ X)) + Real.exp (-(γ / 2 * d₂ X)))) ≤ qx ^ 2 * D X :=
      mul_le_mul hεε (hD0 X) (mul_nonneg (he _) (add_nonneg (he _) (he _))) (sq_nonneg qx)
    calc treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) G' (E X t))
        ≤ 2 * CH ^ 2 * εc * εc' * sF ^ 3 * Real.exp (-(γ / 2 * d₀)) *
            (Real.exp (-(γ / 2 * d₁ X)) + Real.exp (-(γ / 2 * d₂ X))) *
          weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (E X t) :=
          treeSumNorm_one_mapDeriv_le_of_rows b b' (F t) G' (supp X) hhL hhG (hρM0 X)
            (hrowF X hX) (hρM X hX) (E X t) (hsupp X hX)
      _ ≤ 2 * CH ^ 2 * εc * εc' * sF ^ 3 * Real.exp (-(γ / 2 * d₀)) *
            (Real.exp (-(γ / 2 * d₁ X)) + Real.exp (-(γ / 2 * d₂ X))) *
          (wE * Real.exp (-(κ * dM X))) := mul_le_mul_of_nonneg_left (nE X hX) (hρM0 X)
      _ = 2 * CH ^ 2 * sF ^ 3 * (wE * Real.exp (-(κ * dM X))) * (εc * εc' *
          (Real.exp (-(γ / 2 * d₀)) * (Real.exp (-(γ / 2 * d₁ X)) +
            Real.exp (-(γ / 2 * d₂ X))))) := by ring
      _ ≤ 2 * CH ^ 2 * sF ^ 3 * (wE * Real.exp (-(κ * dM X))) * (qx ^ 2 * D X) :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
            (sq_nonneg CH)) (pow_nonneg hsF0 3)) (mul_nonneg hw0 (he _)))
      _ = 2 * CH ^ 2 * sF ^ 3 * (qx ^ 2 * (wE * Real.exp (-(κ * dM X))) * D X) := by ring
  have k5 : ∀ X ∈ 𝒳, treeSumNorm b' hG (fun _ ↦ 1) (∑ i, ι ℂ (g (t c') (b i)) *
      mapDeriv (F t) g' (CliffordAlgebra.contractLeft (b.coord i) (E X t))) ≤
      4 * CH ^ 2 * sF ^ 4 * (qx ^ 2 * (wE * Real.exp (-(κ * dM X))) * D X) := by
    intro X hX
    have hp : εc * εc' * (Real.exp (-(γ / 2 * d₁ X)) * Real.exp (-(γ / 2 * d₂ X))) ≤
        qx ^ 2 * D X :=
      mul_le_mul hεε (hD12 X) (mul_nonneg (he _) (he _)) (sq_nonneg qx)
    calc treeSumNorm b' hG (fun _ ↦ 1) (∑ i, ι ℂ (g (t c') (b i)) *
          mapDeriv (F t) g' (CliffordAlgebra.contractLeft (b.coord i) (E X t)))
        ≤ 2 * CH * εc * sF ^ 2 * Real.exp (-(γ / 2 * d₁ X)) *
            (2 * CH * εc' * sF ^ 2 * Real.exp (-(γ / 2 * d₂ X))) *
          weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (E X t) :=
          treeSumNorm_one_sum_ι_mul_mapDeriv_le_of_rows b b' (F t) (g (t c')) g' (supp X) hhL
            hhG (hρ0 X) (hρ'0 X) (hrowF X hX) (hρ X hX) (hρ' X hX) (E X t) (hsupp X hX)
      _ ≤ 2 * CH * εc * sF ^ 2 * Real.exp (-(γ / 2 * d₁ X)) *
            (2 * CH * εc' * sF ^ 2 * Real.exp (-(γ / 2 * d₂ X))) *
          (wE * Real.exp (-(κ * dM X))) :=
          mul_le_mul_of_nonneg_left (nE X hX) (mul_nonneg (hρ0 X) (hρ'0 X))
      _ = 4 * CH ^ 2 * sF ^ 4 * (wE * Real.exp (-(κ * dM X))) *
          (εc * εc' * (Real.exp (-(γ / 2 * d₁ X)) * Real.exp (-(γ / 2 * d₂ X)))) := by ring
      _ ≤ 4 * CH ^ 2 * sF ^ 4 * (wE * Real.exp (-(κ * dM X))) * (qx ^ 2 * D X) :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
            (sq_nonneg CH)) (pow_nonneg hsF0 4)) (mul_nonneg hw0 (he _)))
      _ = 4 * CH ^ 2 * sF ^ 4 * (qx ^ 2 * (wE * Real.exp (-(κ * dM X))) * D X) := by ring
  -- one polymer
  obtain ⟨T, hT⟩ : ∃ T : P → ℝ, ∀ X, T X =
      treeSumNorm b' hG (fun _ ↦ 1) (ExteriorAlgebra.map (F t) (DDE X)) +
        ‖algebraMapInv (DDE X)‖ +
        treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) g' (DE X (t c'))) +
        treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) G' (E X t)) +
        treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) (g (t c')) (DE' X)) +
        treeSumNorm b' hG (fun _ ↦ 1) (∑ i, ι ℂ (g (t c') (b i)) *
          mapDeriv (F t) g' (CliffordAlgebra.contractLeft (b.coord i) (E X t))) :=
    ⟨fun X ↦ treeSumNorm b' hG (fun _ ↦ 1) (ExteriorAlgebra.map (F t) (DDE X)) +
        ‖algebraMapInv (DDE X)‖ +
        treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) g' (DE X (t c'))) +
        treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) G' (E X t)) +
        treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) (g (t c')) (DE' X)) +
        treeSumNorm b' hG (fun _ ↦ 1) (∑ i, ι ℂ (g (t c') (b i)) *
          mapDeriv (F t) g' (CliffordAlgebra.contractLeft (b.coord i) (E X t))),
      fun X ↦ rfl⟩
  have hTX : ∀ X ∈ 𝒳, T X ≤
      9 * (CH ^ 2 * sF ^ 4) * (qx ^ 2 * (wE * Real.exp (-(κ * dM X))) * D X) := by
    intro X hX
    have hm : 0 ≤ qx ^ 2 * (wE * Real.exp (-(κ * dM X))) * D X :=
      mul_nonneg (mul_nonneg (sq_nonneg qx) (mul_nonneg hw0 (he _))) (hDnn X)
    have c1 := mul_le_mul_of_nonneg_right hA4 hm
    have c2 := mul_le_mul_of_nonneg_right hCs2 hm
    have c3 := mul_le_mul_of_nonneg_right hCs3 hm
    rw [hT X]
    linarith [k1 X hX, k2 X hX, k3 X hX, k4 X hX, k5 X hX]
  -- the sum over the polymers
  have hY : treeSumNorm b' hG (fun _ ↦ 1)
      (∑ X ∈ 𝒳, (ExteriorAlgebra.map (F t) (DDE X) + mapDeriv (F t) g' (DE X (t c')))) ≤
      ∑ X ∈ 𝒳, (treeSumNorm b' hG (fun _ ↦ 1) (ExteriorAlgebra.map (F t) (DDE X)) +
        treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) g' (DE X (t c')))) := by
    refine le_trans (le_sum_of_subadditive _ hz0.le hadd 𝒳 _) ?_
    exact sum_le_sum fun X _ ↦ hadd _ _
  have hZ : treeSumNorm b' hG (fun _ ↦ 1)
      (∑ X ∈ 𝒳, (mapDeriv (F t) G' (E X t) + mapDeriv (F t) (g (t c')) (DE' X) +
        ∑ i, ι ℂ (g (t c') (b i)) *
          mapDeriv (F t) g' (CliffordAlgebra.contractLeft (b.coord i) (E X t)))) ≤
      ∑ X ∈ 𝒳, (treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) G' (E X t)) +
        treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) (g (t c')) (DE' X)) +
        treeSumNorm b' hG (fun _ ↦ 1) (∑ i, ι ℂ (g (t c') (b i)) *
          mapDeriv (F t) g' (CliffordAlgebra.contractLeft (b.coord i) (E X t)))) := by
    refine le_trans (le_sum_of_subadditive _ hz0.le hadd 𝒳 _) ?_
    exact sum_le_sum fun X _ ↦ le_trans (hadd _ _) (add_le_add (hadd _ _) le_rfl)
  have h0V : ‖DDV₀‖ ≤ ∑ X ∈ 𝒳, ‖algebraMapInv (DDE X)‖ := by
    rw [hDDV₀]
    exact norm_sum_le _ _
  have hsplit := hadd
    (∑ X ∈ 𝒳, (ExteriorAlgebra.map (F t) (DDE X) + mapDeriv (F t) g' (DE X (t c'))) -
      algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (DDE X)))
    (∑ X ∈ 𝒳, (mapDeriv (F t) G' (E X t) + mapDeriv (F t) (g (t c')) (DE' X) +
      ∑ i, ι ℂ (g (t c') (b i)) *
        mapDeriv (F t) g' (CliffordAlgebra.contractLeft (b.coord i) (E X t))))
  rw [hconst] at hsplit
  have hsumT : ∑ X ∈ 𝒳, T X =
      ∑ X ∈ 𝒳, (treeSumNorm b' hG (fun _ ↦ 1) (ExteriorAlgebra.map (F t) (DDE X)) +
        treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) g' (DE X (t c')))) +
      ∑ X ∈ 𝒳, (treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) G' (E X t)) +
        treeSumNorm b' hG (fun _ ↦ 1) (mapDeriv (F t) (g (t c')) (DE' X)) +
        treeSumNorm b' hG (fun _ ↦ 1) (∑ i, ι ℂ (g (t c') (b i)) *
          mapDeriv (F t) g' (CliffordAlgebra.contractLeft (b.coord i) (E X t)))) +
      ∑ X ∈ 𝒳, ‖algebraMapInv (DDE X)‖ := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun X _ ↦ by rw [hT X]; ring
  have hmd : ∀ X ∈ 𝒳, D X * Real.exp (-(κ * dM X)) ≤
      2 * Real.exp (-(ϑ * (d₀ - 2 * M₀ - 2))) *
        (Real.exp (-(γ / 4 * d₁ X)) + Real.exp (-(γ / 4 * d₂ X))) *
          Real.exp (-((κ - 1) * dM X)) := by
    intro X hX
    rw [hD X]
    exact mixedDecay_mul_exp_neg_le hd₀0 (hd₁0 X hX) (hd₂0 X hX) (hdM0 X hX) hM hϑ hϑγ hϑM
      (htri X hX)
  have hroot : ∀ (Q : Finset Z) (δ : P → ℝ), (Q.card : ℝ) ≤ pβ →
      (∀ X ∈ 𝒳, ∃ z ∈ Q, dZ z X ≤ δ X) →
      (∀ z ∈ Q, ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * dZ z X)) * Real.exp (-((κ - 1) * dM X)) ≤
        32 * Kpol) →
      ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * δ X)) * Real.exp (-((κ - 1) * dM X)) ≤ 32 * Kpol * pβ := by
    intro Q δ hQ hδ hpolQ
    calc ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * δ X)) * Real.exp (-((κ - 1) * dM X))
        ≤ ∑ X ∈ 𝒳, (∑ z ∈ Q, Real.exp (-(γ / 4 * dZ z X))) * Real.exp (-((κ - 1) * dM X)) := by
          refine sum_le_sum fun X hX ↦ mul_le_mul_of_nonneg_right ?_ (he _)
          obtain ⟨z, hz, hle⟩ := hδ X hX
          refine (Real.exp_le_exp.2 ?_).trans
            (single_le_sum (f := fun z ↦ Real.exp (-(γ / 4 * dZ z X))) (fun z _ ↦ he _) hz)
          linarith only [mul_le_mul_of_nonneg_left hle hγ]
      _ = ∑ z ∈ Q, ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * dZ z X)) * Real.exp (-((κ - 1) * dM X)) := by
          simp_rw [sum_mul]
          exact sum_comm
      _ ≤ ∑ _z ∈ Q, 32 * Kpol := sum_le_sum hpolQ
      _ = (Q.card : ℝ) * (32 * Kpol) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ pβ * (32 * Kpol) := mul_le_mul_of_nonneg_right hQ (mul_nonneg (by norm_num) hKpol)
      _ = 32 * Kpol * pβ := by ring
  have hr₁ := hroot Pc d₁ hPc hd₁Z hpol₁
  have hr₂ := hroot Pc' d₂ hPc' hd₂Z hpol₂
  have hBc : 0 ≤ 9 * (CH ^ 2 * sF ^ 4) * (qx ^ 2 * wE) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg CH) (pow_nonneg hsF0 4)))
      (mul_nonneg (sq_nonneg qx) hw0)
  have hΩ : 0 ≤ CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg CH) (pow_nonneg hsF0 4)) hKpol)
      hpβ0) (sq_nonneg qx)
  have hsep4 : ϑ * (dsep - 4 * M₀ - 4) ≤ ϑ * (d₀ - 2 * M₀ - 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hd₀sep]) hϑ
  have he₀ : Real.exp (-(ϑ * (d₀ - 2 * M₀ - 2))) ≤ Real.exp (-(ϑ * (dsep - 4 * M₀ - 4))) :=
    Real.exp_le_exp.2 (by linarith only [hsep4])
  have hwe : wE * Real.exp (-(ϑ * (d₀ - 2 * M₀ - 2))) ≤
      1 / 8 * Real.exp (-(ϑ * (dsep - 4 * M₀ - 4))) :=
    mul_le_mul hwE he₀ (he _) (by norm_num)
  have hLHS : treeSumNorm b' hG (fun _ ↦ 1)
        ((∑ X ∈ 𝒳, (ExteriorAlgebra.map (F t) (DDE X) + mapDeriv (F t) g' (DE X (t c'))) -
            algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (DDE X))) +
          ∑ X ∈ 𝒳, (mapDeriv (F t) G' (E X t) + mapDeriv (F t) (g (t c')) (DE' X) +
            ∑ i, ι ℂ (g (t c') (b i)) *
              mapDeriv (F t) g' (CliffordAlgebra.contractLeft (b.coord i) (E X t)))) + ‖DDV₀‖ ≤
      ∑ X ∈ 𝒳, T X := by
    rw [hsumT]
    exact add_le_add (hsplit.trans (add_le_add hY hZ)) h0V
  refine hLHS.trans ?_
  calc ∑ X ∈ 𝒳, T X
      ≤ ∑ X ∈ 𝒳, 2 * (9 * (CH ^ 2 * sF ^ 4) * (qx ^ 2 * wE)) *
          Real.exp (-(ϑ * (d₀ - 2 * M₀ - 2))) *
          (Real.exp (-(γ / 4 * d₁ X)) * Real.exp (-((κ - 1) * dM X)) +
            Real.exp (-(γ / 4 * d₂ X)) * Real.exp (-((κ - 1) * dM X))) := by
        refine sum_le_sum fun X hX ↦ (hTX X hX).trans ?_
        have h := mul_le_mul_of_nonneg_left (hmd X hX) hBc
        calc 9 * (CH ^ 2 * sF ^ 4) * (qx ^ 2 * (wE * Real.exp (-(κ * dM X))) * D X)
            = 9 * (CH ^ 2 * sF ^ 4) * (qx ^ 2 * wE) * (D X * Real.exp (-(κ * dM X))) := by
              ring
          _ ≤ 9 * (CH ^ 2 * sF ^ 4) * (qx ^ 2 * wE) *
              (2 * Real.exp (-(ϑ * (d₀ - 2 * M₀ - 2))) *
                (Real.exp (-(γ / 4 * d₁ X)) + Real.exp (-(γ / 4 * d₂ X))) *
                  Real.exp (-((κ - 1) * dM X))) := h
          _ = _ := by ring
    _ = 2 * (9 * (CH ^ 2 * sF ^ 4) * (qx ^ 2 * wE)) * Real.exp (-(ϑ * (d₀ - 2 * M₀ - 2))) *
          (∑ X ∈ 𝒳, Real.exp (-(γ / 4 * d₁ X)) * Real.exp (-((κ - 1) * dM X)) +
            ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * d₂ X)) * Real.exp (-((κ - 1) * dM X))) := by
        rw [← sum_add_distrib, mul_sum]
    _ ≤ 2 * (9 * (CH ^ 2 * sF ^ 4) * (qx ^ 2 * wE)) * Real.exp (-(ϑ * (d₀ - 2 * M₀ - 2))) *
          (32 * Kpol * pβ + 32 * Kpol * pβ) :=
        mul_le_mul_of_nonneg_left (add_le_add hr₁ hr₂)
          (mul_nonneg (mul_nonneg zero_le_two hBc) (he _))
    _ = 1152 * (CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2) *
          (wE * Real.exp (-(ϑ * (d₀ - 2 * M₀ - 2)))) := by ring
    _ ≤ 1152 * (CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2) *
          (1 / 8 * Real.exp (-(ϑ * (dsep - 4 * M₀ - 4)))) :=
        mul_le_mul_of_nonneg_left hwe (mul_nonneg (by norm_num) hΩ)
    _ = 144 * (CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2 * Real.exp (-(ϑ * (dsep - 4 * M₀ - 4)))) := by
        ring
    _ ≤ 256 * (CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2 * Real.exp (-(ϑ * (dsep - 4 * M₀ - 4)))) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hΩ (he _))
    _ = 256 * CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2 * Real.exp (-(ϑ * (dsep - 4 * M₀ - 4))) := by
        ring

end Placements

end AbelianGauge
