/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormMapDeriv

/-!
# The derivative of a substitution at two distinct generators

For linear maps `f g g' : M →ₗ[R] N` and a basis `b` of `M`, the element
`∑ᵢ ι (g (b i)) * mapDeriv f g' (∂ᵢ x)`, `∂ᵢ = contractLeft (b.coord i)`, substitutes `g` and `g'`
at two distinct generators of each monomial of `x` and `f` at the others.

* `weightedCoeffNorm_sum_ι_mul_mapDeriv_le`: with the row sums `∑ⱼ ‖f(bᵢ)ⱼ‖ ωⱼ ≤ wᵢ`,
  `∑ⱼ ‖g(bᵢ)ⱼ‖ ωⱼ ≤ δᵢ` and `∑ⱼ ‖g'(bᵢ)ⱼ‖ ωⱼ ≤ δ'ᵢ`, its weighted norm is at most
  `∑ᵢ δᵢ ∑ₖ δ'ₖ ‖∂ₖ ∂ᵢ x‖_w`.
* `treeSumNorm_sum_ι_mul_mapDeriv_le`: the same bound for the tree sum norm with a weight
  `W(s) ≤ c ∏_{j ∈ s} ω j` and `n ≤ aⁿ`.
* `sum_mul_sum_mul_setWeightedCoeffNorm_contractLeft_coord`: for a weight `V` on the sets of
  generators, `∑ᵢ δᵢ ∑ₖ δ'ₖ ∑ₜ ‖(∂ₖ ∂ᵢ x)ₜ‖ V(t) =
  ∑ₛ ‖xₛ‖ ∑_{i ∈ s} δᵢ ∑_{k ∈ s \ {i}} δ'ₖ V(s \ {i, k})`.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace ExteriorAlgebra

variable {R M N I J : Type*} [SeminormedCommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

/-- **The weighted norm of the derivative of a substitution at two distinct generators**: with
the row sums `∑ⱼ ‖f(bᵢ)ⱼ‖ ωⱼ ≤ wᵢ`, `∑ⱼ ‖g(bᵢ)ⱼ‖ ωⱼ ≤ δᵢ` and `∑ⱼ ‖g'(bᵢ)ⱼ‖ ωⱼ ≤ δ'ᵢ`,
`‖∑ᵢ ι (g (b i)) * mapDeriv f g' (∂ᵢ x)‖_ω ≤ ∑ᵢ δᵢ ∑ₖ δ'ₖ ‖∂ₖ ∂ᵢ x‖_w`
(`weightedCoeffNorm_mapDeriv_le` at each `∂ᵢ x`). -/
theorem weightedCoeffNorm_sum_ι_mul_mapDeriv_le (b : Basis I R M) (b' : Basis J R N)
    {f g g' : M →ₗ[R] N} {ω : J → ℝ} (hω : 0 ≤ ω) {w δ δ' : I → ℝ}
    (hf : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * ω j ≤ w i)
    (hg : ∀ i, ∑ j, ‖b'.repr (g (b i)) j‖ * ω j ≤ δ i)
    (hg' : ∀ i, ∑ j, ‖b'.repr (g' (b i)) j‖ * ω j ≤ δ' i) (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b' ω
        (∑ i, ι R (g (b i)) * mapDeriv f g' (CliffordAlgebra.contractLeft (b.coord i) x)) ≤
      ∑ i, δ i * ∑ k, δ' k * weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord k)
        (CliffordAlgebra.contractLeft (b.coord i) x)) := by
  refine (weightedCoeffNorm_sum_le hω _ _).trans (sum_le_sum fun i _ ↦ ?_)
  refine (weightedCoeffNorm_mul_le hω _ _).trans ?_
  rw [weightedCoeffNorm_ι]
  exact mul_le_mul (hg i) (weightedCoeffNorm_mapDeriv_le b b' hω hf hg' _)
    (weightedCoeffNorm_nonneg hω _)
    ((sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (hω j)).trans (hg i))

/-- **The tree sum norm of the derivative of a substitution at two distinct generators**: if
`W(s) ≤ c ∏_{j ∈ s} ω j`, `n ≤ aⁿ` and the row sums at the weight `a h ω` are
`∑ⱼ ‖f(bᵢ)ⱼ‖ a h ωⱼ ≤ wᵢ`, `∑ⱼ ‖g(bᵢ)ⱼ‖ a h ωⱼ ≤ δᵢ` and `∑ⱼ ‖g'(bᵢ)ⱼ‖ a h ωⱼ ≤ δ'ᵢ`, then
`treeSumNorm b' h W (∑ᵢ ι (g (b i)) * mapDeriv f g' (∂ᵢ x)) ≤ c ∑ᵢ δᵢ ∑ₖ δ'ₖ ‖∂ₖ ∂ᵢ x‖_w`. -/
theorem treeSumNorm_sum_ι_mul_mapDeriv_le (b : Basis I R M) (b' : Basis J R N)
    {f g g' : M →ₗ[R] N} {h a c : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) {W : Finset J → ℝ} {ω : J → ℝ}
    (hω : 0 ≤ ω) (hW : ∀ s, W s ≤ c * ∏ j ∈ s, ω j) (ha : ∀ n : ℕ, (n : ℝ) ≤ a ^ n)
    {w δ δ' : I → ℝ}
    (hf : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * (a * h * ω j) ≤ w i)
    (hg : ∀ i, ∑ j, ‖b'.repr (g (b i)) j‖ * (a * h * ω j) ≤ δ i)
    (hg' : ∀ i, ∑ j, ‖b'.repr (g' (b i)) j‖ * (a * h * ω j) ≤ δ' i) (x : ExteriorAlgebra R M) :
    treeSumNorm b' h W
        (∑ i, ι R (g (b i)) * mapDeriv f g' (CliffordAlgebra.contractLeft (b.coord i) x)) ≤
      c * ∑ i, δ i * ∑ k, δ' k * weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord k)
        (CliffordAlgebra.contractLeft (b.coord i) x)) := by
  have ha1 : (1 : ℝ) ≤ a := by simpa using ha 1
  have hw' : (0 : J → ℝ) ≤ fun j ↦ a * h * ω j := fun j ↦
    mul_nonneg (mul_nonneg (zero_le_one.trans ha1) hh) (hω j)
  exact (treeSumNorm_le_mul_weightedCoeffNorm b' hh hc hω hW ha _).trans
    (mul_le_mul_of_nonneg_left (weightedCoeffNorm_sum_ι_mul_mapDeriv_le b b' hw' hf hg hg' x) hc)

/-- **The weighted sum of the double left derivatives**: for weights `δ`, `δ'` on the generators
and `V` on the sets of generators,
`∑ᵢ δᵢ ∑ₖ δ'ₖ ∑ₜ ‖(∂ₖ ∂ᵢ x)ₜ‖ V(t) = ∑ₛ ‖xₛ‖ ∑_{i ∈ s} δᵢ ∑_{k ∈ s \ {i}} δ'ₖ V(s \ {i, k})`
(`sum_mul_setWeightedCoeffNorm_contractLeft_coord` twice). -/
theorem sum_mul_sum_mul_setWeightedCoeffNorm_contractLeft_coord (b : Basis I R M)
    (V : Finset I → ℝ) (δ δ' : I → ℝ) (x : ExteriorAlgebra R M) :
    ∑ i, δ i * ∑ k, δ' k * setWeightedCoeffNorm b V (CliffordAlgebra.contractLeft (b.coord k)
        (CliffordAlgebra.contractLeft (b.coord i) x)) =
      ∑ s, ‖b.ExteriorAlgebra.repr x s‖ *
        ∑ i ∈ s, δ i * ∑ k ∈ s.erase i, δ' k * V ((s.erase i).erase k) := by
  have h1 : ∀ y : ExteriorAlgebra R M, ∑ k, δ' k * setWeightedCoeffNorm b V
      (CliffordAlgebra.contractLeft (b.coord k) y) =
        setWeightedCoeffNorm b (fun t ↦ ∑ k ∈ t, δ' k * V (t.erase k)) y := fun y ↦ by
    rw [sum_mul_setWeightedCoeffNorm_contractLeft_coord, setWeightedCoeffNorm]
  simp only [h1]
  exact sum_mul_setWeightedCoeffNorm_contractLeft_coord b _ δ x

end ExteriorAlgebra
