/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockIntegration

/-!
# The mean-field translation of substituted generators

The Gaussian block integration (`ExteriorAlgebra.blockIntegration_eq`) translates the integrated
fields, `Ψ ↦ K⁻¹ W + Ψ^c`, `Ψ̄ ↦ W̄ + Ψ̄^c`: the substitution
`(pairMap K⁻ᵀ 1 × id) ∘ (id + inr ∘ pairShift Ψ^c Ψ̄^c ∘ fst)` of the generators. An interaction
written in other generators `g` through a linear substitution `ψ(g) = ∑ₜ P₀ t g Ψₜ`,
`ψ̄(g) = ∑ₜ P₁ t g Ψ̄ₜ` (`pairMap P₀ P₁`, the evaluation of the old generators at the fields)
is translated to the substitution `ψ(g) ↦ (P₀ᵀ K⁻¹ W)(g) + (P₀ᵀ Ψ^c)(g)`,
`ψ̄(g) ↦ (P₁ᵀ W̄)(g) + (P₁ᵀ Ψ̄^c)(g)` (`comp_inl_comp_pairMap_eq`): the fluctuation field and the
mean field, separately ([NL1, §9]: `H_k^#(B) Ψ^f = ψ^{0,#} + W_k^#`).

With the block-integration sources `Ψ^c = b K⁻¹ 𝒜'ᵀ Φ`, `Ψ̄^c = b K⁻ᵀ 𝒜ᵀ Φ̄`, the mean-field part
is the substitution of the coarse fields through `b P₀ᵀ K⁻¹ 𝒜'ᵀ` and `b P₁ᵀ K⁻ᵀ 𝒜ᵀ`
(`sum_smul_meanFieldSource`); for coarse fields `Φ = c e(·, 0)`, `Φ̄ = c e(·, 1)` it is
`c • pairMap (b 𝒜' K⁻ᵀ P₀) (b 𝒜 K⁻¹ P₁)` (`pairShift_smul_single`).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §3.3
  (eq:rg-step-mean-fields) and §9.
-/

@[expose] public section

open Finset Matrix

namespace ExteriorAlgebra

variable {R κ G N : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] [Fintype G] [LinearOrder G]
  [AddCommGroup N] [Module R N]

/-- **The mean-field translation of a substitution**: translating the integrated fields after the
substitution `pairMap P₀ P₁` is substituting `pairMap (K⁻ᵀ P₀) P₁` in the fluctuations and the
mean field through `P₀ᵀ`, `P₁ᵀ`. -/
theorem comp_inl_comp_pairMap_eq (Kinv : Matrix κ κ R) (a ā : κ → N) (P₀ P₁ : Matrix κ G R) :
    ((pairMap Kinvᵀ 1).prodMap (LinearMap.id : N →ₗ[R] N) ∘ₗ
        (LinearMap.id + LinearMap.inr R (κ ×ₗ Fin 2 → R) N ∘ₗ pairShift a ā ∘ₗ
          LinearMap.fst R (κ ×ₗ Fin 2 → R) N)) ∘ₗ
        LinearMap.inl R (κ ×ₗ Fin 2 → R) N ∘ₗ pairMap P₀ P₁ =
      LinearMap.inl R (κ ×ₗ Fin 2 → R) N ∘ₗ pairMap (Kinvᵀ * P₀) P₁ +
        LinearMap.inr R (κ ×ₗ Fin 2 → R) N ∘ₗ pairShift (fun g ↦ ∑ t, P₀ t g • a t)
          (fun g ↦ ∑ t, P₁ t g • ā t) := by
  refine (Pi.basisFun R (G ×ₗ Fin 2)).ext fun q ↦ ?_
  obtain ⟨⟨g, c⟩, rfl⟩ := toLex.surjective q
  fin_cases c
  · simp only [Pi.basisFun_apply, LinearMap.coe_comp, Function.comp_apply, Fin.zero_eta,
      pairMap_single_zero, LinearMap.add_apply, LinearMap.inl_apply, LinearMap.id_apply,
      LinearMap.inr_apply, LinearMap.fst_apply, pairShift_single_zero, LinearMap.prodMap_apply,
      map_sum, map_smul]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_add, add_zero, pairMap_single_zero,
        Matrix.mul_apply, transpose_apply, Finset.sum_smul, Finset.smul_sum, smul_smul,
        smul_zero, Finset.sum_const_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by congr 1; ring
    · simp [Prod.snd_sum]
  · simp only [Pi.basisFun_apply, LinearMap.coe_comp, Function.comp_apply, Fin.mk_one,
      pairMap_single_one, LinearMap.add_apply, LinearMap.inl_apply, LinearMap.id_apply,
      LinearMap.inr_apply, LinearMap.fst_apply, pairShift_single_one, LinearMap.prodMap_apply,
      map_sum, map_smul]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, pairMap_single_one, Matrix.one_apply]
    · simp [Prod.snd_sum]

omit [LinearOrder κ] [Fintype G] [LinearOrder G] in
/-- **The substituted mean field**: with the sources `Ψ^c = b K⁻¹ 𝒜'ᵀ Φ`,
`∑ₜ P₀ t g Ψ^c_t = ∑_z (b P₀ᵀ K⁻¹ 𝒜'ᵀ) g z Φ_z`. -/
theorem sum_smul_meanFieldSource {μ : Type*} [Fintype μ] (Kinv : Matrix κ κ R)
    (𝒜' : Matrix μ κ R) (b : R) (P₀ : Matrix κ G R) (φ : μ → N) (g : G) :
    ∑ t, P₀ t g • ∑ u, Kinv t u • ∑ z, (b * 𝒜' z u) • φ z =
      ∑ z, (b • (P₀ᵀ * Kinv * 𝒜'ᵀ)) g z • φ z := by
  have h1 : ∀ z, (b • (P₀ᵀ * Kinv * 𝒜'ᵀ)) g z =
      ∑ t, ∑ u, P₀ t g * (Kinv t u * (b * 𝒜' z u)) := by
    intro z
    simp only [Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  simp only [h1, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact (Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm).trans Finset.sum_comm

omit [LinearOrder κ] [Fintype G] [LinearOrder G] in
/-- **The substituted barred mean field**: with the sources `Ψ̄^c = b K⁻ᵀ 𝒜ᵀ Φ̄`,
`∑ₜ P₁ t g Ψ̄^c_t = ∑_z (b P₁ᵀ K⁻ᵀ 𝒜ᵀ) g z Φ̄_z`. -/
theorem sum_smul_meanFieldSource' {μ : Type*} [Fintype μ] (Kinv : Matrix κ κ R)
    (𝒜 : Matrix μ κ R) (b : R) (P₁ : Matrix κ G R) (φ' : μ → N) (g : G) :
    ∑ t, P₁ t g • ∑ u, Kinv u t • ∑ z, (b * 𝒜 z u) • φ' z =
      ∑ z, (b • (P₁ᵀ * Kinvᵀ * 𝒜ᵀ)) g z • φ' z := by
  have h := sum_smul_meanFieldSource Kinvᵀ 𝒜 b P₁ φ' g
  simpa only [transpose_apply] using h

variable {μ : Type*} [Fintype μ] [LinearOrder μ]

/-- **Coarse fields proportional to the coarse generators**: the substitution
`ψ(g) ↦ ∑_z M g z c ψ'_z`, `ψ̄(g) ↦ ∑_z M' g z c ψ̄'_z` is `c • pairMap Mᵀ M'ᵀ`. -/
theorem pairShift_smul_single (M M' : Matrix G μ R) (c : R) :
    pairShift (fun g ↦ ∑ z, M g z • (c • (Pi.single (toLex (z, 0)) 1 : μ ×ₗ Fin 2 → R)))
        (fun g ↦ ∑ z, M' g z • (c • (Pi.single (toLex (z, 1)) 1 : μ ×ₗ Fin 2 → R))) =
      c • pairMap Mᵀ M'ᵀ := by
  refine (Pi.basisFun R (G ×ₗ Fin 2)).ext fun q ↦ ?_
  obtain ⟨⟨g, i⟩, rfl⟩ := toLex.surjective q
  fin_cases i
  · simp [pairShift_single_zero, pairMap_single_zero, Finset.smul_sum, smul_smul, mul_comm]
  · simp [pairShift_single_one, pairMap_single_one, Finset.smul_sum, smul_smul, mul_comm]

end ExteriorAlgebra
