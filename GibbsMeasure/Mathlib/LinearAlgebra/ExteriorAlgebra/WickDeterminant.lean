/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.GramHadamard
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Wick
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PfaffianBlock

/-!
# Wick's theorem in determinant form and the Gram–Hadamard bound

On the Grassmann algebra of `κ ×ₗ Fin 2 → R` with generators `ψₜ = e (t, 0)`, `ψ̄ₜ = e (t, 1)`,
the substitution `pairMap Cᵀ 1` (`ψₛ ↦ (C ψ)ₛ = ∑ₜ C s t ψₜ`, `ψ̄ ↦ ψ̄`) carries the identity
Gaussian to the Gaussian of covariance `C`: for invertible `C`,
`det C ∫ e^{-⟨ψ̄, C⁻¹ ψ⟩} F(ψ̄, ψ) = ∫ e^{-⟨ψ̄, ψ⟩} F(ψ̄, C ψ)` (`det_mul_gaussianMoment_inv`).
The moments of `ψ_{x 1} ⋯ ψ_{x k} ψ̄_{y 1} ⋯ ψ̄_{y k}` are determinants of `C`.

## Main results

* `gaussianMoment_one_map_pairMap_ofFn_append` (**Wick's theorem in determinant form**, for every
  `C`, no invertibility):
  `∫ e^{-⟨ψ̄, ψ⟩} (C ψ)_{x 1} ⋯ (C ψ)_{x k} ψ̄_{y 1} ⋯ ψ̄_{y k} =
    (-1) ^ k.choose 2 * det [C (x a) (y b)]_{a, b}`.
* `det_mul_gaussianMoment_inv_ofFn_append`: for invertible `C`,
  `det C ∫ e^{-⟨ψ̄, C⁻¹ ψ⟩} ψ_{x 1} ⋯ ψ_{x k} ψ̄_{y 1} ⋯ ψ̄_{y k} =
    (-1) ^ k.choose 2 * det [C (x a) (y b)]_{a, b}`.
* `norm_gaussianMoment_one_map_pairMap_ofFn_append_le`,
  `norm_det_mul_gaussianMoment_inv_ofFn_append_le` (**the Gram–Hadamard bound**): over `RCLike 𝕜`,
  if `C s t = ⟪f s, g t⟫`, these moments have norm at most `∏ₐ ‖f (x a)‖ * ‖g (y a)‖`.

Proof: Wick's theorem `gaussianMoment_one_ofFn` gives the Pfaffian of the two-point functions
`gaussianMoment_one_pair`: `⟨C ψₛ, C ψₛ'⟩ = 0`, `⟨ψ̄ₜ, ψ̄ₜ'⟩ = 0`, `⟨C ψₛ, ψ̄ₜ⟩ = C s t` and
`⟨ψ̄ₜ, C ψₛ⟩ = -C s t`. This is the block matrix `[[0, N], [-Nᵀ, 0]]` with `N a b = C (x a) (y b)`,
whose Pfaffian is `(-1) ^ k.choose 2 * det N`
(`Matrix.pfaffian_reindex_fromBlocks_zero_neg_transpose_zero`). The bound is `norm_det_inner_le`.

## Searches

Pin `d13f23b7`: `rg -i "wick|pfaffian" .lake/packages/mathlib/Mathlib` finds no fermionic Wick
theorem and no Pfaffian; `rg Hadamard` finds no Gram–Hadamard inequality.
`gh search prs --repo leanprover-community/mathlib4 Wick --state open` finds only #42035 (planar
Gaussian moment conjecture, unrelated). In the carrier, `ExteriorAlgebra/Wick.lean` has the
Pfaffian form (`gaussianMoment_one_ofFn`, `det_mul_gaussianMoment_inv_ofFn`) and the two-point
function `det_mul_gaussianMoment_inv_single_zero_single_one`, no determinant form;
`Matrix/Pfaffian.lean` does not prove `pf A ^ 2 = det A`, so the determinant enters through the
block Pfaffian of `Matrix/PfaffianBlock.lean`; `Analysis/InnerProductSpace/GramHadamard.lean`
proves `norm_det_inner_le` and names this application without proving it.
-/

@[expose] public section

open Matrix

namespace ExteriorAlgebra

variable {R κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] [Algebra ℚ R]

/-- **Wick's theorem in determinant form**, for every covariance `C`:
`∫ e^{-⟨ψ̄, ψ⟩} (C ψ)_{x 1} ⋯ (C ψ)_{x k} ψ̄_{y 1} ⋯ ψ̄_{y k} =
(-1) ^ k.choose 2 * det [C (x a) (y b)]_{a, b}`, where `pairMap Cᵀ 1` substitutes `ψ ↦ C ψ`. -/
theorem gaussianMoment_one_map_pairMap_ofFn_append (C : Matrix κ κ R) {k : ℕ}
    (x y : Fin k → κ) :
    gaussianMoment 1 (((List.ofFn fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → R)) ++
        List.ofFn fun b ↦ Pi.single (toLex (y b, 1)) 1).map (pairMap Cᵀ 1)) =
      (-1) ^ k.choose 2 * (of fun a b ↦ C (x a) (y b)).det := by
  have hbar (t : κ) : pairMap Cᵀ 1 (Pi.single (toLex (t, 1)) 1) =
      (Pi.single (toLex (t, 1)) 1 : κ ×ₗ Fin 2 → R) := by
    simp [pairMap_single_one, one_apply, ite_smul]
  rw [← List.ofFn_fin_append, List.map_ofFn, gaussianMoment_one_ofFn,
    ← pfaffian_reindex_fromBlocks_zero_neg_transpose_zero]
  congr 1
  ext i j
  refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) i <;>
    refine Fin.addCases (fun a' ↦ ?_) (fun c' ↦ ?_) j <;>
    simp [-Fin.natAdd_eq_addNat, hbar, gaussianMoment_one_pair, pairForm_apply,
      pairMap_single_zero, Pi.single_apply, Finset.sum_apply]

/-- **Wick's theorem in determinant form for an invertible covariance**:
`det C ∫ e^{-⟨ψ̄, C⁻¹ ψ⟩} ψ_{x 1} ⋯ ψ_{x k} ψ̄_{y 1} ⋯ ψ̄_{y k} =
(-1) ^ k.choose 2 * det [C (x a) (y b)]_{a, b}`. -/
theorem det_mul_gaussianMoment_inv_ofFn_append (C : Matrix κ κ R) (hC : IsUnit C.det) {k : ℕ}
    (x y : Fin k → κ) :
    C.det * gaussianMoment C⁻¹
        ((List.ofFn fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → R)) ++
          List.ofFn fun b ↦ Pi.single (toLex (y b, 1)) 1) =
      (-1) ^ k.choose 2 * (of fun a b ↦ C (x a) (y b)).det := by
  rw [det_mul_gaussianMoment_inv C hC, gaussianMoment_one_map_pairMap_ofFn_append]

section GramHadamard

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **The Gram–Hadamard bound for fermionic moments**: if `C s t = ⟪f s, g t⟫`, then
`‖∫ e^{-⟨ψ̄, ψ⟩} (C ψ)_{x 1} ⋯ (C ψ)_{x k} ψ̄_{y 1} ⋯ ψ̄_{y k}‖ ≤ ∏ₐ ‖f (x a)‖ * ‖g (y a)‖`. -/
theorem norm_gaussianMoment_one_map_pairMap_ofFn_append_le (C : Matrix κ κ 𝕜) (f g : κ → E)
    (hC : ∀ s t, C s t = inner 𝕜 (f s) (g t)) {k : ℕ} (x y : Fin k → κ) :
    ‖gaussianMoment 1
        (((List.ofFn fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → 𝕜)) ++
          List.ofFn fun b ↦ Pi.single (toLex (y b, 1)) 1).map (pairMap Cᵀ 1))‖ ≤
      ∏ a, ‖f (x a)‖ * ‖g (y a)‖ := by
  rw [gaussianMoment_one_map_pairMap_ofFn_append, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]
  simp only [hC]
  exact norm_det_inner_le (fun a ↦ f (x a)) fun b ↦ g (y b)

/-- **The Gram–Hadamard bound for an invertible covariance** `C s t = ⟪f s, g t⟫`:
`‖det C ∫ e^{-⟨ψ̄, C⁻¹ ψ⟩} ψ_{x 1} ⋯ ψ_{x k} ψ̄_{y 1} ⋯ ψ̄_{y k}‖ ≤ ∏ₐ ‖f (x a)‖ * ‖g (y a)‖`. -/
theorem norm_det_mul_gaussianMoment_inv_ofFn_append_le (C : Matrix κ κ 𝕜) (hC : IsUnit C.det)
    (f g : κ → E) (hfg : ∀ s t, C s t = inner 𝕜 (f s) (g t)) {k : ℕ} (x y : Fin k → κ) :
    ‖C.det * gaussianMoment C⁻¹
        ((List.ofFn fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → 𝕜)) ++
          List.ofFn fun b ↦ Pi.single (toLex (y b, 1)) 1)‖ ≤
      ∏ a, ‖f (x a)‖ * ‖g (y a)‖ := by
  rw [det_mul_gaussianMoment_inv C hC]
  exact norm_gaussianMoment_one_map_pairMap_ofFn_append_le C f g hfg x y

end GramHadamard

end ExteriorAlgebra
