/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReplicaGaussian
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WickDeterminant
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Forest.Gram

/-!
# The Gram bound of the replicated Gaussian at a forest interpolation point

At a forest interpolation point `s^K` the replica weights form a Gram matrix of unit vectors, and
the determinant entries of a Gaussian moment with the replicated covariance are the scalar
products `⟨ω_i ⊗ f_a, ω_j ⊗ g_b⟩`; Wick's theorem in determinant form and the Gram–Hadamard
inequality then bound every residual monomial, whether or not the interpolated covariance is
invertible. Stated here for the covariance in Gram form and for monomials with as many fields
`ψ` as fields `ψ̄`.

For replica labels `r` and a covariance `G` with `G a b = ⟪f a, g b⟫`, the replicated Gaussian
expectation with the weights `s^K = forestInterpolation K y 0` of a forest `K` (weights in
`[0, 1]` on `K`) of the monomial `ψ_{x 1} ⋯ ψ_{x k} ψ̄_{z 1} ⋯ ψ̄_{z k}` has norm at most
`∏ₐ ‖f (x a)‖ ‖g (z a)‖` (`norm_replicaExpectation_ofFn_append_forestInterpolation_le`), and at
most `c ^ k` when `‖f‖ ≤ 1` and `‖g‖ ≤ c` (`..._le_pow`): with `f a = δ_a`, `g b = G δ_b` and
`c = ‖G‖_op ≤ g²` it would be the bound `g^p` of a monomial of degree `p = 2k` (that instance is
not given here). It is the composition
of Wick's theorem in determinant form (`gaussianMoment_one_map_pairMap_ofFn_append`, no
invertibility) with the Gram–Hadamard bound of the forest-interpolated kernel
(`SimpleGraph.norm_det_forestInterpolation_mul_inner_le`).
-/

@[expose] public section

open Finset SimpleGraph

namespace ExteriorAlgebra

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [Fintype V] [DecidableEq V]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The Gram bound of a residual monomial under a forest-interpolated replicated Gaussian**:
if `G a b = ⟪f a, g b⟫`, `K` is a forest and the weights `y` lie in `[0, 1]` on `K`, then
`‖⟨ψ_{x 1} ⋯ ψ_{x k} ψ̄_{z 1} ⋯ ψ̄_{z k}⟩_{C(s^K)}‖ ≤ ∏ₐ ‖f (x a)‖ * ‖g (z a)‖`, where
`C(s^K) a b = s^K_{r a, r b} G a b`, whether or not `C(s^K)` is invertible. It covers the ordered
monomials `ψ_{x 1} ⋯ ψ_{x k} ψ̄_{z 1} ⋯ ψ̄_{z k}`, with as many `ψ` as `ψ̄`; other orders and
unequal numbers are not stated here. The bound does not depend on the forest or on the weights.
No instance of `f`, `g` for a given matrix is given here. -/
theorem norm_replicaExpectation_ofFn_append_forestInterpolation_le (r : κ → V)
    (G : Matrix κ κ ℂ) (f g : κ → E) (hG : ∀ a b, G a b = inner ℂ (f a) (g b))
    {K : Finset (Sym2 V)} (hK : (ofEdges K).IsAcyclic) {y : Sym2 V → ℝ}
    (hy : ∀ m ∈ K, y m ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (x z : Fin k → κ) :
    ‖replicaExpectation r G
        (((List.ofFn fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → ℂ)) ++
          List.ofFn fun b ↦ (Pi.single (toLex (z b, 1)) 1 : κ ×ₗ Fin 2 → ℂ)).map (ι ℂ)).prod
        (fun p ↦ (forestInterpolation K y 0 p : ℂ))‖ ≤ ∏ a, ‖f (x a)‖ * ‖g (z a)‖ := by
  rw [replicaExpectation_list_prod, gaussianMoment_one_map_pairMap_ofFn_append, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have h := norm_det_forestInterpolation_mul_inner_le (𝕜 := ℂ) hK hy (fun i ↦ r (x i))
    (fun j ↦ r (z j)) (fun i ↦ f (x i)) (fun j ↦ g (z j))
  refine le_of_eq_of_le ?_ h
  congr 2
  ext i j
  simp only [Matrix.of_apply, replicaCovariance_apply, hG]
  try rfl

/-- **The residual monomial bound `c ^ k`**: under the hypotheses of
`norm_replicaExpectation_ofFn_append_forestInterpolation_le`, if `‖f a‖ ≤ 1` and `‖g b‖ ≤ c`,
the norm is at most `c ^ k`. It covers the ordered monomials
`ψ_{x 1} ⋯ ψ_{x k} ψ̄_{z 1} ⋯ ψ̄_{z k}`, with as many `ψ` as `ψ̄`; other orders and unequal numbers
are not stated here. The bound does not depend on the forest or on the weights. No instance of
`f`, `g` for a given matrix is given here. -/
theorem norm_replicaExpectation_ofFn_append_forestInterpolation_le_pow (r : κ → V)
    (G : Matrix κ κ ℂ) (f g : κ → E) (hG : ∀ a b, G a b = inner ℂ (f a) (g b)) {c : ℝ}
    (hf : ∀ a, ‖f a‖ ≤ 1) (hg : ∀ b, ‖g b‖ ≤ c) {K : Finset (Sym2 V)}
    (hK : (ofEdges K).IsAcyclic) {y : Sym2 V → ℝ} (hy : ∀ m ∈ K, y m ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (x z : Fin k → κ) :
    ‖replicaExpectation r G
        (((List.ofFn fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → ℂ)) ++
          List.ofFn fun b ↦ (Pi.single (toLex (z b, 1)) 1 : κ ×ₗ Fin 2 → ℂ)).map (ι ℂ)).prod
        (fun p ↦ (forestInterpolation K y 0 p : ℂ))‖ ≤ c ^ k := by
  refine (norm_replicaExpectation_ofFn_append_forestInterpolation_le r G f g hG hK hy x z).trans ?_
  calc ∏ a, ‖f (x a)‖ * ‖g (z a)‖ ≤ ∏ _a : Fin k, 1 * c :=
        prod_le_prod₀ (fun a _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
          fun a _ ↦ mul_le_mul (hf _) (hg _) (norm_nonneg _) zero_le_one
    _ = c ^ k := by simp

end ExteriorAlgebra
