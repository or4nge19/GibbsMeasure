/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReplicaGaussian
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ExtendByZero

/-!
# The connected tree functionals of a Grassmann Gaussian

For `n` copies `Ψ^{(1)}, …, Ψ^{(n)}` of the generators and a covariance `G`, the **connected tree
functional** of the forest formula of Brydges–Kennedy, in the polynomial form of
Abdesselam–Rivasseau, is
`T_n(F_1, …, F_n) = ∑_T ∫_{[0,1]^T} (∏_{ℓ ∈ T} ∂_{s_ℓ}) ⟨∏_i F_i(Ψ^{(i)})⟩_{s ⊗ G} (s^T(τ)) dτ`,
the sum over the spanning trees `T` of the copies, where `⟨·⟩_{s ⊗ G}` is the Gaussian
expectation with covariance `s_{ij} G(x, y)` between `Ψ^{(i)}(x)` and `Ψ̄^{(j)}(y)`, and
`s^T(τ)` is the forest interpolation point: the minimum parameter on the path of `T` from `i`
to `j`, and `1` on the diagonal. In the Grassmann-operator form, with
`Δ^{ij} = ∑_{x, y} G(x, y) ∂_{Ψ̄^{(j)}(y)} ∂_{Ψ^{(i)}(x)}`, `Δ_{i,j} = Δ^{ij} + Δ^{ji}`,
`Δ[s] = ∑_{i,j} s_{ij} Δ^{ij}` and the constant-term map `ε₀`, the integrand is written
`ε₀{∏_{ℓ ∈ T} Δ_ℓ e^{Δ[s]} ∏_i F_i(Ψ^{(i)})}`; the two forms agree through
`∂_{s_ℓ} e^{Δ[s]} = Δ_ℓ e^{Δ[s]}` and `ε₀{e^{Δ[s]} x} = ⟨x⟩_{s ⊗ G}`, which are not proved in this
library.
For a block `B` of replicas the same term is the block term of the connected tree expansion
`replicaExpectation_eq_sum_finpartition_prod_sum_treesOn`; this file names it.

## Main definitions and results

* `replicaTreeSum r G x e B`: the block term `∑_{T ∈ treesOn B} ∫_{[0,1]^T} ∂^T H_B(s^T(h)) dh`
  with `H_B(s) = ⟨x⟩_{C(s|_B)}`;
* `replicaExpectation_eq_sum_finpartition_prod_replicaTreeSum`: the connected tree expansion of
  the replicated Gaussian in terms of it, for factors local to the replicas;
* `replicaTreeSum_congr_enum`: it does not depend on the enumerations `e` of the edge sets;
* `connectedTree G e F`: `T_n(F_1, …, F_n)`, with the copies `F_i(Ψ^{(i)})` the extensions by
  zero of `F_i` along `x ↦ (i, x)` and the covariance `G x y` between any two copies;
  `connectedTree_congr_enum`.

## References

* D. C. Brydges and T. Kennedy, *Mayer expansions and the Hamilton–Jacobi equation*,
  J. Stat. Phys. 48 (1987).
* A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
  expansions*, arXiv:hep-th/9409094 (1994), Thm. III.1.

## Searches

The left Grassmann derivative is `CliffordAlgebra.contractLeft` and the constant-term map is
`ExteriorAlgebra.algebraMapInv`; both are used in this library (`contractLeft` in 13 files, among
them the Grassmann integration by parts, `algebraMapInv` in 17 files, among them the scalar part
of a Gaussian integral). No declaration composes them into the second-order operator `Δ^{ij}`,
and none identifies the constant term of the exponential of that operator with the Gaussian
expectation (no file uses both). The forest formula
`SimpleGraph.eq_sum_forest_setIntegral_iteratedFDeriv` and its tree expansion are stated in the
derivative form used here; no declaration names the block term (search `connectedTree`,
`treeLog`, `replicaTree`).
-/

@[expose] public section

open Finset MeasureTheory SimpleGraph
open scoped ContDiff

namespace ExteriorAlgebra

open WeightedEven

/-- The enumerations of a finset `T` all list the elements of `T`. -/
theorem range_coe_enum {α : Type*} (e : ∀ σ : Finset α, Fin #σ ≃ σ) (T : Finset α) :
    Set.range (fun l ↦ (e T l : α)) = (T : Set α) := by
  ext p
  simp only [Set.mem_range, Finset.mem_coe]
  constructor
  · rintro ⟨l, rfl⟩
    exact (e T l).2
  · intro hp
    exact ⟨(e T).symm ⟨p, hp⟩, by simp⟩

section Block

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [Fintype V] [DecidableEq V]

/-- **The connected tree term of a block of replicas**, in derivative form: the sum over the
spanning trees `T` of `B` of `∫_{[0,1]^T} (∏_{ℓ ∈ T} ∂_{s_ℓ}) H_B (s^T(h)) dh`, where `H_B(s)` is
the replicated Gaussian expectation of `x` with pair weights `s` on the pairs inside `B`, diagonal
pairs included, and `0` elsewhere, and `s^T(h)` is `1` on the diagonal and the minimum of `h` on
the path of `T` between two vertices. It is the term of the connected tree expansion for `x` in
the subalgebra of the modes of `B`; for other `x` the modes outside `B` have covariance zero.
That it is the constant term of `∏_{ℓ ∈ T} Δ_ℓ e^{Δ[s]} x` integrated over the cube is not proved
here. -/
noncomputable def replicaTreeSum (r : κ → V) (G : Matrix κ κ ℂ)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ)
    (B : Finset V) : ℂ :=
  ∑ T ∈ treesOn B, ∫ h in Set.Icc (0 : T → ℝ) 1,
    iteratedFDeriv ℝ #T (fun s : Sym2 V → ℝ ↦
        replicaExpectation r G x fun p ↦ if p ∈ B.sym2 then (s p : ℂ) else 0)
      (forestInterpolation T (Function.updateFinset 0 T h) 0)
      (fun l ↦ Pi.single (e T l : Sym2 V) 1)

/-- This is the expansion before the copies are identified: its left side is the replicated
expectation with all pair weights `1`, not the Gaussian expectation of a product in one copy, and
its block terms are `replicaTreeSum` of the factors of the block, not a function of the size of
the block. It is not the moment identity `⟨Vⁿ⟩ = ∑_π ∏_{B ∈ π} T_{#B}(V, …, V)`.
**The connected tree expansion of the replicated Gaussian**: for even factors `a v` local to the
replicas `v`, `⟨∏ᵥ a v⟩_{C(1)} = ∑_π ∏_{B ∈ π} replicaTreeSum r G (∏_{v ∈ B} a v) e B`. -/
theorem replicaExpectation_eq_sum_finpartition_prod_replicaTreeSum (r : κ → V)
    (G : Matrix κ κ ℂ) (a : V → CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    (ha : ∀ v, (a v : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) ∈ modeSubalgebra (modesOf r {v}))
    (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ) :
    replicaExpectation r G (↑(∏ v, a v)) 1 = ∑ π : Finpartition (univ : Finset V),
      ∏ B ∈ π.parts, replicaTreeSum r G (↑(∏ v ∈ B, a v)) e B := by
  unfold replicaTreeSum
  exact replicaExpectation_eq_sum_finpartition_prod_sum_treesOn r G a ha e

/-- **The block term does not depend on the enumerations of the edge sets**: the mixed
derivatives of the smooth expectation along the edges of a tree do not depend on their order. -/
theorem replicaTreeSum_congr_enum (r : κ → V) (G : Matrix κ κ ℂ)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (e e' : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ)
    (B : Finset V) : replicaTreeSum r G x e B = replicaTreeSum r G x e' B := by
  have hres : ContDiff ℝ ∞ fun s : Sym2 V → ℝ ↦
      fun p ↦ if p ∈ B.sym2 then (s p : ℂ) else 0 :=
    contDiff_pi.2 fun p ↦ by
      by_cases hp : p ∈ B.sym2
      · simp only [hp, ↓reduceIte]
        exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) p)
      · simp only [hp, ↓reduceIte]
        exact contDiff_const
  have hE := contDiff_replicaExpectation hres r G x
  unfold replicaTreeSum
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  congr 1
  funext h
  exact hE.iteratedFDeriv_single_eq_of_range_eq
    (Subtype.val_injective.comp (e T).injective) (Subtype.val_injective.comp (e' T).injective)
    ((range_coe_enum e T).trans (range_coe_enum e' T).symm) _

end Block

section Copies

variable {X : Type*} [Fintype X] [LinearOrder X]

/-- **The connected tree functional** `T_n(F_1, …, F_n)`, in derivative form: `replicaTreeSum`
on all `n` copies, with two-point function `⟨ψ_{(i,x)} ψ̄_{(j,y)}⟩ = s_{ij} G x y` and every
diagonal weight `s_{ii} = 1`, the factors multiplied in the order `F 0 * ⋯ * F (n - 1)`. It
evaluates for every `F`; no evenness and no vanishing constant term is assumed, and for factors
that are not even it depends on their order. For `n = 0` it is `1`. The copies `F_i(Ψ^{(i)})` are
the extensions by zero of `F_i` along `x ↦ (i, x)`. -/
noncomputable def connectedTree (G : Matrix X X ℂ) {n : ℕ}
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) : ℂ :=
  replicaTreeSum (fun a : Fin n ×ₗ X ↦ (ofLex a).1)
    (Matrix.of fun a b : Fin n ×ₗ X ↦ G (ofLex a).2 (ofLex b).2)
    (List.ofFn fun i ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
      (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (F i)).prod e univ

/-- **`T_n` does not depend on the enumerations of the edge sets.** -/
theorem connectedTree_congr_enum (G : Matrix X X ℂ) {n : ℕ}
    (e e' : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) :
    connectedTree G e F = connectedTree G e' F :=
  replicaTreeSum_congr_enum _ _ _ e e' _

end Copies

end ExteriorAlgebra
