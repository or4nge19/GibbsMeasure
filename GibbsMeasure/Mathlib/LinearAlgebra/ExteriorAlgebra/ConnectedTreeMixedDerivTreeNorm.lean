/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMixedDeriv
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNorm

/-!
# The mixed second derivative of the connected tree series in the tree norms

The bound of `ExteriorAlgebra.norm_iteratedFDeriv_two_sub_le_of_tsum_connectedTree` on the mixed
derivative of `W - V₀` at two marks is stated with weighted coefficient sums of the derivatives
of `V` and a bound `M_C` of the rooted sums. Here those sums are the tree norms of the derivative
elements `A c c' t` (coefficients `∂_c ∂_{c'} V_S(t)`) and `B c t` (coefficients `∂_c V_S(t)`):
`N(A; 1) = treeSumNorm (1 + γ) 1`, `N(B; w_P c) = treeSumNorm (1 + γ) (w_P c)` and
`ρ(B; w_P c') = treeRootNorm (1 + γ) (w_P c')`, the supremum at each degree in place of `M_C`
(`ExteriorAlgebra.norm_iteratedFDeriv_two_sub_le_treeNorm_of_tsum_connectedTree`).
`ExteriorAlgebra.treeRootNorm_eq_sum_Icc` writes `treeRootNorm` over the degrees `1, …, |I|`.

## References

* A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
  expansions*, arXiv:hep-th/9409094 (1994).
-/

@[expose] public section

open Finset

namespace ExteriorAlgebra

section RootNorm

variable {R M I : Type*} [SeminormedCommRing R] [AddCommGroup M] [Module R M] [Fintype I]
  [LinearOrder I]

/-- **The tree root norm over the degrees `1, …, |I|`**: the degree `0` term of `treeRootNorm`
vanishes, since no set of size `0` contains a generator. -/
theorem treeRootNorm_eq_sum_Icc (b : Module.Basis I R M) (h : ℝ) (W : Finset I → ℝ)
    (x : ExteriorAlgebra R M) :
    treeRootNorm b h W x = ∑ q ∈ Icc 1 (Fintype.card I), h ^ q * ⨆ i : I,
      ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = q ∧ i ∈ s),
        ‖b.ExteriorAlgebra.repr x s‖ * W s := by
  rw [treeRootNorm]
  symm
  refine Finset.sum_subset (fun q hq ↦ ?_) fun q hq hq' ↦ ?_
  · rw [Finset.mem_Icc] at hq
    exact Finset.mem_range.2 (by omega)
  · have hq0 : q = 0 := by
      rw [Finset.mem_Icc] at hq'
      have := Finset.mem_range.1 hq
      omega
    subst hq0
    have h0 : ∀ i : I, ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = 0 ∧ i ∈ s),
        ‖b.ExteriorAlgebra.repr x s‖ * W s = 0 := by
      intro i
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      obtain ⟨hs0, his⟩ := (Finset.mem_filter.1 hs).2
      rw [Finset.card_eq_zero] at hs0
      subst hs0
      simp at his
    simp only [h0, Real.iSup_const_zero, mul_zero]

end RootNorm

variable {X : Type*} [Fintype X] [LinearOrder X]

open scoped Matrix.Norms.L2Operator in
/-- **The mixed second derivative at two marks in the tree norms**, a REDUCTION. PREMISES, named
first: those of `norm_iteratedFDeriv_two_sub_le_of_tsum_connectedTree` other than the bounds
`M_C` and the equations of the norms (`W - V₀` is the connected tree series on the open polydisc
`|s|_∞ < t_x`, the coefficients of `V` are analytic there and `V` has no constant coefficient
there, the bounds `M_V s` hold there with `α ρ(V s; w_δ) ≤ 1/2`, the path condition holds for
`c ≠ c'`), and the derivative elements given by their coefficients: `A c c' t` with coefficients
`∂_c ∂_{c'} V_S(t)` and `B c t` with coefficients `∂_c V_S(t)`. Conclusion: for `c ≠ c'` and
`|t|_∞ ≤ t_x / 2`, `|∂_c ∂_{c'} (W - V₀)(t)|` is at most
`2 N(A c c' t; 1) + 2 α N(B c t; w_P c) ρ(B c' t; w_P c') e^{-ϑ₀ d(c, c')}` with
`N = treeSumNorm` and `ρ = treeRootNorm` at `h = 1 + γ`. -/
theorem norm_iteratedFDeriv_two_sub_le_treeNorm_of_tsum_connectedTree (G : Matrix X X ℂ)
    (e : ∀ n, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ) {σ : Type*} [Fintype σ] [DecidableEq σ]
    {V : (σ → ℂ) → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)} {W V₀ : (σ → ℂ) → ℂ} {tx : ℝ}
    (htx : 0 < tx)
    (hWV : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx, W s - V₀ s =
      ∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V s) / ((n + 1).factorial : ℂ))
    (hV : ∀ S, AnalyticOnNhd ℂ
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hV0 : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx,
      (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) ∅ = 0)
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hG : ‖G‖ ≤ γ ^ 2) (d : X → X → ℝ)
    (hd0 : ∀ x y, 0 ≤ d x y) (hds : ∀ x y, d x y = d y x)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z) {ϑ₀ : ℝ} (hϑ₀ : 0 ≤ ϑ₀)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ α)
    (hcol : ∀ z, ∑ x, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ α)
    (dP : σ → X → ℝ) (dσ : σ → σ → ℝ)
    (hD : ∀ c c', c ≠ c' → ∀ x x', dσ c c' ≤ dP c x + d x x' + dP c' x')
    (wP : σ → Finset (X ×ₗ Fin 2) → ℝ) (wδ : Finset (X ×ₗ Fin 2) → ℝ)
    (hwP0 : ∀ c S, 0 ≤ wP c S) (hwδ1 : ∀ S, 1 ≤ wδ S)
    (hwP : ∀ c S, ∀ q ∈ S, Real.exp (ϑ₀ * dP c (ofLex q).1) ≤ wP c S)
    (hwδ : ∀ S, ∀ q ∈ S, ∀ q' ∈ S, Real.exp (ϑ₀ * d (ofLex q).1 (ofLex q').1) ≤ wδ S)
    (MV : (σ → ℂ) → ℕ → ℝ)
    (hMV0 : ∀ s k, 0 ≤ MV s k)
    (hMV : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx, ∀ u k,
      ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
        ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S‖ * wδ S ≤ MV s k)
    (hsmall : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx,
      α * ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV s q ≤ 1 / 2)
    {A : σ → σ → (σ → ℂ) → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)}
    {B : σ → (σ → ℂ) → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)}
    (hA : ∀ c c' t S, (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (A c c' t) S =
      iteratedFDeriv ℂ 2 (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t
        ![Pi.single c 1, Pi.single c' 1])
    (hB : ∀ c t S, (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (B c t) S =
      fderiv ℂ (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t
        (Pi.single c 1)) :
    ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ‖iteratedFDeriv ℂ 2 (W - V₀) t ![Pi.single c 1, Pi.single c' 1]‖ ≤
        2 * treeSumNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + γ) 1 (A c c' t) +
          2 * α * treeSumNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + γ) (wP c) (B c t) *
            treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + γ) (wP c') (B c' t) *
              Real.exp (-ϑ₀ * dσ c c') := by
  refine norm_iteratedFDeriv_two_sub_le_of_tsum_connectedTree G e htx hWV hV hV0 hγ hα hG d hd0
    hds hdt hϑ₀ hrow hcol dP dσ hD wP wδ hwP0 hwδ1 hwP hwδ MV hMV0 hMV hsmall
    (fun c t k ↦ ⨆ i : X ×ₗ Fin 2,
      ∑ s ∈ univ.filter (fun s : Finset (X ×ₗ Fin 2) ↦ s.card = k ∧ i ∈ s),
        ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (B c t) s‖ * wP c s)
    (fun c t k ↦ Real.iSup_nonneg fun i ↦ sum_nonneg fun s _ ↦
      mul_nonneg (norm_nonneg _) (hwP0 c s)) ?_
    (NG₁ := fun c t ↦ treeSumNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + γ) (wP c) (B c t))
    (ρG₁ := fun c t ↦ treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + γ) (wP c) (B c t))
    (NG₂ := fun c c' t ↦ treeSumNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + γ) 1 (A c c' t))
    ?_ ?_ ?_
  · intro c t _ u k
    have hfilt : univ.filter (fun S : Finset (X ×ₗ Fin 2) ↦ u ∈ S ∧ #S = k) =
        univ.filter (fun S : Finset (X ×ₗ Fin 2) ↦ #S = k ∧ u ∈ S) :=
      Finset.filter_congr fun S _ ↦ and_comm
    rw [hfilt]
    calc ∑ S ∈ univ.filter (fun S : Finset (X ×ₗ Fin 2) ↦ #S = k ∧ u ∈ S),
          ‖fderiv ℂ (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t
            (Pi.single c 1)‖ * wP c S
        = ∑ S ∈ univ.filter (fun S : Finset (X ×ₗ Fin 2) ↦ #S = k ∧ u ∈ S),
          ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (B c t) S‖ * wP c S :=
          Finset.sum_congr rfl fun S _ ↦ by rw [hB]
      _ ≤ ⨆ i : X ×ₗ Fin 2,
          ∑ S ∈ univ.filter (fun S : Finset (X ×ₗ Fin 2) ↦ #S = k ∧ i ∈ S),
            ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (B c t) S‖ * wP c S :=
          le_ciSup (f := fun i : X ×ₗ Fin 2 ↦
            ∑ S ∈ univ.filter (fun S : Finset (X ×ₗ Fin 2) ↦ #S = k ∧ i ∈ S),
              ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (B c t) S‖ * wP c S)
            (Set.finite_range _).bddAbove u
  · intro c c' t
    simp only [treeSumNorm, setWeightedCoeffNorm, Pi.one_apply, mul_one]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [hA]; ring
  · intro c t
    simp only [treeSumNorm, setWeightedCoeffNorm]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [hB]; ring
  · intro c t
    exact treeRootNorm_eq_sum_Icc _ _ _ _

end ExteriorAlgebra

/-- info:
'ExteriorAlgebra.norm_iteratedFDeriv_two_sub_le_treeNorm_of_tsum_connectedTree'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.norm_iteratedFDeriv_two_sub_le_treeNorm_of_tsum_connectedTree
