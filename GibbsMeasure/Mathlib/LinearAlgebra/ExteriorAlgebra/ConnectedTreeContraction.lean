/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTree
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PairContraction
public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.MixedPartial

/-!
# The tree terms as Gaussian expectations of second-order contractions

The heat equation of the replicated Gaussian (`fderiv_replicaExpectation_single`) iterates: the
mixed derivative of `s ↦ ⟨x⟩_{C(s)}` along the weights of the pairs `ℓ₀, …, ℓ_{k-1}` is the
expectation `⟨Δ_{ℓ₀} ⋯ Δ_{ℓ_{k-1}} x⟩_{C(s)}`, where `Δ_ℓ` is the second-order contraction of the
covariance restricted to the mode pairs of `ℓ` (`iteratedFDeriv_replicaExpectation_single`). The
same holds for the weights restricted to the pairs inside a block `B`, along pairs inside `B`
(`iteratedFDeriv_replicaExpectation_restrict_single`), so the block term of the connected tree
expansion is the sum over the spanning trees `T` of `B` of the cube integrals of
`⟨∏_{ℓ ∈ T} Δ_ℓ x⟩` at the forest interpolation point (`replicaTreeSum_eq_sum_setIntegral`).

The identification of `⟨y⟩_{C(s)}` with the constant term of `e^{Δ[s]} y` is not proved here.

## Searches

`Analysis/Calculus/ContDiff/MixedPartial.lean` has `ContDiff.iteratedFDeriv_fderiv_apply`
(peeling one direction off an iterated derivative); no declaration iterates a derivative of a
Gaussian expectation in its weights (declaration search for `iteratedFDeriv_replica`,
`replicaTreeSum_eq`).
-/

@[expose] public section

open Finset MeasureTheory SimpleGraph
open scoped ContDiff

namespace ExteriorAlgebra

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [Fintype V] [DecidableEq V]

/-- **The iterated heat equation**: the mixed derivative of `s ↦ ⟨x⟩_{C(s)}` along the weights of
the pairs `v 0, …, v (k - 1)` is `⟨Δ_{v 0} ⋯ Δ_{v (k-1)} x⟩_{C(s)}`, the product of the
second-order contractions `Δ_ℓ` of `(a, b) ↦ [s(r a, r b) = ℓ] G a b`. -/
theorem iteratedFDeriv_replicaExpectation_single (r : κ → V) (G : Matrix κ κ ℂ) :
    ∀ {k : ℕ} (v : Fin k → Sym2 V) (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (s : Sym2 V → ℝ),
      iteratedFDeriv ℝ k (fun s : Sym2 V → ℝ ↦ replicaExpectation r G x fun q ↦ (s q : ℂ)) s
          (fun l ↦ Pi.single (v l) 1) =
        replicaExpectation r G ((List.ofFn fun l ↦ pairContraction
          (Matrix.of fun a b ↦ if s(r a, r b) = v l then G a b else 0)).prod x)
          fun q ↦ (s q : ℂ)
  | 0, v, x, s => by
    simp only [iteratedFDeriv_zero_apply, List.ofFn_zero, List.prod_nil, Module.End.one_apply]
  | k + 1, v, x, s => by
    have hofReal : ContDiff ℝ ∞ fun s : Sym2 V → ℝ ↦ fun q ↦ (s q : ℂ) :=
      contDiff_pi.2 fun q ↦ Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) q)
    have hsnoc : (fun l ↦ (Pi.single (v l) (1 : ℝ) : Sym2 V → ℝ)) =
        Fin.snoc (fun l ↦ (Pi.single (v (Fin.castSucc l)) (1 : ℝ) : Sym2 V → ℝ))
          (Pi.single (v (Fin.last k)) 1) := by
      ext1 l
      induction l using Fin.lastCases with
      | last => simp
      | cast l => simp
    have hE : ContDiff ℝ ∞ fun s : Sym2 V → ℝ ↦ replicaExpectation r G x fun q ↦ (s q : ℂ) :=
      contDiff_replicaExpectation hofReal r G x
    rw [hsnoc, ← hE.iteratedFDeriv_fderiv_apply]
    have hg : (fun y ↦ fderiv ℝ (fun s : Sym2 V → ℝ ↦ replicaExpectation r G x
        fun q ↦ (s q : ℂ)) y (Pi.single (v (Fin.last k)) 1)) = fun y : Sym2 V → ℝ ↦
        replicaExpectation r G (pairContraction
          (Matrix.of fun a b ↦ if s(r a, r b) = v (Fin.last k) then G a b else 0) x)
          fun q ↦ (y q : ℂ) :=
      funext fun y ↦ fderiv_replicaExpectation_single r G x y _
    refine (congrArg (fun F ↦ iteratedFDeriv ℝ k F s
      (fun l ↦ (Pi.single (v (Fin.castSucc l)) (1 : ℝ) : Sym2 V → ℝ))) hg).trans ?_
    rw [iteratedFDeriv_replicaExpectation_single r G (fun l ↦ v (Fin.castSucc l)),
      List.ofFn_succ' (fun l ↦ pairContraction
        (Matrix.of fun a b ↦ if s(r a, r b) = v l then G a b else 0)),
      List.prod_concat, Module.End.mul_apply]

/-- **The iterated heat equation inside a block**: for the weights restricted to the pairs inside
`B` and pairs `v l` inside `B`, the mixed derivative of `s ↦ ⟨x⟩_{C(s|_B)}` is
`⟨Δ_{v 0} ⋯ Δ_{v (k-1)} x⟩_{C(s|_B)}`. -/
theorem iteratedFDeriv_replicaExpectation_restrict_single (r : κ → V) (G : Matrix κ κ ℂ)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (B : Finset V) {k : ℕ} (v : Fin k → Sym2 V)
    (hv : ∀ l, v l ∈ B.sym2) (y : Sym2 V → ℝ) :
    iteratedFDeriv ℝ k (fun s : Sym2 V → ℝ ↦
        replicaExpectation r G x fun p ↦ if p ∈ B.sym2 then (s p : ℂ) else 0) y
        (fun l ↦ Pi.single (v l) 1) =
      replicaExpectation r G ((List.ofFn fun l ↦ pairContraction
        (Matrix.of fun a b ↦ if s(r a, r b) = v l then G a b else 0)).prod x)
        fun p ↦ if p ∈ B.sym2 then (y p : ℂ) else 0 := by
  have hofReal : ContDiff ℝ ∞ fun s : Sym2 V → ℝ ↦ fun q ↦ (s q : ℂ) :=
    contDiff_pi.2 fun q ↦ Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) q)
  let P : (Sym2 V → ℝ) →L[ℝ] (Sym2 V → ℝ) :=
    ContinuousLinearMap.pi fun p ↦ if p ∈ B.sym2 then ContinuousLinearMap.proj p else 0
  have hP : ∀ s p, P s p = if p ∈ B.sym2 then s p else 0 := fun s p ↦ by
    by_cases hp : p ∈ B.sym2
    · simp only [P, ContinuousLinearMap.pi_apply, hp, ↓reduceIte, ContinuousLinearMap.proj_apply]
    · simp only [P, ContinuousLinearMap.pi_apply, hp, ↓reduceIte, zero_apply]
  have hcoe : ∀ s : Sym2 V → ℝ, (fun p ↦ ((P s p : ℝ) : ℂ)) =
      fun p ↦ if p ∈ B.sym2 then (s p : ℂ) else 0 := fun s ↦ funext fun p ↦ by
    rw [hP]
    split_ifs <;> simp
  have hfun : (fun s : Sym2 V → ℝ ↦ replicaExpectation r G x
      fun p ↦ if p ∈ B.sym2 then (s p : ℂ) else 0) =
      (fun s : Sym2 V → ℝ ↦ replicaExpectation r G x fun q ↦ (s q : ℂ)) ∘ P := by
    funext s
    simp only [Function.comp_apply]
    rw [hcoe]
  have hPv : ∀ l, P (Pi.single (v l) 1) = Pi.single (v l) 1 := fun l ↦ by
    funext p
    rw [hP]
    by_cases hp : p ∈ B.sym2
    · simp [hp]
    · have hne : p ≠ v l := fun h ↦ hp (by rw [h]; exact hv l)
      simp [hp, hne]
  have hE : ContDiff ℝ ∞ fun s : Sym2 V → ℝ ↦ replicaExpectation r G x fun q ↦ (s q : ℂ) :=
    contDiff_replicaExpectation hofReal r G x
  rw [hfun, P.iteratedFDeriv_comp_right hE y (by exact_mod_cast le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [hPv]
  rw [iteratedFDeriv_replicaExpectation_single, hcoe]

/-- **The block term as an integral of contractions**: the block term `replicaTreeSum r G x e B`
is `∑_{T spanning tree of B} ∫_{[0,1]^T} ⟨∏_{l} Δ_{e_T l} x⟩_{C(s^T(h)|_B)} dh`, the product of the
second-order contractions along the edges of `T` in the order of the enumeration `e_T`, at the
forest interpolation point restricted to the pairs inside `B`. -/
theorem replicaTreeSum_eq_sum_setIntegral (r : κ → V) (G : Matrix κ κ ℂ)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ)
    (B : Finset V) :
    replicaTreeSum r G x e B = ∑ T ∈ treesOn B, ∫ h in Set.Icc (0 : T → ℝ) 1,
      replicaExpectation r G ((List.ofFn fun l ↦ pairContraction
        (Matrix.of fun a b ↦ if s(r a, r b) = (e T l : Sym2 V) then G a b else 0)).prod x)
        fun p ↦ if p ∈ B.sym2 then
          (forestInterpolation T (Function.updateFinset 0 T h) 0 p : ℂ) else 0 := by
  unfold replicaTreeSum
  refine sum_congr rfl fun T hT ↦ ?_
  congr 1
  funext h
  refine iteratedFDeriv_replicaExpectation_restrict_single r G x B (fun l ↦ (e T l : Sym2 V))
    (fun l ↦ ?_) _
  exact Finset.mem_sym2_iff.2 (mem_pairsIn.1 ((mem_forestsOn.1 (mem_treesOn.1 hT).1).1
    (e T l).2)).1

/-- **The second-order contraction at one mode** (a value of the definition): for one mode with
covariance `g`, `Δ_g (ψ̄ ψ) = -g`, where `ψ = (·, 0)`, `ψ̄ = (·, 1)`. -/
theorem pairContraction_unit_ι_mul_ι (g : ℂ) :
    pairContraction (Matrix.of fun _ _ : Unit ↦ g)
        (ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
          ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ)) = algebraMap ℂ _ (-g) := by
  rw [pairContraction_ι_mul, pairContraction_apply]
  simp [CliffordAlgebra.contractLeft_ι, Algebra.algebraMap_eq_smul_one]

end ExteriorAlgebra
