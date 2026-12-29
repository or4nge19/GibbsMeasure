/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution
public import GibbsMeasure.Model.ChamberDirac.TerminalLegRows

/-!
# The chain majorant of the differentiated legs in the frame of the substitution of generators

QED3.tex 31a47c5, prop:interacting-local-insertions (eq:interacting-leg-first, l.17494-17496)
and the legs of the activities (l.17452-17459, l.17610-17611: "a leg is a component row of `H_*`
or of `δ_{α,A} H_*`"). When the leg substitution is the substitution of the generators
`ψ_v ↦ ∑_k P k v Ψ_k`, `ψ̄_v ↦ ∑_k P̄ k v Ψ̄_k` (`ExteriorAlgebra.pairMap`) on the standard bases,
the coefficients of a differentiated leg are the entries of the differentiated matrices, and the
leg of a barred generator has no unbarred coefficient.

* `AbelianGauge.sum_norm_repr_legDeriv_le_of_pairMap`: the premise `hmaj` of
  `treeNorms_polymerInteraction_le_of_mixedSplit` in that frame, from the row majorants of the
  differentiated matrices, a REDUCTION.
-/

@[expose] public section

noncomputable section

open Function Finset Matrix ExteriorAlgebra

namespace AbelianGauge

/-- **The chain majorant of the differentiated legs in the frame of the substitution of
generators, a REDUCTION** (QED3.tex 31a47c5 prop:interacting-local-insertions,
eq:interacting-leg-first, l.17494-17496; l.17610-17611). PREMISES, named first: the leg
substitution is `F(u) = pairMap (P u) (P̄ u)` on the standard bases of `ι ×ₗ Fin 2` (the fine
generators `ψ`, `ψ̄`) and of `κ ×ₗ Fin 2` (the coarse ones); the entries of `P`, `P̄` have the
`t_c`-derivatives `P₁`, `P̄₁` at `t`; `g(t_{c'})` is the coefficientwise `t_c`-derivative of `F`
at `t` (the form at `t` of the premise `hF` of `treeNorms_polymerInteraction_le_of_mixedSplit`);
the columns of `P₁` and of `P̄₁` (the rows of the differentiated legs) summed over a coarse block
`y'` are at most `C_H ε_c ∑_k ∑_{z ∈ P_c⁺} E(w_k, z) E(z, y')` at the two positions `w_k` of the
fine index. CONCLUSION: for every fine generator `i`, the premise `hmaj` at the coarse site
`π'(k, a) = π_κ(k)` and the positions `pos(v, a) = pos_ι(v)`. -/
theorem sum_norm_repr_legDeriv_le_of_pairMap {C ι κ Z : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq C] [DecidableEq Z]
    (F : (C → ℂ) → (ι ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (ι ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)) (P Pb : (C → ℂ) → Matrix κ ι ℂ)
    (P₁ Pb₁ : Matrix κ ι ℂ) (πκ : κ → Z) (posι : ι → Fin 2 → Z) (Pc : Finset Z)
    (dY : Z → Z → ℝ) {γ CH εc : ℝ} {t : C → ℂ} (c c' : C)
    (hFP : ∀ u, F u = pairMap (P u) (Pb u))
    (hP : ∀ k v, HasDerivAt (fun z ↦ P (update t c z) k v) (P₁ k v) (t c))
    (hPb : ∀ k v, HasDerivAt (fun z ↦ Pb (update t c z) k v) (Pb₁ k v) (t c))
    (hg : ∀ i j, HasDerivAt (fun z ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (F (update t c z) (Pi.basisFun ℂ (ι ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (g (t c') (Pi.basisFun ℂ (ι ×ₗ Fin 2) i)) j) (t c))
    (hrow : ∀ v y', ∑ k ∈ univ.filter (fun k ↦ πκ k = y'), ‖P₁ k v‖ ≤
      CH * εc * ∑ k', ∑ z ∈ Pc, Real.exp (-(γ * dY (posι v k') z)) * Real.exp (-(γ * dY z y')))
    (hrowb : ∀ v y', ∑ k ∈ univ.filter (fun k ↦ πκ k = y'), ‖Pb₁ k v‖ ≤
      CH * εc * ∑ k', ∑ z ∈ Pc, Real.exp (-(γ * dY (posι v k') z)) * Real.exp (-(γ * dY z y')))
    (i : ι ×ₗ Fin 2) (y' : Z) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ πκ (ofLex j).1 = y'),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (g (t c') (Pi.basisFun ℂ (ι ×ₗ Fin 2) i)) j‖ ≤
      CH * εc * ∑ k, ∑ z ∈ Pc,
        Real.exp (-(γ * dY (posι (ofLex i).1 k) z)) * Real.exp (-(γ * dY z y')) := by
  classical
  have hent : ∀ (A B : Matrix κ ι ℂ) (v : ι) (k : κ),
      pairMap A B (Pi.single (toLex (v, 0)) 1) (toLex (k, 0)) = A k v ∧
      pairMap A B (Pi.single (toLex (v, 1)) 1) (toLex (k, 1)) = B k v ∧
      pairMap A B (Pi.single (toLex (v, 0)) 1) (toLex (k, 1)) = 0 ∧
      pairMap A B (Pi.single (toLex (v, 1)) 1) (toLex (k, 0)) = 0 := fun A B v k ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pairMap, blockDiagonal_apply]
  have hb : ∀ (u : C → ℂ) (w : ι ×ₗ Fin 2) (j : κ ×ₗ Fin 2),
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (F u (Pi.basisFun ℂ (ι ×ₗ Fin 2) w)) j =
        pairMap (P u) (Pb u) (Pi.single w 1) j := fun u w j ↦ by
    rw [Pi.basisFun_repr, Pi.basisFun_apply, hFP]
  have hcoef : ∀ (w : ι ×ₗ Fin 2) (j : κ ×ₗ Fin 2) (f : (C → ℂ) → ℂ) (x : ℂ),
      (∀ u, pairMap (P u) (Pb u) (Pi.single w 1) j = f u) →
      HasDerivAt (fun z ↦ f (update t c z)) x (t c) →
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (g (t c') (Pi.basisFun ℂ (ι ×ₗ Fin 2) w)) j = x := by
    intro w j f x hf hx
    have h := hg w j
    simp only [hb, hf] at h
    exact h.unique hx
  have hsplit : ∀ f : κ ×ₗ Fin 2 → ℝ,
      ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ πκ (ofLex j).1 = y'), f j =
        ∑ k ∈ univ.filter (fun k ↦ πκ k = y'), (f (toLex (k, 0)) + f (toLex (k, 1))) := by
    intro f
    rw [sum_filter, sum_filter, ← Equiv.sum_comp toLex, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    by_cases h : πκ k = y' <;> simp [h]
  obtain ⟨⟨v, a⟩, rfl⟩ := toLex.surjective i
  rw [hsplit]
  revert a
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h0 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g (t c') (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 0)))) (toLex (k, 0)) = P₁ k v :=
      fun k ↦ hcoef _ _ (fun u ↦ P u k v) _ (fun u ↦ (hent _ _ v k).1) (hP k v)
    have h1 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g (t c') (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 0)))) (toLex (k, 1)) = 0 :=
      fun k ↦ hcoef _ _ (fun _ ↦ 0) _ (fun u ↦ (hent _ _ v k).2.2.1) (hasDerivAt_const _ _)
    simp only [h0, h1, norm_zero, add_zero, ofLex_toLex]
    exact hrow v y'
  · have h0 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g (t c') (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 1)))) (toLex (k, 1)) = Pb₁ k v :=
      fun k ↦ hcoef _ _ (fun u ↦ Pb u k v) _ (fun u ↦ (hent _ _ v k).2.1) (hPb k v)
    have h1 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g (t c') (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 1)))) (toLex (k, 0)) = 0 :=
      fun k ↦ hcoef _ _ (fun _ ↦ 0) _ (fun u ↦ (hent _ _ v k).2.2.2) (hasDerivAt_const _ _)
    simp only [h0, h1, norm_zero, zero_add, ofLex_toLex]
    exact hrowb v y'

end AbelianGauge
