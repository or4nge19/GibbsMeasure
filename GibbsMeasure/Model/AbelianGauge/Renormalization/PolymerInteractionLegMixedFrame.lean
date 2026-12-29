/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionLegFrame
public import GibbsMeasure.Model.ChamberDirac.TerminalLegMixedRows

/-!
# The mixed differentiated legs in the frame of the substitution of generators

QED3.tex 31a47c5, prop:interacting-local-insertions, eq:interacting-leg-mixed (l.17498-17503,
"the same separation hypothesis", l.17505, for barred and unbarred legs, l.17506) and the legs
of the activities (l.17452-17459, l.17610-17611). When the leg substitution is
`ψ_v ↦ ∑_k P k v Ψ_k`, `ψ̄_v ↦ ∑_k P̄ k v Ψ̄_k` (`ExteriorAlgebra.pairMap`) on the standard bases,
the coefficients of the mixed derivative `∂_{c'} ∂_c` of the substitution are the mixed
derivatives of the entries of `P` and `P̄`, and a barred generator has no unbarred coefficient.

* `AbelianGauge.sum_norm_repr_legMixedDeriv_le_of_pairMap`: the premise `hmajM` of
  `treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` in that frame, from row
  majorants of the mixed derivatives of the matrices, a REDUCTION.
* `AbelianGauge.sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps`: the same at the evaluated
  legs `P = ev(H, δ_U)` of the terminal field maps of an unbarred and a barred datum, with the
  row bounds `ChamberDirac.sum_norm_fromRows_terminalLegMixedDeriv_apply_le`, a REDUCTION.

## Old forms

Statements whose premises are jointly unsatisfiable at the stop (FINDING 1, ruling 446; FINDING 2,
ruling 451; final twins named after ruling 472), each with the twin to use:

* `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps`:
  `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd`.
* `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs`:
  `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd`.
-/

@[expose] public section

noncomputable section

open Filter Function Finset Matrix ExteriorAlgebra AffineSignedPerm ChamberDirac Topology

namespace AbelianGauge

/-- **The mixed chain majorant of the legs in the frame of the substitution of generators, a
REDUCTION** (QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-leg-mixed,
l.17498-17503; l.17610-17611). PREMISES, named first: the leg substitution is
`F(u) = pairMap (P u) (P̄ u)` on the standard bases of `ι ×ₗ Fin 2` and `κ ×ₗ Fin 2`; for `w` near
`t_{c'}`, the entries of `P`, `P̄` at `t[c' ↦ w][c ↦ z]` have the `z`-derivatives `P₁ w`, `P̄₁ w`
at `z = t_c`, and those have the `w`-derivatives `P₂`, `P̄₂` at `t_{c'}`; for `w` near `t_{c'}`,
`g w` is the coefficientwise `t_c`-derivative of `F` at `t[c' ↦ w]` and `G` is the coefficientwise
`t_{c'}`-derivative of `g` (the premises `hF` and `hG'` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport`); the columns of `P₂` and `P̄₂`
summed over a coarse block `y'` are at most `B v y'` for the fine index `v`. CONCLUSION: for every
fine generator `i`, the coefficients of `G (e_i)` summed over the coarse block `y'` are at most
`B v y'`, `v` the fine index of `i`; at `B` the right side of eq:interacting-leg-mixed this is the
premise `hmajM`. -/
theorem sum_norm_repr_legMixedDeriv_le_of_pairMap {C ι κ Z : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq C] [DecidableEq Z]
    (F : (C → ℂ) → (ι ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (ι ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (G : (ι ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)) (P Pb : (C → ℂ) → Matrix κ ι ℂ)
    (P₁ Pb₁ : ℂ → Matrix κ ι ℂ) (P₂ Pb₂ : Matrix κ ι ℂ) (πκ : κ → Z) (B : ι → Z → ℝ)
    {t : C → ℂ} (c c' : C)
    (hFP : ∀ u, F u = pairMap (P u) (Pb u))
    (hP : ∀ᶠ w in 𝓝 (t c'), ∀ k v,
      HasDerivAt (fun z ↦ P (update (update t c' w) c z) k v) (P₁ w k v) (t c))
    (hPb : ∀ᶠ w in 𝓝 (t c'), ∀ k v,
      HasDerivAt (fun z ↦ Pb (update (update t c' w) c z) k v) (Pb₁ w k v) (t c))
    (hP₂ : ∀ k v, HasDerivAt (fun w ↦ P₁ w k v) (P₂ k v) (t c'))
    (hPb₂ : ∀ k v, HasDerivAt (fun w ↦ Pb₁ w k v) (Pb₂ k v) (t c'))
    (hg : ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (F (update (update t c' w) c z) (Pi.basisFun ℂ (ι ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (g w (Pi.basisFun ℂ (ι ×ₗ Fin 2) i)) j) (t c))
    (hG : ∀ i j, HasDerivAt (fun w ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g w (Pi.basisFun ℂ (ι ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (G (Pi.basisFun ℂ (ι ×ₗ Fin 2) i)) j) (t c'))
    (hrow : ∀ v y', ∑ k ∈ univ.filter (fun k ↦ πκ k = y'), ‖P₂ k v‖ ≤ B v y')
    (hrowb : ∀ v y', ∑ k ∈ univ.filter (fun k ↦ πκ k = y'), ‖Pb₂ k v‖ ≤ B v y')
    (i : ι ×ₗ Fin 2) (y' : Z) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ πκ (ofLex j).1 = y'),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (G (Pi.basisFun ℂ (ι ×ₗ Fin 2) i)) j‖ ≤
      B (ofLex i).1 y' := by
  classical
  have hent : ∀ (A A' : Matrix κ ι ℂ) (v : ι) (k : κ),
      pairMap A A' (Pi.single (toLex (v, 0)) 1) (toLex (k, 0)) = A k v ∧
      pairMap A A' (Pi.single (toLex (v, 1)) 1) (toLex (k, 1)) = A' k v ∧
      pairMap A A' (Pi.single (toLex (v, 0)) 1) (toLex (k, 1)) = 0 ∧
      pairMap A A' (Pi.single (toLex (v, 1)) 1) (toLex (k, 0)) = 0 := fun A A' v k ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pairMap, blockDiagonal_apply]
  have hb : ∀ (u : C → ℂ) (w : ι ×ₗ Fin 2) (j : κ ×ₗ Fin 2),
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (F u (Pi.basisFun ℂ (ι ×ₗ Fin 2) w)) j =
        pairMap (P u) (Pb u) (Pi.single w 1) j := fun u w j ↦ by
    rw [Pi.basisFun_repr, Pi.basisFun_apply, hFP]
  have hcoef₁ : ∀ (w₀ : ι ×ₗ Fin 2) (j : κ ×ₗ Fin 2) (f : (C → ℂ) → ℂ) (f₁ : ℂ → ℂ),
      (∀ u, pairMap (P u) (Pb u) (Pi.single w₀ 1) j = f u) →
      (∀ᶠ w in 𝓝 (t c'), HasDerivAt (fun z ↦ f (update (update t c' w) c z)) (f₁ w) (t c)) →
      (fun w ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (g w (Pi.basisFun ℂ (ι ×ₗ Fin 2) w₀)) j)
        =ᶠ[𝓝 (t c')] f₁ := by
    intro w₀ j f f₁ hf hx
    filter_upwards [hg, hx] with w hw hxw
    have h := hw w₀ j
    simp only [hb, hf] at h
    exact h.unique hxw
  have hcoef₂ : ∀ (w₀ : ι ×ₗ Fin 2) (j : κ ×ₗ Fin 2) (f₁ : ℂ → ℂ) (x : ℂ),
      (fun w ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (g w (Pi.basisFun ℂ (ι ×ₗ Fin 2) w₀)) j)
        =ᶠ[𝓝 (t c')] f₁ → HasDerivAt f₁ x (t c') →
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (G (Pi.basisFun ℂ (ι ×ₗ Fin 2) w₀)) j = x := by
    intro w₀ j f₁ x hf hx
    exact (hG w₀ j).unique (hx.congr_of_eventuallyEq hf)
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
        (G (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 0)))) (toLex (k, 0)) = P₂ k v :=
      fun k ↦ hcoef₂ _ _ _ _ (hcoef₁ _ _ (fun u ↦ P u k v) (fun w ↦ P₁ w k v)
        (fun u ↦ (hent _ _ v k).1) (hP.mono fun w hw ↦ hw k v)) (hP₂ k v)
    have h1 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 0)))) (toLex (k, 1)) = 0 :=
      fun k ↦ hcoef₂ _ _ _ _ (hcoef₁ _ _ (fun _ ↦ 0) (fun _ ↦ 0)
        (fun u ↦ (hent _ _ v k).2.2.1) (Eventually.of_forall fun _ ↦ hasDerivAt_const _ _))
        (hasDerivAt_const _ _)
    simp only [h0, h1, norm_zero, add_zero, ofLex_toLex]
    exact hrow v y'
  · have h0 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 1)))) (toLex (k, 1)) = Pb₂ k v :=
      fun k ↦ hcoef₂ _ _ _ _ (hcoef₁ _ _ (fun u ↦ Pb u k v) (fun w ↦ Pb₁ w k v)
        (fun u ↦ (hent _ _ v k).2.1) (hPb.mono fun w hw ↦ hw k v)) (hPb₂ k v)
    have h1 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 1)))) (toLex (k, 0)) = 0 :=
      fun k ↦ hcoef₂ _ _ _ _ (hcoef₁ _ _ (fun _ ↦ 0) (fun _ ↦ 0)
        (fun u ↦ (hent _ _ v k).2.2.2) (Eventually.of_forall fun _ ↦ hasDerivAt_const _ _))
        (hasDerivAt_const _ _)
    simp only [h0, h1, norm_zero, zero_add, ofLex_toLex]
    exact hrowb v y'

variable {V s κ Q : Type*} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s] [Fintype κ]
  [Fintype Q]

/-- **The mixed chain majorant of the legs at the terminal field maps, a REDUCTION, with `δ_U S` on
the short pairs, the second point of a short pair through its block distance** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-leg-mixed, l.17498-17503, with the separation
hypothesis, l.17505, for barred and unbarred legs, l.17506; the legs l.17452-17459; proof
l.17574-17590, l.17610-17618). WEAKER THAN THE PRINT: for a spinor row and a short pair the two
positions are one block, so the sum over `k` is twice the print's sum over `pos(u)`; the first and
the mixed entry derivatives of the evaluated legs are PREMISES. PREMISES, named first: the leg
substitution `F(u) = pairMap (ev(H(u), δ_{U(u)})) (ev(H̄(u), δ_{Ū(u)}))` on the standard bases, `H`,
`H̄` the terminal field maps of an unbarred and a barred datum at the same penalty `b`; for `w` near
`t_{c'}` the entries of both evaluated legs at `t[c' ↦ w][c ↦ z]` have the `z`-derivatives `L₁ w`,
`L̄₁ w` at `t_c`, and those have the `w`-derivatives at `t_{c'}` the transposed mixed legs
`(fromRows ∂_B ∂_{B'} H (mixed Hölder leg))ᵀ` of
`ChamberDirac.sum_norm_fromRows_terminalLegMixedDeriv_apply_le_shortPairs_nearSnd` in the letters
`S, F_B, F_{B'}, H, ∂_B Q', ∂_{B'} Q', U, ∂_B U, ∂_{B'} U` (and the barred ones); `g`, `G` as in
`sum_norm_repr_legMixedDeriv_le_of_pairMap`; for each datum the premises of
`ChamberDirac.sum_norm_fromRows_terminalLegMixedDeriv_apply_le_shortPairs_nearSnd` (shared pair
geometry and positions). CONCLUSION, with `C_H = 203 M C²`: for every generator `i`, the premise
`hmajM` of `treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at `ε_c = ε`,
`ε_{c'} = ε'`, `P_c⁺ = Pc`, `P_{c'}⁺ = Pc'`, at the coarse site `π'(k, a) = π'(k)` and the positions
`pos(v, a) = pos(v)`. The premise on `δ_U S` is read on the short pairs only (the pair bounds of
eq:interacting-terminal-input concern `d_X < 1`, QED3.tex 31a47c5 l.17413): the row of each short
pair, summed over the fine sites of a unit block `y'`, decays from the block of its first point;
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps` takes the block majorant over all pairs and is
its corollary. The second point of a short pair is read through the distance of the blocks only:
`d(w, w') ≤ 1` for the blocks `w`, `w'` of its two points (the short pairs at the sup distance
include pairs across diagonally adjacent blocks, which are not neighbours of the six-neighbour
relation of the insertion); `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs` takes
the second block equal to the first or a neighbour and is its corollary. -/
theorem sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd {C Y : Type*}
    [DecidableEq C] [Fintype Y] [DecidableEq Y]
    (F : (C → ℂ) → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (G : (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (R Rb : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (A Ab : (C → ℂ) → Matrix κ (V × s) ℂ)
    (A' A'b : (C → ℂ) → Matrix (V × s) κ ℂ) (Uf Ubf : (C → ℂ) → Q → ℂ)
    (L₁ Lb₁ : ℂ → Matrix κ ((V × s) ⊕ (Q × s)) ℂ)
    (S FB FB' Sb FBb FBb' : Matrix (V × s) (V × s) ℂ)
    (H Q'B Q'B' Hb Q'Bb Q'Bb' : Matrix (V × s) κ ℂ) (U UB UB' Ub UBb UBb' : Q → ℂ)
    (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) (lg : Q → Prop) (D : Q → ℝ) (dY : Y → Y → ℝ)
    (pos : (V × s) ⊕ (Q × s) → Fin 2 → Y) {t : C → ℂ} (c c' : C) {γ ε ε' CF b M : ℝ}
    {nbr : Y → Y → Prop} [DecidableRel nbr] {P P' Pc Pc' : Finset Y}
    (hFP : ∀ u, F u = pairMap
      (evalMatrix (terminalFieldMaps (R u) (A u) (A' u) b)
        (holderQuotient (s := s) fst snd D (Uf u)))
      (evalMatrix (terminalFieldMaps (Rb u) (Ab u) (A'b u) b)
        (holderQuotient (s := s) fst snd D (Ubf u))))
    (hL : ∀ᶠ w in 𝓝 (t c'), ∀ k v, HasDerivAt (fun z ↦ evalMatrix
        (terminalFieldMaps (R (update (update t c' w) c z)) (A (update (update t c' w) c z))
          (A' (update (update t c' w) c z)) b)
        (holderQuotient (s := s) fst snd D (Uf (update (update t c' w) c z))) k v)
      (L₁ w k v) (t c))
    (hLb : ∀ᶠ w in 𝓝 (t c'), ∀ k v, HasDerivAt (fun z ↦ evalMatrix
        (terminalFieldMaps (Rb (update (update t c' w) c z)) (Ab (update (update t c' w) c z))
          (A'b (update (update t c' w) c z)) b)
        (holderQuotient (s := s) fst snd D (Ubf (update (update t c' w) c z))) k v)
      (Lb₁ w k v) (t c))
    (hL₂ : ∀ k v, HasDerivAt (fun w ↦ L₁ w k v)
      ((fromRows (S * FB * S * FB' * H + S * FB' * S * FB * H - (b : ℂ) • (S * FB * S * Q'B') -
          (b : ℂ) • (S * FB' * S * Q'B))
        ((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
          (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
          holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
            (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))))ᵀ k v) (t c'))
    (hLb₂ : ∀ k v, HasDerivAt (fun w ↦ Lb₁ w k v)
      ((fromRows (Sb * FBb * Sb * FBb' * Hb + Sb * FBb' * Sb * FBb * Hb -
          (b : ℂ) • (Sb * FBb * Sb * Q'Bb') - (b : ℂ) • (Sb * FBb' * Sb * Q'Bb))
        ((holderQuotient (s := s) fst snd D UBb - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            (-(Sb * FBb' * Hb) + (b : ℂ) • (Sb * Q'Bb')) +
          (holderQuotient (s := s) fst snd D UBb' -
              holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            (-(Sb * FBb * Hb) + (b : ℂ) • (Sb * Q'Bb)) +
          holderQuotient (s := s) fst snd D Ub * (Sb * FBb * Sb * FBb' * Hb +
            Sb * FBb' * Sb * FBb * Hb - (b : ℂ) • (Sb * FBb * Sb * Q'Bb') -
              (b : ℂ) • (Sb * FBb' * Sb * Q'Bb))))ᵀ k v) (t c'))
    (hg : ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (F (update (update t c' w) c z) (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g w (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j) (t c))
    (hG : ∀ i j, HasDerivAt (fun w ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g w (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j) (t c'))
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1)
    (hP : P ⊆ Pc) (hP' : P' ⊆ Pc') (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hC : 1 ≤ CF) (hM : 1 ≤ M)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → dY (πV (fst q)) (πV (snd q)) ≤ 1)
    (hDl : ∀ q, lg q → 1 ≤ D q) (hpos₁ : ∀ a k, pos (Sum.inl a) k = πV a.1)
    (hposs : ∀ r, ¬ lg r.1 → ∀ k, pos (Sum.inr r) k = πV (fst r.1))
    (hposl : ∀ r, lg r.1 → pos (Sum.inr r) 0 = πV (fst r.1) ∧ pos (Sum.inr r) 1 = πV (snd r.1))
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hδS : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D U * S) r e‖ ≤ CF * Real.exp (-(γ * dY (πV (fst r.1)) y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFB' : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB' z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'B' : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B' z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0))
    (hUBs : ∀ q, ¬ lg q → ‖UB q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pc then 1 else 0))
    (hUB's : ∀ q, ¬ lg q → ‖UB' q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pc' then 1 else 0))
    (hUl : ∀ q, lg q → ‖U q‖ ≤ 4 / 3)
    (hUBl : ∀ q, lg q → ‖UB q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pc then 1 else 0))
    (hUB'l : ∀ q, lg q → ‖UB' q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0))
    (hSb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) Sb y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hδSb : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D Ub * Sb) r e‖ ≤
        CF * Real.exp (-(γ * dY (πV (fst r.1)) y')))
    (hHb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' Hb y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hFBb : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FBb z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFBb' : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FBb' z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQ'Bb : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'Bb z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'Bb' : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'Bb' z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0))
    (hUBbs : ∀ q, ¬ lg q → ‖UBb q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pc then 1 else 0))
    (hUBb's : ∀ q, ¬ lg q → ‖UBb' q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pc' then 1 else 0))
    (hUbl : ∀ q, lg q → ‖Ub q‖ ≤ 4 / 3)
    (hUBbl : ∀ q, lg q → ‖UBb q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pc then 1 else 0))
    (hUBb'l : ∀ q, lg q → ‖UBb' q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0))
    (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Y) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
      (203 * M * CF ^ 2) ^ 2 * ε * ε' * ∑ k, ∑ z ∈ Pc, ∑ z' ∈ Pc',
        (Real.exp (-(γ * dY (pos (ofLex i).1 k) z)) * Real.exp (-(γ * dY z z')) *
            Real.exp (-(γ * dY z' y')) +
          Real.exp (-(γ * dY (pos (ofLex i).1 k) z')) * Real.exp (-(γ * dY z' z)) *
            Real.exp (-(γ * dY z y'))) := by
  have hrow := fun v y' ↦ sum_norm_fromRows_terminalLegMixedDeriv_apply_le_shortPairs_nearSnd πV π'
    fst snd
    lg dY hd0 hdYtri hγ hγ1 hnbr hnbrd hP hP' hε hε' hC hM hb0 hb1 hS hδS hH hFB hFB' hQ'B hQ'B' hDs
    hsnd hUBs hUB's hDl hUl hUBl hUB'l pos hpos₁ hposs hposl v y'
  have hrowb := fun v y' ↦ sum_norm_fromRows_terminalLegMixedDeriv_apply_le_shortPairs_nearSnd πV
    π' fst snd lg dY
    hd0 hdYtri hγ hγ1 hnbr hnbrd hP hP' hε hε' hC hM hb0 hb1 hSb hδSb hHb hFBb hFBb' hQ'Bb hQ'Bb'
    hDs hsnd hUBbs hUBb's hDl hUbl hUBbl hUBb'l pos hpos₁ hposs hposl v y'
  exact sum_norm_repr_legMixedDeriv_le_of_pairMap F g G
    (fun u ↦ evalMatrix (terminalFieldMaps (R u) (A u) (A' u) b)
      (holderQuotient (s := s) fst snd D (Uf u)))
    (fun u ↦ evalMatrix (terminalFieldMaps (Rb u) (Ab u) (A'b u) b)
      (holderQuotient (s := s) fst snd D (Ubf u)))
    L₁ Lb₁ _ _ π' (fun v y' ↦ (203 * M * CF ^ 2) ^ 2 * ε * ε' * ∑ k, ∑ z ∈ Pc, ∑ z' ∈ Pc',
        (Real.exp (-(γ * dY (pos v k) z)) * Real.exp (-(γ * dY z z')) *
            Real.exp (-(γ * dY z' y')) +
          Real.exp (-(γ * dY (pos v k) z')) * Real.exp (-(γ * dY z' z)) *
            Real.exp (-(γ * dY z y'))))
    c c' hFP hL hLb hL₂ hLb₂ hg hG
    (fun v y' ↦ by simpa only [transpose_apply] using hrow v y')
    (fun v y' ↦ by simpa only [transpose_apply] using hrowb v y') i y'

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 2, ruling 451): use
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd`.
**The mixed chain majorant of the legs at the terminal field maps, a REDUCTION, with `δ_U S` on
the short pairs** (QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-leg-mixed,
l.17498-17503, with the separation hypothesis, l.17505, for barred and unbarred legs, l.17506; the
legs l.17452-17459; proof l.17574-17590, l.17610-17618). WEAKER THAN THE PRINT: for a spinor row and
a short pair the two positions are one block, so the sum over `k` is twice the print's sum over
`pos(u)`; the first and the mixed entry derivatives of the evaluated legs are PREMISES. PREMISES,
named first: the leg substitution `F(u) = pairMap (ev(H(u), δ_{U(u)})) (ev(H̄(u), δ_{Ū(u)}))` on the
standard bases, `H`, `H̄` the terminal field maps of an unbarred and a barred datum at the same
penalty `b`; for `w` near `t_{c'}` the entries of both evaluated legs at `t[c' ↦ w][c ↦ z]` have the
`z`-derivatives `L₁ w`, `L̄₁ w` at `t_c`, and those have the `w`-derivatives at `t_{c'}` the
transposed mixed legs `(fromRows ∂_B ∂_{B'} H (mixed Hölder leg))ᵀ` of
`ChamberDirac.sum_norm_fromRows_terminalLegMixedDeriv_apply_le_shortPairs` in the letters
`S, F_B, F_{B'}, H, ∂_B Q', ∂_{B'} Q', U, ∂_B U, ∂_{B'} U` (and the barred ones); `g`, `G` as in
`sum_norm_repr_legMixedDeriv_le_of_pairMap`; for each datum the premises of
`ChamberDirac.sum_norm_fromRows_terminalLegMixedDeriv_apply_le_shortPairs` (shared pair geometry and
positions). CONCLUSION, with `C_H = 203 M C²`: for every generator `i`, the premise `hmajM` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at `ε_c = ε`, `ε_{c'} = ε'`,
`P_c⁺ = Pc`, `P_{c'}⁺ = Pc'`, at the coarse site `π'(k, a) = π'(k)` and the positions
`pos(v, a) = pos(v)`. The premise on `δ_U S` is read on the short pairs only (the pair bounds of
eq:interacting-terminal-input concern `d_X < 1`, QED3.tex 31a47c5 l.17413): the row of each short
pair, summed over the fine sites of a unit block `y'`, decays from the block of its first point;
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps` takes the block majorant over all pairs and is
its corollary. A corollary of
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd`, which reads the second
point of a short pair through its block distance only. -/
theorem sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs {C Y : Type*} [DecidableEq C]
    [Fintype Y] [DecidableEq Y]
    (F : (C → ℂ) → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (G : (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (R Rb : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (A Ab : (C → ℂ) → Matrix κ (V × s) ℂ)
    (A' A'b : (C → ℂ) → Matrix (V × s) κ ℂ) (Uf Ubf : (C → ℂ) → Q → ℂ)
    (L₁ Lb₁ : ℂ → Matrix κ ((V × s) ⊕ (Q × s)) ℂ)
    (S FB FB' Sb FBb FBb' : Matrix (V × s) (V × s) ℂ)
    (H Q'B Q'B' Hb Q'Bb Q'Bb' : Matrix (V × s) κ ℂ) (U UB UB' Ub UBb UBb' : Q → ℂ)
    (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) (lg : Q → Prop) (D : Q → ℝ) (dY : Y → Y → ℝ)
    (pos : (V × s) ⊕ (Q × s) → Fin 2 → Y) {t : C → ℂ} (c c' : C) {γ ε ε' CF b M : ℝ}
    {nbr : Y → Y → Prop} [DecidableRel nbr] {P P' Pc Pc' : Finset Y}
    (hFP : ∀ u, F u = pairMap
      (evalMatrix (terminalFieldMaps (R u) (A u) (A' u) b)
        (holderQuotient (s := s) fst snd D (Uf u)))
      (evalMatrix (terminalFieldMaps (Rb u) (Ab u) (A'b u) b)
        (holderQuotient (s := s) fst snd D (Ubf u))))
    (hL : ∀ᶠ w in 𝓝 (t c'), ∀ k v, HasDerivAt (fun z ↦ evalMatrix
        (terminalFieldMaps (R (update (update t c' w) c z)) (A (update (update t c' w) c z))
          (A' (update (update t c' w) c z)) b)
        (holderQuotient (s := s) fst snd D (Uf (update (update t c' w) c z))) k v)
      (L₁ w k v) (t c))
    (hLb : ∀ᶠ w in 𝓝 (t c'), ∀ k v, HasDerivAt (fun z ↦ evalMatrix
        (terminalFieldMaps (Rb (update (update t c' w) c z)) (Ab (update (update t c' w) c z))
          (A'b (update (update t c' w) c z)) b)
        (holderQuotient (s := s) fst snd D (Ubf (update (update t c' w) c z))) k v)
      (Lb₁ w k v) (t c))
    (hL₂ : ∀ k v, HasDerivAt (fun w ↦ L₁ w k v)
      ((fromRows (S * FB * S * FB' * H + S * FB' * S * FB * H - (b : ℂ) • (S * FB * S * Q'B') -
          (b : ℂ) • (S * FB' * S * Q'B))
        ((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
          (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
          holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
            (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))))ᵀ k v) (t c'))
    (hLb₂ : ∀ k v, HasDerivAt (fun w ↦ Lb₁ w k v)
      ((fromRows (Sb * FBb * Sb * FBb' * Hb + Sb * FBb' * Sb * FBb * Hb -
          (b : ℂ) • (Sb * FBb * Sb * Q'Bb') - (b : ℂ) • (Sb * FBb' * Sb * Q'Bb))
        ((holderQuotient (s := s) fst snd D UBb - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            (-(Sb * FBb' * Hb) + (b : ℂ) • (Sb * Q'Bb')) +
          (holderQuotient (s := s) fst snd D UBb' -
              holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            (-(Sb * FBb * Hb) + (b : ℂ) • (Sb * Q'Bb)) +
          holderQuotient (s := s) fst snd D Ub * (Sb * FBb * Sb * FBb' * Hb +
            Sb * FBb' * Sb * FBb * Hb - (b : ℂ) • (Sb * FBb * Sb * Q'Bb') -
              (b : ℂ) • (Sb * FBb' * Sb * Q'Bb))))ᵀ k v) (t c'))
    (hg : ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (F (update (update t c' w) c z) (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g w (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j) (t c))
    (hG : ∀ i j, HasDerivAt (fun w ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g w (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j) (t c'))
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1)
    (hP : P ⊆ Pc) (hP' : P' ⊆ Pc') (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hC : 1 ≤ CF) (hM : 1 ≤ M)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hpos₁ : ∀ a k, pos (Sum.inl a) k = πV a.1)
    (hposs : ∀ r, ¬ lg r.1 → ∀ k, pos (Sum.inr r) k = πV (fst r.1))
    (hposl : ∀ r, lg r.1 → pos (Sum.inr r) 0 = πV (fst r.1) ∧ pos (Sum.inr r) 1 = πV (snd r.1))
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hδS : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D U * S) r e‖ ≤ CF * Real.exp (-(γ * dY (πV (fst r.1)) y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFB' : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB' z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'B' : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B' z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0))
    (hUBs : ∀ q, ¬ lg q → ‖UB q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pc then 1 else 0))
    (hUB's : ∀ q, ¬ lg q → ‖UB' q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pc' then 1 else 0))
    (hUl : ∀ q, lg q → ‖U q‖ ≤ 4 / 3)
    (hUBl : ∀ q, lg q → ‖UB q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pc then 1 else 0))
    (hUB'l : ∀ q, lg q → ‖UB' q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0))
    (hSb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) Sb y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hδSb : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D Ub * Sb) r e‖ ≤
        CF * Real.exp (-(γ * dY (πV (fst r.1)) y')))
    (hHb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' Hb y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hFBb : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FBb z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFBb' : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FBb' z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQ'Bb : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'Bb z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'Bb' : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'Bb' z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0))
    (hUBbs : ∀ q, ¬ lg q → ‖UBb q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pc then 1 else 0))
    (hUBb's : ∀ q, ¬ lg q → ‖UBb' q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pc' then 1 else 0))
    (hUbl : ∀ q, lg q → ‖Ub q‖ ≤ 4 / 3)
    (hUBbl : ∀ q, lg q → ‖UBb q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pc then 1 else 0))
    (hUBb'l : ∀ q, lg q → ‖UBb' q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0))
    (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Y) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
      (203 * M * CF ^ 2) ^ 2 * ε * ε' * ∑ k, ∑ z ∈ Pc, ∑ z' ∈ Pc',
        (Real.exp (-(γ * dY (pos (ofLex i).1 k) z)) * Real.exp (-(γ * dY z z')) *
            Real.exp (-(γ * dY z' y')) +
          Real.exp (-(γ * dY (pos (ofLex i).1 k) z')) * Real.exp (-(γ * dY z' z)) *
            Real.exp (-(γ * dY z y'))) := by
  have hsnd' : ∀ q, ¬ lg q → dY (πV (fst q)) (πV (snd q)) ≤ 1 := fun q hq ↦ by
    rcases hsnd q hq with h | h
    · rw [h, hd0]
      exact zero_le_one
    · exact hnbrd _ _ h
  exact sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd F g G R Rb A Ab A'
    A'b Uf Ubf L₁ Lb₁ S FB FB' Sb FBb FBb' H Q'B Q'B' Hb Q'Bb Q'Bb' U UB UB' Ub UBb UBb' πV π' fst
    snd lg D dY pos c c' hFP hL hLb hL₂ hLb₂ hg hG hd0 hdYtri hγ hγ1 hnbr hnbrd hP hP' hε hε' hC hM
    hb0 hb1 hDs hsnd' hDl hpos₁ hposs hposl hS hδS hH hFB hFB' hQ'B hQ'B' hUBs hUB's hUl hUBl hUB'l
    hSb hδSb hHb hFBb hFBb' hQ'Bb hQ'Bb' hUBbs hUBb's hUbl hUBbl hUBb'l i y'

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 1, ruling 446): use
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd`
(the satisfiable twin; `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs`
is itself FINDING-2-marked, ruling 472).
**The mixed chain majorant of the legs at the terminal field maps, a REDUCTION** (QED3.tex
31a47c5 prop:interacting-local-insertions, eq:interacting-leg-mixed, l.17498-17503, with the
separation hypothesis, l.17505, for barred and unbarred legs, l.17506; the legs l.17452-17459;
proof l.17574-17590, l.17610-17618). WEAKER THAN THE PRINT: for a spinor row and a short pair the
two positions are one block, so the sum over `k` is twice the print's sum over `pos(u)`; the
first and the mixed entry derivatives of the evaluated legs are PREMISES. PREMISES, named first:
the leg substitution `F(u) = pairMap (ev(H(u), δ_{U(u)})) (ev(H̄(u), δ_{Ū(u)}))` on the standard
bases, `H`, `H̄` the terminal field maps of an unbarred and a barred datum at the same penalty
`b`; for `w` near `t_{c'}` the entries of both evaluated legs at `t[c' ↦ w][c ↦ z]` have the
`z`-derivatives `L₁ w`, `L̄₁ w` at `t_c`, and those have the `w`-derivatives at `t_{c'}` the
transposed mixed legs `(fromRows ∂_B ∂_{B'} H (mixed Hölder leg))ᵀ` of
`ChamberDirac.sum_norm_fromRows_terminalLegMixedDeriv_apply_le` in the letters
`S, F_B, F_{B'}, H, ∂_B Q', ∂_{B'} Q', U, ∂_B U, ∂_{B'} U` (and the barred ones); `g`, `G` as in
`sum_norm_repr_legMixedDeriv_le_of_pairMap`; for each datum the premises of
`ChamberDirac.sum_norm_fromRows_terminalLegMixedDeriv_apply_le` (shared pair geometry and
positions). CONCLUSION, with `C_H = 203 M C²`: for every generator `i`, the premise `hmajM` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at `ε_c = ε`, `ε_{c'} = ε'`,
`P_c⁺ = Pc`, `P_{c'}⁺ = Pc'`, at the coarse site `π'(k, a) = π'(k)` and the positions
`pos(v, a) = pos(v)`. A corollary of
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs`, which reads `δ_U S` on the short
pairs only (the proof never reads a long row of `δ_U S`). -/
theorem sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps {C Y : Type*} [DecidableEq C]
    [Fintype Y] [DecidableEq Y]
    (F : (C → ℂ) → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (G : (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (R Rb : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (A Ab : (C → ℂ) → Matrix κ (V × s) ℂ)
    (A' A'b : (C → ℂ) → Matrix (V × s) κ ℂ) (Uf Ubf : (C → ℂ) → Q → ℂ)
    (L₁ Lb₁ : ℂ → Matrix κ ((V × s) ⊕ (Q × s)) ℂ)
    (S FB FB' Sb FBb FBb' : Matrix (V × s) (V × s) ℂ)
    (H Q'B Q'B' Hb Q'Bb Q'Bb' : Matrix (V × s) κ ℂ) (U UB UB' Ub UBb UBb' : Q → ℂ)
    (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) (lg : Q → Prop) (D : Q → ℝ) (dY : Y → Y → ℝ)
    (pos : (V × s) ⊕ (Q × s) → Fin 2 → Y) {t : C → ℂ} (c c' : C) {γ ε ε' CF b M : ℝ}
    {nbr : Y → Y → Prop} [DecidableRel nbr] {P P' Pc Pc' : Finset Y}
    (hFP : ∀ u, F u = pairMap
      (evalMatrix (terminalFieldMaps (R u) (A u) (A' u) b)
        (holderQuotient (s := s) fst snd D (Uf u)))
      (evalMatrix (terminalFieldMaps (Rb u) (Ab u) (A'b u) b)
        (holderQuotient (s := s) fst snd D (Ubf u))))
    (hL : ∀ᶠ w in 𝓝 (t c'), ∀ k v, HasDerivAt (fun z ↦ evalMatrix
        (terminalFieldMaps (R (update (update t c' w) c z)) (A (update (update t c' w) c z))
          (A' (update (update t c' w) c z)) b)
        (holderQuotient (s := s) fst snd D (Uf (update (update t c' w) c z))) k v)
      (L₁ w k v) (t c))
    (hLb : ∀ᶠ w in 𝓝 (t c'), ∀ k v, HasDerivAt (fun z ↦ evalMatrix
        (terminalFieldMaps (Rb (update (update t c' w) c z)) (Ab (update (update t c' w) c z))
          (A'b (update (update t c' w) c z)) b)
        (holderQuotient (s := s) fst snd D (Ubf (update (update t c' w) c z))) k v)
      (Lb₁ w k v) (t c))
    (hL₂ : ∀ k v, HasDerivAt (fun w ↦ L₁ w k v)
      ((fromRows (S * FB * S * FB' * H + S * FB' * S * FB * H - (b : ℂ) • (S * FB * S * Q'B') -
          (b : ℂ) • (S * FB' * S * Q'B))
        ((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
          (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
          holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
            (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))))ᵀ k v) (t c'))
    (hLb₂ : ∀ k v, HasDerivAt (fun w ↦ Lb₁ w k v)
      ((fromRows (Sb * FBb * Sb * FBb' * Hb + Sb * FBb' * Sb * FBb * Hb -
          (b : ℂ) • (Sb * FBb * Sb * Q'Bb') - (b : ℂ) • (Sb * FBb' * Sb * Q'Bb))
        ((holderQuotient (s := s) fst snd D UBb - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            (-(Sb * FBb' * Hb) + (b : ℂ) • (Sb * Q'Bb')) +
          (holderQuotient (s := s) fst snd D UBb' -
              holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            (-(Sb * FBb * Hb) + (b : ℂ) • (Sb * Q'Bb)) +
          holderQuotient (s := s) fst snd D Ub * (Sb * FBb * Sb * FBb' * Hb +
            Sb * FBb' * Sb * FBb * Hb - (b : ℂ) • (Sb * FBb * Sb * Q'Bb') -
              (b : ℂ) • (Sb * FBb' * Sb * Q'Bb))))ᵀ k v) (t c'))
    (hg : ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (F (update (update t c' w) c z) (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g w (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j) (t c))
    (hG : ∀ i j, HasDerivAt (fun w ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g w (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j) (t c'))
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1)
    (hP : P ⊆ Pc) (hP' : P' ⊆ Pc') (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hC : 1 ≤ CF) (hM : 1 ≤ M)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hpos₁ : ∀ a k, pos (Sum.inl a) k = πV a.1)
    (hposs : ∀ r, ¬ lg r.1 → ∀ k, pos (Sum.inr r) k = πV (fst r.1))
    (hposl : ∀ r, lg r.1 → pos (Sum.inr r) 0 = πV (fst r.1) ∧ pos (Sum.inr r) 1 = πV (snd r.1))
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hδS : ∀ y y', blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D U * S) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFB' : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB' z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'B' : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B' z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0))
    (hUBs : ∀ q, ¬ lg q → ‖UB q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pc then 1 else 0))
    (hUB's : ∀ q, ¬ lg q → ‖UB' q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pc' then 1 else 0))
    (hUl : ∀ q, lg q → ‖U q‖ ≤ 4 / 3)
    (hUBl : ∀ q, lg q → ‖UB q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pc then 1 else 0))
    (hUB'l : ∀ q, lg q → ‖UB' q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0))
    (hSb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) Sb y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hδSb : ∀ y y', blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D Ub * Sb) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hHb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' Hb y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hFBb : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FBb z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFBb' : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FBb' z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQ'Bb : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'Bb z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'Bb' : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'Bb' z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0))
    (hUBbs : ∀ q, ¬ lg q → ‖UBb q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pc then 1 else 0))
    (hUBb's : ∀ q, ¬ lg q → ‖UBb' q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pc' then 1 else 0))
    (hUbl : ∀ q, lg q → ‖Ub q‖ ≤ 4 / 3)
    (hUBbl : ∀ q, lg q → ‖UBb q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pc then 1 else 0))
    (hUBb'l : ∀ q, lg q → ‖UBb' q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0))
    (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Y) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
      (203 * M * CF ^ 2) ^ 2 * ε * ε' * ∑ k, ∑ z ∈ Pc, ∑ z' ∈ Pc',
        (Real.exp (-(γ * dY (pos (ofLex i).1 k) z)) * Real.exp (-(γ * dY z z')) *
            Real.exp (-(γ * dY z' y')) +
          Real.exp (-(γ * dY (pos (ofLex i).1 k) z')) * Real.exp (-(γ * dY z' z)) *
            Real.exp (-(γ * dY z y'))) := by
  exact sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs F g G R Rb A Ab A' A'b Uf Ubf
    L₁ Lb₁ S FB FB' Sb FBb FBb' H Q'B Q'B' Hb Q'Bb Q'Bb' U UB UB' Ub UBb UBb' πV π' fst snd lg D dY
    pos c c' hFP hL hLb hL₂ hLb₂ hg hG hd0 hdYtri hγ hγ1 hnbr hnbrd hP hP' hε hε' hC hM hb0 hb1 hDs
    hsnd hDl hpos₁ hposs hposl hS
    (fun r _ y' ↦ (sum_norm_le_blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D U * S) (a := r) rfl y').trans (hδS _ y'))
    hH hFB hFB' hQ'B hQ'B' hUBs hUB's hUl hUBl hUB'l hSb
    (fun r _ y' ↦ (sum_norm_le_blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D Ub * Sb) (a := r) rfl y').trans (hδSb _ y'))
    hHb hFBb hFBb' hQ'Bb hQ'Bb' hUBbs hUBb's hUbl hUBbl hUBb'l i y'

end AbelianGauge

/-- info:
'AbelianGauge.sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs

/-- info:
'AbelianGauge.sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd
