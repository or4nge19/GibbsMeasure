/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionLegMixedEntries

/-!
# The spinor columns of the mixed differentiated legs at the print's chain coefficient

QED3.tex 31a47c5, proof of prop:interacting-local-insertions (l.17576-17589): for separated
directions each ordered three-link chain of `∂_B ∂_{B'} H_*` has coefficient at most
`21645 (C^F)³`; a fine-spinor leg is a component row of `H_*` (l.17610-17611), so its mixed
derivative is a row of `∂_B ∂_{B'} H_*`.

* `AbelianGauge.sum_norm_repr_legMixedDeriv_col_le_of_pairMap`: one column of
  `sum_norm_repr_legMixedDeriv_le_of_pairMap`: the coefficients of the mixed derivative of the
  substitution at the two generators of one fine index, from the mixed derivatives of that column
  of `P` and `P̄` alone.
* `AbelianGauge.sum_norm_repr_legMixedDeriv_inl_le_of_terminalFieldMaps_of_separated`: the
  coefficients at the fine-spinor generators at the coefficient `21645 C³`, through the insertion
  supports themselves and the one block of the spinor, a REDUCTION, alongside the `C_H²` form
  `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated`.
-/

@[expose] public section

noncomputable section

open Filter Function Finset Matrix ExteriorAlgebra AffineSignedPerm ChamberDirac Topology

namespace AbelianGauge

/-- **One column of the mixed chain majorant of the legs in the frame of the substitution of
generators** (QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-leg-mixed,
l.17498-17503; l.17610-17611). PREMISES, named first: `F(u) = pairMap (P u) (P̄ u)` on the standard
bases; for one fine index `v` and `w` near `t_{c'}`, the entries `(k, v)` of `P`, `P̄` at
`t[c' ↦ w][c ↦ z]` have the `z`-derivatives `P₁ w k`, `P̄₁ w k` at `z = t_c`, and those have the
`w`-derivatives `P₂ k`, `P̄₂ k` at `t_{c'}`; `g`, `G` as in
`sum_norm_repr_legMixedDeriv_le_of_pairMap`; the sums of `‖P₂ k‖` and of `‖P̄₂ k‖` over a coarse
block `y'` are at most `B y'`. CONCLUSION: for both generators `(v, a)`, the coefficients of
`G (e_{(v, a)})` summed over the coarse block `y'` are at most `B y'`. -/
theorem sum_norm_repr_legMixedDeriv_col_le_of_pairMap {C ι κ Z : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq C] [DecidableEq Z]
    (F : (C → ℂ) → (ι ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (ι ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (G : (ι ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)) (P Pb : (C → ℂ) → Matrix κ ι ℂ) (v : ι)
    (P₁ Pb₁ : ℂ → κ → ℂ) (P₂ Pb₂ : κ → ℂ) (πκ : κ → Z) (B : Z → ℝ) {t : C → ℂ} (c c' : C)
    (hFP : ∀ u, F u = pairMap (P u) (Pb u))
    (hP : ∀ᶠ w in 𝓝 (t c'), ∀ k,
      HasDerivAt (fun z ↦ P (update (update t c' w) c z) k v) (P₁ w k) (t c))
    (hPb : ∀ᶠ w in 𝓝 (t c'), ∀ k,
      HasDerivAt (fun z ↦ Pb (update (update t c' w) c z) k v) (Pb₁ w k) (t c))
    (hP₂ : ∀ k, HasDerivAt (fun w ↦ P₁ w k) (P₂ k) (t c'))
    (hPb₂ : ∀ k, HasDerivAt (fun w ↦ Pb₁ w k) (Pb₂ k) (t c'))
    (hg : ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (F (update (update t c' w) c z) (Pi.basisFun ℂ (ι ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (g w (Pi.basisFun ℂ (ι ×ₗ Fin 2) i)) j) (t c))
    (hG : ∀ i j, HasDerivAt (fun w ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g w (Pi.basisFun ℂ (ι ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (G (Pi.basisFun ℂ (ι ×ₗ Fin 2) i)) j) (t c'))
    (hrow : ∀ y', ∑ k ∈ univ.filter (fun k ↦ πκ k = y'), ‖P₂ k‖ ≤ B y')
    (hrowb : ∀ y', ∑ k ∈ univ.filter (fun k ↦ πκ k = y'), ‖Pb₂ k‖ ≤ B y')
    (a : Fin 2) (y' : Z) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ πκ (ofLex j).1 = y'),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (G (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, a)))) j‖ ≤
      B y' := by
  classical
  have hent : ∀ (A A' : Matrix κ ι ℂ) (k : κ),
      pairMap A A' (Pi.single (toLex (v, 0)) 1) (toLex (k, 0)) = A k v ∧
      pairMap A A' (Pi.single (toLex (v, 1)) 1) (toLex (k, 1)) = A' k v ∧
      pairMap A A' (Pi.single (toLex (v, 0)) 1) (toLex (k, 1)) = 0 ∧
      pairMap A A' (Pi.single (toLex (v, 1)) 1) (toLex (k, 0)) = 0 := fun A A' k ↦ by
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
  rw [hsplit]
  revert a
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h0 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 0)))) (toLex (k, 0)) = P₂ k :=
      fun k ↦ hcoef₂ _ _ _ _ (hcoef₁ _ _ (fun u ↦ P u k v) (fun w ↦ P₁ w k)
        (fun u ↦ (hent _ _ k).1) (hP.mono fun w hw ↦ hw k)) (hP₂ k)
    have h1 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 0)))) (toLex (k, 1)) = 0 :=
      fun k ↦ hcoef₂ _ _ _ _ (hcoef₁ _ _ (fun _ ↦ 0) (fun _ ↦ 0)
        (fun u ↦ (hent _ _ k).2.2.1) (Eventually.of_forall fun _ ↦ hasDerivAt_const _ _))
        (hasDerivAt_const _ _)
    simp only [h0, h1, norm_zero, add_zero]
    exact hrow y'
  · have h0 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 1)))) (toLex (k, 1)) = Pb₂ k :=
      fun k ↦ hcoef₂ _ _ _ _ (hcoef₁ _ _ (fun u ↦ Pb u k v) (fun w ↦ Pb₁ w k)
        (fun u ↦ (hent _ _ k).2.1) (hPb.mono fun w hw ↦ hw k)) (hPb₂ k)
    have h1 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 1)))) (toLex (k, 0)) = 0 :=
      fun k ↦ hcoef₂ _ _ _ _ (hcoef₁ _ _ (fun _ ↦ 0) (fun _ ↦ 0)
        (fun u ↦ (hent _ _ k).2.2.2) (Eventually.of_forall fun _ ↦ hasDerivAt_const _ _))
        (hasDerivAt_const _ _)
    simp only [h0, h1, norm_zero, zero_add]
    exact hrowb y'

variable {V s κ Q : Type*} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s] [Fintype κ]
  [Fintype Q]

/-- **The spinor columns of the mixed chain majorant of the legs at the print's chain
coefficient, for separated directions, a REDUCTION** (QED3.tex 31a47c5 proof of
prop:interacting-local-insertions, l.17576-17589: "Each ordered chain therefore has coefficient at
most 21645(C^F)^3", under the separation of l.17543-17551; the fine-spinor legs l.17452-17457,
l.17610-17611), alongside `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated`, whose
coefficient is `C_H² = (203 M C²)²` for every generator. PREMISES, named first: `c ≠ c'`; the leg
substitution `F(u) = pairMap (ev(H(u), δ_{U(u)})) (ev(H̄(u), δ_{Ū(u)}))` on the standard bases, `H`,
`H̄` the terminal field maps of an unbarred and a barred datum at the same penalty `b`; for `w` near
`t_{c'}` the `t_c`-derivatives `(R₁, Q₁, Q'₁)(w)` of the fine operators and block maps of both data
at `t[c' ↦ w]`; their `t_{c'}`-derivatives `(R₂, Q₂, Q'₂)` at `t`; the separation (the
`t_{c'}`-derivatives of the first fine-operator derivative and of `Q'₁` vanish); the
invertibility of both fine operators at `t`; `g`, `G` as in
`sum_norm_repr_legMixedDeriv_le_of_pairMap`; a distance on the unit blocks with `d(y, y) = 0`, the
triangle inequality and `d ≤ 1` for neighbours,
`0 ≤ γ ≤ 1`; for each datum at `t`: `|S|, |H| ≤ C e^{-γ d}`, the insertions `F_B`, `F_{B'}` on `P`,
`P'`, and `∂_B Q' = Q'₁(t_{c'})`, `∂_{B'} Q' = Q'₂` on the diagonals of `P`, `P'`. The phases enter
only through the substitution. CONCLUSION: for a fine spinor `a` and both generators `(a, x)`, the
coefficients of `G (e_{(a, x)})` summed over a coarse block `y'` are at most
`21645 C³ ε ε' ∑_{z ∈ P, z' ∈ P'} (E(w, z) E(z, z') E(z', y') + E(w, z') E(z', z) E(z, y'))`,
`E = e^{-γ d}`, `w` the block of `a`: one position, through the insertion supports `P`, `P'`. -/
theorem sum_norm_repr_legMixedDeriv_inl_le_of_terminalFieldMaps_of_separated {C Y : Type*}
    [DecidableEq C] [Fintype Y] [DecidableEq Y]
    (F : (C → ℂ) → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (G : (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (R Rb : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (A Ab : (C → ℂ) → Matrix κ (V × s) ℂ)
    (A' A'b : (C → ℂ) → Matrix (V × s) κ ℂ) (U Ub : (C → ℂ) → Q → ℂ)
    (R₁ Rb₁ : ℂ → Matrix (V × s) (V × s) ℂ) (A₁ Ab₁ : ℂ → Matrix κ (V × s) ℂ)
    (A'₁ A'b₁ : ℂ → Matrix (V × s) κ ℂ) (R₂ Rb₂ : Matrix (V × s) (V × s) ℂ)
    (A₂ Ab₂ : Matrix κ (V × s) ℂ) (A'₂ A'b₂ : Matrix (V × s) κ ℂ)
    (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) (D : Q → ℝ) (dY : Y → Y → ℝ) {t : C → ℂ}
    (c c' : C) (hcc : c ≠ c') {γ ε ε' CF b : ℝ} {nbr : Y → Y → Prop} [DecidableRel nbr]
    {P P' : Finset Y}
    (hFP : ∀ u, F u = pairMap
      (evalMatrix (terminalFieldMaps (R u) (A u) (A' u) b)
        (holderQuotient (s := s) fst snd D (U u)))
      (evalMatrix (terminalFieldMaps (Rb u) (Ab u) (A'b u) b)
        (holderQuotient (s := s) fst snd D (Ub u))))
    (hR₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt (fun z ↦ R (update (update t c' w) c z)) (R₁ w) (t c))
    (hA₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt (fun z ↦ A (update (update t c' w) c z)) (A₁ w) (t c))
    (hA'₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ A' (update (update t c' w) c z)) (A'₁ w) (t c))
    (hR₂ : HasDerivAt (fun w ↦ R (update t c' w)) R₂ (t c'))
    (hA₂ : HasDerivAt (fun w ↦ A (update t c' w)) A₂ (t c'))
    (hA'₂ : HasDerivAt (fun w ↦ A' (update t c' w)) A'₂ (t c'))
    (hF₁₂ : HasDerivAt (fun w ↦ terminalFineMapsDeriv b (A (update t c' w)) (A' (update t c' w))
      (R₁ w) (A₁ w) (A'₁ w)) 0 (t c'))
    (hA'₁₂ : HasDerivAt A'₁ 0 (t c'))
    (hFt : IsUnit (terminalFineMaps (R t) (A t) (A' t) b).det)
    (hRb₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ Rb (update (update t c' w) c z)) (Rb₁ w) (t c))
    (hAb₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ Ab (update (update t c' w) c z)) (Ab₁ w) (t c))
    (hA'b₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ A'b (update (update t c' w) c z)) (A'b₁ w) (t c))
    (hRb₂ : HasDerivAt (fun w ↦ Rb (update t c' w)) Rb₂ (t c'))
    (hAb₂ : HasDerivAt (fun w ↦ Ab (update t c' w)) Ab₂ (t c'))
    (hA'b₂ : HasDerivAt (fun w ↦ A'b (update t c' w)) A'b₂ (t c'))
    (hFb₁₂ : HasDerivAt (fun w ↦ terminalFineMapsDeriv b (Ab (update t c' w))
      (A'b (update t c' w)) (Rb₁ w) (Ab₁ w) (A'b₁ w)) 0 (t c'))
    (hA'b₁₂ : HasDerivAt A'b₁ 0 (t c'))
    (hFbt : IsUnit (terminalFineMaps (Rb t) (Ab t) (A'b t) b).det)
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
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hC : 1 ≤ CF) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalPropagatorMaps (R t) (A t) (A' t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π'
      (terminalFieldMaps (R t) (A t) (A' t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalFineMapsDeriv b (A t) (A' t) (R₁ (t c')) (A₁ (t c')) (A'₁ (t c'))) z z' ≤
        ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFB' : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalFineMapsDeriv b (A t) (A' t) R₂ A₂ A'₂) z z' ≤
        ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' (A'₁ (t c')) z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'B' : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' A'₂ z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0))
    (hSb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hHb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π'
      (terminalFieldMaps (Rb t) (Ab t) (A'b t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hFBb : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalFineMapsDeriv b (Ab t) (A'b t) (Rb₁ (t c')) (Ab₁ (t c')) (A'b₁ (t c'))) z z' ≤
        ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFBb' : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalFineMapsDeriv b (Ab t) (A'b t) Rb₂ Ab₂ A'b₂) z z' ≤
        ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQ'Bb : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' (A'b₁ (t c')) z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'Bb' : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' A'b₂ z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0))
    (a : V × s) (x : Fin 2) (y' : Y) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (toLex (Sum.inl a, x)))) j‖ ≤
      21645 * CF ^ 3 * ε * ε' * ∑ z ∈ P, ∑ z' ∈ P',
        (Real.exp (-(γ * dY (πV a.1) z)) * Real.exp (-(γ * dY z z')) *
            Real.exp (-(γ * dY z' y')) +
          Real.exp (-(γ * dY (πV a.1) z')) * Real.exp (-(γ * dY z' z)) *
            Real.exp (-(γ * dY z y'))) := by
  have hu : ∀ w, update (update t c' w) c (t c) = update t c' w := fun w ↦ by
    rw [← update_of_ne hcc w t, update_eq_self]
  have hFt₀ : IsUnit (terminalFineMaps (R (update t c' (t c'))) (A (update t c' (t c')))
      (A' (update t c' (t c'))) b).det := by
    rw [update_eq_self]
    exact hFt
  have hFbt₀ : IsUnit (terminalFineMaps (Rb (update t c' (t c'))) (Ab (update t c' (t c')))
      (A'b (update t c' (t c'))) b).det := by
    rw [update_eq_self]
    exact hFbt
  have hdet := ((hasDerivAt_terminalFineMaps (b := b) hR₂ hA₂ hA'₂).matrix_det).continuousAt
  have hdetb := ((hasDerivAt_terminalFineMaps (b := b) hRb₂ hAb₂ hA'b₂).matrix_det).continuousAt
  have hFw : ∀ᶠ w in 𝓝 (t c'), IsUnit (terminalFineMaps (R (update t c' w))
      (A (update t c' w)) (A' (update t c' w)) b).det := by
    filter_upwards [hdet.eventually_ne (isUnit_iff_ne_zero.1 hFt₀)] with w hw
    exact isUnit_iff_ne_zero.2 hw
  have hFbw : ∀ᶠ w in 𝓝 (t c'), IsUnit (terminalFineMaps (Rb (update t c' w))
      (Ab (update t c' w)) (A'b (update t c' w)) b).det := by
    filter_upwards [hdetb.eventually_ne (isUnit_iff_ne_zero.1 hFbt₀)] with w hw
    exact isUnit_iff_ne_zero.2 hw
  have hE0 : ∀ y y', 0 ≤ Real.exp (-(γ * dY y y')) := fun _ _ ↦ (Real.exp_pos _).le
  have hEd : ∀ y, Real.exp (-(γ * dY y y)) = 1 := fun y ↦ by
    rw [hd0, mul_zero, neg_zero, Real.exp_zero]
  have hEn : ∀ z z' y', nbr z z' →
      Real.exp (-(γ * dY z' y')) ≤ Real.exp 1 * Real.exp (-(γ * dY z y')) := by
    intro z z' y' h
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : dY z y' ≤ 1 + dY z' y' := by
      have h3 := hdYtri z z' y'
      have h4 := hnbrd z z' h
      linarith
    have h2 : γ * dY z y' ≤ γ * 1 + γ * dY z' y' := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left h1 hγ
    linarith
  have hX := hasDerivAt_terminalFieldMapsDeriv_of_separated hR₂ hA₂ hA'₂ hF₁₂ hA'₁₂ hFt₀
  have hXb := hasDerivAt_terminalFieldMapsDeriv_of_separated hRb₂ hAb₂ hA'b₂ hFb₁₂ hA'b₁₂ hFbt₀
  simp only [update_eq_self] at hX hXb
  have hB := fun y' ↦ blockMajorant_terminalFieldMixedDeriv_le (fun a : V × s ↦ πV a.1) π'
    (fun a : V × s ↦ πV a.1) (E := fun y y' ↦ Real.exp (-(γ * dY y y'))) hE0 hEd hnbr hEn hε hε'
    hC hb0 hb1 hS hS hH hFB hFB' hQ'B hQ'B' (πV a.1) y'
  have hBb := fun y' ↦ blockMajorant_terminalFieldMixedDeriv_le (fun a : V × s ↦ πV a.1) π'
    (fun a : V × s ↦ πV a.1) (E := fun y y' ↦ Real.exp (-(γ * dY y y'))) hE0 hEd hnbr hEn hε hε'
    hC hb0 hb1 hSb hSb hHb hFBb hFBb' hQ'Bb hQ'Bb' (πV a.1) y'
  refine sum_norm_repr_legMixedDeriv_col_le_of_pairMap F g G
    (fun u ↦ evalMatrix (terminalFieldMaps (R u) (A u) (A' u) b)
      (holderQuotient (s := s) fst snd D (U u)))
    (fun u ↦ evalMatrix (terminalFieldMaps (Rb u) (Ab u) (A'b u) b)
      (holderQuotient (s := s) fst snd D (Ub u))) (Sum.inl a)
    (fun w k ↦ terminalFieldMapsDeriv b (R (update t c' w)) (A (update t c' w))
      (A' (update t c' w)) (R₁ w) (A₁ w) (A'₁ w) a k)
    (fun w k ↦ terminalFieldMapsDeriv b (Rb (update t c' w)) (Ab (update t c' w))
      (A'b (update t c' w)) (Rb₁ w) (Ab₁ w) (A'b₁ w) a k) _ _ π'
    (fun y' ↦ 21645 * CF ^ 3 * ε * ε' * ∑ z ∈ P, ∑ z' ∈ P',
        (Real.exp (-(γ * dY (πV a.1) z)) * Real.exp (-(γ * dY z z')) *
            Real.exp (-(γ * dY z' y')) +
          Real.exp (-(γ * dY (πV a.1) z')) * Real.exp (-(γ * dY z' z)) *
            Real.exp (-(γ * dY z y'))))
    c c' hFP ?_ ?_ (fun k ↦ hasDerivAt_pi.1 (hasDerivAt_pi.1 hX a) k)
    (fun k ↦ hasDerivAt_pi.1 (hasDerivAt_pi.1 hXb a) k) hg hG
    (fun y' ↦ (sum_norm_le_blockMajorant (fun a : V × s ↦ πV a.1) π' _ (a := a) rfl y').trans
      (hB y'))
    (fun y' ↦ (sum_norm_le_blockMajorant (fun a : V × s ↦ πV a.1) π' _ (a := a) rfl y').trans
      (hBb y')) x y'
  · filter_upwards [hR₁, hA₁, hA'₁, hFw] with w hRw hAw hA'w hFw' k
    have hFw'' : IsUnit (terminalFineMaps (R (update (update t c' w) c (t c)))
        (A (update (update t c' w) c (t c))) (A' (update (update t c' w) c (t c))) b).det := by
      rw [hu]
      exact hFw'
    have hH := hasDerivAt_terminalFieldMaps (b := b) hRw hAw hA'w hFw''
    have h := hasDerivAt_pi.1 (hasDerivAt_pi.1 hH a) k
    simp only [hu] at h
    simpa only [evalMatrix_apply_inl] using h
  · filter_upwards [hRb₁, hAb₁, hA'b₁, hFbw] with w hRw hAw hA'w hFw' k
    have hFw'' : IsUnit (terminalFineMaps (Rb (update (update t c' w) c (t c)))
        (Ab (update (update t c' w) c (t c))) (A'b (update (update t c' w) c (t c))) b).det := by
      rw [hu]
      exact hFw'
    have hH := hasDerivAt_terminalFieldMaps (b := b) hRw hAw hA'w hFw''
    have h := hasDerivAt_pi.1 (hasDerivAt_pi.1 hH a) k
    simp only [hu] at h
    simpa only [evalMatrix_apply_inl] using h

end AbelianGauge
