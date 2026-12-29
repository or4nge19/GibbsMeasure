/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionLegPairMap
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityIdentity

/-!
# The differentiated legs at the terminal field maps

QED3.tex 31a47c5, prop:interacting-local-insertions (eq:interacting-leg-first, l.17494-17496,
for barred and unbarred legs, l.17506) and the legs of the activities (l.17452-17457):
`Leg_A(u; y', β')` is the coefficient of `Ψ_{β'}(y')` after substituting `H_*^#(A) Ψ` in the
generator `u`, a fine spinor or a Hölder pair, and a barred generator uses the barred map. The
substitution is `pairMap (ev(H, δ_U)) (ev(H̄, δ_Ū))` with the evaluation matrix
`ev(H, δ) = fromCols Hᵀ (δ H)ᵀ` (`AffineSignedPerm.evalMatrix`), whose transpose is
`fromRows H (δ H)` (`AffineSignedPerm.evalMatrix_eq_transpose_fromRows_mul`).

* `AbelianGauge.hasDerivAt_evalMatrix_terminalFieldMaps_apply`: along a curve of fine operators,
  block maps and pair phases, the entries of `ev(H, δ_U)` at the terminal field map `H = b S Q'`
  have the derivative `(fromRows ∂H ((δ_{∂U} - δ_0) H + δ_U ∂H))ᵀ`.
* `AbelianGauge.sum_norm_repr_legDeriv_le_of_terminalFieldMaps`: the premise `hmaj` of
  `treeNorms_polymerInteraction_le_of_mixedSplit` at the terminal field maps of an unbarred and a
  barred datum, a REDUCTION.

## Old forms

Statements whose premises are jointly unsatisfiable at the stop (FINDING 1, ruling 446; FINDING 2,
ruling 451; final twins named after ruling 472), each with the twin to use:

* `sum_norm_repr_legDeriv_le_of_terminalFieldMaps`:
  `sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd`.
* `sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs`:
  `sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd`.
-/

@[expose] public section

noncomputable section

open Function Finset Matrix ExteriorAlgebra AffineSignedPerm ChamberDirac

namespace AbelianGauge

variable {V s κ Q : Type*} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s] [Fintype κ]
  [Fintype Q]

omit [Fintype Q] in
/-- **The entries of the evaluated legs along a curve** (QED3.tex 31a47c5, the legs
l.17452-17457; proof l.17610-17611: a leg is a component row of `H_*` or of `δ_{α,A} H_*`). Along
a curve `w ↦ (R(w), Q(w), Q'(w), U(w))` of fine operators, block maps and pair phases with the
derivatives `(R₁, Q₁, Q'₁, U₁)` at `z`, where the fine operator `R + b Q' Q` is invertible, the
entry `(k, v)` of the evaluation matrix `ev(H, δ_U)` at the terminal field map `H = b S Q'` has
the derivative `(fromRows ∂H ((δ_{U₁} - δ_0) H + δ_U ∂H))ᵀ k v` at `z`, with
`∂H = -S F_B H + b S Q'₁` (`ChamberDirac.terminalFieldMapsDeriv`). -/
theorem hasDerivAt_evalMatrix_terminalFieldMaps_apply [Finite Q] (fst snd : Q → V) (D : Q → ℝ)
    {R : ℂ → Matrix (V × s) (V × s) ℂ} {A : ℂ → Matrix κ (V × s) ℂ}
    {A' : ℂ → Matrix (V × s) κ ℂ} {R₁ : Matrix (V × s) (V × s) ℂ} {A₁ : Matrix κ (V × s) ℂ}
    {A'₁ : Matrix (V × s) κ ℂ} {U : ℂ → Q → ℂ} {U₁ : Q → ℂ} {z : ℂ} {b : ℝ}
    (hR : HasDerivAt R R₁ z) (hA : HasDerivAt A A₁ z) (hA' : HasDerivAt A' A'₁ z)
    (hF : IsUnit (terminalFineMaps (R z) (A z) (A' z) b).det)
    (hU : ∀ q, HasDerivAt (fun w ↦ U w q) (U₁ q) z) (k : κ) (v : (V × s) ⊕ (Q × s)) :
    HasDerivAt (fun w ↦ evalMatrix (terminalFieldMaps (R w) (A w) (A' w) b)
        (holderQuotient (s := s) fst snd D (U w)) k v)
      ((fromRows (terminalFieldMapsDeriv b (R z) (A z) (A' z) R₁ A₁ A'₁)
        ((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            terminalFieldMaps (R z) (A z) (A' z) b +
          holderQuotient (s := s) fst snd D (U z) *
            terminalFieldMapsDeriv b (R z) (A z) (A' z) R₁ A₁ A'₁))ᵀ k v) z := by
  have := Fintype.ofFinite Q
  have hH := hasDerivAt_terminalFieldMaps (b := b) hR hA hA' hF
  rcases v with a | r
  · simp only [transpose_apply, fromRows_apply_inl]
    have h := hasDerivAt_pi.1 (hasDerivAt_pi.1 hH a) k
    exact h
  · simp only [transpose_apply, fromRows_apply_inr]
    have h := hasDerivAt_pi.1 (hasDerivAt_pi.1
      ((hasDerivAt_holderQuotient (s := s) fst snd D hU).matrix_mul hH) r) k
    exact h

/-- **The chain majorant of the differentiated legs at the terminal field maps, a REDUCTION, with
`δ_U S` on the short pairs, the second point of a short pair through its block distance** (QED3.tex
31a47c5 prop:interacting-local-insertions, eq:interacting-leg-first, l.17494-17496, for barred and
unbarred legs, l.17506; the legs l.17452-17459; proof l.17610-17618). WEAKER THAN THE PRINT: for a
spinor row and a short pair the two positions are one block, so the sum over `k` is twice the
print's sum over `pos(u)`. PREMISES, named first: the leg substitution is
`F(u) = pairMap (ev(H(u), δ_{U(u)})) (ev(H̄(u), δ_{Ū(u)}))` on the standard bases, with `H` and `H̄`
the terminal field maps of an unbarred datum `(R, Q, Q', U)` and a barred datum `(R̄, Q̄, Q̄', Ū)`
at the same penalty `b`, the same pairs, scales and positions; the `t_c`-derivatives of both data at
`t` and the invertibility of both fine operators there; `g(t_{c'})` the coefficientwise
`t_c`-derivative of `F` at `t`; for each datum at `t` the premises of
`ChamberDirac.sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs_nearSnd`:
`|S|, |H| ≤ C e^{-γ d}`, the rows of `δ_U S` at the short pairs at most `C e^{-γ d}` from the block
of their first point, the insertion `F_B` on `P ⊆ P⁺`, `∂_B Q'` on the diagonal of `P`, and on the
short pairs (`¬ lg q`) and the long pairs the bounds of the phases and of their derivatives.
CONCLUSION, with `C_H = 203 M C²`: for every generator `i`, the premise `hmaj` of
`treeNorms_polymerInteraction_le_of_mixedSplit` at `ε_c = ε` and `P_c⁺ = P⁺`, at the coarse site
`π'(k, a) = π'(k)` and the positions `pos(v, a) = pos(v)`. The premise on `δ_U S` is read on the
short pairs only (the pair bounds of eq:interacting-terminal-input concern `d_X < 1`, QED3.tex
31a47c5 l.17413): the row of each short pair, summed over the fine sites of a unit block `y'`,
decays from the block of its first point; `sum_norm_repr_legDeriv_le_of_terminalFieldMaps` takes the
block majorant over all pairs and is its corollary. The second point of a short pair is read through
the distance of the blocks only: `d(w, w') ≤ 1` for the blocks `w`, `w'` of its two points (the
short pairs at the sup distance include pairs across diagonally adjacent blocks, which are not
neighbours of the six-neighbour relation of the insertion);
`sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs` takes the second block equal to the
first or a neighbour and is its corollary. -/
theorem sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd
    {C Y : Type*} [DecidableEq C] [Fintype Y] [DecidableEq Y]
    (F : (C → ℂ) → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (R Rb : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (A Ab : (C → ℂ) → Matrix κ (V × s) ℂ)
    (A' A'b : (C → ℂ) → Matrix (V × s) κ ℂ) (U Ub : (C → ℂ) → Q → ℂ)
    (R₁ Rb₁ : Matrix (V × s) (V × s) ℂ) (A₁ Ab₁ : Matrix κ (V × s) ℂ)
    (A'₁ A'b₁ : Matrix (V × s) κ ℂ) (U₁ Ub₁ : Q → ℂ) (πV : V → Y) (π' : κ → Y)
    (fst snd : Q → V) (lg : Q → Prop) (D : Q → ℝ) (dY : Y → Y → ℝ)
    (pos : (V × s) ⊕ (Q × s) → Fin 2 → Y) {t : C → ℂ} (c c' : C) {γ ε CF b M : ℝ}
    {nbr : Y → Y → Prop} [DecidableRel nbr] {P P' : Finset Y}
    (hFP : ∀ u, F u = pairMap
      (evalMatrix (terminalFieldMaps (R u) (A u) (A' u) b)
        (holderQuotient (s := s) fst snd D (U u)))
      (evalMatrix (terminalFieldMaps (Rb u) (Ab u) (A'b u) b)
        (holderQuotient (s := s) fst snd D (Ub u))))
    (hR : HasDerivAt (fun z ↦ R (update t c z)) R₁ (t c))
    (hA : HasDerivAt (fun z ↦ A (update t c z)) A₁ (t c))
    (hA' : HasDerivAt (fun z ↦ A' (update t c z)) A'₁ (t c))
    (hU : ∀ q, HasDerivAt (fun z ↦ U (update t c z) q) (U₁ q) (t c))
    (hFt : IsUnit (terminalFineMaps (R t) (A t) (A' t) b).det)
    (hRb : HasDerivAt (fun z ↦ Rb (update t c z)) Rb₁ (t c))
    (hAb : HasDerivAt (fun z ↦ Ab (update t c z)) Ab₁ (t c))
    (hA'b : HasDerivAt (fun z ↦ A'b (update t c z)) A'b₁ (t c))
    (hUb : ∀ q, HasDerivAt (fun z ↦ Ub (update t c z) q) (Ub₁ q) (t c))
    (hFbt : IsUnit (terminalFineMaps (Rb t) (Ab t) (A'b t) b).det)
    (hg : ∀ i j, HasDerivAt (fun z ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (F (update t c z) (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g (t c') (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j) (t c))
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1)
    (hPP : P ⊆ P') (hε : 0 ≤ ε) (hC : 1 ≤ CF) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → dY (πV (fst q)) (πV (snd q)) ≤ 1)
    (hDl : ∀ q, lg q → 1 ≤ D q) (hpos₁ : ∀ a k, pos (Sum.inl a) k = πV a.1)
    (hposs : ∀ r, ¬ lg r.1 → ∀ k, pos (Sum.inr r) k = πV (fst r.1))
    (hposl : ∀ r, lg r.1 → pos (Sum.inr r) 0 = πV (fst r.1) ∧ pos (Sum.inr r) 1 = πV (snd r.1))
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalPropagatorMaps (R t) (A t) (A' t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hδS : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D (U t) * terminalPropagatorMaps (R t) (A t) (A' t) b)
        r e‖ ≤ CF * Real.exp (-(γ * dY (πV (fst r.1)) y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π'
      (terminalFieldMaps (R t) (A t) (A' t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalFineMapsDeriv b (A t) (A' t) R₁ A₁ A'₁) z z' ≤
        ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' A'₁ z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hU₁s : ∀ q, ¬ lg q → ‖U₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (hUl : ∀ q, lg q → ‖U t q‖ ≤ 4 / 3)
    (hU₁l : ∀ q, lg q → ‖U₁ q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ P' then 1 else 0))
    (hSb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hδSb : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D (Ub t) * terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b)
        r e‖ ≤ CF * Real.exp (-(γ * dY (πV (fst r.1)) y')))
    (hHb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π'
      (terminalFieldMaps (Rb t) (Ab t) (A'b t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hFBb : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalFineMapsDeriv b (Ab t) (A'b t) Rb₁ Ab₁ A'b₁) z z' ≤
        ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'Bb : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' A'b₁ z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hUb₁s : ∀ q, ¬ lg q → ‖Ub₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (hUbl : ∀ q, lg q → ‖Ub t q‖ ≤ 4 / 3)
    (hUb₁l : ∀ q, lg q → ‖Ub₁ q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ P' then 1 else 0))
    (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Y) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g (t c') (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
      203 * M * CF ^ 2 * ε * ∑ k, ∑ z ∈ P',
        Real.exp (-(γ * dY (pos (ofLex i).1 k) z)) * Real.exp (-(γ * dY z y')) := by
  have hP : ∀ k v, HasDerivAt (fun z ↦ evalMatrix
      (terminalFieldMaps (R (update t c z)) (A (update t c z)) (A' (update t c z)) b)
      (holderQuotient (s := s) fst snd D (U (update t c z))) k v)
      ((fromRows (terminalFieldMapsDeriv b (R t) (A t) (A' t) R₁ A₁ A'₁)
        ((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            terminalFieldMaps (R t) (A t) (A' t) b +
          holderQuotient (s := s) fst snd D (U t) *
            terminalFieldMapsDeriv b (R t) (A t) (A' t) R₁ A₁ A'₁))ᵀ k v) (t c) := by
    intro k v
    have h := hasDerivAt_evalMatrix_terminalFieldMaps_apply fst snd D hR hA hA'
      (by simpa only [update_eq_self] using hFt) hU k v
    simp only [update_eq_self] at h
    exact h
  have hPb : ∀ k v, HasDerivAt (fun z ↦ evalMatrix
      (terminalFieldMaps (Rb (update t c z)) (Ab (update t c z)) (A'b (update t c z)) b)
      (holderQuotient (s := s) fst snd D (Ub (update t c z))) k v)
      ((fromRows (terminalFieldMapsDeriv b (Rb t) (Ab t) (A'b t) Rb₁ Ab₁ A'b₁)
        ((holderQuotient (s := s) fst snd D Ub₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            terminalFieldMaps (Rb t) (Ab t) (A'b t) b +
          holderQuotient (s := s) fst snd D (Ub t) *
            terminalFieldMapsDeriv b (Rb t) (Ab t) (A'b t) Rb₁ Ab₁ A'b₁))ᵀ k v) (t c) := by
    intro k v
    have h := hasDerivAt_evalMatrix_terminalFieldMaps_apply fst snd D hRb hAb hA'b
      (by simpa only [update_eq_self] using hFbt) hUb k v
    simp only [update_eq_self] at h
    exact h
  have hrow := fun v y' ↦ sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs_nearSnd πV π' fst
    snd lg dY hd0
    hdYtri hγ hγ1 hnbr hnbrd hPP hε hC hM hb0 hb1 hS hδS hH hFB hQ'B hDs hsnd hU₁s hDl hUl hU₁l
    pos hpos₁ hposs hposl v y'
  have hrowb := fun v y' ↦ sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs_nearSnd πV π' fst
    snd lg dY hd0
    hdYtri hγ hγ1 hnbr hnbrd hPP hε hC hM hb0 hb1 hSb hδSb hHb hFBb hQ'Bb hDs hsnd hUb₁s hDl hUbl
    hUb₁l pos hpos₁ hposs hposl v y'
  exact sum_norm_repr_legDeriv_le_of_pairMap F g
    (fun u ↦ evalMatrix (terminalFieldMaps (R u) (A u) (A' u) b)
      (holderQuotient (s := s) fst snd D (U u)))
    (fun u ↦ evalMatrix (terminalFieldMaps (Rb u) (Ab u) (A'b u) b)
      (holderQuotient (s := s) fst snd D (Ub u)))
    _ _ π' pos P' dY c c' hFP hP hPb hg hrow hrowb i y'

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 2, ruling 451): use
`sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd`.
**The chain majorant of the differentiated legs at the terminal field maps, a REDUCTION, with
`δ_U S` on the short pairs** (QED3.tex 31a47c5 prop:interacting-local-insertions,
eq:interacting-leg-first, l.17494-17496, for barred and unbarred legs, l.17506; the legs
l.17452-17459; proof l.17610-17618). WEAKER THAN THE PRINT: for a spinor row and a short pair the
two positions are one block, so the sum over `k` is twice the print's sum over `pos(u)`. PREMISES,
named first: the leg substitution is `F(u) = pairMap (ev(H(u), δ_{U(u)})) (ev(H̄(u), δ_{Ū(u)}))` on
the standard bases, with `H` and `H̄` the terminal field maps of an unbarred datum `(R, Q, Q', U)`
and a barred datum `(R̄, Q̄, Q̄', Ū)` at the same penalty `b`, the same pairs, scales and positions;
the `t_c`-derivatives of both data at `t` and the invertibility of both fine operators there;
`g(t_{c'})` the coefficientwise `t_c`-derivative of `F` at `t`; for each datum at `t` the premises
of `ChamberDirac.sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs`: `|S|, |H| ≤ C e^{-γ d}`,
the rows of `δ_U S` at the short pairs at most `C e^{-γ d}` from the block of their first point, the
insertion `F_B` on `P ⊆ P⁺`, `∂_B Q'` on the diagonal of `P`, and on the short pairs (`¬ lg q`) and
the long pairs the bounds of the phases and of their derivatives. CONCLUSION, with `C_H = 203 M C²`:
for every generator `i`, the premise `hmaj` of `treeNorms_polymerInteraction_le_of_mixedSplit` at
`ε_c = ε` and `P_c⁺ = P⁺`, at the coarse site `π'(k, a) = π'(k)` and the positions
`pos(v, a) = pos(v)`. The premise on `δ_U S` is read on the short pairs only (the pair bounds of
eq:interacting-terminal-input concern `d_X < 1`, QED3.tex 31a47c5 l.17413): the row of each short
pair, summed over the fine sites of a unit block `y'`, decays from the block of its first point;
`sum_norm_repr_legDeriv_le_of_terminalFieldMaps` takes the block majorant over all pairs and is its
corollary. A corollary of `sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd`, which
reads the second point of a short pair through its block only. -/
theorem sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs
    {C Y : Type*} [DecidableEq C] [Fintype Y] [DecidableEq Y]
    (F : (C → ℂ) → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (R Rb : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (A Ab : (C → ℂ) → Matrix κ (V × s) ℂ)
    (A' A'b : (C → ℂ) → Matrix (V × s) κ ℂ) (U Ub : (C → ℂ) → Q → ℂ)
    (R₁ Rb₁ : Matrix (V × s) (V × s) ℂ) (A₁ Ab₁ : Matrix κ (V × s) ℂ)
    (A'₁ A'b₁ : Matrix (V × s) κ ℂ) (U₁ Ub₁ : Q → ℂ) (πV : V → Y) (π' : κ → Y)
    (fst snd : Q → V) (lg : Q → Prop) (D : Q → ℝ) (dY : Y → Y → ℝ)
    (pos : (V × s) ⊕ (Q × s) → Fin 2 → Y) {t : C → ℂ} (c c' : C) {γ ε CF b M : ℝ}
    {nbr : Y → Y → Prop} [DecidableRel nbr] {P P' : Finset Y}
    (hFP : ∀ u, F u = pairMap
      (evalMatrix (terminalFieldMaps (R u) (A u) (A' u) b)
        (holderQuotient (s := s) fst snd D (U u)))
      (evalMatrix (terminalFieldMaps (Rb u) (Ab u) (A'b u) b)
        (holderQuotient (s := s) fst snd D (Ub u))))
    (hR : HasDerivAt (fun z ↦ R (update t c z)) R₁ (t c))
    (hA : HasDerivAt (fun z ↦ A (update t c z)) A₁ (t c))
    (hA' : HasDerivAt (fun z ↦ A' (update t c z)) A'₁ (t c))
    (hU : ∀ q, HasDerivAt (fun z ↦ U (update t c z) q) (U₁ q) (t c))
    (hFt : IsUnit (terminalFineMaps (R t) (A t) (A' t) b).det)
    (hRb : HasDerivAt (fun z ↦ Rb (update t c z)) Rb₁ (t c))
    (hAb : HasDerivAt (fun z ↦ Ab (update t c z)) Ab₁ (t c))
    (hA'b : HasDerivAt (fun z ↦ A'b (update t c z)) A'b₁ (t c))
    (hUb : ∀ q, HasDerivAt (fun z ↦ Ub (update t c z) q) (Ub₁ q) (t c))
    (hFbt : IsUnit (terminalFineMaps (Rb t) (Ab t) (A'b t) b).det)
    (hg : ∀ i j, HasDerivAt (fun z ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (F (update t c z) (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g (t c') (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j) (t c))
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1)
    (hPP : P ⊆ P') (hε : 0 ≤ ε) (hC : 1 ≤ CF) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hpos₁ : ∀ a k, pos (Sum.inl a) k = πV a.1)
    (hposs : ∀ r, ¬ lg r.1 → ∀ k, pos (Sum.inr r) k = πV (fst r.1))
    (hposl : ∀ r, lg r.1 → pos (Sum.inr r) 0 = πV (fst r.1) ∧ pos (Sum.inr r) 1 = πV (snd r.1))
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalPropagatorMaps (R t) (A t) (A' t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hδS : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D (U t) * terminalPropagatorMaps (R t) (A t) (A' t) b)
        r e‖ ≤ CF * Real.exp (-(γ * dY (πV (fst r.1)) y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π'
      (terminalFieldMaps (R t) (A t) (A' t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalFineMapsDeriv b (A t) (A' t) R₁ A₁ A'₁) z z' ≤
        ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' A'₁ z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hU₁s : ∀ q, ¬ lg q → ‖U₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (hUl : ∀ q, lg q → ‖U t q‖ ≤ 4 / 3)
    (hU₁l : ∀ q, lg q → ‖U₁ q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ P' then 1 else 0))
    (hSb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hδSb : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D (Ub t) * terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b)
        r e‖ ≤ CF * Real.exp (-(γ * dY (πV (fst r.1)) y')))
    (hHb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π'
      (terminalFieldMaps (Rb t) (Ab t) (A'b t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hFBb : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalFineMapsDeriv b (Ab t) (A'b t) Rb₁ Ab₁ A'b₁) z z' ≤
        ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'Bb : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' A'b₁ z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hUb₁s : ∀ q, ¬ lg q → ‖Ub₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (hUbl : ∀ q, lg q → ‖Ub t q‖ ≤ 4 / 3)
    (hUb₁l : ∀ q, lg q → ‖Ub₁ q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ P' then 1 else 0))
    (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Y) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g (t c') (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
      203 * M * CF ^ 2 * ε * ∑ k, ∑ z ∈ P',
        Real.exp (-(γ * dY (pos (ofLex i).1 k) z)) * Real.exp (-(γ * dY z y')) := by
  have hsnd' : ∀ q, ¬ lg q → dY (πV (fst q)) (πV (snd q)) ≤ 1 := fun q hq ↦ by
    rcases hsnd q hq with h | h
    · rw [h, hd0]
      exact zero_le_one
    · exact hnbrd _ _ h
  exact sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd F g R Rb A Ab A' A'b U Ub
    R₁ Rb₁ A₁ Ab₁ A'₁ A'b₁ U₁ Ub₁ πV π' fst snd lg D dY pos c c' hFP hR hA hA' hU hFt hRb hAb hA'b
    hUb hFbt hg hd0 hdYtri hγ hγ1 hnbr hnbrd hPP hε hC hM hb0 hb1 hDs hsnd' hDl hpos₁ hposs hposl hS
    hδS hH hFB hQ'B hU₁s hUl hU₁l hSb hδSb hHb hFBb hQ'Bb hUb₁s hUbl hUb₁l i y'

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 1, ruling 446): use
`sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd`
(the satisfiable twin; `sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs`
is itself FINDING-2-marked, ruling 472).
**The chain majorant of the differentiated legs at the terminal field maps, a REDUCTION**
(QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-leg-first, l.17494-17496,
for barred and unbarred legs, l.17506; the legs l.17452-17459; proof l.17610-17618). WEAKER THAN
THE PRINT: for a spinor row and a short pair the two positions are one block, so the sum over `k`
is twice the print's sum over `pos(u)`. PREMISES, named first: the leg substitution is
`F(u) = pairMap (ev(H(u), δ_{U(u)})) (ev(H̄(u), δ_{Ū(u)}))` on the standard bases, with `H` and
`H̄` the terminal field maps of an unbarred datum `(R, Q, Q', U)` and a barred datum
`(R̄, Q̄, Q̄', Ū)` at the same penalty `b`, the same pairs, scales and positions; the
`t_c`-derivatives of both data at `t` and the invertibility of both fine operators there;
`g(t_{c'})` the coefficientwise `t_c`-derivative of `F` at `t`; for each datum at `t` the premises
of `ChamberDirac.sum_norm_fromRows_terminalLegDeriv_apply_le`: `|S|, |δ_U S|, |H| ≤ C e^{-γ d}`,
the insertion `F_B` on `P ⊆ P⁺`, `∂_B Q'` on the diagonal of `P`, and on the short pairs
(`¬ lg q`) and the long pairs the bounds of the phases and of their derivatives. CONCLUSION, with
`C_H = 203 M C²`: for every generator `i`, the premise `hmaj` of
`treeNorms_polymerInteraction_le_of_mixedSplit` at `ε_c = ε` and `P_c⁺ = P⁺`, at the coarse site
`π'(k, a) = π'(k)` and the positions `pos(v, a) = pos(v)`. A corollary of
`sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs`, which reads `δ_U S` on the short pairs
only (the proof never reads a long row of `δ_U S`). -/
theorem sum_norm_repr_legDeriv_le_of_terminalFieldMaps {C Y : Type*} [DecidableEq C] [Fintype Y]
    [DecidableEq Y]
    (F : (C → ℂ) → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (R Rb : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (A Ab : (C → ℂ) → Matrix κ (V × s) ℂ)
    (A' A'b : (C → ℂ) → Matrix (V × s) κ ℂ) (U Ub : (C → ℂ) → Q → ℂ)
    (R₁ Rb₁ : Matrix (V × s) (V × s) ℂ) (A₁ Ab₁ : Matrix κ (V × s) ℂ)
    (A'₁ A'b₁ : Matrix (V × s) κ ℂ) (U₁ Ub₁ : Q → ℂ) (πV : V → Y) (π' : κ → Y)
    (fst snd : Q → V) (lg : Q → Prop) (D : Q → ℝ) (dY : Y → Y → ℝ)
    (pos : (V × s) ⊕ (Q × s) → Fin 2 → Y) {t : C → ℂ} (c c' : C) {γ ε CF b M : ℝ}
    {nbr : Y → Y → Prop} [DecidableRel nbr] {P P' : Finset Y}
    (hFP : ∀ u, F u = pairMap
      (evalMatrix (terminalFieldMaps (R u) (A u) (A' u) b)
        (holderQuotient (s := s) fst snd D (U u)))
      (evalMatrix (terminalFieldMaps (Rb u) (Ab u) (A'b u) b)
        (holderQuotient (s := s) fst snd D (Ub u))))
    (hR : HasDerivAt (fun z ↦ R (update t c z)) R₁ (t c))
    (hA : HasDerivAt (fun z ↦ A (update t c z)) A₁ (t c))
    (hA' : HasDerivAt (fun z ↦ A' (update t c z)) A'₁ (t c))
    (hU : ∀ q, HasDerivAt (fun z ↦ U (update t c z) q) (U₁ q) (t c))
    (hFt : IsUnit (terminalFineMaps (R t) (A t) (A' t) b).det)
    (hRb : HasDerivAt (fun z ↦ Rb (update t c z)) Rb₁ (t c))
    (hAb : HasDerivAt (fun z ↦ Ab (update t c z)) Ab₁ (t c))
    (hA'b : HasDerivAt (fun z ↦ A'b (update t c z)) A'b₁ (t c))
    (hUb : ∀ q, HasDerivAt (fun z ↦ Ub (update t c z) q) (Ub₁ q) (t c))
    (hFbt : IsUnit (terminalFineMaps (Rb t) (Ab t) (A'b t) b).det)
    (hg : ∀ i j, HasDerivAt (fun z ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (F (update t c z) (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g (t c') (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j) (t c))
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1)
    (hPP : P ⊆ P') (hε : 0 ≤ ε) (hC : 1 ≤ CF) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hpos₁ : ∀ a k, pos (Sum.inl a) k = πV a.1)
    (hposs : ∀ r, ¬ lg r.1 → ∀ k, pos (Sum.inr r) k = πV (fst r.1))
    (hposl : ∀ r, lg r.1 → pos (Sum.inr r) 0 = πV (fst r.1) ∧ pos (Sum.inr r) 1 = πV (snd r.1))
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalPropagatorMaps (R t) (A t) (A' t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hδS : ∀ y y', blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D (U t) * terminalPropagatorMaps (R t) (A t) (A' t) b)
        y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π'
      (terminalFieldMaps (R t) (A t) (A' t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalFineMapsDeriv b (A t) (A' t) R₁ A₁ A'₁) z z' ≤
        ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' A'₁ z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hU₁s : ∀ q, ¬ lg q → ‖U₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (hUl : ∀ q, lg q → ‖U t q‖ ≤ 4 / 3)
    (hU₁l : ∀ q, lg q → ‖U₁ q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ P' then 1 else 0))
    (hSb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hδSb : ∀ y y', blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D (Ub t) * terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b)
        y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hHb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π'
      (terminalFieldMaps (Rb t) (Ab t) (A'b t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hFBb : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalFineMapsDeriv b (Ab t) (A'b t) Rb₁ Ab₁ A'b₁) z z' ≤
        ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'Bb : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' A'b₁ z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hUb₁s : ∀ q, ¬ lg q → ‖Ub₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (hUbl : ∀ q, lg q → ‖Ub t q‖ ≤ 4 / 3)
    (hUb₁l : ∀ q, lg q → ‖Ub₁ q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ P' then 1 else 0))
    (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Y) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g (t c') (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
      203 * M * CF ^ 2 * ε * ∑ k, ∑ z ∈ P',
        Real.exp (-(γ * dY (pos (ofLex i).1 k) z)) * Real.exp (-(γ * dY z y')) := by
  exact sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs F g R Rb A Ab A' A'b U Ub R₁ Rb₁
    A₁ Ab₁ A'₁ A'b₁ U₁ Ub₁ πV π' fst snd lg D dY pos c c' hFP hR hA hA' hU hFt hRb hAb hA'b hUb hFbt
    hg hd0 hdYtri hγ hγ1 hnbr hnbrd hPP hε hC hM hb0 hb1 hDs hsnd hDl hpos₁ hposs hposl hS
    (fun r _ y' ↦ (sum_norm_le_blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D (U t) * terminalPropagatorMaps (R t) (A t) (A' t) b)
      (a := r) rfl y').trans (hδS _ y'))
    hH hFB hQ'B hU₁s hUl hU₁l hSb
    (fun r _ y' ↦ (sum_norm_le_blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D (Ub t) * terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b)
      (a := r) rfl y').trans (hδSb _ y'))
    hHb hFBb hQ'Bb hUb₁s hUbl hUb₁l i y'

end AbelianGauge

/-- info:
'AbelianGauge.sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs

/-- info:
'AbelianGauge.sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd
