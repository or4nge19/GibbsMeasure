/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionLegMixedFrame
public import GibbsMeasure.Model.ChamberDirac.TerminalMixedSeparated

/-!
# The mixed entry derivatives of the evaluated legs

QED3.tex 31a47c5, prop:interacting-local-insertions, eq:interacting-leg-mixed (l.17498-17503) and
its proof (l.17543-17551, l.17576-17581, l.17645-17651): a leg is a component row of `H_*` or of
`δ_{α,A} H_*` (l.17610-17611); for separated directions the mixed derivatives of the fine operator,
of the reverse average and of the Hölder phases vanish, and the mixed derivative of a leg is the
row of `∂_B ∂_{B'} H` or of
`(δ_{∂_B U} - δ_0) ∂_{B'} H + (δ_{∂_{B'} U} - δ_0) ∂_B H + δ_U ∂_B ∂_{B'} H`.

* `AbelianGauge.hasDerivAt_fromRows_terminalFieldMapsDeriv_apply`: along a second curve, the
  entries of the first derivative `(fromRows ∂H ((δ_{U₁} - δ_0) H + δ_U ∂H))ᵀ` of the evaluated
  leg, from a derivative `X` of `∂H` and a derivative `U₁₂` of the phase derivative.
* `AbelianGauge.sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated`: the premise
  `hmajM` of `treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at the evaluated legs
  of the terminal field maps of an unbarred and a barred datum, with the first and the mixed entry
  derivatives of the legs discharged from the derivatives of the data, a REDUCTION.

## Old forms

Statements whose premises are jointly unsatisfiable at the stop (FINDING 1, ruling 446; FINDING 2,
ruling 451; final twins named after ruling 472), each with the twin to use:

* `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated`:
  `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs_nearSnd`.
* `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs`:
  `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs_nearSnd`.
-/

@[expose] public section

noncomputable section

open Filter Function Finset Matrix ExteriorAlgebra AffineSignedPerm ChamberDirac Topology

namespace AbelianGauge

variable {V s κ Q : Type*} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s] [Fintype κ]
  [Fintype Q]

omit [Fintype Q] in
/-- **The entries of the first evaluated leg along a second curve** (QED3.tex 31a47c5, the legs
l.17452-17457 and l.17610-17611; proof of eq:interacting-leg-mixed, l.17645-17651). Along a curve
`w ↦ (R(w), Q(w), Q'(w), U(w))` of fine operators, block maps and pair phases with the derivatives
`(R₂, Q₂, Q'₂, U₂)` at `z`, where the fine operator is invertible, and a curve
`w ↦ (R₁(w), Q₁(w), Q'₁(w), U₁(w))` of first-direction derivatives, let `∂H(w)` be the first
derivative `ChamberDirac.terminalFieldMapsDeriv` of the terminal field map along `(R₁, Q₁, Q'₁)(w)`,
with the derivative `X` at `z`, and let `U₁` have the derivative `U₁₂` at `z`. Then the entry
`(k, v)` of the first derivative `(fromRows ∂H ((δ_{U₁} - δ_0) H + δ_U ∂H))ᵀ` of the evaluated leg
has at `z` the derivative
`(fromRows X ((δ_{U₁₂} - δ_0) H + (δ_{U₁} - δ_0) ∂_{B'} H + (δ_{U₂} - δ_0) ∂H + δ_U X))ᵀ k v`,
with `∂_{B'} H` the derivative of `H` along `(R₂, Q₂, Q'₂)`. -/
theorem hasDerivAt_fromRows_terminalFieldMapsDeriv_apply [Finite Q] (fst snd : Q → V)
    (D : Q → ℝ) {R R₁ : ℂ → Matrix (V × s) (V × s) ℂ} {A A₁ : ℂ → Matrix κ (V × s) ℂ}
    {A' A'₁ : ℂ → Matrix (V × s) κ ℂ} {U U₁ : ℂ → Q → ℂ} {R₂ : Matrix (V × s) (V × s) ℂ}
    {A₂ : Matrix κ (V × s) ℂ} {A'₂ X : Matrix (V × s) κ ℂ} {U₂ U₁₂ : Q → ℂ} {z : ℂ} {b : ℝ}
    (hR : HasDerivAt R R₂ z) (hA : HasDerivAt A A₂ z) (hA' : HasDerivAt A' A'₂ z)
    (hU : ∀ q, HasDerivAt (fun w ↦ U w q) (U₂ q) z)
    (hX : HasDerivAt (fun w ↦ terminalFieldMapsDeriv b (R w) (A w) (A' w) (R₁ w) (A₁ w) (A'₁ w))
      X z)
    (hU₁ : ∀ q, HasDerivAt (fun w ↦ U₁ w q) (U₁₂ q) z)
    (hF : IsUnit (terminalFineMaps (R z) (A z) (A' z) b).det) (k : κ) (v : (V × s) ⊕ (Q × s)) :
    HasDerivAt (fun w ↦ (fromRows
        (terminalFieldMapsDeriv b (R w) (A w) (A' w) (R₁ w) (A₁ w) (A'₁ w))
        ((holderQuotient (s := s) fst snd D (U₁ w) -
              holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            terminalFieldMaps (R w) (A w) (A' w) b +
          holderQuotient (s := s) fst snd D (U w) *
            terminalFieldMapsDeriv b (R w) (A w) (A' w) (R₁ w) (A₁ w) (A'₁ w)))ᵀ k v)
      ((fromRows X
        ((holderQuotient (s := s) fst snd D U₁₂ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            terminalFieldMaps (R z) (A z) (A' z) b +
          (holderQuotient (s := s) fst snd D (U₁ z) -
              holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            terminalFieldMapsDeriv b (R z) (A z) (A' z) R₂ A₂ A'₂ +
          (holderQuotient (s := s) fst snd D U₂ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            terminalFieldMapsDeriv b (R z) (A z) (A' z) (R₁ z) (A₁ z) (A'₁ z) +
          holderQuotient (s := s) fst snd D (U z) * X))ᵀ k v) z := by
  have := Fintype.ofFinite Q
  have hH := hasDerivAt_terminalFieldMaps (b := b) hR hA hA' hF
  rcases v with a | r
  · simp only [transpose_apply, fromRows_apply_inl]
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 hX a) k
  · simp only [transpose_apply, fromRows_apply_inr]
    open scoped Matrix.Norms.Elementwise in
    have h := ((((hasDerivAt_holderQuotient (s := s) fst snd D hU₁).sub_const
      (holderQuotient (s := s) fst snd D (0 : Q → ℂ))).matrix_mul hH).add
      ((hasDerivAt_holderQuotient (s := s) fst snd D hU).matrix_mul hX)).congr_deriv
        (add_assoc _ _ _).symm
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h r) k

/-- **The mixed chain majorant of the legs at the terminal field maps for separated directions, a
REDUCTION, with `δ_U S` on the short pairs, the second point of a short pair through its block
distance** (QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-leg-mixed,
l.17498-17503, with the separation hypothesis, l.17505, for barred and unbarred legs, l.17506; the
legs l.17452-17459; proof l.17543-17551, l.17576-17590, l.17610-17618, l.17645-17660). WEAKER THAN
THE PRINT: for a spinor row and a short pair the two positions are one block, so the sum over `k` is
twice the print's sum over `pos(u)`; the separation is taken as the vanishing of the mixed
derivatives of the data (the `t_{c'}`-derivative of the `t_c`-derivative of the fine operator, of
the reverse average and of the phases), as PREMISES. PREMISES, named first: `c ≠ c'`; the leg
substitution `F(u) = pairMap (ev(H(u), δ_{U(u)})) (ev(H̄(u), δ_{Ū(u)}))` on the standard bases, `H`,
`H̄` the terminal field maps of an unbarred datum `(R, Q, Q', U)` and a barred datum
`(R̄, Q̄, Q̄', Ū)` at the same penalty `b`; for `w` near `t_{c'}` the `t_c`-derivatives
`(R₁, Q₁, Q'₁, U₁)(w)` of both data at `t[c' ↦ w]`; the `t_{c'}`-derivatives `(R₂, Q₂, Q'₂, U₂)` of
both data at `t`; the separation; the invertibility of both fine operators at `t`; `g`, `G` as in
`sum_norm_repr_legMixedDeriv_le_of_pairMap`; for each datum at `t` the premises of
`ChamberDirac.sum_norm_fromRows_terminalLegMixedDeriv_apply_le_shortPairs_nearSnd` at its `S`,
`F_B`, `F_{B'}`, `H`, `∂_B Q' = Q'₁(t_{c'})`, `∂_{B'} Q' = Q'₂`, `U(t)`, `∂_B U = U₁(t_{c'})`,
`∂_{B'} U = U₂`. DISCHARGED: the premises `hL`, `hL₂` and their barred forms of
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd`, that is the first entry
derivatives of the evaluated legs near `t_{c'}` (`hasDerivAt_evalMatrix_terminalFieldMaps_apply`,
the fine operator staying invertible there) and their mixed entry derivatives at `t_{c'}`
(`ChamberDirac.hasDerivAt_terminalFieldMapsDeriv_of_separated` and
`hasDerivAt_fromRows_terminalFieldMapsDeriv_apply`). CONCLUSION, with `C_H = 203 M C²`: for every
generator `i`, the premise `hmajM` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at `ε_c = ε`, `ε_{c'} = ε'`,
`P_c⁺ = Pc`, `P_{c'}⁺ = Pc'`, at the coarse site `π'(k, a) = π'(k)` and the positions
`pos(v, a) = pos(v)`. The premise on `δ_U S` is read on the short pairs only (the pair bounds of
eq:interacting-terminal-input concern `d_X < 1`, QED3.tex 31a47c5 l.17413): the row of each short
pair, summed over the fine sites of a unit block `y'`, decays from the block of its first point;
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated` takes the block majorant over all
pairs and is its corollary. The second point of a short pair is read through the distance of the
blocks only: `d(w, w') ≤ 1` for the blocks `w`, `w'` of its two points (the short pairs at the sup
distance include pairs across diagonally adjacent blocks, which are not neighbours of the
six-neighbour relation of the insertion);
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs` takes the second block
equal to the first or a neighbour and is its corollary. -/
theorem sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs_nearSnd
    {C Y : Type*} [DecidableEq C] [Fintype Y] [DecidableEq Y]
    (F : (C → ℂ) → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (G : (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (R Rb : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (A Ab : (C → ℂ) → Matrix κ (V × s) ℂ)
    (A' A'b : (C → ℂ) → Matrix (V × s) κ ℂ) (U Ub : (C → ℂ) → Q → ℂ)
    (R₁ Rb₁ : ℂ → Matrix (V × s) (V × s) ℂ) (A₁ Ab₁ : ℂ → Matrix κ (V × s) ℂ)
    (A'₁ A'b₁ : ℂ → Matrix (V × s) κ ℂ) (U₁ Ub₁ : ℂ → Q → ℂ)
    (R₂ Rb₂ : Matrix (V × s) (V × s) ℂ) (A₂ Ab₂ : Matrix κ (V × s) ℂ)
    (A'₂ A'b₂ : Matrix (V × s) κ ℂ) (U₂ Ub₂ : Q → ℂ)
    (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) (lg : Q → Prop) (D : Q → ℝ) (dY : Y → Y → ℝ)
    (pos : (V × s) ⊕ (Q × s) → Fin 2 → Y) {t : C → ℂ} (c c' : C) (hcc : c ≠ c')
    {γ ε ε' CF b M : ℝ} {nbr : Y → Y → Prop} [DecidableRel nbr] {P P' Pc Pc' : Finset Y}
    (hFP : ∀ u, F u = pairMap
      (evalMatrix (terminalFieldMaps (R u) (A u) (A' u) b)
        (holderQuotient (s := s) fst snd D (U u)))
      (evalMatrix (terminalFieldMaps (Rb u) (Ab u) (A'b u) b)
        (holderQuotient (s := s) fst snd D (Ub u))))
    (hR₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt (fun z ↦ R (update (update t c' w) c z)) (R₁ w) (t c))
    (hA₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt (fun z ↦ A (update (update t c' w) c z)) (A₁ w) (t c))
    (hA'₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ A' (update (update t c' w) c z)) (A'₁ w) (t c))
    (hU₁ : ∀ᶠ w in 𝓝 (t c'), ∀ q,
      HasDerivAt (fun z ↦ U (update (update t c' w) c z) q) (U₁ w q) (t c))
    (hR₂ : HasDerivAt (fun w ↦ R (update t c' w)) R₂ (t c'))
    (hA₂ : HasDerivAt (fun w ↦ A (update t c' w)) A₂ (t c'))
    (hA'₂ : HasDerivAt (fun w ↦ A' (update t c' w)) A'₂ (t c'))
    (hU₂ : ∀ q, HasDerivAt (fun w ↦ U (update t c' w) q) (U₂ q) (t c'))
    (hF₁₂ : HasDerivAt (fun w ↦ terminalFineMapsDeriv b (A (update t c' w)) (A' (update t c' w))
      (R₁ w) (A₁ w) (A'₁ w)) 0 (t c'))
    (hA'₁₂ : HasDerivAt A'₁ 0 (t c')) (hU₁₂ : ∀ q, HasDerivAt (fun w ↦ U₁ w q) 0 (t c'))
    (hFt : IsUnit (terminalFineMaps (R t) (A t) (A' t) b).det)
    (hRb₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ Rb (update (update t c' w) c z)) (Rb₁ w) (t c))
    (hAb₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ Ab (update (update t c' w) c z)) (Ab₁ w) (t c))
    (hA'b₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ A'b (update (update t c' w) c z)) (A'b₁ w) (t c))
    (hUb₁ : ∀ᶠ w in 𝓝 (t c'), ∀ q,
      HasDerivAt (fun z ↦ Ub (update (update t c' w) c z) q) (Ub₁ w q) (t c))
    (hRb₂ : HasDerivAt (fun w ↦ Rb (update t c' w)) Rb₂ (t c'))
    (hAb₂ : HasDerivAt (fun w ↦ Ab (update t c' w)) Ab₂ (t c'))
    (hA'b₂ : HasDerivAt (fun w ↦ A'b (update t c' w)) A'b₂ (t c'))
    (hUb₂ : ∀ q, HasDerivAt (fun w ↦ Ub (update t c' w) q) (Ub₂ q) (t c'))
    (hFb₁₂ : HasDerivAt (fun w ↦ terminalFineMapsDeriv b (Ab (update t c' w))
      (A'b (update t c' w)) (Rb₁ w) (Ab₁ w) (A'b₁ w)) 0 (t c'))
    (hA'b₁₂ : HasDerivAt A'b₁ 0 (t c')) (hUb₁₂ : ∀ q, HasDerivAt (fun w ↦ Ub₁ w q) 0 (t c'))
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
    (hP : P ⊆ Pc) (hP' : P' ⊆ Pc') (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hC : 1 ≤ CF) (hM : 1 ≤ M)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hDs : ∀ q, ¬ lg q → 0 < D q)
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
    (hUBs : ∀ q, ¬ lg q → ‖U₁ (t c') q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pc then 1 else 0))
    (hUB's : ∀ q, ¬ lg q → ‖U₂ q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pc' then 1 else 0))
    (hUl : ∀ q, lg q → ‖U t q‖ ≤ 4 / 3)
    (hUBl : ∀ q, lg q → ‖U₁ (t c') q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pc then 1 else 0))
    (hUB'l : ∀ q, lg q → ‖U₂ q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0))
    (hSb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hδSb : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D (Ub t) * terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b)
        r e‖ ≤ CF * Real.exp (-(γ * dY (πV (fst r.1)) y')))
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
    (hUBbs : ∀ q, ¬ lg q → ‖Ub₁ (t c') q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pc then 1 else 0))
    (hUBb's : ∀ q, ¬ lg q → ‖Ub₂ q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pc' then 1 else 0))
    (hUbl : ∀ q, lg q → ‖Ub t q‖ ≤ 4 / 3)
    (hUBbl : ∀ q, lg q → ‖Ub₁ (t c') q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pc then 1 else 0))
    (hUBb'l : ∀ q, lg q → ‖Ub₂ q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0))
    (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Y) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
      (203 * M * CF ^ 2) ^ 2 * ε * ε' * ∑ k, ∑ z ∈ Pc, ∑ z' ∈ Pc',
        (Real.exp (-(γ * dY (pos (ofLex i).1 k) z)) * Real.exp (-(γ * dY z z')) *
            Real.exp (-(γ * dY z' y')) +
          Real.exp (-(γ * dY (pos (ofLex i).1 k) z')) * Real.exp (-(γ * dY z' z)) *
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
  refine sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd F g G R Rb A Ab A'
    A'b U Ub (fun w ↦ (fromRows (terminalFieldMapsDeriv b (R (update t c' w)) (A (update t c' w))
        (A' (update t c' w)) (R₁ w) (A₁ w) (A'₁ w))
      ((holderQuotient (s := s) fst snd D (U₁ w) -
            holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          terminalFieldMaps (R (update t c' w)) (A (update t c' w)) (A' (update t c' w)) b +
        holderQuotient (s := s) fst snd D (U (update t c' w)) *
          terminalFieldMapsDeriv b (R (update t c' w)) (A (update t c' w)) (A' (update t c' w))
            (R₁ w) (A₁ w) (A'₁ w)))ᵀ)
    (fun w ↦ (fromRows (terminalFieldMapsDeriv b (Rb (update t c' w)) (Ab (update t c' w))
        (A'b (update t c' w)) (Rb₁ w) (Ab₁ w) (A'b₁ w))
      ((holderQuotient (s := s) fst snd D (Ub₁ w) -
            holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          terminalFieldMaps (Rb (update t c' w)) (Ab (update t c' w)) (A'b (update t c' w)) b +
        holderQuotient (s := s) fst snd D (Ub (update t c' w)) *
          terminalFieldMapsDeriv b (Rb (update t c' w)) (Ab (update t c' w))
            (A'b (update t c' w)) (Rb₁ w) (Ab₁ w) (A'b₁ w)))ᵀ)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ πV π' fst snd lg D dY pos c c' hFP ?_ ?_ ?_ ?_ hg hG hd0
    hdYtri hγ hγ1 hnbr hnbrd hP hP' hε hε' hC hM hb0 hb1 hDs hsnd hDl hpos₁ hposs hposl hS hδS hH
    hFB hFB' hQ'B hQ'B' hUBs hUB's hUl hUBl hUB'l hSb hδSb hHb hFBb hFBb' hQ'Bb hQ'Bb' hUBbs hUBb's
    hUbl hUBbl hUBb'l i y'
  · filter_upwards [hR₁, hA₁, hA'₁, hU₁, hFw] with w hRw hAw hA'w hUw hFw' k v
    have h := hasDerivAt_evalMatrix_terminalFieldMaps_apply fst snd D hRw hAw hA'w
      (by simpa only [hu] using hFw') hUw k v
    simp only [hu] at h
    exact h
  · filter_upwards [hRb₁, hAb₁, hA'b₁, hUb₁, hFbw] with w hRw hAw hA'w hUw hFw' k v
    have h := hasDerivAt_evalMatrix_terminalFieldMaps_apply fst snd D hRw hAw hA'w
      (by simpa only [hu] using hFw') hUw k v
    simp only [hu] at h
    exact h
  · intro k v
    have h := hasDerivAt_fromRows_terminalFieldMapsDeriv_apply (U₁₂ := 0) fst snd D hR₂ hA₂
      hA'₂ hU₂ (hasDerivAt_terminalFieldMapsDeriv_of_separated hR₂ hA₂ hA'₂ hF₁₂ hA'₁₂ hFt₀)
      hU₁₂ hFt₀ k v
    simp only [update_eq_self, sub_self, Matrix.zero_mul, zero_add] at h
    exact h
  · intro k v
    have h := hasDerivAt_fromRows_terminalFieldMapsDeriv_apply (U₁₂ := 0) fst snd D hRb₂ hAb₂
      hA'b₂ hUb₂ (hasDerivAt_terminalFieldMapsDeriv_of_separated hRb₂ hAb₂ hA'b₂ hFb₁₂ hA'b₁₂
        hFbt₀) hUb₁₂ hFbt₀ k v
    simp only [update_eq_self, sub_self, Matrix.zero_mul, zero_add] at h
    exact h

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 2, ruling 451): use
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs_nearSnd`.
**The mixed chain majorant of the legs at the terminal field maps for separated directions, a
REDUCTION, with `δ_U S` on the short pairs** (QED3.tex 31a47c5 prop:interacting-local-insertions,
eq:interacting-leg-mixed, l.17498-17503, with the separation hypothesis, l.17505, for barred and
unbarred legs, l.17506; the legs l.17452-17459; proof l.17543-17551, l.17576-17590, l.17610-17618,
l.17645-17660). WEAKER THAN THE PRINT: for a spinor row and a short pair the two positions are one
block, so the sum over `k` is twice the print's sum over `pos(u)`; the separation is taken as the
vanishing of the mixed derivatives of the data (the `t_{c'}`-derivative of the `t_c`-derivative of
the fine operator, of the reverse average and of the phases), as PREMISES. PREMISES, named first:
`c ≠ c'`; the leg substitution `F(u) = pairMap (ev(H(u), δ_{U(u)})) (ev(H̄(u), δ_{Ū(u)}))` on the
standard bases, `H`, `H̄` the terminal field maps of an unbarred datum `(R, Q, Q', U)` and a barred
datum `(R̄, Q̄, Q̄', Ū)` at the same penalty `b`; for `w` near `t_{c'}` the `t_c`-derivatives
`(R₁, Q₁, Q'₁, U₁)(w)` of both data at `t[c' ↦ w]`; the `t_{c'}`-derivatives `(R₂, Q₂, Q'₂, U₂)` of
both data at `t`; the separation; the invertibility of both fine operators at `t`; `g`, `G` as in
`sum_norm_repr_legMixedDeriv_le_of_pairMap`; for each datum at `t` the premises of
`ChamberDirac.sum_norm_fromRows_terminalLegMixedDeriv_apply_le_shortPairs` at its `S`, `F_B`,
`F_{B'}`, `H`, `∂_B Q' = Q'₁(t_{c'})`, `∂_{B'} Q' = Q'₂`, `U(t)`, `∂_B U = U₁(t_{c'})`,
`∂_{B'} U = U₂`. DISCHARGED: the premises `hL`, `hL₂` and their barred forms of
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_shortPairs`, that is the first entry
derivatives of the evaluated legs near `t_{c'}` (`hasDerivAt_evalMatrix_terminalFieldMaps_apply`,
the fine operator staying invertible there) and their mixed entry derivatives at `t_{c'}`
(`ChamberDirac.hasDerivAt_terminalFieldMapsDeriv_of_separated` and
`hasDerivAt_fromRows_terminalFieldMapsDeriv_apply`). CONCLUSION, with `C_H = 203 M C²`: for every
generator `i`, the premise `hmajM` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at `ε_c = ε`, `ε_{c'} = ε'`,
`P_c⁺ = Pc`, `P_{c'}⁺ = Pc'`, at the coarse site `π'(k, a) = π'(k)` and the positions
`pos(v, a) = pos(v)`. The premise on `δ_U S` is read on the short pairs only (the pair bounds of
eq:interacting-terminal-input concern `d_X < 1`, QED3.tex 31a47c5 l.17413): the row of each short
pair, summed over the fine sites of a unit block `y'`, decays from the block of its first point;
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated` takes the block majorant over all
pairs and is its corollary. A corollary of
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs_nearSnd`, which reads
the second point of a short pair through its block distance only. -/
theorem sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs {C Y : Type*}
    [DecidableEq C] [Fintype Y] [DecidableEq Y]
    (F : (C → ℂ) → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (G : (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (R Rb : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (A Ab : (C → ℂ) → Matrix κ (V × s) ℂ)
    (A' A'b : (C → ℂ) → Matrix (V × s) κ ℂ) (U Ub : (C → ℂ) → Q → ℂ)
    (R₁ Rb₁ : ℂ → Matrix (V × s) (V × s) ℂ) (A₁ Ab₁ : ℂ → Matrix κ (V × s) ℂ)
    (A'₁ A'b₁ : ℂ → Matrix (V × s) κ ℂ) (U₁ Ub₁ : ℂ → Q → ℂ)
    (R₂ Rb₂ : Matrix (V × s) (V × s) ℂ) (A₂ Ab₂ : Matrix κ (V × s) ℂ)
    (A'₂ A'b₂ : Matrix (V × s) κ ℂ) (U₂ Ub₂ : Q → ℂ)
    (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) (lg : Q → Prop) (D : Q → ℝ) (dY : Y → Y → ℝ)
    (pos : (V × s) ⊕ (Q × s) → Fin 2 → Y) {t : C → ℂ} (c c' : C) (hcc : c ≠ c')
    {γ ε ε' CF b M : ℝ} {nbr : Y → Y → Prop} [DecidableRel nbr] {P P' Pc Pc' : Finset Y}
    (hFP : ∀ u, F u = pairMap
      (evalMatrix (terminalFieldMaps (R u) (A u) (A' u) b)
        (holderQuotient (s := s) fst snd D (U u)))
      (evalMatrix (terminalFieldMaps (Rb u) (Ab u) (A'b u) b)
        (holderQuotient (s := s) fst snd D (Ub u))))
    (hR₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt (fun z ↦ R (update (update t c' w) c z)) (R₁ w) (t c))
    (hA₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt (fun z ↦ A (update (update t c' w) c z)) (A₁ w) (t c))
    (hA'₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ A' (update (update t c' w) c z)) (A'₁ w) (t c))
    (hU₁ : ∀ᶠ w in 𝓝 (t c'), ∀ q,
      HasDerivAt (fun z ↦ U (update (update t c' w) c z) q) (U₁ w q) (t c))
    (hR₂ : HasDerivAt (fun w ↦ R (update t c' w)) R₂ (t c'))
    (hA₂ : HasDerivAt (fun w ↦ A (update t c' w)) A₂ (t c'))
    (hA'₂ : HasDerivAt (fun w ↦ A' (update t c' w)) A'₂ (t c'))
    (hU₂ : ∀ q, HasDerivAt (fun w ↦ U (update t c' w) q) (U₂ q) (t c'))
    (hF₁₂ : HasDerivAt (fun w ↦ terminalFineMapsDeriv b (A (update t c' w)) (A' (update t c' w))
      (R₁ w) (A₁ w) (A'₁ w)) 0 (t c'))
    (hA'₁₂ : HasDerivAt A'₁ 0 (t c')) (hU₁₂ : ∀ q, HasDerivAt (fun w ↦ U₁ w q) 0 (t c'))
    (hFt : IsUnit (terminalFineMaps (R t) (A t) (A' t) b).det)
    (hRb₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ Rb (update (update t c' w) c z)) (Rb₁ w) (t c))
    (hAb₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ Ab (update (update t c' w) c z)) (Ab₁ w) (t c))
    (hA'b₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ A'b (update (update t c' w) c z)) (A'b₁ w) (t c))
    (hUb₁ : ∀ᶠ w in 𝓝 (t c'), ∀ q,
      HasDerivAt (fun z ↦ Ub (update (update t c' w) c z) q) (Ub₁ w q) (t c))
    (hRb₂ : HasDerivAt (fun w ↦ Rb (update t c' w)) Rb₂ (t c'))
    (hAb₂ : HasDerivAt (fun w ↦ Ab (update t c' w)) Ab₂ (t c'))
    (hA'b₂ : HasDerivAt (fun w ↦ A'b (update t c' w)) A'b₂ (t c'))
    (hUb₂ : ∀ q, HasDerivAt (fun w ↦ Ub (update t c' w) q) (Ub₂ q) (t c'))
    (hFb₁₂ : HasDerivAt (fun w ↦ terminalFineMapsDeriv b (Ab (update t c' w))
      (A'b (update t c' w)) (Rb₁ w) (Ab₁ w) (A'b₁ w)) 0 (t c'))
    (hA'b₁₂ : HasDerivAt A'b₁ 0 (t c')) (hUb₁₂ : ∀ q, HasDerivAt (fun w ↦ Ub₁ w q) 0 (t c'))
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
    (hP : P ⊆ Pc) (hP' : P' ⊆ Pc') (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hC : 1 ≤ CF) (hM : 1 ≤ M)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hDs : ∀ q, ¬ lg q → 0 < D q)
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
    (hUBs : ∀ q, ¬ lg q → ‖U₁ (t c') q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pc then 1 else 0))
    (hUB's : ∀ q, ¬ lg q → ‖U₂ q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pc' then 1 else 0))
    (hUl : ∀ q, lg q → ‖U t q‖ ≤ 4 / 3)
    (hUBl : ∀ q, lg q → ‖U₁ (t c') q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pc then 1 else 0))
    (hUB'l : ∀ q, lg q → ‖U₂ q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0))
    (hSb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hδSb : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D (Ub t) * terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b)
        r e‖ ≤ CF * Real.exp (-(γ * dY (πV (fst r.1)) y')))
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
    (hUBbs : ∀ q, ¬ lg q → ‖Ub₁ (t c') q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pc then 1 else 0))
    (hUBb's : ∀ q, ¬ lg q → ‖Ub₂ q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pc' then 1 else 0))
    (hUbl : ∀ q, lg q → ‖Ub t q‖ ≤ 4 / 3)
    (hUBbl : ∀ q, lg q → ‖Ub₁ (t c') q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pc then 1 else 0))
    (hUBb'l : ∀ q, lg q → ‖Ub₂ q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0))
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
  exact sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs_nearSnd F g G R
    Rb A Ab A' A'b U Ub R₁ Rb₁ A₁ Ab₁ A'₁ A'b₁ U₁ Ub₁ R₂ Rb₂ A₂ Ab₂ A'₂ A'b₂ U₂ Ub₂ πV π' fst snd lg
    D dY pos c c' hcc hFP hR₁ hA₁ hA'₁ hU₁ hR₂ hA₂ hA'₂ hU₂ hF₁₂ hA'₁₂ hU₁₂ hFt hRb₁ hAb₁ hA'b₁ hUb₁
    hRb₂ hAb₂ hA'b₂ hUb₂ hFb₁₂ hA'b₁₂ hUb₁₂ hFbt hg hG hd0 hdYtri hγ hγ1 hnbr hnbrd hP hP' hε hε' hC
    hM hb0 hb1 hDs hsnd' hDl hpos₁ hposs hposl hS hδS hH hFB hFB' hQ'B hQ'B' hUBs hUB's hUl hUBl
    hUB'l hSb hδSb hHb hFBb hFBb' hQ'Bb hQ'Bb' hUBbs hUBb's hUbl hUBbl hUBb'l i y'

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 1, ruling 446): use
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs_nearSnd`
(the satisfiable twin; `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs`
is itself FINDING-2-marked, ruling 472).
**The mixed chain majorant of the legs at the terminal field maps for separated directions, a
REDUCTION** (QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-leg-mixed,
l.17498-17503, with the separation hypothesis, l.17505, for barred and unbarred legs, l.17506; the
legs l.17452-17459; proof l.17543-17551, l.17576-17590, l.17610-17618, l.17645-17660). WEAKER THAN
THE PRINT: for a spinor row and a short pair the two positions are one block, so the sum over `k`
is twice the print's sum over `pos(u)`; the separation is taken as the vanishing of the mixed
derivatives of the data (the `t_{c'}`-derivative of the `t_c`-derivative of the fine operator, of
the reverse average and of the phases), as PREMISES. PREMISES, named first: `c ≠ c'`; the leg
substitution `F(u) = pairMap (ev(H(u), δ_{U(u)})) (ev(H̄(u), δ_{Ū(u)}))` on the standard bases, `H`,
`H̄` the terminal field maps of an unbarred datum `(R, Q, Q', U)` and a barred datum
`(R̄, Q̄, Q̄', Ū)` at the same penalty `b`; for `w` near `t_{c'}` the `t_c`-derivatives
`(R₁, Q₁, Q'₁, U₁)(w)` of both data at `t[c' ↦ w]`; the `t_{c'}`-derivatives `(R₂, Q₂, Q'₂, U₂)` of
both data at `t`; the separation; the invertibility of both fine operators at `t`; `g`, `G` as in
`sum_norm_repr_legMixedDeriv_le_of_pairMap`; for each datum at `t` the premises of
`ChamberDirac.sum_norm_fromRows_terminalLegMixedDeriv_apply_le` at its `S`, `F_B`, `F_{B'}`, `H`,
`∂_B Q' = Q'₁(t_{c'})`, `∂_{B'} Q' = Q'₂`, `U(t)`, `∂_B U = U₁(t_{c'})`, `∂_{B'} U = U₂`.
DISCHARGED: the premises `hL`, `hL₂` and their barred forms of
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps`, that is the first entry derivatives of the
evaluated legs near `t_{c'}` (`hasDerivAt_evalMatrix_terminalFieldMaps_apply`, the fine operator
staying invertible there) and their mixed entry derivatives at `t_{c'}`
(`ChamberDirac.hasDerivAt_terminalFieldMapsDeriv_of_separated` and
`hasDerivAt_fromRows_terminalFieldMapsDeriv_apply`). CONCLUSION, with `C_H = 203 M C²`: for every
generator `i`, the premise `hmajM` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at `ε_c = ε`, `ε_{c'} = ε'`,
`P_c⁺ = Pc`, `P_{c'}⁺ = Pc'`, at the coarse site `π'(k, a) = π'(k)` and the positions
`pos(v, a) = pos(v)`. A corollary of
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs`, which reads `δ_U S`
on the short pairs only (the proof never reads a long row of `δ_U S`). -/
theorem sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated {C Y : Type*}
    [DecidableEq C] [Fintype Y] [DecidableEq Y]
    (F : (C → ℂ) → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (G : (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (R Rb : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (A Ab : (C → ℂ) → Matrix κ (V × s) ℂ)
    (A' A'b : (C → ℂ) → Matrix (V × s) κ ℂ) (U Ub : (C → ℂ) → Q → ℂ)
    (R₁ Rb₁ : ℂ → Matrix (V × s) (V × s) ℂ) (A₁ Ab₁ : ℂ → Matrix κ (V × s) ℂ)
    (A'₁ A'b₁ : ℂ → Matrix (V × s) κ ℂ) (U₁ Ub₁ : ℂ → Q → ℂ)
    (R₂ Rb₂ : Matrix (V × s) (V × s) ℂ) (A₂ Ab₂ : Matrix κ (V × s) ℂ)
    (A'₂ A'b₂ : Matrix (V × s) κ ℂ) (U₂ Ub₂ : Q → ℂ)
    (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) (lg : Q → Prop) (D : Q → ℝ) (dY : Y → Y → ℝ)
    (pos : (V × s) ⊕ (Q × s) → Fin 2 → Y) {t : C → ℂ} (c c' : C) (hcc : c ≠ c')
    {γ ε ε' CF b M : ℝ} {nbr : Y → Y → Prop} [DecidableRel nbr] {P P' Pc Pc' : Finset Y}
    (hFP : ∀ u, F u = pairMap
      (evalMatrix (terminalFieldMaps (R u) (A u) (A' u) b)
        (holderQuotient (s := s) fst snd D (U u)))
      (evalMatrix (terminalFieldMaps (Rb u) (Ab u) (A'b u) b)
        (holderQuotient (s := s) fst snd D (Ub u))))
    (hR₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt (fun z ↦ R (update (update t c' w) c z)) (R₁ w) (t c))
    (hA₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt (fun z ↦ A (update (update t c' w) c z)) (A₁ w) (t c))
    (hA'₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ A' (update (update t c' w) c z)) (A'₁ w) (t c))
    (hU₁ : ∀ᶠ w in 𝓝 (t c'), ∀ q,
      HasDerivAt (fun z ↦ U (update (update t c' w) c z) q) (U₁ w q) (t c))
    (hR₂ : HasDerivAt (fun w ↦ R (update t c' w)) R₂ (t c'))
    (hA₂ : HasDerivAt (fun w ↦ A (update t c' w)) A₂ (t c'))
    (hA'₂ : HasDerivAt (fun w ↦ A' (update t c' w)) A'₂ (t c'))
    (hU₂ : ∀ q, HasDerivAt (fun w ↦ U (update t c' w) q) (U₂ q) (t c'))
    (hF₁₂ : HasDerivAt (fun w ↦ terminalFineMapsDeriv b (A (update t c' w)) (A' (update t c' w))
      (R₁ w) (A₁ w) (A'₁ w)) 0 (t c'))
    (hA'₁₂ : HasDerivAt A'₁ 0 (t c')) (hU₁₂ : ∀ q, HasDerivAt (fun w ↦ U₁ w q) 0 (t c'))
    (hFt : IsUnit (terminalFineMaps (R t) (A t) (A' t) b).det)
    (hRb₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ Rb (update (update t c' w) c z)) (Rb₁ w) (t c))
    (hAb₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ Ab (update (update t c' w) c z)) (Ab₁ w) (t c))
    (hA'b₁ : ∀ᶠ w in 𝓝 (t c'),
      HasDerivAt (fun z ↦ A'b (update (update t c' w) c z)) (A'b₁ w) (t c))
    (hUb₁ : ∀ᶠ w in 𝓝 (t c'), ∀ q,
      HasDerivAt (fun z ↦ Ub (update (update t c' w) c z) q) (Ub₁ w q) (t c))
    (hRb₂ : HasDerivAt (fun w ↦ Rb (update t c' w)) Rb₂ (t c'))
    (hAb₂ : HasDerivAt (fun w ↦ Ab (update t c' w)) Ab₂ (t c'))
    (hA'b₂ : HasDerivAt (fun w ↦ A'b (update t c' w)) A'b₂ (t c'))
    (hUb₂ : ∀ q, HasDerivAt (fun w ↦ Ub (update t c' w) q) (Ub₂ q) (t c'))
    (hFb₁₂ : HasDerivAt (fun w ↦ terminalFineMapsDeriv b (Ab (update t c' w))
      (A'b (update t c' w)) (Rb₁ w) (Ab₁ w) (A'b₁ w)) 0 (t c'))
    (hA'b₁₂ : HasDerivAt A'b₁ 0 (t c')) (hUb₁₂ : ∀ q, HasDerivAt (fun w ↦ Ub₁ w q) 0 (t c'))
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
    (hP : P ⊆ Pc) (hP' : P' ⊆ Pc') (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hC : 1 ≤ CF) (hM : 1 ≤ M)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hDs : ∀ q, ¬ lg q → 0 < D q)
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
    (hUBs : ∀ q, ¬ lg q → ‖U₁ (t c') q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pc then 1 else 0))
    (hUB's : ∀ q, ¬ lg q → ‖U₂ q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pc' then 1 else 0))
    (hUl : ∀ q, lg q → ‖U t q‖ ≤ 4 / 3)
    (hUBl : ∀ q, lg q → ‖U₁ (t c') q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pc then 1 else 0))
    (hUB'l : ∀ q, lg q → ‖U₂ q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0))
    (hSb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hδSb : ∀ y y', blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D (Ub t) * terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b)
        y y' ≤ CF * Real.exp (-(γ * dY y y')))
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
    (hUBbs : ∀ q, ¬ lg q → ‖Ub₁ (t c') q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pc then 1 else 0))
    (hUBb's : ∀ q, ¬ lg q → ‖Ub₂ q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pc' then 1 else 0))
    (hUbl : ∀ q, lg q → ‖Ub t q‖ ≤ 4 / 3)
    (hUBbl : ∀ q, lg q → ‖Ub₁ (t c') q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pc then 1 else 0))
    (hUBb'l : ∀ q, lg q → ‖Ub₂ q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0))
    (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Y) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (G (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
      (203 * M * CF ^ 2) ^ 2 * ε * ε' * ∑ k, ∑ z ∈ Pc, ∑ z' ∈ Pc',
        (Real.exp (-(γ * dY (pos (ofLex i).1 k) z)) * Real.exp (-(γ * dY z z')) *
            Real.exp (-(γ * dY z' y')) +
          Real.exp (-(γ * dY (pos (ofLex i).1 k) z')) * Real.exp (-(γ * dY z' z)) *
            Real.exp (-(γ * dY z y'))) := by
  exact sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs F g G R Rb A Ab
    A' A'b U Ub R₁ Rb₁ A₁ Ab₁ A'₁ A'b₁ U₁ Ub₁ R₂ Rb₂ A₂ Ab₂ A'₂ A'b₂ U₂ Ub₂ πV π' fst snd lg D dY
    pos c c' hcc hFP hR₁ hA₁ hA'₁ hU₁ hR₂ hA₂ hA'₂ hU₂ hF₁₂ hA'₁₂ hU₁₂ hFt hRb₁ hAb₁ hA'b₁ hUb₁ hRb₂
    hAb₂ hA'b₂ hUb₂ hFb₁₂ hA'b₁₂ hUb₁₂ hFbt hg hG hd0 hdYtri hγ hγ1 hnbr hnbrd hP hP' hε hε' hC hM
    hb0 hb1 hDs hsnd hDl hpos₁ hposs hposl hS
    (fun r _ y' ↦ (sum_norm_le_blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D (U t) * terminalPropagatorMaps (R t) (A t) (A' t) b)
      (a := r) rfl y').trans (hδS _ y'))
    hH hFB hFB' hQ'B hQ'B' hUBs hUB's hUl hUBl hUB'l hSb
    (fun r _ y' ↦ (sum_norm_le_blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D (Ub t) * terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b)
      (a := r) rfl y').trans (hδSb _ y'))
    hHb hFBb hFBb' hQ'Bb hQ'Bb' hUBbs hUBb's hUbl hUBbl hUBb'l i y'

end AbelianGauge

/-- info:
'AbelianGauge.sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs

/-- info:
'AbelianGauge.sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs_nearSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs_nearSnd
