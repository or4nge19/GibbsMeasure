/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionLegMixedEntries
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistDeriv

/-!
# The leg premises of the differentiated tree norms on the coarse torus

QED3.tex 31a47c5, prop:interacting-local-insertions (eq:interacting-leg-first,
eq:interacting-leg-mixed, l.17494-17503) and the lattice sum (l.17443-17447), as used in the proof
of prop:interacting-differentiated-norms (l.18551-18761).

* `AbelianGauge.sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps`: the
  premises `hmaj`, `hmaj'`, `hmajM` and `hsumY` of
  `treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport`, in its text, at the evaluated
  legs of the terminal field maps of an unbarred and a barred datum on the coarse torus `(ℤ/N)³`
  with the periodic sup distance, as one statement, a REDUCTION.

## Old forms

Statements whose premises are jointly unsatisfiable at the stop (FINDING 1, ruling 446; FINDING 2,
ruling 451; final twins named after ruling 472), each with the twin to use:

* `sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps`:
  `sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_nearSnd`.
* `sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_shortPairs`:
  `sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_nearSnd`.
-/

@[expose] public section

noncomputable section

open Filter Function Finset Matrix ExteriorAlgebra AffineSignedPerm ChamberDirac Topology

namespace AbelianGauge

variable {V s κ Q : Type*} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s] [Fintype κ]
  [Fintype Q]

/-- **The leg premises and the lattice sum of the differentiated tree norms on the coarse torus, a
REDUCTION, with `δ_U S` on the short pairs, the second point of a short pair through its block
distance** (QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-leg-first and
eq:interacting-leg-mixed, l.17494-17503, for barred and unbarred legs, l.17506; the lattice sum
l.17443-17447; used in the proof of prop:interacting-differentiated-norms, l.18551-18761). WEAKER
THAN THE PRINT: as `sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd` and
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs_nearSnd` (the two
positions of a spinor row and of a short pair are one block, counted twice; the separation of the
data is a premise). PREMISES, named first: those of
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs_nearSnd` on the coarse
torus `(ℤ/N)³` with the periodic sup distance and `0 < γ`, and the `t_{c'}`-derivative `g'` of the
leg substitution at `t` (the premise `hF'` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport`). DISCHARGED: the distance premises
(`ZMod.torusSupDist_self`, `ZMod.torusSupDist_triangle`), the `t_c`-derivatives of the data and of
the leg substitution at `t` from those near `t_{c'}`, and the lattice sum
(`LatticeGauge.sum_exp_neg_mul_torusSupDist_le` at `γ/2`). CONCLUSION, with `C_H = 203 M C²`,
`ε_c = ε`, `ε_{c'} = ε'`, `P_c⁺ = Pc`, `P_{c'}⁺ = Pc'`, the coarse site `π'(k, a) = π'(k)`, the
positions `pos(v, a) = pos(v)`, `d = torusSupDist` and `s_F = (24/γ)³`: for every generator, so on
every support, the premises `hmaj`, `hmaj'`, `hmajM` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport`, and its premise `hsumY`. The
premise on `δ_U S` is read on the short pairs only (the pair bounds of eq:interacting-terminal-input
concern `d_X < 1`, QED3.tex 31a47c5 l.17413): the row of each short pair, summed over the fine sites
of a unit block `y'`, decays from the block of its first point;
`sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps` takes the block
majorant over all pairs and is its corollary. The second point of a short pair is read through the
distance of the blocks only: `d(w, w') ≤ 1` for the blocks `w`, `w'` of its two points (the short
pairs at the sup distance include pairs across diagonally adjacent blocks, which are not neighbours
of the six-neighbour relation of the insertion);
`sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_shortPairs` takes the
second block equal to the first or a neighbour and is its corollary. -/
theorem sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_nearSnd
    {C : Type*} [DecidableEq C] {N : ℕ} [NeZero N]
    (F : (C → ℂ) → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (G : (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g' : (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (R Rb : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (A Ab : (C → ℂ) → Matrix κ (V × s) ℂ)
    (A' A'b : (C → ℂ) → Matrix (V × s) κ ℂ) (U Ub : (C → ℂ) → Q → ℂ)
    (R₁ Rb₁ : ℂ → Matrix (V × s) (V × s) ℂ) (A₁ Ab₁ : ℂ → Matrix κ (V × s) ℂ)
    (A'₁ A'b₁ : ℂ → Matrix (V × s) κ ℂ) (U₁ Ub₁ : ℂ → Q → ℂ)
    (R₂ Rb₂ : Matrix (V × s) (V × s) ℂ) (A₂ Ab₂ : Matrix κ (V × s) ℂ)
    (A'₂ A'b₂ : Matrix (V × s) κ ℂ) (U₂ Ub₂ : Q → ℂ)
    (πV : V → Fin 3 → ZMod N) (π' : κ → Fin 3 → ZMod N) (fst snd : Q → V) (lg : Q → Prop)
    (D : Q → ℝ) (pos : (V × s) ⊕ (Q × s) → Fin 2 → Fin 3 → ZMod N) {t : C → ℂ} (c c' : C)
    (hcc : c ≠ c')
    {γ ε ε' CF b M : ℝ} {nbr : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → Prop}
    [DecidableRel nbr] {P P' Pc Pc' : Finset (Fin 3 → ZMod N)}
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
    (hF' : ∀ i j, HasDerivAt (fun w ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (F (update t c' w) (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g' (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j) (t c'))
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hnbrd : ∀ z z', nbr z z' → (ZMod.torusSupDist z z' : ℝ) ≤ 1)
    (hP : P ⊆ Pc) (hP' : P' ⊆ Pc') (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hC : 1 ≤ CF) (hM : 1 ≤ M)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → (ZMod.torusSupDist (πV (fst q)) (πV (snd q)) : ℝ) ≤ 1)
    (hDl : ∀ q, lg q → 1 ≤ D q) (hpos₁ : ∀ a k, pos (Sum.inl a) k = πV a.1)
    (hposs : ∀ r, ¬ lg r.1 → ∀ k, pos (Sum.inr r) k = πV (fst r.1))
    (hposl : ∀ r, lg r.1 → pos (Sum.inr r) 0 = πV (fst r.1) ∧ pos (Sum.inr r) 1 = πV (snd r.1))
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalPropagatorMaps (R t) (A t) (A' t) b) y y' ≤
        CF * Real.exp (-(γ * (ZMod.torusSupDist y y' : ℝ))))
    (hδS : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D (U t) * terminalPropagatorMaps (R t) (A t) (A' t) b)
        r e‖ ≤ CF * Real.exp (-(γ * (ZMod.torusSupDist (πV (fst r.1)) y' : ℝ))))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π'
      (terminalFieldMaps (R t) (A t) (A' t) b) y y' ≤
        CF * Real.exp (-(γ * (ZMod.torusSupDist y y' : ℝ))))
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
      (terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b) y y' ≤
        CF * Real.exp (-(γ * (ZMod.torusSupDist y y' : ℝ))))
    (hδSb : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D (Ub t) * terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b)
        r e‖ ≤ CF * Real.exp (-(γ * (ZMod.torusSupDist (πV (fst r.1)) y' : ℝ))))
    (hHb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π'
      (terminalFieldMaps (Rb t) (Ab t) (A'b t) b) y y' ≤
        CF * Real.exp (-(γ * (ZMod.torusSupDist y y' : ℝ))))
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
    (hUBb'l : ∀ q, lg q → ‖Ub₂ q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0)) :
    (∀ (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
        ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
          (g (t c') (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
        203 * M * CF ^ 2 * ε * ∑ k, ∑ z ∈ Pc,
          Real.exp (-(γ * (ZMod.torusSupDist (pos (ofLex i).1 k) z : ℝ))) *
            Real.exp (-(γ * (ZMod.torusSupDist z y' : ℝ)))) ∧
    (∀ (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
        ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
          (g' (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
        203 * M * CF ^ 2 * ε' * ∑ k, ∑ z ∈ Pc',
          Real.exp (-(γ * (ZMod.torusSupDist (pos (ofLex i).1 k) z : ℝ))) *
            Real.exp (-(γ * (ZMod.torusSupDist z y' : ℝ)))) ∧
    (∀ (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
        ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
          (G (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
        (203 * M * CF ^ 2) ^ 2 * ε * ε' * ∑ k, ∑ z ∈ Pc, ∑ z' ∈ Pc',
          (Real.exp (-(γ * (ZMod.torusSupDist (pos (ofLex i).1 k) z : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z z' : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z' y' : ℝ))) +
            Real.exp (-(γ * (ZMod.torusSupDist (pos (ofLex i).1 k) z' : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z' z : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z y' : ℝ))))) ∧
    ∀ x : Fin 3 → ZMod N,
      ∑ y, Real.exp (-(γ / 2 * (ZMod.torusSupDist x y : ℝ))) ≤ (24 / γ) ^ 3 := by
  have hd0 : ∀ y : Fin 3 → ZMod N, (ZMod.torusSupDist y y : ℝ) = 0 := fun y ↦ by
    rw [ZMod.torusSupDist_self, Nat.cast_zero]
  have hdYtri : ∀ x y z : Fin 3 → ZMod N, (ZMod.torusSupDist x z : ℝ) ≤
      (ZMod.torusSupDist x y : ℝ) + (ZMod.torusSupDist y z : ℝ) := fun x y z ↦ by
    rw [← Nat.cast_add, Nat.cast_le]
    exact ZMod.torusSupDist_triangle x y z
  have hRc : HasDerivAt (fun z ↦ R (update t c z)) (R₁ (t c')) (t c) := by
    simpa only [update_eq_self] using hR₁.self_of_nhds
  have hAc : HasDerivAt (fun z ↦ A (update t c z)) (A₁ (t c')) (t c) := by
    simpa only [update_eq_self] using hA₁.self_of_nhds
  have hA'c : HasDerivAt (fun z ↦ A' (update t c z)) (A'₁ (t c')) (t c) := by
    simpa only [update_eq_self] using hA'₁.self_of_nhds
  have hUc : ∀ q, HasDerivAt (fun z ↦ U (update t c z) q) (U₁ (t c') q) (t c) := by
    simpa only [update_eq_self] using hU₁.self_of_nhds
  have hRbc : HasDerivAt (fun z ↦ Rb (update t c z)) (Rb₁ (t c')) (t c) := by
    simpa only [update_eq_self] using hRb₁.self_of_nhds
  have hAbc : HasDerivAt (fun z ↦ Ab (update t c z)) (Ab₁ (t c')) (t c) := by
    simpa only [update_eq_self] using hAb₁.self_of_nhds
  have hA'bc : HasDerivAt (fun z ↦ A'b (update t c z)) (A'b₁ (t c')) (t c) := by
    simpa only [update_eq_self] using hA'b₁.self_of_nhds
  have hUbc : ∀ q, HasDerivAt (fun z ↦ Ub (update t c z) q) (Ub₁ (t c') q) (t c) := by
    simpa only [update_eq_self] using hUb₁.self_of_nhds
  have hgc : ∀ i j, HasDerivAt (fun z ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
      (F (update t c z) (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g (t c') (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j) (t c) := by
    simpa only [update_eq_self] using hg.self_of_nhds
  refine ⟨fun i y' ↦ sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd F g R Rb A
      Ab A' A'b
      U Ub (R₁ (t c')) (Rb₁ (t c')) (A₁ (t c')) (Ab₁ (t c')) (A'₁ (t c')) (A'b₁ (t c')) (U₁ (t c'))
      (Ub₁ (t c')) πV π' fst snd lg D (fun x y ↦ (ZMod.torusSupDist x y : ℝ)) pos c c' hFP hRc hAc
      hA'c hUc hFt hRbc hAbc hA'bc hUbc hFbt hgc hd0 hdYtri hγ.le hγ1 hnbr hnbrd hP hε hC hM hb0
      hb1 hDs hsnd hDl hpos₁ hposs hposl hS hδS hH hFB hQ'B hUBs hUl hUBl hSb hδSb hHb hFBb hQ'Bb
      hUBbs hUbl hUBbl i y',
    fun i y' ↦ sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd F (fun _ ↦ g') R
      Rb A Ab A' A'b U
      Ub R₂ Rb₂ A₂ Ab₂ A'₂ A'b₂ U₂ Ub₂ πV π' fst snd lg D (fun x y ↦ (ZMod.torusSupDist x y : ℝ))
      pos c' c hFP hR₂ hA₂ hA'₂ hU₂ hFt hRb₂ hAb₂ hA'b₂ hUb₂ hFbt hF' hd0 hdYtri hγ.le hγ1 hnbr
      hnbrd hP' hε' hC hM hb0 hb1 hDs hsnd hDl hpos₁ hposs hposl hS hδS hH hFB' hQ'B' hUB's hUl
      hUB'l hSb hδSb hHb hFBb' hQ'Bb' hUBb's hUbl hUBb'l i y',
    fun i y' ↦ sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs_nearSnd
      F g G R Rb A Ab A'
      A'b U Ub R₁ Rb₁ A₁ Ab₁ A'₁ A'b₁ U₁ Ub₁ R₂ Rb₂ A₂ Ab₂ A'₂ A'b₂ U₂ Ub₂ πV π' fst snd lg D
      (fun x y ↦ (ZMod.torusSupDist x y : ℝ)) pos c c' hcc hFP hR₁ hA₁ hA'₁ hU₁ hR₂ hA₂ hA'₂ hU₂
      hF₁₂ hA'₁₂ hU₁₂ hFt hRb₁ hAb₁ hA'b₁ hUb₁ hRb₂ hAb₂ hA'b₂ hUb₂ hFb₁₂ hA'b₁₂ hUb₁₂ hFbt hg hG
      hd0 hdYtri hγ.le hγ1 hnbr hnbrd hP hP' hε hε' hC hM hb0 hb1 hDs hsnd hDl hpos₁ hposs hposl
      hS hδS hH hFB hFB' hQ'B hQ'B' hUBs hUB's hUl hUBl hUB'l hSb hδSb hHb hFBb hFBb' hQ'Bb hQ'Bb'
      hUBbs hUBb's hUbl hUBbl hUBb'l i y',
    fun x ↦ ?_⟩
  have h := LatticeGauge.sum_exp_neg_mul_torusSupDist_le x (half_pos hγ) (by linarith : γ / 2 ≤ 6)
  have e : (12 : ℝ) / (γ / 2) = 24 / γ := by
    rw [div_div_eq_mul_div]
    norm_num
  rw [e] at h
  exact h

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 2, ruling 451): use
`sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_nearSnd`.
**The leg premises and the lattice sum of the differentiated tree norms on the coarse torus, a
REDUCTION, with `δ_U S` on the short pairs** (QED3.tex 31a47c5 prop:interacting-local-insertions,
eq:interacting-leg-first and eq:interacting-leg-mixed, l.17494-17503, for barred and unbarred legs,
l.17506; the lattice sum l.17443-17447; used in the proof of prop:interacting-differentiated-norms,
l.18551-18761). WEAKER THAN THE PRINT: as
`sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs` and
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs` (the two positions of
a spinor row and of a short pair are one block, counted twice; the separation of the data is a
premise). PREMISES, named first: those of
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs` on the coarse torus
`(ℤ/N)³` with the periodic sup distance and `0 < γ`, and the `t_{c'}`-derivative `g'` of the leg
substitution at `t` (the premise `hF'` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport`). DISCHARGED: the distance premises
(`ZMod.torusSupDist_self`, `ZMod.torusSupDist_triangle`), the `t_c`-derivatives of the data and of
the leg substitution at `t` from those near `t_{c'}`, and the lattice sum
(`LatticeGauge.sum_exp_neg_mul_torusSupDist_le` at `γ/2`). CONCLUSION, with `C_H = 203 M C²`,
`ε_c = ε`, `ε_{c'} = ε'`, `P_c⁺ = Pc`, `P_{c'}⁺ = Pc'`, the coarse site `π'(k, a) = π'(k)`, the
positions `pos(v, a) = pos(v)`, `d = torusSupDist` and `s_F = (24/γ)³`: for every generator, so on
every support, the premises `hmaj`, `hmaj'`, `hmajM` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport`, and its premise `hsumY`. The
premise on `δ_U S` is read on the short pairs only (the pair bounds of eq:interacting-terminal-input
concern `d_X < 1`, QED3.tex 31a47c5 l.17413): the row of each short pair, summed over the fine sites
of a unit block `y'`, decays from the block of its first point;
`sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps` takes the block
majorant over all pairs and is its corollary. A corollary of
`sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_nearSnd`, which reads
the second point of a short pair through its block distance only. -/
theorem sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_shortPairs
    {C : Type*} [DecidableEq C] {N : ℕ} [NeZero N]
    (F : (C → ℂ) → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (G : (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g' : (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (R Rb : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (A Ab : (C → ℂ) → Matrix κ (V × s) ℂ)
    (A' A'b : (C → ℂ) → Matrix (V × s) κ ℂ) (U Ub : (C → ℂ) → Q → ℂ)
    (R₁ Rb₁ : ℂ → Matrix (V × s) (V × s) ℂ) (A₁ Ab₁ : ℂ → Matrix κ (V × s) ℂ)
    (A'₁ A'b₁ : ℂ → Matrix (V × s) κ ℂ) (U₁ Ub₁ : ℂ → Q → ℂ)
    (R₂ Rb₂ : Matrix (V × s) (V × s) ℂ) (A₂ Ab₂ : Matrix κ (V × s) ℂ)
    (A'₂ A'b₂ : Matrix (V × s) κ ℂ) (U₂ Ub₂ : Q → ℂ)
    (πV : V → Fin 3 → ZMod N) (π' : κ → Fin 3 → ZMod N) (fst snd : Q → V) (lg : Q → Prop)
    (D : Q → ℝ) (pos : (V × s) ⊕ (Q × s) → Fin 2 → Fin 3 → ZMod N) {t : C → ℂ} (c c' : C)
    (hcc : c ≠ c')
    {γ ε ε' CF b M : ℝ} {nbr : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → Prop}
    [DecidableRel nbr] {P P' Pc Pc' : Finset (Fin 3 → ZMod N)}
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
    (hF' : ∀ i j, HasDerivAt (fun w ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (F (update t c' w) (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g' (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j) (t c'))
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hnbrd : ∀ z z', nbr z z' → (ZMod.torusSupDist z z' : ℝ) ≤ 1)
    (hP : P ⊆ Pc) (hP' : P' ⊆ Pc') (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hC : 1 ≤ CF) (hM : 1 ≤ M)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hpos₁ : ∀ a k, pos (Sum.inl a) k = πV a.1)
    (hposs : ∀ r, ¬ lg r.1 → ∀ k, pos (Sum.inr r) k = πV (fst r.1))
    (hposl : ∀ r, lg r.1 → pos (Sum.inr r) 0 = πV (fst r.1) ∧ pos (Sum.inr r) 1 = πV (snd r.1))
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalPropagatorMaps (R t) (A t) (A' t) b) y y' ≤
        CF * Real.exp (-(γ * (ZMod.torusSupDist y y' : ℝ))))
    (hδS : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D (U t) * terminalPropagatorMaps (R t) (A t) (A' t) b)
        r e‖ ≤ CF * Real.exp (-(γ * (ZMod.torusSupDist (πV (fst r.1)) y' : ℝ))))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π'
      (terminalFieldMaps (R t) (A t) (A' t) b) y y' ≤
        CF * Real.exp (-(γ * (ZMod.torusSupDist y y' : ℝ))))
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
      (terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b) y y' ≤
        CF * Real.exp (-(γ * (ZMod.torusSupDist y y' : ℝ))))
    (hδSb : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D (Ub t) * terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b)
        r e‖ ≤ CF * Real.exp (-(γ * (ZMod.torusSupDist (πV (fst r.1)) y' : ℝ))))
    (hHb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π'
      (terminalFieldMaps (Rb t) (Ab t) (A'b t) b) y y' ≤
        CF * Real.exp (-(γ * (ZMod.torusSupDist y y' : ℝ))))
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
    (hUBb'l : ∀ q, lg q → ‖Ub₂ q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0)) :
    (∀ (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
        ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
          (g (t c') (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
        203 * M * CF ^ 2 * ε * ∑ k, ∑ z ∈ Pc,
          Real.exp (-(γ * (ZMod.torusSupDist (pos (ofLex i).1 k) z : ℝ))) *
            Real.exp (-(γ * (ZMod.torusSupDist z y' : ℝ)))) ∧
    (∀ (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
        ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
          (g' (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
        203 * M * CF ^ 2 * ε' * ∑ k, ∑ z ∈ Pc',
          Real.exp (-(γ * (ZMod.torusSupDist (pos (ofLex i).1 k) z : ℝ))) *
            Real.exp (-(γ * (ZMod.torusSupDist z y' : ℝ)))) ∧
    (∀ (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
        ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
          (G (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
        (203 * M * CF ^ 2) ^ 2 * ε * ε' * ∑ k, ∑ z ∈ Pc, ∑ z' ∈ Pc',
          (Real.exp (-(γ * (ZMod.torusSupDist (pos (ofLex i).1 k) z : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z z' : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z' y' : ℝ))) +
            Real.exp (-(γ * (ZMod.torusSupDist (pos (ofLex i).1 k) z' : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z' z : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z y' : ℝ))))) ∧
    ∀ x : Fin 3 → ZMod N,
      ∑ y, Real.exp (-(γ / 2 * (ZMod.torusSupDist x y : ℝ))) ≤ (24 / γ) ^ 3 := by
  have hsnd' : ∀ q, ¬ lg q → (ZMod.torusSupDist (πV (fst q)) (πV (snd q)) : ℝ) ≤ 1 :=
    fun q hq ↦ by
      rcases hsnd q hq with h | h
      · rw [h, ZMod.torusSupDist_self, Nat.cast_zero]
        exact zero_le_one
      · exact hnbrd _ _ h
  exact sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_nearSnd F g G g'
    R Rb A Ab A' A'b U Ub R₁ Rb₁ A₁ Ab₁ A'₁ A'b₁ U₁ Ub₁ R₂ Rb₂ A₂ Ab₂ A'₂ A'b₂ U₂ Ub₂ πV π' fst snd
    lg D pos c c' hcc hFP hR₁ hA₁ hA'₁ hU₁ hR₂ hA₂ hA'₂ hU₂ hF₁₂ hA'₁₂ hU₁₂ hFt hRb₁ hAb₁ hA'b₁ hUb₁
    hRb₂ hAb₂ hA'b₂ hUb₂ hFb₁₂ hA'b₁₂ hUb₁₂ hFbt hg hG hF' hγ hγ1 hnbr hnbrd hP hP' hε hε' hC hM hb0
    hb1 hDs hsnd' hDl hpos₁ hposs hposl hS hδS hH hFB hFB' hQ'B hQ'B' hUBs hUB's hUl hUBl hUB'l hSb
    hδSb hHb hFBb hFBb' hQ'Bb hQ'Bb' hUBbs hUBb's hUbl hUBbl hUBb'l

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 1, ruling 446): use
`sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_nearSnd`
(the satisfiable twin;
`sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_shortPairs`
is itself FINDING-2-marked, ruling 472).
**The leg premises and the lattice sum of the differentiated tree norms on the coarse torus, a
REDUCTION** (QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-leg-first and
eq:interacting-leg-mixed, l.17494-17503, for barred and unbarred legs, l.17506; the lattice sum
l.17443-17447; used in the proof of prop:interacting-differentiated-norms, l.18551-18761). WEAKER
THAN THE PRINT: as `sum_norm_repr_legDeriv_le_of_terminalFieldMaps` and
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated` (the two positions of a spinor
row and of a short pair are one block, counted twice; the separation of the data is a premise).
PREMISES, named first: those of `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated`
on the coarse torus `(ℤ/N)³` with the periodic sup distance and `0 < γ`, and the
`t_{c'}`-derivative `g'` of the leg substitution at `t` (the premise `hF'` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport`). DISCHARGED: the distance premises
(`ZMod.torusSupDist_self`, `ZMod.torusSupDist_triangle`), the `t_c`-derivatives of the data and of
the leg substitution at `t` from those near `t_{c'}`, and the lattice sum
(`LatticeGauge.sum_exp_neg_mul_torusSupDist_le` at `γ/2`). CONCLUSION, with `C_H = 203 M C²`,
`ε_c = ε`, `ε_{c'} = ε'`, `P_c⁺ = Pc`, `P_{c'}⁺ = Pc'`, the coarse site `π'(k, a) = π'(k)`, the
positions `pos(v, a) = pos(v)`, `d = torusSupDist` and `s_F = (24/γ)³`: for every generator, so on
every support, the premises `hmaj`, `hmaj'`, `hmajM` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport`, and its premise `hsumY`. A
corollary of
`sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_shortPairs`, which reads
`δ_U S` on the short pairs only (the proof never reads a long row of `δ_U S`). -/
theorem sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps
    {C : Type*} [DecidableEq C] {N : ℕ} [NeZero N]
    (F : (C → ℂ) → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g : ℂ → (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (G : (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (g' : (((V × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (R Rb : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (A Ab : (C → ℂ) → Matrix κ (V × s) ℂ)
    (A' A'b : (C → ℂ) → Matrix (V × s) κ ℂ) (U Ub : (C → ℂ) → Q → ℂ)
    (R₁ Rb₁ : ℂ → Matrix (V × s) (V × s) ℂ) (A₁ Ab₁ : ℂ → Matrix κ (V × s) ℂ)
    (A'₁ A'b₁ : ℂ → Matrix (V × s) κ ℂ) (U₁ Ub₁ : ℂ → Q → ℂ)
    (R₂ Rb₂ : Matrix (V × s) (V × s) ℂ) (A₂ Ab₂ : Matrix κ (V × s) ℂ)
    (A'₂ A'b₂ : Matrix (V × s) κ ℂ) (U₂ Ub₂ : Q → ℂ)
    (πV : V → Fin 3 → ZMod N) (π' : κ → Fin 3 → ZMod N) (fst snd : Q → V) (lg : Q → Prop)
    (D : Q → ℝ) (pos : (V × s) ⊕ (Q × s) → Fin 2 → Fin 3 → ZMod N) {t : C → ℂ} (c c' : C)
    (hcc : c ≠ c')
    {γ ε ε' CF b M : ℝ} {nbr : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → Prop}
    [DecidableRel nbr] {P P' Pc Pc' : Finset (Fin 3 → ZMod N)}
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
    (hF' : ∀ i j, HasDerivAt (fun w ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (F (update t c' w) (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (g' (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j) (t c'))
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hnbrd : ∀ z z', nbr z z' → (ZMod.torusSupDist z z' : ℝ) ≤ 1)
    (hP : P ⊆ Pc) (hP' : P' ⊆ Pc') (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hC : 1 ≤ CF) (hM : 1 ≤ M)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hpos₁ : ∀ a k, pos (Sum.inl a) k = πV a.1)
    (hposs : ∀ r, ¬ lg r.1 → ∀ k, pos (Sum.inr r) k = πV (fst r.1))
    (hposl : ∀ r, lg r.1 → pos (Sum.inr r) 0 = πV (fst r.1) ∧ pos (Sum.inr r) 1 = πV (snd r.1))
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1)
      (terminalPropagatorMaps (R t) (A t) (A' t) b) y y' ≤
        CF * Real.exp (-(γ * (ZMod.torusSupDist y y' : ℝ))))
    (hδS : ∀ y y', blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D (U t) * terminalPropagatorMaps (R t) (A t) (A' t) b)
        y y' ≤
        CF * Real.exp (-(γ * (ZMod.torusSupDist y y' : ℝ))))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π'
      (terminalFieldMaps (R t) (A t) (A' t) b) y y' ≤
        CF * Real.exp (-(γ * (ZMod.torusSupDist y y' : ℝ))))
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
      (terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b) y y' ≤
        CF * Real.exp (-(γ * (ZMod.torusSupDist y y' : ℝ))))
    (hδSb : ∀ y y', blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D (Ub t) * terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b)
        y y' ≤
        CF * Real.exp (-(γ * (ZMod.torusSupDist y y' : ℝ))))
    (hHb : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π'
      (terminalFieldMaps (Rb t) (Ab t) (A'b t) b) y y' ≤
        CF * Real.exp (-(γ * (ZMod.torusSupDist y y' : ℝ))))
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
    (hUBb'l : ∀ q, lg q → ‖Ub₂ q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pc' then 1 else 0)) :
    (∀ (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
        ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
          (g (t c') (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
        203 * M * CF ^ 2 * ε * ∑ k, ∑ z ∈ Pc,
          Real.exp (-(γ * (ZMod.torusSupDist (pos (ofLex i).1 k) z : ℝ))) *
            Real.exp (-(γ * (ZMod.torusSupDist z y' : ℝ)))) ∧
    (∀ (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
        ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
          (g' (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
        203 * M * CF ^ 2 * ε' * ∑ k, ∑ z ∈ Pc',
          Real.exp (-(γ * (ZMod.torusSupDist (pos (ofLex i).1 k) z : ℝ))) *
            Real.exp (-(γ * (ZMod.torusSupDist z y' : ℝ)))) ∧
    (∀ (i : ((V × s) ⊕ (Q × s)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y'),
        ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
          (G (Pi.basisFun ℂ (((V × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j‖ ≤
        (203 * M * CF ^ 2) ^ 2 * ε * ε' * ∑ k, ∑ z ∈ Pc, ∑ z' ∈ Pc',
          (Real.exp (-(γ * (ZMod.torusSupDist (pos (ofLex i).1 k) z : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z z' : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z' y' : ℝ))) +
            Real.exp (-(γ * (ZMod.torusSupDist (pos (ofLex i).1 k) z' : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z' z : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z y' : ℝ))))) ∧
    ∀ x : Fin 3 → ZMod N,
      ∑ y, Real.exp (-(γ / 2 * (ZMod.torusSupDist x y : ℝ))) ≤ (24 / γ) ^ 3 := by
  exact sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_shortPairs F g G
    g' R Rb A Ab A' A'b U Ub R₁ Rb₁ A₁ Ab₁ A'₁ A'b₁ U₁ Ub₁ R₂ Rb₂ A₂ Ab₂ A'₂ A'b₂ U₂ Ub₂ πV π' fst
    snd lg D pos c c' hcc hFP hR₁ hA₁ hA'₁ hU₁ hR₂ hA₂ hA'₂ hU₂ hF₁₂ hA'₁₂ hU₁₂ hFt hRb₁ hAb₁ hA'b₁
    hUb₁ hRb₂ hAb₂ hA'b₂ hUb₂ hFb₁₂ hA'b₁₂ hUb₁₂ hFbt hg hG hF' hγ hγ1 hnbr hnbrd hP hP' hε hε' hC
    hM hb0 hb1 hDs hsnd hDl hpos₁ hposs hposl hS
    (fun r _ y' ↦ (sum_norm_le_blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D (U t) * terminalPropagatorMaps (R t) (A t) (A' t) b)
      (a := r) rfl y').trans (hδS _ y'))
    hH hFB hFB' hQ'B hQ'B' hUBs hUB's hUl hUBl hUB'l hSb
    (fun r _ y' ↦ (sum_norm_le_blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D (Ub t) * terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b)
      (a := r) rfl y').trans (hδSb _ y'))
    hHb hFBb hFBb' hQ'Bb hQ'Bb' hUBbs hUBb's hUbl hUBbl hUBb'l

end AbelianGauge

/-- info:
'AbelianGauge.sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_shortPairs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_shortPairs

/-- info:
'AbelianGauge.sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_nearSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.sum_norm_repr_legDeriv_le_and_sum_exp_torusSupDist_le_of_terminalFieldMaps_nearSnd
