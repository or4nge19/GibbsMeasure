/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionCoarseKernelRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityIdentity

/-!
# The columns of the coarse kernel on its barred rows

QED3.tex 31a47c5, the coarse quadratic term `-⟨Ψ̄, K(t) Ψ⟩` of eq:interacting-tree-interaction
(l.18499-18506) and prop:interacting-local-insertions (eq:interacting-coarse-first, first line,
l.17471-17473), with the column sums of eq:interacting-operator-majorants (l.17361-17364). A
column of the kernel `K̂` of `∂_c D` on the barred rows, summed over a coarse block, is a row of
`(∂_c D)ᵀ`. When the transposed coarse operator is the coarse operator of a second datum along the
whole curve, `(∂_c D)ᵀ` is the derivative of the second coarse operator, and the row chain of that
datum bounds the columns. At the block averages with phases the second datum is the transposed fine
operator with the reversed phases (`AffineSignedPerm.transpose_terminalCoarseMaps`), the barred
datum of the sign-reversed connection (the domain is invariant under sign reversal, l.17421).

* `AbelianGauge.sum_norm_barredRows_terminalCoarseMapsDeriv_col_le_of_transpose`: the column chain
  from the row chain of the second datum and the symmetry of the distance, a REDUCTION.
* `AbelianGauge.sum_norm_barredRows_terminalCoarseMapsDeriv_col_le`: the same at the block
  averages with phases, the premise `hcol₁` of
  `treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at `C₁ = 226 C²`, a REDUCTION.
-/

@[expose] public section

noncomputable section

open Filter Function Finset Matrix ChamberDirac AffineSignedPerm

namespace AbelianGauge

/-- **The column chain of the first coarse derivative on the barred rows from a transposed datum,
a REDUCTION** (QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-coarse-first,
first line, l.17471-17473, at `E(y, y') = e^{-γ d(y, y')}`; the column sums of
eq:interacting-operator-majorants, l.17361-17364). PREMISES, named first: along the curve
`z ↦ t[c ↦ z]` the transposed coarse operator of the datum `(R, Q, Q')` is the coarse operator of
the datum `(R̄, Q̄, Q̄')`; the `t_c`-derivatives of both data at `t` and the invertibility of both
fine operators there; a distance `d` on the unit blocks with `d(y, y) = 0`, symmetric, with the
triangle inequality and `d(z, z') ≤ 1` for neighbours, `0 ≤ γ ≤ 1`; the premises of
`ChamberDirac.blockMajorant_deriv_terminalCoarseMaps_le` at the second datum. CONCLUSION: a column
of the kernel of `∂_c D` on the barred rows summed over a coarse block `y` is at most
`226 C² ε ∑_{z ∈ P_c} e^{-γ d(y, z)} e^{-γ d(z, y')}`, `y'` the site of the column. -/
theorem sum_norm_barredRows_terminalCoarseMapsDeriv_col_le_of_transpose {C ι κ Y : Type*}
    [DecidableEq C] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Y]
    [DecidableEq Y] (π : ι → Y) (π' : κ → Y) (R Rb : (C → ℂ) → Matrix ι ι ℂ)
    (A Ab : (C → ℂ) → Matrix κ ι ℂ) (A' A'b : (C → ℂ) → Matrix ι κ ℂ)
    (R₁ Rb₁ : Matrix ι ι ℂ) (A₁ Ab₁ : Matrix κ ι ℂ) (A'₁ A'b₁ : Matrix ι κ ℂ)
    (dY : Y → Y → ℝ) {t : C → ℂ} (c : C) {γ ε CF b : ℝ} {nbr : Y → Y → Prop} [DecidableRel nbr]
    {P : Finset Y}
    (htr : ∀ u, (terminalCoarseMaps (R u) (A u) (A' u) b)ᵀ =
      terminalCoarseMaps (Rb u) (Ab u) (A'b u) b)
    (hR : HasDerivAt (fun z ↦ R (update t c z)) R₁ (t c))
    (hA : HasDerivAt (fun z ↦ A (update t c z)) A₁ (t c))
    (hA' : HasDerivAt (fun z ↦ A' (update t c z)) A'₁ (t c))
    (hFt : IsUnit (terminalFineMaps (R t) (A t) (A' t) b).det)
    (hRb : HasDerivAt (fun z ↦ Rb (update t c z)) Rb₁ (t c))
    (hAb : HasDerivAt (fun z ↦ Ab (update t c z)) Ab₁ (t c))
    (hA'b : HasDerivAt (fun z ↦ A'b (update t c z)) A'b₁ (t c))
    (hFbt : IsUnit (terminalFineMaps (Rb t) (Ab t) (A'b t) b).det)
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z)
    (hdYs : ∀ x y, dY x y = dY y x) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1)
    (hε : 0 ≤ ε) (hC : 1 ≤ CF) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hSb : ∀ y y', blockMajorant π π (terminalPropagatorMaps (Rb t) (Ab t) (A'b t) b) y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hHb : ∀ y y', blockMajorant π π' (terminalFieldMaps (Rb t) (Ab t) (A'b t) b) y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hFBb : ∀ z z', blockMajorant π π (terminalFineMapsDeriv b (Ab t) (A'b t) Rb₁ Ab₁ A'b₁) z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQtb : ∀ y z, blockMajorant π' π (Ab t) y z ≤ 3 / 2 * (if y = z then 1 else 0))
    (hQ₁b : ∀ y z, blockMajorant π' π Ab₁ y z ≤ 9 / 4 * ε * (if y = z ∧ y ∈ P then 1 else 0))
    (hQ'₁b : ∀ z y', blockMajorant π π' A'b₁ z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (j' : κ ×ₗ Fin 2) (y : Y) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π' (ofLex j).1 = y),
      ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
        terminalCoarseMapsDeriv b (R t) (A t) (A' t) R₁ A₁ A'₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
      226 * CF ^ 2 * ε * ∑ z ∈ P,
        Real.exp (-(γ * dY y z)) * Real.exp (-(γ * dY z (π' (ofLex j').1))) := by
  classical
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
  have hF' : IsUnit (terminalFineMaps (R (update t c (t c))) (A (update t c (t c)))
      (A' (update t c (t c))) b).det := by
    simpa only [update_eq_self] using hFt
  have hFb' : IsUnit (terminalFineMaps (Rb (update t c (t c))) (Ab (update t c (t c)))
      (A'b (update t c (t c))) b).det := by
    simpa only [update_eq_self] using hFbt
  have hD := hasDerivAt_terminalCoarseMaps (b := b) hR hA hA' hF'
  have hDb := hasDerivAt_terminalCoarseMaps (b := b) hRb hAb hA'b hFb'
  simp only [update_eq_self] at hD hDb
  have htd : terminalCoarseMapsDeriv b (Rb t) (Ab t) (A'b t) Rb₁ Ab₁ A'b₁ =
      (terminalCoarseMapsDeriv b (R t) (A t) (A' t) R₁ A₁ A'₁)ᵀ := by
    ext k k'
    have h1 : HasDerivAt (fun z ↦ terminalCoarseMaps (R (update t c z)) (A (update t c z))
        (A' (update t c z)) b k' k)
        (terminalCoarseMapsDeriv b (Rb t) (Ab t) (A'b t) Rb₁ Ab₁ A'b₁ k k') (t c) := by
      refine (hasDerivAt_pi.1 (hasDerivAt_pi.1 hDb k) k').congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ ?_)
      exact congrFun (congrFun (htr (update t c z)) k) k'
    have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 hD k') k
    rw [transpose_apply]
    exact h1.unique h2
  have hdb : deriv (fun z ↦ terminalCoarseMaps (Rb (update t c z)) (Ab (update t c z))
      (A'b (update t c z)) b) (t c) =
        terminalCoarseMapsDeriv b (Rb t) (Ab t) (A'b t) Rb₁ Ab₁ A'b₁ := by
    open scoped Matrix.Norms.Elementwise in
    exact hDb.deriv
  have hB := blockMajorant_deriv_terminalCoarseMaps_le π π' hRb hAb hA'b hFb'
    (E := fun y y' ↦ Real.exp (-(γ * dY y y'))) hE0 hEd hnbr hEn hε hC hb0 hb1
    (by simpa only [update_eq_self] using hSb) (by simpa only [update_eq_self] using hHb)
    (by simpa only [update_eq_self] using hFBb) (by simpa only [update_eq_self] using hQtb)
    hQ₁b hQ'₁b (π' (ofLex j').1) y
  refine (sum_norm_barredRows_apply_le_blockMajorant_transpose π'
    (terminalCoarseMapsDeriv b (R t) (A t) (A' t) R₁ A₁ A'₁) j' y).trans ?_
  rw [← htd, ← hdb]
  refine hB.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun z _ ↦ ?_
  show Real.exp (-(γ * dY (π' (ofLex j').1) z)) * Real.exp (-(γ * dY z y)) =
    Real.exp (-(γ * dY y z)) * Real.exp (-(γ * dY z (π' (ofLex j').1)))
  rw [hdYs (π' (ofLex j').1) z, hdYs z y]
  exact mul_comm _ _

/-- **The column chain of the first coarse derivative on the barred rows at the block averages,
a REDUCTION** (QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-coarse-first,
first line, l.17471-17473, at `E(y, y') = e^{-γ d(y, y')}`; the column sums of
eq:interacting-operator-majorants, l.17361-17364). WEAKER THAN THE PRINT, said first: the inputs at
the barred datum (the transposed fine operator with the reversed phases) and the derivatives of its
block maps are PREMISES; the print covers them by the invariance of the domain under sign
reversal (l.17421). PREMISES, named first: the `t_c`-derivatives of the fine operator `R` and of
the block average and lift with the phases `ψ` at `t`, and of the block average and lift with the
reversed phases `ψ⁻¹`; the invertibility of the fine operator at `t`; equal block sizes `N ≠ 0`;
the distance and the parameters as in
`sum_norm_barredRows_terminalCoarseMapsDeriv_col_le_of_transpose`; the premises of
`ChamberDirac.blockMajorant_deriv_terminalCoarseMaps_le` at the datum `(Rᵀ, Q(ψ⁻¹), Q♯(ψ⁻¹))` with
the derivative `R₁ᵀ`. DISCHARGED: the transposed coarse operator along the curve, by
`AffineSignedPerm.transpose_terminalCoarseMaps`; the invertibility of the transposed fine operator
and the derivative of `Rᵀ`. CONCLUSION: the premise `hcol₁` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at `C₁ = 226 C²`, `Q_c = P`. -/
theorem sum_norm_barredRows_terminalCoarseMapsDeriv_col_le {C V B s Y : Type*} [DecidableEq C]
    [Fintype V] [Fintype B] [DecidableEq B] [Fintype s] [DecidableEq s] [DecidableEq (V × s)]
    [Fintype Y] [DecidableEq Y] (β : V → B) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) (π : V × s → Y) (π' : B × s → Y)
    (R : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (ψ : (C → ℂ) → V → ℂˣ)
    (R₁ : Matrix (V × s) (V × s) ℂ) (A₁ Ab₁ : Matrix (B × s) (V × s) ℂ)
    (A'₁ A'b₁ : Matrix (V × s) (B × s) ℂ) (dY : Y → Y → ℝ) {t : C → ℂ} (c : C) {γ ε CF b : ℝ}
    {nbr : Y → Y → Prop} [DecidableRel nbr] {P : Finset Y}
    (hR : HasDerivAt (fun z ↦ R (update t c z)) R₁ (t c))
    (hA : HasDerivAt (fun z ↦ blockAverageUnits (s := s) β (ψ (update t c z))) A₁ (t c))
    (hA' : HasDerivAt (fun z ↦ blockLiftUnits (s := s) β (ψ (update t c z))) A'₁ (t c))
    (hFt : IsUnit (terminalFineMaps (R t) (blockAverageUnits (s := s) β (ψ t))
      (blockLiftUnits (s := s) β (ψ t)) b).det)
    (hAb : HasDerivAt (fun z ↦ blockAverageUnits (s := s) β fun v ↦ (ψ (update t c z) v)⁻¹)
      Ab₁ (t c))
    (hA'b : HasDerivAt (fun z ↦ blockLiftUnits (s := s) β fun v ↦ (ψ (update t c z) v)⁻¹)
      A'b₁ (t c))
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z)
    (hdYs : ∀ x y, dY x y = dY y x) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1)
    (hε : 0 ≤ ε) (hC : 1 ≤ CF) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hSb : ∀ y y', blockMajorant π π (terminalPropagatorMaps (R t)ᵀ
      (blockAverageUnits (s := s) β fun v ↦ (ψ t v)⁻¹)
      (blockLiftUnits (s := s) β fun v ↦ (ψ t v)⁻¹) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hHb : ∀ y y', blockMajorant π π' (terminalFieldMaps (R t)ᵀ
      (blockAverageUnits (s := s) β fun v ↦ (ψ t v)⁻¹)
      (blockLiftUnits (s := s) β fun v ↦ (ψ t v)⁻¹) b) y y' ≤ CF * Real.exp (-(γ * dY y y')))
    (hFBb : ∀ z z', blockMajorant π π (terminalFineMapsDeriv b
      (blockAverageUnits (s := s) β fun v ↦ (ψ t v)⁻¹)
      (blockLiftUnits (s := s) β fun v ↦ (ψ t v)⁻¹) R₁ᵀ Ab₁ A'b₁) z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQtb : ∀ y z, blockMajorant π' π (blockAverageUnits (s := s) β fun v ↦ (ψ t v)⁻¹) y z ≤
      3 / 2 * (if y = z then 1 else 0))
    (hQ₁b : ∀ y z, blockMajorant π' π Ab₁ y z ≤ 9 / 4 * ε * (if y = z ∧ y ∈ P then 1 else 0))
    (hQ'₁b : ∀ z y', blockMajorant π π' A'b₁ z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (j' : (B × s) ×ₗ Fin 2) (y : Y) :
    ∑ j ∈ univ.filter (fun j : (B × s) ×ₗ Fin 2 ↦ π' (ofLex j).1 = y),
      ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
        terminalCoarseMapsDeriv b (R t) (blockAverageUnits (s := s) β (ψ t))
          (blockLiftUnits (s := s) β (ψ t)) R₁ A₁ A'₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
      226 * CF ^ 2 * ε * ∑ z ∈ P,
        Real.exp (-(γ * dY y z)) * Real.exp (-(γ * dY z (π' (ofLex j').1))) := by
  have hRb : HasDerivAt (fun z ↦ (R (update t c z))ᵀ) R₁ᵀ (t c) :=
    hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ hasDerivAt_pi.1 (hasDerivAt_pi.1 hR j) i
  have hFbt : IsUnit (terminalFineMaps (R t)ᵀ (blockAverageUnits (s := s) β fun v ↦ (ψ t v)⁻¹)
      (blockLiftUnits (s := s) β fun v ↦ (ψ t v)⁻¹) b).det := by
    rw [← transpose_terminalFineMaps β (ψ t) hN0 hN, det_transpose]
    exact hFt
  exact sum_norm_barredRows_terminalCoarseMapsDeriv_col_le_of_transpose π π' R
    (fun u ↦ (R u)ᵀ) (fun u ↦ blockAverageUnits (s := s) β (ψ u))
    (fun u ↦ blockAverageUnits (s := s) β fun v ↦ (ψ u v)⁻¹)
    (fun u ↦ blockLiftUnits (s := s) β (ψ u))
    (fun u ↦ blockLiftUnits (s := s) β fun v ↦ (ψ u v)⁻¹) R₁ R₁ᵀ A₁ Ab₁ A'₁ A'b₁ dY c
    (fun u ↦ transpose_terminalCoarseMaps β (ψ u) hN0 hN (R u) b) hR hA hA' hFt hRb hAb hA'b
    hFbt hd0 hdYtri hdYs hγ hγ1 hnbr hnbrd hε hC hb0 hb1 hSb hHb hFBb hQtb hQ₁b hQ'₁b j' y

end AbelianGauge
