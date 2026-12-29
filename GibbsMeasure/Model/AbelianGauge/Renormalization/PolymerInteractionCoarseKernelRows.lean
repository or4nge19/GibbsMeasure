/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalMixed

/-!
# The coarse kernel on its barred rows

QED3.tex 31a47c5, the coarse quadratic term `-⟨Ψ̄, K(t) Ψ⟩` of eq:interacting-tree-interaction
(l.18499-18506), `K(t) = D_*(𝒜 + 𝒞(t)) - D_*(𝒜)`, and prop:interacting-local-insertions
(eq:interacting-coarse-first, l.17472-17474; eq:interacting-coarse-mixed, l.17481-17488). On the
generators `Ψ = e(·, 0)`, `Ψ̄ = e(·, 1)` of the coarse spinors the quadratic term is
`-∑_{j, j'} K̂ j j' Ψ_j Ψ_{j'}` (`ExteriorAlgebra.gaussianForm`), with the kernel `K̂` equal to
`K` on a barred row and an unbarred column and zero elsewhere: its rows lie on the barred
generators.

* `AbelianGauge.sum_norm_barredRows_apply_le_blockMajorant`: a row of `K̂` summed over a coarse
  block is at most the block majorant of `K` at the site of the row.
* `AbelianGauge.sum_norm_barredRows_apply_le_blockMajorant_transpose`: a column of `K̂` summed over
  a coarse block is at most the block majorant of `Kᵀ`.
* `AbelianGauge.mem_barred_of_barredRows_ne_zero`, `AbelianGauge.card_filter_barred_le`: the rows
  of `K̂` lie on the barred generators, of which a site has as many as it has components.
* `AbelianGauge.hasDerivAt_barredRows_terminalCoarseMaps_sub_apply`: the entries of `K̂` at
  `K = D(u) - D₀`, `D` the coarse operator, have the `t_c`-derivatives of `K̂` at `∂_c D`.
* `AbelianGauge.sum_norm_barredRows_terminalCoarseMapsDeriv_le`: the row chain of `∂_c K̂` at
  `E = e^{-γ d}` with the constant `226 C²` of eq:interacting-coarse-first, a REDUCTION.
* `AbelianGauge.sum_norm_barredRows_deriv_deriv_terminalCoarseMaps_le`: the row chain of the mixed
  derivative at `E = e^{-γ d}` with `C_H²` of eq:interacting-coarse-mixed, a REDUCTION.
-/

@[expose] public section

noncomputable section

open Function Finset Matrix ChamberDirac

namespace AbelianGauge

/-- **A row of the kernel on the barred rows over a coarse block** (QED3.tex 31a47c5, the coarse
quadratic term `-⟨Ψ̄, K Ψ⟩`, l.18499-18504; the block majorant, l.17359-17360): for the kernel
`K̂ j j' = K(k, k')` at `j = (k, 1)`, `j' = (k', 0)` and zero elsewhere, the sum over the
generators `j'` at the coarse site `y'` of `‖K̂ j j'‖` is at most `|K|(y, y')`, `y` the site of
`j`. -/
theorem sum_norm_barredRows_apply_le_blockMajorant {κ Y : Type*} [Fintype κ] [DecidableEq Y]
    (π : κ → Y) (M : Matrix κ κ ℂ) (j : κ ×ₗ Fin 2) (y' : Y) :
    ∑ j' ∈ univ.filter (fun j' : κ ×ₗ Fin 2 ↦ π (ofLex j').1 = y'),
      ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then M (ofLex j).1 (ofLex j').1 else 0‖ ≤
      blockMajorant π π M (π (ofLex j).1) y' := by
  classical
  have hsplit : ∀ f : κ ×ₗ Fin 2 → ℝ,
      ∑ j' ∈ univ.filter (fun j' : κ ×ₗ Fin 2 ↦ π (ofLex j').1 = y'), f j' =
        ∑ k' ∈ univ.filter (fun k' ↦ π k' = y'), (f (toLex (k', 0)) + f (toLex (k', 1))) := by
    intro f
    rw [sum_filter, sum_filter, ← Equiv.sum_comp toLex, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    by_cases h : π k = y' <;> simp [h]
  obtain ⟨⟨k, a⟩, rfl⟩ := toLex.surjective j
  rw [hsplit]
  refine (sum_le_sum (g := fun k' ↦ ‖M k k'‖) fun k' _ ↦ ?_).trans
    (sum_norm_le_blockMajorant π π M (a := k) rfl y')
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  split_ifs with h1 h2 h2
  · exact absurd h2.2 h10
  · simp
  · exact absurd h2.2 h10
  · simp

/-- **A column of the kernel on the barred rows over a coarse block** (QED3.tex 31a47c5, the coarse
quadratic term, l.18499-18504; the column sums of eq:interacting-operator-majorants,
l.17361-17363): the sum over the generators `j` at the coarse site `y` of `‖K̂ j j'‖` is at most
`|Kᵀ|(y', y)`, `y'` the site of `j'`. -/
theorem sum_norm_barredRows_apply_le_blockMajorant_transpose {κ Y : Type*} [Fintype κ]
    [DecidableEq Y] (π : κ → Y) (M : Matrix κ κ ℂ) (j' : κ ×ₗ Fin 2) (y : Y) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π (ofLex j).1 = y),
      ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then M (ofLex j).1 (ofLex j').1 else 0‖ ≤
      blockMajorant π π Mᵀ (π (ofLex j').1) y := by
  classical
  have hsplit : ∀ f : κ ×ₗ Fin 2 → ℝ,
      ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ π (ofLex j).1 = y), f j =
        ∑ k ∈ univ.filter (fun k ↦ π k = y), (f (toLex (k, 0)) + f (toLex (k, 1))) := by
    intro f
    rw [sum_filter, sum_filter, ← Equiv.sum_comp toLex, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    by_cases h : π k = y <;> simp [h]
  obtain ⟨⟨k', a'⟩, rfl⟩ := toLex.surjective j'
  rw [hsplit]
  refine (sum_le_sum (g := fun k ↦ ‖Mᵀ k' k‖) fun k _ ↦ ?_).trans
    (sum_norm_le_blockMajorant π π Mᵀ (a := k') rfl y)
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  split_ifs with h1 h2 h2
  · exact absurd h1.1 h01
  · exact absurd h1.1 h01
  · simp
  · simp

/-- **The rows of the kernel on the barred rows lie on the barred generators** (QED3.tex 31a47c5,
the coarse quadratic term `-⟨Ψ̄, K Ψ⟩`, l.18499-18504). -/
theorem mem_barred_of_barredRows_ne_zero {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ)
    (j j' : κ ×ₗ Fin 2)
    (h : (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then M (ofLex j).1 (ofLex j').1 else 0) ≠ 0) :
    j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ (ofLex j).2 = 1) := by
  rw [mem_filter]
  refine ⟨mem_univ j, ?_⟩
  split_ifs at h with hh
  · exact hh.1
  · exact absurd rfl h

/-- **The barred generators at a coarse site** (QED3.tex 31a47c5, the coarse spinors have four
components per unit site, l.17303-17304): a site carries at most as many barred generators as
components. -/
theorem card_filter_barred_le {κ Y : Type*} [Fintype κ] [DecidableEq Y] (π : κ → Y) (y : Y) :
    ((univ.filter fun j : κ ×ₗ Fin 2 ↦ (ofLex j).2 = 1).filter fun j ↦ π (ofLex j).1 = y).card ≤
      (univ.filter fun k ↦ π k = y).card := by
  refine card_le_card_of_injOn (fun j ↦ (ofLex j).1) (fun j hj ↦ ?_) (fun j hj j' hj' he ↦ ?_)
  · simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
    exact hj.2
  · simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hj hj'
    exact ofLex.injective (Prod.ext he (hj.1.trans hj'.1.symm))

/-- **The entries of the kernel on the barred rows along a mark** (QED3.tex 31a47c5,
eq:interacting-tree-interaction, l.18504: `K(t) = D_*(𝒜 + 𝒞(t)) - D_*(𝒜)`; the derivative
of the coarse operator, l.17592-17598). Along the mark `c`, with the `t_c`-derivatives
`(R₁, Q₁, Q'₁)` of the fine operator and the block maps at `t` and the fine operator invertible
there, the entries of the kernel `K̂` of `K(u) = D(u) - D₀`, `D = b - b Q H` the coarse operator,
have the derivatives the entries of the kernel of `∂_c D = -b (Q₁ H + Q ∂_c H)`
(`ChamberDirac.terminalCoarseMapsDeriv`). -/
theorem hasDerivAt_barredRows_terminalCoarseMaps_sub_apply {C ι κ : Type*} [DecidableEq C]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (R : (C → ℂ) → Matrix ι ι ℂ)
    (A : (C → ℂ) → Matrix κ ι ℂ) (A' : (C → ℂ) → Matrix ι κ ℂ) (R₁ : Matrix ι ι ℂ)
    (A₁ : Matrix κ ι ℂ) (A'₁ : Matrix ι κ ℂ) (D₀ : Matrix κ κ ℂ) {t : C → ℂ} (c : C) {b : ℝ}
    (hR : HasDerivAt (fun z ↦ R (update t c z)) R₁ (t c))
    (hA : HasDerivAt (fun z ↦ A (update t c z)) A₁ (t c))
    (hA' : HasDerivAt (fun z ↦ A' (update t c z)) A'₁ (t c))
    (hFt : IsUnit (terminalFineMaps (R t) (A t) (A' t) b).det) (j j' : κ ×ₗ Fin 2) :
    HasDerivAt (fun z ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
        (terminalCoarseMaps (R (update t c z)) (A (update t c z)) (A' (update t c z)) b - D₀)
          (ofLex j).1 (ofLex j').1 else 0)
      (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
        terminalCoarseMapsDeriv b (R t) (A t) (A' t) R₁ A₁ A'₁ (ofLex j).1 (ofLex j').1 else 0)
      (t c) := by
  have hF' : IsUnit (terminalFineMaps (R (update t c (t c))) (A (update t c (t c)))
      (A' (update t c (t c))) b).det := by
    simpa only [update_eq_self] using hFt
  have hD := hasDerivAt_terminalCoarseMaps (b := b) hR hA hA' hF'
  simp only [update_eq_self] at hD
  split_ifs with h
  · exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 hD (ofLex j).1) (ofLex j').1).sub_const
      (D₀ (ofLex j).1 (ofLex j').1)
  · exact hasDerivAt_const _ _

/-- **The row chain of the first coarse derivative on the barred rows, a REDUCTION** (QED3.tex
31a47c5 prop:interacting-local-insertions, eq:interacting-coarse-first, first line,
l.17472-17474, at `E(y, y') = e^{-γ d(y, y')}`, l.17406; proof l.17592-17598). PREMISES, named
first: the `t_c`-derivatives `(R₁, Q₁, Q'₁)` at `t` and the invertibility of the fine operator
there; a distance `d` on the unit blocks with `d(y, y) = 0`, the triangle inequality and
`d(z, z') ≤ 1` for neighbours, `0 ≤ γ ≤ 1`; the premises of
`ChamberDirac.blockMajorant_deriv_terminalCoarseMaps_le` at `t`: `|S|, |H| ≤ C E`, the
insertion `F_B` on `P_c`, `|Q| ≤ 3/2` and `|Q₁|, |Q'₁| ≤ (9/4) ε` on the diagonal of `P_c`.
CONCLUSION: a row of the kernel of `∂_c D` on the barred rows summed over a coarse block `y'` is at
most `226 C² ε ∑_{z ∈ P_c} e^{-γ d(y, z)} e^{-γ d(z, y')}`, `y` the site of the row: the premise
`hrow₁` of `treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at `C₁ = 226 C²`. -/
theorem sum_norm_barredRows_terminalCoarseMapsDeriv_le {C ι κ Y : Type*} [DecidableEq C]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype Y] [DecidableEq Y]
    (π : ι → Y) (π' : κ → Y) (R : (C → ℂ) → Matrix ι ι ℂ) (A : (C → ℂ) → Matrix κ ι ℂ)
    (A' : (C → ℂ) → Matrix ι κ ℂ) (R₁ : Matrix ι ι ℂ) (A₁ : Matrix κ ι ℂ) (A'₁ : Matrix ι κ ℂ)
    (dY : Y → Y → ℝ) {t : C → ℂ} (c : C) {γ ε CF b : ℝ} {nbr : Y → Y → Prop} [DecidableRel nbr]
    {P : Finset Y}
    (hR : HasDerivAt (fun z ↦ R (update t c z)) R₁ (t c))
    (hA : HasDerivAt (fun z ↦ A (update t c z)) A₁ (t c))
    (hA' : HasDerivAt (fun z ↦ A' (update t c z)) A'₁ (t c))
    (hFt : IsUnit (terminalFineMaps (R t) (A t) (A' t) b).det)
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1)
    (hε : 0 ≤ ε) (hC : 1 ≤ CF) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hS : ∀ y y', blockMajorant π π (terminalPropagatorMaps (R t) (A t) (A' t) b) y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hH : ∀ y y', blockMajorant π π' (terminalFieldMaps (R t) (A t) (A' t) b) y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant π π (terminalFineMapsDeriv b (A t) (A' t) R₁ A₁ A'₁) z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQt : ∀ y z, blockMajorant π' π (A t) y z ≤ 3 / 2 * (if y = z then 1 else 0))
    (hQ₁ : ∀ y z, blockMajorant π' π A₁ y z ≤ 9 / 4 * ε * (if y = z ∧ y ∈ P then 1 else 0))
    (hQ'₁ : ∀ z y', blockMajorant π π' A'₁ z y' ≤ 9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (j : κ ×ₗ Fin 2) (y' : Y) :
    ∑ j' ∈ univ.filter (fun j' : κ ×ₗ Fin 2 ↦ π' (ofLex j').1 = y'),
      ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
        terminalCoarseMapsDeriv b (R t) (A t) (A' t) R₁ A₁ A'₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
      226 * CF ^ 2 * ε * ∑ z ∈ P,
        Real.exp (-(γ * dY (π' (ofLex j).1) z)) * Real.exp (-(γ * dY z y')) := by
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
  have hd : deriv (fun z ↦ terminalCoarseMaps (R (update t c z)) (A (update t c z))
      (A' (update t c z)) b) (t c) = terminalCoarseMapsDeriv b (R (update t c (t c)))
        (A (update t c (t c))) (A' (update t c (t c))) R₁ A₁ A'₁ := by
    open scoped Matrix.Norms.Elementwise in
    exact (hasDerivAt_terminalCoarseMaps (b := b) hR hA hA' hF').deriv
  rw [update_eq_self] at hd
  have hB := blockMajorant_deriv_terminalCoarseMaps_le π π' hR hA hA' hF'
    (E := fun y y' ↦ Real.exp (-(γ * dY y y'))) hE0 hEd hnbr hEn hε hC hb0 hb1
    (by simpa only [update_eq_self] using hS) (by simpa only [update_eq_self] using hH)
    (by simpa only [update_eq_self] using hFB) (by simpa only [update_eq_self] using hQt) hQ₁ hQ'₁
    (π' (ofLex j).1) y'
  refine (sum_norm_barredRows_apply_le_blockMajorant π'
    (terminalCoarseMapsDeriv b (R t) (A t) (A' t) R₁ A₁ A'₁) j y').trans ?_
  rw [← hd]
  exact hB

/-- **The row chain of the mixed coarse derivative on the barred rows, a REDUCTION** (QED3.tex
31a47c5 prop:interacting-local-insertions, eq:interacting-coarse-mixed, l.17481-17488, at
`E(y, y') = e^{-γ d(y, y')}`; proof l.17602-17608). PREMISES, named first: a two-parameter family
of fine operators and block maps with vanishing mixed derivatives of the fine operator and of the
block maps (separated directions), as in
`ChamberDirac.blockMajorant_deriv_deriv_terminalCoarseMaps_le`; a distance `d` on the unit blocks
with `d(y, y) = 0`, the triangle inequality and `d(z, z') ≤ 1` for neighbours, `0 ≤ γ ≤ 1`; the
inputs `|S|, |H| ≤ C E` at the base point, the insertions on `P_c`, `P_{c'}`, `|Q| ≤ 3/2` and the
block-map derivatives on the diagonals. CONCLUSION, with `C_H = 203 M C²`: a row of the kernel of
the mixed derivative on the barred rows summed over a coarse block `y'` is at most
`C_H² ε ε' ∑_{z ∈ P_c, z' ∈ P_{c'}} (E(y, z) E(z, z') E(z', y') + E(y, z') E(z', z) E(z, y'))`:
the premise `hrow₂` of `treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport`. -/
theorem sum_norm_barredRows_deriv_deriv_terminalCoarseMaps_le {ι κ Y : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Y] [DecidableEq Y] (π : ι → Y)
    (π' : κ → Y) {R : ℂ → ℂ → Matrix ι ι ℂ} {Q : ℂ → ℂ → Matrix κ ι ℂ}
    {Q' : ℂ → ℂ → Matrix ι κ ℂ} {R₁ : ℂ → Matrix ι ι ℂ} {Q₁ : ℂ → Matrix κ ι ℂ}
    {Q'₁ : ℂ → Matrix ι κ ℂ} {R₂ : Matrix ι ι ℂ} {Q₂ : Matrix κ ι ℂ} {Q'₂ : Matrix ι κ ℂ}
    {b : ℝ} (dY : Y → Y → ℝ) {γ : ℝ}
    (h1R : ∀ s', HasDerivAt (fun s ↦ R s s') (R₁ s') 0)
    (h1Q : ∀ s', HasDerivAt (fun s ↦ Q s s') (Q₁ s') 0)
    (h1Q' : ∀ s', HasDerivAt (fun s ↦ Q' s s') (Q'₁ s') 0) (h2R : HasDerivAt (R 0) R₂ 0)
    (h2Q : HasDerivAt (Q 0) Q₂ 0) (h2Q' : HasDerivAt (Q' 0) Q'₂ 0)
    (h12F : HasDerivAt (fun s' ↦ terminalFineMapsDeriv b (Q 0 s') (Q' 0 s') (R₁ s') (Q₁ s')
      (Q'₁ s')) 0 0) (h12Q : HasDerivAt Q₁ 0 0) (h12Q' : HasDerivAt Q'₁ 0 0)
    (hF : IsUnit (terminalFineMaps (R 0 0) (Q 0 0) (Q' 0 0) b).det)
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {nbr : Y → Y → Prop} [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1) {P P' : Finset Y} {ε ε' : ℝ}
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {CF M : ℝ} (hC : 1 ≤ CF) (hM : 1 ≤ M) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1)
    (hS : ∀ y y', blockMajorant π π (terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b) y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hH : ∀ y y', blockMajorant π π' (terminalFieldMaps (R 0 0) (Q 0 0) (Q' 0 0) b) y y' ≤
      CF * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant π π
      (terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) (R₁ 0) (Q₁ 0) (Q'₁ 0)) z z' ≤
        ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFB' : ∀ z z', blockMajorant π π (terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) R₂ Q₂ Q'₂) z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQt : ∀ y z, blockMajorant π' π (Q 0 0) y z ≤ 3 / 2 * (if y = z then 1 else 0))
    (hQB : ∀ y z, blockMajorant π' π (Q₁ 0) y z ≤ 9 / 4 * ε * (if y = z ∧ y ∈ P then 1 else 0))
    (hQB' : ∀ y z, blockMajorant π' π Q₂ y z ≤ 9 / 4 * ε' * (if y = z ∧ y ∈ P' then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant π π' (Q'₁ 0) z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'B' : ∀ z y', blockMajorant π π' Q'₂ z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0)) (j : κ ×ₗ Fin 2) (y' : Y) :
    ∑ j' ∈ univ.filter (fun j' : κ ×ₗ Fin 2 ↦ π' (ofLex j').1 = y'),
      ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
        deriv (fun s' ↦ deriv (fun s ↦ terminalCoarseMaps (R s s') (Q s s') (Q' s s') b) 0) 0
          (ofLex j).1 (ofLex j').1 else 0‖ ≤
      (203 * M * CF ^ 2) ^ 2 * ε * ε' * ∑ z ∈ P, ∑ z' ∈ P',
        (Real.exp (-(γ * dY (π' (ofLex j).1) z)) * Real.exp (-(γ * dY z z')) *
            Real.exp (-(γ * dY z' y')) +
          Real.exp (-(γ * dY (π' (ofLex j).1) z')) * Real.exp (-(γ * dY z' z)) *
            Real.exp (-(γ * dY z y'))) := by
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
  have hB := blockMajorant_deriv_deriv_terminalCoarseMaps_le π π' h1R h1Q h1Q' h2R h2Q h2Q' h12F
    h12Q h12Q' hF (E := fun y y' ↦ Real.exp (-(γ * dY y y'))) hE0 hEd hnbr hEn hε hε' hC hM hb0
    hb1 hS hH hFB hFB' hQt hQB hQB' hQ'B hQ'B' (π' (ofLex j).1) y'
  exact (sum_norm_barredRows_apply_le_blockMajorant π' _ j y').trans hB

end AbelianGauge
