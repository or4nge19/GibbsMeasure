/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockMean
public import GibbsMeasure.Model.ChamberDirac.TerminalInsertion
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.MixedUpdateSeparated

/-!
# Mixed derivatives of the terminal fine operator at block maps with phases

QED3.tex 31a47c5, proof of prop:interacting-local-insertions (l.17543-17551): for separated
directions the mixed derivatives of the fine operator, of the averages and of `J P_* J^*` vanish,
since each entry is the exponential of a phase that cannot contain both directions, and the
remaining product terms of `J P_* J^*` have disjoint unit-block supports. Here the data are
functions of coordinates `u`: a fine operator `R(u)` and phases `ψ(u)` defining the block average
`Q(ψ)` and its reverse `Q♯(ψ)`.

* `AffineSignedPerm.dependsOn_blockLiftUnits_apply`,
  `AffineSignedPerm.dependsOn_blockAverageUnits_apply`: an entry of a block map depends only on
  the coordinates its phase depends on.
* `ChamberDirac.mul_eq_zero_of_hasDerivAt_blockLiftUnits_blockAverageUnits`: the product of a
  `t_c`-derivative of `Q♯(ψ)` and a `t_{c'}`-derivative of `Q(ψ)` vanishes when, for two sites of
  one block, the phase of the first does not depend on `u_c` or that of the second does not
  depend on `u_{c'}`.
* `ChamberDirac.hasDerivAt_terminalFineMapsDeriv_blockMaps_of_separated`: if every entry of `R`
  does not depend on `u_c` or does not depend on `u_{c'}`, and the phases are separated as
  above, then along `w ↦ t[c' ↦ w]` the `t_c`-derivative of the fine operator `R + b Q♯ Q` and that
  of `Q♯` have the derivative `0` at `t_{c'}`.
-/

@[expose] public section

noncomputable section

open Filter Function Finset Matrix Topology

namespace AffineSignedPerm

/-- **An entry of the reverse block average depends where its phase does**: if, when the entry
`(a, e)` of `Q♯(ψ(u))` is not forced to vanish, the phase `ψ(u)(a.1)` depends only on the
coordinates in `S`, then so does the entry. -/
theorem dependsOn_blockLiftUnits_apply {V B s C α : Type*} [DecidableEq B] [DecidableEq s]
    (β : V → B) (ψ : (C → α) → V → ℂˣ) {S : Set C} (a : V × s) (e : B × s)
    (h : β a.1 = e.1 ∧ a.2 = e.2 → DependsOn (fun u ↦ ψ u a.1) S) :
    DependsOn (fun u ↦ blockLiftUnits (s := s) β (ψ u) a e) S := by
  by_cases hc : β a.1 = e.1 ∧ a.2 = e.2
  · exact fun x y hxy ↦ by
      have hxy' : ψ x a.1 = ψ y a.1 := h hc hxy
      simp only [blockLiftUnits, Matrix.of_apply, hxy']
  · exact fun x y _ ↦ by simp only [blockLiftUnits, Matrix.of_apply, hc, ↓reduceIte]

/-- **An entry of the block average depends where its phase does**: if, when the entry `(e, a)`
of `Q(ψ(u))` is not forced to vanish, the phase `ψ(u)(a.1)` depends only on the coordinates in
`S`, then so does the entry. -/
theorem dependsOn_blockAverageUnits_apply {V B s C α : Type*} [Fintype V] [DecidableEq B]
    [DecidableEq s] (β : V → B) (ψ : (C → α) → V → ℂˣ) {S : Set C} (e : B × s) (a : V × s)
    (h : β a.1 = e.1 ∧ a.2 = e.2 → DependsOn (fun u ↦ ψ u a.1) S) :
    DependsOn (fun u ↦ blockAverageUnits (s := s) β (ψ u) e a) S := by
  by_cases hc : β a.1 = e.1 ∧ a.2 = e.2
  · exact fun x y hxy ↦ by
      have hxy' : ψ x a.1 = ψ y a.1 := h hc hxy
      simp only [blockAverageUnits, Matrix.of_apply, hxy']
  · exact fun x y _ ↦ by simp only [blockAverageUnits, Matrix.of_apply, hc, ↓reduceIte]

end AffineSignedPerm

namespace ChamberDirac

open AffineSignedPerm

/-- **The cross terms of `Q♯ Q` for separated directions vanish** (QED3.tex 31a47c5, proof of
prop:interacting-local-insertions, l.17549-17551: "the remaining product terms have disjoint
unit-block supports"). If, for two sites `v`, `v'` of one block, `ψ(u)(v)` does not depend on
`u_c` or `ψ(u)(v')` does not depend on `u_{c'}`, then the product of the `t_c`-derivative `L₁` of
`Q♯(ψ)` and the `t_{c'}`-derivative `A₂` of `Q(ψ)` at `t` is zero. -/
theorem mul_eq_zero_of_hasDerivAt_blockLiftUnits_blockAverageUnits {V B s C : Type*} [Fintype V]
    [Fintype B] [DecidableEq B] [Fintype s] [DecidableEq s] [DecidableEq C] (β : V → B)
    (ψ : (C → ℂ) → V → ℂˣ) {t : C → ℂ} {c c' : C} {L₁ : Matrix (V × s) (B × s) ℂ}
    {A₂ : Matrix (B × s) (V × s) ℂ}
    (hψs : ∀ v v', β v = β v' →
      DependsOn (fun u ↦ ψ u v) {c}ᶜ ∨ DependsOn (fun u ↦ ψ u v') {c'}ᶜ)
    (hL : HasDerivAt (fun z ↦ blockLiftUnits (s := s) β (ψ (update t c z))) L₁ (t c))
    (hA : HasDerivAt (fun w ↦ blockAverageUnits (s := s) β (ψ (update t c' w))) A₂ (t c')) :
    L₁ * A₂ = 0 :=
  Matrix.mul_eq_zero_of_hasDerivAt_update_of_dependsOn
    (P := fun u ↦ blockLiftUnits (s := s) β (ψ u))
    (Q := fun u ↦ blockAverageUnits (s := s) β (ψ u)) hL hA fun a e a'' ↦ by
      by_cases hl : β a.1 = e.1 ∧ a.2 = e.2
      · by_cases hr : β a''.1 = e.1 ∧ a''.2 = e.2
        · rcases hψs a.1 a''.1 (hl.1.trans hr.1.symm) with h | h
          · exact Or.inl (dependsOn_blockLiftUnits_apply β ψ a e fun _ ↦ h)
          · exact Or.inr (dependsOn_blockAverageUnits_apply β ψ e a'' fun _ ↦ h)
        · exact Or.inr (dependsOn_blockAverageUnits_apply β ψ e a'' fun h ↦ absurd h hr)
      · exact Or.inl (dependsOn_blockLiftUnits_apply β ψ a e fun h ↦ absurd h hl)

/-- **The mixed derivatives of the terminal fine operator at block maps with phases vanish for
separated directions** (QED3.tex 31a47c5, proof of prop:interacting-local-insertions,
l.17543-17551). Let `R(u)` be a fine operator and `ψ(u)` phases of a partition `β` of the sites,
functions of coordinates `u`; for `w` near `t_{c'}` let `(R₁, Q₁, Q♯₁)(w)` be the
`t_c`-derivatives of `(R, Q(ψ), Q♯(ψ))` at `t[c' ↦ w]`, and `(Q₂, Q♯₂)` the
`t_{c'}`-derivatives of the block maps at `t`. If every entry of `R` does not depend on `u_c` or
does not depend on `u_{c'}`, and for two sites `v`, `v'` of one block `ψ(u)(v)` does not depend on
`u_c` or `ψ(u)(v')` does not depend on `u_{c'}`, then the fine-operator derivative
`F_B(w) = R₁ + b (Q♯₁ Q + Q♯ Q₁)` and `Q♯₁` have the derivative `0` at `t_{c'}`. -/
theorem hasDerivAt_terminalFineMapsDeriv_blockMaps_of_separated {V B s C : Type*} [Fintype V]
    [Fintype B] [DecidableEq B] [Fintype s] [DecidableEq s] [DecidableEq C] (β : V → B)
    (R : (C → ℂ) → Matrix (V × s) (V × s) ℂ) (ψ : (C → ℂ) → V → ℂˣ)
    (R₁ : ℂ → Matrix (V × s) (V × s) ℂ) (A₁ : ℂ → Matrix (B × s) (V × s) ℂ)
    (A'₁ : ℂ → Matrix (V × s) (B × s) ℂ) (A₂ : Matrix (B × s) (V × s) ℂ)
    (A'₂ : Matrix (V × s) (B × s) ℂ) {t : C → ℂ} (c c' : C) (b : ℝ)
    (hRs : ∀ a a', DependsOn (fun u ↦ R u a a') {c}ᶜ ∨ DependsOn (fun u ↦ R u a a') {c'}ᶜ)
    (hψs : ∀ v v', β v = β v' →
      DependsOn (fun u ↦ ψ u v) {c}ᶜ ∨ DependsOn (fun u ↦ ψ u v') {c'}ᶜ)
    (hR₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt (fun z ↦ R (update (update t c' w) c z)) (R₁ w) (t c))
    (hA₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt
      (fun z ↦ blockAverageUnits (s := s) β (ψ (update (update t c' w) c z))) (A₁ w) (t c))
    (hA'₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt
      (fun z ↦ blockLiftUnits (s := s) β (ψ (update (update t c' w) c z))) (A'₁ w) (t c))
    (hA₂ : HasDerivAt (fun w ↦ blockAverageUnits (s := s) β (ψ (update t c' w))) A₂ (t c'))
    (hA'₂ : HasDerivAt (fun w ↦ blockLiftUnits (s := s) β (ψ (update t c' w))) A'₂ (t c')) :
    HasDerivAt (fun w ↦ terminalFineMapsDeriv b
        (blockAverageUnits (s := s) β (ψ (update t c' w)))
        (blockLiftUnits (s := s) β (ψ (update t c' w))) (R₁ w) (A₁ w) (A'₁ w)) 0 (t c') ∧
      HasDerivAt A'₁ 0 (t c') := by
  -- the mixed derivatives of the entries vanish
  have hR0 : HasDerivAt R₁ 0 (t c') :=
    Matrix.hasDerivAt_zero_of_hasDerivAt_update_of_dependsOn (P := R) hRs hR₁
  have hA0 : HasDerivAt A₁ 0 (t c') :=
    Matrix.hasDerivAt_zero_of_hasDerivAt_update_of_dependsOn
      (P := fun u ↦ blockAverageUnits (s := s) β (ψ u))
      (fun e a ↦ (hψs a.1 a.1 rfl).imp
        (fun h ↦ dependsOn_blockAverageUnits_apply β ψ e a fun _ ↦ h)
        (fun h ↦ dependsOn_blockAverageUnits_apply β ψ e a fun _ ↦ h)) hA₁
  have hA'0 : HasDerivAt A'₁ 0 (t c') :=
    Matrix.hasDerivAt_zero_of_hasDerivAt_update_of_dependsOn
      (P := fun u ↦ blockLiftUnits (s := s) β (ψ u))
      (fun a e ↦ (hψs a.1 a.1 rfl).imp
        (fun h ↦ dependsOn_blockLiftUnits_apply β ψ a e fun _ ↦ h)
        (fun h ↦ dependsOn_blockLiftUnits_apply β ψ a e fun _ ↦ h)) hA'₁
  -- the cross terms of `Q♯ Q` have disjoint block supports
  have h1 := hA'₁.self_of_nhds
  have h2 := hA₁.self_of_nhds
  rw [Function.update_eq_self c' t] at h1 h2
  have hc1 : A'₁ (t c') * A₂ = 0 :=
    mul_eq_zero_of_hasDerivAt_blockLiftUnits_blockAverageUnits β ψ hψs h1 hA₂
  have hc2 : A'₂ * A₁ (t c') = 0 :=
    mul_eq_zero_of_hasDerivAt_blockLiftUnits_blockAverageUnits β ψ
      (fun v v' hvv ↦ (hψs v' v hvv.symm).symm) hA'₂ h2
  -- the derivative of the fine-operator derivative
  refine ⟨?_, hA'0⟩
  open scoped Matrix.Norms.Elementwise in
  refine (hR0.add (((hA'0.matrix_mul hA₂).add (hA'₂.matrix_mul hA0)).const_smul
    (b : ℂ))).congr_deriv ?_
  simp [hc1, hc2]

end ChamberDirac
