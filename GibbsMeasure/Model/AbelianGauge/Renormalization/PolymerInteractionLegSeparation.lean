/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockMapsSeparated

/-!
# The separation premises of the mixed leg derivatives at the block averages with phases

QED3.tex 31a47c5, proof of prop:interacting-local-insertions (l.17543-17551): if the supports of
two directions are separated by `M + 2`, the mixed derivatives of the fine operator, of the
averages, of `J P_* J^*`, of `F_*` and of the Hölder phases vanish; each entry is the exponential
of a linear phase supported in a unit block, a single external bond or a coordinate box of
diameter at most `M`, so two separated directions cannot both occur in one phase. Here
`P c ⊆ Y` is the set of unit blocks of a direction `c` (the print's `P_B`, l.17346-17349).

* `AbelianGauge.dependsOn_compl_singleton_or_of_dist`: a function depending only on the
  directions whose blocks meet a set of diameter at most `M + 1` does not depend on `c` or does
  not depend on `c'` when `d(P c, P c') ≥ M + 2`.
* `AbelianGauge.hasDerivAt_terminalFineMapsDeriv_blockMaps_and_phases_of_dist`: the separation
  premises `hF₁₂`, `hA'₁₂`, `hU₁₂` of
  `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated` at the block averages with
  phases, from the locality of the data and `d(P c, P c') ≥ M + 2`, a REDUCTION.
-/

@[expose] public section

noncomputable section

open Filter Function Matrix AffineSignedPerm ChamberDirac Topology

namespace AbelianGauge

/-- **A phase meets at most one of two separated directions**: if `f` depends only on the
directions `x` whose block set `P x` meets `σ`, `σ` has diameter at most `M + 1` for `dY`, and
`d(P c, P c') ≥ M + 2`, then `f` does not depend on `c` or does not depend on `c'`. -/
theorem dependsOn_compl_singleton_or_of_dist {C Y α β : Type*} {f : (C → α) → β}
    {P : C → Finset Y} {σ : Finset Y} {dY : Y → Y → ℝ} {M : ℝ} {c c' : C}
    (hf : DependsOn f {x | ∃ y ∈ σ, y ∈ P x}) (hσ : ∀ y ∈ σ, ∀ y' ∈ σ, dY y y' ≤ M + 1)
    (hsep : ∀ y ∈ P c, ∀ y' ∈ P c', M + 2 ≤ dY y y') :
    DependsOn f {c}ᶜ ∨ DependsOn f {c'}ᶜ := by
  by_cases h : ∃ y ∈ σ, y ∈ P c
  · obtain ⟨y, hyσ, hyP⟩ := h
    refine Or.inr (hf.mono fun x hx ↦ Set.mem_compl_singleton_iff.2 fun hxc ↦ ?_)
    rw [Set.mem_ofPred_eq, hxc] at hx
    obtain ⟨y', hy'σ, hy'P⟩ := hx
    have h1 := hsep y hyP y' hy'P
    have h2 := hσ y hyσ y' hy'σ
    linarith
  · refine Or.inl (hf.mono fun x hx ↦ Set.mem_compl_singleton_iff.2 fun hxc ↦ h ?_)
    rw [Set.mem_ofPred_eq, hxc] at hx
    exact hx

/-- **The separation premises of the mixed leg derivatives at the block averages with phases, a
REDUCTION** (QED3.tex 31a47c5, proof of prop:interacting-local-insertions, l.17543-17551, under
the hypothesis `d(P_B, P_{B'}) ≥ M + 2` of eq:interacting-coarse-mixed, l.17481, and of
eq:interacting-leg-mixed, l.17505). PREMISES, named first: the locality of the data as functions
of the field coordinates `u`: an entry `(a, a')` of the fine operator `R(u)` depends only on the
directions `x` whose block set `P x` contains the block of `a`; the phase `ψ(u)(v)` only on those
whose `P x` contains the block of `v`, sites of one block of `β` lying in one unit block; the
Hölder phase `U(u)(q)` only on those whose `P x` meets the box `box q` of `q`, of diameter at most
`M + 1`; `d(P c, P c') ≥ M + 2` with `d(y, y) = 0`, `0 ≤ M`; for `w` near `t_{c'}` the
`t_c`-derivatives `(R₁, Q₁, Q♯₁, U₁)(w)` of `(R, Q(ψ), Q♯(ψ), U)` at `t[c' ↦ w]` and the
`t_{c'}`-derivatives `(Q₂, Q♯₂)` of the block maps at `t`. CONCLUSION: the premises `hF₁₂`,
`hA'₁₂`, `hU₁₂` of `sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated` at
`A(u) = Q(ψ(u))`, `A'(u) = Q♯(ψ(u))`. The barred premises are the same statement at the barred
datum (the phases `ψ(u)⁻¹` keep the locality of `ψ`, `DependsOn.inv`). -/
theorem hasDerivAt_terminalFineMapsDeriv_blockMaps_and_phases_of_dist {V B s C Q Y : Type*}
    [Fintype V] [Fintype B] [DecidableEq B] [Fintype s] [DecidableEq s] [DecidableEq C]
    (β : V → B) (πV : V → Y) (R : (C → ℂ) → Matrix (V × s) (V × s) ℂ)
    (ψ : (C → ℂ) → V → ℂˣ) (U : (C → ℂ) → Q → ℂ) (R₁ : ℂ → Matrix (V × s) (V × s) ℂ)
    (A₁ : ℂ → Matrix (B × s) (V × s) ℂ) (A'₁ : ℂ → Matrix (V × s) (B × s) ℂ) (U₁ : ℂ → Q → ℂ)
    (A₂ : Matrix (B × s) (V × s) ℂ) (A'₂ : Matrix (V × s) (B × s) ℂ) (P : C → Finset Y)
    (box : Q → Finset Y) (dY : Y → Y → ℝ) {t : C → ℂ} (c c' : C) {M b : ℝ}
    (hRloc : ∀ a a', DependsOn (fun u ↦ R u a a') {x | πV a.1 ∈ P x})
    (hψloc : ∀ v, DependsOn (fun u ↦ ψ u v) {x | πV v ∈ P x})
    (hβ : ∀ v v', β v = β v' → πV v = πV v')
    (hUloc : ∀ q, DependsOn (fun u ↦ U u q) {x | ∃ y ∈ box q, y ∈ P x})
    (hbox : ∀ q, ∀ y ∈ box q, ∀ y' ∈ box q, dY y y' ≤ M + 1) (hd0 : ∀ y, dY y y = 0)
    (hM : 0 ≤ M) (hsep : ∀ y ∈ P c, ∀ y' ∈ P c', M + 2 ≤ dY y y')
    (hR₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt (fun z ↦ R (update (update t c' w) c z)) (R₁ w) (t c))
    (hA₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt
      (fun z ↦ blockAverageUnits (s := s) β (ψ (update (update t c' w) c z))) (A₁ w) (t c))
    (hA'₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt
      (fun z ↦ blockLiftUnits (s := s) β (ψ (update (update t c' w) c z))) (A'₁ w) (t c))
    (hU₁ : ∀ᶠ w in 𝓝 (t c'), ∀ q,
      HasDerivAt (fun z ↦ U (update (update t c' w) c z) q) (U₁ w q) (t c))
    (hA₂ : HasDerivAt (fun w ↦ blockAverageUnits (s := s) β (ψ (update t c' w))) A₂ (t c'))
    (hA'₂ : HasDerivAt (fun w ↦ blockLiftUnits (s := s) β (ψ (update t c' w))) A'₂ (t c')) :
    HasDerivAt (fun w ↦ terminalFineMapsDeriv b
        (blockAverageUnits (s := s) β (ψ (update t c' w)))
        (blockLiftUnits (s := s) β (ψ (update t c' w))) (R₁ w) (A₁ w) (A'₁ w)) 0 (t c') ∧
      HasDerivAt A'₁ 0 (t c') ∧ ∀ q, HasDerivAt (fun w ↦ U₁ w q) 0 (t c') := by
  have hdisj : ∀ y ∈ P c, y ∉ P c' := fun y hy hy' ↦ by
    have h := hsep y hy y hy'
    rw [hd0] at h
    linarith
  have hRs : ∀ a a', DependsOn (fun u ↦ R u a a') {c}ᶜ ∨
      DependsOn (fun u ↦ R u a a') {c'}ᶜ := fun a a' ↦
    dependsOn_compl_singleton_or_of_dist (P := P) (σ := {πV a.1}) (dY := dY) (M := M)
      ((hRloc a a').mono fun x hx ↦ ⟨πV a.1, Finset.mem_singleton_self _, hx⟩)
      (fun y hy y' hy' ↦ by
        rw [Finset.mem_singleton.1 hy, Finset.mem_singleton.1 hy', hd0]
        linarith) hsep
  have hψs : ∀ v v', β v = β v' →
      DependsOn (fun u ↦ ψ u v) {c}ᶜ ∨ DependsOn (fun u ↦ ψ u v') {c'}ᶜ := fun v v' hvv ↦ by
    by_cases h : πV v ∈ P c
    · refine Or.inr ((hψloc v').mono fun x hx ↦ Set.mem_compl_singleton_iff.2 fun hxc ↦ ?_)
      rw [Set.mem_ofPred_eq, hxc, ← hβ v v' hvv] at hx
      exact hdisj _ h hx
    · refine Or.inl ((hψloc v).mono fun x hx ↦ Set.mem_compl_singleton_iff.2 fun hxc ↦ h ?_)
      rw [Set.mem_ofPred_eq, hxc] at hx
      exact hx
  obtain ⟨hF, hA'⟩ := hasDerivAt_terminalFineMapsDeriv_blockMaps_of_separated β R ψ R₁ A₁ A'₁ A₂
    A'₂ c c' b hRs hψs hR₁ hA₁ hA'₁ hA₂ hA'₂
  refine ⟨hF, hA', fun q ↦ ?_⟩
  have hg := hU₁.mono fun w hw ↦ hw q
  rcases dependsOn_compl_singleton_or_of_dist (hUloc q) (hbox q) hsep with h | h
  · exact _root_.hasDerivAt_zero_of_hasDerivAt_update_of_dependsOn h
      (Or.inl (Set.notMem_compl_iff.2 (Set.mem_singleton c))) hg
  · exact _root_.hasDerivAt_zero_of_hasDerivAt_update_of_dependsOn h
      (Or.inr (Set.notMem_compl_iff.2 (Set.mem_singleton c'))) hg

end AbelianGauge
