/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField

/-!
# The background-field map

The chart of constrained critical points of `exists_backgroundField_of_linear` as a predicate
(`IsBackgroundFieldChart`): a map `ψ = (Z, λ)` of the coarse data, analytic at `0` with
`ψ 0 = (0, 0)`, whose values near `0` are constrained critical points of the holomorphic Wilson
action with multipliers, and which near `(0, 0, 0)` are the only ones. **The background field**
`backgroundField A L N o τ` is such a chart, chosen once (`isBackgroundFieldChart_backgroundField`,
for a faithful positive trace on a finite-dimensional C⋆-algebra and an ordering `o` of all the
directions); the uniqueness clause makes every statement about it independent of the choice near
`0`. Its real structure and its covariance under constant gauge transformations are those of any
chart (`IsBackgroundFieldChart.eventually_axialStar`,
`IsBackgroundFieldChart.eventually_axialConj`).
-/

@[expose] public section

open Filter Topology ComplexConjugate

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N]

variable (A L N) in
/-- **A chart of the constrained critical points** of the holomorphic Wilson action at the flat
field: `ψ = (Z, λ)` with `ψ 0 = (0, 0)`, analytic at `0`, such that for coarse data `b` near `0`
the axial field `Z b` satisfies the constraint `-i log M(exp (i Z b)) = b` and is critical on the
constraint set with multiplier `λ b`, and near `(0, 0, 0)` these are the only constrained
critical points. -/
def IsBackgroundFieldChart (o : List ι) (τ : A →L[ℂ] ℂ)
    (ψ : (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)) : Prop :=
  ψ 0 = (0, 0) ∧ AnalyticAt ℂ ψ 0 ∧
    (∀ᶠ b in 𝓝 0, axialConstraint A L N o (ψ b).1 = b ∧
      fderiv ℂ (axialWilson A L N o τ) (ψ b).1 =
        (ψ b).2 ∘L fderiv ℂ (axialConstraint A L N o) (ψ b).1) ∧
    ∀ᶠ p in 𝓝 ((0, (0, 0)) : (LatticeLink (ι → ZMod N) ι → A) ×
        (axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A))),
      (axialConstraint A L N o p.2.1 = p.1 ∧ fderiv ℂ (axialWilson A L N o τ) p.2.1 =
        p.2.2 ∘L fderiv ℂ (axialConstraint A L N o) p.2.1) ↔ ψ p.1 = p.2

open Classical in
variable (A L N) in
/-- **The background field** of the holomorphic Wilson action at the flat field (T. Bałaban,
CMP 102 (1985), Theorem 1 and Proposition 9, one averaging step on the torus): a chart of the
constrained critical points (`IsBackgroundFieldChart`), `(Z b, λ b)` the axial background field
and the Lagrange multiplier of the coarse data `b`; `0` if there is no chart. -/
noncomputable def backgroundField (o : List ι) (τ : A →L[ℂ] ℂ) :
    (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A) :=
  if h : ∃ ψ, IsBackgroundFieldChart A L N o τ ψ then Classical.choose h else 0

open scoped ComplexOrder in
/-- **The background field is a chart of the constrained critical points**, for a faithful
positive trace on a finite-dimensional C⋆-algebra and an ordering of all the directions. -/
theorem isBackgroundFieldChart_backgroundField [FiniteDimensional ℂ A] {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    IsBackgroundFieldChart A L N o τ (backgroundField A L N o τ) := by
  have h : ∃ ψ, IsBackgroundFieldChart A L N o τ ψ := by
    obtain ⟨ψ, h0, ha, heq, huniq, -⟩ :=
      exists_backgroundField (L := L) (N := N) τ ho ho' hτ hpos hfaith
    exact ⟨ψ, h0, ha, heq, huniq⟩
  simp only [backgroundField, h, ↓reduceDIte]
  exact Classical.choose_spec h

namespace IsBackgroundFieldChart

variable {o : List ι} {τ : A →L[ℂ] ℂ}
  {ψ : (LatticeLink (ι → ZMod N) ι → A) →
    axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}

theorem tendsto_fst (h : IsBackgroundFieldChart A L N o τ ψ) :
    Tendsto (fun b ↦ (ψ b).1) (𝓝 0) (𝓝 0) := by
  have := (continuous_fst.continuousAt (x := ψ 0)).comp h.2.1.continuousAt
  simpa [ContinuousAt, Function.comp_def, h.1] using this

theorem tendsto_snd (h : IsBackgroundFieldChart A L N o τ ψ) :
    Tendsto (fun b ↦ (ψ b).2) (𝓝 0) (𝓝 0) := by
  have := (continuous_snd.continuousAt (x := ψ 0)).comp h.2.1.continuousAt
  simpa [ContinuousAt, Function.comp_def, h.1] using this

/-- **Real data give a Hermitian background field with real multiplier.** -/
theorem eventually_axialStar (h : IsBackgroundFieldChart A L N o τ ψ)
    (hτstar : ∀ a, τ (star a) = conj (τ a)) :
    ∀ᶠ b in 𝓝 0, fieldStar b = b →
      axialStar o (ψ b).1 = (ψ b).1 ∧ conjDual (ψ b).2 = (ψ b).2 :=
  eventually_axialStar_backgroundField τ hτstar h.1 h.2.1.continuousAt h.2.2.1 h.2.2.2

/-- **Covariance under constant gauge transformations.** -/
theorem eventually_axialConj (h : IsBackgroundFieldChart A L N o τ ψ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (g : Aˣ) :
    ∀ᶠ b in 𝓝 0, ψ (fieldConj g b) = (axialConj o g (ψ b).1, (ψ b).2 ∘L fieldConj g⁻¹) :=
  eventually_axialConj_backgroundField τ hτ h.1 h.2.1.continuousAt h.2.2.1 h.2.2.2 g

end IsBackgroundFieldChart

end LatticeGauge
