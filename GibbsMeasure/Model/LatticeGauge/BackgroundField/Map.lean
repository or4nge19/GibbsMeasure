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
(`IsBackgroundFieldChart`), for a coarse constraint `G` (default: the double-contour constraint
`coarseLogC`, CMP 109 (0.4); the constraint (0.12) is `barycentricCoarseLogC r`): a map
`ψ = (Z, λ)` of the coarse data, analytic at `0` with `ψ 0 = (0, 0)`, whose values near `0` are
constrained critical points of the holomorphic Wilson action with multipliers, and which near
`(0, 0, 0)` are the only ones. **The background field** `backgroundField A L N o τ G` is such a
chart, chosen once (`isBackgroundFieldChart_backgroundField`, for a faithful positive trace on a
finite-dimensional C⋆-algebra, an ordering `o` of all the directions and every `G` vanishing and
analytic at `0` with linearisation `linearAverageC`); the uniqueness clause makes every statement
about it independent of the choice near `0`. Its real structure and its covariance under constant
gauge transformations are those of any chart of a constraint with these symmetries near `0`
(`IsBackgroundFieldChart.eventually_axialStar`, `IsBackgroundFieldChart.eventually_axialConj`).
-/

@[expose] public section

open Filter Topology ComplexConjugate

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N]

variable (A L N) in
/-- **A chart of the constrained critical points** of the holomorphic Wilson action at the flat
field for the coarse constraint `G` (default: the double-contour constraint `coarseLogC`):
`ψ = (Z, λ)` with `ψ 0 = (0, 0)`, analytic at `0`, such that for coarse data `b` near `0` the
axial field `Z b` satisfies the constraint `G (Z b) = b` and is critical on the constraint set
with multiplier `λ b`, and near `(0, 0, 0)` these are the only constrained critical points. -/
def IsBackgroundFieldChart (o : List ι) (τ : A →L[ℂ] ℂ)
    (ψ : (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A))
    (G : (LatticeLink (ι → ZMod (L * N)) ι → A) → LatticeLink (ι → ZMod N) ι → A :=
      coarseLogC L N) : Prop :=
  ψ 0 = (0, 0) ∧ AnalyticAt ℂ ψ 0 ∧
    (∀ᶠ b in 𝓝 0, axialConstraint A L N o G (ψ b).1 = b ∧
      fderiv ℂ (axialWilson A L N o τ) (ψ b).1 =
        (ψ b).2 ∘L fderiv ℂ (axialConstraint A L N o G) (ψ b).1) ∧
    ∀ᶠ p in 𝓝 ((0, (0, 0)) : (LatticeLink (ι → ZMod N) ι → A) ×
        (axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A))),
      (axialConstraint A L N o G p.2.1 = p.1 ∧ fderiv ℂ (axialWilson A L N o τ) p.2.1 =
        p.2.2 ∘L fderiv ℂ (axialConstraint A L N o G) p.2.1) ↔ ψ p.1 = p.2

open Classical in
variable (A L N) in
/-- **The background field** of the holomorphic Wilson action at the flat field for the coarse
constraint `G` (T. Bałaban, CMP 102 (1985), Theorem 1 and Proposition 9, one averaging step on
the torus): a chart of the constrained critical points (`IsBackgroundFieldChart`), `(Z b, λ b)`
the axial background field and the Lagrange multiplier of the coarse data `b`; `0` if there is no
chart. -/
noncomputable def backgroundField (o : List ι) (τ : A →L[ℂ] ℂ)
    (G : (LatticeLink (ι → ZMod (L * N)) ι → A) → LatticeLink (ι → ZMod N) ι → A) :
    (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A) :=
  if h : ∃ ψ, IsBackgroundFieldChart A L N o τ ψ G then Classical.choose h else 0

open scoped ComplexOrder in
/-- **The background field is a chart of the constrained critical points**, for a faithful
positive trace on a finite-dimensional C⋆-algebra, an ordering of all the directions and a coarse
constraint `G` vanishing and analytic at `0` with linearisation `linearAverageC` (the
double-contour constraint `coarseLogC`; the constraint (0.12) for small radii,
`eventually_isBackgroundFieldChart_backgroundField_barycentric`). -/
theorem isBackgroundFieldChart_backgroundField [FiniteDimensional ℂ A] {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → LatticeLink (ι → ZMod N) ι → A}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) :
    IsBackgroundFieldChart A L N o τ (backgroundField A L N o τ G) G := by
  have h : ∃ ψ, IsBackgroundFieldChart A L N o τ ψ G :=
    exists_backgroundField_of_linear o τ hτ hpos hfaith hG
      (fun B ↦ ⟨faceFieldC L N B, faceFieldC_mem_axialFields o B, linearAverageC_faceFieldC B⟩)
      (fun _ hh hc hQ ↦ eq_zero_of_curlC_eq_zero ho ho' hh hc hQ)
  simp only [backgroundField, h, ↓reduceDIte]
  exact Classical.choose_spec h

namespace IsBackgroundFieldChart

variable {o : List ι} {τ : A →L[ℂ] ℂ}
  {ψ : (LatticeLink (ι → ZMod N) ι → A) →
    axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}
  {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → LatticeLink (ι → ZMod N) ι → A}

theorem tendsto_fst (h : IsBackgroundFieldChart A L N o τ ψ G) :
    Tendsto (fun b ↦ (ψ b).1) (𝓝 0) (𝓝 0) := by
  have := (continuous_fst.continuousAt (x := ψ 0)).comp h.2.1.continuousAt
  simpa [ContinuousAt, Function.comp_def, h.1] using this

theorem tendsto_snd (h : IsBackgroundFieldChart A L N o τ ψ G) :
    Tendsto (fun b ↦ (ψ b).2) (𝓝 0) (𝓝 0) := by
  have := (continuous_snd.continuousAt (x := ψ 0)).comp h.2.1.continuousAt
  simpa [ContinuousAt, Function.comp_def, h.1] using this

/-- **Real data give a Hermitian background field with real multiplier**, for a constraint
analytic at `0` that commutes with the adjoint near `0` (`analyticAt_coarseLogC_zero`,
`eventually_coarseLogC_star`; at (0.12) `eventually_barycentricCoarseLogC`,
`eventually_barycentricCoarseLogC_star`). -/
theorem eventually_axialStar (h : IsBackgroundFieldChart A L N o τ ψ G)
    (hτstar : ∀ a, τ (star a) = conj (τ a)) (hGa : AnalyticAt ℂ G 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c)) :
    ∀ᶠ b in 𝓝 0, fieldStar b = b →
      axialStar o (ψ b).1 = (ψ b).1 ∧ conjDual (ψ b).2 = (ψ b).2 :=
  eventually_axialStar_backgroundField τ hτstar hGa hGs h.1 h.2.1.continuousAt h.2.2.1 h.2.2.2

/-- **Covariance under constant gauge transformations**, for a constraint analytic at `0` and
covariant under `g` near `0` (`eventually_coarseLogC_fieldConj`; at (0.12)
`eventually_barycentricCoarseLogC_fieldConj`). -/
theorem eventually_axialConj (h : IsBackgroundFieldChart A L N o τ ψ G)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (g : Aˣ) (hGa : AnalyticAt ℂ G 0)
    (hGc : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      G (fieldConj g Z) = fieldConj g (G Z)) :
    ∀ᶠ b in 𝓝 0, ψ (fieldConj g b) = (axialConj o g (ψ b).1, (ψ b).2 ∘L fieldConj g⁻¹) :=
  eventually_axialConj_backgroundField τ hτ g hGa hGc h.1 h.2.1.continuousAt h.2.2.1 h.2.2.2

end IsBackgroundFieldChart

end LatticeGauge
