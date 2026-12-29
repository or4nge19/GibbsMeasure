/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import GibbsMeasure.Mathlib.Topology.MetricSpace.Contracting.LipschitzOnClosedBall

/-!
# Contractions for finite-dimensional seminorms

A positive definite seminorm on a finite-dimensional space over a complete field
defines a complete norm on that same space. Banach's theorem therefore applies
to contractions measured by this seminorm, without an ambient norm comparison
constant entering the contraction factor: `Seminorm.existsUnique_fixedPoint_closedBall` is the
instance of `LipschitzOnWith.exists_unique_isFixedPt_of_mapsTo` at the seminorm ball.
-/

@[expose] public section

namespace Seminorm

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]

/-- Banach's theorem for a positive definite finite-dimensional seminorm, on its
own closed ball. No topology or norm on `E` is supplied as an additional premise. -/
theorem existsUnique_fixedPoint_closedBall (p : Seminorm 𝕜 E)
    (hp : ∀ x, p x = 0 → x = 0) {f : E → E} {r θ : ℝ} (hr : 0 ≤ r)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hmaps : ∀ x, p x ≤ r → p (f x) ≤ r)
    (hlip : ∀ x y, p x ≤ r → p y ≤ r → p (f x - f y) ≤ θ * p (x - y)) :
    ∃! x, p x ≤ r ∧ f x = x := by
  let q : AddGroupNorm E :=
    { p.toAddGroupSeminorm with eq_zero_of_map_eq_zero' := hp }
  let := q.toNormedAddCommGroup
  let : NormedSpace 𝕜 E := { norm_smul_le := fun c x ↦ (map_smul_eq_mul p c x).le }
  let : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  let s := {x : E | p x ≤ r}
  have hs : IsClosed s := isClosed_le continuous_norm continuous_const
  have h0 : (0 : E) ∈ s := by change p 0 ≤ r; simpa only [map_zero] using hr
  have hf : LipschitzOnWith ⟨θ, hθ0⟩ f s := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simp only [dist_eq_norm]
    change p (f x - f y) ≤ θ * p (x - y)
    exact hlip x y hx hy
  obtain ⟨x, hx, hfix, huniq, -⟩ :=
    hf.exists_unique_isFixedPt_of_mapsTo hθ1 hs.isComplete (fun x hx ↦ hmaps x hx) h0
  exact ⟨x, ⟨hx, hfix⟩, fun y hy ↦ huniq y hy.1 hy.2⟩

end Seminorm
